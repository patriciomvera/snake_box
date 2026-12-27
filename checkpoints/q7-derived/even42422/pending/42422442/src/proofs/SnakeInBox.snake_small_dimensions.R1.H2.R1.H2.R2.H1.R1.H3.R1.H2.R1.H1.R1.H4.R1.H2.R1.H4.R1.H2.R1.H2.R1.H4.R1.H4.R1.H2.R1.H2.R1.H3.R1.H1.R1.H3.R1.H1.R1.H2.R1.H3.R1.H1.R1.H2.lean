import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1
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
private def s30270 : Store4 := (node (node (node (node (node (node (lf 77978150488493595035746308) (lf 3424633) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 26941189316623) (lf 13690830888) (lf 26941189316623) (lf 26941189316623)) (node (lf 130306155323533) (lf 8265105227498765598796) (lf 130306155323533) (lf 130306155323533)) (node (lf 1144046262788341934) (lf 107763951239216) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 909820592747806859) (lf 1080971124630487086) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 93089501971846011145191444) (lf 8855337969871575646252) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 135804116066455) (lf 76974940848136) (lf 135804116066455) (lf 135804116066455)) (lf 134705544077493)) (node (node (lf 954862087049461892) (lf 14362894422) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 12752142506) (lf 7896161322331974303790) (lf 12752142506) (lf 12752142506)) (node (lf 1925349) (lf 6124958620587021942796) (lf 1925349) (lf 1925349)) (lf 140204243271902)) (node (node (lf 10847144907794593103878) (lf 7822320292945868685340) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 118210990497927) (lf 9372080995515052818484) (lf 118210990497927) (lf 118210990497927)) (node (lf 136905372803273) (lf 1163278) (lf 136905372803273) (lf 136905372803273)) (lf 3408193))) (node (node (node (lf 1089541) (lf 3506559) (lf 1089541) (lf 1089541)) (node (lf 131403384971431) (lf 1144030862041055272) (lf 131403384971431) (lf 131403384971431)) (node (lf 7584096337) (lf 131955623329876) (lf 7584096337) (lf 7584096337)) (node (lf 132507192107185) (lf 134152230699056) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 918828891447050372) (lf 963869287243235380) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 1098977826827436180) (lf 139649520484396) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1810635) (lf 7674512142180183867400) (lf 1810635) (lf 1810635)) (lf 136905775538391)) (node (node (lf 153935386165268) (lf 1080980471888609364) (lf 153935386165268) (lf 153935386165268)) (node (lf 8523341871) (lf 9298239972726016966702) (lf 8523341871) (lf 8523341871)) (node (lf 7047258149) (lf 7674674273965792755724) (lf 7047258149) (lf 7047258149)) (lf 3375377)) (node (node (lf 26940786647049) (lf 9298275991627431346204) (lf 26940786647049) (lf 26940786647049)) (node (lf 44535120437257) (lf 123158187999296) (lf 44535120437257) (lf 44535120437257)) (node (lf 68726792478797) (lf 91269531746326) (lf 68726792478797) (lf 68726792478797)) (lf 3375437))) (node (node (node (lf 2617319431) (lf 107213926793256) (lf 2617319431) (lf 2617319431)) (node (lf 3288703017) (lf 6641611587432091074604) (lf 3288703017) (lf 3288703017)) (node (lf 14295916691) (lf 138555109113976) (lf 14295916691) (lf 14295916691)) (node (lf 16577896691) (lf 114362363281476) (lf 16577896691) (lf 16577896691))) (node (node (lf 3288457225) (lf 1144019866924638272) (lf 3288457225) (lf 3288457225)) (node (lf 16577454231) (lf 7379508373079091216430) (lf 16577454231) (lf 16577454231)) (node (lf 15101305045) (lf 8560036922513145774088) (lf 15101305045) (lf 15101305045)) (lf 2039929)) (node (node (lf 1288081174635397134) (lf 1144046257687216240) (lf 1288081174635397134) (lf 1288081174635397134)) (node (lf 12953575609) (lf 9298059832039456702516) (lf 12953575609) (lf 12953575609)) (node (lf 1892455) (lf 6493929531958414721038) (lf 1892455) (lf 1892455)) (lf 3359007)) (node (node (lf 11611234443) (lf 11677319208) (lf 11611234443) (lf 11611234443)) (node (lf 1044945627757707400) (lf 9371864833728054919240) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 132507057823949) (lf 91270471270436) (lf 132507057823949) (lf 132507057823949)) (lf 3440987))) (node (node (node (lf 73733) (lf 11543273516) (lf 73733) (lf 73733)) (node (lf 131954281685166) (lf 8264952087519248678956) (lf 131954281685166) (lf 131954281685166)) (node (lf 990909030104334484) (lf 9372062999808240975958) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 112434528969722038816768052) (lf 129756331606096) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 945853788350218387) (lf 963882476215304259) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 8120705081) (lf 8855337970971087274030) (lf 8120705081) (lf 8120705081)) (node (lf 1040479) (lf 108860778528776) (lf 1040479) (lf 1040479)) (lf 2072701)) (node (node (lf 29140078370853) (lf 9297933718055750565916) (lf 29140078370853) (lf 29140078370853)) (node (lf 97926681079912863791333380) (lf 8265096207105371308084) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16577781927) (lf 8560081961807954444302) (lf 16577781927) (lf 16577781927)) (lf 3457325)) (node (node (lf 97318390292645) (lf 1144013269854748712) (lf 97318390292645) (lf 97318390292645)) (node (lf 59929625501773) (lf 9298239987019668127816) (lf 59929625501773) (lf 59929625501773)) (node (lf 69826572574827) (lf 8560081975002093977638) (lf 69826572574827) (lf 69826572574827)) (lf 3342691)))) (node (node (node (node (lf 1335429) (lf 3219847) (lf 1335429) (lf 1335429)) (node (lf 61026049777679) (lf 1144026463994478632) (lf 61026049777679) (lf 61026049777679)) (node (lf 8117504253868195217548) (lf 9371909871923351961676) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 62129856946257) (lf 108863462883376) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 5167620109) (lf 1144009973803499566) (lf 5167620109) (lf 5167620109)) (node (lf 101716973740197) (lf 112161729380396) (lf 101716973740197) (lf 101716973740197)) (node (lf 1108003719927611542) (lf 5460875831733246869512) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 9150688575524852891828)) (node (node (lf 188423) (lf 16107044931) (lf 188423) (lf 188423)) (node (lf 8389140541) (lf 9298113871936450363438) (lf 8389140541) (lf 8389140541)) (node (lf 1925351) (lf 78074720927756) (lf 1925351) (lf 1925351)) (lf 1148553160883421374)) (node (node (lf 1035923583015338118) (lf 9150503880653881835548) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 963880284776317062) (lf 8265042170506912530496) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 1117020816129425608) (lf 96766955749396) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3522881))) (node (node (node (lf 4630683653) (lf 918820090991370268) (lf 4630683653) (lf 4630683653)) (node (lf 8781505959783715651750) (lf 1135024762163740712) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 132506252353741) (lf 123159664394326) (lf 132506252353741) (lf 132506252353741)) (node (lf 132507057856721) (lf 8707800052675719594040) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 1171471) (lf 1144021519816441908) (lf 1171471) (lf 1171471)) (node (lf 16577405107) (lf 8265105209906579554348) (lf 16577405107) (lf 16577405107)) (node (lf 122060556353738) (lf 82472499068936) (lf 122060556353738) (lf 122060556353738)) (lf 17114800375)) (node (node (lf 1279055281468375052) (lf 1144030862041055299) (lf 1279055281468375052) (lf 1279055281468375052)) (node (lf 17114341567) (lf 9372080992216517935150) (lf 17114341567) (lf 17114341567)) (node (lf 6778560549) (lf 108861046964236) (lf 6778560549) (lf 6778560549)) (lf 3522833)) (node (node (lf 57727112224777) (lf 900814488306286632) (lf 57727112224777) (lf 57727112224777)) (node (lf 114912455614661) (lf 139650862661696) (lf 114912455614661) (lf 114912455614661)) (node (lf 68727060930605) (lf 101165136543766) (lf 68727060930605) (lf 68727060930605)) (lf 3277139))) (node (node (node (lf 9597689991) (lf 109962102112296) (lf 9597689991) (lf 9597689991)) (node (lf 7583703085) (lf 95669054717996) (lf 7583703085) (lf 7583703085)) (node (lf 8929188018558074372242) (lf 9298122900026426048596) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16577880243) (lf 1605700) (lf 16577880243) (lf 16577880243))) (node (node (lf 5435924489) (lf 13423370312) (lf 5435924489) (lf 5435924489)) (node (lf 1107989974287270038) (lf 8264952088618760306734) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 14832804045) (lf 7305703361494888349704) (lf 14832804045) (lf 14832804045)) (lf 1693419988264583224)) (node (node (lf 15033958556) (lf 1144052854756982908) (lf 15033958556) (lf 15033958556)) (node (lf 565315) (lf 7896125296833490157620) (lf 565315) (lf 565315)) (node (lf 7449927751) (lf 8781325797102559870990) (lf 7449927751) (lf 7449927751)) (lf 3490079)) (node (node (lf 8633859947400709554314) (lf 1116988373152940072) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 12175328511995280900106) (lf 131954818023496) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 132507057627309) (lf 8560081973902582349860) (lf 132507057627309) (lf 132507057627309)) (lf 3375457))) (node (node (node (lf 4899282953) (lf 1144021519279570988) (lf 4899282953) (lf 4899282953)) (node (lf 1482931) (lf 7379562415175108132908) (lf 1482931) (lf 1482931)) (node (lf 1098999269653250196) (lf 9298276029010826690656) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 139104664576213) (lf 129756331606096) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 5704687637) (lf 1117004868713644108) (lf 5704687637) (lf 5704687637)) (node (lf 16711688377) (lf 112161863598126) (lf 16711688377) (lf 16711688377)) (node (lf 139653010940118) (lf 8707800026287440527368) (lf 139653010940118) (lf 139653010940118)) (lf 1711436585126035516)) (node (node (lf 88255274414891845003001860) (lf 7895990175650529263644) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 112713432342661) (lf 8855401024664405458996) (lf 112713432342661) (lf 112713432342661)) (node (lf 66528037642343) (lf 101164599672846) (lf 66528037642343) (lf 66528037642343)) (lf 3457327)) (node (node (lf 130303739125925) (lf 1008911876090232872) (lf 130303739125925) (lf 130303739125925)) (node (lf 100344237589254090412032012) (lf 117661435084876) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 13503584176538450182190) (lf 108862791794726) (lf 13503584176538450182190) (lf 13503584176538450182190)) (lf 3244399)))) (node (node (node (node (lf 1335431) (lf 3441021) (lf 1335431) (lf 1335431)) (node (lf 97318524510351) (lf 16107044904) (lf 97318524510351) (lf 97318524510351)) (node (lf 8707854109071898083468) (lf 9371954907919625748556) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 62129856716849) (lf 114361021104176) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 112710479093899) (lf 900827139937992756) (lf 112710479093899) (lf 112710479093899)) (node (lf 134702322573461) (lf 9150503889449974857772) (lf 134702322573461) (lf 134702322573461)) (node (lf 761939) (lf 6493893499862860808200) (lf 761939) (lf 761939)) (lf 69827109511283)) (node (node (lf 14429642887) (lf 16644595832) (lf 14429642887) (lf 14429642887)) (node (lf 4094009373) (lf 9150548926545760272430) (lf 4094009373) (lf 4094009373)) (node (lf 1990891) (lf 6493920523659648335884) (lf 1990891) (lf 1990891)) (lf 3318163)) (node (node (lf 57727112241189) (lf 117658213859356) (lf 57727112241189) (lf 57727112241189)) (node (lf 1646665) (lf 112163071557696) (lf 1646665) (lf 1646665)) (node (lf 7449960523) (lf 114359142055956) (lf 7449960523) (lf 7449960523)) (lf 3293509))) (node (node (node (lf 11074084997) (lf 954848888547205148) (lf 11074084997) (lf 11074084997)) (node (lf 8781505959233624260750) (lf 1135030259721961512) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 131956429430988) (lf 139652339056726) (lf 131956429430988) (lf 131956429430988)) (node (lf 1085498367919587536) (lf 127555697705016) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 95667109314694) (lf 12886237248) (lf 95667109314694) (lf 95667109314694)) (node (lf 12416508055) (lf 9371909854331165917228) (lf 12416508055) (lf 12416508055)) (node (lf 8389402717) (lf 6789140484234552836104) (lf 8389402717) (lf 8389402717)) (lf 140204310421719)) (node (node (lf 10537312397) (lf 1144031964036055126) (lf 10537312397) (lf 10537312397)) (node (lf 1581121) (lf 9150449850652492824628) (lf 1581121) (lf 1581121)) (node (lf 15638241445) (lf 114358605185036) (lf 15638241445) (lf 15638241445)) (lf 3424537)) (node (node (lf 57728185999369) (lf 1008900880973791272) (lf 57728185999369) (lf 57728185999369)) (node (lf 114912455614601) (lf 9372026958916594040896) (lf 114912455614601) (lf 114912455614601)) (node (lf 68726792233005) (lf 108861718052886) (lf 68726792233005) (lf 68726792233005)) (lf 3539285))) (node (node (node (lf 10134610055) (lf 116553870237736) (lf 10134610055) (lf 10134610055)) (node (lf 7583834161) (lf 8855220876281263800364) (lf 7583834161) (lf 7583834161)) (node (lf 12544200348022960848916) (lf 9298167936022699835476) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 66528306159701) (lf 114362497499206) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 1225023080049508360) (lf 1135017070347386952) (lf 1225023080049508360) (lf 1225023080049508360)) (node (lf 1515577) (lf 105564793733166) (lf 1515577) (lf 1515577)) (node (lf 14832738461) (lf 96766150443016) (lf 14832738461) (lf 14832738461)) (lf 136905775456441)) (node (node (lf 319523) (lf 810733698323644444) (lf 319523) (lf 319523)) (node (lf 1614019) (lf 9371864822732938641460) (lf 1614019) (lf 1614019)) (node (lf 16040927463) (lf 6789140487533087719438) (lf 16040927463) (lf 16040927463)) (lf 3309861)) (node (node (lf 59926403964941) (lf 900818886352863272) (lf 59926403964941) (lf 59926403964941)) (node (lf 1053954476615417994) (lf 7896161336625625464904) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 139104127393965) (lf 108862657576996) (lf 139104127393965) (lf 139104127393965)) (lf 3490145))) (node (node (node (lf 13422895238) (lf 11677319203) (lf 13422895238) (lf 13422895238)) (node (lf 1990835) (lf 8855301941074556616748) (lf 1990835) (lf 1990835)) (node (lf 12617996332616565440534) (lf 5239505895649074839560) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 139104933028053) (lf 1900648) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 117108525670547) (lf 1144026463994478659) (lf 117108525670547) (lf 117108525670547)) (node (lf 499755) (lf 9371864819434403758126) (lf 499755) (lf 499755)) (node (lf 1585320401457348688) (lf 134149546344456) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 16980541660)) (node (node (lf 810742502000967812) (lf 7379508363183486566428) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 8412670172896167502018) (lf 8855446060660679245876) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 66527500509225) (lf 8781541969884674048014) (lf 66527500509225) (lf 66527500509225)) (lf 3391797)) (node (node (lf 130304007577741) (lf 918844280247222312) (lf 130304007577741) (lf 130304007577741)) (node (lf 100344827939109294114897932) (lf 138552156323916) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 132507192058031) (lf 127554489745446) (lf 132507192058031) (lf 132507192058031)) (lf 3408241)))) (node (node (node (node (lf 1597579) (lf 3359103) (lf 1597579) (lf 1597579)) (node (lf 131403519221927) (lf 1008922871206674472) (lf 131403519221927) (lf 131403519221927)) (node (lf 6510223437) (lf 9298276018015710412876) (lf 6510223437) (lf 6510223437)) (node (lf 13577312605488242360368) (lf 1441840) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 112711552835717) (lf 12080930868) (lf 112711552835717) (lf 112711552835717)) (node (lf 134702322458773) (lf 123156845821996) (lf 134702322458773) (lf 134702322458773)) (node (lf 680011) (lf 8559928836122088685576) (lf 680011) (lf 680011)) (lf 69826975260759)) (node (node (lf 3825393673) (lf 17046986878) (lf 3825393673) (lf 3825393673)) (node (lf 4362592303) (lf 9150593962542034059310) (lf 4362592303) (lf 4362592303)) (node (lf 1990819) (lf 6789140486433576091660) (lf 1990819) (lf 1990819)) (lf 3482023)) (node (node (lf 31338833174537) (lf 139648446742556) (lf 31338833174537) (lf 31338833174537)) (node (lf 57729796874311) (lf 9298077853035035983936) (lf 57729796874311) (lf 57729796874311)) (node (lf 16040943819) (lf 6789140491931134230550) (lf 16040943819) (lf 16040943819)) (lf 3342663))) (node (node (node (lf 13221601413) (lf 1135014318951071772) (lf 13221601413) (lf 13221601413)) (node (lf 3288719405) (lf 1144046255204073512) (lf 3288719405) (lf 3288719405)) (node (lf 5839167571) (lf 139653010145376) (lf 5839167571) (lf 5839167571)) (node (lf 1085498367650955440) (lf 108864805060676) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 11678113926) (lf 963875884313002048) (lf 11678113926) (lf 11678113926)) (node (lf 16577355943) (lf 9371954890327439704108) (lf 16577355943) (lf 16577355943)) (node (lf 6241820701) (lf 6494001586253917896712) (lf 6241820701) (lf 6241820701)) (lf 17114783975)) (node (node (lf 157234323701774) (lf 1144037463741677664) (lf 157234323701774) (lf 157234323701774)) (node (lf 1441187619047702584) (lf 7822320306140008218676) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 16443547845) (lf 6051198666989325418510) (lf 16443547845) (lf 16443547845)) (lf 3440925)) (node (node (lf 1400875) (lf 1144008871808172072) (lf 1400875) (lf 1400875)) (node (lf 128107132035209) (lf 7822338331533634011208) (lf 128107132035209) (lf 128107132035209)) (node (lf 139104127639757) (lf 1228822) (lf 139104127639757) (lf 139104127639757)) (lf 3490135))) (node (node (node (lf 13355901063) (lf 139648916504616) (lf 13355901063) (lf 13355901063)) (node (lf 132504104607917) (lf 7379508371979579588652) (lf 132504104607917) (lf 132504104607917)) (node (lf 134704470319253) (lf 9150666042126304673878) (lf 134704470319253) (lf 134704470319253)) (node (lf 66528305913909) (lf 1622086) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 1543675923) (lf 13690830915) (lf 1543675923) (lf 1543675923)) (node (lf 66524279119913) (lf 109962840309806) (lf 66524279119913) (lf 66524279119913)) (node (lf 8523620447) (lf 7674728314962298044424) (lf 8523620447) (lf 8523620447)) (lf 136905708437688)) (node (node (lf 1368227) (lf 1134992876326158364) (lf 1368227) (lf 1368227)) (node (lf 1613893) (lf 131953475846196) (lf 1613893) (lf 1613893)) (node (lf 16577847527) (lf 8560036925811680657422) (lf 16577847527) (lf 16577847527)) (lf 3457321)) (node (node (lf 90673421238059478307651620) (lf 963869282075574312) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 44535388921869) (lf 8855401035659521736776) (lf 44535388921869) (lf 44535388921869)) (node (lf 9298240007368015970476) (lf 1343524) (lf 9298240007368015970476) (lf 9298240007368015970476)) (lf 3195235))) (node (node (node (lf 11476770955) (lf 954858789453594670) (lf 11476770955) (lf 11476770955)) (node (lf 29140480991253) (lf 109962706092076) (lf 29140480991253) (lf 29140480991253)) (node (lf 118211661586583) (lf 6493884492663606050824) (lf 118211661586583) (lf 118211661586583)) (node (lf 136905641074869) (lf 1998964) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 117110136283269) (lf 14228676692) (lf 117110136283269) (lf 117110136283269)) (node (lf 1414164371881738282) (lf 131953073193006) (lf 1414164371881738282) (lf 1414164371881738282)) (node (lf 15101305041) (lf 134149546344456) (lf 15101305041) (lf 15101305041)) (lf 1720444884563509310)) (node (node (lf 8412526040113556504708) (lf 9297969746852769595420) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 8412670172895966150788) (lf 9298239976024551850036) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 136904835915977) (lf 114358739402766) (lf 136904835915977) (lf 136904835915977)) (lf 3391803)) (node (node (lf 1062946280693907596) (lf 1080973869248479272) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 112713566560397) (lf 8855392030659290234956) (lf 112713566560397) (lf 112713566560397)) (node (lf 1144046262788374758) (lf 135251071254566) (lf 1144046262788374758) (lf 1144046262788374758)) (lf 3309941))))) (node (node (node (node (node (lf 1106053) (lf 3449251) (lf 1106053) (lf 1106053)) (node (lf 61026184060967) (lf 1008918473160097832) (lf 61026184060967) (lf 61026184060967)) (node (lf 130306960629957) (lf 8855401037858544992332) (lf 130306960629957) (lf 130306960629957)) (node (lf 1144045712696983726) (lf 8560172052492199690288) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 1155085) (lf 1116988376039227438) (lf 1155085) (lf 1155085)) (node (lf 93091568025198314593337380) (lf 9150485875051465343020) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1108007568553951430) (lf 8559919828922833928200) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 9298276040563618513108)) (node (node (lf 954862087519248516) (lf 15033172035) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 4362575925) (lf 8265096203806836424750) (lf 4362575925) (lf 4362575925)) (node (lf 1990885) (lf 6493893502061884063756) (lf 1990885) (lf 1990885)) (lf 140204243271870)) (node (node (lf 11745419399) (lf 112160655638556) (lf 11745419399) (lf 11745419399)) (node (lf 127007083520135) (lf 109964048269376) (lf 127007083520135) (lf 127007083520135)) (node (lf 9150666052579048063176) (lf 127552879132686) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3440961))) (node (node (node (lf 2483101701) (lf 3539327) (lf 2483101701) (lf 2483101701)) (node (lf 131403384971407) (lf 1008923970718318632) (lf 131403384971407) (lf 131403384971407)) (node (lf 12396716473473078755400) (lf 136353669906516) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 132507192074449) (lf 135251742343216) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 918828892453707914) (lf 1008913530995081268) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 1098979476296204436) (lf 7896161321232462676012) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 1827027) (lf 9002677715489687502856) (lf 1827027) (lf 1827027)) (lf 16712130803)) (node (node (lf 153935386165256) (lf 1135023665269669972) (lf 153935386165256) (lf 153935386165256)) (node (lf 1040447) (lf 9372026949020989390894) (lf 1040447) (lf 1040447)) (node (lf 7852630117) (lf 101164465455116) (lf 7852630117) (lf 7852630117)) (lf 3408145)) (node (node (lf 57727649128485) (lf 783720896249823272) (lf 57727649128485) (lf 57727649128485)) (node (lf 57729259970569) (lf 131954281152576) (lf 57729259970569) (lf 57729259970569)) (node (lf 68726792478765) (lf 7674638250666331865110) (lf 68726792478765) (lf 68726792478765)) (lf 3391821))) (node (node (node (lf 1543626759) (lf 95668450738216) (lf 1543626759) (lf 1543626759)) (node (lf 62125695672361) (lf 7084333445201925619756) (lf 62125695672361) (lf 62125695672361)) (node (lf 16309215443) (lf 139654620758136) (lf 16309215443) (lf 16309215443)) (node (lf 16443662547) (lf 127556503011396) (lf 16443662547) (lf 16443662547))) (node (node (lf 5435940873) (lf 918844288233209928) (lf 5435940873) (lf 5435940873)) (node (lf 16577257623) (lf 7527082325669036064814) (lf 16577257623) (lf 16577257623)) (node (lf 15101305037) (lf 91268592222216) (lf 15101305037) (lf 15101305037)) (lf 66528440393833)) (node (node (lf 15101075613) (lf 1144046255204073539) (lf 15101075613) (lf 15101075613)) (node (lf 12953575601) (lf 9371846808334429126708) (lf 12953575601) (lf 12953575601)) (node (lf 7047274567) (lf 6789077437138304417806) (lf 7047274567) (lf 7047274567)) (lf 3408159)) (node (node (lf 15772000427) (lf 963865983540641832) (lf 15772000427) (lf 15772000427)) (node (lf 1044949476249747592) (lf 116561655005256) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 132507057823917) (lf 91270471270436) (lf 132507057823917) (lf 132507057823917)) (lf 3473755))) (node (node (node (lf 335881) (lf 13087637548) (lf 335881) (lf 335881)) (node (lf 131954281685164) (lf 8855247897879028072492) (lf 131954281685164) (lf 131954281685164)) (node (lf 1098999269653364884) (lf 9150666047623862812768) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 139104933028083) (lf 135253889826896) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 1220629) (lf 1008918477656555596) (lf 1220629) (lf 1220629)) (node (lf 8120639529) (lf 9150485876150976970798) (lf 8120639529) (lf 8120639529)) (node (lf 15101321431) (lf 108860778528776) (lf 15101321431) (lf 15101321431)) (lf 1711436585663037532)) (node (node (lf 29140078338053) (lf 9371720694350722990108) (lf 29140078338053) (lf 29140078338053)) (node (lf 97926681115941660810297348) (lf 8855392017465150701620) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15503777959) (lf 8781442890692871716878) (lf 15503777959) (lf 15503777959)) (lf 3506477)) (node (node (lf 97318390292621) (lf 900825483422728232) (lf 97318390292621) (lf 97318390292621)) (node (lf 59928820162573) (lf 9372026963314640552008) (lf 59928820162573) (lf 59928820162573)) (node (lf 69826572574823) (lf 96768163708966) (lf 69826572574823) (lf 69826572574823)) (lf 3211625)))) (node (node (node (node (lf 1597573) (lf 3375485) (lf 1597573) (lf 1597573)) (node (lf 91276186993368266130636814) (lf 14227767336) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 8707800064226900869260) (lf 8855446073854818779212) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 62129856946225) (lf 114361021104176) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 5167751181) (lf 1144021519413788718) (lf 5167751181) (lf 5167751181)) (node (lf 101716973740181) (lf 7896125292435443646508) (lf 101716973740181) (lf 101716973740181)) (node (lf 1108007568553853078) (lf 5534662808028219293704) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 9298262528114529304756)) (node (node (lf 712727) (lf 16107724912) (lf 712727) (lf 712727)) (node (lf 4094074925) (lf 9371900848231422787630) (lf 4094074925) (lf 4094074925)) (node (lf 1990887) (lf 8559928838321111941132) (lf 1990887) (lf 1990887)) (lf 3162371)) (node (node (lf 26940786663461) (lf 9298077833243826683932) (lf 26940786663461) (lf 26940786663461)) (node (lf 1035937878814244998) (lf 8855337980866691924032) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1117024664621465800) (lf 96766955749396) (lf 1117024664621465800) (lf 1117024664621465800)) (lf 3547567))) (node (node (node (lf 4630814725) (lf 918841536836894748) (lf 4630814725) (lf 4630814725)) (node (lf 8781442908838841073806) (lf 1144031961552699432) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 132506252353737) (lf 131955757547606) (lf 132506252353737) (lf 132506252353737)) (node (lf 132507057856689) (lf 114361557975096) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 122891) (lf 918839882200670272) (lf 122891) (lf 122891)) (node (lf 12819308711) (lf 8855401020266358947884) (lf 12819308711) (lf 12819308711)) (node (lf 1810525) (lf 82472499068936) (lf 1810525) (lf 1810525)) (lf 136905775440087)) (node (node (lf 1279072873654419468) (lf 1144030866671910996) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 1564847) (lf 7379562419573154644020) (lf 1564847) (lf 1564847)) (node (lf 15906709733) (lf 114358605185036) (lf 15906709733) (lf 15906709733)) (lf 3178773)) (node (node (lf 31339370061833) (lf 918828887084204072) (lf 31339370061833) (lf 31339370061833)) (node (lf 128106595147973) (lf 8855446067257749012544) (lf 128106595147973) (lf 128106595147973)) (node (lf 62129722466349) (lf 8560117995003019984918) (lf 62129722466349) (lf 62129722466349)) (lf 3375445))) (node (node (node (lf 10134560903) (lf 109964249595944) (lf 10134560903) (lf 10134560903)) (node (lf 4362477609) (lf 7822203208151649861676) (lf 4362477609) (lf 4362477609)) (node (lf 1744981) (lf 9371909876321398472788) (lf 1744981) (lf 1744981)) (node (lf 1108019665060905138) (lf 114362497499206) (lf 1108019665060905138) (lf 1108019665060905138))) (node (node (lf 5436219405) (lf 954873085252239432) (lf 5436219405) (lf 5436219405)) (node (lf 1107986675349635222) (lf 9297969756748374245422) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 16980353237) (lf 7674638242969750470664) (lf 16980353237) (lf 16980353237)) (lf 1693419988130267192)) (node (node (lf 1835200) (lf 1144052852273938499) (lf 1835200) (lf 1835200)) (node (lf 581699) (lf 8855355988668131672116) (lf 581699) (lf 581699)) (node (lf 7449927719) (lf 82472901722126) (lf 7449927719) (lf 7449927719)) (lf 3522847)) (node (node (lf 1417261) (lf 1135002771930857512) (lf 1417261) (lf 1417261)) (node (lf 15772262603) (lf 136352864600136) (lf 15772262603) (lf 15772262603)) (node (lf 139104127590605) (lf 96768029491236) (lf 139104127590605) (lf 139104127590605)) (lf 3408225))) (node (node (node (lf 9195012228) (lf 810743601377476654) (lf 9195012228) (lf 9195012228)) (node (lf 12148170899) (lf 7527136367765052981292) (lf 12148170899) (lf 12148170899)) (node (lf 1761367) (lf 9372063005305799114848) (lf 1761367) (lf 1761367)) (node (lf 139104664576181) (lf 130855843250256) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 46732801187861) (lf 1117004865827602499) (lf 46732801187861) (lf 46732801187861)) (node (lf 136902151184565) (lf 7896125293534955274286) (lf 136902151184565) (lf 136902151184565)) (node (lf 1843297) (lf 114358336749576) (lf 1843297) (lf 1843297)) (lf 14020088509751603462204)) (node (node (lf 99517413499013) (lf 8855220867485170778140) (lf 99517413499013) (lf 99517413499013)) (node (lf 125908377215173) (lf 9150548929844295155764) (lf 125908377215173) (lf 125908377215173)) (node (lf 66528037642341) (lf 101164599672846) (lf 66528037642341) (lf 66528037642341)) (lf 3506479)) (node (node (lf 130303739125901) (lf 1080969471201902632) (lf 130303739125901) (lf 130303739125901)) (node (lf 100344827885064449117683724) (lf 123158993305676) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 140203907735787) (lf 108862791794726) (lf 140203907735787) (lf 140203907735787)) (lf 3285391)))) (node (node (node (node (lf 1597575) (lf 3473789) (lf 1597575) (lf 1597575)) (node (lf 131403519221931) (lf 16643981352) (lf 131403519221931) (lf 131403519221931)) (node (lf 1712209) (lf 9150666036628746534988) (lf 1712209) (lf 1712209)) (node (lf 62129722695761) (lf 127555160834096) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 112711552835723) (lf 918833290969448500) (lf 112711552835723) (lf 112711552835723)) (node (lf 101716973625493) (lf 9371864818334892130348) (lf 101716973625493) (lf 101716973625493)) (node (lf 761931) (lf 6789041405042750504968) (lf 761931) (lf 761931)) (lf 69827109511271)) (node (node (lf 117657878806662) (lf 16912769148) (lf 117657878806662) (lf 117657878806662)) (node (lf 8389107757) (lf 9298122879135705120814) (lf 8389107757) (lf 8389107757)) (node (lf 1925315) (lf 7674512144379207122956) (lf 1925315) (lf 1925315)) (lf 3326211)) (node (node (lf 31339370061863) (lf 131951865233436) (lf 31339370061863) (lf 31339370061863)) (node (lf 44535120453701) (lf 7822338327135587500096) (lf 44535120453701) (lf 44535120453701)) (node (lf 16040960235) (lf 134150351650836) (lf 16040960235) (lf 16040960235)) (lf 3162439))) (node (node (node (lf 13221568645) (lf 954870333855924252) (lf 13221568645) (lf 13221568645)) (node (lf 1450033) (lf 1144037459110920232) (lf 1450033) (lf 1450033)) (node (lf 131956429430984) (lf 131956428636256) (lf 131956429430984) (lf 131956429430984)) (node (lf 1085498367919587504) (lf 129754720993336) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 9597698182) (lf 12885450816) (lf 9597698182) (lf 9597698182)) (node (lf 16577405095) (lf 8855446056262632734764) (lf 16577405095) (lf 16577405095)) (node (lf 6510321693) (lf 90169080578056) (lf 6510321693) (lf 6510321693)) (lf 17114783987)) (node (node (lf 14832345237) (lf 1144031961552699459) (lf 14832345237) (lf 14832345237)) (node (lf 35738222010417) (lf 9371810779537410097204) (lf 35738222010417) (lf 35738222010417)) (node (lf 16443613413) (lf 129751768203276) (lf 16443613413) (lf 16443613413)) (lf 3490073)) (node (node (lf 89464347826477860678582308) (lf 1080958476085461032) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 128106595147913) (lf 9372062987713613070400) (lf 128106595147913) (lf 128106595147913)) (node (lf 139104396091627) (lf 114359276273686) (lf 139104396091627) (lf 139104396091627)) (lf 3359063))) (node (node (node (lf 11208351879) (lf 131954482479144) (lf 11208351879) (lf 11208351879)) (node (lf 106114751783085) (lf 9150368781461153497132) (lf 106114751783085) (lf 106114751783085)) (node (lf 12544308438262509879316) (lf 9372026969911710318676) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 68727329415221) (lf 127556637229126) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 1225023082331226124) (lf 1144024269602144328) (lf 1225023082331226124) (lf 1225023082331226124)) (node (lf 4362543157) (lf 8855301942174068244526) (lf 4362543157) (lf 4362543157)) (node (lf 16980353181) (lf 7674674271766769500168) (lf 16980353181) (lf 16980353181)) (lf 136905641238713)) (node (node (lf 352291) (lf 10469310492) (lf 352291) (lf 352291)) (node (lf 1630403) (lf 116560312827956) (lf 1630403) (lf 1630403)) (node (lf 16577798375) (lf 8560027918612425900046) (lf 16577798375) (lf 16577798375)) (lf 3162407)) (node (node (lf 59926672416805) (lf 918833285130780712) (lf 59926672416805) (lf 59926672416805)) (node (lf 1679437) (lf 8855392028460266979400) (lf 1679437) (lf 1679437)) (node (lf 9298240007368016167116) (lf 114360215797796) (lf 9298240007368016167116) (lf 9298240007368016167116)) (lf 3514795))) (node (node (node (lf 13422895236) (lf 11678277678) (lf 13422895236) (lf 13422895236)) (node (lf 16308920467) (lf 9298023798844391161900) (lf 16308920467) (lf 16308920467)) (node (lf 12618104422856248672278) (lf 5460866824533992112136) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 139104933028021) (lf 1933420) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 99516339626117) (lf 1144026468625399884) (lf 99516339626117) (lf 99516339626117)) (node (lf 516147) (lf 116559910174766) (lf 516147) (lf 516147)) (node (lf 193520556818512) (lf 1114120) (lf 193520556818512) (lf 193520556818512)) (lf 16980476124)) (node (node (lf 1026919682631049378) (lf 7527082315773431414812) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 7822338331541218279556) (lf 9150593965840568942644) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 108807456308923179341512744) (lf 114358739402766) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3424565)) (node (node (lf 130303739076749) (lf 13422362664) (lf 130303739076749) (lf 130303739076749)) (node (lf 114912724082885) (lf 139651667968076) (lf 114912724082885) (lf 114912724082885)) (node (lf 140203907735727) (lf 1359910) (lf 140203907735727) (lf 140203907735727)) (lf 3457393)))) (node (node (node (node (lf 1335443) (lf 3383707) (lf 1335443) (lf 1335443)) (node (lf 105015240155279) (lf 1080980466318344232) (lf 105015240155279) (lf 105015240155279)) (node (lf 7583965261) (lf 9372062994310682837068) (lf 7583965261) (lf 7583965261)) (node (lf 13577312604388730732592) (lf 127555160834096) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 112711552966797) (lf 12080144436) (lf 112711552966797) (lf 112711552966797)) (node (lf 828761849185206420) (lf 131952938975276) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 1558297154291384394) (lf 78074452492296) (lf 1558297154291384394) (lf 1558297154291384394)) (lf 69826975162455)) (node (node (lf 3825377289) (lf 17046683715) (lf 3825377289) (lf 3825377289)) (node (lf 532543) (lf 9298167915131978907694) (lf 532543) (lf 532543)) (node (lf 1597603) (lf 7674638245168773726220) (lf 1597603) (lf 1597603)) (lf 3514795)) (node (node (lf 57728185999399) (lf 9371909845535072895004) (lf 57728185999399) (lf 57728185999399)) (node (lf 44535120453641) (lf 9371864829330008408128) (lf 44535120453641) (lf 44535120453641)) (node (lf 16040943787) (lf 90170020102166) (lf 16040943787) (lf 16040943787)) (lf 3457353))) (node (node (node (lf 11074183301) (lf 1144000075715338268) (lf 11074183301) (lf 11074183301)) (node (lf 3288719401) (lf 1135043453861691432) (lf 3288719401) (lf 3288719401)) (node (lf 102158438002440724053245970) (lf 136355548954736) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 1085497268139327664) (lf 114362363281476) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 1006739465) (lf 1080969471201927232) (lf 1006739465) (lf 1006739465)) (node (lf 16577355927) (lf 9372026947921477763116) (lf 16577355927) (lf 16577355927)) (node (lf 8389369933) (lf 6789149491433807593480) (lf 8389369933) (lf 8389369933)) (lf 17114783959)) (node (node (lf 157236471185422) (lf 1117024659922944112) (lf 157236471185422) (lf 157236471185422)) (node (lf 1441187619047702576) (lf 7896107282434980642868) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 16443547813) (lf 6493920524759159963662) (lf 16443547813) (lf 16443547813)) (lf 3473693)) (node (node (lf 3154485291) (lf 864786790262095912) (lf 3154485291) (lf 3154485291)) (node (lf 1044949476249747652) (lf 7896125307828606435400) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 139104127639725) (lf 127553416003606) (lf 139104127639725) (lf 139104127639725)) (lf 3539287))) (node (node (node (lf 13356032135) (lf 783720904101576748) (lf 13356032135) (lf 13356032135)) (node (lf 105564995961004) (lf 7527082324569524437036) (lf 105564995961004) (lf 105564995961004)) (node (lf 134705007206597) (lf 9298239994716249522262) (lf 134705007206597) (lf 134705007206597)) (node (lf 68727329300533) (lf 127556637229126) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 10134659219) (lf 13691805772) (lf 10134659219) (lf 10134659219)) (node (lf 8120639541) (lf 7822320302841473335342) (lf 8120639541) (lf 8120639541)) (node (lf 794719) (lf 107761266884616) (lf 794719) (lf 794719)) (lf 1121531563521933496)) (node (node (lf 1400995) (lf 7379472334386467536924) (lf 1400995) (lf 1400995)) (node (lf 46734412161093) (lf 136351522422836) (lf 46734412161093) (lf 46734412161093)) (node (lf 16040911047) (lf 91268994875406) (lf 16040911047) (lf 16040911047)) (lf 3375405)) (node (node (lf 90673421184014633310388236) (lf 1008905279020367912) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 42336231399437) (lf 9298122893429356281928) (lf 42336231399437) (lf 42336231399437)) (node (lf 9298226494919463764140) (lf 127554355527716) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 3228003))) (node (node (node (lf 13624254603) (lf 963865983540641827) (lf 13624254603) (lf 13624254603)) (node (lf 64324987412517) (lf 7822320301741961707564) (lf 64324987412517) (lf 64324987412517)) (node (lf 135804116164759) (lf 6789032397843495747592) (lf 135804116164759) (lf 135804116164759)) (node (lf 139104664461525) (lf 2015350) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 810733704834072708) (lf 14362001443) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1564851) (lf 136351119769646) (lf 1564851) (lf 1564851)) (node (lf 123709958095056) (lf 135249057988616) (lf 123709958095056) (lf 123709958095056)) (lf 1720444884026638398)) (node (node (lf 1368103) (lf 105563585773596) (lf 1368103) (lf 1368103)) (node (lf 1630279) (lf 9372026952319524274228) (lf 1630279) (lf 1630279)) (node (lf 136905372803301) (lf 127552879132686) (lf 136905372803301) (lf 136905372803301)) (lf 3506491)) (node (node (lf 1062944631225090188) (lf 1117002666804314152) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 130305886871693) (lf 9150539935839179931724) (lf 130305886871693) (lf 130305886871693)) (node (lf 9372026984762366017710) (lf 101166881374256) (lf 9372026984762366017710) (lf 9372026984762366017710)) (lf 3252619))))) (node (node (node (node (node (lf 1138821) (lf 3539321) (lf 1138821) (lf 1138821)) (node (lf 61027123601455) (lf 1117004865827602472) (lf 61027123601455) (lf 61027123601455)) (node (lf 130305886822541) (lf 9150548943038434689100) (lf 130305886822541) (lf 130305886822541)) (node (lf 1974385) (lf 108863462883376) (lf 1974385) (lf 1974385))) (node (node (lf 5167489029) (lf 1135002774548742190) (lf 5167489029) (lf 5167489029)) (node (lf 93091568025198314593337364) (lf 9298059827641410191404) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 999917328870719638) (lf 8707493781512778776584) (lf 999917328870719638) (lf 999917328870719638)) (lf 9298276040563618513076)) (node (node (lf 1237015) (lf 15033983072) (lf 1237015) (lf 1237015)) (node (lf 4362575917) (lf 8855392014166615818286) (lf 4362575917) (lf 4362575917)) (node (lf 1876163) (lf 6789041407241773760524) (lf 1876163) (lf 1876163)) (lf 140204243140798)) (node (node (lf 15503581351) (lf 7822338307344378200092) (lf 15503581351) (lf 15503581351)) (node (lf 127008023044231) (lf 7822320312737077985344) (lf 127008023044231) (lf 127008023044231)) (node (lf 1117024664621465828) (lf 130851414065166) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3473729))) (node (node (node (lf 1409392645) (lf 878296495806578716) (lf 1409392645) (lf 1409392645)) (node (lf 131403384938639) (lf 1080981565829988392) (lf 131403384938639) (lf 131403384938639)) (node (lf 123709085556937) (lf 138552693194836) (lf 123709085556937) (lf 123709085556937)) (node (lf 132507192074417) (lf 108863999754296) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 7527046286980775231620) (lf 1135006073083625524) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 12416606375) (lf 8265096202707324796972) (lf 12416606375) (lf 12416606375)) (node (lf 1827019) (lf 81372987424776) (lf 1827019) (lf 1827019)) (lf 140204444672231)) (node (node (lf 153935386148872) (lf 1135023667417153620) (lf 153935386148872) (lf 153935386148872)) (node (lf 1581247) (lf 9298276001523035996206) (lf 1581247) (lf 1581247)) (node (lf 7852564549) (lf 7674728317161321299980) (lf 7852564549) (lf 7852564549)) (lf 3457297)) (node (node (lf 31338833158153) (lf 810742494416699432) (lf 31338833158153) (lf 31338833158153)) (node (lf 57729796874249) (lf 136352327729216) (lf 57729796874249) (lf 57729796874249)) (node (lf 62129722662989) (lf 96767089967126) (lf 62129722662989) (lf 62129722662989)) (lf 3457357))) (node (node (node (lf 4764917767) (lf 107214061027368) (lf 4764917767) (lf 4764917767)) (node (lf 4362477613) (lf 7379481350381815316524) (lf 4362477613) (lf 4362477613)) (node (lf 14430134419) (lf 139654889193596) (lf 14430134419) (lf 14430134419)) (node (lf 16443662515) (lf 129755526299716) (lf 16443662515) (lf 16443662515))) (node (node (lf 5436219407) (lf 13422362659) (lf 5436219407) (lf 5436219407)) (node (lf 855785096216887446) (lf 98967723868206) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 16980386013) (lf 6789194527430081380360) (lf 16980386013) (lf 16980386013)) (lf 66528440393785)) (node (node (lf 1573020) (lf 1135043458626453624) (lf 1573020) (lf 1573020)) (node (lf 12953526449) (lf 112162266251316) (lf 12953526449) (lf 12953526449)) (node (lf 7047274535) (lf 7674521152677973508110) (lf 7047274535) (lf 7047274535)) (lf 3440927)) (node (node (lf 11745452171) (lf 1008901980485435432) (lf 11745452171) (lf 11745452171)) (node (lf 1044949476249731208) (lf 117661166649416) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 139104396091597) (lf 6789194542823244169252) (lf 139104396091597) (lf 139104396091597)) (lf 3539291))) (node (node (node (lf 598025) (lf 1135001675037114412) (lf 598025) (lf 598025)) (node (lf 1466419) (lf 9297969755648862617644) (lf 1466419) (lf 1466419)) (node (lf 1098995421161226388) (lf 9298240000213807661152) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 136905641320661) (lf 1704016) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 3557007381) (lf 1008918473160097859) (lf 3557007381) (lf 3557007381)) (node (lf 12953526453) (lf 9298059828740921819182) (lf 12953526453) (lf 12953526453)) (node (lf 17114603743) (lf 114358336749576) (lf 17114603743) (lf 17114603743)) (lf 1711436585663037500)) (node (node (lf 55528894341157) (lf 6641611578635998052380) (lf 55528894341157) (lf 55528894341157)) (node (lf 117111747322053) (lf 9371900851529957670964) (lf 117111747322053) (lf 117111747322053)) (node (lf 9076870068535266164902) (lf 96766553096206) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3359023)) (node (node (lf 130304007577771) (lf 12885426216) (lf 130304007577771) (lf 130304007577771)) (node (lf 59928551661581) (lf 9372081006510169096264) (lf 59928551661581) (lf 59928551661581)) (node (lf 69826572574767) (lf 8560118003799113007142) (lf 69826572574767) (lf 69826572574767)) (lf 3309929)))) (node (node (node (node (lf 1138823) (lf 3391869) (lf 1138823) (lf 1138823)) (node (lf 91277957943850287122169870) (lf 14362001448) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 8707854109071898132620) (lf 9150593979034708475980) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 62129856913489) (lf 8560226095687728234544) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 42334217805837) (lf 864790095440904244) (lf 42334217805837) (lf 42334217805837)) (node (lf 134702591025331) (lf 8265060173910305767468) (lf 134702591025331) (lf 134702591025331)) (node (lf 9076798001593970114710) (lf 6051171642093026263048) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 9298276040562678857908)) (node (node (lf 5838659591) (lf 16643981347) (lf 5838659591) (lf 5838659591)) (node (lf 4094074909) (lf 8265105211006091182126) (lf 4094074909) (lf 4094074909)) (node (lf 1892547) (lf 8707502790911056789516) (lf 1892547) (lf 1892547)) (lf 3187075)) (node (node (lf 31338833174565) (lf 9371864809538799108124) (lf 31338833174565) (lf 31338833174565)) (node (lf 8486466154191170060422) (lf 9298059838636526469184) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1117024664621449416) (lf 101165002326036) (lf 1117024664621449416) (lf 1117024664621449416)) (lf 3178821))) (node (node (node (lf 9463472261) (lf 10469531676) (lf 9463472261) (lf 9463472261)) (node (lf 8781505959783715651726) (lf 1080987063388209192) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 123159329734856) (lf 136353804124246) (lf 123159329734856) (lf 123159329734856)) (node (lf 132507057660081) (lf 135252279214136) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 122887) (lf 918841539252813888) (lf 122887) (lf 122887)) (node (lf 12819308695) (lf 9150548925446248644652) (lf 12819308695) (lf 12819308695)) (node (lf 6510321749) (lf 6125057697579801018376) (lf 6510321749) (lf 6510321749)) (lf 16712130791)) (node (node (lf 1279072875734867988) (lf 1135024764781297750) (lf 1279072875734867988) (lf 1279072875734867988)) (node (lf 2089151) (lf 7527136372163099492404) (lf 2089151) (lf 2089151)) (node (lf 16443580645) (lf 8707800028486463782924) (lf 16443580645) (lf 16443580645)) (lf 3375385)) (node (node (lf 57728186064937) (lf 11543085096) (lf 57728186064937) (lf 57728186064937)) (node (lf 110514274869385) (lf 9150593972437638709312) (lf 110514274869385) (lf 110514274869385)) (node (lf 68726792429645) (lf 101165136543766) (lf 68726792429645) (lf 68726792429645)) (lf 3391829))) (node (node (node (lf 11208302727) (lf 112163272884264) (lf 11208302727) (lf 11208302727)) (node (lf 62126769446953) (lf 7895990184446622285868) (lf 62126769446953) (lf 62126769446953)) (node (lf 64327135043605) (lf 8855446078252865290324) (lf 64327135043605) (lf 64327135043605)) (node (lf 2007157) (lf 8560226107782356140102) (lf 2007157) (lf 2007157))) (node (node (lf 5436219401) (lf 1080973874818842696) (lf 5436219401) (lf 5436219401)) (node (lf 1107989974287171734) (lf 7379562416274619760686) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 14832803997) (lf 96766150443016) (lf 14832803997) (lf 14832803997)) (lf 136905775554793)) (node (node (lf 15033958556) (lf 1144052856904466556) (lf 15033958556) (lf 15033958556)) (node (lf 614467) (lf 9150503893848021368884) (lf 614467) (lf 614467)) (node (lf 7986798631) (lf 6125057700878335901710) (lf 7986798631) (lf 7986798631)) (lf 3178789)) (node (node (lf 59926672416811) (lf 1144009971319816232) (lf 59926672416811) (lf 59926672416811)) (node (lf 13758980235) (lf 138551887888456) (lf 13758980235) (lf 13758980235)) (node (lf 139104127590573) (lf 9002839860469435924516) (lf 139104127590573) (lf 139104127590573)) (lf 3440993))) (node (node (node (lf 109960357789828) (lf 864786796906020910) (lf 109960357789828) (lf 109960357789828)) (node (lf 16308936883) (lf 105564659515436) (lf 16308936883) (lf 16308936883)) (node (lf 65426780905495) (lf 9372081019704308629600) (lf 65426780905495) (lf 65426780905495)) (node (lf 134706483601589) (lf 134154378182736) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 83418980840616371454885892) (lf 1135019269370642508) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 136352328261812) (lf 8265060175009817395246) (lf 136352328261812) (lf 136352328261812)) (node (lf 1585320401457348688) (lf 127552476479496) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 139104597410012)) (node (node (lf 125906229502117) (lf 9297942725255005323292) (lf 125906229502117) (lf 125906229502117)) (node (lf 125908377247941) (lf 9298122882434240004148) (lf 125908377247941) (lf 125908377247941)) (node (lf 66528037642313) (lf 8781532962685419290638) (lf 66528037642313) (lf 66528037642313)) (lf 3195187)) (node (node (lf 97318390243469) (lf 1116998268757737512) (lf 97318390243469) (lf 97318390243469)) (node (lf 100344827939109294114947084) (lf 131955086458956) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 132507192090799) (lf 8560226090190170095654) (lf 132507192090799) (lf 132507192090799)) (lf 3309935)))) (node (node (node (node (lf 1204363) (lf 3506557) (lf 1204363) (lf 1204363)) (node (lf 105015240155303) (lf 16912449576) (lf 105015240155303) (lf 105015240155303)) (node (lf 5436448841) (lf 9298239989218691383372) (lf 5436448841) (lf 5436448841)) (node (lf 62129722695729) (lf 129754184122416) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 95118293049477) (lf 918833285130903604) (lf 95118293049477) (lf 95118293049477)) (node (lf 134702591025317) (lf 116559775957036) (lf 134702591025317) (lf 134702591025317)) (node (lf 778323) (lf 7674485120582419595272) (lf 778323) (lf 778323)) (lf 69827109511255)) (node (node (lf 1543675913) (lf 16912449603) (lf 1543675913) (lf 1543675913)) (node (lf 8389107741) (lf 9371909855430677545006) (lf 8389107741) (lf 8389107741)) (node (lf 1925283) (lf 81373255860236) (lf 1925283) (lf 1925283)) (lf 3416479)) (node (node (lf 26940786663433) (lf 136349911810076) (lf 26940786663433) (lf 26940786663433)) (node (lf 57729259987013) (lf 7896125303430559924288) (lf 57729259987013) (lf 57729259987013)) (node (lf 15906726091) (lf 1212436) (lf 15906726091) (lf 15906726091)) (lf 3211591))) (node (node (node (lf 10000375941) (lf 963856087936163868) (lf 10000375941) (lf 10000375941)) (node (lf 26941189365801) (lf 1117024657037197352) (lf 26941189365801) (lf 26941189365801)) (node (lf 1080987069898653896) (lf 136354475212896) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 8892402629997261095088) (lf 134152767569976) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 95667109314694) (lf 13087801408) (lf 95667109314694) (lf 95667109314694)) (node (lf 16577405079) (lf 9150593961442522431532) (lf 16577405079) (lf 16577405079)) (node (lf 6241820749) (lf 8560027915313891016712) (lf 6241820749) (lf 6241820749)) (lf 16577880279)) (node (node (lf 14832345229) (lf 1135030259721961539) (lf 14832345229) (lf 14832345229)) (node (lf 11806208975238779568176) (lf 7527172400960118521908) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 15906676933) (lf 1146892) (lf 15906676933) (lf 15906676933)) (lf 3375389)) (node (node (lf 89464347826477860678582280) (lf 1116987273641295912) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 128107132035269) (lf 9372081002112122585152) (lf 128107132035269) (lf 128107132035269)) (node (lf 132507057873101) (lf 114359276273686) (lf 132507057873101) (lf 132507057873101)) (lf 3408215))) (node (node (node (lf 13355835527) (lf 138549404860456) (lf 13355835527) (lf 13355835527)) (node (lf 132503030849709) (lf 9297942734051098345516) (lf 132503030849709) (lf 132503030849709)) (node (lf 12544308438262509764628) (lf 8855446079352376918102) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 68727597867093) (lf 134153707094086) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1225023082331226120) (lf 13690830883) (lf 1225023082331226120) (lf 1225023082331226120)) (node (lf 66524816023605) (lf 9371810776238875213870) (lf 66524816023605) (lf 66524816023605)) (node (lf 1826911) (lf 8560117987306438590472) (lf 1826911) (lf 1826911)) (lf 136905708437736)) (node (node (lf 417827) (lf 954848888546983964) (lf 417827) (lf 417827)) (node (lf 1663171) (lf 117659824472116) (lf 1663171) (lf 1663171)) (node (lf 15638257863) (lf 6494001589552452780046) (lf 15638257863) (lf 15638257863)) (lf 3309863)) (node (node (lf 59926403915789) (lf 12080021544) (lf 59926403915789) (lf 59926403915789)) (node (lf 44535388921925) (lf 9298113886230101524552) (lf 44535388921925) (lf 44535388921925)) (node (lf 9298240007368016167084) (lf 127554355527716) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 3539297))) (node (node (node (lf 1006739467) (lf 11677491246) (lf 1006739467) (lf 1006739467)) (node (lf 1482805) (lf 9371810775139363586092) (lf 1482805) (lf 1482805)) (node (lf 12618104422856248573974) (lf 6051162634893771505672) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 136905641205973) (lf 1949806) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 117108525670533) (lf 14228414548) (lf 117108525670533) (lf 117108525670533)) (node (lf 516139) (lf 117659421818926) (lf 516139) (lf 516139)) (node (lf 193520556802128) (lf 127552476479496) (lf 193520556802128) (lf 193520556802128)) (lf 139104597410012)) (node (node (lf 1026915284114751620) (lf 98966515908636) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 8412634141899923931268) (lf 9298167918430513791028) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 136905372803303) (lf 8707800029585975410702) (lf 136905372803303) (lf 136905372803303)) (lf 3506485)) (node (node (lf 792728653582860428) (lf 963880277192015912) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 130306155323595) (lf 7896161338824648720460) (lf 130306155323595) (lf 130306155323595)) (node (lf 140203773485231) (lf 127554489745446) (lf 140203773485231) (lf 140203773485231)) (lf 3482023)))) (node (node (node (node (lf 1597587) (lf 3408255) (lf 1597587) (lf 1597587)) (node (lf 131403519221903) (lf 1117009263874179112) (lf 131403519221903) (lf 131403519221903)) (node (lf 6510223433) (lf 9372081008709192351820) (lf 6510223433) (lf 6510223433)) (node (lf 132507192107241) (lf 129754184122416) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 774704907278172292) (lf 13087703092) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 1098979476296319140) (lf 136350985551916) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 1827037) (lf 6493920521460625080328) (lf 1827037) (lf 1827037)) (lf 13798705064518622167126)) (node (node (lf 1261038683465875464) (lf 17047249022) (lf 1261038683465875464) (lf 1261038683465875464)) (node (lf 8523358271) (lf 9371954891426951331886) (lf 8523358271) (lf 8523358271)) (node (lf 8929278100447367282850) (lf 96766418878476) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3547567)) (node (node (lf 57727112241161) (lf 9298167905236374257692) (lf 57727112241161) (lf 57727112241161)) (node (lf 57729259986953) (lf 116561118134336) (lf 57729259986953) (lf 57729259986953)) (node (lf 1071986469458493610) (lf 6789149499130388987926) (lf 1071986469458493610) (lf 1071986469458493610)) (lf 3244363))) (node (node (node (lf 13221666949) (lf 1144021518205829148) (lf 13221666949) (lf 13221666949)) (node (lf 4362477615) (lf 1144050653250650152) (lf 4362477615) (lf 4362477615)) (node (lf 14430150867) (lf 138554572243056) (lf 14430150867) (lf 14430150867)) (node (lf 1990771) (lf 8560226106682844512324) (lf 1990771) (lf 1990771))) (node (node (lf 3288457229) (lf 1135012670153392192) (lf 3288457229) (lf 3288457229)) (node (lf 12819161239) (lf 9372062976718496792620) (lf 12819161239) (lf 12819161239)) (node (lf 6241755165) (lf 7674593206973476683784) (lf 6241755165) (lf 6241755165)) (lf 16577781975)) (node (node (lf 157236471513110) (lf 1117024662070427760) (lf 157236471513110) (lf 157236471513110)) (node (lf 1441187619047669808) (lf 8265042163909842763828) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 15369543845) (lf 6789068429939049660430) (lf 15369543845) (lf 15369543845)) (lf 3490077)) (node (node (lf 7181017131) (lf 900815587817930792) (lf 7181017131) (lf 7181017131)) (node (lf 936859236700815496) (lf 8855355999663247949896) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 130307900154029) (lf 6494001601647080685604) (lf 130307900154029) (lf 130307900154029)) (lf 3359067))) (node (node (node (lf 7305658333200028598407) (lf 864785697394393132) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 131953275027628) (lf 98967589650476) (lf 131953275027628) (lf 131953275027628)) (node (lf 134704470204565) (lf 9372026971011221946454) (lf 134704470204565) (lf 134704470204565)) (node (lf 68727329169461) (lf 9076870049835984470086) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 12013707411) (lf 954875276826345539) (lf 12013707411) (lf 12013707411)) (node (lf 4362543145) (lf 7896107279136445759534) (lf 4362543145) (lf 4362543145)) (node (lf 8523604055) (lf 107761266884616) (lf 8523604055) (lf 8523604055)) (lf 136905708339384)) (node (node (lf 1466531) (lf 94568469331996) (lf 1466531) (lf 1466531)) (node (lf 55531042086981) (lf 138550545711156) (lf 55531042086981) (lf 55531042086981)) (node (lf 16040911015) (lf 7674638246268285353998) (lf 16040911015) (lf 16040911015)) (lf 3391789)) (node (node (lf 90673421238059478307651596) (lf 1116991671687872552) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 59928820162629) (lf 9150593976835685220424) (lf 59928820162629) (lf 59928820162629)) (node (lf 9298240007367613317292) (lf 6789194543922755797030) (lf 9298240007367613317292) (lf 9298240007367613317292)) (lf 3260771))) (node (node (node (lf 11476787339) (lf 963877534318641198) (lf 11476787339) (lf 11476787339)) (node (lf 64324987412501) (lf 7896107278036934131756) (lf 64324987412501) (lf 64324987412501)) (node (lf 135804653068487) (lf 7231754255613330292744) (lf 135804653068487) (lf 135804653068487)) (node (lf 139104664461493) (lf 130857453863016) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 954848892909928580) (lf 14362632278) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1564843) (lf 138550143057966) (lf 1564843) (lf 1564843)) (node (lf 106994141370981130044981282) (lf 5460875833932270125068) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 14093884494345342271550)) (node (node (lf 88859811084653856798556166) (lf 7527172387765978988572) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12027736542807803314182) (lf 9298276004821570879540) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 132506789388489) (lf 130851414065166) (lf 132506789388489) (lf 132506789388489)) (lf 3350935)) (node (node (lf 1062946280693858444) (lf 1135017065582231592) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 130306155323589) (lf 9298113888429124780108) (lf 130306155323589) (lf 130306155323589)) (node (lf 1080995317913796782) (lf 8560118009296671146032) (lf 1080995317913796782) (lf 1080995317913796782)) (lf 3277175))))) (node (node (node (node (node (lf 1204357) (lf 3187075) (lf 1204357) (lf 1204357)) (node (lf 61026184060943) (lf 1135019264605519912) (lf 61026184060943) (lf 61026184060943)) (node (lf 8707854109071898132676) (lf 9298122895628379537484) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 62129856946281) (lf 8560181059691454447664) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 3020136461) (lf 1135014320159031342) (lf 3020136461) (lf 3020136461)) (node (lf 93091568025198314593222676) (lf 9371846803936382615596) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 1108007568553951382) (lf 76974940848136) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 9298276040563618382004)) (node (node (lf 188435) (lf 16107462768) (lf 188435) (lf 188435)) (node (lf 4362575901) (lf 9150539919346505515054) (lf 4362575901) (lf 4362575901)) (node (lf 1876131) (lf 7674485122781442850828) (lf 1876131) (lf 1876131)) (lf 140203706269886)) (node (node (lf 127005338427527) (lf 7896125283639350624284) (lf 127005338427527) (lf 127005338427527)) (node (lf 1035945575462789314) (lf 7896107289032050409536) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 1080992019110461640) (lf 7674638249566820237332) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3506497))) (node (node (node (lf 4630618117) (lf 900827138327379996) (lf 4630618117) (lf 4630618117)) (node (lf 7010555477762724118670) (lf 1117010363385823272) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 132505178579145) (lf 139652204838996) (lf 132505178579145) (lf 132505178579145)) (node (lf 132507191877809) (lf 114361557975096) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 918828892453707908) (lf 1144013272338382900) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 12416606359) (lf 9371900847131911159852) (lf 12416606359) (lf 12416606359)) (node (lf 1728715) (lf 6789077433839769534472) (lf 1728715) (lf 1728715)) (lf 140204444672215)) (node (node (lf 1286173) (lf 1144030864524427348) (lf 1286173) (lf 1286173)) (node (lf 12953575599) (lf 9372062977818008420398) (lf 12953575599) (lf 12953575599)) (node (lf 7852564517) (lf 107761535320076) (lf 7852564517) (lf 7852564517)) (lf 3490065)) (node (node (lf 57728185999397) (lf 864785690750451752) (lf 57728185999397) (lf 57728185999397)) (node (lf 12101532530700077006856) (lf 138551351017536) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 68727060930637) (lf 96767089967126) (lf 68727060930637) (lf 68727060930637)) (lf 3178833))) (node (node (node (lf 4765048839) (lf 105564055535656) (lf 4765048839) (lf 4765048839)) (node (lf 62126769446957) (lf 7527055302971760164908) (lf 62126769446957) (lf 62126769446957)) (node (lf 16309182611) (lf 8855401042256591503444) (lf 16309182611) (lf 16309182611)) (node (lf 16577880275) (lf 135253084520516) (lf 16577880275) (lf 16577880275))) (node (node (lf 3288440841) (lf 13422362691) (lf 3288440841) (lf 3288440841)) (node (lf 1107989974287270054) (lf 7896017207143898185774) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 15101304989) (lf 7231916385199915925512) (lf 15101304989) (lf 15101304989)) (lf 66528440295481)) (node (node (lf 1835164) (lf 1144050655733727352) (lf 1835164) (lf 1835164)) (node (lf 106115624272048) (lf 7822338320538517733428) (lf 106115624272048) (lf 106115624272048)) (node (lf 7986864231) (lf 82472901722126) (lf 7986864231) (lf 7986864231)) (lf 3473695)) (node (node (lf 15772016811) (lf 1080959575597105192) (lf 15772016811) (lf 15772016811)) (node (lf 7181279307) (lf 123158724870216) (lf 7181279307) (lf 7181279307)) (node (lf 139104396091565) (lf 96768029491236) (lf 139104396091565) (lf 139104396091565)) (lf 3318163))) (node (node (node (lf 4899282953) (lf 1135014320024813612) (lf 4899282953) (lf 4899282953)) (node (lf 11289920812058490978322) (lf 9371756731943835041836) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 9003002017000365523092) (lf 9372026976508780085344) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 136905641320629) (lf 127557308317776) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 5704491029) (lf 1008918479804039244) (lf 5704491029) (lf 5704491029)) (node (lf 16711622837) (lf 9371846805035894243374) (lf 16711622837) (lf 16711622837)) (node (lf 17114587351) (lf 8560226073697495678984) (lf 17114587351) (lf 17114587351)) (lf 1711436585662906428)) (node (node (lf 88255274378863047984037892) (lf 95667980976156) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 125907840344261) (lf 8265105214304626065460) (lf 125907840344261) (lf 125907840344261)) (node (lf 1908841) (lf 7674674275065304383502) (lf 1908841) (lf 1908841)) (lf 3408175)) (node (node (lf 95119232770189) (lf 963875879145439272) (lf 95119232770189) (lf 95119232770189)) (node (lf 100344827939109294114947140) (lf 116561923440716) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 13503521126143666995246) (lf 101166210285606) (lf 13503521126143666995246) (lf 13503521126143666995246)) (lf 3211631)))) (node (node (node (node (lf 1204359) (lf 3416479) (lf 1204359) (lf 1204359)) (node (lf 97318524510375) (lf 15033172008) (lf 97318524510375) (lf 97318524510375)) (node (lf 8707854107422429315212) (lf 9298167931624653324364) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 62129856913457) (lf 8707800048277673082928) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 95118293049483) (lf 900818886352863267) (lf 95118293049483) (lf 95118293049483)) (node (lf 99517816152213) (lf 8855355984270085161004) (lf 99517816152213) (lf 99517816152213)) (node (lf 778333) (lf 6124958618387998687240) (lf 778333) (lf 778333)) (lf 2023543)) (node (node (lf 14429642899) (lf 16643981379) (lf 14429642899) (lf 14429642899)) (node (lf 8389107765) (lf 8855401021365870575662) (lf 8389107765) (lf 8389107765)) (node (lf 1892515) (lf 78074720927756) (lf 1892515) (lf 1892515)) (lf 3293443)) (node (node (lf 22542605918217) (lf 116558702215196) (lf 22542605918217) (lf 22542605918217)) (node (lf 1035945575395639430) (lf 9371846814931498893376) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7449976939) (lf 114359142055956) (lf 7449976939) (lf 7449976939)) (lf 3195205))) (node (node (node (lf 10000343173) (lf 13087506460) (lf 10000343173) (lf 10000343173)) (node (lf 8781505959783715618958) (lf 1117015860944044072) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 131955422757064) (lf 138552827412566) (lf 131955422757064) (lf 131955422757064)) (node (lf 132506789224625) (lf 1507384) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 385039) (lf 12885426211) (lf 385039) (lf 385039)) (node (lf 16577454265) (lf 9298122878036193493036) (lf 16577454265) (lf 16577454265)) (node (lf 6510321741) (lf 6493992579054663139336) (lf 6510321741) (lf 6510321741)) (lf 16712130775)) (node (node (lf 1279072875734867980) (lf 1135024766928781398) (lf 1279072875734867980) (lf 1279072875734867980)) (node (lf 17114325167) (lf 105565196386356) (lf 17114325167) (lf 17114325167)) (node (lf 15638241477) (lf 9002947933666353479692) (lf 15638241477) (lf 15638241477)) (lf 3408153)) (node (node (lf 57727649128457) (lf 963864884028997672) (lf 57727649128457) (lf 57727649128457)) (node (lf 128107132035271) (lf 9298167925027583557696) (lf 128107132035271) (lf 128107132035271)) (node (lf 68726792429613) (lf 107762206408726) (lf 68726792429613) (lf 68726792429613)) (lf 3424597))) (node (node (node (lf 13355786375) (lf 1597480) (lf 13355786375) (lf 13355786375)) (node (lf 7583703081) (lf 8264925065921484406828) (lf 7583703081) (lf 7583703081)) (node (lf 12544308438262509879364) (lf 9150593983432754987092) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 68727597867123) (lf 8707800060372300988486) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 1225005487863463944) (lf 1117002671837872200) (lf 1225005487863463944) (lf 1225005487863463944)) (node (lf 1107989973884518550) (lf 7527136368864564609070) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 16980353229) (lf 8560081958509419560968) (lf 16980353229) (lf 16980353229)) (lf 136905775554745)) (node (node (lf 303139) (lf 783712100156768284) (lf 303139) (lf 303139)) (node (lf 680003) (lf 9298077846437966217268) (lf 680003) (lf 680003)) (node (lf 6912794663) (lf 6493992582353198022670) (lf 6912794663) (lf 6912794663)) (lf 3195173)) (node (node (lf 24741897609229) (lf 864790088797028392) (lf 24741897609229) (lf 24741897609229)) (node (lf 15772246155) (lf 139651399532616) (lf 15772246155) (lf 15772246155)) (node (lf 130307497500845) (lf 101166076067876) (lf 130307497500845) (lf 130307497500845)) (lf 3473761))) (node (node (node (lf 109960357789828) (lf 900827139535339566) (lf 109960357789828) (lf 109960357789828)) (node (lf 1466515) (lf 8265006130714777223212) (lf 1466515) (lf 1466515)) (node (lf 12618104422856248672326) (lf 9372081028500401651824) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 139104933028069) (lf 135253889826896) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 99516339626131) (lf 1144026466477916236) (lf 99516339626131) (lf 99516339626131)) (node (lf 516157) (lf 9150503890549486485550) (lf 516157) (lf 516157)) (node (lf 193520556818524) (lf 129751499767816) (lf 193520556818524) (lf 193520556818524)) (lf 16980541676)) (node (node (lf 125906229436549) (lf 9371729701549977747484) (lf 125906229436549) (lf 125906229436549)) (node (lf 117111747289221) (lf 9371909858729212428340) (lf 117111747289221) (lf 117111747289221)) (node (lf 66528037642281) (lf 108861181181966) (lf 66528037642281) (lf 66528037642281)) (lf 3277107)) (node (node (lf 130304007577765) (lf 1144019866924613672) (lf 130304007577765) (lf 130304007577765)) (node (lf 100344827939107644646129676) (lf 136353133035596) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 140203907735783) (lf 114360350015526) (lf 140203907735783) (lf 140203907735783)) (lf 3375473)))) (node (node (node (node (lf 1335435) (lf 3539325) (lf 1335435) (lf 1335435)) (node (lf 97318524477583) (lf 17046683688) (lf 97318524477583) (lf 97318524477583)) (node (lf 62128917192781) (lf 9372026965513663807564) (lf 62128917192781) (lf 62128917192781)) (node (lf 13577312605488510795824) (lf 134152230699056) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 112710479093893) (lf 12080021539) (lf 112710479093893) (lf 112710479093893)) (node (lf 134702591025301) (lf 117659287601196) (lf 134702591025301) (lf 134702591025301)) (node (lf 778315) (lf 78074452492296) (lf 778315) (lf 778315)) (lf 66528440279127)) (node (node (lf 3825393685) (lf 16913031292) (lf 3825393685) (lf 3825393685)) (node (lf 1564735) (lf 8855446057362144362542) (lf 1564735) (lf 1564735)) (node (lf 1990851) (lf 6493992581253686394892) (lf 1990851) (lf 1990851)) (lf 3449251)) (node (node (lf 57727649128487) (lf 138548935098396) (lf 57727649128487) (lf 57727649128487)) (node (lf 40136939708425) (lf 9150503900445091135552) (lf 40136939708425) (lf 40136939708425)) (node (lf 15906726059) (lf 134150351650836) (lf 15906726059) (lf 15906726059)) (lf 3293511))) (node (node (node (lf 11074117765) (lf 1116978477548462108) (lf 11074117765) (lf 11074117765)) (node (lf 35737416622125) (lf 1135039055815114792) (lf 35737416622125) (lf 35737416622125)) (node (lf 1728595) (lf 138553498501216) (lf 1728595) (lf 1728595)) (node (lf 1085498367919390896) (lf 7674737355146901635140) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 11678113930) (lf 954868679756505152) (lf 11678113930) (lf 11678113930)) (node (lf 12013854871) (lf 9298167914032467279916) (lf 12013854871) (lf 12013854871)) (node (lf 8389369941) (lf 90169080578056) (lf 8389369941) (lf 8389369941)) (lf 140204310323415)) (node (node (lf 120956816359564) (lf 1144037461594194016) (lf 120956816359564) (lf 120956816359564)) (node (lf 11806208975238779568176) (lf 109963242962996) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 15906676901) (lf 129751768203276) (lf 15906676901) (lf 15906676901)) (lf 3391773)) (node (node (lf 89464347826477860678565896) (lf 1135001672419213352) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 128106595131529) (lf 112163608428616) (lf 128106595131529) (lf 128106595131529)) (node (lf 132507057873069) (lf 134150485868566) (lf 132507057873069) (lf 132507057873069)) (lf 3424599))) (node (node (node (lf 11208417415) (lf 138551552344104) (lf 11208417415) (lf 11208417415)) (node (lf 132504104607919) (lf 9371729710346070769708) (lf 132504104607919) (lf 132504104607919)) (node (lf 134704470319301) (lf 9150593984532266614870) (lf 134704470319301) (lf 134704470319301)) (node (lf 68727597867061) (lf 135253218738246) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 1225023082331209736) (lf 13691543628) (lf 1225023082331209736) (lf 1225023082331209736)) (node (lf 3825639465) (lf 7527172397661583638574) (lf 3825639465) (lf 3825639465)) (node (lf 6510338135) (lf 101164197019656) (lf 6510338135) (lf 6510338135)) (lf 1121531563521933496)) (node (node (lf 1351843) (lf 1116978477548240924) (lf 1351843) (lf 1351843)) (node (lf 1728707) (lf 123157382692916) (lf 1728707) (lf 1728707)) (node (lf 15638257831) (lf 7674593210272011567118) (lf 15638257831) (lf 15638257831)) (lf 3326247)) (node (node (lf 90671650296583557193433100) (lf 954862082686615592) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 59928820162635) (lf 9371900862525073948744) (lf 59928820162635) (lf 59928820162635)) (node (lf 8855504637150434525356) (lf 135250937036836) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 3162467))) (node (node (node (lf 9597722763) (lf 13087653934) (lf 9597722763) (lf 9597722763)) (node (lf 31339638579237) (lf 7527172396562072010796) (lf 31339638579237) (lf 31339638579237)) (node (lf 135804116164807) (lf 6124949611188743929864) (lf 135804116164807) (lf 135804116164807)) (node (lf 136905641205941) (lf 135256305746036) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 117110136348821) (lf 14227767363) (lf 117110136348821) (lf 117110136348821)) (node (lf 417835) (lf 123156980039726) (lf 417835) (lf 417835)) (node (lf 15101321425) (lf 129751499767816) (lf 15101321425) (lf 15101321425)) (lf 2089087)) (node (node (lf 1026919682161262724) (lf 8264952078723155656732) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 8412670170696942895236) (lf 9371954894725486215220) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 132506789404873) (lf 8781587005880947834894) (lf 132506789404873) (lf 132506789404873)) (lf 3359035)) (node (node (lf 1062946280693907620) (lf 1008916274136809512) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 130305886871749) (lf 8265096220299510841420) (lf 130305886871749) (lf 130305886871749)) (node (lf 140203773452463) (lf 130853024677926) (lf 140203773452463) (lf 140203773452463)) (lf 3277173)))) (node (node (node (node (lf 7158066364012550996100) (lf 3441023) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 96218744414351) (lf 1135023662652096552) (lf 96218744414351) (lf 96218744414351)) (node (lf 7583965257) (lf 117661971955796) (lf 7583965257) (lf 7583965257)) (node (lf 132507192107217) (lf 130853695766576) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 918820095354028164) (lf 954862087988478004) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 1098979476296319124) (lf 138550008840236) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 1810643) (lf 6789068426640514777096) (lf 1810643) (lf 1810643)) (lf 140204444672243)) (node (node (lf 153933104447496) (lf 1008922877850550356) (lf 153933104447496) (lf 153933104447496)) (node (lf 516143) (lf 9150666020136072118318) (lf 516143) (lf 516143)) (node (lf 7047258181) (lf 96766418878476) (lf 7047258181) (lf 7047258181)) (lf 3383707)) (node (node (lf 31339370061861) (lf 9371954881531346681884) (lf 31339370061861) (lf 31339370061861)) (node (lf 57729796874309) (lf 117660629778496) (lf 57729796874309) (lf 57729796874309)) (node (lf 1941613) (lf 8560036930209727168534) (lf 1941613) (lf 1941613)) (lf 3293515))) (node (node (node (lf 13221798021) (lf 94568939094056) (lf 13221798021) (lf 13221798021)) (node (lf 7583703087) (lf 1144052852273938472) (lf 7583703087) (lf 7583703087)) (node (lf 16309199059) (lf 139654083887216) (lf 16309199059) (lf 16309199059)) (node (lf 7986913395) (lf 8707800059272789360708) (lf 7986913395) (lf 7986913395))) (node (node (lf 5435940877) (lf 1144019869408149568) (lf 5435940877) (lf 5435940877)) (node (lf 16577454247) (lf 9372080991117006307372) (lf 16577454247) (lf 16577454247)) (node (lf 8389369885) (lf 91268592222216) (lf 8389369885) (lf 8389369885)) (lf 9372063017957968363734)) (node (node (lf 157236471513102) (lf 1135039060579942512) (lf 157236471513102) (lf 157236471513102)) (node (lf 1441187618913452080) (lf 8855337974269622157364) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 9003074085041038983332) (lf 7674512145478718750734) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3522845)) (node (node (lf 11745468587) (lf 918829986595848232) (lf 11745468587) (lf 11745468587)) (node (lf 8560226109437932765320) (lf 9298077857433082495048) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 139104396091621) (lf 6789149506826970382372) (lf 139104396091621) (lf 139104396091621)) (lf 3391835))) (node (node (node (lf 1122313) (lf 900827139401121836) (lf 1122313) (lf 1122313)) (node (lf 1080969475564880044) (lf 7896017206044386557996) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 1098999269653364932) (lf 9298276023513268551766) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 112434676557187077582389300) (lf 127557308317776) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 12013723795) (lf 954875284275494988) (lf 12013723795) (lf 12013723795)) (node (lf 66524816023593) (lf 8265042160611307880494) (lf 66524816023593) (lf 66524816023593)) (node (lf 778327) (lf 7674737322161552801800) (lf 778327) (lf 778327)) (lf 136905574121656)) (node (node (lf 1351717) (lf 7895981168451274506268) (lf 1351717) (lf 1351717)) (node (lf 46734412128261) (lf 139650057355316) (lf 46734412128261) (lf 46734412128261)) (node (lf 16577781959) (lf 96766553096206) (lf 16577781959) (lf 16577781959)) (lf 3440941)) (node (node (lf 90673421238059478307602444) (lf 1135006070465789992) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 44535388872717) (lf 9298167929425630068808) (lf 44535388872717) (lf 44535388872717)) (node (lf 1957999) (lf 7674638259462424887334) (lf 1957999) (lf 1957999)) (lf 3309923))) (node (node (node (lf 13624500363) (lf 1080959579020197934) (lf 13624500363) (lf 13624500363)) (node (lf 64324987297813) (lf 8265042159511796252716) (lf 64324987297813) (lf 64324987297813)) (node (lf 135804653068439) (lf 7674476113383164837896) (lf 135804653068439) (lf 135804653068439)) (node (lf 139104664330421) (lf 135255500439656) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 954862087519248530) (lf 14362001475) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 1466539) (lf 139649654702126) (lf 1466539) (lf 1466539)) (node (lf 1892581) (lf 6051171644292049518604) (lf 1892581) (lf 1892581)) (lf 140204310388959)) (node (node (lf 10847144904496058220550) (lf 109961632350236) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 127008023060679) (lf 9372062981116543303732) (lf 127008023060679) (lf 127008023060679)) (node (lf 136904835899593) (lf 135249460641806) (lf 136904835899593) (lf 136904835899593)) (lf 3375425)) (node (node (lf 1433647) (lf 1144024264971190312) (lf 1433647) (lf 1433647)) (node (lf 114912724033677) (lf 9371900864724097204300) (lf 114912724033677) (lf 114912724033677)) (node (lf 1144046262788374702) (lf 7305793455477668479024) (lf 1144046262788374702) (lf 1144046262788374702)) (lf 3408249))))))
set_option maxRecDepth 524288 in
private def p30270 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1340354fe384c23a741314fe1809601aa74fc32b1d3d1d5e3be87569fbf00bc7ac4fdd879a10327edc2a506013f66035800501691eb640787ac9f8707c4131436386920d8a0bfc15102fd3ebe2cb8fae82fb05447e1820902f93f5e09880fa9fab01547744fd38b2a12a2772c1eb060111f602d8ee488ef11f423b47d98bce13f43f388090fb13f4626484629e5313647944fcf824e3f3619881448fd31fec3f4477790361ddc17c4fcb868a098a2c1c5550b053f2610983009f8f190435f4fc58a56164c30e85d69f8715241be4fc18a2217f21c5c3530aaa0ecc1c544698d5e0b2a232c465093e11a27dfc6af09110dde1a883769f7b00bc0354fbb8a0217f27dcc5530b093ede25384a509053ed6016806a85170a2c1804fb3826205127d8c2171e39160e297858288ef11dc2544faf8422079403e81c88d3f1a7c28e42bf85720afc1804fad8756161a7d5c2a7055a0c023c8cf530bad1c4638887909f5300d4098807903c602727d3c5930bad160e1d585829f4b164c2fe4fa38c3a15442fe4fa18c3a3be23cbc7270e851d560e3830082fb1e5c3aa817c8f2b1e3c3ca47558f8e1d527cfc4a5080d3e760f884050141122e288860289131224251848a9deb016c77a4f9b887a121a7b5c6410a721472300c3510c010b3601a81311ed50b2e16582fb05993e6629686d30b113e5e0018112870f0d4c1c34f9580aa0e2a7c9c6f91f233a2409e4f8f86120c0c1828a649f1b12747c5c32d0e093e26016806b001a02827c3c6a908b52cc60ab803702e11a3617182dd16611a1e06d80fa8bbb1a3428186868bb3177428085d89f0b109426184109f0712ec0458f3d0b6207747c0c8130ec31fd43b04f7f837608327bec53d02f101de03b809c9ef70abc15483009a5b022c6964f7986560b127bbc0db02253dd6210841b17d53dce06d81009ee303dc14f4f6f80ee02c27b6c07701410fc619383f09ed701dc04f4f69887e192a7b3c07701653d960ad81c1003d3d8e008851c9ec3153c1bec34b06f91fde3f587f69ebf09a418047a782b2157428e47938f261e9a7aec1bf044d1ebe40187ae901b15442c24715901a1c543e584ee9003204436487178e2e20027adc3090dc90d861a483608f27201c3c94167829e059a7acc04b00d93d5e18786e49eab0d2428f839f06c13d4e0f283009ea3190c2544f4f837e01f40584f4d8cfe1bc2053c0db01f9028e0518005014d3d2e20c80d29e9313241b284089e8f139c35d87049e8b1c0c159822e9e871604213863a9e830ca434f87049e170c647854f3f8cf619a428e4f3d862616c43744f3b861212c426b84f106763ce63e887d30f0d3cde19484e50e0a156426286f30b26040a79ac4e51e650fc60df825304590fae1f5849307e11fc625d85a70fe13cce194870688e711cc3db87449e63133c37941038de21bcc32085330a3903fe12b863280e703fc003810280e301cc00180709e5f00f41b94f2d802a003c0594f2b8b320f421c7c059071d3ca62788f278df63c9674387c89e471f34398c8030e610e3e1a984810abe0e3a790c32f0e113c7e297837088b70cb4381445788ae116c2544f1d82b2155c0c44f1b80fa087c0584f198a5a161278bc14b098e051278ac27106013c4e264840c9e230d4c1d7855507193c3e13482c69aff35fc0584f0d807a0402785c309067535fe00a81128d8f35fc6bd86c71ad13c2621e84a88ff314d420183788e231c443fc447988f212a2783c62f04c11d3e404874e9e0b155477e4f0381ba0c02780c215041e0c021c4c35307113bfe77483c09dfb0d4c1c54ef78ab6158c1144ef586a63bda3a0cef50e813bee2ef822c8e3f1c7c3a04ef98b2617e277bc56307153bd640d87c89de703d4078801e9de3049c0a34eef8a221a12776c4c908c13bae2af8ee986a60e3a773ced909e13b961a98563071d3b6e2e48eda9dc7130c21284089dc319043414edf8986102276ec4c50de51e3e404878e8f67206c3d94edb884e102a3aec80f0eb91c7e38f87c909e13b6674b87ca8f731f4c3dc47b78e2e1eda3a8c7910f8e1d4276bc78f10121f8a76ac657061e1b9a769c063195d3b462b781611b911fce3f986169d9f15642fc4ecd837e08a22c6c4590951162e2c584ff0b193b2e28585110bf13b2627f85010bf13b1e39e88149033020c2cf8ebc8fe7206440d87ee8e331c643f94ea386223a8a762ce8710153ade1868eb69d870b3c760c2ff04613afe0ad815d06013af60df81f89d7709441228a809d73174437a4eb7897e195c3734eb58f120ce2759c7190e4a034a39bc7810e4f203c39b471b8e361c9a3b8c80f0ee13ac61aa835709513abe21c84529d5b10e42394eab85123a72754c25106753a9e071864d08c53a962d481dc9d4712fc750c5a90dd13a7e1348e9d837e0c0274dc4bf02591f5e16a8657066e1b943c4ce970f011d4e25f86e68c0314e41bb45ff8e9a201c3a940b98bfe142430040b7816e003405c471d8e3a1e22386c70d0fae13f23b4c7f50ed11d9640d87649d3310f423147f18c2e1ba43f88e97901e203274ac25106363a4e19d8e91827e3a3e3bf8e8d90361d02745c13f1d1320843a4c7d30e913a1e40d88189d0b206440d877e9d070bd40ee473d8e361cf219fc737101e1c8a19ec33f05de0cf2740c4b3060e04b227ac3cb080d13ce27a848f09e5) (ReplayFast.packedGroup 6 0x8be35384e70e0908ae11782fd04553cf62578ee71e79446e0dd81dca233171420351178be644561978706a1f7195c18985a90dca204440987730ec243ea742ce850df1444e32b865917a944462588ed481c31114070510f893e121a872d0e51021443619184e10df5442e2b782431c3544262738f32a20f0c2c0b082d9050d441629b8174a177038c85d507f8a6641fc2eb510389761ba283ec1bb20f93b461218ed08c8f191c224481f8d92207c37c41419d12050277dc0a91df544066e58e1d21ff14dc0b950fd8d521c123b5c7490ed543ee121816103b243e617b8282a1ef1d9410650f582e643ce29d85370de943c62b78e128ebf12ec79e4337860a43b43c0833705ea0bcc0ee82850ee61d7a876c75d0ee243b2877c5f31f0d43b60ee82f7050943ae33986f09f4f14cc7d350e98bbe1bea873c49508a543963d78452a1c7060c7bc50e18e1e1efa86fc5c30b6e147286ec31d218b137486250db863a1be2853c817214d4366187865d0dcd435e252840ca1ab14d41bb50d38d1e041416550a5896e1b2485286e6a1a31e2437450cf894e1032866c4c50de1432e26290b6a19314e41ba50c7831e37823d8c73f0f61201638e8804a18b1a5437c50c383ea430629b8176a17f15bc127861aa17b10f424250bb8c9a0a7a3f8c41b0fe142e632a8657167142de2e386f28fe71fcc37d4e8b86463a2c37c50b58abe0e1a859c0e5025942c674b8ed4a15f0a8417f81f6a15b10f422f50ab896e195437350a9892e0fb2853c6550ea5207e38b881e889f1ebc2274ec99d9215442c350a58e2e2042851d09b02391ee63dc88209fe7157c7f950a18a7605ca84fc8110e2e1b2a84ec3d10951426e393872ea13300f43fe5097807605c284ac1050d1e0b22849c53102e5424602c83889e97022c0578239027e3d2c847c7250e8d4236298908b806205d27d6c52f1f5942267af8688a10f41bc180508580a2044a841c4e50e09420602a8fe88fd7014c3f5507f8a221a2283ec7770eb607727e0c50b1f8141ee01b8174a0d714f48355069807641a283cc53d007e411a83bc03b0a760a640bb507580720dca839c53d007e0de2795c07b1e5541c60e48300a0df166c0e4506d852a05da835c03f06ed1f161d487c49eab00f47aa47c580721f123cec3ed0f4a1e72834c53120cf0a4c0bb506580b23c12831c52906c1416e2aa905aa0c30f2c2ce505f8aaa161a82ec2690591416e1d78f94a0b3158c0c4505783c20c0276bc3611dae15ca82ac7af0f3d414e29d8176a0a309a419582c8a09f1274243504d89fe3bf2825c53102e9412601881fca08f06240bb8e9f02e9411629e8176a08718bc2c350418a7a05d281fc1ed02e90e2e027838aa07b00c40b84dd7806201aa208c0150201102e20584a108211fae11287ea9b37375c6cd48099012201a81dc6630a3940e61a2814aa06f07ac81ac597204140ce1928346a06313bc3bc87caa05f09a414d502d8ac20622815c2711ed140a60e3851ca04f11741bc50258a12174a811c59b204301e40e447fb8ab21fea80fc5510a5618742c2501d8a56161280dc1451e2e04da80cc52b1f71405e0f88630a02b14b42a986cd0b0935fe0258d7ea0270cb4180501189d6051a807c4c50dd94036275814a9d031c9c740500b80963dda804c55b1dd135fe6bf806aa00f13042304807804e201a802c52f06e93ff62a986d10b113fc6019804f00d9375e2368dd69f07154c3668fc69ed7118425384089eab11743004f45809e0e2279bc3cd01013b0e1958ec29d9714ac30e85869d4b012c7ac8d7f800e044a404ced710111f8e404851f00521f8c3c7836290373a3409e480f8a860df2404c51f0ae5201e1ef8f5490071b7c32086dc8ffb14d41ba47fb9d961afa3fac2190fd715740c447e18ac60e323c8c5330f211f7e25984ee8fbb0cb47a247db806a3fc20bec54902f91f4e1898f828fa301446bf47c786263a923e2c3511ff91f0e024806a8f170d447b541819e6e3cd20b4c14f02d105460a881808e971e2c3a5473f8f161cfa394c78b0e511df63e987d08e671f4c39947138efa1c4a3b7c7c70edd1c3e3e3870e8f4b1fd43d2479b8fea1e6a3acc7f50eb11c963fa87248ee7200c3b94779901e1de23b6c80f0ed91e8e40787a28ef7206c3bd443b8fd610ea385c7eb0e151f063f587fc87931fec1e442679012099a000c807000113f63f084fc8f7f1f7c27e47bd8fba13f23d4c7db09f9126e3e2849a8f3f1f0424d479d8f86126a3bdc7bd09351de63df849a88771ea421d43c98f3a0f223b7c79f07910be63bd82f88edb1de417c42678eda099a385c76f04cd000638580008e1f1c3c00047138e260002801c5110ba940062ad83869fff012c7da4f9586a63e527bec1571ef93d860238f609e570d547954f2f86a23cba3fcc3510ff13c7e1a88f1e9e37014c78d41c982b607220c4c15903110f461aa83d082f3055c0bc417782ae05da0b9c15702e505d60ab817486e70d441b9437986a20de21c6c353071911261ab844882e3055c0b84753862a1d4a1bac35106e90dc61a883709f5f056c7d74fb180a63ec27a3c32d1e8d3ae62678eb89ffb0ffc1ba4ffb85fe0bf41634ff9887a120a7fbc29106013fd60268159042e06227f9c04f1df93fc60988fef81f63fb600a809c9fd7013c7f4c55b1df93f9e2c985d29fcb)) (q (ReplayFast.packedGroup 6 0x3aca91fc15d247d3bee8868efb22cd49fe3748ec7233949f624e90d6a4f7104c06a527983860c0293bc16d0cee0a7290cc4e1243148be91780d4a4eb19341515273815e2c5a91cc09b24713ace3c0833a9d27137c74947639d661d1a38dc71b0ec549463269250a4e30c7c09f526f9d2e1ba2935c4bf062a49ac09650a58caa4292936c0f3225547b6057831f23d949ae7638752a4d31d8439d52679ede000c7b651cb83ce472a932c0570311498e341829ea1ef06ec87b91daa4c31d9439a525f81de03cc00f525d8e6e0cea92dc4c924054966747833aa4af0c6c1709163234949561b2840aa4a719347b852518b3e1b92916c0af02713eee12f8d649d4313fc7dd4a8da2062a34750922ca49f193433c86e7096e313229fc5cf0a7d49361b39206a4970bfc814524985fe0a72923c3c307fa0f02922c64d0cf24912136c26d0c95491637286e70b5212dc5525243853a0a7c01d81748f0f1ccc3c352018b522a328f2d201181647945595241a40e48c41bc523f84d6007a91ec6770dad48ee264836523c2117a87bd0f70e6948e62688136a46f45cc15052358e62048a8fac6b923e948ce18081b903b948c6903800300663ba41e1522f8e361e1a916cbf70ebe2a92914c269245148ae1e583cd039148a619786b90d6640a2913c039078940a675f90290601489605b92131ac9488e0bd81b4a443018c06a521f848a479290ec5810c71486e1368300a43302bc09f5217815e2c6290ac3011d7e070c28e5213815e2bda908c063145d483e7f082cea41b3a3c19a520b80720de2904c4010861481e1e283bb009e3ba2902c0bf1a3d3aae0df8eab03e9480e1b28406a40309441228ab2a3ff07dc144c289060147f650c89b11d4312dc75051fb81ee04da8fcc4d1013604dc14981fca3ef17dc28e4f0b847a3c2a8fac6b30a3947362d891cca3e7070c83051f18e3a0ce28f7c75301c6193423251ed89be04fa8f5c31b027d47a604d81f8a3cf17d483051e586121d7c3e9881705ea1c7419d51e38386167281fc037207d47862538406a3bf03dc04d8136a207169c88151dd8496475a8ecc0f723b1476e25f91248a7f0d9c29f51d986ca1192751cea3097e3b1c89251d785ba0cf28eac51d239e061416351d3851e07ea8e8c1fd03f606fc13051cf8d461ab428e51cd811607728e5c131053546fe045913a8bdb17b42f8851ca25b13448964f4b863e3d2a249c4cd237d0f5624983d4a39312b422951598cf245628d6c4cd2359471e26b8eaca29b137c8a65133899e44ca87dc2d921f53a2e2708e8aa1670c348594f9d80723e7221dc34f08751c2e0aa870a84cf055413343c9869a0f223b7c34d0edd45261889148a37713848dd519d862a4672831c02b20c5452e29d914aa1b312dc86c4fad8aaa3eb23ebc3090fad463e29b918ea04f14e48135041807e41028e2c4d30de11f8602d87e09efb00fc7be51c38dea172c2dc84a9088614728e0c3231d1a3a1c27091bb027a1a3c0828486a1f343e40eb5149897a45228dfd1730a6e05dc8dec0f5026d456613480f722b146ee19186f8a1770c5425f87271d2e04b485d8752a37312dc0738315025946de35186ad228d46d626e831d0d2a3a148d44f8b89ca3e2a8d9c4c3085213ea8d8c305048a0cd28d7c4b92249464e25e9192a35b03dc8d5c67908c51f7e26b87dea3530b8419e447388e604f28d3c13f211e03528d2c4df021604f28d1c4ef1e4a1be28d0c6730ddd467e18490aaa33b12fc097519b8836034a8ccc4bd0112465e06987210e463a343d190a9027d46562e88f30a32702240975191865e17cc381469f8d4a1a7a8c7c03703e605e2201c3f7080612a28c6c5330f4d409e01e9026a317462c8c681af033a35528c6cd61032a35628c5cc8f1922065c64c5189991e062c64651879a9e35540c78c90a30b000c77e518386ca0f120b3c5290056059a0bec04702f946060298f669ec7004c7b147518aae161a0b3c3610ea2059a8bfc0e902d145f635d848ca2f73b9c3745173806e45ca8bcc03b220945de01f91049f4b18842ae82191f4945d6315855722c145ce29b81f302e945c63688fb8a2df00c4882516d8c5614ac2eb516b8c5614ac82f51698ab217f2882c1ef220941b629d906ca08714c482145ff8bfe059a10ec21d016d20262a5860d073e0644404516789c204fa8b2c4bf062a1ba28b1ce8f0671416602d9058a2c314ac2c3515f86620bb28aec5931f45456e33186f09ddf3bbc2ea515985ce0a7a14cc03b05311e9e2c987a6a2af0d441a983c0a2ab0ba40a251538a12176a4adc95b011229da8a8c4b1224f136c893514f86360ce28a6c10b02753d362658f4ca0f3158c02d9078a2970a540b95149811a04ba8a3c5b50b8214728a2c5350a66117a8a1c4d30de21bcc331913e8b331664254511d887a118214cc299223945061a88355080d44fe2df85b30a3944f6335867d0a3944ee120913980c6035a89bc50b09fe1a2289ac3c5077a155477451338b8a103a898c4b3224944be3a084f28e531ca43ea512d826e3d54205512b812e04da894c4a7094a121a893c13f03bf1d0427741db83be0bc40ed51258622021c0974e3d9c7a339c1cb8e4ca2471334890c6710de105061918140a237134c3794237860a08dc88d511f8a661754288868aa23b14ec0bc43d589320f5422846a7865e) (ReplayFast.packedGroup 6 0x16d43c584088dc71b8c067912d80c628c25fbcbf7181e12dc18986ea8903051c3268af705e2167c240912d010647ec04580af037608e418f853304d20c9499687470e8a1da43db820b02f60b1c96e868f0c82041434186af0d5a4a7c26885b5256704dc7b18f76a53f30445fb8c0109c23ab2896c0af037608e418f93290dc70c4c0ee875b0ec23a34409813f091e1baa240caf7028e0c7c178859f00a6193455b8ab9253e1d0c74b86e3010647ec24046e395ee014c9958233206512063718aa485e34acc0a38af700a6020c1788329260a08cc957808b0376484c3b2872117d613448968137084e0a44240840ca55f014c54c4481a4560c02178d2b305e2022c57b81bb2646051c18f808323f602bc9818269064a4cb43a387250ed2082c106817b0bbe0b1c96e86410d0613fc29d85390a5a4c0435f829b0826120408880d51f7a0f049575303815e0c7c1348325265a1d1c3928769041608340bd85df058e1b34318841301aa49ee03192af084e280a896d2af24f644b2178d323028e2bdc18f92b3010647ec3268053156e2ae455280af253e12dc3a187471d2e1da419286e71f260bc498352b395ee014c819823326060ca49098a9903761d9439092b3019d4c0e819823315ee014c99581bb063e02bc1929303019e1c84746932ca60702bc031930314654cbe3a38f930ed24c1a996d21918714ca618f8c6d146248640579328a6570c7c55c89b1015e4a7c994c06326494c9e03189b0a64b423c067532380a64be28cbc0af232d4c86410874923494c7e74391baa4d349a40ee531d82f60b1a98dc31d06754c66171806302494c5e0dd81d6a62b1aa416453138b021b7a3c4c78906754c463c4875288ab12e40738454a61f1324203530d8e724c2e398811ea613166c18052d781ce4b5a95fc2e302451d9618f8e8d0eca04fc10684d5257d4c1e0bd820aa6073e4c90c817b26054c1619483469a071cfc6814f4f84d24b747a782c8a6071dac10553018a6614b431852ff997632b40d38cc0a5fb032464952fb8e6a0c847469218a5f34be411c823b13614be64e28241149d472e2a891caa5eb171c88d52f18e6e0ce2975c43908e7137c23952b9867e035a84dd09b0249431e25c92ea9b933ed401692b89b7b36f46e490c7199d36f697a819d035236f2975c0e702593b96024804d044d014e0a592f125d6014c0a384d3238a446c14b828d1dca04da97bccd11bc6063c6e552f5995e064465c52f3a236051a978c34125d54b2619392c8a5df143428985f8a5d3465497452ed9f7a00bc00780fca5d740cc12c8053232a0d0c0a392e989a6471488d85bb03e21e441488136a5cf155c2c24f9389c20c8c13482c725ba1a3c0828f92a333106c8cc52e5811204aa58bc23b049e2c5a371c4b70dc54b8e18a91929bcb06ac0d781951bc94b862ef910c9d370c5474d405380a6052a136c4430d42199c1364053864a014c0a54f91864613847c8910c80a70b940294cdf872a337a744c3231d114b7e0318cc319a2065c67a52dd84d20b12029c0532593094c1a3405382960b940295235a46a1d12963c41b07d94aae04192c8a4ff33446c581151b4d49ce18a84bf24fd340e40b86ea83d307a418040538296014c1a34ccb9922340c0648d5c98f3324463c80bf1995477e11f823b1459472e2a98708a0731c9c8ce426b85ca052a029d03900a505ae26691de80a7052c12c816b02b209a4507826b059215840c4801300a601348e55217991a324c0d38c98a39709a490b91cb0b0a05b4296829ca39709a493c91caa42f09a493c91cb1b060c04939921703c215bc67a8e31034a376a8e5c269258d09ae0b5826900ae06242868147258a0c040f0826b1ec93d3e2b080530311360e64d8d83036235aa0b5c269058a283c96e816b1e9e4aac58c4f4f84d2052c50792dd04b2051c162816b058e1a3c96f86b30602472c0f0924923f61a0c29692cd1e9e4a5694a8d22a5bf4b7c96892731d154b7e63592ab80c64aaa96ec269058e0b1435186af0d5a09a493b92791ec6044c75f801d239d4b6e6b58fd919ad4b662c2880d0aa61c0a96bc3151d36429e39f90a69a97042c6a552d5889212a2969c749104246ea968c31f25694b3e71892cda596066c0cc8cf4a1470c548518e9a851f0a3c180473d902a1cf48dc416b809605ac03552cb9bce330c0d28dc2a5931cf48ce52ab85c6335a0b5c16b25554b1e93b91cea58b05ac079829a9fb301247ec52c39c5e36e408c8cf2a58309a435482c6a57f177c3834f4f9ad60c040288f4ea57b0c9c1a34e89837e089c76680a90bbe3a248b352bb8f5a1cba816c04d20594a6668e929919994ae6006809ea56f0cc40a552b58bca4864744ce8922194ace0318a0ea3f713348fd52b189760f8c37452af80c601944fb52ad80c6335a94bc0e3252d4aae017829a84d709ac06d829aa5530c2437352a78d761c22952c67323894a8e3b08746a543041409e529fa432293a94ec77f0679472e8e58300a537171c8d052998176359294bc08302514a5605d8cd69e4317dc79052938b56303a948c083011604dc2688c0ea51f17240fe4f759eea30ca8cbc41b096a465a946c0b71ac94a2e0578d64a4bb49748c952899d62040a943c2fd03f54a162e28f30a5070c1c8c951f1a3e2208a84ad1bb212a04f2940c49f094e103a759c727048a))) (q (q (ReplayFast.packedGroup 6 0x5400780b48b3316648b4539786ca10ca9cac4c909520fe42334c518cb231427e4c3151f914d46129832726a10a060718280a72702f48b3539184e20b1a9c7c32b1d994cce18e9332888f111c325538ba716334468f80c91c214e2e9c580cb019a321a9c6cd791c220304675538b9a62031c6754db5822a36d29c4c50f0a2a17e277dce8d1d0e3bea8cdc23f23354de61819378a4bb0c1c92e5387861e440a9c2d0fd1d8e43629c1c2d325e242ca9c0c6af0db94dfe1748346a243132c890537d95ee1794619537ba6b21dfa9bcc31d26ef0b5419c5373821604829a4ce8d1d0e459c88680a926e544ce1a88355269244ca9b7c4cf26dd4dd6082868f0bbe3b0a9b9c5df04614dc60c28ec2a6df172c33786eca54f0cb4953503b899e3cc437885b90b9640ea9b6c6710dd94dae00180b4a4df3c2c74a8781091e49ba84ad0950e713fbe01a8fee80fb088c03e5369a566477a3bac065023d1cce39987749ddf14cc77753578a6e4d5a9b3c2b7044d4d960df8ebd26c707dc9b0c03726bf14c40bb4f6984e219947b4535d841e3fea9adcd1f1662372a9acce8d22cd4d5e0188176a6ab058454c53539d1a3a1c7a782ff1df54d460df8819103a1d0c77d534f8a5a16142858684a4ab109c92a531fa66a129c7a452b38e7e205c75b51fd85ae0b8c5b946758cea199409951f78a5a1a2a8efc4bf216543f618684b901d604b2837c43d20dd206618a84bf0e4e3a5c40c4efb86463bea837c68f090d411601780fa9f934b8c76391029033467440c86e89a47348c5988dce9f2700fc8224d2184ae4af2681c007001e01aa669c6750a392c6625f83151a06467258bd1df162e271249cc4a50811100e98f877e84d7348466980bb1acd04ce2fa91f681e7164c2ae85f880a7052c1728133064e09ac02980f3068e09a47a38fc90eaa3c040a386f125ba0b1c81a866b0cfa1ae495940fd800603f2079c26904d6014c09991fd028e43f42698327060240d409b80f301de41bc780821122364b747f084031f2624e2201c32704d21d5458c867d0bae0b1c96e866b0602071475f801f227a044402c8553089213a420183c1269d2c6658c86f4a69f1bcc25485d707ea318c9a6cd731a5602ec6725035826240d29a5c00d000602827e4c327093a3f2479953498032002c04e534589c20c8c09e532b8cfe132c37a51678646459a8fec13320c70c9c12b82e5068d33de264840f094e119a633c0832275318e619841f178d2ad61c89062951b15bc54690aa91cf142c2c2426b84d630da240c19b198509ae0a58133065609a4135805305ca095c0a393290eaa239c78082c70d1e2ad418984810b5239cc1518b188903318c516848118992ad655a89b118230b8c7174a8d8caa427a473c2e502660cac134826b26920b940a38133065609a4029826b2652095c9a6831318ce304403185a90466239c5464c11a656202c8fe48e780a609a49368133065609ac4738b1919ee3c047f092dc91cf04cc195826900a6239c4058f4f18712a361898a8d1016204c7a7932b0e4a3044031934498cf04cc134832b2696319a9a6c13304d20cac0298ab926973c047c953499e024b029a3c5b118154d1620d808b01ad4d0e1bf83c2a68307140488f36a677020c99d533f80c628b2998c52b25b109ae1359330a67b423c8a6533b81c604da99cc5df015208aa99bc43d266b0d9477642a38a6617520b7c0f302de0a8a999d1f10df54cc6837814aa65b08a40e280b2a6573d3c5194f81862609242d487c71f021b92994d1fb01ee40d28c0c22d230208a2991c29b05e205d2983c0491ecd4c0e13486770cce475297cc43d255f13241b2845ea53f14242ea506fa57a04ca784cf09136209245164f098482093c5594d1b89923c2203ec07d20dd332e7da802d001a027263ccc79199602ec0618d1aa4db1344936527b9f7a3ed409b413384d604ca927c44509514916182833aa42f05ec16250fd8cfe3dc2852c745212b1cc409048e7a48a493a471c8e311ce007a844c67905f3133417c503585e241ec14d4f4f89c20c8c7468e872129360e19690fc85e30a6c29d829e841b083490c41338296014c178814715ee04cc8e2866b0ce6134c88d8f4d00a64a142d98325068e18ac54c8533015e422481a8faf039204dc00682991f7a2fdc501808b1a1d2fde03192168267014c09982f085f303dc74c42f184ba40ca099c2f100a62c6c099420d8e920be2099c20d0652484c9828233255e0bc457b81bb0eca1d6c61b81bb242602dc0a3805306264734134829d053e490c1809041026204cc28085310392003403f8fbd081e360c501420d85e208340298b1b84d22c6614e853724851b8e18990aa841b1b8c057831f255e06ec178805325f20c9458c87470e4a1da410685df04d20a7492185310c62104c06980d5011649ea58cc0af243204e4519810504d2018c96e8f4f059215840c4804d19351b8e17892af00a64be458d8b1d0626051c02989c500c60c9437187430e8e1d743928269053a0a7c0af904102622c0c576840b0826484c06a4b03811616c40ed46e38646138409e91a5020a2c3413482c91ee21a3c3578b031632120617190a485e3051c57b82f109020ca498282330c4218b49098f330e06127425292af0376190475f85330b3e193418f87650e42202c3718083011647ec3418bf70d4a) (ReplayFast.packedGroup 6 0x8949988c35141e2dc612790f0844b051c51687f5044a06fc8f48f75162f10c47324225828e446c0e78329145a0ae41748c330fea3c247078b71044a088c18082a9162e1c125b8c147145a3c2488d81cf05720ba46198e0f08b63ccc1598b1796e2000c024817125ee2ace78489db252226c2516c34505711fd615c8b17068a489215cc1cf1e8e0ca40a383470fea094c5168c330572116c7c6935d0e0a17d42fb82190602128c165939104de044c0018f6302e22acc80f8533238a315a559d1fd028e446c61a8c551a8614bc296845f16ae2a6455281611b990ae60e78147065228b43fa8ebf0d720ae42fa86ff2402073c0a38329068e094c5ab8d2315310ae60e786b91e8e0ca451691fd18660d1c3fa82531e66127463282b9181e2aca15cc1cf065228b41a387f504a63d1c61986b91e663194998849d05723afc11882ff038e3de46ab8113002635126abc1cf06523afc00e8d458206315e6a18c34981f073c194933123fa30cc75f8f2d210a3514009804918ae303c6a14d45828e073c1948f2d210a4cc48fe8c331d7e02cc7b38005003204dc035810118ae350c8e285b91e7d350e8fe8c550ade38c262bd21118ae042c6534c65828e446c62a8c3518c72d5c54c90fb186d31564ed8e3513612dc679684a5093a02cc7b3800518ca04da15cc2b91e0128b60e78329068e1fd41298f470d523e1c9ae85f50bee086418082cb272209bc0898f630dae28b45ab82d7141d1b5e29585330dad28b60e78d83094a1aa47c68147223628b42bf8d8b0866318c9a38e28945b1aa436e47f5816e484c3fa91fd1ad51fd60a381cf1e8e0ca41a3825d145a484c05b86a91b063e1c2528b710fea0b2c16380df0226000c0258c55028e446c6a18f75086232546ab8d75033244b42d38a029a87026c91c8c65a72e04023fac25d0fea3e942ae800300ae17f4280859b02ee07ec04d81311eea10c469f81171a892dc60e78d83094a1aa47c68f87028e0ca41a3825d016e3d1c632809b24722dc416582c71eee037c0018101272e31562c98fa30db92dc63fa8fa5001e4e5c786840e945b484c05b933f145a2dc462a82d7021631946a18c93201648e28fed1fd13b60b6c5174d5d88623572900c4d3251131461848e94954b2a946288b74954b195c5524e33a73238cc28e51e589a64f0488d5087802a09bc84351bd899a1182707c5d9252610c47ba8e0ea3334a546b551018cba03ac6514ffb800a4daa7bec005000602ca744c31f015e4662719cf63003202c2710c15d0036004408982ce9b1715fc2978433080d359e2e6866f0ddd319690984311eea359a626c32925b214b429586ee981f16e40814c0b8a661a2a0e7c1cf18712ebe9e58dca956710c455941cf839e052a5d6c4cd012a46f25b0c0892572464a559cf751c55073e0e78b61064e094c1a381bf15660c025d5c25326fd2d8605c937d242602dc6c24ab3854a3a22537c13720ee07d24f4c19119cd09f605791a684f70c8490c41cf80a62d5c4f4833104c63c2402981cf2796372c9aa8a0e839f0c0c784831d06761e0474b833104c6014c0e7814683a30cac9a941cf94de2a640e78a3102c2372c880935b2142425c0e88e211b1609f43b641cf9d2e16a488086e504fe09ec6c581cf0262347a537c33104c63c240298a2d156631940b091e521b2372c62690a121fe2cc47be909719ed27a64f48a6e954b19545b04a6f80a62d5a4f4cf0900a62a940a38baf13d2098c5d58a6f175a058488590931b952ebe54c8f0900a6302c9e58baf141e05847e58dca975f014c60593cb141e05845d74c0b9e12014c7fd929102c238cc041808b2402302c60690fb181d4a465168a2f1462195c2d48fcb1c423bbc70e4ffb80a6348e71a816123fa348a71aca2d145e28c432b85a905b638d25d7d1fd1b9d2a967848053028e2a944f48263175629bc0b091010b3e16a488d8bae954b4f0c8e286630cde014c9e59121141e0c94174937f278a3fec1379291154a4c9c07482d71b1a335c0178100a523058416b8dcea403134409b8345212e372a719c34526b5348e6918dcf1c66020c84b9291026e134490053c395320ba4507805302c24f0c16b8d231b9e425c94853c3941e05841748053278616a416b8e339c6643fc6e753cd9d1a46929e5d0a121fe1bba9e4cfbd005e003c08053c7810648ca7fdcebf0eaa0c0478091d51ff63de4009801d0d5e044a9e2c25d26fd4f0e5168ab302c20c94174834704ba4cfc16b93c50106022c60584d1026e425c6588fbd0306012c9e153c5a78a2cc40b8803118f54f166588d19005a3f947ff93c39b3211a40858c54a6ff0c949bf53c183e204da9d7c5a9275d08261048de2a77f0c0c14253bd8b521f5a9ddc03b03e94a4e9009293156d4ee60f8825ea76f0c2437453b581d23aba9d9c1bb06161db29d8c4bb1da94ebe32b86e4a75b17248f453ab8216047a375c30f0dd5122e285848aa753041476147338e660a12990c32326424312208c00508214e9e22493a589d212a29d1c095026d4dd605493749c6b38cc7778e3484f71d743b6827b03b14e860858daca73f1abc36c531d8e861d1c3b6876904ca4c74105539d9ea21a2a9a3d201181e2adc2d58c64a4034d1c2d39200a68f4d1c55953978992103c9cb840ca7371e5c8f65399802e0044058521785ee099490b820a816b)) (q (ReplayFast.packedGroup 6 0x644649141013e33dca0f88df23de02242158d30a3df3f244904cf7a7c233dc47c88a304ea049c00e801300160d4400c84c911c64b8c39f88170ea6193407d846499ef0d441ab941891f3507c279942723de50941a887cb0e4e3a5ca0d8e9b233a1d4c8b280e3010619342cf8cf711f1509ea1294270f961c9c74b919d07ca4592a13d41f09e547bea0f84f3284a0d443e5941b23de237aa12c3511c91505e27c9416a28310948a0541fa83e2322a11c7390f5e1142a10c31d0671507e209941d86a20d4c1de8013001601aa8a0c4c32281228e02988a2a3df1c9c74b91ef1d355066a0c845ea8371c9c74b8e9b089a1d4a9f0c35106ae13049f0941988c21934071926aa7c30d441ab93e0a2830d541a891410812167c939c08324e5505e27b8eb0912323444658827270a2242a0ac6d30d09489e01692269fb70ee4317858a85570aac7ed541389fe14242eb495581d203944aa529393ae039c4a84cb399da32cc0d18ccc997f32fc9495411862616a425886e8a1931184864846282931bcc88d84c50291503e2af878a9d6b0c5475a9164a81b0eb47a2540b8cf21b7aa04c09b028d501e0278dd6a0cf285c34a8a0c8eaf00ec83341518eae0542a02c5610d7d3cb67969084828313840a0506ba0d6109483954038852028c69a54018a724f629ffc2eb1a414ff620b85a722f54d9e17f9366a7f7108405793f4a7f3172431b53f7862616a48bd53f589b612c46a153f389b645ea714c32b1c514fc626290eaa7df0ca438253e9a7d239629f6c4f909514fae679811b1b294b2e9658199031a32da9f3d3e71cb14fa667983971c914f9e72483931cc94f961e5840ca7c70edc03852ad80e24ab2742c31d09ba3a148d151f1a3e2436a9f0c4c108bd3c9626d84f11e4a46ea9efc4a70942117a5dec4c108be27e625184fa8ddf107420c8bbc82cf059c298857f0da201c47178dd9034a33ca0b3c52f0a5615ec298857f0dde4f841e9816681fb003c07e416780e2059c4fc8cf282cf01c47248e731bb216a49ef816693f301944fc53e1a7c227e44f885a71ce54f8603893dea15b130485646ef8d9a14ac3778a14a7bf019467953dd89863e7c27d53db898e04da9ecc4c11d314f5e8a28fd39fa6174a3cbce9b0f2e04f29ead0b30f2e46929bdd37b06794f4e1239244a7a30c2412385a921a249129e7c6170e321f3a9e1c5c518a94f061978702a72f15541c3537d8b7241829bbc5cb0cf61bd29b6c32321894dae1819376a6b7135c27750e5a1b219748724dff8d2a11d265fccbf07460e746ff52e59baa212a960c2e72581479e25e92e4a3b319e48ec4447838e479a139c273088d470e26991c2a1f30c2c87c50ed861643b28bdc4b122f548fe92f923f05414c6e183931a9bdb068c0c58deca6ab370497b53538d5e120a793c4d91e4e13ba900d2011e1a4d1e66d839f19d94cfe18986e6a66312c42598838a64f0c44097531ba5e204ba908c52f24214bfe29c83789a4702bc6914ec79d8e1d7a967c31b23494b3602b8f76a4e302bc938529d98f2030405e80c518fd4a6606680cb18e10276006800301391d063a084f0a52b032c06280cd18e14a461918f289da34a64684d291192e031c6844e07880a3b42701c1a9031e37b265fce03072e381a0d7c1af19da065c65f5293999e331c1ca8cc8a52302f40608c8094eb08e453a5263847a091452b522f802a001c050520b82ae482a912c4d30de948661df835106ce1472909c065024537361d18e3a835b06b46e6521180720dda900d2011c860e5c729520b82b607da900c39d074638e25c9c4af095a2e4a6e3cdfb199a06946e351fd896212b449251a386124c6a8cfc323224d454e2968531053906be0ca81af1be144b62978376a1ff12cc25784ad130920fe41f8245108d379689e86f499ab13648d141ad9bca33540cb81ad197533566f28cc10326335287dd23f053e0a740ab925e9b83370465f818b196537060d081951b81422e2688406a027136c38f813a90b7091411e885a9ffb09a419682c49f4f14dc8454fa589fe454a0efc4db03be04ea7d1c31b0675262e25884b3095e262a7c6cf8d049608ec5664f8d937a08f44f14f758e4e4522786ce4b1cbe0e746724f098a6a0dc2768c53524151d063a0813c9d23136c0ef813c9c6b0c6c7484e29a3ea1c22707c269202537f696792cd1bfa06440d492fe9bfb32c40ce8dbe9bab37546fe8191035232fa6feccb3033a37026eacdd519da063c6f84de18a721a0a6e6cdcd1bba37840d88cb89b9b3734667819b198937360ce81991bf9362e746929c9b0714c47fe4865860a0c244324c63896212bc60c4a4398c6290a6bac4b1095e2e62521ca43047608e44d34a43948609044dd4d578a1613fc341478986121e249544d45a33e0c2475a4d4389e21d0409f4d23863e449a5fec4b1095e12b45fe4cd39bf6333408d8d8898cb0a7c32082f124c5318e122823d0496268a62bd22f067919963328cd28e6f452439b924498ab132c9b64c33a38a3e9c88d4ab3a08243fc598840a945b05841218dca8feb132c79f86f08573042c85291a4844b10f48e041cf8296014c0e7832905721fd45168225156606fc607c301054a089a559c1cf05720ba46198329145a30d4559933121fe2d5c54c8ed1141d2ace0a3911b18c62aca112c1cf065228b415c82e91866) (ReplayFast.packedGroup 6 0x3c74675818f1bdd3b161a9801306a23ed41de4dbf8e2a1ba2660c5e510ed2406762875e91a7018c63948ad8342062c0d18cc083e707cc434d417120921366df8dc5032a32c22a1c84d10ae16c442043d58872039c1ea877a83e707cc2a18869095e422c45648698bbe21a479c9290904f3b6c37fc8271a5507ce46986ff04ae0c9c79c84eb10d213642a180670bbe004c00c81f301663e644258d2109e24b9474e8900a1173ce443485df09b20c7437d88210efa13ca79cc54310dd38f620c841d1185336690692ce929b39048f78e5091e7247c66c48698dfe019c48e483d91e6506c434894d2292446c41e492b9bb6065c6e148a9929a22a486c892a91a71bfc03385130a1a180a417c24102c2345a2a1ce3d07a61bfc302835306aa0d444178f3909a2234c84584090c4239047288e111cce42c42a1910b22e6374a469c82f0dfe3ce471e84270dfe187c88d80670bbe136c48f88d30962446446848d389e21f247439119221a234a88cc35306a22512417c6ff105e13e24a2c06519ba2514671510b8a3e00ac0d18ed69c7b1bfc1aa83510826446471e908b09f138f637f85c90b3e104c88c8067123a245c970881d1d2e12c4374831310c525161ca8cf4927f144c2828e3d0bad219e49f8867128a442c42b52e585fe303a90cc4db09d9479618c833aa2af4f3c279513385ea0bbc0ee46178492185a3ccc3231e4d05460a88798a1630d4c1a88e411ca20e5473346ff8dfe24ba7a5c10b1b7124bea0b81468dff144c28686ff0bf124063e487cb1d0e3a5c886941b12991bfe7a5941706a60074009843108ce139c37f81131cb239ec6dc846d1201221e49791ed110d426e10c8df29e97505c482850d0a0a0d4c1a892ef116a50642c283ba9c9b094c7ae4e3d899e17520f9c1f3252138de18d83071d51337e9678e8f229d22d644e8067003a004c45a8329045e044c66f490b8842242a66fc5130a1a1aa47c382e926fe0b2c10c85fc8ddf10843774cd986a60d4466f8e3d072a0e7466c4cdf86a60d4471b8cdf1c993ce61aa83510c46187484548eda18e039c84d48db82163a42033c067113b0cc480648919e720ce2417d195226513e641784f9122d062685887ca80cf062480684db0a0a002c448825902ea213c12b8259046621dc43180af063e06ec7a5944b234e236c3a380670ed223241058427031e374a448c4db0032004c059889110ee213c11d80af063e469c02f823b00c63242448c5f3232208ac1599304909712c425788ec8a373e640a3418990de227445a81890826146c289850d06a6004c0058517083a23242c0806b2431062613a84131e8e0622233c4d11d61062694281890a0a145c342801d0026002c1a880fb08ce3b6c448806b22690626282801d0026002c1aa8351285e422c0bc81890226212a0c4c50d06a6004c00583510c56095c0358189077e3b6c972484b86a20d5426884090026002c03581311db644d493f885f0482212a233c35106ae13242334ffd863e4f5244ec50d003a004c45a889d1e8e211417282570312044c7fe4d5d85d60d1a437c41911b5211617293049057039409041f3896612bc41540b19f3202c40f9427d863e09f220bce8d24e102c600c91950a1a1414009800b02ea09740c480b100d64dfc2c291e5108221144298249251507ce7cc911b09a6144c28285d722ae21bc09b903703e64dfc8198013003202c4482850d0a0a002c1a08301054a01ac2c291e5108a21344298417047e02bc6ae51e580260064058918b1b7a093c440486f9f32004c098886f1f7a0d4c1a88431077921be7cc911b0a2614142eb915700260064058800b086a01b476d886f119a08fc63c5157a23614342828353003a004c005835123ca07bc1a2834300d6062497481012242161476d8dfd0782212a7ccc3530026002c1a892852236171c7cc82570c5a18ac03583bf28693e6688d85c709a650f409b928500263e6469094351f7a455aa25c13f289302bc43b5435a86a13544828edb10be230c7a5886e9f33471488d85c709a650f409b82990a1a004c0058edb00d6455c4258f991967018c659515786a60d441de862922ad511e2e2911aa233133c88c5445a1fa1ec42295443a59e042c852544185a60ce2a17c35506a21724a17543f868a32baa1ec00b00324a1497a80a0a37b0d441ab91bca8770b9481954398612495aa1bc4cf21d54c56134832d26292fde0578bf69b6f11b46db543589a63ac214fc26905ca0a7aa19c26905ca0c9416254318b0218ea413c8271186023442f4925815204ea419c92509f220caa17c4d10136103a960c32d258150b620c84f0a2330d541a89118a85714342828586a8530c1492b5427898a509627284faa83f094c75e541b91e61d7c43454179db62324a0b941ca8333b6c4644881815e2202445c0af111537c60d1818b1be1121627184849ebb0c9c7ae53fb898a450627184fa9db7450476d53e789ce12a276dc35106a64fa239ec0e706aa0d44863812b0622020c76d886689f31cf4778835306aa0d441ab93e709f24f8627b84a8a3df0e5c6754cdf8746337a8a0c391123d3b1e763914899ef094419e491f8026002c036476d82a605543b648f9863e4fea451c2551d791cf647c873d19ee247c9c288a28e7b002c09380191192450404f91ef1a6a236ca1283e50e7a45928f7c00b024e)))) (q (q (q (ReplayFast.packedGroup 6 0xcea759c307010e3acc9934ef389a603d4895417f9d5e05fc8d24ee7863a07ca76dc3010c8a1bc228dc1bf044e3af428d81f49d9713949f74ec5848a468a758c303097e4e0a753c5df07e13a06170914e9cc3429409e4e4f8e4e3a5c74d8ea70dcd391627284c50e0a38a43834939a5e2431a075c4b901d651122ffc10b25d505fe3d787448083008c0c780410bfe05fa407c4e501711e4e24e893888470e642118793101d38fe28482e704d2142c27f88d09c7b456c6b386f30b761472714c5590de6164c0814de58d523e2a6dfc5511d9534ce02a83889a5b164c2ad851c9a4f033c19f812e99d34fd4177917a9983160436a4a63895a13ba52dc369012e10224f6c4e31ff11d0626d8740939f00e470383790a721bd203dc59500f60f42005c00b1c51255600590fa929b002c91f493f8016485249ec00b1bc91fd600587f4925f002c92f466580161992490c00b2075247e00593028267002c0994675801619d248ec00b2051245e005924a9223002c8fa490b801648a234fc00b0d3d241600591b68f4f002c3d348f38016463246fc00b21bd234600591d4919f002c8e145ed801617b2466c00b239d232e00591429193002c89f48c38016451a45ac00b227922a60058ef29117002c7b2488780163cfa0c0c00b0301040e00581028a3b002c28e401f8016007a440c1f11ed921f677e850907a121de3158fc290df0b9c7874869896213646df4867896e4392431c03306e5217e06d8fd690af215c42f8a5b0b4e298a42fc5b10b522d2a42bcb4f14ca16ac5bc484f98622bd42f28c2a909713fc35f4841a22642e45a0483d85a6337a095c0e7025520e67858e8f04f5209e75e90408e7b162c2a9870182ce161a371c16103b5176e2ed82db05a627b22edc9cf05c227722eac9552525146e00585370f4d145e0038f9687cb19049c843e38a2e0f8c69583dd1a4d0f8e1f183e51c75145e7308d3307be3912289c2df04960cf2015c14f0a5200ac870450d848a4912133c2670eed14161348f4e8017002c43444f984a2186a005c4eb0016052a233c42109e50d4e74087ca83e70c0ca2040b189ca1c02033c5810c690066183942080270c8c89791a4801724bc1a99417120a12c42558067001607cc0098019121602cc1f884671d62139c27987c91d1a02c44434467a82e2414033890b0a1a13ca1abc24f24410d4e033800b282e24140f980130032242c05984db09e20fc43e48e8d0a0a512427887c91d1a0d4c1ab944b20260c7c082914d10fa139c8be401d864a00721aac2e51e1d08266b282091c3d01be19382531d99019e03784f900de0d54a0b890500ce002ca1784db08ce14363e48e8d0a0b002c0f98013003202cc1f8891d04f621da233c86f09e10d560059417120a212ca17933086a31364a16406fa82e146a005d4170016051a00ec2e520b9002e1a894171f32209c1a894171f3201bc219835109a61bcc037840106a2002c28b801d09a604dc08092a5282e3e64420435186a2141440a877d282e241428b91fd00de104c90c43518a1a175403783510c5a4dfa1a8c4d106aa0d44207808300de119c26a9417120a145c8fe841309e21f3c39288632276213a282c5130a0a176c28685d5282e2414033851723fa01bc20981f309b613c43e487cb1d1a1c9c41e8323085a160407f944a8bab505c482850d0a2e01bc2098edb09e61f2c74b85d5084e2444431891706261d7c85588de8bab217c46888cf0dc6232a286d417120a145c8fe883908ce1354037841309e21f3c392835506a2144c28285d509a2103c041873d10c6505c482806f0826145c42b84f30f963a5c2868505110216144334881a8220c4c49090ab1279215e42b8327282e01bc28b8905116a20e423381f306aa0d4426885130a0a17542078083082613548fe84f10f9e1c9439e918105fe1f2c74b87c90262002c17493231e9e22a239ec06f0826505c482823322721cf242bc83900de505c28b8905116a119c1aa835109a2144c28285d5081e13548fe8413002613c47b787c91d0e3604445910d110233044454839a82e209e218806e8a2f209c41c84cd1d62002c00c80a123f6505c482806f0862019c28985050bb6212c26a841303e6145c1a8835709e21f243e58e8d0e4e3a5c216845f0d0a160441e80ff0646512a429c323234920e6413806f282e3e64218482780de505c41384331072448441388418a1a14141a9801300160d440358585078120e641384cd0a2614141aa83510baa103c09891bc904f209c037483389624cfa413c427283120962c086dc8e7b210442984db27ee215a37fc0af22a10836191820c8a870ca438140a59dce5042037c0a500de505c482835506a22094204840b1e921bfc25584d1099e167c26d883309de1f2c3938e970a861cf441c48259d8a029237fc35506a2102449f840a8a871ba48b28313104902964649417120a107448f835306a22532037d417120a507471e941d06a6004c00583510a8602947278e3f00de33a41cb8826814b505ca0e85130a0a175c2ed8f991db6002c00c80a50dfd209e461885f001600640508d2c8a8750740f9859f0a8618c447988cc8a87167c0f985430c6e5074a154543a83a14342828587283a505c00580190142150c7cc88268a87002c28281751ba6004ca0e806f1e72150a466c85f118616ac4664f3984ae) (ReplayFast.packedGroup 6 0x3cce29e87569de71a8c13882c89d7312942518f49252e4cd2400c4b10cae200476a4dff884a4c3a6fbc2db0cae427c450481b86364f4c40d93d0998713746ff48a585ce229246bc4c911ad296e2688a5a907b0c0c41e412b897204aa65fc52d282932ee17d936698f313048a04c0f805e3f8242fc32f18f10d561928354806b00d442f491785ce4c521fdc2fd122d01ee1fd807a928316f48f9493b87623faa48fc32b181d238e179921691a30cac46848a58656247a450c30b275d226612393bc91270c4c8e646b189ce1ac4382485b89ce0ca442c4273895a282c25989530666216c255937711263bcc94285fb1422108427987c91d1a3a1c79f89c11e8e285c8b39345221a46ec05481050bbe1a3c9a08f991d86060c0c2801f110e09cc28e4893a242284c4498a0d2642285a449d2850bf6465488d859f0b7228444d684210492455c2ef845a912309c4325485b895e280242ccf6d1e65210e75c85d1013648e483b91d08c53108450845d386361432117c329045d0cce2588a14840706fc9d64201912213ba00bd0a5002d006e11982031b0a08046fb4017802e006c11e824b1085005e314815902b600440ab8233002e3d747b381f4802f005c00dc84702b20024008806300d6006c0c58cc28037055c65b40178c52056c0ab823300360b4419985fb1f9a482c0fa859f0136226400b880b0a2a141c2e9885b05a20b740e88858803708cc28a85070bf63f34905815b02ae07d404d85d310b6167c00d83091131220e1978300803705648a788830f0223bc4a48e9709764eda00bc0090022006c0ae8157002e1b949db864d096212ec14e88e30896224a314d0a50c51220e858914e840f459c103910c8c1f183c3038f3890ff149c020485d897a4c6a426c84d0316068465d485b82b2056c65f4849815e21ca2fdd0a50bf520fe18691928c5320fc125824110b917ee0a58011098a439475f91970bf6432c87d9285026e471488d90270656216c9cc887f1f7a031c452842b0c52212243fc33104b517ee75f85fb065e22822fdcebf065a465c8db864d1d7e0c5c8b1888305c221fc12885fb0d1e201244fc4c509f517ee8cb91631d7e0c5c44182e110fe05642fd893b059521fe4a0887f09c2227c870c23d1c6924ee0828251067a1dfc746893b245a222249dc251067a1dfc74690e0910724ec4a392b5110517ee87291970662145428785fb273246dc262801122be098414b81371f6a05640ab91bd10fe210c12892f6a37b08f4104515fa2c6457c8cb51b7a38a43928cbd0e5028622c28c6c31d063222228bec32b059d45ee30f862d0455458e9f8844aa2a302bc71a4cbf865e32fa851c0e505ae428a8a3c4b111b5322e3268c8aa21f443c27d514389723aca89fd39b23b544f60ae8157054144e60368ce4a25713948d9510b89ca445a858c77f1d1a3a1c6ee4f798d1e17fa76bced926b53886988833892730c1c49c4ddda2ce4ce48864d5b99e636e408a8d94997f17cc1144cb589b6328e25884ee9917038c9ec492d810e04a2402c6c9100a0cf2491c4290c75241e11c8d6484f309e49d948e989a604da201c403003122f60b08dca8407177c10482070406356a449c8bd1125235e2139202917b195c4744197832e32d21cfc39f1dad22e64268cc5031e3772424c15902ae36f465f8848844b1dfc2718224914305640ad8011002e4e24059832b0461227e057887e8897112c9bf887986863afa435c42b2439112e225886b09c621e444f84c1114121e645882d30606112c46b88b9124621e46f2892690f305640ad8839229e21e488c877e917321ac2718f171143228427d843d09c614542878011002e3bf4212909c914b143c008842b1df9228635789ec911b4cd40988f4890d7006c008811311ae229445c888d11424b3c746877f111a21ac6f288a690d70c240ac815d1072453c43582d11ef122e600d80110226056400488bd1172042c6f288bf268a1d2441091bb0d1e3884195806b108e4e644368063015e322a45ec8d7114a0c3c48348a5914a42c445e892d06060c6c9678e8d0efe0cd444cc24b10a9112e88580090036112c08085070a32235c3458011113244ac45e865d00d6211c0318ca2a257444c489511986564d2286fc31d21bd444e18d90dfa1be4362885c0e9113123d626084fa91af439475f9123223622642628009003604040a1813721f623d44588303098a235c27d84e3120f20f447e48d78106167c20088d7062e241c1958251232e21ca87dc009002e432c94280a0a1cb056c0ae8145064a0c02871c42509f5435e21584fa9ba313148d984290b8a435a6cdcd9b1ba143860829344a1bf205c38e81f290371dfc247881aa1a3019409250b989b6138461c4e359c6a0cf2858c8a505a622f2852c3251d7d422e2d9908b0e0e1274379508b85fa1bcc250859c88b7244422d4c95865606fc116830104de09c428d808f012a007a63cc5f30e11031e63c929d253232540638d0692c7022c0448962a07708b43d38226813f0034001809ea053458c09e501384d2438a7fcc4c106ca3b8c25384609faf12dc3bc4fc3863608f492c9270825f0c6c183881d1042208c39387490e3a04bc8b380bd06753e660e3937c9f2f10742794f6fa1da1d0a7b6ce290e093d9626b8a6288a7196422946b18d6e1ac428e4f3f89b649c279cc30921a2)) (q (ReplayFast.packedGroup 6 0x4a140e748e184a650ea46ec0af2335231e2dc810291830f2c0d0449b869e0d2c24d43499d2e1c9c74d8c8b0ea5089611288c700ca08941a448b789c63e6a459c2e11be120c633185ec86930d241a5883091570e1c1c484ff00060dd244dc37521592256797907527b51ee61c390b50f7120de26084fb094619c462a8bbd2132118a418ccf31c923fc472c4829800641323dcc5ef01611ed682a84508f43094492e40eb8cb203aa3bdc3651232193491d93df0b3e49cc7a4449b92421ed4238446f8c9a1ba41f3c59f247508961f38aa504490fa619788ca844b246c11283e9084a23621f4c3e7098a0fa2227c09d226900661708018844b0f9c262822508560fa627d84e3189e23fa112c3e907a620a437b83490696242411280b910ea02dc2f28d711aee0ea46b643e987a620a4057890910ea089627083e7044a22cc76e859f07d2050c41643e9869e0d3425e80890f390896191825124ba20b41f484b511ee448c487846f2352089447f43e989c20c8c1a7834d0ef61de46fa877f103a04140f9833d2376226c168868f20a10f9e1a4834f069a24542278413084a10ac3dc88b712360c8c46c84bb07ce1dec24d83090efe1e843a5833b27260fa23dcc44f084a2364227842b084a104c48a87b909be31a23dcc4bb069e0d341f3849b06361d2c8d28c68889f113c3dc89151062130427d84e5123520c641b88ff107620c425f8d2c9077137c1a7834d1fae33d241bc4c7028613ec26a84e5125224cc46084b702160c6c6fa47b9889e1ee408588fe8f73138419189151bea12fc3dc882c906b013c7da47b989c24d142278915064637d425f84bb095613ec25184a50f7220d43a48821218a050c4468837115520d641a888d11c120de41e88eb22b222523dcc91509c20c8c6fa93451d1a1dfc25b84bf0dee20c40a187b8889f138c27d84c7098612ac24f8c7908d6245441d844f18d222da227c34f069a1dec39a880b089e20c446e8315233a4ac4732444f869e0d343bd87352372113c41b483b89c624541a7834d1e8e22dc3bd849b0e6a1d2c3578487020a4d1449491b9107537d61a7834d09361d2c09e446f869611bc6964df18612453a696c34f069a137c3bc8cf58f6a260264ac2e11a890046128801098d33d1c47f48bb8986438a414c8d9083624221f3c349069e0d3425d877b0f420f9c2d388bb028620a245bc4e1123520a645b84bf097620a245bc34f069a126c39f88d925c620b2428c64d25f11ee649488b710a2092c8d1446f88de1ee49b64317862e4692627c4df13021eec3a58852954b0cb4465444f86920d3c1a68655089e1e7a4c0c34f0696042c238497180c60b5c092494d815e2be24a4c13127760402495cdf11255251e326933e83cf47ec07b932903ce0a6a49ec64d0d951ca62798729227524de995867f246d24c6134907b054106667188cf5033237d2497c1bf04de07dc4518037003d081e7468e87040d249e0449271015e08fc3b1435189760d42490c34d069e1de2237c491091e1a542374919899249ac3a980e3102a4aac7b549138b720682433c581084e0f1224ad0d910ce205424a877d14c507565528b73189e197463441b784921c643ac87250ade018c89d82e3217e07540db49118b92507a482c4af06a1002619484cf001123f6175912100e523be0298b3c91bf00ec9af42fb837e08c20a8c2fb1d8100462d38010808f011c0a88f6091af235c07280e91301235e4b880e716712166299859503410026004885890b7002442d46b180121ac222dc00908b523460048d2c919f002471448cd801238f2465c0091c8923260048c949187002471f48bf8012503a005c009001522d6004894c9163002449e47f580121fd2454c009125d19960048664914f002449048a580122292099c009026519d6004867491130024488488780124a2234fc0090d3d2216004890490f3002446f486d80122342432c009119d17b600485ec90ab002446648498012232a423c00911911e2e00488c28bf7002445a451d801222a228cc0090f1514560048886830300240c041038012040a0d0c0090a39007e004801e833f00fc836419591ae129c99a4193a31206540d08d4c802f064c0cf8cac8013005c0048e188a1f138c77445078f92298a0aec62b2235056e9658de71b9e063c66b4159831a37d20abce311bce06446e7401189763ce2004c15d02ae0c240088009046605640ad831b06761dfc88c89188897138c8d9415d8bf6244a0abc879116104d626d90a48023002419780090a1e141c28c815d1239002643c826100120cb475f400990ca09642fd8233001222fc4448949231a3c2c3c08e971f9a23f447784bb0f123ce4326859f02ae04c409a913d114e436476a8927128e3a642258931126e106479d400990ca0964424884710da145428785070012004428c8e33015e01ac0318c9a909317ec119884910aa221405782dd26f521261198309109123f604d85c902ad21ce26090d690cb21e445885fb046621944398849909242c2439c5fb10ca08cc37b831b06761dfc47e8872a1630c6c19d877f1d1a459c48c48fd9d1a47b448c8f4711f9427e7438e8d09c2427c09e50a588424fda0abc15b02ae07ea84fd0d3237541be271906e9fd718e42c9863a857b0af415b83009edb0eac7aa4f5d81b2010c0004295852a463a070c26f01c1) (ReplayFast.packedGroup 6 0x24d2482c41917d123c676c84f290f730ac7518a96906730b476a8b5490030c3c9fe47dd941a05845aa41898312052a3ecc1bf04aa3bea237c46f0dcd141611283130f921f2c7438e970a0a44322d1c22506260c8c25884f11e521f243e58e871d2e14168dd933f0dd218fc2a385230b461f62133c2692175073613d81cd12d207a61728932839b09ec4b48ac726d22c420c4cc29039a051c0c48267185e07a428282531856136c8528a968a0b136c9bf8505257a136c258842109e21f2c74b87c91d1a4294172887b037e247c0548ce9027e167c2d382ef23d21b9c6028657169114162588a2518b2018c27782e30f961f3474b87311daa048c98c8b69020a038c1728e0f04d200740f38c6483d3136c258832718ba108485284f115621f3c0df82530e4a28ac127806301aa035c054808307e23af40fa851b04e207a2133c18904ce30ac47c8af484cf2c4c62d84db0842099a0c4c1cd0a0a30bc41991910d1e095c98282d10be64dfc42287dd1ef60acc0df81c50166000c024817111e220040c492f713b123c65138aad16d6018c45ec24102c232ba419c4b104ae4dfc6308cb50f963a5c76a862591e22dba282c505185d141e31286dc8a0b2bd41a8c4b11a45099e5148207815e0c7c031823b234d073661481cd04ce081c12981bf064e30bc77d87c906a1081e10383510f923a341f3c27b15e90d4625884d909e20c862108c2a84cf07340a3825904ce06fc193820306423bec3e4835117d10c8612c8203064e06fc6038efb0f922412133c1cd185e12c412c937f196a1f243e58e8d1d0e3a5c13d934523762c4476a81050d1e007456341cd9852073413383e7068a30bc119850509b20c82282c3230962136455589af0842018c79284f11e521a3c3e487cf1d1a1d649a2810520a20b2c52f817b061e0b5c0da860727e50f9e26c81cd028e30bc25882670a0a429428383e705a213640e88a250f920b5c5318b6922b2311a283c4b118b232d43e5943b1d2e3b545b443e78626136485284b105d228940e8824100c61f244058cc514c6241427888330dd201c462383e71805141626c8aab084213c43e4892919e9099e26c820704ce0c868528c2a84cf29349688aaa840f2c4c9688c5a839b051c1338233068a0d0c12b8207039a0c84282831309b222f44e182d7158e45641348b011e9e141a282c32309b229344d780af00c63a2c8d3868f083a209453e432189b22c4c514827b05ae3a345b687c922b2298c624420784ae0d14191820709622bd40579126840f2c4c51480af00c64b6a0e6c1cd0646081c168832506420c4c45e8b11196a0b6c3e48505158d22f6191827b015e06ec745868f2639081e1038a4c86430c8c1688c5f155e2c4c16d81bb04f602bc9978b6c84cf051c190937f19160c8c19381ff0c0a33d461784b1062622f465a8e911e4e335443487c90f96041c34886930b463bec74b85e703723b5413387e6917b289c03188bc87cf104c1f348bd944e50ec6688b6b207a22f267acaaf10f632d417281d10f91322e26c818905ca09a40e893290f92298c27784b11891062643d8241145227641998189144d21ee5578aad14be1c2e2588189831232d237fcdcb0b5f40f46684321a6fe0c845888b13064612c465a8e9119aa1f2c082868f1d2e007476a8ac686434dfc1908207039a0c940dd8321287609ec05787430e8e3a2c6b287690d1e1f44105817b059e099410693b306262db2103c6ff155d07361128323040e21ec5888b13149a32d425883130f921f2c7488f2719aa21a474b81070a8e1a442d181cd0b5e3b543de870b0eed081e11c8207155e1f2465a4c6998d2293412089c298d308e411d89ae98ab18bc6414c4fa682007a4e7c01d259a0d52497c879125d260635280b088a703a4229494b9c1e0b94444816d24911c5638a8ed4928742ac76c8a62926b0bac95e4649837e0cbc2f9825523223b348c086490ac221e445143e78c9a0f9a499c26921762452494c2e903a124860b081b30d86441c99d90f8923703c499a491985fa3d3a48ac743103a46ec487d3450d1e041400e48e584b24dfa1a7c4cb0de50896472822509660d3a484c57d0c75240e26585150dd923fe33c829e91ef1aac35081a091e30b9495e48eb89961bc2384c32d0d661c2243ac887095221862ca86f290bf17ac84546f58b9a1bd23d8c6bb10bd11563d88454905b070c0e0909c8f3f4f4c3cf877e88cf154c04bc34d0b0902460488097003d0d36296852b24490d2e9ef8408844b23941a6834b11ca089448a882d08ce0d3c25688f688cf4a14890890f064613641a78467121213cc96887c90f9e21d47468e8722ce1bec05485df07e2218446cc1b704e520b646c84af069d126e95d8120869723941a5834f0956126c48a822510b6246a3ddc4d3087a19fc07b846286970d2c47f449b869a23921a7c4db09350d3626d834d069e12c43bc87cb19451e7e13181d08697042c1a5474b89623b5c76a4225844a052a24dc34f069a40c21a5c79f06962392233c42112110d2e1a5834f09ae11c43db87cd0f761d2c24d84ab095e12c441688f7027a0c7c9a288eb11e2252c9428467128523ae48a91c50de619ec33488d910ea04cc2dc845a91cb0894481483b89a6273c474803d204e0de429a92248f3f08941a7834d09be260441d87b70f3e12b425a893511ca))) (q (q (ReplayFast.packedGroup 6 0x106c18d82511862307c5aa84e101d20c0c16981f30fe63a54814877f0f020cac2ef80a9020a3a1c3b891bb277e1a3c1328b039d86061448e4ab1988e02dc5cf825104c235923dec1831d851e1e18182d301d20cd43c390d0810b138420d82e123524dec3bf8785015a02ac7468e870e4a1c649a286fb237615ac08385e30bc21a443de867500c2021406b48b184d222a42fd88b1246e23a2556c1f111d11a7e6b3869e95571a7c9e04aa3a48a0cf41708aac951712b42578bf4949b0b84512c23d22a1279e07482d3066d059604a801e82c7058c0b287c692374714331866f02663e1a352cd67119a456c09986a527811106220891a93b3196407491c89387022c2d581dc8c37018c16b81228b4b17342dd81a08ad715ac2d2861a935f26bc12289e692bf257c4d782491449257e1278241155524ce4998b0f04922932499c23f04722aaa488c9111386093c5874911847e08ec51247e98a06400a39ec6d90e7a1b7a3f0c09f1ecd1f763ee8a968f8f19d43de47c1816e311c6b247bf9f26103a240c1b109011c7e97d92e28d3b1a74045808912bd1a765458087130d170626d871f1e7d16b62d385a915151686072830d1259002e0058c2e832b138418d801109760c2479c8789067616b42d0877f1d0e436c88685470c7e1fa2005c7bf001617040e683090312276418d8a97048a49143bf87810f0a3a3474387271d2e1d648ed8c31132214ec2ef869d185a0b8485587c11856138409e91672376307c08280a90d1e4d047618a0d02f6060c03181b50a3a1b0c2b88f5b178a167c0ca47c1848a0c6c92287810e4e476c4c88e970eba2444499832b0f8d1a76122831b248a1dfc29d85df1d1a30c43c287590f023a5c74383090d3a30ac21484e1027a459c8dd810501521a3c7618b69141a01c40bd87e1178a018c16e8ceb036a0e64671469d8d82091418d92450efe14ec3c0872723b626446188e971d0e16a448885e10bc646ec47d8f5b22b218fc5aa869d0cb61f024ecc309152e09147d187810e4e27648ed899093b3442c6158309152e09147d187811d2e37943ae832f12221f1c499cc2d11422d523e3d1fb04d20c0404181b90f8d24462d48c1f096e4eda3dfc00b0f7e0732419c245049626ba401c58f0a8e18fc3fbc5ad0fd3179c3f487a88cc30b841698b6a8a773a1c8868c30801706240e685c11066002c29d8fcc8c1f19843fb870e8a770c6c184820310060cec3c287590efe3a1c1959239037e30ac4888c31141a4d24886806302f6085c0c193410a3a0b740da8c1f096e183a005c331028a0cbc27281bf013648e418080dd1c1e09c429d8133001514ee26185cf03f614ec01d853d02024a0422f400b9282002a43dc03b02ed20ce0e681890b8220cc43d89330496095418d81bf12221dfc0f98e9f13b124ce12a887b063606fc184833b0efe2446618832b1df51f063e0870e90f7442c419c80306360c2419d87811d2e30ac8818be89007094461545c1831217040e647bf97d2487c54b4225844a3d72015c22500551c4e11287128003089400047a9844a1ea23dec2250f7d13f611284fc8e1f08943de470d844a1c3233ac2250e1d17062e080b715ea3c2c3bf8e8d015e2ac41969083065a3c2c3bf823d185a02bc3b282e11ad606e47bd4625885650922e0caf51e161dfc7468de5188e2ac21f3c309015e49ba0e6c1891892317c4c883e70cea10a40e68257221621ec312883304ae16047a1886b0b8217b417488028c4b2444312487b8cea06240e6825707ce10a44c8887b154620ce25f89330e7e205ca1d8832926750ec4994aa38cea073452fc25726fd24d67f68112926712fc85991db14bd21ee12b85c9037e244431b863b03ee17c42988588839b0f9c0c48675039a26423bdc6792366128c7e841cd926621ec3bd912b154624d48ed87351d1a07345814aa38852096405b8c47156235e46b28743019640e249acaad25ae2a8a43dc933225621ec21482590b9218dc31d85510c0614042c449339bca239443dcc4715621d0c39391db152d19d60c483e713222c5433a887b1d9624cc96481bf1ef521ee499862584a64d4463093690c4919d633a877b10f519d633a893326a230c233acc2b09ca3d0479a81331d96059c85a887b0cea0db436f834500e24fa449a89f490f721ec60f8929270a2d52602c07112692c5605b8c471b012c0e63092d718952ac68b38c3087cf264466283e71606095c5588b1518092ac6662818913222c0c885825725c61cd439d876128762ac419381bf1df630c2581cb0317d12c569b4943b16912c0e0448315097e311c57a8a0d00c608ec69343e797d233140c4899107ce4ffc971873b0ec22394558ca970fba28341208b0287cf2fa497187350e763a343b08de511ca2ac444983e716292ac6526827b156133a62d392c6998b26445f48fc9185524469ff82570b9206fc48893630c7532be0dd823903b9322e12c930498cb10aca184893847206ec4494c5f9892051262dc0e70f2d3166261842528491dee212877a989306240a18b9e988f02bc57a4b6da2ce423c06847638ec6459a5b4c581198249443184b118b92026c93e4b018196343a563c3bb0abe481a514c0af01a61c843918e8d0f4642a4938486786ca219a513c5c901364952101c255040525a604d928e926b018c1278cd0926721ec4c8492984a6) (ReplayFast.packedGroup 6 0x7a600c4d30d562332488c9111fc12fde1809279037e180a5fac49f209d2e7e17f91d2933709a4167440fa2521b647aa84091336103a5b7c5cf0b7a06825b5c51907812486490801e8f7f43043df4b69840602da5b3c6bd0d6a3d8a58ac3cd0a392c369af8f9307811206240819895632ac406280bd1a612ac69028e109553108420c8bec82fb35e47358e5102fa37ba551c5790afe0682537c41917e528ae2218486892b03a424a4a23884230fa4d7cf9320a6117a43ec87d0951266e2e48432926712c42568c249243222c79b491d9dea42047664911812a241601788e891f7040400f808f11d1231e00a84452139213e002810111d1210e101884282cb023c0b248338b9a1a2214cc4ad05311f6619587d8900b12bc2568be68e8309bc1804511837e09540fa4299895e2ffa14bc4eb01ba051a14ac5110a121afa06ec00b09a602140a180dd250a42dc14a8297120a0a6214bc2950016037404284d30de616cc2df90b7250a050c6348299052e04c47c487dd0e82018c6794741945609cc19187411b2a04546794297810a050c00584d301ba42dc14a8299238a31a4690914b064e08cc37985b30b7e23a414b87dd064208cc76880a91e3637045158273233d0c861558f150bda08a214bc2971f7a4f240c180490cd217b411542999446090455442958016037404284d30de6471485b928502860c8441982571a420a6414a8f89100a213a419c3210016037404284d30de642dc9428143053204c49a5922f24ce45cc7c48113118e201458680af1065231e94285b3068a45b44028a2317ee2c32402d28512090a66190800b010a03748e284d3216e4a140a188e9053223ec4638905100923ee14c9285068a231c4828b6714462aa460082d702c2022c68c48c7920a014a427c05316ce288c55481611da520ce69d8d41022a3242190c0dd010a20cc190480596ce288c5548805180120ce12b8e18900b05840458d168fbb22248c847c1801e000c08043218f82002c06e84d30de618b473240dd810a050c19080dc85233cfc057932481bb002c04284d30de647142998143039e0a4406e88e90fba257c48881eb25920c9c76d883309e60aac3e48805049e2832419c327026646023eec00b010a0a4426986f301ba23a40a192091c2114ee08a8d8c852302140a1800b01ba23a41a2823301060c840e784f30f9e1c9406b805f04474fac71740dd810a002c26981310fba471406e853b12be386206ec08502860c8400591c502621f7406e8223010a050c0e78345064e134c379829110661164732884f07ea4e92427c085028610c2419c0850016134c3798253238a14cc193913720fe1a24463935d1db50a468bc91c509b60a441808f011c5e376469a8df31f5e06346c08a2b04e602fc2768323213e1f22402ce871d1a377462e40dd844602143ee81310286002c26992a5238a14ec4af8e190cc61bcc2999121064e0d1440285b9114e2154436818501ba0b2c28b8100900b14cca098859123a03749d3453b84a606fc5374223810a1f7409881430016134c37886f30a66246c40285b90a76088c322c6690266116a111c00b09a602143789305052e201448d86f30a660c9c89b8689118e191476d93c104460884768900b059d14ee26986f1026214ec14c83270de614cc1a292d91bb239c471781a7141920161908b168a77134c3788253037e14ea3eec7dd016e311c0059195126609746b247dd816e311c0428143064210c46bc4661802a0374838453b89a629ba19bcf2312e1079626986f3238a14cc2dd81e50f223b6c148868886430c8461441b38bda18da042c00b010a4a140d942a19a5e34942268d1283670514005814b010a432c88d91c50b3e16cc5cf82a1156206ca16fc2d5066d06ce32682df106619840d987f5063630c454b91b10efe3a34743853b0bbe459c9a291bb0152311c082868f26e10b7e32685fb05be0c6c6188a97060a138461682e120523f0c402810515ea1a3c1348787830a45f2150cb9f0016052c04290cb05420b7e12589ae8543002c89193f1238a193488d859f219606ce18d8a9716aa0b4c8d88be9183e1e0404580e921d902166158b9f010a002c128878711f60c6c8ca884f133626441838c2d152e021c4908c3106763acc60f877f0f021e142478e8d1d0e14ec3938759027e04f486d85df025202a4082868f1f32038c1958ec3030a05ec83382630a2a15bc16f8efb03660bfc0af82a10fb9266e4c8800b152e24848908c1e92430c6c8a148b1884a0d941de484f909e02e405b8c4704be358a3c3cb9f0016052c12888fb010a1e1c618831b098a266c6168aa305c21dfc3c087851d1a3a1c29d875d0ee21d6454b85df109e4dec9a291bb1f3202a4082868f26823b0c0bd8183030a419c458892116a9266e8ca800a8f0f4fc461888a70a1246549b7831b098a1e1c21284fb09aa2a5c5aa830525a23a54169933315ea02a442a81852052177c9d44787a2464fc41288b55178a1e1c60f48fb973e0944005808502960fa48ca80b7188e3eea042cc2b17d22ac44cd8b9f186230b418d825111f60212558c00b154a052a4cdcc2b0016052c5cf8ab116d22fa49f88b1505e60c744cd8b6f2506039416987390ee64efc32690cc96d337940a54b158f422642558cbe9173e002c0a58ab107d2446c2cf9123238a198c337864d27e2)) (q (ReplayFast.packedGroup 6 0x446c0f28aac83d71cbc39887ad0f9a439c276417d8d6a4e42026d00d009a4b240df82ab201a0134964817d04a60c9c0df8f1509d607ac03785ed1c523d9c7bd805500a212220f5c327037e3c5428d417da01a01349648253037e13ac0be81e1828e48e404d875682fb4034026825309d610c4554832702fa07849c58ceb059a3d9c6c880511b6905f60df8ee502f90786026900d09d610c41298ab082fb06fc7188d7680bb17ac358404d816e13ac02e817d03d601342138208809b05f4806903303c213ac02e817d028e134493d804d247200bc0f582910772465414993c925f23004836892a85270a4c4958c00852313ac104d4090e0107ae03881e1816e05f402e84eb28123b420bec4eb028e403412c805d232a0f940be81eb016e0d147a38c010722134491c834324f6303c1c0804d03c205647ed848904121a3c65641e183c20a3c83b92f9279108266bc8def1ca2153c057804683d70174806825909d60f940be80b703d60d147a380b91282465460084130686051c91c809b0412416414892f9175a34bc2b04291a3324654600893305c63afa104c1991bb6056a0f5c0b704b213ac1a28147013646649a684210c520b8c61d41b18a7636b20bed00d04b230bc2758433068a38ac61784eb08660f942c58e6700ba46540388ceb03620cca00dc01b04110176806848b2876318c1c884eb028e122c8068291016e05f497a805d03d6104c1dc83b1086a18cc2e19357064a0d1c5b58489056224aa0f5c7010c7218dc2be85770b6e07ac58081a080bb13ac806848b18c602dc76883251c7a38fc1a3838100ba0acc244417d816e13ac2188aa915621c046bc8e111f6a2534027804d049e05f2631c071091613ac21680b715612dae35a86bd16d5317e0268f1c927702bc57d448ba01a122c7ec825909d610c41f28345155235e471580af13820b8c57d448b816e40341a28259155213ac218934d1af233ac71581ed015e374c0d289c0852302dc14842a59bda317a148ced3201a0a448ae855128763d1c30181c303f10a46769900d1e8e0c9405c8347054a24ec148861f19ce122435e82a917ed0a467698f4701720a94806805f09d6051c97a848b28760f9431d88ad0b86156434287010106318c20c829114010a967a380b9201a13ac7698325068e122c6ef842d1da238f471f838100ba15741528bf69bbf18ec06385c30f4e234471e8e3f00b9318e6318e671cde1b0c73646b186521ac249dc93b1ac3156c4564c6398c63afa6aacd4f1ac206446aa4c5f9bbe06447064b01864a3c52558d38d18be03340628c9a8e032ac43808b011ac92d9e5b382ce8ceb02b405586749da7403412c8baa925f060c49783008a370c9c12983f11c9a146c0c18e3c9193094c7268183119139160c28e44925f09c40c2892e96d70aa449f45618912158480a8b6a97f712bc2568bfa9d8312747cf429185222ba275fc5c115f53a5627392a69cd70f0c1de852f1019339e7ff90491fc10cce2c583331d2a39ac27980650f92339c746856d1e7e271a759c1191b650a4611d82909d2b17044de4e6b8b822722722c6bd059501b621e8e6b1c8a01b2735c033005e1182722c04b009e42f271fc1111c79370e2218dc29c7b051c719c1650262038608780e09b871ad4448492b9256370a6fdc0af15f9379e0578afe9bc737ec24341f9a6c607e26e1cde31c3606446e54701956235e20cdc3bb03360f0a1f2c3e520211aae2108c1489031aac380419b80664bfa0acc15702b2066c0d38dc2833306642408cd7033a379a6edc8df03c20a3a0acc1591bb537ee83284829b1f094c0df90c3283d35de6eb81f4995b108461f894d1d1530063148434922313fc81245bba0be122221ac3330b8227021f2c3e5224246548e284d31076446c6008663119a16ec21a8aa306fe0f044888488886b0f948ca92f508690f9680688e507c9065e0318196915b18e47f58602832f36f44568197195914fe6c48dfb022e36921e7c1c3003e0f3c6bb440f9b1e36d467243e5a01a0f94175826d125208bc2758bab0136134491c926d01de02e405b89411242103c71e84330a7e38ca47bc8f70db938f69a68c2f07022a8c1e1440f80e2012c29f88f7081d38ce47b8aa30db92eae275880195522c5a1f2d00d1002026c91c83e5037e094c964875783ea38a43ab43e5a01a4dfc8068801016e48e4268809b09d60d141a186af081e0f945d68d2e881f103c89486d90dba12241d78f6d081102d605a8ffb020120068068bab100138c67728fb49c5307e429b81f4900313ac5548431016e20046bc43e58db21b74296868b0a160f949328ef29beb3d448fb4dc1830604442344801929a02bc26d8afd158a20045744d77803e05940404d6d8f923a3479f433781d20cdc2764d67877600cc1e14d638c7218dc2ba88789a87127c8f04d2f8222043c4904d2d8cee15ec36f4d258abe154c1e14d17887a120c02c8f9a99eb094411e824b138d334611e8afe8a7f05b433b857f0a7d1e2632a8788910f08f48f2486190c2221a662c6bb05951ec627387b098d302bc5684c5f9c2235940618cd0886b13ac21a46f58cde1bd2490c9210126007a62ec3c3077a14bc1bc4883837e220a377c31b26d510d621a86ef1cc9312e26d8d42989302bc5794c478a9a14a40204c2f884210745e44c29a2d21c1a60fc111021e) (q (ReplayFast.packedGroup 6 0x2016470872b851e273233fc67f22991b8e03186e30d370b8c34d46e396fe0b5c34dc10b024519fe05488c885ef0bdc80843db8056183c06e42f780560374257860e85030f6c2284243895e19fa0ecc30b04860b5c0b0869b03b2020c17b82808d37090c371468d851e2c8a33fc28f19d1183e19188da8a0b1a6c30742c98dba0b24163857524c90d4e5938c61051f0c7c46d422585ba0b4c4e9416f8d5e0cac173862904d209b43468dc10eaa068408788a505e205bc00f829d038a0a3a015c4eb0056052a081c3070966136c18d84ef04020d4c74840ed860a3a02015c1030a0a08bc02680ed005613ac60b8a930842136c8528c1d2242089414c8bff16a20cdc5044103a02200ac076850517da13642758aa908621cac9fb8bf126fe4a941a28b4502062802282c02b01da19fc8088aa9009a141426d8db509e61f3c54490a5036e201442d8a08900b3d1c60e450589b6305c6098ddb151e139c65a831312861f2c5fc8e97087a133474a850509523cac8fd467f805603b45548bed0cfe1cac5f784f311b21f3a395c04d151119fe01580ed17da2aa426c804d09e22fbc54487cf036e2802282cddb22222d2a102c0e30cfe0a7a076c50501da08143d88a6e8a0b081412b90110a0a0134a1d91c5214200ac5448b45140218f60b082411b951416102802b009a18140ff850483a3348412b83270f961d74a1d832116a228240dc88d481db03b452f820481db013410287b104ae00ac0768a93183613cc3e58e9728762d445049111048205845d78c1c81db404410281d10c7a081488d85bf1a420c9c12b832105fe03b43e484f281db16cc26c82051d1a03b4402463d84ae0c9c2798bfd1c421f220e8c1d120221cac31e48d5861609040b081d88e57081412b84d309b213c43e787250f923a1c746802b22ce3774054818324f63b446338a008c7b01340158a8883a3136427887cb1d2e1f24102825703a114165f888d5151212c42828cb483a300ac1028bf117de44440e882e516890fb62659145069d0cce12086e2844b4a940a3402b9e8e00aa0d8c22f0295040e16b8e2a805737bc275814b0056013480881030361087e3e687170f9e1c6485f856f05c6167c49e41b188321f3c3928aa1237e285a08cc3331e7a16ac637410388321f247438e8d009a0814275934522ce44348dd81050152177c34784310206134c761801d030649ec558934d19d60d143ed81190361040e26d87cf0e4a01342ec841909d610c47348103237e3cf42d58a3682072a7c2d38a9a805700ac10284eb14be052a015cdef09d600ac0a540a186563d7a015c41920220814050802b09a61bcc2d985bf0b3e34843788257064e136c3e48e8d0f9650ec19082ff01da44dc081821f059e0414088813b24f602a48bd8ab0843f095ca1d87ad0f4612bc0c1821f24f63b4404183ed0932310c5af89d9184d03b612b83270fea38c42f886bd059e08ac08289248057134c37985b30b7e095c3e48e8d0f961e8c743804d095e4d148b38ddd221a46ec0828109020e38c42a380ab0152134c379859f0de250ec0c193cb0d1249ec31e8ed101061f6c1f683eb24fe0f1c060802b196d028610282570f9e1c943e58e972022013425780a1287637fc51f8abe8143081412b83270f923a34743804d268a459c6ee91bb1df6041434781c51c7a2fd405580a9020e0414093943b0306177493d8ed10fb62cc4050927f004200e40608cdd19f232dc652814f089a09fc112872b01d938f610287c904ae0c9c710cefb038a3a1c7468ddd0306388251fd1bf147d38c60c287f49c43133428e80e1026e007c01c911c96d717c45b54187830e08aa140c28111d124f649e92249c1b134c88d94130a751a36173905089fb178427e45db8bb60b5c3464dff8ebe2af476a8a669bdf136c25784ee9bdb06fc71483209bbf493c00f4dada29202349344d2f97aa43f45a0485b89a6216a102c20515d2348c25884ab040a40346978ddf1b5a1084247912f24e136466c88bf09aef35dc4c54ddfa5a22fb2697d00d040a348c25884ad095634bc5f38bf1047244847a680b717de2d1405782db1aca0d146b54ddb9b5a134c60a4a758d5e29d26dacf47183536b660a885b182d36468908be69aef448487f4d2f97e242dc5444a7585d22092102c419040a29d47a38afe840b081453a84d91a5e3cf457e4d2f809a2922674cb290ebe295a673cc4316be44446224cad8362335a631c55d24c930061a2815a96d715dc31c482b85b620aa4e1c2490b56022c89942058832270c257804d2022446c10284d909e21f3c3928a75155b29248df89c094eb12bc2e04205816e13ac6f38d79086218b430f8d651b0a081452b8241139908161028c4a9387403442d84d320210d4e08b8352925f09244e14905897633a20c9c193230d1206240858a839b1b840e640478a9e011a0f3c2ff03cd230e1928f5e8eaf0d946ff472f809a0a5a319c3ad1fe118a619588c2873f147c1cf45fb860e38822dbc31b2051158607287968a7717ec378451b895e12b45fc448b849a475a21ac35f06ba1f1a1f2ca4915fa3b1c4b343339576169c55f42cd982e504460e42a58bca2e8a0bcca7515a900de0bc803b006e23a2149c02d120901e6080807911d107861298327068e06fc0f04291837e24ba0c5ce191be6062c6ec4209854a374a0f2d1950686) (ReplayFast.packedGroup 6 0x7445d584d30aba01e20e8d0110206046401581d105322fa4102802b0232040c80881d117d20a649ad87c91d1a04649678b908533002c249829926fe3e1c10e8aa926b61f3439884d702160a3c5f88bed168a2ba49fb861b119226aa14cd35b0f9a1cc43e58e970f923a3408588db051e453417780a904020a643958a0685331ba43a5885711922b0a100cc1918262bbca0888c91521074608181190056122c10081d1040b12c46ba883d169d07469ad87c91d1a074435491910409074614c81d10e964b3c5964201980e2e545a484b106120c6c26d82d30401122e08181190d36141c249935b0f963a5c3e48e8d229a02a43f186c887b70f6c4b980e913090f6e07280e7168d0f662f7845a85334b3c5cc4205a59e0a3c56741d1a59e2e5a081c11903a20f640158c09040a0f6c5cd831b107a040c46d8b51131a1a5c14c43db982e2e6c26b8c1d19461f5438e848b14110b3618f93cc840b00ac08c83d903a20b346048c17040a26341ed92a50d2e306c14c935b084212aa1edcc09040a263460b8b5107b60a648908c1b084213cc255c21f14110f6e604810b26b61f34398861b1411081625987df11b61f2c1778727218e42cc0968bff040a2d42166c02b02320f6460481d1183a12c49ad87cb1d2e0b3454984b126b61f2c085828f03be2bc40548253103223244c643d987b607441ec81190956214c210912e8957183c990851b2242304a1ecc94b02321a6c30784b31aee0f621edc11907b6124e2588bf087b7183c01580dd13160744307898b023200ac4c38c071806040c5ca83150f3221a42f285ad26a22baa0e8c11907b640440e884b1183a0a6401584ab2246306c604869716a20b6c41e8b9b25ea1bcc5498a09092605841208dcf068a372a1edc3db03a212b42559011023200ac4aa90eb22462d1c54588531d1a1dfc77388011725255680883db03a200ac08c80dd12aa4c845fd49558d2e042c42993210e8a2d34502893d8e62186a1edc1d109622ff4248901100560464603810b064611cc34a8c1922b204645a7802b180e042c42987450e62186c50341d1805604641ed8c0926b61f2474681d1259e2e6a0e8c93d2022134c37985bf0b3e0f6c08c92f5152600ac604935b1a460744578493d823200ac49e83db18124d6c3e48e8d259d252e01580dc927b04641ed8b9b183a24f460d811912962d44808802b023230249ad87cb1d2e135c46d826905ca0bbc4a186e724a62ffa4a5c02b0232302449e874b183524f6015811918120a3c1748d2115e10f6e1ed9010926f4a6c3394917922e1cd2492d12100151ed607282db2129099e173826687b34c844c4433585a60c0c19a43d587aa04ac1ef83d90f69245e3d98eac87ab1cd41ea873891b33e1c9608c63122d2356072909480f3446c2df885f25ea0ca422d85ef210e1fd44238b010392001403c45078d523e1c174850726fd22a64548136909f116c2f790870fea211c78a9023109e0722402c269065a1aa41739191059108d611a9316900321242ba82e90d5a1b721eac7af07a919ce33991a105ce2c6a3eec65d2769157642f87dd0b7e1bca276c02b001512be24589b6883345a42fe855d06a90d4e172902e823313ac0a584af0d36106426b84ed0f9e1c943e48e8d023213ac1a98b1723da45340548aad0fc717cc8c882571a420acc115469b80560a5a1a9c69b09d60d4c0a3469b82321064275869b162d1cae03192be8dc7193433f46c9a3da1b2457e469b84b2192447288450d35192632488828d3712bc397841909ae13b43e48e8d0d3612bc20c84d709da1f2c74b87c91d1a1b268f68ac522222bea34dd1ed15f91a5e13480f7126e47ea346d1c50cfa446c707943b0b2e3834310845a8cff0cb41348301038249e417292c51296255400e80571e1d0d4e27592f510010bde32c93b484873c0c0804119a01a00ac17b901101ba0d4c121868d095e135c20c84ed0f9e1c9408c92a522421b2433f8419095e46fc19b8aa6823312bc26b841909da1f2c74b875d0232236c17a82ef0dd22afc4978c6e8d1b4044121802b01ba0d4c20c84af09ae13b43e787250f923a341748d2123da1cac8df8a568487090c257802b2022037426b841909da1f3439887cf0e4a0d4c346867f895e135c20c84ed0f961d7451c869b1371090e33f802b2022037420c83530486446c732862d2875090e20c84af09ae13b43e58e9720c6090a33fc02b202203741a9867f095e106426b84ed0dc61a5a364c4af09ae106427687cb0eba299c5bd869b9386236a34bc4af09ae106427687cb0eba28e44dc89e1049216ac045830b1d06236a33fd011005603741a9867f0c0a471488d864d0b3e106425784d709da1f3c39287cd0e621a3438b87cb0f4626e451e89e101160b6c085937307d61b24365921301d21a5c3f1468da37e018c34d8abc8cff12bc26b841909da1f2c74b8ce686a700ac80880dd095e0d4c20c88e50cfe24a401588e501ba135c27787cf0e4a1a343958de706ad19fe40284af0cfd201603184af09ae13bc3e68731100a134c9bf86f303e223a407193aa900b12bc26b84ef0f9a1cc446d810b05de048c16b8b7b27fa2e021a9d011095e23541a9802b100a03721a9c8d5095e00ac17288e118220d4a46ac02b2022037425784d709de1b8c33fc4d709de1f24746867f0e551b8e3e687310dc5)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x50ec19384eb04d20b940a3903509a249b409b80ef114a0b141aa8c1f08f611fc1e684a8914b085c0c18c4e8cef18a433b8667114a0fec3c585ed20c123ae1cd8e5291b7127c86748058eaa22923efccfb19c611b465547bb9cfe396c2368dba8b3709144d941b3884e2dac3c5859b03651ea66d9846d1c95061e2f88186822f38bc08b8d948dc709a478094328d8b33cc352c0bb1a6919fe6dc8e5908da39ea1ebce4708da36ba14bc297201a0f5c0b545c1a75a051a1ebc46b063e042c147849108e61a3c192826905ca0f5c00e829b8a2e50ec14d905726450f5e071831f09ae11ac147810b0922398423982d10d1e41749668f0e82330f4c08c429787ae0a5a20cc7a913250f5e806816b083205ac33f802b250a013426d92710e863a3439387c907ae12c47cb8903179a03dc99b43d789b649c43a18e9700564a1402684eb0b8210741eb843d266e3f445e6894714f119fe0b5802b250a19f22fec2391efd10662fe84eb0832051a33ec9331a45106605b802b09d6106407b9337185e10cc0578d788bfb13ac0a387bb0bfa348c2568c2125a2309a2fec02b09d6051c27385fd087a346c8fd80f707f23bb22fec02b09ce002420cc41909620c7c47c894d224d106618f84db015e04fc74687c914c630921ebc0f7028d0b261eb8fd684030b9c9c041df865a17f43814189a50a01e20b5cac502d640341758079286e10640c481df0cfa2ca44b686a516261f243ef41df831201e41988201039a12c4085860f1bce077a0c4c18905d60c9413486af059110660b5900d100a062603c94370312106457e867d8962136c27787cb0f920bac192826904ce3d3c4b7441980f250dc10084b109b613bc3e6873108321cbc91c810b0c1e038c08f80631399106626d84b109de1f2474689870646243c66a420189b650dc1758b290d4a1f2453188eb1612422458941898402230a0b5d00d00f213ac0a3816b15f6106465a87c91d1a062412c872f0b9247e498293211bce45320c4c419196a1f3439887cb1d2e1f2494284db09d60c9413482e51e9e06242588a5706264cfc4a1864d1ee22c2a0c4cf470312042c39589c088334a1457e416b80f2404433e8419163e2c9426d8421214a12c42788a530f961cbc0b592390f5a183c58380e3164e1b8c757441988321cbc0b5923909ae261407184ef0f921f2c3e68e870f661eb474b873126da261408588db26e60bbc4c4864d0d8a19fc8e38b0a93133abc3738b088833136c20c8987064a09a41728f4f0f9232d427984211641261e52b8b23214a2ca220cc4eb130e47ec07b80830832062417288c3053e40bc0dc864d02be26244c5c4b115f9262626d84ef11b61f2c177875d1d2e1b9c5908a550492075a4c3c4db09d6261427787c91d1a10640c491a505de2bf44a18b0509b604d44a18a4a8833106474a4985896212b4584467d95f646547a684db0cfa298c2798421160919f633e87c9130a12b458582e50d4b1a9446149858f9e1f2433e8987064626124c3ca571646273421081b6930b0b94893832504d23d3c6f3467d899e1bc4798867d0b72106422d498188422d624b9d3eb1959255620e8b369297369c704846d1c4506660ad90930331245e2be924c9213245c863459b884e242220cc4190b36230a3d4cc3b18424b5c61e470f958e1b5221dd25b03e23d221e4c70f0f5210ec1e49030923f30849e88a949233070479b4903953e44c44cb49018d463da2475cf971eca1f7c5728b0923b225b246ac31b19b1230635c86b30f1623020cec19d1a99234618d84bf27a123062058f1306da2302449d34719c9215e01e8374909f48c497f480d80b2044a2c4c5510b1119ee2ac81a089db3c2427645cd8b9a19ec912480186461a542ff47e1862236b2322d30108b5055642f81d102a9154e172826922a61614973855306a90d361a6880c8bef10f49f34447888e23ac2dc85cb0c89071e0e38ece888f111c47589030cf617dc22d47099f821c223b5c76b1efd1ed609e8e8d0efe4f4a3ccc4cf119e3e644444777a6de229c28485f715551b262dc85cb111108861808221059d00de26990f3006d055642f89030a2a16fc0aa88468d4b0bfc48c469f89122fd446886f2848f091c36445f5865e1a9424e91150e0a17d434f43ed887a0fb20aac889205503ae21c80ea82a7054c0aa87768e83240486246c98cb20b7a355c259037e0c9c6f687e1123d1aa626084628d3715ec2e1863a8d2f0c54727468d9e2e5092245c48b070d16b62f789808a370fc48c0851a8abb09ec9518892851b433476e8533098a0c9c12981bf25920c0476d8143051a40ec3f0851b9efa363a276d07303f512ce05082ec891734cc24544ab837e124e19587408917156c77a822a87b30f142aa83bc8533041445b41e5a23616fc97a84d310be0cb40f2855d109d081608588d52165079e3da90b283cb217c29d81d189fe0f6203cd00d00f20b9480881031c1e074410081e70d2e1a340f2930483cf040c03c8e0f03a2079c100c2e50d524dfc7c3935d0b3610620f3c1d10232040c808807905ca13b410287c91d1a469418f82ef229a02a43e58e9709ae383c275820103ce0a6421884211cc90a6660a894317f108169ad84f309621aaa0e8c07905ca40440818e0f023220146908c8b03ce1a6c3468bfd1c5e2fbc171828f137d01e680681032022) (ReplayFast.packedGroup 6 0x24081802b09d6074c0e6872f03d6029426d84f10f963a5c88886e70c9a4be421981e10012040c97c84d1157a2a1c1748e9900ca370407a913883d700246298135154d074e0778009020600ac26b818b03a607868528c3e83a70024550410f821e00240c48c44821f4034052828f01de0024081802b02d600dc0e980dd03c2448445382e9238a0614722876f1b821934082810f00e202440ad88e9144227fc07181eb0ee907860048c3f0012310c00484f3043e285a0e9c4f30f9a1cc4004810b0c36285a0c5c1bf2472026c12981f51c5221ea0b5c09b10861744a0f40ff8e0e03fc8c08183030a00142888e29208d03fe12a832b05221c1a052c009144501e625884d90e2900ae80881e10426074c30280a5052e01e406e802b031603fc2208afd149221c456c841d0b4503fe0b58afd0e162bea03cc0ff064601e41668441228e2b9420e8012859b183c99084b116490a5e0e984eb052e23940a542978e5e074c10981e1014a05ac00484eb0206042c0a5923901362da4513825913b23b447ef8d46851f002462242218962183a109c1e104262bcc0b5849515f9084e33e81e180f24a140e9c0a515f2062c19180a503a61cbc0f0898b0842312c6fd81351491078627581470426078421080a522422bec279821f04e5084e21084db09e21f3c05281e103a61cbc524912115f606dc4e041e1814a10840b584db15e60cdc4e041d38842004c0c5c0a501ff002457f40a5815e02dc6c0407d865e1aec1108e948013403400486c5014a002407f84eb00fa062c48d81468317136c0778a5d16ba42945ac407d81de029407f90110316260403e8078831702940e9818b01de077e09a8a5c83a7029407f80ef16b1062e07780ff16f22df4532842109e61f3c0db89de814b09d403c80a520224654004877701fe062c487807c831709d403c80a52022216c06e9195001203fc03e842105ed029603c800909d60784052822f0016136c0c5842109e61f3439881d3214a042c30d89ac83170294117800b01fe30f4258935b0f9a1cc4085861b14210296052842103be062c09a8a9c83bf02946208a9f084213cc3e781b71429074e085861b1429029607f85070d6501f688d85b9238a14cc42d8009123603fc19484eb0f32111c22d868900fa2c041388e650152084c11084011afe3b42026c1bf04a6146a004c0a502d6013407f84eb00f203bc004814709ce03744c084f3059a1f22052c04d00f2465407f93c500f202940268f310b9616e42cf919508b6177c21089ab22ad02960268079232a09d42758147006e013479885cb0b72133c378919501fe313412e86c903be116c28585df11e624ac4d989b9138d0136026816b052e03fc1a881d316f10136052804d00161d2c258935b0f9a1cc4085828f0c3627023a5c04d0016135c085877d0e8a3a3439887c90c3609cc27740a58e9608bc00587e30962205425884d7014a23e4524481581fe4d6c3e48e8d1e7e2be23f1c6b3084213cc3e48e8d0efb3cfc57e46b381fe30f2283c70b187509fe40a877d1969074e2108d6d09e5062e478911081ff141c0c480ff2022192405b8c8b05a2096403c92390b9225a404d80e320d218ec4e68d810f9a34d439880bb024903fe80880ef120e1ec406e80ff16ba12c49ad87c91d1a40443d880dd0fc602a48a640ffa022241c69082d10f62037412b85f3232201e40c584b1061e4d6c3e587cd1d2e1cc437386e90b3e03fc31b84271b06376413f9372831740444838079222e12746908257232203bc0e886b3056626fc3c58e730316376470c81d3136d241e80880ef0e9605ac48391090bbe26e452e490781ba274c5ae474ba0223d1c05b80dd120e2bec3a58afc93b32bf43a5893a920f241c62089d389620a3a483c2db0e9602bc6b58345120e2a7a4e6c41309e526e611c89b893871e2c213840c90cf022c41744418b02109c433836508820eec02780911e922c5498f49bf9662425c09b49b99e7e02bc18f876a935708fc124824f1345126e025811285ef046408582db17da111c17b8c2080fb471488d85331e8e111c2dc86c90d12116c1388f15044201f428b8f731ae6482447442f7895a0bdc074849a92f301c4768470784aa3b32376c30b02c20b5c143436b86d6481a322c32d10be1c1c322845b093a16fc376496192c225e40b0895892930a945d44927a70e2ed2276d07509d905e693181788943129425049198836249a41bd3c3106d1f7625b87dc8a130c6c4d541d18a12074247bc16b15910a5e13a829690c3024c48c45a389c2168a190c32b06411fb64a48072866f12b419b41eb895a07aa250c4a110c11e2625b87888edf229c9b78f310b7215e447b468585b2058412090f88bcf14cc342447f830a11fa2c8c5910bce1dbc3f649ab86460c7c56a4989845a06141fd498794d6169c53949858abe3f5248bc4ff122d029621080a48b3b0fec2ce496d807249f229dc4d3223616cc29d4947812204da499c62d2235243e2108c3a9207092c12289ac914b3df411846e39f4a18c2077c4eb029603bc13a82970d8b01e427581e08c534d2c474447f9e4e335489393751d2111ee2f6826905ce18a4436878b07f64182162c185133503be0778078842313d42fc40ef89d6052c07784eb04ea0a5c13482e52876230c37181470422145c7f090350d8a3602077c275052e)) (q (ReplayFast.packedGroup 6 0x1abc9bf8469113e1cbc7df477d85b60ae23bbc4e505fa06fc0e18c2921051dd617086950edf0c748f8476b887a1114080474b86562c0a397c6dd075e45d2334cc79219a19a421e84e3098a1bcc25483f510b21af44f6837f085d1ca61928269098a1bcca1d8f5304b91c56570823d17151c2e53c8bcd11422cda373d3f1224604022fdc31b1d2512be54d85fb00a64fc455788531d1a1dfc25745fb95360cc40428251234603843bf450586120c7426e82dd049624e475a93330bf6141474246c9950e214c53e46c586464f52359c4e1064648d409e466185a603a4a21462d87aa095c087451d864e09a4402829c867f035c19f81288a2b106c5b044cf89fe4a7a223cf4d16b10ffe18f80af0ed647b21a0cdeb1b4211b46fc42119df208420e4c963010e26320c3c14309a61bcc2d9818711d2408417483fe830f0ba426986f30b660d04330834501c61bc4326859f250a0b440f283ff03920014080818709ae11bc2678447096209ec04582391edd0ffe0f283450682134c37886f30a66167c9428edb06021a24132818709ae11bc267844709620c8c045830b047241f20c3c4d30de616cc3fa80b7028600dc031818707fe147445e88f687ff08ec0578c90830f050c94280710d6605742bb823b015e35520aec29300a6340c7c488e9020200dc269927b0f86057408786f30de216cc28a8187099e147447b886707fd0576269810f00f21bcc378928502ba18b47c4927b00e223a4027902707751ade6a883451a9d1ace1498fe48cfb14bc29a863a8cb724448b04653876e00cc1bb463f8ac63fd231ec02f0f850b1619586bd0589183e134943b064a0b9435e82c7030a09722fec4df0216316a282c58f0c7e148c28241d5815e0c7c89292610bf9002600481d48b47002447744238012108a28ec009149d146e004899c8a2300245f5450780123032279c009171113c60048a6089df00245b944eb80122dd2273c00916ed136e0048ab689b3002454c44d78012276a267c009138912c600489b0895b002451844958012267a23fc00912ed11be0048a3288b7002450c44478012280a219c00913ed10860048a2e883b00245d044018012283a1ffc00915d90f560048af6879300245ab4351801230d219bc00917bd0ca60048c6c85ef002463542cd80122c72152c00915710a660048bc6852f00245ee429180122cf2147c00915bd09fe0048a7e84e70c44496422d864613841a4881d0e8646ec09e868f0531088690383810775087e4c1841512fd084e73a87fb1cf507e635b8f2083d7039c25c843909be0f520f0c0fd1eed077e1fd822c83b714ac7f341d9898a23320e9c32f2105073e1ff9074839b224c0e68e5f0742390a0e6c3a51b9906660cc8a1f0cae275a0ccc6550cb2277a0c5c88b02ca07d20c4c61d03f1058e0048c36826b478c0d04119847a4a2a03cc00900f1043e00481ce82071a8c44840ef811616ac0ed40a5863a1e7a03cd0b7039d014e004805280cf002461c402b854a2b42009c2331031002680880670056002408180790406181400980ef03fe029408784b114ba225c18985a30826255413f846e814b004c077800916bd019e077801300ce2d4c26d802b0012040c03c8203002603bc53187d50e3a174c52e40678056002408180790406181400980ef03fe136c0528323021e12c45a98b2f14ba225c12b83130b463c9c4348943082625542ef859f00ce2d6a087c079002603bc0c48b5c814b136c01580090206080c00980ef16662d94533818904ae2e04189894326fe2dfa03cc4eb256e01e408784b1002603bc052410f80f2004c0778009020600ac5998b7b026a062c53340a58c1e1cbc0ef8b5880f301e400980ef16ba448407780131302043c279407989d64adc00980ef00f22d7405280090206229c00980ef00560c8c5a984ad08fd029626c801301de0294087cb5b01de004c4c08b59043e2752052c01301de298c279842116c501e600980ef0012040c0158b3316f62e045b2842109b605ac5318a6713c2087c3948b7f0106229c17488e9030a4f240cc4013913a00ac00481030026403408780a500f2095c10184d101de4dfc4df8a9d0c7a284a087c0130012040c806802b04ae062410184d101de26fc54f863d1429004e009830f092a12c405284d909de21a43e58e970dce196c329810f09b213bc3e48e871d1a04641919167268a44348dd81530156041c2a3858f0791043e05282210025038674688528027004c08780e1224230f2070c10f002602940b18009020600ac070872d0f92284461d93191f2e038c99b8bc882c7004c05280dd10a64c840858745127a28d2009c02b021e0024081842109e61f24052801301c33a1c74684d122ce4d1488691bb015204142ef868f26821ef428e80e1128d004e21080a500260372087c0a509b2043c3978163184203a453187cd0e6225c45084163814a0c8c004810309a200ac21084f30f921f2c3e78e8d1d0e1d743b89167268a44348dd80ad0156041c2f185e1039a0c2c0a9816303a6229c379859f03b209cc23f41d389b2309419b8a1482c710840b18c23036e282a0b1c30b09b203a419b8a1305b61a4432c8163050d073626c8a95066e26b2087c60f0026214c08584ad08421d14398861b14350296015810f014a403412b937f00121c2c62140a5a01a043c18784950962) (ReplayFast.packedGroup 6 0x2343398743268a041440e84e106462f2c9b686f90d1e22dc0058085122a3b7459d859f066627d2076c6730e864d140828781103a13841918bcb0d3e13345e5814301da2e3234fc7410df241bc06e467385321c9c8a4897f02862f2c3398e8d0efe03b45c146738ce63a5c3af8bcc89df0f4c19b85a30b6213ba339c727229225fc14c84cda68a0414266885301ba138c21e88b70d7a21d230bc5ab0836185a2facfcf12fd0ce618e83310ce60c0c16983390efe3a3401b91a510d104b64bf93f111ae01cc2fa8b8516722ee40c0830d097a2f5c09683230e6a4f54746937f0dea094c03d45f592fe17d434f8b8321fa1ce43d787351d1a12e401b8edd219a06042cf864d276a4dfc11986f517c62b9c7448bc08deb09ec9a2872f15b91a7e9f8803716b22cac59a8ac103022d0c27089188beb4fc42fa8b2b051a20cc05189d100e2234a2fac97f0972131487e87350e723a343d7807b219a1bd40ec915b051a17d43268b8f276a459c9a28b870152041435681850d3e3b0a349cb3521fa2ee2339d3f1166d193e9f8858f0646018c3278b871656042c16b86b28c9f018c03893f1006e448431b864f01ba2f6459d8073049e0b5c3e78c9c8c9f4694085930b0e8918de0a188d68b1f0b741988085107a163a2e3ca8514b24fc42baca7d26422a0a257c331179e02142c782dd095e21ec19191a50e860c243b68e8d0efe468c3a48821218a3a5c2708ec50b8e27ec4d48233066227c42ba8b591d3e1c522bac4290b9215d2257c58f05ba0c8c8d2874910424314746877f0ba62f2c25792d113a202949f88ae4895f18a44fe8037232a12ba314ca81150600dc542458f86464694746877f1be21d2441090c519be0c142c78a83150a19cc52c458f867a37c419884e123ba2894128858f1d3e27422c7cae515c600dc38a4523828625fa201c0e7261a431a084c2670e850096184831d06721dfc743910d09c23a348f585b70f023a5c3938e9b22ca1d4c8ce85230c9e00942018109020e01d4349858f0f8d171e26f831b09761bec8dd8839276e151c2c786990fed15d66f2863721d227fa2b2c37106ee25b48d94479893e27e2089c4e3221d01ee05188331a2900de41888190b7e16cc42a85c70b8a24dc01b884f0286471442486630aea18a444a88e9245e1b747b3889b00f61e840a881130e9501ee4278849006e15d440c85bf0b66215441889370b8e225447486dd11361594262807b0c5249ec0a18a4304b618e4435927f09ee11e41c4489b830a40dc15548959062448449b88190b7e16cc42788490822171c31491c50cc6050c42a8037016622540c287a102a23ddc3a54895926e20642e3884f106218a48908411098a02cc93d81310286096c768484f903216fc2d9884f10aa455436e40dfa0b20b2c163805901be044a427c8190b66171c2e2916d112920de4f082d313dd20c640c814b05d216fc2d9885526fe18ac36e48198de6131497947a7815e2b6201bc03725e600dc310937f029519c64279206806f3b7431085c50b7e22f444d84c527f6432c9f88671106e400440c86e9219a198c41887a7119e1b7401b814311fa235c45040378dd24fc40a28037148636f44f9481980e219c676e85c5219a19c43318819108d22f630e8edc914320cc051807118e634440668d129137187c88d8627112b4dfc0a248339066256a418c66f10611e8619593fb028a24cc88d86291092187c0c2932d045512be5f68bc902df1e8418d801117990296302816f05ce3a7c05284ae90d321a404247a18f420944302889505a60b742d193f113a1225618d8331067a1dfc74691a5010a052c434c42f27f51e86302810f1796226c198831b0f4225fc12882e1067a1dfc74691a5010a3a1c20d842f179e231463c84e122ce4d1486d910d112a2f0c05680ab020e1a4c34885e110d1226e18d801111360cbc44ec8cb1799226e5e582e115b2224e1988a251e8e137c0424891979a2f244688a788e5f0414397477589ba1dd2445c269278e47ea257cde5095e2a1a43dc331010a0c6c18492cf1d1a1dfc7544869886a39023bcc37528020dca346c68d029518060358071009e0eea22bc6010a72146422b83cb06e901be1299365203e14ac037416d8b8605b434090ae814b0cc430280a4850312f43d680e708720a043bc486788020f2442cc16109b1212e02a90088fab308c5ad865d18811a6e34d85ed1ac518a689094470f8218a23e5c0af07a901be973806e8dd33c343e587d519c106660cc88591475141e281884a838f089c0e3822a89df0c3c7ab86e90cae12ec283442189de0b5c16d842089df13bc26b485ba5a6214a362c4bf0d8921663708199143a19744ee44ef85c613ba421c0e912e107260e581c89067072c2e7808712f920662c0842b0ab615640cdc19b1981180e2c98fa50c052016402889a902b21046cb4805a15a00f49ec4117822e36e23fdc25118ad1f8e37886f31db620ca14bc9ed057642f2148c291052e195c19b47cf868a327a2e7c089011625722e5c5cb122516169eb81fa87b316141ec858a8353173c3e7419d833a32646ac818f1aa506760ce8c8f032232320cec1a903391f561cc8cec8f9f0d9c7c247cd9ba6380c4f48cbc8f970e9447547c98bca285a3ccc79917d91e7e29c900e8f332fcc2f28ae8805700ac4a48ad48e5f131437984e305d2))) (q (q (ReplayFast.packedGroup 6 0x1abc36c86dd0c9a14b400984c309f6099c20984a7087a110c9ce86371dba229c9bf91951b7e16e42ab823304ba21b41328151050a02a439d8725021225fc16b80d3010e26a2009c2e90d5e1b7436c852d064a09d43a886af0dba1b64296817d002602362178c7880270424009812d0d1501fe13a807f1e8e1cd4046810900e60a6431b8bcb03f2177440a41f989c63b7486685330d12190c8e0408d853209d431b87390e6225c44ff407f887a3d1c14c84e30e6a47045e7407b821225fc39f8817053201fc03d81f909c610f4046826785d21abc6f186dc83f301fc370800b05321cd474681f9179609366f28853179d07e6084897f256601fa03dc07f0dc20a6413a81090c6e01cc03d8bcb0bba195c6c9407b80f60a646f28bcf00fe1b8400580e10e6901ee13a810900e60a6431b81f911ca112c03d41f9821225fc03f873f102e023675b8bca80ff0a6413a87390e6201fc31b808d12e227f20dac4e305d21abc8948bf50665023613a810900e60a6431b90cb250a01ea03fc325053204244bf830d0e721dcc39a8e8d09822f3476e8181219a432c01b92850b6619345e582db01ca0a141438265011a138c21e8301095201fc1e8408d979e02340b086c8811b26a404689f082df02dc64941098032050c14c40a585c62a3200ccb83002700645e792b71bca2f2c170889300262b62012cf470109004e95b81092216004c0e580250dc20294448897e814b009419880a5010a042495b8de528722f2a052c025256e0424885801303963aec18d86a717961e245e1831b0026009408492b70d4e2f2c28687811d2e1d74370910b03963aec1978305179216a4445870a804b0424197889d256d004e53c92b70212442c009897f17924adc19788cb179a094418d830900220cec3bf87811d1a1dc45db8883256e0cbc27281bf066248e404d802524362e7c9678b6f03f20212012c0e304ca4adc01282e1014a195c59b40a5a77e2cda009d2b702120cbc465910b06620294042831b060e4b3c3a18e8d0efe38dc19d801317c1029695b832f11963a7c95b86a71796442c05287810e4e3a5c0b788410ea634ba0b7d2b7221605bc052ce37014a2d620b7d2b70f020d245e6410980322f3a052d2b70dde00966f28bca8033009400c91bb10461c742e98a78804b4adc3478025014a0c7427088390212487c762877f0f022b647468e870522459c9a286fb09c602a405581050bbe151c7618591116e3bd45e1848d086e3f5a084c01914f100960b78bcc803305bc5e6801906124adc012824d039602942708fc30212138c8d981b4803300644bf8025061209340528b3f040613847e18ac0804b0c241268025111e274459a824b09c23f0c0ca4025804a1dfc1988e9f1f1a0c2418e84e11f86054c0ca8ad6804b0cc4184831d05a90066184831d058a09a41338bcb00321dfc3c0815321760b440124267858a0c2418e833104ce1e0416ac33b1d3e3e32162c24d166d09fe2e48922849b05bc5e6911306064adc5e1817b863a07cc3bf8e8705a60cc4270883d237609fc2db410986120cc4042877517960c7437b92b7234a0424257897e82df05bc18183050dc24adc0bd824d2196171a126c33102f60214126816f06060c1405291b5047a06d2126c16f060a1b8405292b7179618a48ca833882f705bc183897f256e0c0c18280a509c205ec19c8bcb149a06d48658a59148a14ec16289a9020a144c7479344836b2a045ac8e9f15c105be0528bc9256e432c0b784c5036a1bcc2cf8a79176e13847e185d30116091456c878104d20cac3ae9232836b4adc865816f06722f2c0da91c5223619342cf8b3714f22edc219808b048a2f0c07482de836b20cc59b897f063a0b5442e8bb682df4a140b7417ba88e05be5e480a5814a27cc27092d115b22f341848c5105ba163c99980a90b6e1dbc2ef81050d1e3b0c77a8488814b02948ca860513e60cc41318c04814b17d44f9824d063a4adc8ee82dd00c61dfc3c28e8d1d0e1d640b784e125a2163c9bd813d2376443456b80a9020a1a3c2ef88b71d862ee40bd81b50ade2f2c19c80a5177e437c59a4433a56e0ce407643379cf239c43618e7a86671b646fa86dc85b34c8459d429190a62f12076c337052203b404683d309c20b64271843d23821cd41994337852203b404683d3179a0b64116852286670f4c7a6814312fe12f48598a59051a432c560891916b10b665e59321001615d4865828d17b24b4456e4291979603b4046828f10161dfc14882d926f229a49688b8b21964ec45c642d989c202bc745868f0d2a02142718d17149a2cac53481451c6647ea148cbcb01da0a3c3bf8291159a144c4de4291979603b4046828f0efe0a4416c8b2b1d3e29a216cc51313a23a7c4d4429181da02345e5828f0efe4de453480ed17960a3c3bf9379037e278c16c84b325590a3e27083231d1a3a1c9a286f926da09fe082868f116e0212076c08d09c22f2c13f85a301da13cc08786ef06063f0c3bf87d9051d03b62d184e101da0cdc25d8ed510163a34743916724e244340548ea7051d03b62658078811b0f4c2708bcb0ce61d0c3c0808d0b464de4938808b09e618b407684cb0b4609d40e5843321ea09040b082d9105e37149a58fb500c650fa076c08b0b4609d45e584ef0522204440987730ec21a14219408d81da25fc8a4873b0ec2) (ReplayFast.packedGroup 6 0x33fa2aec46f0aba12b22dbd2670fb63e2469c811b1919168e6a892671a31164e1718d6a882f164c12c82330a22280454480630286260c1888087082d164e12b8ae8882f02bc0678d270e42123c20b459190a61d0c393810b02861384191825904ae164c03185b90b4629542b08e9b0b6e16422dcc2570286259a2dbc0e310a61d2441087430e4e039c2d18a4b14aa4db49718a530ef6291a2d1c7470e4a1d0c3938233010e476c6fd80ce8b27272c4a791db134516464b28acb23b6290228cc6df0dba146431c458f90d64c4c63285930a3220922bac06911d915ce20f84cd09f115c60358fe10f861ef22b7c77f1f4515b618a831312b914ee2128f488a4701c40a8451da00e144c35445198c8219ea289c5590a31143e6db8e768a1b16948e844f3988a442c57e43d7898243221dfc4e3077e42f21d3c3d71c710a1e1d38287047e26ea1d3c28713d50e461c8857286c70e441b1436187220d821bec39106f9004e1d3801287470e8c0094415882a004a20fc41f00250e861d08012873b0e74009439b8736004a1ccc39900250e5e1cb8012872b0e5400943938726004a1d2c3a5002513be2b88012899b15b400941c992c60722135c26b03b5132e12a869a87ff08e41ff44af884e245a22bc25508ad0a5e271829681df0924077421d8aaa08720edc61d03b51236297865288f74fc40294475897e1a5a22bc32b1bd910ce6009354832b20e40ca43d99e8a4e5c0e643c58a2e1a1a1dfc4c109c622dc21e93d90abe118477e800308ad0d6e0428181001506c66f281b0849b09347134355a2a648f21a9c6f3001505060a0910c86771a8451543399c72338472b8c471bd10b7e0df832706010b663578f7682b7056c60782d905be0c1e1e08151084a409a16fc38f05d21b7216cc2e90dbd056e0ad857f0b0245c436681430d5e0aec28b832501b603eca1d829d20ae490a0adc2e905b2056c0a182df060e01cc36c90770a390c1e63c83af13d90b7e28b82de85b322ec27182d882b715e493286d920ee303c6f2858101c6050c08280b702b60c1a199cc93191a0634647430781720bc46be879912a6479c39a8e8d268a285a178c0af13810b7e06d8143139e03ea16cc2e90286145c6f28425117611e416f86d905b219e4343933485bf0c946f2857f0b020aec42a8755017225049e242d98af2229c174857f0b021b6416f92c901720b6216fc517014e0c940ba83530d16447c9c8927d00ae24d216cc2e9064a15e4964894124ca4e44551406580ca004a16acdc30d6a3d4489483cd183d0b162b1805b0a1d0a6608d8e2e83930724549426b8aa23f142d286430de106d613581b525fa3412148cc9d1942031464442878496093c11d8ad2850b2bec2f28c4284cf0b84091426587b20732126ceb319c907360e683c5002508be3fe879f06e908761d7904283f308e487b419b8b02066a0f4c67705ce11e4696810308f506d606180bf18f501a6034801282a30f0c3748012825b01648044109877e480400940ed928a004a046c35b002501260248d6a803323047c5401380260062023c5c908524f72009c299025a060402381512242004c8659195011a06d2009c10912fe004c14c812d1dba167c07681f90302011c0f48a59250a20fc53b41f98622021c8928caf091e105c3ad41e995024b445434151853204b40238013021225fc31b91e704e6054434940ed853204b40238013021225fc076863704e607a40a8d19514f643f452c40ed853204b40c08047021225fc890815103d203945a180ed166907a60098299021225fc8f3827315ae0a3453b41b5979604244bf8bcf064603b459a8bbb02fb03943be4151825a44845e582990302011c009810912fe46540a88bcf064605f407282d882fb04244bf827314b21df453e415185323b742718c7907ea346a096c047166e004c084897f23be2f32023c04700260a64084897f025a06040a88bd701ce46bc8f38a87232a2f020a8c299098a43ac5e590cd0cd63b74009810912fe05448d7812b100205f494291950b96183c53e417d8532042441990cb051a1ca20a8c299002604244bf81511772452453d90cb051a2f4c9688ada82a30a6426290eb179643343358edd250a46542e593210c1e2f42096c047021225fc0098bcd23722f0a023c04728760b941348013021225fc74d80e3053e0bc433681e905322f3c79a8133043a1e9c6c040479e9a2f32009c013166e0a6402384c503021ce4398872721d63d3448a8bcb021225fc5eb89ff01ce4c6203dc23f1d11011e096829900f63b2c3478f3500261cd43d98e8d166e2f1408584df23da11d456c943b008e426a096cf4700f72f3c096807b00261cd47468727053204244bf8853045a245459d412d825a2f9203dcbc3021225fc0a8807b214e2f2a0a8c07b17961ce4398810912fe2f54073931913f904b60098727122a2d0203fcd57066d01ee14c87351d1a093400582e90d5e1b7436c852d00f650ec1aa801d0aae499412b858680f71abc117829900261cd47468b43268a041445b81b480271cd47468299002601ec03f824d001501fe03d80130e6a3a3414c8181179e214c32789f480f7004c14c87390e622f2c03f807b03022f3c39a8e8d052101fe39f881702123adc4bf407b821225fc5ed810b1055004e14c84e300f604244bf830d04ea1ce43b9807f05d2)) (q (ReplayFast.packedGroup 6 0xe66031840080cf2db4033433389b2090420043298856052a185c32b037e3b9215ec4e326a50a1e6a580c504f31ea47314277826225ca13ad05b0c4608aa12cc09b0289095e038806519e508d648189e5048229b2106cd731ade0e646bd420b85ee139c32b832883af33d414341d5935607545288241138d075611c823b136506ee0dd824b049e090453841bb8376092412889a68377166c4f5418f89c6346a0b7c4790909057e0018376827736a4712846d1c5904e65ac80e3235504762878e54822b10ac9fd40df8c02073205ac973204e0732018c0df016a02bc0248031250a095c27284e315fe164400540df806246cc02440b5809202d42258030816b02d401892850016042c12b80b71a8d02d61928031250a002c8a687430e4e04e405a80490852130c12c82570a2e04541a287d11fc20474206862b02a20e3c06f411da456230c15e8ab3023a018c199411d92a226948ed89de822b145c04e8934816b0d1412b80b700624a140b7800b09be04ec08e81150092096412b815f031e058405a8a52831f27244da913f0286255a0afc25704b204ec0af82db1ad105be018844b0091057e05782f102c2292209dc0310092096421482751566376208ec139022a00c412c80490852130c94282571bf604748a0800a823b042c8a687430e8a1c9c398811d13421cac4ac41398286012208ac0490286095c018928500920454225800b027216446f28b288273095c12c8031250a012421481150896002c13a8ab30466042c8f680af0e861d143938731023a25744ac896102720b5c3e886b6823b039413989b700c60b5c08e413982c20b5c1a28d98822b04540248de5028604e40af84bf224a1cd47468031250a112c00584df04ae042c09d85911bcd057e01892850092112c00582570b2225ba09cc04905d20c9408a830f00624a14225800b0852095c11981bb063e02bc8d283ff0e861d1c98e85df27661da4442863111c616043e8813780e2019464d411580624a14024844b0016096412b8de50286257408a84bf1ff904563628a56816b0c7c085856102862572024c11b04b2012442c8400809308cc12c862d023604541878147006213440248343026e020c1a28275137e095c05a84b1037602bc0eb875b1d1a1d948b3846e816b018c16b8cb11fb205ba024c0e304b2051c08d8275006213444df8115061e18b412b8049279202d40af8065068a04e421082d70962116c18f80af037612dc32e817f191a037413b81b1041a11ba09cc0650271057e08d827504ae012405a93c901c609640188427031e0d140af418f828e046c13a81150c5a108416b845b063e12dc32e817f14ea03720afc7db036901260718147023609d4018862d04ae03c40af8427088210841a28049063e063c15c80dc831f0d941de80b7070202440da416f8f963542024c1471f7a057c1a2811b04ea00c422084210c5a02bc024415f80ca01c408d862d04ae0d1409c82d7080104e6057816e8237014c1e4411584b200c4942825709b612b4316823300c6045426880af00a626fc27582d702c20c2c08d8083026e0d1435b80b501ea1f0c658411b819e1c6c11a41159de2146a018c259082e04540518257023600c409c827902be173c17881d519fe45bc846863082bf063c0af81398062063c12c8417022a095c10586270271082e08d8259082e04542e780a304ae082c1ee8d3101860f8c82085b887bb00c40c78259082e045412b862102733cd409c420b8236096420b81150b9e028c63a8c7f208231f41ee8c850c560732018c259082e04542e780a300c6320412c820b2082063c846803100e210ac300427984ae3f62105c11b1bb1063e08a81468237096408a80a3082e095c08d818f016e075479a840083ab0bc42e785df0c42189c6868d0707c227044a981d51359063e08d8259082e045412b813882bf10ac03841398b9e27044a98a17135a12f497d93268237096420b81150b9e028c08d80630272082c3138f35031d04e608d813900c6057c12c8417022a173c0518257031e1bdc0c084e51e6a13cc4b38a4910e618840b085b1158a321458c834525da49d20c7c11b027209e40318259082e04542e780a304ae259c57f8a49097a4c9c0b0832309c21cd4562834506863a340c7813d020a007481692dc84f3096420b811504ae18ac76e83e4841701c420a8c7e831f31ec0d38c828273018c12c8417022a173c0518345027201c420a8c7b18fe069c62a413984ae105c08a82590146173c0318345027231ec0d3818d05c6320c63b85811f6224ec63841398b9e3f640578d05034e06346858c5f1a01046e12c8417022a08cc3168053063e02bc08d818f09b206ec0b0820b08fe3dd43b3411b8c5a09640578115082e173c11980cf0e421c8c746872704f60d0c08d87650376136208dc49522920a9208ac41704b208cc0a1862d00a602bc08a8421006e046c3a387250802018c16b80cf011613c208dc31f00a609ec8d280dd0362046c16b84e68237157425841158286096408d8257082e18b41a285a3016e02bc18f80531a0a1f6c7c48d3d1926045403181390962135c13c87428b47096404584d8823709640a184d9028618b412c8053068a02bc20b82570116168c5988171207a425c7fd8c7119fa046c68245a3882e022c0a1862d04b2014c1a280af04ae168c2db85b9816e) (q (ReplayFast.packedGroup 6 0x387a00bc0171b9603fc45c4017909a06ac00b40ff831a069465c40cd88ea1d0a029c1cd208236f2026cccd07363812024c10f029601340298049028e033443383330dfd0136026810f029601240a388c90f960f54200823b1ac901360a58147064a014c087804916d202dc7be804d01fe06fc6c785f11e2a1f0c7b388790bda01549b281f70a7a04220aec01b28610446032841f01ad03460e6852b04c903360a183988183033406080c31b0d033669f80cd1a750136026843080f3050c08780d1223601e40a183dd09a61bc42998325068e043c029818706420bfc2d981e502ba04440c18b6682bb01e40a18053021e446c1ee8325068e061c26986f10a660c840e2928503fe057414141e580f2050c029810f22360f741928347030e134c37885330642071494281ff02ba16cc0f2828381662ac20f2c1e509a64d2c47483d109d216343e0407989a6050c03c42818cb2385a079c3f101e63932133d32522cd090603291a6844f4ae48ce420da19a1bcc2d286411455082e1428c3a83f333cc72483a31ce105fe32a8c4881f3240417483250cf209a447f842d01f2273c36f829d0d5a05fc82541c980620bac696858e82e30c6c3da41639fd614620aac40d11b6102c89483cb117e121209bc5cf1512021c4c1411b823602bc0aa801b01a210a40328031082650ec09b896715d22b14072830d011220fc19f873f102e058c865937f1bf63adc49d41639492090417841378062034408d80a902aa006c2148123014625e208dc15501a210a409b811b02471aac964411b81a20554a01813702aa034421480090106046c0e491670e8a1cc40aa80830236173c00d80d1085201940188d2105a2048c09281050216038ca1d869d077e0f6a09bc0b7003604da0b0c08701122fbc4728a8882ab050c068411b9a42228c30f828881a3014c02692850062006c9bf811b01a21ffc0b18351080210840b840d1809a4a140b18009061e055417f80d1063e0c8c0b082df059905863b8803126fe014c026928500120bcc19182f704160b6c0b0828282ab00c402685c1082e006c0aa40d180360194018801b01a205560298071066605520b8c657085505560b883c881a3002485c841305be1f2c1ea83e3234d0026068910b003600240aa87b1001617cc0a58d210a860ad4038806501f7042c65440d19e8e083406880dd0216006c07d8143016e01941138c69259e1d14398826711b224ea07dc20d01a2050c05b801b00ca3d1c06e810b044e02bc6348ac5259e0b4c91a40d1828a3d1c106842901a23cd42f58ecb09ca03ec002800707a2191c9f640fb841a10a41ad810b00361ee40688f350c460dcc0768f591b7103461068f350bd610a400d80fb01a20d6a07dc4c11d963cd4272843d0d62231c2fb851d07a2120c002868101f503460fc801b082601940858281229a1d1c3a287250e62034421385cf05a2322a140c10b03f208340c0801b015e37ec4b392e301121ce4a01873119160b4421342279a8e3a9464b41f9841a130479a85df0062060405b84e50852006c4c18ae917e20c7c05781f91512322c168822706b647b408587450e62109a113c5f700da3cac768420d87c21f2c05b814b07ba35920e8c1bf123a089a0bfd277127d009e25c80e708721374085832310a64f542ff817f0e861d1434c87270f5a1cc43db812b08a2047c23882810a4a009c1cb83610e22197a0a6c3230bf9004e22680128013014c0a686e103a2019400485dd00e233c20e8c1d1029608cc9bf41d1a56e43bc05b87cb1abe012420e417388fa05420a6c17302c60cb40e88f4710be19142f980b70f960a94106814d0b8a16fc423888904e21c1425186710c95053631d911b00920532106c38704190a9630e92f282e70134942816282e34104849817302e220a46638cc9072a333a0b0c2a508de0584273451b8f1e1d3c8bf83628a23130c7ee40b18aa2162c2c38ec902ce02c2287c06504f913ce6798e49072e3962278ce3b19ca0e5c72541d388ee42d2058c0b103a63a82277c4ff09d712c40068efc89b747045f94483887a138c40290ad09fe12c40068efd0d76120a26cd2cf1d1a1dfc19e924505c20b744da43178216137c1888909235e1a3c39a90831d1a0c5a181c30311a9135e3048f9089a336c46d9839b19511326967830909910dae27f857f06d51326746856e896f16a42d38a88896314041b683d0895b39c41d28e64892b392473283a119e511fe7008e0b0742333222dc6af10dd10b61738679273d01fe782807f1df910ae27786ca884f01940914417803601921ffc01b24390f76018810e873b33cc72c839d1ce1090e0df832b1d3e090a144c253064e06fc1f891811efa3af40fa828921810ca62668e66827f4214118406789920d2a026c42d003710ac0a3842b00a60ca420983dd00361924026861f00cd006e194842b0062006c09f43dd8856006c194805300620f721f2c03126fd0f761cc85af0793219c6e5413f8f964a3209ac8790269006e215814707ba109c215832904660ccc029937f009a4bd405b83d5027e4c142a182b3003504fe3e5831f06a2058c85c813f0e863a5c1e48ed50976144207fc32b037e03fa026c32700990f7621583dd0be60f821f1c23b08010f7621583dd07c3100411d83d487bb0ca430f842b0826051c1998067a83e020c46480a900ce) (ReplayFast.packedGroup 6 0x122101d10b009107fe895804883f73fe402441f79bca01220facecb009107964f6804883b7203c02441d99ba201220e8d427009106d69ec804883574f7402441a7977a01220d2d0cd009106368358048830f4f6c0244183a36601220c0cf8b009105de865804882d73e140244165830201220abcf35009105267718048828f138c02441438982012209fc4e500910406214804881eb109402440f189f60122076c4f70091036e2638048812b1314024408f8986012202bcc79009100ee02484c30aa20842003c049037e015c00393db09260592003c10f000e0bb401d80571eee02142ed93a0800f001c04781bf0555023e02b8007037e0cac78a8185057e3c0c0b280db042e023c0c681fa811f01240ec86d703420f3c07a8c0b0db1015e0c1800680770124003803b27b6060c719403b8092001c01d800300b6015c3b584848077012404a8007021e06fc263927b02ca036c12a8217042a03b401d810112421b9c0a1403b8092043c0038095098e49ec0b280db042a03b407a803b1e0206fc0fd808f042e095413882b7055606147df850d16de302c36d9175075e09340da80f116b20b5c16989e481e3106c1128b9081db0bb474e82b72585036e0df818701ea1fb2047c2c3011d02560038d03088a036c02a808f85664b0a02ac04909c6121a028cfb312e501060279008800f01240df832b000e05ac020912303b220ec02882931efa08c42a8855b005d01460248041000e07640b591231076446c255832b037e1b9c47d93db03e208a477b830b0aa200ba020c049000e12ac19581bf0602043c020805527b605940288cbb03e2052202ac049065606fc003830100820aec25590cb098e015404b834d0aaa08c484289ed0fc50156020800702d6043c25581bf06563c5402a8bad0b9a05dc0248c0f21963ecc2868049011e10bc866830706fe2032047c049039a054411793431019015602484c70fc501060248007065606fc2638041274603d43f140418092001c865810f05da0b2c23385db037e0cac78a81cb00aa090c2e68177011e14342a085591c8a08c404287c3021636746d58ca71b321484020408f83ee01560248007021e0bb416581bf0656131c02a87c3119e08c202ac04904ee4f6a003c049000e043c02a85db05da4f6c04784c7274602540768c1f198903b6024800727b6043c26393a3011e015417685db012a220c04293a100920aec7c54095837e0cac78a8d8d012a03b47f0829919ad03b619582cb12e61afc3e181aa812b307c08b40558092001c91c93db011e131c9d1832b037e379404a84e31c66307c35784891a2e0e0402781d100aa13b412a8231085e3b240e6409580923794003923927b6020c0df832b021e021404a815726ca08cc12a80ed027e03c416b82dd165d04fe03180d70e421c8c3928e970f0a47749a48bb11666249c5cd40ed8ace051c07680d3015208c42ef8a110c3204fc3f7415790ee076c11440ed81da047620d8a10812b012408780851bca131c003923927b6020c9d181bf0656025402f8fe100d61f0c185804f046208cc12a81ed0bbe04746ec8157021604fc7c8877f106e0cf44f74157821603c41688156823b01246f2832b01ae04740a3c721027f3a34967934913dd04760ac8f7b0f76366c0c8834081e303b420d8b5906062e8a076cbf109922e4204ac1bf0656001c6ad8cf31b2a0c041538298805f0f040764007837e0cac78a81a501e2001c00180f5012a00ec017803d028e07d40fd8c0b027e069c08e844903ca1b54356820283cb0124263852b03ca07fc27b82831fa507fe02484fb077a1294204865a83cb45ac7889134823b0cac35784890daa155408e41a7854e0c0209fc03d005e000c09f82d90db104760df8b6f023904fe0018005065606fc16584690d5a07940018203023b076c45240f18486069408e81bf06563c54078818d034e07dc0a381fb027e2dbc0ed814304621f0c84292c283ef043c7d941a7834a04740c6810f0dba1b7c356845d08b2199406f8fb3009206fc1958f15098e051c0fd84f70b7a4f5a0c6c8df20ee1b7a09fc04906561ab416586d90dba11642a88555057a04fa0abc157034e06346cf411d809206fc1958301054e06941218f7b03fe07dc08784c71f66115c135811d094613dc22f86d301bd09ae83688df0da9047602488f5116e02140e584c703f64f5c22c86d50cb60ee41d7826b0239080e77f838d01d907fe0fb810f037e3e4c0ff83790a6a080a0ffc049034a3e4c0fb9027037e0cac78a810f03960c047bd82a7116e02140ff828510f214d47f382310c7a3f5408ecd9b023a149c1a087df0082152c2a6854f1cb90a160df8f93021e080e7d981fa83ff409c27f8375198224447d991d083ef01240d281bf06563c5408781cb0406026c0fb81fb16de1504356824303fe0d947aa83f700e20c040c782a7010a1b547d687df0682366c43f811c83ff06fc19580491e2a026c0fd8b6f0d5a131c18082a7116e02140ff86d308b2037c141c049098e0fd49f041ff809222dc0e5834b084a01c436a93970fbe366c1d38397067107de024809b098e41b47c987bf27be090a0f2c1bf16de02cc0d5c5590461069608782ed0bb638ba0c3c1bf21863af20a5c8b10091051e38385ed0b86228a0a1c049098e138c3b589af0b09043e0a18048821319e495740ff8c1a))))) (q (q (q (ReplayFast.packedGroup 6 0x47604a80cd216e00dc191811d15122a7420a8115152e07ac0be8a951e9a297208ec0cd012a02841f090b7026e20642df859f034a104c08e812f1a4104a68c9812901ca2d12097c03128760c848a581b9025e45243f08735018a4d62097ca01105e2d1208ec09507c242dc09b8819006202dc063805f023a02bca1d89c11f4e20bc562411d8622459c133874304721c9c8c98ae88143028406d8147082603c2050c10f01ba137420980cd01422e4420a811d059a214c08583230e8a1cc43db812f235a2cbc30d89e4825f042c5ce84390bfe11c4347837b033504769908ba48143037426e80cd0c0a0c7408e810b259e1d0c74687490eba3a5c3bf882121ba2fbc486812f188205dc88d8a9d0b3e022c1228305046e077419a8afb037202845ad411d819a037420988531d1a1dfc166831d023a46b40e881f316890746429874910423a343bf87431d2e042c01b831d09ba18140f9889716ba04be25d8839276e4aa47c8880321b504764298743006e047409781d1184a2f9c90f8839152a3a7c57941d18826214c3a287b702160c7426e84390bfe11c4347837b03360dc41c98e48825f3a5c26e8b4516ba2d4c25d93b708720b2208ec8531d1a1dfc77340cd8826033408e81d1187e04bc4c9807906920fa46159321187611ec8918b590cc230821f4c0cd08260a92097c11d0826033404a812f033230aa097c11d17da12f420980cd03a230fc0f5832318424f54223411d8836033420983e9130601e41a481d1025e4b44574811d17de11ec1528b45107a2fa208ec4e10636094417091a91c6a1dfc3c280a901863a347438759268a436c37d81050d1e177c3068ec3244604721f4c12707d22fcc1f8c16502890fa604a86e103322fa499080271b222fba097c41b17e50336066841b07d203342098c3d13260c548c987351d1a04bc00581eb10a6308461f8143045104be0668c3d07d2264c18a91930e6a3a342098f47187e08b49a2812f020a1abc08943e98826036c1f483f1021e0d2461e92cf1d1a1dfc6f882dd02390fc620d80cc825f033420d8418819b2fb4097834917e203341f8810f13050fc67518a891e8e2fcc968935115d103365f880cd17de104c00582cd021e260c99092d726d23a8c5f98be7168a2a2409f8143105a383a066cbf10826043c166898307e22f9c0a180570452002c5f980cd10a50fc65f88315218e1cd474683f10016453408580c308050fc60a381b109b504be5f68bf108260944184812f01b60c6c7d1877f1d1a46941f4c199001504be5f68bf1061209444c1812f06363e8c3c08727233a02fc2fd800b036208bc1a5878917cd047608e8a00825f106c128831b13062fc45f984bf09c23ce409786090df50f366fd8de71d0a31a21c2c43901ce04ac25c942286c310545f941f197462e9c2d48a6c834f15447d0401f87960f340d08385003d06260d3832704a606fc8c0855103e24d940c48ef903ee407a0f8c1bf04a60c9c49492c9203e47fa0d3c0b71efa363c12983271d564b220c9c58b01ea46549a7819306ca069a0c9c06f0b1603d40c983b7021e01cc11180b7068a2ac20c9c08f0b1603d40c983610291064e2c580f503260c941a381f10355064e8ca808f0b1603d40cc8193001506660a380f08327026c0399195269e064c2ea81991b2d064e037936100c60b440858193049e08ec3598b228327042c04c858b01ea06ac29581f125ce02dc1f481931fc235021f4c93b1bce2004624437380e20edc2bc834196de06aa059c0b31efa0dca059cf7d1ece02cc86a834085f7098c17d826087c7405c13043e1a50a42dc05143dd806218e21ebd0010c710f5654f8a9d152e50e4536409f81b6023c04f43d1811e14bc9cb8f05028e000c1bb818f07e603c21e7c06519dd074e04783f303a5057e1c4838709fe057a1e4c32b038d0f064cd82ec809b013470543bf9cca33cc1cd8e58874f0ac4368811281fb03f420743a38a2e356a1d0c3a10c0e185470f43a19cfa182c70d4399a8663e4a1cbc1cd115605421cac7c914210e3678b80f0800b0dc4455843d028e050c25484ef06ea215c001800486e33c7c1b8886306e613fc8c28150811b023471d406d828e050c0364379811e10241b0c4a501e10d6e038835189e20d4466d839319c10d46278839b074238e21a6c1a10bda1672185c58b0902059c2dd416f82de0ecc31d400582860c2c002887c86972fbc6208c3b1f9226521a4cb9108362e8a106c5331dc106763e6819d017e030c6418c75032231da029ca4300a5059e29681670db10126106804883930724024415582aa012218bc31700910d062888048816302c40244019803201220b7c16f0091011e0238048822b045402443398b1e0122199c48500910c3e29d804886170f5c0244307a00e01220c7c18f00910af615e804883d307a402442c5858a01220adc15b00910a3e147804882f705ec02442ff8896012217bcedf00910b7e354804885b322ec024427f84fe0122166c47900910afe2b28048856f1de40244297852e0122089c11300910aae47a8048854b4fec024429d8cd201220d4c1a900910a663bb8048851b1ca40244289913e0122116c22d00910a162d6804885070a3402442778c4a0122135cc5900910956552804884870fa4024422f86920122114d4250091089645b8048842f1d5c024421190e6) (ReplayFast.packedGroup 6 0x3102067c0090182015c6168853229a310c101893a8183308c0678a9d0182310c18b8f471859030600c8ba5184602d40678a9d010e049c01890c70e6a3a34a1d807316b6039c0049167015203041488a13199640f441740cf824e00645d28031184602d4863943b00e62d6c192873f102e1ce43d784b9001205dc62083470bba1f5450982d10dd61f7403190a30aea167c6169101020a05ba05ac315062231040bb8a9c803302d4621820315f60c6400c8c231e8e06047bc8c2c803302d4621820315f601740048057185a4b3c26f87470e4a24ec032823d0a1e033c20a808300322fba05ac331028a02d46208095063a511c5f780a101aa02d46208177153a1c848df8a1281ab002474691a5033230b205ac309016a2d6c86f817b184502d600480b5132a20e457d80db063a0cc474f823509b2066404240b594260c74758890d05ba477428289390f0230b41178c22807b2bf464a8af28037006c01cd3211751006e99094391889002608d803902ba002400d803d03f2006c77a862f04e900f600d84f2807300e401e80b48073040400d803911560574802839c816b00e40ae83a28073040400d80b5056e00e480d80b581da051406d801b020200247978857087a12a427f84b109d63edc0e290bd052e0b04180400980360194209811b001202d46f3816302f203545d48aff15421c94182817282c7002405a8de70236006c032841302ee058c06a8ba915fe3114392830902e71e144434163801202d408d8cd1175102d6004811b0a12040400d8065016e104c27080b502e62db4120808302c505ce0bb80af18d237ec4388ae9032a092c17840b589c2002408d85090202006c0328413148609f4120887118d229245748195011637ec06b80370e4a02d43c291b082c7006c0388d0882bb006c0384005839a00140a84135828e002a058c07102ba04d4058873d09e63f2c1a28f071dea416c10e916b037e08c412c928682bb07e4369830b20ca13ca09ac07103f103860398222816b24ec1708c6880bb006c09f80f11e2e00c4422813f0422043c09a8073040602dc070804103ea059410681570c3a17bc018801b03fe03c41ed80b500ba19f42e180a30b9e34746c08c49018a0a8209ac13f0422043c0398203016e038402081f502ca08346cb87d51b0205fc6fd40e1827e006c1c6813f01c215f402e82030422006c0188157021e03c405b8701011e027c6e49009226a00e462e405d8036066478b805d02ad04ae9a680bf0186321a070c01b0c7600c4346404180361604020813f03620a1413b82ab016a06e40ae40b5a4621fe49034041808200c4174815d262614cc19c40418036038402b82ab06d6240425280412626330415782a910aa4c240954041803605142208057124a24041b58581006e01042f68135175a037c813818702c6144c34786cf1fd6070c1198173016a017c1e68083267a033a0b9c2c105760c020b1c1450b02006c06f9027030e1b740b181e31f56356c05b83ad1a9609e40508de682c7160405b801b039205447f081dc826b00dc12d860302b9010600d82ab028a11048ac84a51202015c1b58581006e0ffc318812b02c6001c0f58041026a48c48138881030d058e12d8bad02fa037a09ac581006e006c195800703d648c41fd857102e608c2095c01b0b0218c41ff86ad10aa48c409a859703e6096c19582311fca05ca070c0e10b0200dc00d816309fe04ac9898cc105a20b9c35782af0552002c903867d0a6a08cc3188bf71f1e2352095c16309fe04ac2c0801b1e2e066433841638256160401b801b1e2e03c40b1850b0d5a330436e82e70d15058e0a392408257160401b801b05fe060c25784a502560512070c581006e006c0a280db033203c400584a501c212bc095cb1114b604ac0b18cc10d16142c13881e90656087c0a88fe5241d087e1628ee900b20b3a0f4c25b1159058e35186ad10aa074412d8fea8257036c0788b1105ce07a412d816281c3006c06d81990b0200dc5d3812b17522e7459787dd01c21eaa095c2e7025507ce4c287c302a102f605e80cb1ae507ae2f886e283bb0a1c4a541d18f160d32020c581006e006c0e683bb240e013c020850b0c62132c7da8fa5030612940a441c98b02006c6b083fe837300c478b417d87ba2c441f19027030d058675c91af184d04ae98986dd0d5a19c2094cd2b1a520e6c640412381420d8208ac4bf097a2fc2050c0a1028a0334018811502fa048c20a8bf107ca2fbc9b4943b1689048e0be8115019a00c419184e10142104c0b0800b0332127c09183ff0252177c39a8e8d1d0e4d1437e81050d1e044a091c41300ae00c40918bf118823094044812b0e6a3a34a1d91670bba2d7406282808247051c09192d723822f9c39a92e2824700c45f78c2325c61c7c073873915f61dcc091943b14262a745ad87d50dd905860188323234a1d0c3a48727104204a40b092e3218a2fba0b0cbf1107e50ec5ae41298d8207240b08129233a066e1868b5c82fb045419180a1019a104c10f811d02fa2644429874910424314472899482fb00c402b8a75025f263c4cb89950caa39e4a1d85dc823b028c09b8d34822b0c8c05080cd0826025401b90b7103204dc2cf85b3023a087c4c18995022a264408588530d2a20043a1874508e6263c3d187b7093212443fa8cc307de15dc1bd83590775)) (q (ReplayFast.packedGroup 6 0x56007802d01ea005401f4081a3a202d200ac05b0c66003c016803100ee007c2b18dfd07060da42af8365011e133c0a28187002a22a460586d505d9005600a81c110c210440c5828b043602da03bc555075605240b583cb15464072018c02d001e03d401883ab06f100c6016800f00b60d9c026837f0ac600c2026c08f03420f2c4e14031801e0104018805b0c66007c6fe82ed06ca0d9c01681d90d060da407a808f010249f47ee804d070601da040c00f008200c402d8633003e37f4176826906ca0d9c01681d90d060da41fb878b0abe0e0c0498015101a0f043c382fd016e0202049cdfd05da01de45a814480b7003c016814900a7129416c402d906a003c01680b3013e024c07a805304b607341b384050bda18c2029c02d0166027c049800f01ea07341b384050c6a17b482c8052805b003c07a809f003e024c059802d039a0fe4913808f016a11f402d905900ee3d9c9a08144816b098c11a8dbc805b03d41d6802d01bd02ce41a80b280bb0d140cb403181ea01741ee80310ab606cc45640b3803e003c16c82c50865027e049800f01ea023c1c583ab013e043c0cc844e813f003c1d585550126007c07a808f013e068427a85b504c602cc16282d881670e2c9aa409f875603d404cc52b0355024e00780f5012602642aa8340813320d4049800f01ea0732049c633003e003c1d5808f0132024c1fc807708fa375203bc1470702377a00fc09f2082003c0598077033e3e4c799829f003d02c604781a116de4f9204fc00f016603d404f83831bae073204fc00f01ea02c405981a10a6e05ac110809e8163023c05840b381ea023c2aa83ab0a620684058c3cb09ea45cc17b407780ee003a050c1ef03da05aa03bd40701ea073483c836706d206b481f9105007f49f416c401fa4720512007c071001e07e40078ef5272e0e2c2aa8147007e14c400f80090b164d5400480b0807f060c2c3401f801e007c8b581aa803f0e2c77a9354801f0f443198ef51baa003c1f9818d031e0ff4319808f21220d4c03480fa801f003c047801f007e14f481f927d01e100fe3198ef51ba9007e3198ef522ee3752007c00f07fa00fa007c00f003e00fe77a863300ed007e00f8633079e3bd40d680090f8a02840c6803f20da3ccc41381b51a66462c1d0894c8143007c3e283f3001218cc77a81fd0142122c11581471a363df41bb40a183aa36f200fcef50c6614f49aa400f9dea18cc840918b001e14041b6853d1b7a007c06287cc803f156c00481cf03a617e40fe81f50375003e7f48003001e40040a38377003e346a03bc1af00ee384a04fcfb5039902761de8350811b0bac19282690d5e080422d83550ea101fe169830280ef33341d28e0a809b023c77481a1001e0f2c96a40479c2203fc70d4037932a3a6c620401b849e106c04492b923cd006628188e6801b04841798732800b002400d80190012001402e800d06b200dc0238057054a01344cc8c27188a195422a91b8808f00dc002805d0032011c03b899917e630c45af84bd05b6081203bc0370099011e0a28031287500de006800500ba002400c808f06ca06640a28031250a002c990943b1332309c0758b5e801b0024006801b81b6043c0cc8085003600dc002805d00322ea418d82e128724b3c6228e8d02ee1dfc8d88aa08037043c002805d0032511c00d400d800a0034004808f0306011c0cc84a5029202747da9134801b00240a28031000a01741668019001a050c02b845f060e01dc0268bf3186212f408581e728762d7a03bc00500ba0064360800913322644050810b0d2a36cc731900b1a4a3f1a006c009028a00c4002805d00321b040068999131e04bc40082a513210036006804d801200de0508e64801b001402e8019184e2fcc07391e70e721cc498c8a16800b006400681470306002402b837101e2036c1528f1700620d6c01b800508fe155478280b51f2a027c94a40378d82013c7f9807e801b00349cb800900e20efa006c009001a0f748008522801b002400c86c1028a00dc7a2900107b20e241c390b507ae0e5c318800d0a160cdc7ce944702be47ec2f340378012148a00cc0090032010401b8127011a01349cb900107ba0512026c019006e049c04680c10082002406a857b00e20134908912d057e000c31580b3018d013600c8041006e049c04680c101aa01c4004814304520514018804d00ca3394091836f1562032c05b818900ee04a2046c0410012015c0d882ff06e2048c04680b500e2001205ac0091e0a0e2c83280fc811b0104004835a806f006401b8009011a036c078813500320104004846b016a0064067846b008203a49cb90b50daa11747a290911ab503a60208071001201041df40cf88d60104060815f019e035600480410a45033e020807108d603040049397225a145c08584d08183010400480b587b20d6a046c14500120b3402080370062043c032808d0016042c05a80e30182263c0a18229235626644ba86b305ae254a060c0e9287625d2046c0410012015c0d882ff131e26644c183710142023205ac041021e0194085811f0e5a3a3442991ed1332080c4b3401980322e9405a810f132902d600c8ba50062002405a80c1019e03543a180e301ca1c9c5ad91931e9a2fbc62091db233a2a74041816d27f209fc0fd858881ab02d406787430e4e464c74d8bef250a) (ReplayFast.packedGroup 6 0xb401a8147094a1274251855507164e5c1d58ee900820ebc22f80590da601441268f49019900b601a81470076095c016855507161b4c1d58ee900b201d2016c0350076129424e8053005a0e3c367804f2585014e01a805300030004035c1471afd014e36e8147010a033c0768035058a014c796812d055a0bec5584053828e01b201dc257006a00ec0a38085019e03b4029855507563ba402c806b094a1274204803e80eb051c04280cf01da129424e8051049a10240664053828e021436f86d5056a3d2a01dc0ed028e3d141c5940d0e1d00d60768035013200d40a380850cfe00d4368803b258500d60a281471afe00d412b8041028e3cb428b809300ea31740a883670af2027c36980a12472014c3338f72814301040a38f2d04c608d40638fb319a5027e251810300a6098c558407581ea01d497f86d5056a1b7a049c0ed013900d60768093028e35fc4809123094646b424e803508c603b41e18cbf044500d6020814b019a128c8d681471e5a03b401a934c813305440108e648127051c752800280ef00145f64075876a3c7a039c0db009e49ea036cf4b010901ae7d98d5a80d301a4095934d0192326a034c12b1a1d00ee01d8e6480cb095c020803e80bb0194266806d0b1633b2009c2e1067a1e143c1879b0e621c5c032841f099a049400986ca809b0014508404b947a0b745d940458a52146a021c005174500ee6dc80011cb2011412b8021076e392400280cd07a60b640d584a5027e069c0a48e7522e6152401d8dd88043095c0008d670f86000412b83bb1b7239c46c080431cb2001406683d3084602fc3098d35080a39ca000c001009e3ef408b400184ae0ecc73883ad1c920ec4732804b009e36e47de80df1bae3ed46ca80211bb234d406c814f100e032c3c68e19068a0214086800100ea3604425863f1cea20246f9404b84ae0ec402783ad0766011c0898fbd01be375c7da8e710042045c1598e651c92376469a8df3019a0f7c2a281910c0a0e7a01fc0cd1cc9000e1df8495000612b467940039e0a4e5c0018057225900ee55a879506f900c600280cc805b11dc775401f80b23dda00cc1a50015005e00780190a06005c00f826520f2054200fc01f001e0064659401f802e003c1308263042a083c90d8030802f003c00c8503002e0984131801f207e02848bb803e803f06fc2598dfc802f003c00c92de802b023c0a382d4801f003c00f8015002e00ec07a809d02a214bc0258e6b25ce00b402e938f016e0964063404b803e003c01d80f502a2005404e852f0af2005c025804d013a098c02ed04126a9013602981448097003c00a80170076007c07a8151013a14bc0268aa3009601744a080b904321fac558405d84c608d48208dc6809b15e407a9171074e0ac40428145009a014e04d80b0809b098c11a894a809709ac01d4017803e003c00b8009077d005e004808f0332010400f800f001205442bb809d0a5e01340a58015002e4a146f08183001205147d98b111261005e0c1801f001e002404e8369161a005402085db05da07fc0a885770d7e14bc02683f903a21e2c0478353028a04ec588926504b6005a00ac0050076007c00780f5013a0da400a852f0296012c5518579114e0c9402e8d5d04d2014a02ec2e9064a043c58680730d1625cc36c82c30576005c029c75524f20972025c03b001e007c00a80f5013a0da404e852f25ce154c5868432808f03d403b403b80d2007c6794015803e003c00a402d805a0bb4130832b04d23f8a018c007028900b6031802d05ba0b8c5d2402d99ae007e002803b00e200b4018800f011e007c1dd8d6706ca014c6818fe509361124023814500ba012c1a2839902b101760ed80f0808f023c06e810f04c2075c4a5804703b61662029c03b1a06126c016894d003e01c400780311fb20eec1b2835900a6357c12e91951a96002a029c1d704762c3c58280bd021e0e144b5404b849e011a00fc07127c600c41bc804b005a4f8c01d8fff05b204fc0298ccb04ba007c087813122e2075c29f40538062026c1b981450aa6064a00fcfff005a003c0358ccb04ba043c00f404ba7c600c404c403b828e00ea016c031011e06640168071006201749f1804b0126014c17b409390ee06aa025d3e3005a01c41298053009501ae038803101ba0b64665879280bb003c02e8d03093600c403883bb1ace3f94035815920263e4a02ec02d068a051402e80819d3e001a02ec02d068a016e0028262809705240878cca806708ac1958988805b00b402d8033001e00c40388fe500d61f0c1b3822b009617b40998077010a01741e4894a80ef023c0cc405d810a0f24143402d80b600cc007802d064e01740388fe500d61f0c1b381b31c9a08ac02581750266071c2448dd903461eec4af405d864e016c019800f005a00c404780711fca01ac3e1836703663934115804b02ea04cc1048d55038e12244a58353017e101468e405b80e2003c01883bb005b00c49f1802c806303d4038402d806200b402d822b0aae0cac0ef405ba60e0bdc252803b85b201c2018c0710a563b0416c402d8bda04cc01d401f83ae252a00ac15101ea0e72007c00f00b600b40188077003e005431980f505b2051c1628fd503390056007805b0c6600b40188077003e158c6fe805d001e016c016803100ee18cc00f8563002a02042e8826326a9))) (q (q (ReplayFast.packedGroup 6 0x174c270877f1d1a4b3c09e8085020a0cec007804c80df00145f68071000a012c0378245011611ec89191c510322d64027864d0b3e279a038c31b009600fc122873680670cc4481805b1a3d00661988145000a0cc400c877f1d1a4b3c04281b1005e459c040894c803347740264007800e00cc00c803680670514003810f0085001e038810f00fe001c046810f25a22b42003c00500fe01c40878033019a104c04789e5001e09b40038b2f1566016c5168a6c811f104c06d822917520004002808508260a240858f910c2218244f2800f0102016c3f48e14806701c403f8003021e00cc046c1f7175100ce040810f00662e4400285d9010e29b4124805b1c3900ce00291c51866198c3378a6d1722092404587630152098c01940878b56261a03fc071021e2e92038c071028901d60398d7880e301d40388019132a310c9688afb006a4d44620407580e200644ca8a9d18860c44124808700ea2fbc28a8063142501d60008075020a4d143a3872505b2044203acdb900d6042c616407381ea095a038c003000a059400c834a80df00ec90f804a80db362c96740038002000a035c04704ad01160478154805300a40224069800a07c2032c00500dd0166002809680a7050c2fb405181ba2642027c0051841012e0028a9a8083001457c403f800a264a01dc005187900de0028c3a806b4654141402d800a162a013c00504c10076002891e801b0b6c3be810b05de003200dc0630035006617480190d5e1b740b3810f000a007404680710b0e15540f280e0803b006435786dd003a056c01382cd057a0e2c111402780321abc36e801d02b60ee4111401d800a122408983af0615006600e8117021e4b0c00c92ec803b35fc1118517021e0f1407c80a68033000415580711a060ee4a05904480070b6412b400180020c940028147093a000c1a98019001604fc0138b5508f650ec00e82690cd600d47e38f83280a1e442af943304ae01ac92340278006051c06e8991000a0064326849d06a600b4000813f01ca009c39a87391d1a1dcc13d916715ea02a40798a970dda2832013c147000603744c880e5001620fc1398be9232a2a5a001c00501da399406680370002043c01d841f005a135408588530e861d1474b87310f6e000c013898f1d5a1a3c00e8953108625d2013c4a50946448410b8109255e265c2cf89750c9a3d5a001c02d10a61d0c74b87270216107c251803f004e44840018109033500fe26b9164804f00b442987430e4e1b040138c25232a11ec54a85a116a500ee360802d1326042c42987430e4e00fc01d8c20807f00b419184d5093a128c8908c3d23be04e43cb4037805a399401b9321187500de066802d028e04fc20f80370d2a084c73d860d0a0e3ee473840378002043c016899510a61d0c3938037184600ee0a68026806f00040878995094600ec99a8b5b01c63d3401b403b861a20fc0018bee806b051c09f8294805b00b409f802f800a30fa016c13f005a093c50b402d827e00040a38c31021e2664076810b005e00d401d802d0a2e50ec5af868701ca361a01dc13f0002043c4cc8605094a127425180cd083e0c3c99a8365042e020c22f859f0c9a2c6462291951e9a3fba01ac13f0002051c618810f1332042c61380e71b4a07846c4402f827e00040a38c31021e26640768605094a00bc066841f006a45343a1872700762a848ca843b188a46e4613403b827e0004087899901da0c440b04035800204fc0a38c310686043c4cc810b094a12742518de70186094c55083110806309c187933506ca3ea47f78ff708bd00be09f8001028e30c40878999021600bc6f38253142e2a8403180870622100c19f8227184e03946228f4d16bd00be09f8147186245343a3872506ae285a016c0ed1b4500760008325028e00744e7826905ca0a6a00fc00f13c9000e07a8eb88003001400f8147010a216c00f80030002051c042813f0d1e1a5401682c505960414406826f058e0cac105893b028100b60178105005a007c0a380850d2a000426a8ba5187605c4128807f153a3a7c5ad402d803e051c0428695005a000409f80b9041624ec6be402f803e051c04286950d1e00b40018001027e00bc01d80b9041624ec01a846d1ae100ee82885da806b04fc05c820b12763522017c68f0006051c09d8084805b051c796806c803f007c09f8001005a0b84025402d803e04fc0008bb305c627ba010c31b259e3a343bf91b119ee2aea00fce2f0007051412b801f000600040a3808501da0014176802d04d200bc703802100d24e2c05b821b1fc500be06880730776406433f401f803e0014076802d828e0a9c1568f2d1afe3f8c558401f803e03d424e84a5081a101c0018fb31ab60086732848d0041007e076802c800700140768003094a128c0a2888d007d000e03880ed00060734016836504ad000e0768002801300241d7858a800700040a3813f0006141c00291708007051c04280010006001424e84a3003e15542c18f1908bd007e13c809d019a0d942c5400381da00b415682a7056a007c00181470aaa087a001c14b01da000a00fc147005e007c1b29091007500be00f8147094600d416f8f7700b200ea00fc147093a128c230801f005d00d601a803b81da054201ac1470a2e14e41ba83a9005b00c47324001806a00b401d800101da095c8c180648077) (ReplayFast.packedGroup 6 0xc400180010dc229b45c882490ebe022c3e980191016204c17a81311d1a1c943d280d7120a017c24b92a11ab500360038021028a000c00086e10026003421e807f00b900360038013001e0004370800300d229b400d805100e6005c5978df70cae0034266801501c6020c98f4017828a0004370800300d229b407b91fb01060054326809f087e007a00ac3130dca3e0440582f52799004e0038003001e29b40008313173a02944f2400f800e0514001800106360c241288fa30f121e043c28e970e32003ca1c8a95003a0b840028085103622642478a25020a2d4c579826900f9003e00380210dc2003c2b985a900ba0f52007c0210dc203d41b2800f1f6603dc033809d02d5003e1b280f5266a11946a1864d0b3e3d6a001c003028a001c00d8003007e003c05b8967015e08fc6b283450b26254a007c021000e094c00d8003007e23844a9806516e1000e08780030102001c021831b0002325402782e10612453c3bf828f005e3a3437080868007000c0028081016e01340878c6900563612002c00700020cc418d82e1002637c46a28011010a1dfc0358bf3051e2f9a001c081000e043c002800100063a343bf88b3000e043c00280030e8e1c94059832d016e006c634800f013648e403980e300ea107c0d48f470162014404b86b905720b44363400f80620d5c4f2400586360c7c5684003821e46940124001800200ec0028ba7002602140018f471889000e00380050002006c4cb803b174e0b8467b877f0636000c54f92d1051e020401e400580c60006001801b0002012403c8999007e2574968803512cd00060028001000e006c028800f0027001c170825100d9001600380050036000402884df00250016003801b0002014499080050486006c0408998800b001c00d800100a229b499082e104860012000c021000e051400082430102012c5368aa105c2094467b84e11c6a1dfc0548e8d1d0e4d1486d910d020a1a3c2ef8ec3030a009c4d6805921e10006003801509c2005c00080138086029c02082e121c1000600384e1012a4b4456882e104a233dc3bf8e8d1d0e0a3c9a290db15e60414347801309120dfc000401780964b445244015816e051400b801514da01bc08c8a48802f3d1c01740159e8e2ea457f8de7000e0b8405b91952236046401880a1018e1fea001c07b00b600540018256802b001c00d80510012003e12a8038801350a400340038042006c001897b0012104c01889e5001e005c14980148013011c003800300862e442d5808b003625ec12488af012a072c0118105005201c421b843d173a20ec72484b506be0d745148ad104862ea49a28f910bc6178400487430e8e1c343ae87ad036e1d34077845302d100a68e2911b0a660222011c095004601c402a833306fe1282011cb91003625ec4578043086e10f45ce883b1c9212d45148ad104862ea427083230ec61e743f980ab015a0f1c2f18009086a041c6dc4009800e0c8c27086510d22207c17189e480070084003831b060a09142e9877f0f0a3a34743872500ae0234001802309c2024c9a2916721b644340a984a7088a110c082868f0a8e1a44244837f070200a441d80370762002401980bb19e500ce08380ad0156035c89d80610cea1c4c7248e710fca147c27e8390805303d404785cb01220112011c08d008e174c3c28725048a072c014808b0046034c0178243014d00a65f9824300de3862011c0070ba61e140db87190e4a1e043d1875d048a0c142d5808b01de24bc1f588dd0c2e15ac27c80d7004606f42b485e90fce1e3c3a7802906c6091c0b440038396000c0518137006502362098037812a00da02bc08d01ea015a046c43d012a072c03883ed069e02262ca808c80ff0d9497c933701863ecc04c816a80b701ec5d3803b04a2072c02d8e1880f7095c003801b0092072c03d806300f226644c7880100a2011c08e40638036018a03dc00700360124031807913324c8405e805080c7043c4cb4049821e05944cb401b8036049c001811c80373f3c093807f07e201fc001801b005e2fcc5d48819006a167c03d401b80fe049c2708063009a051473a8003017e00c400d82070091006e02089c1003602d40728ac480c7001c001807f006200d40218b910112279412780630036035c0738b9d051e1c8203fc003022a030405c807f064e06fc12980c526a23bec39a88e121662d72062c02f188a3f245f9407f818a00ec03f8c44818b031403b80410e3e00ba062cfc900fe2fca060c04317223f245d340b99e8e002c0858db903020aec19680b90601021e02091ed1e8e002a03dc07b15fd01fe968807e805b008400380c100e600b420f832880ff001c57e932125ae2bd41168af280431b04003401980fe021c69b40078042001c0628018818f1a946c040c584a20cc40138e188187036c1e58070804f009c040805a80433f340034005800a008202ec00500b9005e0028016809300141ca400180020122060c00105b102fe0028798817b001414e40b9800a0a62015c005005502d6002828c816700140008708814f00144a640a1800a4ee204fc001272902760028eee8133001415140978002472a049c0012381023e0008864811b00142eb407f800a1762038c001095101be002825e809b001405c4037800203c200cc007006e0064000806f06360cc40fb804b005e)) (q (ReplayFast.packedGroup 2 0x1b8499080090016202c02e875f0dca21444c14009800e3a1c7469321268a46ec00581050d1e0892002c003000200140258043243e002403b806b0109001600381450006000400684b7001e0c6c184825100220f9c3eb9257192a00145f48be715d22d14029832f23f60be43408f2b12161c0a007c145001a) (q (ReplayFast.packedGroup 1 0x15b4004898f014a254a004c01b00060014087895d049200042b680091332055c2ef87f1005a260a004c0070042000400d8003000a043c4ae85a90ada) (ReplayFast.packedGroup 0 0x6c0028001021e00fa000c007000a000c000801b021e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30270 : (runProg 6 (evenMask 217) (s30270,get4 s30270 0) p30270).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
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
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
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
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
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
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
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
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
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
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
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
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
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
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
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
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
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
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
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
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4287 := (m.poolC true [19, 41] [32] 0 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4339 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4389 := (m.poolC true [22, 38] [16] 0 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4391 := (m.poolC true [22, 38] [32] 0 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4397 := (m.poolC true [22, 42] [16] 0 0 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4429 := (m.poolC true [25, 35] [16] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4437 := (m.poolC true [25, 38] [16] 0 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4440 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4521 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4557 := (m.poolC true [35, 38] [16] 0 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4589 := (m.poolC true [37, 38] [16] 0 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4625 := (m.poolC true [38, 42] [16] 0 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4637 := (m.poolC true [38, 59] [16] 0 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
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
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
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
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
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
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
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
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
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
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z6649 := (m.poolC false [43, 63] [12] 0 0 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  intro h8 h12 h15 h39 h44 h64 h72 h76 h79 h80 h84 h91 h94 h103 h108 h128
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u27 := (R u91 Z1360 91)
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
  have good : Claims4 f s30270 := ⟨⟨⟨⟨⟨⟨(R u1 Z18 1),Z3860,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1154,(R (R (R Z5382 u39 39) u84 84) u103 103),Z1154,Z1154⟩,⟨Z1966,Z5802,Z1966,Z1966⟩,⟨(R Z2838 u103 103),(R (R Z7645 u44 44) u108 108),(R Z2838 u103 103),(R Z2838 u103 103)⟩⟩,⟨⟨(R Z244 u77 77),Z4408,(R Z244 u77 77),(R Z244 u77 77)⟩,⟨Z1328,Z5469,Z1328,Z1328⟩,⟨Z2235,(R (R Z6724 u44 44) u108 108),Z2235,Z2235⟩,Z2992⟩,⟨⟨(R Z509 u76 76),(R (R Z4628 u39 39) u103 103),(R Z509 u76 76),(R Z509 u76 76)⟩,⟨(R (R (R u93 (R Z1499 u77 77) 93) u94 94) u125 125),Z5566,(R (R (R u93 (R Z1499 u77 77) 93) u94 94) u125 125),(R (R (R u93 (R Z1499 u77 77) 93) u94 94) u125 125)⟩,⟨(R u113 Z2507 113),Z6888,(R u113 Z2507 113),(R u113 Z2507 113)⟩,(R (R Z3258 u125 125) u128 128)⟩,⟨⟨(R Z962 u27 27),Z5150,(R Z962 u27 27),(R Z962 u27 27)⟩,⟨Z1800,Z5652,Z1800,Z1800⟩,⟨Z2671,(R (R (R (R Z7157 u44 44) u64 64) u108 108) u128 128),Z2671,Z2671⟩,Z3615⟩⟩,⟨⟨⟨Z35,Z3885,Z35,Z35⟩,⟨Z1187,(R Z5402 u84 84),Z1187,Z1187⟩,⟨(R u8 Z2050 8),(R (R Z5819 u39 39) u103 103),(R u8 Z2050 8),(R u8 Z2050 8)⟩,⟨Z2870,(R (R Z7686 u64 64) u128 128),Z2870,Z2870⟩⟩,⟨⟨(R Z296 u72 72),Z4446,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R Z1358 u94 94),(R (R Z5487 u39 39) u103 103),(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨(R u109 Z2315 109),Z6756,(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3028⟩,⟨⟨(R (R (R u12 Z588 12) u16 16) u44 44),Z4660,(R (R (R u12 Z588 12) u16 16) u44 44),(R (R (R u12 Z588 12) u16 16) u44 44)⟩,⟨(R u29 Z1568 29),Z5582,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u49 Z2526 49),Z6984,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3392⟩,⟨⟨Z1001,Z5190,Z1001,Z1001⟩,⟨Z1831,(R (R Z5727 u39 39) u103 103),Z1831,Z1831⟩,⟨Z2742,(R (R Z7331 u64 64) u128 128),Z2742,Z2742⟩,Z3671⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4256 u84 84),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u8 Z1213 8),Z5418,(R u8 Z1213 8),(R u8 Z1213 8)⟩,⟨(R u109 Z2116 109),(R (R Z5835 u39 39) u103 103),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u113 Z2921 113),(R (R Z7747 u64 64) u128 128),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u8 Z359 8),Z4551,(R u8 Z359 8),(R u8 Z359 8)⟩,⟨(R u91 Z1405 91),Z5511,(R u91 Z1405 91),(R u91 Z1405 91)⟩,⟨(R u109 Z2356 109),Z6812,(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3052⟩,⟨⟨(R u15 (R Z750 u13 13) 15),Z4718,(R u15 (R Z750 u13 13) 15),(R u15 (R Z750 u13 13) 15)⟩,⟨(R u80 Z1638 80),Z5615,(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨Z2575,Z7056,Z2575,Z2575⟩,Z3460⟩,⟨⟨(R u93 Z1076 93),(R (R (R Z5332 u39 39) u84 84) u103 103),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R Z1868 u108 108),Z5760,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨Z2772,(R (R Z7494 u44 44) u108 108),Z2772,Z2772⟩,Z3737⟩⟩,⟨⟨⟨(R u12 (R u8 Z152 8) 12),(R (R Z4339 u39 39) u103 103),(R u12 (R u8 Z152 8) 12),(R u12 (R u8 Z152 8) 12)⟩,⟨(R (R Z1252 u72 72) u84 84),Z5438,(R (R Z1252 u72 72) u84 84),(R (R Z1252 u72 72) u84 84)⟩,⟨(R Z2184 u108 108),Z5861,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z2970,(R (R Z7798 u44 44) u108 108),Z2970,Z2970⟩⟩,⟨⟨(R Z455 u77 77),Z4599,(R Z455 u77 77),(R Z455 u77 77)⟩,⟨(R u12 Z1432 12),Z5547,(R u12 Z1432 12),(R u12 Z1432 12)⟩,⟨(R u45 (R u15 Z2398 15) 45),(R (R Z6849 u44 44) u108 108),(R u45 (R u15 Z2398 15) 45),(R u45 (R u15 Z2398 15) 45)⟩,Z3158⟩,⟨⟨Z894,Z5100,Z894,Z894⟩,⟨Z1735,Z5633,Z1735,Z1735⟩,⟨(R u113 Z2616 113),Z7112,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3531⟩,⟨⟨Z1122,(R Z5351 u84 84),Z1122,Z1122⟩,⟨Z1938,Z5784,Z1938,Z1938⟩,⟨Z2789,Z7572,Z2789,Z2789⟩,Z3774⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3868,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1167,(R Z5389 u84 84),Z1167,Z1167⟩,⟨Z1972,Z5806,Z1972,Z1972⟩,⟨Z2843,(R (R Z7659 u64 64) u128 128),Z2843,Z2843⟩⟩,⟨⟨(R u8 Z262 8),Z4418,(R u8 Z262 8),(R u8 Z262 8)⟩,⟨Z1335,(R (R Z5473 u39 39) u103 103),Z1335,Z1335⟩,⟨(R Z2239 u108 108),Z6731,(R Z2239 u108 108),(R Z2239 u108 108)⟩,Z2996⟩,⟨⟨(R u15 (R u12 Z517 12) 15),(R (R Z4635 u39 39) u103 103),(R u15 (R u12 Z517 12) 15),(R u15 (R u12 Z517 12) 15)⟩,⟨(R u29 Z1504 29),Z5570,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u113 Z2511 113),(R (R Z6894 u44 44) u108 108),(R u113 Z2511 113),(R u113 Z2511 113)⟩,(R Z3263 u125 125)⟩,⟨⟨(R Z985 u84 84),Z5162,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R Z1813 u103 103),Z5712,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R Z2678 u84 84),(R (R Z7231 u44 44) u108 108),(R Z2678 u84 84),(R Z2678 u84 84)⟩,Z3619⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4155,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1196,(R Z5406 u84 84),Z1196,Z1196⟩,⟨Z2070,(R (R Z5823 u39 39) u103 103),Z2070,Z2070⟩,⟨Z2878,Z7707,Z2878,Z2878⟩⟩,⟨⟨Z300,Z4468,Z300,Z300⟩,⟨(R u91 Z1390 91),Z5494,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R (R u109 (R Z2328 u77 77) 109) u125 125),(R (R Z6772 u44 44) u108 108),(R (R u109 (R Z2328 u77 77) 109) u125 125),(R (R u109 (R Z2328 u77 77) 109) u125 125)⟩,(R u91 Z3032 91)⟩,⟨⟨(R (R Z692 u13 13) u16 16),Z4671,(R (R Z692 u13 13) u16 16),(R (R Z692 u13 13) u16 16)⟩,⟨(R u93 Z1583 93),Z5586,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u49 Z2532 49),(R (R Z7002 u44 44) u108 108),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3399⟩,⟨⟨Z1005,(R Z5317 u84 84),Z1005,Z1005⟩,⟨Z1845,(R (R Z5731 u39 39) u103 103),Z1845,Z1845⟩,⟨Z2749,(R (R Z7346 u44 44) u108 108),Z2749,Z2749⟩,Z3703⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4274 u84 84),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u8 Z1217 8),(R (R Z5423 u39 39) u103 103),(R u8 Z1217 8),(R u8 Z1217 8)⟩,⟨Z2133,Z5841,Z2133,Z2133⟩,⟨(R u113 Z2934 113),(R (R (R (R Z7753 u44 44) u64 64) u108 108) u128 128),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u8 Z366 8),(R (R Z4560 u39 39) u103 103),(R u8 Z366 8),(R u8 Z366 8)⟩,⟨(R u91 Z1409 91),Z5516,(R u91 Z1409 91),(R u91 Z1409 91)⟩,⟨(R u109 Z2360 109),Z6820,(R u109 Z2360 109),(R u109 Z2360 109)⟩,(R (R Z3075 u44 44) u64 64)⟩,⟨⟨(R u80 (R (R Z826 u76 76) u79 79) 80),Z4730,(R u80 (R (R Z826 u76 76) u79 79) 80),(R u80 (R (R Z826 u76 76) u79 79) 80)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5619,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2587 49),Z7064,(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3465⟩,⟨⟨Z1091,(R Z5337 u84 84),Z1091,Z1091⟩,⟨(R Z1894 u39 39),(R (R Z5764 u39 39) u103 103),(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨Z2776,Z7506,Z2776,Z2776⟩,Z3758⟩⟩,⟨⟨⟨(R u12 Z161 12),Z4368,(R u12 Z161 12),(R u12 Z161 12)⟩,⟨(R u93 (R u91 Z1281 91) 93),Z5454,(R u93 (R u91 Z1281 91) 93),(R u93 (R u91 Z1281 91) 93)⟩,⟨(R Z2188 u108 108),Z5866,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z2978,(R (R Z7811 u64 64) u128 128),Z2978,Z2978⟩⟩,⟨⟨(R u12 Z475 12),Z4610,(R u12 Z475 12),(R u12 Z475 12)⟩,⟨(R u91 Z1446 91),(R (R Z5551 u39 39) u103 103),(R u91 Z1446 91),(R u91 Z1446 91)⟩,⟨(R (R Z2433 u79 79) u103 103),Z6858,(R (R Z2433 u79 79) u103 103),(R (R Z2433 u79 79) u103 103)⟩,(R (R Z3182 u61 61) u64 64)⟩,⟨⟨Z907,Z5109,Z907,Z907⟩,⟨Z1751,Z5639,Z1751,Z1751⟩,⟨Z2633,(R (R Z7121 u44 44) u108 108),Z2633,Z2633⟩,Z3540⟩,⟨⟨Z1128,(R Z5368 u84 84),Z1128,Z1128⟩,⟨Z1946,(R (R Z5790 u39 39) u103 103),Z1946,Z1946⟩,⟨(R Z2813 u39 39),(R (R Z7598 u44 44) u108 108),(R Z2813 u39 39),(R Z2813 u39 39)⟩,Z3821⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3876,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1177,(R (R (R Z5393 u39 39) u84 84) u103 103),Z1177,Z1177⟩,⟨Z1976,Z5810,Z1976,Z1976⟩,⟨Z2850,(R (R Z7666 u64 64) u128 128),Z2850,Z2850⟩⟩,⟨⟨Z282,Z4432,Z282,Z282⟩,⟨Z1343,Z5478,Z1343,Z1343⟩,⟨(R u45 Z2298 45),Z6736,(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3000⟩,⟨⟨(R u91 Z558 91),(R (R Z4640 u39 39) u103 103),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u29 Z1508 29),Z5574,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u113 Z2515 113),Z6905,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3326⟩,⟨⟨Z993,(R (R Z5166 u39 39) u103 103),Z993,Z993⟩,⟨Z1818,(R (R Z5717 u39 39) u103 103),Z1818,Z1818⟩,⟨(R u49 Z2693 49),(R (R Z7271 u64 64) u128 128),(R u49 Z2693 49),(R u49 Z2693 49)⟩,Z3639⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4163,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1200,(R Z5410 u84 84),Z1200,Z1200⟩,⟨(R (R Z2080 u72 72) u103 103),(R (R Z5827 u39 39) u103 103),(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,⟨(R Z2887 u128 128),(R (R Z7722 u64 64) u128 128),(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨(R (R Z347 u72 72) u79 79),(R (R Z4522 u39 39) u103 103),(R (R Z347 u72 72) u79 79),(R (R Z347 u72 72) u79 79)⟩,⟨(R u91 Z1394 91),Z5498,(R u91 Z1394 91),(R u91 Z1394 91)⟩,⟨(R u45 Z2332 45),Z6795,(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3037⟩,⟨⟨(R u80 Z708 80),Z4690,(R u80 Z708 80),(R u80 Z708 80)⟩,⟨Z1606,Z5605,Z1606,Z1606⟩,⟨(R u113 Z2552 113),(R (R Z7015 u64 64) u128 128),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3434⟩,⟨⟨Z1009,(R Z5322 u84 84),Z1009,Z1009⟩,⟨Z1851,Z5749,Z1851,Z1851⟩,⟨Z2754,(R (R Z7363 u44 44) u108 108),Z2754,Z2754⟩,Z3715⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4287 u84 84),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u8 Z1221 8),Z5427,(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨(R Z2158 u44 44),Z5845,(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨Z2949,(R (R Z7775 u64 64) u128 128),Z2949,Z2949⟩⟩,⟨⟨(R (R u8 Z375 8) u16 16),Z4584,(R (R u8 Z375 8) u16 16),(R (R u8 Z375 8) u16 16)⟩,⟨Z1413,(R (R Z5534 u39 39) u103 103),Z1413,Z1413⟩,⟨(R u109 Z2364 109),(R (R Z6828 u64 64) u128 128),(R u109 Z2364 109),(R u109 Z2364 109)⟩,Z3087⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z5075 u84 84),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5624,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2602 113),Z7084,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3495⟩,⟨⟨Z1105,(R Z5342 u84 84),Z1105,Z1105⟩,⟨(R Z1920 u103 103),Z5768,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2780,(R (R Z7532 u44 44) u108 108),Z2780,Z2780⟩,Z3762⟩⟩,⟨⟨⟨(R (R (R Z192 u72 72) u76 76) u84 84),(R (R Z4389 u39 39) u103 103),(R (R (R Z192 u72 72) u76 76) u84 84),(R (R (R Z192 u72 72) u76 76) u84 84)⟩,⟨(R u93 (R u91 Z1293 91) 93),Z5460,(R u93 (R u91 Z1293 91) 93),(R u93 (R u91 Z1293 91) 93)⟩,⟨(R Z2211 u44 44),Z6713,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨Z2984,(R (R (R (R Z7822 u44 44) u64 64) u108 108) u128 128),Z2984,Z2984⟩⟩,⟨⟨Z492,Z4619,Z492,Z492⟩,⟨(R u29 Z1470 29),Z5558,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R Z6866 u44 44) u108 108),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,(R (R (R Z3207 u94 94) u125 125) u128 128)⟩,⟨⟨(R Z930 u84 84),Z5117,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1759,Z5643,Z1759,Z1759⟩,⟨Z2648,Z7141,Z2648,Z2648⟩,Z3564⟩,⟨⟨Z1137,(R Z5373 u84 84),Z1137,Z1137⟩,⟨Z1950,(R (R Z5794 u39 39) u103 103),Z1950,Z1950⟩,⟨Z2820,(R (R Z7612 u44 44) u108 108),Z2820,Z2820⟩,Z3827⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3880,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1181,(R Z5398 u84 84),Z1181,Z1181⟩,⟨(R u8 Z2045 8),Z5814,(R u8 Z2045 8),(R u8 Z2045 8)⟩,⟨(R Z2865 u64 64),(R (R (R (R Z7672 u44 44) u64 64) u108 108) u128 128),(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨Z292,(R (R Z4438 u39 39) u103 103),Z292,Z292⟩,⟨Z1353,(R (R Z5483 u39 39) u103 103),Z1353,Z1353⟩,⟨(R u45 Z2306 45),Z6742,(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3011⟩,⟨⟨(R u12 Z573 12),(R (R Z4646 u39 39) u103 103),(R u12 Z573 12),(R u12 Z573 12)⟩,⟨(R u29 Z1555 29),Z5578,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2519 113),Z6948,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3335⟩,⟨⟨Z997,(R (R Z5171 u39 39) u103 103),Z997,Z997⟩,⟨Z1824,Z5723,Z1824,Z1824⟩,⟨(R u113 Z2719 113),Z7309,(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3651⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4184,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u8 Z1204 8),(R Z5414 u84 84),(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨(R u45 Z2084 45),(R (R Z5831 u39 39) u103 103),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R Z2891 u128 128),(R (R Z7734 u44 44) u108 108),(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩,⟨⟨(R (R (R Z351 u72 72) u79 79) u103 103),Z4530,(R (R (R Z351 u72 72) u79 79) u103 103),(R (R (R Z351 u72 72) u79 79) u103 103)⟩,⟨(R u91 Z1401 91),Z5502,(R u91 Z1401 91),(R u91 Z1401 91)⟩,⟨(R u45 Z2336 45),Z6806,(R u45 Z2336 45),(R u45 Z2336 45)⟩,(R u91 Z3043 91)⟩,⟨⟨(R (R u15 (R Z745 u13 13) 15) u16 16),Z4708,(R (R u15 (R Z745 u13 13) 15) u16 16),(R (R u15 (R Z745 u13 13) 15) u16 16)⟩,⟨(R (R Z1629 u16 16) u64 64),Z5610,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u113 Z2556 113),Z7039,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3454⟩,⟨⟨Z1042,(R Z5326 u84 84),Z1042,Z1042⟩,⟨Z1863,Z5754,Z1863,Z1863⟩,⟨Z2768,(R (R (R (R Z7382 u44 44) u64 64) u108 108) u128 128),Z2768,Z2768⟩,Z3722⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4310 u84 84),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1242,Z5433,Z1242,Z1242⟩,⟨Z2172,Z5857,Z2172,Z2172⟩,⟨Z2962,(R (R (R (R Z7781 u44 44) u64 64) u108 108) u128 128),Z2962,Z2962⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4591 u39 39) u103 103),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1428,(R (R Z5543 u39 39) u103 103),Z1428,Z1428⟩,⟨(R u45 Z2385 45),Z6840,(R u45 Z2385 45),(R u45 Z2385 45)⟩,(R (R Z3101 u108 108) u128 128)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5086 u84 84),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1712,(R (R Z5628 u39 39) u103 103),Z1712,Z1712⟩,⟨(R u113 Z2612 113),Z7101,(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3512⟩,⟨⟨Z1117,(R Z5346 u84 84),Z1117,Z1117⟩,⟨Z1928,Z5775,Z1928,Z1928⟩,⟨Z2784,(R (R (R (R Z7551 u44 44) u64 64) u108 108) u128 128),Z2784,Z2784⟩,Z3767⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4394,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1315,(R (R Z5465 u39 39) u103 103),Z1315,Z1315⟩,⟨Z2230,Z6719,Z2230,Z2230⟩,⟨Z2988,(R (R (R (R Z7831 u44 44) u64 64) u108 108) u128 128),Z2988,Z2988⟩⟩,⟨⟨Z505,(R (R Z4624 u39 39) u103 103),Z505,Z505⟩,⟨(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R Z5562 u39 39) u103 103),(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R u29 (R Z1483 u13 13) 29) u61 61)⟩,⟨(R u80 Z2476 80),(R (R Z6882 u64 64) u128 128),(R u80 Z2476 80),(R u80 Z2476 80)⟩,(R (R Z3234 u61 61) u64 64)⟩,⟨⟨Z934,Z5125,Z934,Z934⟩,⟨Z1763,Z5648,Z1763,Z1763⟩,⟨Z2662,(R (R Z7151 u64 64) u128 128),Z2662,Z2662⟩,Z3591⟩,⟨⟨(R Z1145 u94 94),(R Z5378 u84 84),(R Z1145 u94 94),(R Z1145 u94 94)⟩,⟨Z1957,Z5798,Z1957,Z1957⟩,⟨(R Z2834 u103 103),(R (R Z7632 u64 64) u128 128),(R Z2834 u103 103),(R Z2834 u103 103)⟩,Z3848⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3861,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1155,(R Z5385 u84 84),Z1155,Z1155⟩,⟨Z1967,Z5803,Z1967,Z1967⟩,⟨(R Z2839 u103 103),Z7646,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨Z247,Z4410,Z247,Z247⟩,⟨Z1329,Z5470,Z1329,Z1329⟩,⟨(R Z2236 u108 108),Z6725,(R Z2236 u108 108),(R Z2236 u108 108)⟩,Z2993⟩,⟨⟨(R Z511 u76 76),(R (R Z4631 u39 39) u103 103),(R Z511 u76 76),(R Z511 u76 76)⟩,⟨(R u29 Z1501 29),Z5567,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u113 Z2508 113),Z6889,(R u113 Z2508 113),(R u113 Z2508 113)⟩,(R (R Z3259 u125 125) u128 128)⟩,⟨⟨(R u91 Z979 91),(R (R Z5157 u39 39) u103 103),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1801,(R (R Z5709 u39 39) u103 103),Z1801,Z1801⟩,⟨Z2675,(R (R Z7162 u64 64) u128 128),Z2675,Z2675⟩,Z3616⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3886,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1190,(R Z5403 u84 84),Z1190,Z1190⟩,⟨(R Z2051 u39 39),(R (R Z5820 u39 39) u103 103),(R Z2051 u39 39),(R Z2051 u39 39)⟩,⟨Z2872,(R (R Z7687 u64 64) u128 128),Z2872,Z2872⟩⟩,⟨⟨(R Z297 u72 72),Z4452,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨(R Z1359 u94 94),Z5488,(R Z1359 u94 94),(R Z1359 u94 94)⟩,⟨(R u109 Z2318 109),Z6761,(R u109 Z2318 109),(R u109 Z2318 109)⟩,(R u91 Z3029 91)⟩,⟨⟨(R (R (R u12 Z590 12) u16 16) u44 44),Z4666,(R (R (R u12 Z590 12) u16 16) u44 44),(R (R (R u12 Z590 12) u16 16) u44 44)⟩,⟨(R u29 (R u15 Z1569 15) 29),Z5583,(R u29 (R u15 Z1569 15) 29),(R u29 (R u15 Z1569 15) 29)⟩,⟨(R u49 Z2527 49),(R (R Z6991 u64 64) u128 128),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3393⟩,⟨⟨Z1002,(R Z5313 u84 84),Z1002,Z1002⟩,⟨Z1834,(R (R Z5728 u39 39) u103 103),Z1834,Z1834⟩,⟨Z2743,Z7335,Z2743,Z2743⟩,Z3672⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z4258 u84 84),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1214,Z5420,Z1214,Z1214⟩,⟨(R u109 Z2121 109),(R (R Z5836 u39 39) u103 103),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u113 Z2927 113),(R (R Z7748 u44 44) u108 108),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u8 Z360 8),Z4556,(R u8 Z360 8),(R u8 Z360 8)⟩,⟨(R u91 Z1406 91),Z5512,(R u91 Z1406 91),(R u91 Z1406 91)⟩,⟨(R u109 Z2357 109),(R (R Z6817 u64 64) u128 128),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3054⟩,⟨⟨(R u80 Z819 80),Z4719,(R u80 Z819 80),(R u80 Z819 80)⟩,⟨(R u80 Z1640 80),Z5616,(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u49 Z2578 49),Z7057,(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3462⟩,⟨⟨(R u93 Z1077 93),(R Z5334 u84 84),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R Z1869 u108 108),(R (R Z5761 u39 39) u103 103),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨Z2773,(R (R Z7500 u64 64) u128 128),Z2773,Z2773⟩,Z3738⟩⟩,⟨⟨⟨(R u12 (R u8 Z158 8) 12),(R (R Z4340 u39 39) u103 103),(R u12 (R u8 Z158 8) 12),(R u12 (R u8 Z158 8) 12)⟩,⟨(R (R Z1253 u72 72) u84 84),Z5439,(R (R Z1253 u72 72) u84 84),(R (R Z1253 u72 72) u84 84)⟩,⟨(R Z2185 u108 108),Z5863,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z2973,(R (R Z7801 u44 44) u108 108),Z2973,Z2973⟩⟩,⟨⟨Z459,Z4602,Z459,Z459⟩,⟨(R u12 Z1433 12),Z5548,(R u12 Z1433 12),(R u12 Z1433 12)⟩,⟨(R u109 Z2409 109),(R (R Z6855 u64 64) u128 128),(R u109 Z2409 109),(R u109 Z2409 109)⟩,(R (R Z3179 u61 61) u64 64)⟩,⟨⟨Z900,Z5101,Z900,Z900⟩,⟨Z1736,Z5634,Z1736,Z1736⟩,⟨(R u113 Z2617 113),Z7114,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3533⟩,⟨⟨Z1124,(R Z5363 u84 84),Z1124,Z1124⟩,⟨Z1940,Z5785,Z1940,Z1940⟩,⟨Z2792,(R (R Z7577 u64 64) u128 128),Z2792,Z2792⟩,Z3794⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3873,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1169,(R (R (R Z5390 u39 39) u84 84) u103 103),Z1169,Z1169⟩,⟨Z1973,Z5807,Z1973,Z1973⟩,⟨Z2844,(R (R Z7660 u44 44) u108 108),Z2844,Z2844⟩⟩,⟨⟨(R u8 Z263 8),Z4420,(R u8 Z263 8),(R u8 Z263 8)⟩,⟨Z1336,Z5475,Z1336,Z1336⟩,⟨(R Z2240 u108 108),Z6732,(R Z2240 u108 108),(R Z2240 u108 108)⟩,Z2997⟩,⟨⟨(R u15 (R u12 Z519 12) 15),(R (R Z4636 u39 39) u103 103),(R u15 (R u12 Z519 12) 15),(R u15 (R u12 Z519 12) 15)⟩,⟨(R u29 Z1505 29),Z5571,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2512 113),Z6895,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3317⟩,⟨⟨Z990,Z5163,Z990,Z990⟩,⟨(R Z1814 u103 103),Z5713,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R Z2679 u84 84),(R (R Z7237 u64 64) u128 128),(R Z2679 u84 84),(R Z2679 u84 84)⟩,Z3620⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4156,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1197,(R Z5407 u84 84),Z1197,Z1197⟩,⟨Z2073,(R (R Z5824 u39 39) u103 103),Z2073,Z2073⟩,⟨Z2879,(R (R Z7711 u64 64) u128 128),Z2879,Z2879⟩⟩,⟨⟨(R u15 (R u8 Z302 8) 15),Z4519,(R u15 (R u8 Z302 8) 15),(R u15 (R u8 Z302 8) 15)⟩,⟨(R u91 Z1391 91),Z5495,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2329,(R (R Z6778 u64 64) u128 128),Z2329,Z2329⟩,Z3033⟩,⟨⟨(R (R Z693 u13 13) u16 16),Z4672,(R (R Z693 u13 13) u16 16),(R (R Z693 u13 13) u16 16)⟩,⟨(R u93 (R u91 Z1590 91) 93),Z5598,(R u93 (R u91 Z1590 91) 93),(R u93 (R u91 Z1590 91) 93)⟩,⟨(R u113 Z2549 113),(R (R Z7009 u44 44) u108 108),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3412⟩,⟨⟨Z1006,(R Z5318 u84 84),Z1006,Z1006⟩,⟨Z1847,Z5743,Z1847,Z1847⟩,⟨Z2750,Z7347,Z2750,Z2750⟩,Z3707⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4276 u84 84),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u8 Z1218 8),Z5424,(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨Z2136,Z5842,Z2136,Z2136⟩,⟨(R Z2942 u125 125),(R (R Z7769 u44 44) u108 108),(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩,⟨⟨(R u8 Z369 8),Z4564,(R u8 Z369 8),(R u8 Z369 8)⟩,⟨(R u91 Z1410 91),Z5519,(R u91 Z1410 91),(R u91 Z1410 91)⟩,⟨(R u109 Z2361 109),Z6821,(R u109 Z2361 109),(R u109 Z2361 109)⟩,(R (R Z3078 u44 44) u64 64)⟩,⟨⟨(R u80 (R (R (R Z828 u72 72) u76 76) u79 79) 80),Z4731,(R u80 (R (R (R Z828 u72 72) u76 76) u79 79) 80),(R u80 (R (R (R Z828 u72 72) u76 76) u79 79) 80)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5621,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2588 49),(R (R Z7067 u64 64) u128 128),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3467⟩,⟨⟨Z1095,(R Z5338 u84 84),Z1095,Z1095⟩,⟨(R u109 Z1905 109),(R (R Z5765 u39 39) u103 103),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2777,(R (R Z7511 u64 64) u128 128),Z2777,Z2777⟩,Z3759⟩⟩,⟨⟨⟨(R (R (R Z188 u72 72) u76 76) u84 84),Z4370,(R (R (R Z188 u72 72) u76 76) u84 84),(R (R (R Z188 u72 72) u76 76) u84 84)⟩,⟨(R u93 Z1286 93),Z5455,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2189,Z5867,Z2189,Z2189⟩,⟨Z2979,(R (R Z7814 u64 64) u128 128),Z2979,Z2979⟩⟩,⟨⟨Z478,Z4611,Z478,Z478⟩,⟨Z1452,Z5553,Z1452,Z1452⟩,⟨Z2435,(R (R Z6862 u64 64) u128 128),Z2435,Z2435⟩,(R Z3183 u61 61)⟩,⟨⟨Z926,Z5111,Z926,Z926⟩,⟨Z1752,Z5640,Z1752,Z1752⟩,⟨Z2639,(R (R Z7127 u64 64) u128 128),Z2639,Z2639⟩,Z3542⟩,⟨⟨Z1131,(R Z5369 u84 84),Z1131,Z1131⟩,⟨Z1947,(R (R Z5791 u39 39) u103 103),Z1947,Z1947⟩,⟨Z2815,(R (R Z7604 u64 64) u128 128),Z2815,Z2815⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3877,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1178,(R (R (R Z5394 u39 39) u84 84) u103 103),Z1178,Z1178⟩,⟨Z2030,Z5811,Z2030,Z2030⟩,⟨Z2852,(R (R Z7667 u44 44) u108 108),Z2852,Z2852⟩⟩,⟨⟨Z283,Z4434,Z283,Z283⟩,⟨Z1347,Z5480,Z1347,Z1347⟩,⟨(R u45 Z2299 45),Z6737,(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3004⟩,⟨⟨(R (R Z560 u76 76) u79 79),(R (R Z4642 u39 39) u103 103),(R (R Z560 u76 76) u79 79),(R (R Z560 u76 76) u79 79)⟩,⟨(R u29 Z1509 29),Z5575,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u113 Z2516 113),Z6909,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3327⟩,⟨⟨Z994,(R (R Z5168 u39 39) u103 103),Z994,Z994⟩,⟨Z1819,Z5718,Z1819,Z1819⟩,⟨(R u113 Z2708 113),(R (R Z7275 u44 44) u108 108),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3642⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4164,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1201,(R Z5411 u84 84),Z1201,Z1201⟩,⟨(R (R Z2081 u72 72) u103 103),(R (R Z5828 u39 39) u103 103),(R (R Z2081 u72 72) u103 103),(R (R Z2081 u72 72) u103 103)⟩,⟨(R Z2888 u128 128),(R (R Z7726 u64 64) u128 128),(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨(R (R (R Z348 u72 72) u79 79) u103 103),(R (R Z4523 u39 39) u103 103),(R (R (R Z348 u72 72) u79 79) u103 103),(R (R (R Z348 u72 72) u79 79) u103 103)⟩,⟨(R u91 Z1395 91),Z5499,(R u91 Z1395 91),(R u91 Z1395 91)⟩,⟨(R u45 Z2333 45),(R (R Z6799 u44 44) u108 108),(R u45 Z2333 45),(R u45 Z2333 45)⟩,(R u91 Z3038 91)⟩,⟨⟨(R u80 Z710 80),Z4691,(R u80 Z710 80),(R u80 Z710 80)⟩,⟨Z1617,Z5607,Z1617,Z1617⟩,⟨(R u113 Z2553 113),(R (R Z7017 u44 44) u108 108),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3437⟩,⟨⟨Z1011,(R Z5323 u84 84),Z1011,Z1011⟩,⟨Z1854,Z5751,Z1854,Z1854⟩,⟨Z2762,(R (R Z7370 u44 44) u108 108),Z2762,Z2762⟩,Z3716⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4300 u84 84),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1229,Z5428,Z1229,Z1229⟩,⟨(R Z2159 u44 44),Z5849,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨Z2953,(R (R Z7776 u44 44) u108 108),Z2953,Z2953⟩⟩,⟨⟨(R (R u8 Z377 8) u16 16),Z4588,(R (R u8 Z377 8) u16 16),(R (R u8 Z377 8) u16 16)⟩,⟨(R u12 Z1425 12),Z5538,(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨(R u109 Z2365 109),Z6831,(R u109 Z2365 109),(R u109 Z2365 109)⟩,Z3093⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R (R Z5080 u39 39) u84 84) u103 103),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5625 u39 39) u103 103),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2603 113),Z7089,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3498⟩,⟨⟨Z1108,(R Z5343 u84 84),Z1108,Z1108⟩,⟨Z1924,Z5770,Z1924,Z1924⟩,⟨Z2781,(R (R Z7545 u64 64) u128 128),Z2781,Z2781⟩,Z3763⟩⟩,⟨⟨⟨(R (R (R Z193 u72 72) u76 76) u84 84),(R (R Z4390 u39 39) u103 103),(R (R (R Z193 u72 72) u76 76) u84 84),(R (R (R Z193 u72 72) u76 76) u84 84)⟩,⟨(R u93 Z1299 93),Z5462,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R Z2212 u44 44),Z6714,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z2985,(R (R (R (R Z7826 u44 44) u64 64) u108 108) u128 128),Z2985,Z2985⟩⟩,⟨⟨Z502,Z4620,Z502,Z502⟩,⟨(R u29 Z1473 29),(R (R Z5559 u39 39) u103 103),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R (R (R Z2460 u16 16) u44 44) u64 64),(R (R (R (R Z6868 u44 44) u64 64) u108 108) u128 128),(R (R (R Z2460 u16 16) u44 44) u64 64),(R (R (R Z2460 u16 16) u44 44) u64 64)⟩,(R (R (R Z3208 u94 94) u125 125) u128 128)⟩,⟨⟨(R Z931 u84 84),Z5118,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1760,Z5644,Z1760,Z1760⟩,⟨Z2651,(R (R Z7145 u44 44) u108 108),Z2651,Z2651⟩,Z3566⟩,⟨⟨Z1140,(R (R (R Z5374 u39 39) u84 84) u103 103),Z1140,Z1140⟩,⟨Z1951,(R (R Z5795 u39 39) u103 103),Z1951,Z1951⟩,⟨Z2822,(R (R (R (R Z7617 u44 44) u64 64) u108 108) u128 128),Z2822,Z2822⟩,Z3829⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3881,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1182,(R Z5399 u84 84),Z1182,Z1182⟩,⟨(R u8 Z2046 8),Z5815,(R u8 Z2046 8),(R u8 Z2046 8)⟩,⟨(R Z2866 u64 64),(R (R Z7677 u64 64) u128 128),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨Z293,(R (R Z4439 u39 39) u103 103),Z293,Z293⟩,⟨(R Z1354 u94 94),(R (R Z5484 u39 39) u103 103),(R Z1354 u94 94),(R Z1354 u94 94)⟩,⟨(R (R u45 (R Z2312 u13 13) 45) u61 61),(R (R Z6747 u64 64) u128 128),(R (R u45 (R Z2312 u13 13) 45) u61 61),(R (R u45 (R Z2312 u13 13) 45) u61 61)⟩,Z3016⟩,⟨⟨(R u12 Z579 12),(R (R Z4647 u39 39) u103 103),(R u12 Z579 12),(R u12 Z579 12)⟩,⟨(R u29 (R u15 Z1556 15) 29),Z5579,(R u29 (R u15 Z1556 15) 29),(R u29 (R u15 Z1556 15) 29)⟩,⟨(R u113 Z2520 113),Z6974,(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z3337⟩,⟨⟨Z998,Z5182,Z998,Z998⟩,⟨Z1825,Z5724,Z1825,Z1825⟩,⟨(R u113 Z2720 113),(R (R Z7313 u44 44) u108 108),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3656⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4187,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u8 Z1207 8),(R Z5415 u84 84),(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨Z2107,(R (R Z5832 u39 39) u103 103),Z2107,Z2107⟩,⟨(R Z2892 u128 128),(R (R Z7741 u44 44) u108 108),(R Z2892 u128 128),(R Z2892 u128 128)⟩⟩,⟨⟨(R u8 Z354 8),Z4539,(R u8 Z354 8),(R u8 Z354 8)⟩,⟨(R u91 Z1402 91),Z5505,(R u91 Z1402 91),(R u91 Z1402 91)⟩,⟨(R u45 Z2337 45),Z6807,(R u45 Z2337 45),(R u45 Z2337 45)⟩,(R u91 Z3044 91)⟩,⟨⟨(R (R u15 (R Z746 u13 13) 15) u16 16),Z4710,(R (R u15 (R Z746 u13 13) 15) u16 16),(R (R u15 (R Z746 u13 13) 15) u16 16)⟩,⟨(R (R Z1630 u16 16) u64 64),Z5611,(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R u113 Z2557 113),Z7041,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3455⟩,⟨⟨(R u29 Z1044 29),(R Z5329 u84 84),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R Z1865 u108 108),Z5755,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨Z2769,(R (R Z7387 u64 64) u128 128),Z2769,Z2769⟩,Z3724⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4314,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R Z1248 u72 72) u84 84),Z5434,(R (R Z1248 u72 72) u84 84),(R (R Z1248 u72 72) u84 84)⟩,⟨Z2179,Z5858,Z2179,Z2179⟩,⟨Z2964,(R (R Z7786 u64 64) u128 128),Z2964,Z2964⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4592 u39 39) u103 103),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u12 Z1429 12),Z5544,(R u12 Z1429 12),(R u12 Z1429 12)⟩,⟨(R u45 (R u15 Z2386 15) 45),(R (R Z6841 u44 44) u108 108),(R u45 (R u15 Z2386 15) 45),(R u45 (R u15 Z2386 15) 45)⟩,(R Z3102 u108 108)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5092,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1723,(R (R Z5629 u39 39) u103 103),Z1723,Z1723⟩,⟨(R u113 Z2613 113),(R (R Z7106 u64 64) u128 128),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3527⟩,⟨⟨Z1118,(R Z5347 u84 84),Z1118,Z1118⟩,⟨Z1931,Z5777,Z1931,Z1931⟩,⟨Z2785,(R (R Z7556 u64 64) u128 128),Z2785,Z2785⟩,Z3769⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4397,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1316,Z5466,Z1316,Z1316⟩,⟨Z2231,Z6720,Z2231,Z2231⟩,⟨Z2989,(R (R (R (R Z7832 u44 44) u64 64) u108 108) u128 128),Z2989,Z2989⟩⟩,⟨⟨(R Z506 u76 76),(R (R Z4625 u39 39) u103 103),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R u93 Z1489 93),(R (R Z5563 u39 39) u103 103),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R (R Z2482 u108 108) u128 128),(R (R Z6883 u64 64) u128 128),(R (R Z2482 u108 108) u128 128),(R (R Z2482 u108 108) u128 128)⟩,(R (R Z3235 u61 61) u64 64)⟩,⟨⟨Z936,(R (R Z5140 u39 39) u103 103),Z936,Z936⟩,⟨Z1765,Z5649,Z1765,Z1765⟩,⟨Z2665,(R (R Z7152 u44 44) u108 108),Z2665,Z2665⟩,Z3595⟩,⟨⟨(R Z1146 u94 94),(R Z5379 u84 84),(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨Z1960,Z5799,Z1960,Z1960⟩,⟨Z2835,(R (R Z7636 u44 44) u108 108),Z2835,Z2835⟩,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3864,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1157,(R Z5387 u84 84),Z1157,Z1157⟩,⟨Z1969,Z5804,Z1969,Z1969⟩,⟨Z2840,(R (R Z7653 u44 44) u108 108),Z2840,Z2840⟩⟩,⟨⟨(R u8 Z260 8),Z4414,(R u8 Z260 8),(R u8 Z260 8)⟩,⟨Z1330,Z5471,Z1330,Z1330⟩,⟨(R Z2237 u108 108),Z6726,(R Z2237 u108 108),(R Z2237 u108 108)⟩,Z2994⟩,⟨⟨Z512,(R (R Z4632 u39 39) u103 103),Z512,Z512⟩,⟨(R u29 Z1502 29),Z5568,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u113 Z2509 113),Z6890,(R u113 Z2509 113),(R u113 Z2509 113)⟩,(R (R Z3260 u125 125) u128 128)⟩,⟨⟨(R u91 Z980 91),Z5158,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1811,Z5710,Z1811,Z1811⟩,⟨(R Z2676 u84 84),(R (R Z7169 u64 64) u128 128),(R Z2676 u84 84),(R Z2676 u84 84)⟩,Z3617⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4132,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1193,(R Z5404 u84 84),Z1193,Z1193⟩,⟨Z2067,(R (R Z5821 u39 39) u103 103),Z2067,Z2067⟩,⟨Z2873,(R (R Z7698 u44 44) u108 108),Z2873,Z2873⟩⟩,⟨⟨Z298,Z4462,Z298,Z298⟩,⟨(R u91 Z1388 91),Z5489,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u109 Z2319 109),(R (R Z6763 u64 64) u128 128),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3030⟩,⟨⟨(R (R (R u12 Z591 12) u16 16) u44 44),Z4668,(R (R (R u12 Z591 12) u16 16) u44 44),(R (R (R u12 Z591 12) u16 16) u44 44)⟩,⟨(R u93 (R u91 Z1580 91) 93),Z5584,(R u93 (R u91 Z1580 91) 93),(R u93 (R u91 Z1580 91) 93)⟩,⟨(R u49 Z2530 49),Z6993,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3395⟩,⟨⟨Z1003,(R Z5314 u84 84),Z1003,Z1003⟩,⟨Z1837,(R (R Z5729 u39 39) u103 103),Z1837,Z1837⟩,⟨Z2746,(R (R Z7336 u44 44) u108 108),Z2746,Z2746⟩,Z3675⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4260 u84 84),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u8 Z1215 8),Z5421,(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨(R u109 Z2122 109),(R (R Z5837 u39 39) u103 103),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u113 Z2928 113),(R (R Z7749 u44 44) u108 108),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u8 Z363 8),(R (R Z4557 u39 39) u103 103),(R u8 Z363 8),(R u8 Z363 8)⟩,⟨(R u91 Z1407 91),(R (R Z5513 u39 39) u103 103),(R u91 Z1407 91),(R u91 Z1407 91)⟩,⟨(R u109 Z2358 109),Z6818,(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3056⟩,⟨⟨(R u80 (R (R (R Z824 u72 72) u76 76) u79 79) 80),Z4724,(R u80 (R (R (R Z824 u72 72) u76 76) u79 79) 80),(R u80 (R (R (R Z824 u72 72) u76 76) u79 79) 80)⟩,⟨(R u80 Z1649 80),(R (R Z5617 u39 39) u103 103),(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u49 Z2579 49),Z7060,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3463⟩,⟨⟨(R u93 Z1082 93),(R Z5335 u84 84),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R Z1870 u108 108),(R (R Z5762 u39 39) u103 103),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨Z2774,Z7501,Z2774,Z2774⟩,Z3741⟩⟩,⟨⟨⟨(R u12 (R u8 Z159 8) 12),Z4362,(R u12 (R u8 Z159 8) 12),(R u12 (R u8 Z159 8) 12)⟩,⟨Z1254,Z5441,Z1254,Z1254⟩,⟨(R Z2186 u108 108),Z5864,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z2975,(R (R (R (R Z7802 u44 44) u64 64) u108 108) u128 128),Z2975,Z2975⟩⟩,⟨⟨(R u12 Z471 12),Z4603,(R u12 Z471 12),(R u12 Z471 12)⟩,⟨(R u91 Z1440 91),Z5549,(R u91 Z1440 91),(R u91 Z1440 91)⟩,⟨(R u109 Z2411 109),(R (R Z6856 u44 44) u108 108),(R u109 Z2411 109),(R u109 Z2411 109)⟩,(R (R Z3180 u61 61) u64 64)⟩,⟨⟨Z901,Z5102,Z901,Z901⟩,⟨Z1749,Z5637,Z1749,Z1749⟩,⟨Z2626,(R (R Z7117 u64 64) u128 128),Z2626,Z2626⟩,Z3536⟩,⟨⟨Z1125,(R (R (R Z5365 u39 39) u84 84) u103 103),Z1125,Z1125⟩,⟨Z1943,Z5788,Z1943,Z1943⟩,⟨Z2796,Z7582,Z2796,Z2796⟩,Z3799⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3874,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1172,(R (R (R Z5391 u39 39) u84 84) u103 103),Z1172,Z1172⟩,⟨Z1974,Z5808,Z1974,Z1974⟩,⟨Z2846,Z7661,Z2846,Z2846⟩⟩,⟨⟨Z267,Z4426,Z267,Z267⟩,⟨Z1337,Z5476,Z1337,Z1337⟩,⟨Z2241,Z6734,Z2241,Z2241⟩,Z2998⟩,⟨⟨(R u12 Z521 12),(R (R Z4637 u39 39) u103 103),(R u12 Z521 12),(R u12 Z521 12)⟩,⟨(R u29 Z1506 29),Z5572,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u113 Z2513 113),Z6896,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3318⟩,⟨⟨Z991,Z5164,Z991,Z991⟩,⟨Z1815,Z5715,Z1815,Z1815⟩,⟨(R Z2680 u84 84),(R (R Z7247 u64 64) u128 128),(R Z2680 u84 84),(R Z2680 u84 84)⟩,Z3632⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4159 u39 39) u103 103),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1198,(R Z5408 u84 84),Z1198,Z1198⟩,⟨(R (R Z2078 u72 72) u103 103),(R (R Z5825 u39 39) u103 103),(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨Z2882,(R (R Z7716 u44 44) u108 108),Z2882,Z2882⟩⟩,⟨⟨(R u15 (R u8 Z305 8) 15),Z4520,(R u15 (R u8 Z305 8) 15),(R u15 (R u8 Z305 8) 15)⟩,⟨(R u91 Z1392 91),Z5496,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u45 Z2330 45),Z6793,(R u45 Z2330 45),(R u45 Z2330 45)⟩,(R u91 Z3034 91)⟩,⟨⟨(R (R Z694 u13 13) u16 16),Z4686,(R (R Z694 u13 13) u16 16),(R (R Z694 u13 13) u16 16)⟩,⟨(R u93 (R u91 Z1592 91) 93),Z5599,(R u93 (R u91 Z1592 91) 93),(R u93 (R u91 Z1592 91) 93)⟩,⟨(R u113 Z2550 113),Z7011,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3432⟩,⟨⟨Z1007,(R (R (R Z5319 u39 39) u84 84) u103 103),Z1007,Z1007⟩,⟨Z1848,Z5744,Z1848,Z1848⟩,⟨Z2751,(R (R Z7352 u64 64) u128 128),Z2751,Z2751⟩,Z3708⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4280 u84 84),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1219,Z5425,Z1219,Z1219⟩,⟨Z2156,Z5843,Z2156,Z2156⟩,⟨Z2946,Z7770,Z2946,Z2946⟩⟩,⟨⟨(R u8 Z372 8),Z4576,(R u8 Z372 8),(R u8 Z372 8)⟩,⟨(R u91 Z1411 91),Z5532,(R u91 Z1411 91),(R u91 Z1411 91)⟩,⟨(R u109 Z2362 109),(R (R Z6822 u44 44) u108 108),(R u109 Z2362 109),(R u109 Z2362 109)⟩,Z3080⟩,⟨⟨(R u80 (R (R Z829 u72 72) u76 76) 80),Z4732,(R u80 (R (R Z829 u72 72) u76 76) 80),(R u80 (R (R Z829 u72 72) u76 76) 80)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5622,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2590 49),Z7082,(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3488⟩,⟨⟨Z1099,(R Z5339 u84 84),Z1099,Z1099⟩,⟨(R u109 Z1906 109),(R (R Z5766 u39 39) u103 103),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2778,Z7519,Z2778,Z2778⟩,Z3760⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u76 76),Z4378,(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨(R u93 Z1287 93),(R (R Z5456 u39 39) u103 103),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2209,Z5868,Z2209,Z2209⟩,⟨Z2982,(R (R Z7816 u64 64) u128 128),Z2982,Z2982⟩⟩,⟨⟨Z484,Z4616,Z484,Z484⟩,⟨(R (R Z1465 u76 76) u84 84),Z5554,(R (R Z1465 u76 76) u84 84),(R (R Z1465 u76 76) u84 84)⟩,⟨(R (R Z2457 u16 16) u44 44),(R (R Z6863 u44 44) u108 108),(R (R Z2457 u16 16) u44 44),(R (R Z2457 u16 16) u44 44)⟩,(R (R Z3205 u125 125) u128 128)⟩,⟨⟨Z927,Z5113,Z927,Z927⟩,⟨Z1755,Z5641,Z1755,Z1755⟩,⟨Z2645,Z7133,Z2645,Z2645⟩,Z3555⟩,⟨⟨Z1133,(R Z5370 u84 84),Z1133,Z1133⟩,⟨Z1948,(R (R Z5792 u39 39) u103 103),Z1948,Z1948⟩,⟨Z2817,Z7606,Z2817,Z2817⟩,Z3824⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3878,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1179,(R (R (R Z5395 u39 39) u84 84) u103 103),Z1179,Z1179⟩,⟨(R u8 Z2043 8),Z5812,(R u8 Z2043 8),(R u8 Z2043 8)⟩,⟨Z2853,(R (R Z7668 u44 44) u108 108),Z2853,Z2853⟩⟩,⟨⟨Z290,Z4435,Z290,Z290⟩,⟨Z1348,(R (R Z5481 u39 39) u103 103),Z1348,Z1348⟩,⟨(R u45 Z2302 45),Z6740,(R u45 Z2302 45),(R u45 Z2302 45)⟩,Z3005⟩,⟨⟨(R u12 Z567 12),(R (R Z4643 u39 39) u103 103),(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u29 Z1510 29),Z5576,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u113 Z2517 113),(R (R Z6910 u44 44) u108 108),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3331⟩,⟨⟨Z995,(R (R Z5169 u39 39) u103 103),Z995,Z995⟩,⟨Z1821,Z5719,Z1821,Z1821⟩,⟨(R u113 Z2713 113),(R (R (R (R Z7277 u44 44) u64 64) u108 108) u128 128),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3644⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4167,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1202,(R Z5412 u84 84),Z1202,Z1202⟩,⟨(R Z2082 u72 72),(R (R Z5829 u39 39) u103 103),(R Z2082 u72 72),(R Z2082 u72 72)⟩,⟨Z2889,(R (R Z7731 u64 64) u128 128),Z2889,Z2889⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R (R Z4524 u39 39) u103 103),(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨(R u91 Z1396 91),Z5500,(R u91 Z1396 91),(R u91 Z1396 91)⟩,⟨(R u45 Z2334 45),Z6800,(R u45 Z2334 45),(R u45 Z2334 45)⟩,(R u91 Z3041 91)⟩,⟨⟨(R u80 Z712 80),Z4703,(R u80 Z712 80),(R u80 Z712 80)⟩,⟨(R Z1627 u16 16),Z5608,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u113 Z2554 113),(R (R (R (R Z7021 u44 44) u64 64) u108 108) u128 128),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3451⟩,⟨⟨Z1014,(R Z5324 u84 84),Z1014,Z1014⟩,⟨Z1856,Z5752,Z1856,Z1856⟩,⟨Z2763,(R (R Z7376 u64 64) u128 128),Z2763,Z2763⟩,Z3718⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4306 u84 84),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1231,Z5429,Z1231,Z1231⟩,⟨(R Z2162 u44 44),Z5853,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨Z2958,(R (R Z7779 u44 44) u108 108),Z2958,Z2958⟩⟩,⟨⟨(R (R u8 Z378 8) u16 16),(R (R Z4589 u39 39) u103 103),(R (R u8 Z378 8) u16 16),(R (R u8 Z378 8) u16 16)⟩,⟨Z1426,Z5541,Z1426,Z1426⟩,⟨Z2382,Z6833,Z2382,Z2382⟩,(R (R Z3099 u108 108) u128 128)⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z5081 u84 84),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5626 u39 39) u103 103),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2604 113),Z7095,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3505⟩,⟨⟨Z1114,(R (R (R Z5344 u39 39) u84 84) u103 103),Z1114,Z1114⟩,⟨Z1925,Z5772,Z1925,Z1925⟩,⟨Z2782,(R (R Z7546 u44 44) u108 108),Z2782,Z2782⟩,Z3764⟩⟩,⟨⟨⟨(R u1 Z195 1),(R (R Z4391 u39 39) u103 103),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1307,Z5463,Z1307,Z1307⟩,⟨(R Z2214 u44 44),Z6717,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z2986,(R (R (R (R Z7829 u44 44) u64 64) u108 108) u128 128),Z2986,Z2986⟩⟩,⟨⟨Z503,(R (R Z4622 u39 39) u103 103),Z503,Z503⟩,⟨(R u29 Z1474 29),(R (R Z5560 u39 39) u103 103),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R (R (R Z2461 u16 16) u44 44) u64 64),(R (R Z6873 u64 64) u128 128),(R (R (R Z2461 u16 16) u44 44) u64 64),(R (R (R Z2461 u16 16) u44 44) u64 64)⟩,(R (R Z3209 u94 94) u125 125)⟩,⟨⟨(R Z932 u84 84),(R (R Z5119 u39 39) u103 103),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1761,Z5645,Z1761,Z1761⟩,⟨Z2659,Z7147,Z2659,Z2659⟩,Z3569⟩,⟨⟨(R Z1142 u94 94),(R Z5376 u84 84),(R Z1142 u94 94),(R Z1142 u94 94)⟩,⟨Z1953,Z5796,Z1953,Z1953⟩,⟨Z2828,(R (R Z7622 u64 64) u128 128),Z2828,Z2828⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3882,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1184,(R Z5400 u84 84),Z1184,Z1184⟩,⟨(R u8 Z2048 8),Z5816,(R u8 Z2048 8),(R u8 Z2048 8)⟩,⟨Z2867,(R (R Z7681 u64 64) u128 128),Z2867,Z2867⟩⟩,⟨⟨(R Z294 u72 72),(R (R Z4440 u39 39) u103 103),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R Z1355 u94 94),(R (R Z5485 u39 39) u103 103),(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨(R u109 Z2313 109),Z6752,(R u109 Z2313 109),(R u109 Z2313 109)⟩,(R Z3023 u27 27)⟩,⟨⟨(R (R u12 Z586 12) u16 16),(R (R Z4648 u39 39) u103 103),(R (R u12 Z586 12) u16 16),(R (R u12 Z586 12) u16 16)⟩,⟨(R u29 Z1557 29),Z5580,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2521 113),(R (R Z6975 u44 44) u108 108),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3339⟩,⟨⟨Z999,Z5185,Z999,Z999⟩,⟨Z1828,(R (R Z5725 u39 39) u103 103),Z1828,Z1828⟩,⟨(R Z2731 u125 125),Z7321,(R Z2731 u125 125),(R Z2731 u125 125)⟩,Z3665⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4188,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u8 Z1209 8),(R Z5416 u84 84),(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨(R u109 Z2110 109),(R (R Z5833 u39 39) u103 103),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2893,Z7742,Z2893,Z2893⟩⟩,⟨⟨(R u8 Z356 8),Z4546,(R u8 Z356 8),(R u8 Z356 8)⟩,⟨(R u91 Z1403 91),Z5507,(R u91 Z1403 91),(R u91 Z1403 91)⟩,⟨(R u45 Z2338 45),Z6810,(R u45 Z2338 45),(R u45 Z2338 45)⟩,(R u91 Z3045 91)⟩,⟨⟨(R (R u15 (R Z747 u13 13) 15) u16 16),Z4712,(R (R u15 (R Z747 u13 13) 15) u16 16),(R (R u15 (R Z747 u13 13) 15) u16 16)⟩,⟨(R (R Z1631 u16 16) u64 64),Z5612,(R (R Z1631 u16 16) u64 64),(R (R Z1631 u16 16) u64 64)⟩,⟨(R u113 Z2558 113),Z7042,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3456⟩,⟨⟨(R u29 Z1051 29),(R Z5330 u84 84),(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨(R Z1866 u108 108),Z5757,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨Z2770,Z7489,Z2770,Z2770⟩,Z3733⟩⟩,⟨⟨⟨Z139,Z4326,Z139,Z139⟩,⟨(R (R Z1250 u72 72) u84 84),(R (R Z5435 u39 39) u103 103),(R (R Z1250 u72 72) u84 84),(R (R Z1250 u72 72) u84 84)⟩,⟨Z2182,Z5859,Z2182,Z2182⟩,⟨Z2965,Z7792,Z2965,Z2965⟩⟩,⟨⟨(R u65 Z440 65),Z4595,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u12 Z1430 12),Z5545,(R u12 Z1430 12),(R u12 Z1430 12)⟩,⟨(R u45 Z2394 45),(R (R Z6847 u64 64) u128 128),(R u45 Z2394 45),(R u45 Z2394 45)⟩,(R (R Z3103 u108 108) u128 128)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z5094 u39 39) u103 103),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1729,(R (R Z5630 u39 39) u103 103),Z1729,Z1729⟩,⟨(R u113 Z2614 113),Z7110,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3528⟩,⟨⟨Z1119,(R Z5349 u84 84),Z1119,Z1119⟩,⟨Z1936,Z5780,Z1936,Z1936⟩,⟨Z2786,Z7567,Z2786,Z2786⟩,Z3771⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4400,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1317,Z5467,Z1317,Z1317⟩,⟨Z2232,Z6721,Z2232,Z2232⟩,⟨Z2990,(R (R Z7839 u64 64) u128 128),Z2990,Z2990⟩⟩,⟨⟨(R Z507 u76 76),(R (R Z4626 u39 39) u103 103),(R Z507 u76 76),(R Z507 u76 76)⟩,⟨(R u93 Z1490 93),(R (R Z5564 u39 39) u103 103),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u49 Z2505 49),Z6884,(R u49 Z2505 49),(R u49 Z2505 49)⟩,(R Z3237 u61 61)⟩,⟨⟨Z959,Z5148,Z959,Z959⟩,⟨(R Z1788 u39 39),Z5650,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2666,(R (R Z7154 u44 44) u108 108),Z2666,Z2666⟩,Z3613⟩,⟨⟨(R Z1147 u94 94),(R Z5380 u84 84),(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨Z1962,Z5800,Z1962,Z1962⟩,⟨(R Z2836 u103 103),Z7637,(R Z2836 u103 103),(R Z2836 u103 103)⟩,Z3855⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3866,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1158,(R Z5388 u84 84),Z1158,Z1158⟩,⟨Z1971,Z5805,Z1971,Z1971⟩,⟨Z2841,Z7654,Z2841,Z2841⟩⟩,⟨⟨(R u8 Z261 8),Z4416,(R u8 Z261 8),(R u8 Z261 8)⟩,⟨Z1333,Z5472,Z1333,Z1333⟩,⟨(R Z2238 u108 108),(R (R Z6730 u64 64) u128 128),(R Z2238 u108 108),(R Z2238 u108 108)⟩,Z2995⟩,⟨⟨(R u15 (R u12 Z513 12) 15),(R (R Z4634 u39 39) u103 103),(R u15 (R u12 Z513 12) 15),(R u15 (R u12 Z513 12) 15)⟩,⟨(R u29 Z1503 29),Z5569,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u113 Z2510 113),Z6893,(R u113 Z2510 113),(R u113 Z2510 113)⟩,(R (R Z3261 u125 125) u128 128)⟩,⟨⟨Z981,Z5159,Z981,Z981⟩,⟨(R Z1812 u103 103),Z5711,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R Z2677 u84 84),Z7230,(R Z2677 u84 84),(R Z2677 u84 84)⟩,Z3618⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4152,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1195,(R Z5405 u84 84),Z1195,Z1195⟩,⟨Z2068,(R (R Z5822 u39 39) u103 103),Z2068,Z2068⟩,⟨Z2876,(R (R Z7705 u44 44) u108 108),Z2876,Z2876⟩⟩,⟨⟨(R Z299 u72 72),Z4466,(R Z299 u72 72),(R Z299 u72 72)⟩,⟨(R u91 Z1389 91),Z5493,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u109 Z2322 109),Z6768,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3031⟩,⟨⟨Z671,Z4670,Z671,Z671⟩,⟨(R u93 Z1581 93),Z5585,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2531 49),(R (R Z6994 u44 44) u108 108),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3397⟩,⟨⟨Z1004,(R Z5316 u84 84),Z1004,Z1004⟩,⟨(R Z1844 u44 44),(R (R Z5730 u39 39) u103 103),(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨Z2748,(R (R Z7342 u64 64) u128 128),Z2748,Z2748⟩,Z3689⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4270 u84 84),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1216,Z5422,Z1216,Z1216⟩,⟨(R u109 Z2128 109),Z5839,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u113 Z2933 113),(R (R Z7752 u44 44) u108 108),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u8 Z365 8),(R (R Z4559 u39 39) u103 103),(R u8 Z365 8),(R u8 Z365 8)⟩,⟨(R u91 Z1408 91),Z5515,(R u91 Z1408 91),(R u91 Z1408 91)⟩,⟨(R u109 Z2359 109),Z6819,(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3061⟩,⟨⟨(R u80 (R (R (R Z825 u72 72) u76 76) u79 79) 80),Z4726,(R u80 (R (R (R Z825 u72 72) u76 76) u79 79) 80),(R u80 (R (R (R Z825 u72 72) u76 76) u79 79) 80)⟩,⟨(R (R Z1654 u94 94) u128 128),Z5618,(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨(R u49 Z2586 49),(R (R Z7061 u44 44) u108 108),(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3464⟩,⟨⟨(R u93 Z1083 93),(R Z5336 u84 84),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u45 Z1879 45),(R (R Z5763 u39 39) u103 103),(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨Z2775,(R (R Z7505 u44 44) u108 108),Z2775,Z2775⟩,Z3756⟩⟩,⟨⟨⟨(R u8 Z160 8),Z4364,(R u8 Z160 8),(R u8 Z160 8)⟩,⟨(R Z1278 u27 27),Z5442,(R Z1278 u27 27),(R Z1278 u27 27)⟩,⟨Z2187,Z5865,Z2187,Z2187⟩,⟨Z2976,(R (R Z7807 u64 64) u128 128),Z2976,Z2976⟩⟩,⟨⟨(R u12 Z472 12),Z4604,(R u12 Z472 12),(R u12 Z472 12)⟩,⟨(R u91 Z1443 91),Z5550,(R u91 Z1443 91),(R u91 Z1443 91)⟩,⟨(R u109 Z2420 109),Z6857,(R u109 Z2420 109),(R u109 Z2420 109)⟩,(R (R Z3181 u61 61) u64 64)⟩,⟨⟨Z906,(R (R Z5107 u39 39) u103 103),Z906,Z906⟩,⟨Z1750,Z5638,Z1750,Z1750⟩,⟨Z2628,Z7120,Z2628,Z2628⟩,Z3538⟩,⟨⟨Z1127,(R Z5367 u84 84),Z1127,Z1127⟩,⟨Z1945,(R (R Z5789 u39 39) u103 103),Z1945,Z1945⟩,⟨(R Z2810 u39 39),(R (R Z7587 u64 64) u128 128),(R Z2810 u39 39),(R Z2810 u39 39)⟩,Z3820⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3875,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1175,(R (R (R Z5392 u39 39) u84 84) u103 103),Z1175,Z1175⟩,⟨Z1975,Z5809,Z1975,Z1975⟩,⟨Z2847,Z7662,Z2847,Z2847⟩⟩,⟨⟨Z281,Z4429,Z281,Z281⟩,⟨Z1341,Z5477,Z1341,Z1341⟩,⟨(R u45 Z2297 45),Z6735,(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z2999⟩,⟨⟨(R u91 Z554 91),(R (R Z4639 u39 39) u103 103),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u29 Z1507 29),Z5573,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u113 Z2514 113),(R (R Z6900 u64 64) u128 128),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3325⟩,⟨⟨Z992,(R (R Z5165 u39 39) u103 103),Z992,Z992⟩,⟨(R Z1817 u103 103),Z5716,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u49 Z2682 49),(R (R Z7265 u44 44) u108 108),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3633⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4160 u39 39) u103 103),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1199,(R Z5409 u84 84),Z1199,Z1199⟩,⟨(R (R Z2079 u72 72) u103 103),(R (R Z5826 u39 39) u103 103),(R (R Z2079 u72 72) u103 103),(R (R Z2079 u72 72) u103 103)⟩,⟨Z2885,(R (R (R (R Z7717 u44 44) u64 64) u108 108) u128 128),Z2885,Z2885⟩⟩,⟨⟨(R u15 (R u8 Z308 8) 15),(R (R Z4521 u39 39) u103 103),(R u15 (R u8 Z308 8) 15),(R u15 (R u8 Z308 8) 15)⟩,⟨(R u91 Z1393 91),Z5497,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u45 Z2331 45),Z6794,(R u45 Z2331 45),(R u45 Z2331 45)⟩,(R u91 Z3035 91)⟩,⟨⟨(R (R Z695 u13 13) u16 16),Z4688,(R (R Z695 u13 13) u16 16),(R (R Z695 u13 13) u16 16)⟩,⟨(R u93 Z1594 93),(R (R Z5600 u39 39) u103 103),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2551 113),Z7013,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3433⟩,⟨⟨Z1008,(R Z5321 u84 84),Z1008,Z1008⟩,⟨Z1850,Z5745,Z1850,Z1850⟩,⟨Z2752,(R (R Z7355 u44 44) u108 108),Z2752,Z2752⟩,Z3710⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R (R Z4284 u39 39) u84 84) u103 103),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u8 Z1220 8),Z5426,(R u8 Z1220 8),(R u8 Z1220 8)⟩,⟨(R Z2157 u44 44),Z5844,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨Z2947,Z7771,Z2947,Z2947⟩⟩,⟨⟨(R (R u8 Z374 8) u16 16),Z4580,(R (R u8 Z374 8) u16 16),(R (R u8 Z374 8) u16 16)⟩,⟨(R u91 Z1412 91),Z5533,(R u91 Z1412 91),(R u91 Z1412 91)⟩,⟨(R u109 Z2363 109),Z6823,(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3082⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5074 u84 84),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5623,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2591 49),Z7083,(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3489⟩,⟨⟨Z1101,(R Z5341 u84 84),Z1101,Z1101⟩,⟨(R u109 Z1917 109),(R (R Z5767 u39 39) u103 103),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2779,(R (R Z7521 u64 64) u128 128),Z2779,Z2779⟩,Z3761⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u84 84),Z4384,(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,⟨(R u93 (R u91 Z1292 91) 93),Z5459,(R u93 (R u91 Z1292 91) 93),(R u93 (R u91 Z1292 91) 93)⟩,⟨(R Z2210 u44 44),Z5871,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z2983,(R (R Z7817 u64 64) u128 128),Z2983,Z2983⟩⟩,⟨⟨Z491,Z4618,Z491,Z491⟩,⟨(R u29 Z1468 29),Z5556,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R Z6864 u44 44) u108 108),(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R (R Z2458 u16 16) u44 44) u64 64)⟩,(R (R (R Z3206 u94 94) u125 125) u128 128)⟩,⟨⟨Z929,Z5114,Z929,Z929⟩,⟨Z1756,Z5642,Z1756,Z1756⟩,⟨Z2646,(R (R Z7138 u44 44) u108 108),Z2646,Z2646⟩,Z3559⟩,⟨⟨Z1134,(R Z5372 u84 84),Z1134,Z1134⟩,⟨Z1949,(R (R Z5793 u39 39) u103 103),Z1949,Z1949⟩,⟨Z2818,(R (R Z7611 u64 64) u128 128),Z2818,Z2818⟩,Z3826⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3879,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1180,(R (R (R Z5396 u39 39) u84 84) u103 103),Z1180,Z1180⟩,⟨Z2044,Z5813,Z2044,Z2044⟩,⟨(R Z2864 u64 64),(R (R Z7670 u44 44) u108 108),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨Z291,(R (R Z4437 u39 39) u103 103),Z291,Z291⟩,⟨Z1349,(R (R Z5482 u39 39) u103 103),Z1349,Z1349⟩,⟨(R u45 Z2303 45),(R (R Z6741 u44 44) u108 108),(R u45 Z2303 45),(R u45 Z2303 45)⟩,Z3007⟩,⟨⟨(R u12 Z568 12),(R (R Z4644 u39 39) u103 103),(R u12 Z568 12),(R u12 Z568 12)⟩,⟨Z1553,Z5577,Z1553,Z1553⟩,⟨(R u113 Z2518 113),Z6947,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3333⟩,⟨⟨Z996,(R (R Z5170 u39 39) u103 103),Z996,Z996⟩,⟨Z1822,Z5722,Z1822,Z1822⟩,⟨(R u113 Z2714 113),(R (R Z7291 u64 64) u128 128),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3649⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4179,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1203,(R Z5413 u84 84),Z1203,Z1203⟩,⟨Z2083,(R (R Z5830 u39 39) u103 103),Z2083,Z2083⟩,⟨(R Z2890 u128 128),Z7733,(R Z2890 u128 128),(R Z2890 u128 128)⟩⟩,⟨⟨(R (R (R Z350 u72 72) u79 79) u103 103),Z4527,(R (R (R Z350 u72 72) u79 79) u103 103),(R (R (R Z350 u72 72) u79 79) u103 103)⟩,⟨(R u91 Z1400 91),Z5501,(R u91 Z1400 91),(R u91 Z1400 91)⟩,⟨(R u45 Z2335 45),(R (R Z6805 u64 64) u128 128),(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3042⟩,⟨⟨(R (R Z722 u77 77) u94 94),Z4706,(R (R Z722 u77 77) u94 94),(R (R Z722 u77 77) u94 94)⟩,⟨(R Z1628 u64 64),(R (R Z5609 u39 39) u103 103),(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u113 Z2555 113),(R (R Z7030 u64 64) u128 128),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3452⟩,⟨⟨Z1015,(R Z5325 u84 84),Z1015,Z1015⟩,⟨Z1860,(R (R Z5753 u39 39) u103 103),Z1860,Z1860⟩,⟨Z2764,(R (R Z7380 u44 44) u108 108),Z2764,Z2764⟩,Z3719⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4308 u84 84),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1236,Z5430,Z1236,Z1236⟩,⟨Z2170,Z5854,Z2170,Z2170⟩,⟨Z2959,(R (R Z7780 u44 44) u108 108),Z2959,Z2959⟩⟩,⟨⟨(R (R u8 Z379 8) u16 16),(R (R Z4590 u39 39) u103 103),(R (R u8 Z379 8) u16 16),(R (R u8 Z379 8) u16 16)⟩,⟨(R u12 Z1427 12),Z5542,(R u12 Z1427 12),(R u12 Z1427 12)⟩,⟨(R u45 Z2383 45),(R (R Z6838 u64 64) u128 128),(R u45 Z2383 45),(R u45 Z2383 45)⟩,(R Z3100 u128 128)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z5085 u84 84),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5627 u39 39) u103 103),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2605 113),Z7099,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3506⟩,⟨⟨Z1116,(R Z5345 u84 84),Z1116,Z1116⟩,⟨Z1927,Z5773,Z1927,Z1927⟩,⟨Z2783,(R (R Z7550 u44 44) u108 108),Z2783,Z2783⟩,Z3765⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R Z4392 u39 39) u103 103),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1309,Z5464,Z1309,Z1309⟩,⟨Z2229,Z6718,Z2229,Z2229⟩,⟨Z2987,(R (R Z7830 u44 44) u108 108),Z2987,Z2987⟩⟩,⟨⟨Z504,(R (R Z4623 u39 39) u103 103),Z504,Z504⟩,⟨(R u29 Z1477 29),(R (R Z5561 u39 39) u103 103),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u80 Z2470 80),(R (R Z6877 u64 64) u128 128),(R u80 Z2470 80),(R u80 Z2470 80)⟩,Z3211⟩,⟨⟨(R Z933 u84 84),Z5122,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1762,Z5646,Z1762,Z1762⟩,⟨Z2660,Z7148,Z2660,Z2660⟩,Z3589⟩,⟨⟨(R Z1143 u94 94),(R Z5377 u84 84),(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨Z1956,Z5797,Z1956,Z1956⟩,⟨Z2831,(R (R Z7629 u64 64) u128 128),Z2831,Z2831⟩,Z3847⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z3883,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1186,(R Z5401 u84 84),Z1186,Z1186⟩,⟨(R u8 Z2049 8),(R (R Z5817 u39 39) u103 103),(R u8 Z2049 8),(R u8 Z2049 8)⟩,⟨Z2869,(R (R Z7684 u64 64) u128 128),Z2869,Z2869⟩⟩,⟨⟨(R Z295 u72 72),Z4442,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨(R Z1356 u94 94),(R (R Z5486 u39 39) u103 103),(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨(R u109 Z2314 109),Z6753,(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3026⟩,⟨⟨(R (R (R u12 Z587 12) u16 16) u44 44),Z4656,(R (R (R u12 Z587 12) u16 16) u44 44),(R (R (R u12 Z587 12) u16 16) u44 44)⟩,⟨(R u29 (R u15 Z1567 15) 29),Z5581,(R u29 (R u15 Z1567 15) 29),(R u29 (R u15 Z1567 15) 29)⟩,⟨(R u49 Z2525 49),(R (R Z6981 u64 64) u128 128),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3341⟩,⟨⟨Z1000,Z5186,Z1000,Z1000⟩,⟨Z1830,(R (R Z5726 u39 39) u103 103),Z1830,Z1830⟩,⟨Z2734,Z7326,Z2734,Z2734⟩,Z3668⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4254 u84 84),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u8 Z1211 8),(R Z5417 u84 84),(R u8 Z1211 8),(R u8 Z1211 8)⟩,⟨(R u109 Z2115 109),(R (R Z5834 u39 39) u103 103),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u49 Z2895 49),Z7743,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u8 Z357 8),Z4550,(R u8 Z357 8),(R u8 Z357 8)⟩,⟨(R u91 Z1404 91),Z5508,(R u91 Z1404 91),(R u91 Z1404 91)⟩,⟨(R u45 Z2339 45),(R (R Z6811 u44 44) u108 108),(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3046⟩,⟨⟨(R (R u15 (R Z748 u13 13) 15) u16 16),Z4716,(R (R u15 (R Z748 u13 13) 15) u16 16),(R (R u15 (R Z748 u13 13) 15) u16 16)⟩,⟨(R (R Z1632 u16 16) u64 64),Z5613,(R (R Z1632 u16 16) u64 64),(R (R Z1632 u16 16) u64 64)⟩,⟨Z2574,Z7045,Z2574,Z2574⟩,Z3458⟩,⟨⟨(R u93 Z1070 93),(R Z5331 u84 84),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1867,Z5759,Z1867,Z1867⟩,⟨Z2771,Z7490,Z2771,Z2771⟩,Z3735⟩⟩,⟨⟨⟨Z141,Z4332,Z141,Z141⟩,⟨(R Z1251 u72 72),Z5437,(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨(R Z2183 u108 108),Z5860,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z2968,(R (R Z7797 u44 44) u108 108),Z2968,Z2968⟩⟩,⟨⟨(R u65 Z446 65),Z4596,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1431,Z5546,Z1431,Z1431⟩,⟨(R u45 (R u15 Z2395 15) 45),Z6848,(R u45 (R u15 Z2395 15) 45),(R u45 (R u15 Z2395 15) 45)⟩,(R (R Z3104 u108 108) u128 128)⟩,⟨⟨Z883,Z5096,Z883,Z883⟩,⟨Z1730,(R (R Z5631 u39 39) u103 103),Z1730,Z1730⟩,⟨(R u113 Z2615 113),(R (R Z7111 u44 44) u108 108),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3530⟩,⟨⟨Z1121,(R Z5350 u84 84),Z1121,Z1121⟩,⟨Z1937,Z5781,Z1937,Z1937⟩,⟨Z2787,Z7570,Z2787,Z2787⟩,Z3773⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4406,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1327,Z5468,Z1327,Z1327⟩,⟨Z2234,Z6723,Z2234,Z2234⟩,⟨Z2991,(R (R Z7842 u64 64) u128 128),Z2991,Z2991⟩⟩,⟨⟨(R Z508 u76 76),(R (R Z4627 u39 39) u103 103),(R Z508 u76 76),(R Z508 u76 76)⟩,⟨(R u93 Z1493 93),(R (R Z5565 u39 39) u103 103),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u113 Z2506 113),Z6887,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3254⟩,⟨⟨(R Z960 u27 27),(R (R Z5149 u39 39) u103 103),(R Z960 u27 27),(R Z960 u27 27)⟩,⟨Z1799,Z5651,Z1799,Z1799⟩,⟨Z2668,(R (R Z7156 u44 44) u108 108),Z2668,Z2668⟩,Z3614⟩,⟨⟨Z1148,(R Z5381 u84 84),Z1148,Z1148⟩,⟨Z1963,Z5801,Z1963,Z1963⟩,⟨(R Z2837 u103 103),Z7643,(R Z2837 u103 103),(R Z2837 u103 103)⟩,Z3859⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30270 ok30270)
