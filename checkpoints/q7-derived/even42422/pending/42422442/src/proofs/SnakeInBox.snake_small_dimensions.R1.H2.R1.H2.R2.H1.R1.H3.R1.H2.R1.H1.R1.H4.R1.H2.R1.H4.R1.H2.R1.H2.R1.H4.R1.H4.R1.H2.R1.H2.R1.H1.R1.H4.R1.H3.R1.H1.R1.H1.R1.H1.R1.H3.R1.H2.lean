import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s29788 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3228021) (lf 57349) (lf 57349)) (node (lf 990895282651873428) (lf 117658213859356) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 44535388872717) (lf 16846028880) (lf 44535388872717) (lf 44535388872717)) (node (lf 7449976939) (lf 130851950936086) (lf 7449976939) (lf 7449976939))) (node (node (lf 79791760533807327459983364) (lf 13087522846) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 11611234443) (lf 7822230229749414133804) (lf 11611234443) (lf 11611234443)) (node (lf 64327135043605) (lf 129752774836272) (lf 64327135043605) (lf 64327135043605)) (node (lf 1684411689229664342) (lf 140751448047696) (lf 1684411689229664342) (lf 1684411689229664342))) (node (node (lf 10671480971) (lf 83572547584016) (lf 10671480971) (lf 10671480971)) (node (lf 16577257623) (lf 2056219) (lf 16577257623) (lf 16577257623)) (node (lf 1827027) (lf 1108016360619688046) (lf 1827027) (lf 1827027)) (lf 3195139)) (node (node (lf 7822230220957683957892) (lf 92369177870360) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 11806208975238779568176) (lf 1107970729880502284) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1876163) (lf 129751768203276) (lf 1876163) (lf 1876163)) (lf 3522881))) (node (node (node (lf 1597587) (lf 139651063988259) (lf 1597587) (lf 1597587)) (node (lf 1368227) (lf 9371720695450234617886) (lf 1368227) (lf 1368227)) (node (lf 8707854109071898132676) (lf 17181925504) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 15906676909) (lf 101166076067876) (lf 15906676909) (lf 15906676909))) (node (node (lf 756688309946753156) (lf 13087637548) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 1062952877763674252) (lf 864790089333997620) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 134704470204565) (lf 138003206406212) (lf 134704470204565) (lf 134704470204565)) (node (lf 16577798361) (lf 9445669805729839185958) (lf 16577798361) (lf 16577798361))) (node (node (lf 10035389090457605750792) (lf 86871082516496) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 12953526425) (lf 1130494775062216712) (lf 12953526425) (lf 12953526425)) (node (lf 1826911) (lf 107761266884616) (lf 1826911) (lf 1826911)) (lf 3244301)) (node (node (lf 10671546515) (lf 9371810764144247308312) (lf 10671546515) (lf 10671546515)) (node (lf 1630403) (lf 1044920335231418382) (lf 1630403) (lf 1630403)) (node (lf 7852564549) (lf 8707754992490189996044) (lf 7852564549) (lf 7852564549)) (lf 3457357))) (node (node (node (lf 13221568645) (lf 711652308504789016) (lf 13221568645) (lf 13221568645)) (node (lf 6641602578041397330052) (lf 9371900839435329765406) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 12322920488879407054918) (lf 1130533259848810532) (lf 12322920488879407054918) (lf 12322920488879407054918)) (node (lf 17248936169) (lf 15838576688) (lf 17248936169) (lf 17248936169))) (node (node (lf 81000834017446539126980612) (lf 116553870278723) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1482931) (lf 9371954894725486215220) (lf 1482931) (lf 1482931)) (node (lf 119311441748119) (lf 1130531063107223622) (lf 119311441748119) (lf 119311441748119)) (node (lf 1153056760108089528) (lf 8560226100085774745656) (lf 1153056760108089528) (lf 1153056760108089528))) (node (node (lf 14161207443) (lf 94567664025616) (lf 14161207443) (lf 14161207443)) (node (lf 516123) (lf 1130537656016338952) (lf 516123) (lf 516123)) (node (lf 17114587295) (lf 7305793433487435923464) (lf 17114587295) (lf 17114587295)) (lf 3522845)) (node (node (lf 1261038683667218440) (lf 810740302372831260) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 1026937276495052932) (lf 118757658886164) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7986815079) (lf 972885281181564942) (lf 7986815079) (lf 7986815079)) (lf 3473751))) (node (node (node (lf 4764917767) (lf 85766739353628) (lf 4764917767) (lf 4764917767)) (node (lf 92919941079177) (lf 12080971828) (lf 92919941079177) (lf 92919941079177)) (node (lf 123709085556881) (lf 1130531060959739942) (lf 123709085556881) (lf 123709085556881)) (node (lf 16443662547) (lf 130855037943876) (lf 16443662547) (lf 16443662547))) (node (node (lf 112711552966797) (lf 1144031961552699459) (lf 112711552966797) (lf 112711552966797)) (node (lf 103916265447573) (lf 14362001480) (lf 103916265447573) (lf 103916265447573)) (node (lf 14564384981) (lf 1153035864219058256) (lf 14564384981) (lf 14564384981)) (node (lf 1153061709118619870) (lf 1044953874094161990) (lf 1153061709118619870) (lf 1153061709118619870))) (node (node (lf 117108525670547) (lf 117657408552976) (lf 117108525670547) (lf 117108525670547)) (node (lf 4362575917) (lf 882790748511567884) (lf 4362575917) (lf 4362575917)) (node (lf 1013431976714764496) (lf 1071975467697684488) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3309863)) (node (node (lf 972878684850651272) (lf 7896017197248293535772) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 57729259986953) (lf 11006861348) (lf 57729259986953) (lf 57729259986953)) (node (lf 15503777959) (lf 7305739396888977145876) (lf 15503777959) (lf 15503777959)) (lf 3195235)))) (node (node (node (node (lf 1106053) (lf 3277175) (lf 1106053) (lf 1106053)) (node (lf 10551960982613777399830) (lf 774711505488019486) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 12248998395249496195084) (lf 2056408) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 9224444023324234301610) (lf 118757322522646) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 9740205143287027277828) (lf 107213927809068) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 1417261) (lf 7896071249239915102252) (lf 1417261) (lf 1417261)) (node (lf 1531287650685190164) (lf 882806692436803640) (lf 1531287650685190164) (lf 1531287650685190164)) (node (lf 17114783975) (lf 16510550134) (lf 17114783975) (lf 17114783975))) (node (node (lf 9346855575561) (lf 6346382602065745772560) (lf 9346855575561) (lf 9346855575561)) (node (lf 135252279607446) (lf 129752774959212) (lf 135252279607446) (lf 135252279607446)) (node (lf 1728715) (lf 81372987424776) (lf 1728715) (lf 1728715)) (lf 3350935)) (node (node (lf 17044108140551) (lf 11275534360) (lf 17044108140551) (lf 17044108140551)) (node (lf 11806492703664571351088) (lf 16845488142) (lf 11806492703664571351088) (lf 11806492703664571351088)) (node (lf 1892547) (lf 7305649320498383061004) (lf 1892547) (lf 1892547)) (lf 3227973))) (node (node (node (lf 1409359877) (lf 774698305241579536) (lf 1409359877) (lf 1409359877)) (node (lf 10773348927599370608674) (lf 98966650126366) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 8707854107422429315212) (lf 137999715532836) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 8523735147) (lf 135250937036836) (lf 8523735147) (lf 8523735147))) (node (node (lf 13624254603) (lf 13087703092) (lf 13624254603) (lf 13624254603)) (node (lf 16040419495) (lf 9371810779537410097204) (lf 16040419495) (lf 16040419495)) (node (lf 9002984002601856041108) (lf 1130533261996294212) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 17248985305) (lf 936857579513495600) (lf 17248985305) (lf 17248985305))) (node (node (lf 114908697059465) (lf 864783497096069136) (lf 114908697059465) (lf 114908697059465)) (node (lf 1515673) (lf 891797947497889800) (lf 1515673) (lf 1515673)) (node (lf 6510338079) (lf 127552476479496) (lf 6510338079) (lf 6510338079)) (lf 3457297)) (node (node (lf 118208171532423) (lf 116558433779736) (lf 118208171532423) (lf 118208171532423)) (node (lf 46734412161093) (lf 698140415546802196) (lf 46734412161093) (lf 46734412161093)) (node (lf 16443580645) (lf 1062968268711362572) (lf 16443580645) (lf 16443580645)) (lf 3457359))) (node (node (node (lf 11074183301) (lf 107212584845336) (lf 11074183301) (lf 11074183301)) (node (lf 8412526040113556504708) (lf 9371954882630858309662) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1712209) (lf 1130537657895387172) (lf 1712209) (lf 1712209)) (node (lf 15906709713) (lf 108863999754296) (lf 15906709713) (lf 15906709713))) (node (node (lf 95118293049483) (lf 954875284275494988) (lf 95118293049483) (lf 95118293049483)) (node (lf 1990835) (lf 7822338327135587500096) (lf 1990835) (lf 1990835)) (node (lf 119311441649815) (lf 1098987171132375110) (lf 119311441649815) (lf 119311441649815)) (node (lf 1007731) (lf 8560181070686570725444) (lf 1007731) (lf 1007731))) (node (node (lf 29139004465171) (lf 7527082309176361648144) (lf 29139004465171) (lf 29139004465171)) (node (lf 1548459) (lf 698139315498287116) (lf 1548459) (lf 1548459)) (node (lf 193520556818512) (lf 9076680864566774104072) (lf 193520556818512) (lf 193520556818512)) (lf 3473695)) (node (node (lf 119307280507029) (lf 954855490448949276) (lf 119307280507029) (lf 119307280507029)) (node (lf 98531217821732469624815622) (lf 10403102742) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7449927751) (lf 82473304375316) (lf 7449927751) (lf 7449927751)) (lf 3440987))) (node (node (node (lf 11208302727) (lf 963856087936163868) (lf 11208302727) (lf 11208302727)) (node (lf 128104447402121) (lf 12886278208) (lf 128104447402121) (lf 128104447402121)) (node (lf 5839167571) (lf 1130534359494672422) (lf 5839167571) (lf 5839167571)) (node (lf 2007157) (lf 114362497499206) (lf 2007157) (lf 2007157))) (node (node (lf 7527046286980976582794) (lf 15033172035) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 134702322458773) (lf 9371900864724097204300) (lf 134702322458773) (lf 134702322458773)) (node (lf 14564384921) (lf 130856380489838) (lf 14564384921) (lf 14564384921)) (node (lf 2105599) (lf 9445777915210640457808) (lf 2105599) (lf 2105599))) (node (node (lf 117108525703317) (lf 6346382606463792283672) (lf 117108525703317) (lf 117108525703317)) (node (lf 4094009373) (lf 936833944040112140) (lf 4094009373) (lf 4094009373)) (node (lf 1153045214430691536) (lf 7305550241306580729868) (lf 1153045214430691536) (lf 1153045214430691536)) (lf 3244337)) (node (node (lf 1286299) (lf 864776895194464284) (lf 1286299) (lf 1286299)) (node (lf 57729796874249) (lf 1269808) (lf 57729796874249) (lf 57729796874249)) (node (lf 197919140266084) (lf 9076680871163843870740) (lf 197919140266084) (lf 197919140266084)) (lf 3211625)))) (node (node (node (node (lf 1597573) (lf 3219847) (lf 1597573) (lf 1597573)) (node (lf 122056462254230) (lf 954855490583167006) (lf 122056462254230) (lf 122056462254230)) (node (lf 112713566560397) (lf 15838699628) (lf 112713566560397) (lf 112713566560397)) (node (lf 1639370194860933164) (lf 7674728322658879438870) (lf 1639370194860933164) (lf 1639370194860933164))) (node (node (lf 92918464454789) (lf 1597608) (lf 92918464454789) (lf 92918464454789)) (node (lf 59926672416781) (lf 11543314476) (lf 59926672416781) (lf 59926672416781)) (node (lf 117112149942421) (lf 936849887965347896) (lf 117112149942421) (lf 117112149942421)) (node (lf 2023655) (lf 140753058660456) (lf 2023655) (lf 2023655))) (node (node (lf 44531361898505) (lf 7526974222785304559632) (lf 44531361898505) (lf 44531361898505)) (node (lf 171527639564312) (lf 1130480481410842632) (lf 171527639564312) (lf 171527639564312)) (node (lf 1663131) (lf 82472499068936) (lf 1663131) (lf 1663131)) (lf 3547567)) (node (node (lf 10268893331) (lf 94568200896536) (lf 10268893331) (lf 10268893331)) (node (lf 17181450428) (lf 85221681004558) (lf 17181450428) (lf 17181450428)) (node (lf 8929278100447367282850) (lf 7305658327697637818380) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3211591))) (node (node (node (lf 2483134469) (lf 918841536031588368) (lf 2483134469) (lf 2483134469)) (node (lf 99517413531813) (lf 105563719991326) (lf 99517413531813) (lf 99517413531813)) (node (lf 5436399631) (lf 891802896575283236) (lf 5436399631) (lf 5436399631)) (node (lf 17114718439) (lf 14496874534) (lf 17114718439) (lf 17114718439))) (node (node (lf 24740957888523) (lf 954870336271843392) (lf 24740957888523) (lf 24740957888523)) (node (lf 15973302438) (lf 8265060178308352278580) (lf 15973302438) (lf 15973302438)) (node (lf 65426781003847) (lf 1130537660042870852) (lf 65426781003847) (lf 65426781003847)) (node (lf 16443449529) (lf 7305793459875714990136) (lf 16443449529) (lf 16443449529))) (node (node (lf 936828446616682632) (lf 1008898685172187152) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 12416622761) (lf 118757658787848) (lf 12416622761) (lf 12416622761)) (node (lf 1040479) (lf 9002758780282980319240) (lf 1040479) (lf 1040479)) (lf 3277079)) (node (node (lf 1253401) (lf 139648178307096) (lf 1253401) (lf 1253401)) (node (lf 97926681079912863791333380) (lf 1130493676355878932) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15906676933) (lf 107761669537806) (lf 15906676933) (lf 15906676933)) (lf 3375445))) (node (node (node (lf 1006706695) (lf 10200834072) (lf 1006706695) (lf 1006706695)) (node (lf 1324114368157466630) (lf 918828893258481708) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 6510223433) (lf 882796796832153638) (lf 6510223433) (lf 6510223433)) (node (lf 140753462198504) (lf 130854232637496) (lf 140753462198504) (lf 140753462198504))) (node (node (lf 95117487743109) (lf 13691805772) (lf 95117487743109) (lf 95117487743109)) (node (lf 31339638464533) (lf 9371900858127027437632) (lf 31339638464533) (lf 31339638464533)) (node (lf 135804116066455) (lf 1044949473161969744) (lf 135804116066455) (lf 135804116066455)) (node (lf 2056427) (lf 9076734940747651481668) (lf 2056427) (lf 2056427))) (node (node (lf 46732801155093) (lf 7527136352371890192400) (lf 46732801155093) (lf 46732801155093)) (node (lf 1466523) (lf 16845471756) (lf 1466523) (lf 1466523)) (node (lf 123710025179345) (lf 8560181037701221892104) (lf 123710025179345) (lf 123710025179345)) (lf 3195173)) (node (node (lf 119307280490633) (lf 7084324429206577840156) (lf 119307280490633) (lf 119307280490633)) (node (lf 126457193447558) (lf 1130511268676403222) (lf 126457193447558) (lf 126457193447558)) (node (lf 6912794663) (lf 101165002326036) (lf 6912794663) (lf 6912794663)) (lf 3375457))) (node (node (node (lf 13355835527) (lf 1144000075715338268) (lf 13355835527) (lf 13355835527)) (node (lf 128105521160329) (lf 13691584588) (lf 128105521160329) (lf 128105521160329)) (node (lf 14430150867) (lf 107762541953072) (lf 14430150867) (lf 14430150867)) (node (lf 16443662517) (lf 130855172161606) (lf 16443662517) (lf 16443662517))) (node (node (lf 2080514063) (lf 17047249022) (lf 2080514063) (lf 2080514063)) (node (lf 9002839869819446395028) (lf 117661971955796) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 15101272217) (lf 1130533264412213352) (lf 15101272217) (lf 15101272217)) (lf 17249067201)) (node (node (lf 99516339626117) (lf 85772107743256) (lf 99516339626117) (lf 99516339626117)) (node (lf 12685058221) (lf 1044920335097200652) (lf 12685058221) (lf 12685058221)) (node (lf 876647) (lf 972859992279531532) (lf 876647) (lf 876647)) (lf 3277113)) (node (node (lf 1286173) (lf 918820090991411228) (lf 1286173) (lf 1286173)) (node (lf 630859) (lf 13153894427) (lf 630859) (lf 630859)) (node (lf 197919140249672) (lf 8560226080294565445652) (lf 197919140249672) (lf 197919140249672)) (lf 3342697)))) (node (node (node (node (lf 1597575) (lf 3408255) (lf 1597575) (lf 1597575)) (node (lf 319523) (lf 7084324430306089467934) (lf 319523) (lf 319523)) (node (lf 130306155323533) (lf 16510050422) (lf 130306155323533) (lf 130306155323533)) (node (lf 15906726093) (lf 8560181045397803286550) (lf 15906726093) (lf 15906726093))) (node (node (lf 684626317392527492) (lf 107213927022636) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 130304812884109) (lf 116559775957036) (lf 130304812884109) (lf 130304812884109)) (node (lf 119311307415701) (lf 1130512371275055172) (lf 119311307415701) (lf 119311307415701)) (node (lf 16577896633) (lf 140753461313646) (lf 16577896633) (lf 16577896633))) (node (node (lf 44533509398541) (lf 756691608480759824) (lf 44533509398541) (lf 44533509398541)) (node (lf 12416622761) (lf 10402988040) (lf 12416622761) (lf 12416622761)) (node (lf 15101304989) (lf 8559964864919107715080) (lf 15101304989) (lf 15101304989)) (lf 3260681)) (node (node (lf 118208171548823) (lf 8264952076524132401176) (lf 118208171548823) (lf 118208171548823)) (node (lf 581699) (lf 1130512367651176462) (lf 581699) (lf 581699)) (node (lf 7047258181) (lf 9445561705045130936332) (lf 7047258181) (lf 7047258181)) (lf 3424585))) (node (node (node (lf 4630814725) (lf 13087408144) (lf 4630814725) (lf 4630814725)) (node (lf 125906229469349) (lf 7822338308443889827870) (lf 125906229469349) (lf 125906229469349)) (node (lf 7449698319) (lf 1044925283906158628) (lf 7449698319) (lf 7449698319)) (node (lf 17114718439) (lf 13153894448) (lf 17114718439) (lf 17114718439))) (node (node (lf 42334217707533) (lf 13087801408) (lf 42334217707533) (lf 42334217707533)) (node (lf 35737416605713) (lf 8265096207105371308084) (lf 35737416605713) (lf 35737416605713)) (node (lf 12618104422856248672326) (lf 1130517868967493702) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 1153056760913527000) (lf 9445615772429915291704) (lf 1153056760913527000) (lf 1153056760913527000))) (node (node (lf 1543675923) (lf 7084324422609508073488) (lf 1543675923) (lf 1543675923)) (node (lf 12416524441) (lf 1062934733338279944) (lf 12416524441) (lf 12416524441)) (node (lf 17114603743) (lf 7231952413996934955016) (lf 17114603743) (lf 17114603743)) (lf 3375389)) (node (node (lf 31337759285257) (lf 7526983236581629083676) (lf 31337759285257) (lf 31337759285257)) (node (lf 117111747289221) (lf 1130511268542185492) (lf 117111747289221) (lf 117111747289221)) (node (lf 15369543845) (lf 127552879132686) (lf 15369543845) (lf 15369543845)) (lf 3539285))) (node (node (node (lf 1543626759) (lf 878288799225069596) (lf 1543626759) (lf 1543626759)) (node (lf 15503532199) (lf 98967321378868) (lf 15503532199) (lf 15503532199)) (node (lf 44535388905489) (lf 936839992360697894) (lf 44535388905489) (lf 44535388905489)) (node (lf 140753327947984) (lf 114362363281476) (lf 140753327947984) (lf 140753327947984))) (node (node (lf 112711552868493) (lf 14228676692) (lf 112711552868493) (lf 112711552868493)) (node (lf 101716973740197) (lf 139650862661696) (lf 101716973740197) (lf 101716973740197)) (node (lf 9076770979996205891734) (lf 1071971070926241872) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 115457138711704186097745982) (lf 972891882009526342) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 86321931657363) (lf 9664266256) (lf 86321931657363) (lf 86321931657363)) (node (lf 2056347) (lf 85221546786828) (lf 2056347) (lf 2056347)) (node (lf 141302345474265) (lf 9076734907762302648328) (lf 141302345474265) (lf 141302345474265)) (lf 3162407)) (node (node (lf 972861642219094152) (lf 94568469331996) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 57729259987013) (lf 1130531059885998102) (lf 57729259987013) (lf 57729259987013)) (node (lf 16040911047) (lf 14496727060) (lf 16040911047) (lf 16040911047)) (lf 3490145))) (node (node (node (lf 7305658333200028598407) (lf 86866250981406) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 8560118005452542083208) (lf 17047027838) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 14430134419) (lf 138002668585008) (lf 14430134419) (lf 14430134419)) (node (lf 134705544077493) (lf 127557308317776) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 9731956875) (lf 6346364587667236257808) (lf 9731956875) (lf 9731956875)) (node (lf 12416508055) (lf 139652339056726) (lf 12416508055) (lf 12416508055)) (node (lf 1810643) (lf 1108013062084804712) (lf 1810643) (lf 1810643)) (lf 17248821441)) (node (node (lf 6641530511650192507012) (lf 86871619387416) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 8523358271) (lf 1130533258238197772) (lf 8523358271) (lf 8523358271)) (node (lf 106994141370981130044981282) (lf 107761535320076) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3350935)) (node (node (lf 1279055281468424204) (lf 9371864809538799108124) (lf 1279055281468424204) (lf 1279055281468424204)) (node (lf 1679437) (lf 13288824902) (lf 1679437) (lf 1679437)) (node (lf 1908965) (lf 108861718052886) (lf 1908965) (lf 1908965)) (lf 3285391))))) (node (node (node (node (node (lf 90119) (lf 3162487) (lf 90119) (lf 90119)) (node (lf 990895282651873420) (lf 9371909845535072895004) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 59928820162573) (lf 1769499) (lf 59928820162573) (lf 59928820162573)) (node (lf 16040960235) (lf 135249997512726) (lf 16040960235) (lf 16040960235))) (node (node (lf 9740205138888510980100) (lf 1144001175226966046) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 15772000427) (lf 98967589650476) (lf 15772000427) (lf 15772000427)) (node (lf 1531287650685304900) (lf 138004547862576) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 17114783987) (lf 15571026024) (lf 17114783987) (lf 17114783987))) (node (node (lf 10671480967) (lf 9371630615761105649680) (lf 10671480967) (lf 10671480967)) (node (lf 101167016493206) (lf 90170356359204) (lf 101167016493206) (lf 101167016493206)) (node (lf 1827019) (lf 1130538762373087342) (lf 1827019) (lf 1827019)) (lf 3219847)) (node (node (lf 7822230220957885309060) (lf 918826693161484312) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 11806492703664705601592) (lf 698139315632504846) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1876131) (lf 135249326424076) (lf 1876131) (lf 1876131)) (lf 3547567))) (node (node (node (lf 7158066364012550996100) (lf 702640711203520528) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1400995) (lf 7084360459103108497438) (lf 1400995) (lf 1400995)) (node (lf 8117504253868195217548) (lf 747687708499165220) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 15906480301) (lf 108862657576996) (lf 15906480301) (lf 15906480301))) (node (node (lf 1006739467) (lf 98960878886964) (lf 1006739467) (lf 1006739467)) (node (lf 8707709974640019669132) (lf 7527136372163099492404) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 9003002018649834406084) (lf 1044942876092203076) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 16577798329) (lf 891820483057057840) (lf 16577798329) (lf 16577798329))) (node (node (lf 10035389090457605734408) (lf 9371657637358869921808) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 1581241) (lf 85221278351368) (lf 1581241) (lf 1581241)) (node (lf 6510338135) (lf 108860778528776) (lf 6510338135) (lf 6510338135)) (lf 3293453)) (node (node (lf 118208171532435) (lf 10201137176) (lf 118208171532435) (lf 118208171532435)) (node (lf 1663171) (lf 1071941932995690510) (lf 1663171) (lf 1663171)) (node (lf 7852564517) (lf 9445624755439914237964) (lf 7852564517) (lf 7852564517)) (lf 3539277))) (node (node (node (lf 10000375941) (lf 810731500307120152) (lf 10000375941) (lf 10000375941)) (node (lf 8412526040113757855906) (lf 117658348077086) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 12322848423588385046542) (lf 1071946881670430756) (lf 12322848423588385046542) (lf 12322848423588385046542)) (node (lf 16040927441) (lf 16509747248) (lf 16040927441) (lf 16040927441))) (node (node (lf 86321394720907) (lf 116561319460936) (lf 86321394720907) (lf 86321394720907)) (node (lf 12148170899) (lf 139650057355316) (lf 12148170899) (lf 12148170899)) (node (lf 122610110881991) (lf 1062958374113345606) (lf 122610110881991) (lf 122610110881991)) (node (lf 1153055660596461752) (lf 9445669815625443835960) (lf 1153055660596461752) (lf 1153055660596461752))) (node (node (lf 7748434236364146507923) (lf 9371720687753653223440) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1007679) (lf 1107970729612066824) (lf 1007679) (lf 1007679)) (node (lf 1144037465621446814) (lf 7674728314962298044424) (lf 1144037465621446814) (lf 1144037465621446814)) (lf 3359007)) (node (node (lf 1261038683667202056) (lf 864783497901375516) (lf 1261038683667202056) (lf 1261038683667202056)) (node (lf 8412670172895966150788) (lf 1044920335634071572) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7047274567) (lf 7674737325460087685134) (lf 7047274567) (lf 7047274567)) (lf 3539287))) (node (node (node (lf 4765048839) (lf 107212853280796) (lf 4765048839) (lf 4765048839)) (node (lf 128104447402149) (lf 1144013272673927220) (lf 128104447402149) (lf 128104447402149)) (node (lf 14027432081) (lf 1062940781927301158) (lf 14027432081) (lf 14027432081)) (node (lf 16577880275) (lf 134153572876356) (lf 16577880275) (lf 16577880275))) (node (node (lf 6346382602072256233604) (lf 1144031966183538774) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 101716973625493) (lf 15033172040) (lf 101716973625493) (lf 101716973625493)) (node (lf 119311441764505) (lf 127557845606504) (lf 119311441764505) (lf 119311441764505)) (node (lf 1153061709118554334) (lf 1062968272603676742) (lf 1153061709118554334) (lf 1153061709118554334))) (node (node (lf 117110136283283) (lf 123154966773776) (lf 117110136283283) (lf 117110136283283)) (node (lf 4362575901) (lf 1130511268005314572) (lf 4362575901) (lf 4362575901)) (node (lf 1153045214564942040) (lf 9076842994153359736840) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3326247)) (node (node (lf 1269787) (lf 8264952078723155656732) (lf 1269787) (lf 1269787)) (node (lf 57729796874309) (lf 16845668388) (lf 57729796874309) (lf 57729796874309)) (node (lf 9076870068535266164902) (lf 7674674278363839266836) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3309923)))) (node (node (node (node (lf 1138821) (lf 3342711) (lf 1138821) (lf 1138821)) (node (lf 10551960982613777399822) (lf 810740302507048990) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 12249124497688531386380) (lf 15570526312) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 1941613) (lf 7305739397988488773654) (lf 1941613) (lf 1941613))) (node (node (lf 84122371432583) (lf 13087604808) (lf 84122371432583) (lf 84122371432583)) (node (lf 26941055131661) (lf 105564659515436) (lf 26941055131661) (lf 26941055131661)) (node (lf 119311307530437) (lf 1130511270958104632) (lf 119311307530437) (lf 119311307530437)) (node (lf 17114783959) (lf 17181638784) (lf 17114783959) (lf 17114783959))) (node (node (lf 26939175854093) (lf 6641530507245635469328) (lf 26939175854093) (lf 26939175854093)) (node (lf 135251876954262) (lf 130852286586990) (lf 135251876954262) (lf 135251876954262)) (node (lf 2056403) (lf 7305577260705321746440) (lf 2056403) (lf 2056403)) (lf 3449251)) (node (node (lf 47830836387863) (lf 6641602569237720039448) (lf 47830836387863) (lf 47830836387863)) (node (lf 12953551032) (lf 738675560569667598) (lf 12953551032) (lf 12953551032)) (node (lf 1892515) (lf 7674584201973245181964) (lf 1892515) (lf 1892515)) (lf 3293509))) (node (node (node (lf 2483101701) (lf 878307490117713936) (lf 2483101701) (lf 2483101701)) (node (lf 10773348923200854310916) (lf 9371756724247253647390) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 8707854109071898083468) (lf 828752501791981604) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 8523735143) (lf 140748495257636) (lf 8523735143) (lf 8523735143))) (node (node (lf 13624270987) (lf 107215269199936) (lf 13624270987) (lf 13624270987)) (node (lf 16040419471) (lf 918833285130944564) (lf 16040419471) (lf 16040419471)) (node (lf 9003002017000365523092) (lf 1071964473856475204) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 17248985273) (lf 118760543928368) (lf 17248985273) (lf 17248985273))) (node (node (lf 114908697043081) (lf 92368640999440) (lf 114908697043081) (lf 114908697043081)) (node (lf 106115288703145) (lf 1130512367248523272) (lf 106115288703145) (lf 106115288703145)) (node (lf 778327) (lf 130851011411976) (lf 778327) (lf 778327)) (lf 3490065)) (node (node (lf 14429708439) (lf 9371900836136794882072) (lf 14429708439) (lf 14429708439)) (node (lf 55531042086981) (lf 10403086356) (lf 55531042086981) (lf 55531042086981)) (node (lf 15638241477) (lf 81373390077966) (lf 15638241477) (lf 15638241477)) (lf 3539279))) (node (node (node (lf 13221666949) (lf 918841536568459288) (lf 13221666949) (lf 13221666949)) (node (lf 1368103) (lf 139648580960286) (lf 1368103) (lf 1368103)) (node (lf 5436448841) (lf 1107975678689460260) (lf 5436448841) (lf 5436448841)) (node (lf 17248919761) (lf 114361557975096) (lf 17248919761) (lf 17248919761))) (node (node (lf 112710479093899) (lf 963882476215304259) (lf 112710479093899) (lf 112710479093899)) (node (lf 16308920467) (lf 112163071557696) (lf 16308920467) (lf 16308920467)) (node (lf 135804116164807) (lf 1153059506604736582) (lf 135804116164807) (lf 135804116164807)) (node (lf 1007723) (lf 9076689904751377694788) (lf 1007723) (lf 1007723))) (node (node (lf 46731190509587) (lf 7822230214356251344912) (lf 46731190509587) (lf 46731190509587)) (node (lf 1548443) (lf 698140415009931276) (lf 1548443) (lf 1548443)) (node (lf 193522637217886) (lf 9445615746041636225032) (lf 193522637217886) (lf 193522637217886)) (lf 3490079)) (node (node (lf 101715094462601) (lf 11275567132) (lf 101715094462601) (lf 101715094462601)) (node (lf 127008023044231) (lf 738675561106538518) (lf 127008023044231) (lf 127008023044231)) (node (lf 7449927719) (lf 7674521155976508391444) (lf 7449927719) (lf 7449927719)) (lf 3473755))) (node (node (node (lf 13355786375) (lf 963877533110681628) (lf 13355786375) (lf 13355786375)) (node (lf 101716168319113) (lf 112161460944968) (lf 101716168319113) (lf 101716168319113)) (node (lf 7718215763) (lf 1098969578946330662) (lf 7718215763) (lf 7718215763)) (node (lf 1675403390463279156) (lf 14497136710) (lf 1675403390463279156) (lf 1675403390463279156))) (node (node (lf 7527046286980775231620) (lf 15033983072) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 6936804533563976614036) (lf 117661435084876) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 15101272277) (lf 138004682965102) (lf 15101272277) (lf 15101272277)) (lf 17249067233)) (node (node (lf 99516071190661) (lf 7084252369413516525592) (lf 99516071190661) (lf 99516071190661)) (node (lf 12953559221) (lf 1130517865075179532) (lf 12953559221) (lf 12953559221)) (node (lf 843877) (lf 972855594232954892) (lf 843877) (lf 843877)) (lf 3309873)) (node (node (lf 1302683) (lf 7822284264148849655836) (lf 1302683) (lf 1302683)) (node (lf 12101424440460528091144) (lf 2056240) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 1621353597059760200) (lf 7674737328758622568468) (lf 1621353597059760200) (lf 1621353597059760200)) (lf 3228009)))) (node (node (node (node (lf 1138823) (lf 3416479) (lf 1138823) (lf 1138823)) (node (lf 122056462254222) (lf 11275583518) (lf 122056462254222) (lf 122056462254222)) (node (lf 121510062301381) (lf 15973179502) (lf 121510062301381) (lf 121510062301381)) (node (lf 13429720636300764741676) (lf 8560172038198548529174) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 92919001325701) (lf 810742501865848876) (lf 92919001325701) (lf 92919001325701)) (node (lf 59926403915789) (lf 7822338316140471222316) (lf 59926403915789) (lf 59926403915789)) (node (lf 121510599237829) (lf 138003206307896) (lf 121510599237829) (lf 121510599237829)) (node (lf 2023639) (lf 135255768875116) (lf 2023639) (lf 2023639))) (node (node (lf 44533509398543) (lf 7822122127965194256400) (lf 44533509398543) (lf 44533509398543)) (node (lf 171528109367320) (lf 698136016694919176) (lf 171528109367320) (lf 171528109367320)) (node (lf 9224371956932425629850) (lf 7231799291609604079624) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3178761)) (node (node (lf 118207768879251) (lf 9371720692151699734552) (lf 118207768879251) (lf 118207768879251)) (node (lf 17181450424) (lf 1130504671069667342) (lf 17181450424) (lf 17181450424)) (node (lf 1876069) (lf 972868788372684812) (lf 1876069) (lf 1876069)) (lf 3293511))) (node (node (node (lf 4630618117) (lf 954842291477438480) (lf 4630618117) (lf 4630618117)) (node (lf 95119098552453) (lf 9371810767442782191646) (lf 95119098552453) (lf 95119098552453)) (node (lf 7449747471) (lf 1130512369127571492) (lf 7449747471) (lf 7449747471)) (node (lf 1958119) (lf 135251071254566) (lf 1958119) (lf 1958119))) (node (node (lf 42333143932939) (lf 963877535526600768) (lf 42333143932939) (lf 42333143932939)) (node (lf 15973302414) (lf 112162266251316) (lf 15973302414) (lf 15973302414)) (node (lf 47834326425623) (lf 1107993270875504708) (lf 47834326425623) (lf 47834326425623)) (node (lf 17248887001) (lf 7674728341350577111096) (lf 17248887001) (lf 17248887001))) (node (node (lf 114358941237388) (lf 11275468816) (lf 114358941237388) (lf 114358941237388)) (node (lf 12416622745) (lf 138003205914632) (lf 12416622745) (lf 12416622745)) (node (lf 778271) (lf 882780298319101960) (lf 778271) (lf 778271)) (lf 3326231)) (node (node (lf 13745439023113) (lf 756691609286066204) (lf 13745439023113) (lf 13745439023113)) (node (lf 97926681115941660810297348) (lf 747682760227078164) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15906676901) (lf 108861181181966) (lf 15906676901) (lf 15906676901)) (lf 3391829))) (node (node (node (lf 1543577607) (lf 10201096216) (lf 1543577607) (lf 1543577607)) (node (lf 1324114368157466630) (lf 954857690277511212) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 5436416017) (lf 1130511269750145062) (lf 5436416017) (lf 5436416017)) (node (lf 130857723298000) (lf 135252279214136) (lf 130857723298000) (lf 130857723298000))) (node (node (lf 112709673787525) (lf 1144026468625399884) (lf 112709673787525) (lf 112709673787525)) (node (lf 64325255864357) (lf 117660629778496) (lf 64325255864357) (lf 64325255864357)) (node (lf 9076798002144061571270) (lf 1130531063778312272) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 70927023792239) (lf 9445669822222513602628) (lf 70927023792239) (lf 70927023792239))) (node (node (lf 29139004465157) (lf 105562780467216) (lf 29139004465157) (lf 29139004465157)) (node (lf 2056371) (lf 738675560435449868) (lf 2056371) (lf 2056371)) (node (lf 141302345490649) (lf 9076689871766028861448) (lf 141302345490649) (lf 141302345490649)) (lf 3227941)) (node (node (lf 119309428007061) (lf 774704902646890524) (lf 119309428007061) (lf 119309428007061)) (node (lf 1035945575395639430) (lf 891797948437413910) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15638257863) (lf 107762072190996) (lf 15638257863) (lf 15638257863)) (lf 3408225))) (node (node (node (lf 11208417415) (lf 878296495940796446) (lf 11208417415) (lf 11208417415)) (node (lf 828755251310133384) (lf 14228455508) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 16309199059) (lf 108862053597232) (lf 16309199059) (lf 16309199059)) (node (lf 16443547861) (lf 135253218738246) (lf 16443547861) (lf 16443547861))) (node (node (lf 2080497675) (lf 5756068777307456864272) (lf 2080497675) (lf 2080497675)) (node (lf 9002857884217955877012) (lf 123159530176596) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1008925627905638552) (lf 1071984265065775208) (lf 1008925627905638552) (lf 1008925627905638552)) (lf 141304358772929)) (node (node (lf 117108525670533) (lf 9371648634557661675544) (lf 117108525670533) (lf 117108525670533)) (node (lf 12685058205) (lf 1130531059214909452) (lf 12685058205) (lf 12685058205)) (node (lf 876611) (lf 90169349013516) (lf 876611) (lf 876611)) (lf 3359035)) (node (node (lf 10478020865789331144716) (lf 10469572636) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 15772262603) (lf 13154607172) (lf 15772262603) (lf 15772262603)) (node (lf 1908967) (lf 1044953870738718740) (lf 1908967) (lf 1908967)) (lf 3195245)))) (node (node (node (node (lf 1204363) (lf 3441023) (lf 1204363) (lf 1204363)) (node (lf 352291) (lf 7527046288075924013086) (lf 352291) (lf 352291)) (node (lf 130306960629957) (lf 16509788278) (lf 130306960629957) (lf 130306960629957)) (node (lf 15906726061) (lf 8560226081394077073430) (lf 15906726061) (lf 15906726061))) (node (node (lf 756683911430455428) (lf 918828892922937388) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 846771849111306380) (lf 117659287601196) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 134704738771093) (lf 936856485035114564) (lf 134704738771093) (lf 134704738771093)) (node (lf 17249001705) (lf 135256305746036) (lf 17249001705) (lf 17249001705))) (node (node (lf 44533509398537) (lf 6346391609265000529936) (lf 44533509398537) (lf 44533509398537)) (node (lf 12416622745) (lf 16845438984) (lf 12416622745) (lf 12416622745)) (node (lf 14832804045) (lf 90169080578056) (lf 14832804045) (lf 14832804045)) (lf 3293449)) (node (node (lf 10268893319) (lf 98966247473176) (lf 10268893319) (lf 10268893319)) (node (lf 614467) (lf 936833944174329870) (lf 614467) (lf 614467)) (node (lf 7047258149) (lf 972885281047347212) (lf 7047258149) (lf 7047258149)) (lf 3457353))) (node (node (node (lf 9463472261) (lf 1143993478645571600) (lf 9463472261) (lf 9463472261)) (node (lf 99517413499013) (lf 112160789856286) (lf 99517413499013) (lf 99517413499013)) (node (lf 7449862215) (lf 1130531060825522212) (lf 7449862215) (lf 7449862215)) (node (lf 16040960233) (lf 13288128560) (lf 16040960233) (lf 16040960233))) (node (node (lf 24740957888517) (lf 1144019866924638272) (lf 24740957888517) (lf 24740957888517)) (node (lf 167130062790700) (lf 117659824472116) (lf 167130062790700) (lf 167130062790700)) (node (lf 12617996332616565440534) (lf 118760544624710) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 1153056760913526968) (lf 7674737348549831868472) (lf 1153056760913526968) (lf 1153056760913526968))) (node (node (lf 10134659219) (lf 774698305577123856) (lf 10134659219) (lf 10134659219)) (node (lf 516157) (lf 1130533257969762312) (lf 516157) (lf 516157)) (node (lf 15101321375) (lf 7305739390291907379208) (lf 15101321375) (lf 15101321375)) (lf 3391773)) (node (node (lf 10330428896601853558792) (lf 86871887822876) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1026937276964839618) (lf 891797948303196180) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 9003074085041038983332) (lf 130851414065166) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3359063))) (node (node (node (lf 2617368583) (lf 107213659275292) (lf 2617368583) (lf 2617368583)) (node (lf 1368199) (lf 918833291304992820) (lf 1368199) (lf 1368199)) (node (lf 53331750395921) (lf 1130517866820010022) (lf 53331750395921) (lf 53331750395921)) (node (lf 7986913395) (lf 14497120324) (lf 7986913395) (lf 7986913395))) (node (node (lf 95118293049477) (lf 1144030866671910996) (lf 95118293049477) (lf 95118293049477)) (node (lf 101716973740181) (lf 954875276826345544) (lf 101716973740181) (lf 101716973740181)) (node (lf 9076798002144061472918) (lf 1130534362313244752) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 115457101795695841518534718) (lf 8560226107782356140102) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 99516071190675) (lf 112159850332176) (lf 99516071190675) (lf 99516071190675)) (node (lf 1126003272882405530) (lf 137998104920076) (lf 1126003272882405530) (lf 1126003272882405530)) (node (lf 141302345474257) (lf 9445669789237164769288) (lf 141302345474257) (lf 141302345474257)) (lf 3211559)) (node (node (lf 972878684850667668) (lf 9371720694350722990108) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 40136939708425) (lf 1130533258909286422) (lf 40136939708425) (lf 40136939708425)) (node (lf 16040911015) (lf 127553281785876) (lf 16040911015) (lf 16040911015)) (lf 3514795))) (node (node (node (lf 1122313) (lf 954849988058832926) (lf 1122313) (lf 1122313)) (node (lf 1044936279962468488) (lf 7084360466799689891884) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 8929188018558074372242) (lf 16846094384) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 1103514964915290292) (lf 129756331606096) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 87420906365063) (lf 6641512492847125954576) (lf 87420906365063) (lf 87420906365063)) (node (lf 16577405095) (lf 139653010145376) (lf 16577405095) (lf 16577405095)) (node (lf 1810635) (lf 1130534364192292972) (lf 1810635) (lf 1810635)) (lf 17248821441)) (node (node (lf 7822122132367603810436) (lf 774711505085366296) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 8523341855) (lf 1071941932861472780) (lf 8523341855) (lf 8523341855)) (node (lf 1892581) (lf 108861046964236) (lf 1892581) (lf 1892581)) (lf 3375425)) (node (node (lf 103914386137229) (lf 7896161312436369653788) (lf 103914386137229) (lf 103914386137229)) (node (lf 44535388921925) (lf 13288562758) (lf 44535388921925) (lf 44535388921925)) (node (lf 15638241449) (lf 114359276273686) (lf 15638241449) (lf 15638241449)) (lf 3482023))))) (node (node (node (node (node (lf 286739) (lf 3211639) (lf 286739) (lf 286739)) (node (lf 8117414155484147122316) (lf 123155772080156) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 59928551661581) (lf 1769627) (lf 59928551661581) (lf 59928551661581)) (node (lf 15906726091) (lf 140747555733526) (lf 15906726091) (lf 15906726091))) (node (node (lf 9740205143286557491204) (lf 1144021518340046878) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 1400971) (lf 9371756731943835041836) (lf 1400971) (lf 1400971)) (node (lf 1531270608053633044) (lf 130852286480432) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 16577880279) (lf 15839461484) (lf 16577880279) (lf 16577880279))) (node (node (lf 711647915559436422) (lf 5829873768000938803216) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 135252279705766) (lf 10402881584) (lf 135252279705766) (lf 135252279705766)) (node (lf 2056415) (lf 76974940848136) (lf 2056415) (lf 2056415)) (lf 3293443)) (node (node (lf 1237015) (lf 954855490180513816) (lf 1237015) (lf 1237015)) (node (lf 11806492703664705601584) (lf 698140415144149006) (lf 11806492703664705601584) (lf 11806492703664705601584)) (node (lf 1925351) (lf 140746884644876) (lf 1925351) (lf 1925351)) (lf 3178821))) (node (node (node (lf 1089541) (lf 711647910458277904) (lf 1089541) (lf 1089541)) (node (lf 1466531) (lf 7527082316872943042590) (lf 1466531) (lf 1466531)) (node (lf 8707800064226900869260) (lf 1130494776941264932) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1067481769849749676) (lf 114360215797796) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 2885787659) (lf 963869282075697204) (lf 2885787659) (lf 2885787659)) (node (lf 1062952877763625100) (lf 7822284277342989189172) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 8117540287063797563540) (lf 1130531062973005892) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 16577667257) (lf 936856480001851440) (lf 16577667257) (lf 16577667257))) (node (node (lf 79724190736521) (lf 774711504548495376) (lf 79724190736521) (lf 79724190736521)) (node (lf 12416524441) (lf 882790748243132424) (lf 12416524441) (lf 12416524441)) (node (lf 794719) (lf 114358336749576) (lf 794719) (lf 794719)) (lf 3408145)) (node (node (lf 14429642899) (lf 112160387203096) (lf 14429642899) (lf 14429642899)) (node (lf 1728707) (lf 1130534357884059662) (lf 1728707) (lf 1728707)) (node (lf 6778560549) (lf 972891878117212172) (lf 6778560549) (lf 6778560549)) (lf 3359055))) (node (node (node (lf 11074117765) (lf 878307490654584856) (lf 11074117765) (lf 11074117765)) (node (lf 8412490009117514285188) (lf 9371909846634584522782) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 12322920488879407054862) (lf 1130534359360454692) (lf 12322920488879407054862) (lf 12322920488879407054862)) (node (lf 17248936145) (lf 17180917808) (lf 17248936145) (lf 17248936145))) (node (node (lf 95117487743115) (lf 589891) (lf 95117487743115) (lf 95117487743115)) (node (lf 16308936883) (lf 954868679756546112) (lf 16308936883) (lf 16308936883)) (node (lf 122610110881943) (lf 1130533262130511942) (lf 122610110881943) (lf 122610110881943)) (node (lf 2056315) (lf 7674737355146901635140) (lf 2056315) (lf 2056315))) (node (node (lf 1220629) (lf 7084360451406527102992) (lf 1220629) (lf 1220629)) (node (lf 94905178124558540946620442) (lf 1130538755527983112) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1843297) (lf 972885280778911752) (lf 1843297) (lf 1843297)) (lf 3408159)) (node (node (lf 84122774184073) (lf 92369446305820) (lf 84122774184073) (lf 84122774184073)) (node (lf 1630279) (lf 1130531059751780372) (lf 1630279) (lf 1630279)) (node (lf 7047274535) (lf 972886380693209102) (lf 7047274535) (lf 7047274535)) (lf 3359067))) (node (node (node (lf 9597689991) (lf 918841536836894748) (lf 9597689991) (lf 9597689991)) (node (lf 101716168335497) (lf 105564391145536) (lf 101716168335497) (lf 101716168335497)) (node (lf 15101206673) (lf 1130533259983028262) (lf 15101206673) (lf 15101206673)) (node (lf 16577880243) (lf 135253084520516) (lf 16577880243) (lf 16577880243))) (node (node (lf 7526974222789667537028) (lf 15033172003) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 134702591025317) (lf 17046683720) (lf 134702591025317) (lf 134702591025317)) (node (lf 15101272279) (lf 138004280311912) (lf 15101272279) (lf 15101272279)) (node (lf 2105473) (lf 9076843028238220197958) (lf 2105473) (lf 2105473))) (node (node (lf 86321931657349) (lf 139647641436176) (lf 86321931657349) (lf 86321931657349)) (node (lf 4094074925) (lf 891797947766325260) (lf 4094074925) (lf 4094074925)) (node (lf 1153045214564942032) (lf 78074720927756) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3178801)) (node (node (lf 237595) (lf 98966515908636) (lf 237595) (lf 237595)) (node (lf 44535120437257) (lf 11141341222) (lf 44535120437257) (lf 44535120437257)) (node (lf 1908841) (lf 7305793440084505690132) (lf 1908841) (lf 1908841)) (lf 3342691)))) (node (node (node (node (lf 1204357) (lf 3449251) (lf 1204357) (lf 1204357)) (node (lf 86441664369572064459407374) (lf 864783498035593246) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 114912724082885) (lf 16846225512) (lf 114912724082885) (lf 114912724082885)) (node (lf 59930162339885) (lf 7674674279463350894614) (lf 59930162339885) (lf 59930162339885))) (node (node (lf 92919001325703) (lf 1376419) (lf 92919001325703) (lf 92919001325703)) (node (lf 26941055082509) (lf 9371810775139363586092) (lf 26941055082509) (lf 26941055082509)) (node (lf 119311307530389) (lf 891813891691561016) (lf 119311307530389) (lf 119311307530389)) (node (lf 2089207) (lf 130857453863016) (lf 2089207) (lf 2089207))) (node (node (lf 44531361898509) (lf 7084252365015470014480) (lf 44531361898509) (lf 44531361898509)) (node (lf 1515577) (lf 138005084799003) (lf 1515577) (lf 1515577)) (node (lf 1728667) (lf 7674512142180183867400) (lf 1728667) (lf 1728667)) (lf 3482023)) (node (node (lf 10256777027746147745798) (lf 7822194189957278826520) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 140750441906360) (lf 1130493675953225742) (lf 140750441906360) (lf 140750441906360)) (node (lf 1990891) (lf 8707601870102859120652) (lf 1990891) (lf 1990891)) (lf 3342661))) (node (node (node (lf 4630585349) (lf 79169669586960) (lf 4630585349) (lf 4630585349)) (node (lf 10773348927598900822020) (lf 7822284265248361283614) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 5436432455) (lf 1130504672546062372) (lf 5436432455) (lf 5436432455)) (node (lf 17114718443) (lf 11140464678) (lf 17114718443) (lf 17114718443))) (node (node (lf 7453250302387237781643) (lf 918841539252813888) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 16040386703) (lf 12080185396) (lf 16040386703) (lf 16040386703)) (node (lf 9003002018649834291348) (lf 1130534361507938372) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 16443580633) (lf 118761215098928) (lf 16443580633) (lf 16443580633))) (node (node (lf 79724123619464) (lf 918826692624613392) (lf 79724123619464) (lf 79724123619464)) (node (lf 106115288703129) (lf 936833943771676680) (lf 106115288703129) (lf 106115288703129)) (node (lf 8523604055) (lf 135249057988616) (lf 8523604055) (lf 8523604055)) (lf 3522833)) (node (node (lf 14429642887) (lf 117657945423896) (lf 14429642887) (lf 14429642887)) (node (lf 46734412128261) (lf 16845537300) (lf 46734412128261) (lf 46734412128261)) (node (lf 15638241445) (lf 90169483231246) (lf 15638241445) (lf 15638241445)) (lf 3195219))) (node (node (node (lf 13221798021) (lf 954846689523949592) (lf 13221798021) (lf 13221798021)) (node (lf 161630826807302) (lf 810742502201393196) (lf 161630826807302) (lf 161630826807302)) (node (lf 6510223437) (lf 1153011674963247140) (lf 6510223437) (lf 6510223437)) (node (lf 17248886993) (lf 14497022008) (lf 17248886993) (lf 17248886993))) (node (node (lf 112711552835723) (lf 963882483530252364) (lf 112711552835723) (lf 112711552835723)) (node (lf 1482805) (lf 9371864829330008408128) (lf 1482805) (lf 1482805)) (node (lf 135804116164759) (lf 118761215713360) (lf 135804116164759) (lf 135804116164759)) (node (lf 2089211) (lf 9445624786226239815748) (lf 2089211) (lf 2089211))) (node (node (lf 29139004497941) (lf 98965710602256) (lf 29139004497941) (lf 29139004497941)) (node (lf 2056381) (lf 10403020812) (lf 2056381) (lf 2056381)) (node (lf 1585337444088922192) (lf 7674737322161552801800) (lf 1585337444088922192) (lf 1585337444088922192)) (lf 3522847)) (node (node (lf 119307280507017) (lf 1144006674798854172) (lf 119307280507017) (lf 119307280507017)) (node (lf 126458200121538) (lf 747682760361295894) (lf 126458200121538) (lf 126458200121538)) (node (lf 7986798663) (lf 91269397528596) (lf 7986798663) (lf 7986798663)) (lf 3539291))) (node (node (node (lf 10134610055) (lf 10469531676) (lf 10134610055) (lf 10134610055)) (node (lf 128105521160357) (lf 116559507521608) (lf 128105521160357) (lf 128105521160357)) (node (lf 5704933395) (lf 1107976778201088038) (lf 5704933395) (lf 5704933395)) (node (lf 13724904574675183108148) (lf 127556637229126) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 7527046286980976582788) (lf 17046683683) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 9002857885867424759972) (lf 123158993305676) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 123709622493337) (lf 138005085618292) (lf 123709622493337) (lf 123709622493337)) (lf 17249067201)) (node (node (lf 117108257235077) (lf 7526974227183351070744) (lf 117108257235077) (lf 117108257235077)) (node (lf 12953559213) (lf 118757658820620) (lf 12953559213) (lf 12953559213)) (node (lf 876645) (lf 8707502790911056789516) (lf 876645) (lf 876645)) (lf 3178809)) (node (node (lf 1269907) (lf 105563585773596) (lf 1269907) (lf 1269907)) (node (lf 12101532526851584983048) (lf 12349300792) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 1621353597059760200) (lf 972886381095862292) (lf 1621353597059760200) (lf 1621353597059760200)) (lf 3260777)))) (node (node (node (node (lf 1204359) (lf 3359103) (lf 1204359) (lf 1204359)) (node (lf 999886538786652302) (lf 1144006674933071902) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 130306155323589) (lf 16846323828) (lf 130306155323589) (lf 130306155323589)) (node (lf 1639370194860736556) (lf 7674737329858134196246) (lf 1639370194860736556) (lf 1639370194860736556))) (node (node (lf 92919001391241) (lf 878307491996762156) (lf 92919001391241) (lf 92919001391241)) (node (lf 103915460010125) (lf 112161729380396) (lf 103915460010125) (lf 103915460010125)) (node (lf 121510599237781) (lf 1130537659237564472) (lf 121510599237781) (lf 121510599237781)) (node (lf 17114783959) (lf 140753327095916) (lf 17114783959) (lf 17114783959))) (node (node (lf 26939175837705) (lf 85771570872336) (lf 26939175837705) (lf 26939175837705)) (node (lf 1405158271937314840) (lf 698139315229851656) (lf 1405158271937314840) (lf 1405158271937314840)) (node (lf 15101305045) (lf 7305586267904576503816) (lf 15101305045) (lf 15101305045)) (lf 3211529)) (node (node (lf 87421443301511) (lf 7084360455804573614104) (lf 87421443301511) (lf 87421443301511)) (node (lf 1597507) (lf 882790748645785614) (lf 1597507) (lf 1597507)) (node (lf 7315726437) (lf 8707610877302113878028) (lf 7315726437) (lf 7315726437)) (lf 3342663))) (node (node (node (lf 2483200005) (lf 963849490866397200) (lf 2483200005) (lf 2483200005)) (node (lf 125905692598437) (lf 963857187447832606) (lf 125905692598437) (lf 125905692598437)) (node (lf 7449698375) (lf 118758262923300) (lf 7449698375) (lf 7449698375)) (node (lf 2089199) (lf 140748629475366) (lf 2089199) (lf 2089199))) (node (node (lf 24740957921293) (lf 12885426211) (lf 24740957921293) (lf 24740957921293)) (node (lf 15973269646) (lf 9371864822732938641460) (lf 15973269646) (lf 15973269646)) (node (lf 65426781003799) (lf 1130538759554515012) (lf 65426781003799) (lf 65426781003799)) (node (lf 17248755897) (lf 8560172056890246201400) (lf 17248755897) (lf 17248755897))) (node (node (lf 114358941237384) (lf 1144006673993547792) (lf 114358941237384) (lf 114358941237384)) (node (lf 12953526441) (lf 1044920334828765192) (lf 12953526441) (lf 12953526441)) (node (lf 8523603999) (lf 891787497708060680) (lf 8523603999) (lf 8523603999)) (lf 3408153)) (node (node (lf 31337759301653) (lf 6346391615862070296604) (lf 31337759301653) (lf 31337759301653)) (node (lf 97926681115943859833552900) (lf 1130504671472320532) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16443547845) (lf 114358739402766) (lf 16443547845) (lf 16443547845)) (lf 3424597))) (node (node (node (lf 2617319431) (lf 13087473688) (lf 2617319431) (lf 2617319431)) (node (lf 1384615) (lf 11544100908) (lf 1384615) (lf 1384615)) (node (lf 6510223377) (lf 891803996086911014) (lf 6510223377) (lf 6510223377)) (node (lf 140753462198480) (lf 140749837434936) (lf 140753462198480) (lf 140753462198480))) (node (node (lf 95118293082253) (lf 963886874261880899) (lf 95118293082253) (lf 95118293082253)) (node (lf 64325255864341) (lf 9371909865326282195008) (lf 64325255864341) (lf 64325255864341)) (node (lf 8191327264458147414166) (lf 1062963871671484496) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 115457138711704186634747998) (lf 1044953873959944260) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 46732801187861) (lf 9371810759746200797200) (lf 46732801187861) (lf 46732801187861)) (node (lf 1400987) (lf 1130493675819008012) (lf 1400987) (lf 1400987)) (node (lf 141302345490641) (lf 9445624753240890982408) (lf 141302345490641) (lf 141302345490641)) (lf 3309861)) (node (node (lf 119309428007049) (lf 7527046286976412385308) (lf 119309428007049) (lf 119309428007049)) (node (lf 1035945575395639430) (lf 936833944711200790) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15638257831) (lf 108861583835156) (lf 15638257831) (lf 15638257831)) (lf 3440993))) (node (node (node (lf 13355901063) (lf 810734798842003486) (lf 13355901063) (lf 13355901063)) (node (lf 1044936279962468516) (lf 14362673238) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 14295916691) (lf 138001997414448) (lf 14295916691) (lf 14295916691)) (node (lf 16443547829) (lf 140750776959046) (lf 16443547829) (lf 16443547829))) (node (node (lf 2080497671) (lf 5829855753602429288464) (lf 2080497671) (lf 2080497671)) (node (lf 9002857885867424645268) (lf 139652204838996) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 12765696389844098957338) (lf 1130534363923857512) (lf 12765696389844098957338) (lf 12765696389844098957338)) (lf 2105569)) (node (node (lf 117110136348821) (lf 6346391613663047041048) (lf 117110136348821) (lf 117110136348821)) (node (lf 12684992669) (lf 1062926485121359884) (lf 12684992669) (lf 12684992669)) (node (lf 942147) (lf 91268860657676) (lf 942147) (lf 942147)) (lf 3391803)) (node (node (lf 1279038238836817932) (lf 7822338307344378200092) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 13758980235) (lf 13154345028) (lf 13758980235) (lf 13758980235)) (node (lf 15638257833) (lf 101165136543766) (lf 15638257833) (lf 15638257833)) (lf 3244397)))) (node (node (node (node (lf 1335435) (lf 3506559) (lf 1335435) (lf 1335435)) (node (lf 417827) (lf 7822194193255813709854) (lf 417827) (lf 417827)) (node (lf 121509793800333) (lf 16846340214) (lf 121509793800333) (lf 121509793800333)) (node (lf 130307900154029) (lf 1044953870872936470) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 756688309476966532) (lf 918841537910636588) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 1062952877763674276) (lf 123156845821996) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 134705007206597) (lf 1130517868833275972) (lf 134705007206597) (lf 134705007206597)) (node (lf 17249001689) (lf 140753863966836) (lf 17249001689) (lf 17249001689))) (node (node (lf 10035389073414974177288) (lf 7084261372214724771856) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 1515701) (lf 738675560167014408) (lf 1515701) (lf 1515701)) (node (lf 14832803997) (lf 9127198728) (lf 14832803997) (lf 14832803997)) (lf 3326217)) (node (node (lf 118207768879239) (lf 7822284261949826400280) (lf 118207768879239) (lf 118207768879239)) (node (lf 680003) (lf 1130517865209397262) (lf 680003) (lf 680003)) (node (lf 7315693637) (lf 8707745985290935238668) (lf 7315693637) (lf 7315693637)) (lf 3375437))) (node (node (node (lf 10000343173) (lf 702645109250031640) (lf 10000343173) (lf 10000343173)) (node (lf 125906229502117) (lf 9371864810638310735902) (lf 125906229502117) (lf 125906229502117)) (node (lf 6375923727) (lf 1062939682415673380) (lf 6375923727) (lf 6375923727)) (node (lf 17248936173) (lf 13959299120) (lf 17248936173) (lf 17248936173))) (node (node (lf 42334217805837) (lf 112155286896675) (lf 42334217805837) (lf 42334217805837)) (node (lf 167129056116752) (lf 9371909858729212428340) (lf 167129056116752) (lf 167129056116752)) (node (lf 12618104422856248672278) (lf 138003206422598) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 1153056760913395896) (lf 972886383511781432) (lf 1153056760913395896) (lf 1153056760913395896))) (node (node (lf 12013707411) (lf 7527046280379342618640) (lf 12013707411) (lf 12013707411)) (node (lf 499739) (lf 1071941932593037320) (lf 499739) (lf 499739)) (node (lf 17114587351) (lf 7674674271766769500168) (lf 17114587351) (lf 17114587351)) (lf 3440925)) (node (node (lf 1261021641035644936) (lf 9371657643955939688476) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 954875284410613892) (lf 1130512368053829652) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 1892455) (lf 135249460641806) (lf 1892455) (lf 1892455)) (lf 3408215))) (node (node (node (lf 4764852231) (lf 810733699330375708) (lf 4764852231) (lf 4764852231)) (node (lf 1892519) (lf 954862088324022324) (lf 1892519) (lf 1892519)) (node (lf 53331750363153) (lf 118758397141030) (lf 53331750363153) (lf 53331750363153)) (node (lf 7986896979) (lf 127556503011396) (lf 7986896979) (lf 7986896979))) (node (node (lf 112710479093893) (lf 14362001475) (lf 112710479093893) (lf 112710479093893)) (node (lf 134702591025331) (lf 13690830920) (lf 134702591025331) (lf 134702591025331)) (node (lf 9076798001593970114710) (lf 1098992668690514000) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 9445881521099734106334) (lf 9076734941847163109446) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 117108257235091) (lf 9371864802941729341456) (lf 117108257235091) (lf 117108257235091)) (node (lf 1548349) (lf 828747552983023628) (lf 1548349) (lf 1548349)) (node (lf 141302345441489) (lf 1044953869933412360) (lf 141302345441489) (lf 141302345441489)) (lf 3227943)) (node (node (lf 7969822186296669536392) (lf 7084360458003596869660) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 57729796874311) (lf 1130534358420930582) (lf 57729796874311) (lf 57729796874311)) (node (lf 16577781959) (lf 135249863294996) (lf 16577781959) (lf 16577781959)) (lf 3539297))) (node (node (node (lf 40133852274697) (lf 963857187447791646) (lf 40133852274697) (lf 40133852274697)) (node (lf 1044936279962452104) (lf 810742495758942252) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 1744981) (lf 127553751547952) (lf 1744981) (lf 1744981)) (node (lf 2023543) (lf 130855843250256) (lf 2023543) (lf 2023543))) (node (node (lf 9731956871) (lf 7526956208386795044880) (lf 9731956871) (lf 9731956871)) (node (lf 16577405079) (lf 85221681618958) (lf 16577405079) (lf 16577405079)) (node (lf 2056413) (lf 1130537662727225452) (lf 2056413) (lf 2056413)) (lf 3162371)) (node (node (lf 7822230220957885309074) (lf 810740302104395800) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 1581121) (lf 1098963530625744908) (lf 1581121) (lf 1581121)) (node (lf 1925349) (lf 114358605185036) (lf 1925349) (lf 1925349)) (lf 3408193)) (node (node (lf 846763051944411276) (lf 8265096193911231774748) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 42336231399437) (lf 16845946950) (lf 42336231399437) (lf 42336231399437)) (node (lf 15638241449) (lf 14496743446) (lf 15638241449) (lf 15638241449)) (lf 3178869))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3252619) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10551960965571011592206) (lf 139648446742556) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 12249124497688531386436) (lf 1769595) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 16040943819) (lf 972867689532129302) (lf 16040943819) (lf 16040943819))) (node (node (lf 9740205143287027277830) (lf 94569275613228) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 1925291) (lf 7822284272944942678060) (lf 1925291) (lf 1925291)) (node (lf 1531287650685304852) (lf 138005084799024) (lf 1531287650685304852) (lf 1531287650685304852)) (node (lf 2023667) (lf 15973679214) (lf 2023667) (lf 2023667))) (node (node (lf 1187857) (lf 756690508969115664) (lf 1187857) (lf 1187857)) (node (lf 135252279705750) (lf 114359612170320) (lf 135252279705750) (lf 135252279705750)) (node (lf 1826971) (lf 78074452492296) (lf 1826971) (lf 1826971)) (lf 3326211)) (node (node (lf 17044108140563) (lf 963862689435271192) (lf 17044108140563) (lf 17044108140563)) (node (lf 11806492703664705568816) (lf 10403037198) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 1990887) (lf 6125057699778824273932) (lf 1990887) (lf 1990887)) (lf 3195205))) (node (node (node (lf 872488965) (lf 107213659176976) (lf 872488965) (lf 872488965)) (node (lf 1351717) (lf 8264952079822667284510) (lf 1351717) (lf 1351717)) (node (lf 8707854109071898132620) (lf 90170355744804) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1957999) (lf 129753378816036) (lf 1957999) (lf 1957999))) (node (node (lf 9597722763) (lf 12080144436) (lf 9597722763) (lf 9597722763)) (node (lf 11476983951) (lf 105565196386356) (lf 11476983951) (lf 11476983951)) (node (lf 9003002018649834406036) (lf 1062957274601717828) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 17248985321) (lf 118760409694256) (lf 17248985321) (lf 17248985321))) (node (node (lf 114908697059469) (lf 810740301567524880) (lf 114908697059469) (lf 114908697059469)) (node (lf 1515689) (lf 1130511267736879112) (lf 1515689) (lf 1515689)) (node (lf 8523620447) (lf 14496628744) (lf 8523620447) (lf 8523620447)) (lf 3440913)) (node (node (lf 10671546503) (lf 8265096191712208519192) (lf 10671546503) (lf 10671546503)) (node (lf 1613893) (lf 1107970730014720014) (lf 1613893) (lf 1613893)) (node (lf 15906709733) (lf 1044953870201847820) (lf 15906709733) (lf 15906709733)) (lf 3408207))) (node (node (node (lf 13221601413) (lf 83567716098072) (lf 13221601413) (lf 13221601413)) (node (lf 8412526037914533249156) (lf 123155906297886) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 12322920488879407022094) (lf 1098968479434702884) (lf 12322920488879407022094) (lf 12322920488879407022094)) (node (lf 17248919785) (lf 107764488110136) (lf 17248919785) (lf 17248919785))) (node (node (lf 112709673787531) (lf 1597512) (lf 112709673787531) (lf 112709673787531)) (node (lf 1466515) (lf 12885491776) (lf 1466515) (lf 1466515)) (node (lf 135804250415303) (lf 1071965573368102982) (lf 135804250415303) (lf 135804250415303)) (node (lf 1040507) (lf 972886384317087812) (lf 1040507) (lf 1040507))) (node (node (lf 15944596496403) (lf 810727102596153360) (lf 15944596496403) (lf 15944596496403)) (node (lf 1548467) (lf 698136016963354636) (lf 1548467) (lf 1548467)) (node (lf 1585337444088922192) (lf 8560172030501967134728) (lf 1585337444088922192) (lf 1585337444088922192)) (lf 3440927)) (node (node (lf 101715094462613) (lf 918826693429919772) (lf 101715094462613) (lf 101715094462613)) (node (lf 5839069255) (lf 1130537656821645332) (lf 5839069255) (lf 5839069255)) (node (lf 7986864231) (lf 1044953870336065550) (lf 7986864231) (lf 7986864231)) (lf 3391835))) (node (node (node (lf 10134560903) (lf 954848888547205148) (lf 10134560903) (lf 10134560903)) (node (lf 128105521160359) (lf 954868685393788992) (lf 128105521160359) (lf 128105521160359)) (node (lf 123159329734800) (lf 1071947981182058534) (lf 123159329734800) (lf 123159329734800)) (node (lf 9224480056519836713138) (lf 140750642741316) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 7527046280383705464964) (lf 15033720928) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 103915996881045) (lf 116561923440716) (lf 103915996881045) (lf 103915996881045)) (node (lf 123709622509721) (lf 138004548747372) (lf 123709622509721) (lf 123709622509721)) (node (lf 70927023611969) (lf 9076843033735778336848) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 99516339658901) (lf 756690509505986584) (lf 99516339658901) (lf 99516339658901)) (node (lf 4094074909) (lf 1130512367516958732) (lf 4094074909) (lf 4094074909)) (node (lf 1153045214564909264) (lf 7231763265011608305676) (lf 1153045214564909264) (lf 1153045214564909264)) (lf 3211569)) (node (node (lf 253979) (lf 9371756723147742019612) (lf 253979) (lf 253979)) (node (lf 57729259970569) (lf 16845684774) (lf 57729259970569) (lf 57729259970569)) (node (lf 1621353597059760200) (lf 972885281584218132) (lf 1621353597059760200) (lf 1621353597059760200)) (lf 3178857)))) (node (node (node (node (lf 1335429) (lf 3187075) (lf 1335429) (lf 1335429)) (node (lf 87421510402190) (lf 918826693564137502) (lf 87421510402190) (lf 87421510402190)) (node (lf 114912724082829) (lf 15838961772) (lf 114912724082829) (lf 114912724082829)) (node (lf 1639370194860933196) (lf 7305793441184017317910) (lf 1639370194860933196) (lf 1639370194860933196))) (node (node (lf 84122371432581) (lf 1376323) (lf 84122371432581) (lf 84122371432581)) (node (lf 59926672416805) (lf 918828887084433452) (lf 59926672416805) (lf 59926672416805)) (node (lf 134704470319301) (lf 1130512370469748792) (lf 134704470319301) (lf 134704470319301)) (node (lf 16577781975) (lf 135255500439656) (lf 16577781975) (lf 16577781975))) (node (node (lf 26939175854089) (lf 702640711539064848) (lf 26939175854089) (lf 26939175854089)) (node (lf 35737953542169) (lf 698134917183275016) (lf 35737953542169) (lf 35737953542169)) (node (lf 2056395) (lf 8559955857719852957704) (lf 2056395) (lf 2056395)) (lf 3514795)) (node (node (lf 87421443301523) (lf 7895981166252251250712) (lf 87421443301523) (lf 87421443301523)) (node (lf 140750441906360) (lf 747682759824424974) (lf 140750441906360) (lf 140750441906360)) (node (lf 1925315) (lf 7231871351402665394188) (lf 1925315) (lf 1925315)) (lf 3162439))) (node (node (node (lf 1409392645) (lf 107212047974416) (lf 1409392645) (lf 1409392645)) (node (lf 88255274414894044026257412) (lf 7896071241543333707806) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 7449747527) (lf 882795697320525860) (lf 7449747527) (lf 7449747527)) (node (lf 1958123) (lf 108862791794726) (lf 1958123) (lf 1958123))) (node (node (lf 1155085) (lf 954868679756505152) (lf 1155085) (lf 1155085)) (node (lf 11409866894) (lf 7822338320538517733428) (lf 11409866894) (lf 11409866894)) (node (lf 1761367) (lf 1098986071620747332) (lf 1761367) (lf 1761367)) (node (lf 16443580601) (lf 127557845188656) (lf 16443580601) (lf 16443580601))) (node (node (lf 936828446616682632) (lf 954855489643642896) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 12953526453) (lf 1130517864806744072) (lf 12953526453) (lf 12953526453)) (node (lf 6376054815) (lf 140746616209416) (lf 6376054815) (lf 6376054815)) (lf 3195157)) (node (node (lf 7895918115861830975622) (lf 123155503644696) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 97926090784102505085681668) (lf 738675560972320788) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 16443613413) (lf 9529851918) (lf 16443613413) (lf 16443613413)) (lf 3342675))) (node (node (node (lf 1105927) (lf 963853888912908312) (lf 1105927) (lf 1105927)) (node (lf 161635054706722) (lf 94569274867756) (lf 161635054706722) (lf 161635054706722)) (node (lf 5436448785) (lf 91269867372582) (lf 5436448785) (lf 5436448785)) (node (lf 1153052362330144976) (lf 127555697705016) (lf 1153052362330144976) (lf 1153052362330144976))) (node (node (lf 86321394720901) (lf 13690830915) (lf 86321394720901) (lf 86321394720901)) (node (lf 31339638579221) (lf 116561118134336) (lf 31339638579221) (lf 31339638579221)) (node (lf 135804653068487) (lf 138003206504528) (lf 135804653068487) (lf 135804653068487)) (node (lf 2056435) (lf 8560226106682844512324) (lf 2056435) (lf 2056435))) (node (node (lf 46731190542357) (lf 9371756716550672252944) (lf 46731190542357) (lf 46731190542357)) (node (lf 1466539) (lf 9396248588) (lf 1466539) (lf 1466539)) (node (lf 193522637217872) (lf 972886380290555912) (lf 193522637217872) (lf 193522637217872)) (lf 3178789)) (node (node (lf 101715094446217) (lf 6641602571436743295004) (lf 101715094446217) (lf 101715094446217)) (node (lf 117661100425350) (lf 882790749182656534) (lf 117661100425350) (lf 117661100425350)) (node (lf 7986798631) (lf 9932505108) (lf 7986798631) (lf 7986798631)) (lf 3318163))) (node (node (node (lf 11208351879) (lf 13087506460) (lf 11208351879) (lf 11208351879)) (node (lf 128104447385737) (lf 1376328) (lf 128104447385737) (lf 128104447385737)) (node (lf 102158438002440724053245970) (lf 138001057775664) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16443662549) (lf 129755660517446) (lf 16443662549) (lf 16443662549))) (node (node (lf 1171471) (lf 17046683715) (lf 1171471) (lf 1171471)) (node (lf 9002857885867424759956) (lf 139651667968076) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14564368537) (lf 1062977065811017832) (lf 14564368537) (lf 14564368537)) (lf 17249067233)) (node (node (lf 117110136316053) (lf 8264843990133075312664) (lf 117110136316053) (lf 117110136316053)) (node (lf 12953559197) (lf 138003205947404) (lf 12953559197) (lf 12953559197)) (node (lf 827459) (lf 81373255860236) (lf 827459) (lf 827459)) (lf 3211577)) (node (node (lf 1269899) (lf 9371810766343270563868) (lf 1269899) (lf 1269899)) (node (lf 12101532530700077006856) (lf 16845832248) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 197919140266056) (lf 8560181044298291658772) (lf 197919140266056) (lf 197919140266056)) (lf 3309929)))) (node (node (node (node (lf 1335431) (lf 3383707) (lf 1335431) (lf 1335431)) (node (lf 303139) (lf 6641602572536254922782) (lf 303139) (lf 303139)) (node (lf 114912724033677) (lf 16509747227) (lf 114912724033677) (lf 114912724033677)) (node (lf 1639370194458083372) (lf 972886381230080022) (lf 1639370194458083372) (lf 1639370194458083372))) (node (node (lf 6198790635083801870468) (lf 94568939323436) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 130303739076749) (lf 9371864818334892130348) (lf 130303739076749) (lf 130303739076749)) (node (lf 134704738771141) (lf 891820488761327684) (lf 134704738771141) (lf 134704738771141)) (node (lf 16577896665) (lf 135255903092846) (lf 16577896665) (lf 16577896665))) (node (node (lf 44531361882121) (lf 9371648630159615164432) (lf 44531361882121) (lf 44531361882121)) (node (lf 12953526453) (lf 698140414741495816) (lf 12953526453) (lf 12953526453)) (node (lf 15101305037) (lf 7674521149379438624776) (lf 15101305037) (lf 15101305037)) (lf 3227913)) (node (node (lf 10671562903) (lf 7527082313574408159256) (lf 10671562903) (lf 10671562903)) (node (lf 565315) (lf 891797947900542990) (lf 565315) (lf 565315)) (node (lf 7852597349) (lf 7305739392490930634764) (lf 7852597349) (lf 7852597349)) (lf 3375433))) (node (node (node (lf 4630683653) (lf 9664225296) (lf 4630683653) (lf 4630683653)) (node (lf 99517145063557) (lf 10603790366) (lf 99517145063557) (lf 99517145063557)) (node (lf 5033746447) (lf 138003206144036) (lf 5033746447) (lf 5033746447)) (node (lf 17114718443) (lf 12348489776) (lf 17114718443) (lf 17114718443))) (node (node (lf 42333143965709) (lf 12885450816) (lf 42333143965709) (lf 42333143965709)) (node (lf 130853293572238) (lf 7896161325630509187124) (lf 130853293572238) (lf 130853293572238)) (node (lf 65426780905495) (lf 936857584546742342) (lf 65426780905495) (lf 65426780905495)) (node (lf 15638143161) (lf 9076680890955053170744) (lf 15638143161) (lf 15638143161))) (node (node (lf 114358941221000) (lf 6641602564839673528336) (lf 114358941221000) (lf 114358941221000)) (node (lf 12953526425) (lf 1130531058946473992) (lf 12953526425) (lf 12953526425)) (node (lf 15101321431) (lf 936823494652854280) (lf 15101321431) (lf 15101321431)) (lf 3424537)) (node (node (lf 31337759301641) (lf 7084261378811794538524) (lf 31337759301641) (lf 31337759301641)) (node (lf 125908377247941) (lf 882790749048438804) (lf 125908377247941) (lf 125908377247941)) (node (lf 16443547813) (lf 14496677902) (lf 16443547813) (lf 16443547813)) (lf 3473749))) (node (node (node (lf 4764803079) (lf 711654507528044572) (lf 4764803079) (lf 4764803079)) (node (lf 11342766215) (lf 1144008874627416108) (lf 11342766215) (lf 11342766215)) (node (lf 53331750395977) (lf 1130512369261789222) (lf 53331750395977) (lf 53331750395977)) (node (lf 140753462165712) (lf 108864805060676) (lf 140753462165712) (lf 140753462165712))) (node (node (lf 112710479126669) (lf 14227767363) (lf 112710479126669) (lf 112710479126669)) (node (lf 64324987297813) (lf 123158187999296) (lf 64324987297813) (lf 64324987297813)) (node (lf 9076798002144061571222) (lf 1130533262801600592) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 115457138711704186634616894) (lf 1071975471724216388) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 83418980840614172431630340) (lf 918813493921644560) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 2056363) (lf 747682759690207244) (lf 2056363) (lf 2056363)) (node (lf 123709890961617) (lf 8560226073697495678984) (lf 123709890961617) (lf 123709890961617)) (lf 3326245)) (node (node (lf 828746454143238280) (lf 7895981168451274506268) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 44535120453701) (lf 1044920335768289302) (lf 44535120453701) (lf 44535120453701)) (node (lf 16577847527) (lf 114359142055956) (lf 16577847527) (lf 16577847527)) (lf 3473761))) (node (node (node (lf 13356032135) (lf 878307491057238046) (lf 13356032135) (lf 13356032135)) (node (lf 1044928033423917192) (lf 15033761888) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 16309215443) (lf 114359611818032) (lf 16309215443) (lf 16309215443)) (node (lf 16443416757) (lf 14497218640) (lf 16443416757) (lf 16443416757))) (node (node (lf 87420906365067) (lf 756688309945827344) (lf 87420906365067) (lf 87420906365067)) (node (lf 12416606375) (lf 123159664394326) (lf 12416606375) (lf 12416606375)) (node (lf 1827037) (lf 1099005862830047336) (lf 1827037) (lf 1827037)) (lf 2105537)) (node (node (lf 117110136283269) (lf 7084261376612771282968) (lf 117110136283269) (lf 117110136283269)) (node (lf 4362592287) (lf 1062934733606715404) (lf 4362592287) (lf 4362592287)) (node (lf 942115) (lf 9395634188) (lf 942115) (lf 942115)) (lf 3506491)) (node (node (lf 1279055281468424212) (lf 112160655638556) (lf 1279055281468424212) (lf 1279055281468424212)) (node (lf 1053954476615417994) (lf 16845930564) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 15638257833) (lf 107762206408726) (lf 15638257833) (lf 15638257833)) (lf 3309933)))) (node (node (node (node (lf 1597579) (lf 3539327) (lf 1597579) (lf 1597579)) (node (lf 1351843) (lf 94568603549726) (lf 1351843) (lf 1351843)) (node (lf 130305886822541) (lf 17181139072) (lf 130305886822541) (lf 130305886822541)) (node (lf 15906676941) (lf 11006246948) (lf 15906676941) (lf 15906676941))) (node (node (lf 756688309946753158) (lf 11543273516) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 1062944631225090188) (lf 139649520484396) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 121510330671253) (lf 118760410406980) (lf 121510330671253) (lf 121510330671253)) (node (lf 17249001657) (lf 140753998184566) (lf 17249001657) (lf 17249001657))) (node (node (lf 10035389090457605750796) (lf 7526983229984559317008) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 12953526441) (lf 1130493675550572552) (lf 12953526441) (lf 12953526441)) (node (lf 14832738461) (lf 101164197019656) (lf 14832738461) (lf 14832738461)) (lf 3195149)) (node (node (lf 14429659287) (lf 105563317338136) (lf 14429659287) (lf 14429659287)) (node (lf 1614019) (lf 118757658837006) (lf 1614019) (lf 1614019)) (node (lf 7315693605) (lf 972886380558991372) (lf 7315693605) (lf 7315693605)) (lf 3391821))) (node (node (node (lf 11074084997) (lf 878287699444989976) (lf 11074084997) (lf 11074084997)) (node (lf 125906229436549) (lf 116558836432926) (lf 125906229436549) (lf 125906229436549)) (node (lf 7449665551) (lf 1062939680268189732) (lf 7449665551) (lf 7449665551)) (node (lf 16040960209) (lf 1769520) (lf 16040960209) (lf 16040960209))) (node (node (lf 80999653353768227677749252) (lf 112163272884296) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 167130062790672) (lf 123157382692916) (lf 167130062790672) (lf 167130062790672)) (node (lf 119311441748167) (lf 1044943975603830854) (lf 119311441748167) (lf 119311441748167)) (node (lf 1108019664322756792) (lf 8560181064089500958776) (lf 1108019664322756792) (lf 1108019664322756792))) (node (node (lf 14161191059) (lf 7822194185559232315408) (lf 14161191059) (lf 14161191059)) (node (lf 1007677) (lf 1130534357481406472) (lf 1007677) (lf 1007677)) (node (lf 14967038111) (lf 8560117987306438590472) (lf 14967038111) (lf 14967038111)) (lf 3473693)) (node (node (lf 1261038683667218452) (lf 774711505353801756) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 1026932878448541828) (lf 936833944576983060) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 7449944167) (lf 140747018862606) (lf 7449944167) (lf 7449944167)) (lf 3424599))) (node (node (node (lf 2617434119) (lf 878307490923020316) (lf 2617434119) (lf 2617434119)) (node (lf 101716168335525) (lf 963869287578779700) (lf 101716168335525) (lf 101716168335525)) (node (lf 15101206733) (lf 1044926383417786406) (lf 15101206733) (lf 15101206733)) (node (lf 16577896691) (lf 129755526299716) (lf 16577896691) (lf 16577896691))) (node (node (lf 112711552835717) (lf 14362894422) (lf 112711552835717) (lf 112711552835717)) (node (lf 99517816152213) (lf 14227767368) (lf 99517816152213) (lf 99517816152213)) (node (lf 123709622509781) (lf 1130537660848177232) (lf 123709622509781) (lf 123709622509781)) (node (lf 1153061709118619886) (lf 9445669823322025230406) (lf 1153061709118619886) (lf 1153061709118619886))) (node (node (lf 99516339626131) (lf 116557896908816) (lf 99516339626131) (lf 99516339626131)) (node (lf 4362575925) (lf 1130504670935449612) (lf 4362575925) (lf 4362575925)) (node (lf 9445746397716005191888) (lf 1062968268442927112) (lf 9445746397716005191888) (lf 9445746397716005191888)) (lf 3260711)) (node (node (lf 972878684850667656) (lf 7527082315773431414812) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 44535120453641) (lf 11007123492) (lf 44535120453641) (lf 44535120453641)) (node (lf 16577781927) (lf 7231952420594004721684) (lf 16577781927) (lf 16577781927)) (lf 3162467))) (node (node (node (lf 9739988966106397196292) (lf 10603749406) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1417387) (lf 7527082324569524437036) (lf 1417387) (lf 1417387)) (node (lf 64327135158341) (lf 138004279394352) (lf 64327135158341) (lf 64327135158341)) (node (lf 13798732086116386390102) (lf 135253889826896) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 10671497359) (lf 7822104113566684741648) (lf 10671497359) (lf 10671497359)) (node (lf 16577355927) (lf 137998641618964) (lf 16577355927) (lf 16577355927)) (node (lf 1810587) (lf 1130537662861443182) (lf 1810587) (lf 1810587)) (lf 3187075)) (node (node (lf 7822230218758660702340) (lf 864783497632940056) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 70922862534705) (lf 1130537656284774412) (lf 70922862534705) (lf 70922862534705)) (node (lf 1990885) (lf 127552744914956) (lf 1990885) (lf 1990885)) (lf 3506497)) (node (node (lf 990878240020267148) (lf 116558702215196) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 59928820162629) (lf 13959913552) (lf 59928820162629) (lf 59928820162629)) (node (lf 1908905) (lf 127553416003606) (lf 1908905) (lf 1908905)) (lf 3195253))))))
set_option maxRecDepth 524288 in
private def p29788 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x140c647f390221fca825c0410b563eac277809ca0930a442ce840520611d663ac82bc8ecb08643b2504783a2411601e809ca04f16ac81350438dde410629c8564a04f12648134773902e1dcc1a2503f8de20e42128c21904a140f60e8803d013140ee3498308895b071404e44a9895213e4256503981f2008a81bc69309b10f061cf83c0a06b14740ff5033869e0aba3b2c251057e1d663b28758883b0d2415742e1873e107216dc2e105b60d6a818c6010c2540be2e983d2a05b11d428945898b12162c01150198732173481290190f25173e1d085a7083b011c20f83be8823107420885128997132c28942538d061642044c8110fc215e2043c21900aa173c1294001810e0004044502b872e00b41d95027873e409a814c72b0e893ede143835a8f0f3edc3c3502780960f02812c2190ba2094a7dfc219036e3efc043502380863e5a810c7e70bd5407e2a082108fe31fc43b1476d85aa1db43af501d801200642da84970781406e24c817aa0331f3c3b04fa98a061082262c5950bd9130626284c10a25136e1d08fa889b3136428084daa02f01dc7ab501588e2135a809c65f0b6a1642808c5b5092e3eaa786c39f1e191fc63bc87f10bd1362e01580271b1517362e684b70791403e7f480570fde4036042900b8f9e1c6a804c1cd00ce0272803c03b024a3f527ccc2171f311d7e10c875ea00b00240d7475f8b8a017c12943cd87420f32398c219027206d4129818d0ebe1fe4398500384e2027a17ac07107a10bc617a834705e140060cc853f09ad3ffe0b4851d094d3ff626383cc8cff15e433f87e1102220127fdcaa71ff30d7c1b08a829fef29dc3738a789feb39340dc8dd89fe71a3436f4ff1843e01141204fef86ee14a47c94fed827605e27f5c01b01963c427f4c5c30bd93f9e2dc82489fcb12442894fe3814e038a7f0c13b035d3f7e37a85669fbb1de43f8422b842e00c4149822a9fb704ec0bf4fd9866a3f5e37b83929fab029c0734fd182c23f427e9c6f90acd15a619a83928acf15a427b85669fa314741c4420383d2080a7e7c33507153f3605380e49f9707bc0f480e49f9311cc33347ff90221ffa7e3c0a702093f161cc806307913f0e160835a9f83012c0bd45db8442176c2c84fbf84a63ef63ef87129f770504260847a9f73020c3a8c7511f6f204438a48078fd61da640387689f6b17ac1288fb38fbe1f9a3b2c80f0ec93ec600a801b02093ebe1f483dd16553eb613f82ae978f32541688bc68f6b20343da4fab873e3ea602083c09f4f164436786630a253e961b1838287630e5c1d84fa38e9e1e3e407878e9f43085c1154f9f80ce0262330c6cf0cc13e761cb859907c60ec27cdc7210ea5198633085129f330b442cd803504591db61888759101e1db27cbc13b02f503b62a086e281d303a400580ec9f273e4c2a54f958a9a3e4e1c28f918fb21f6c3bf421183d608427c7c5390d9a1bcc3714183897a05f63858746814305f40068182813f0284004809e9f1b012c1de4703800e1c0c3804f8b8c0e0fda7c4c0a9081e039a1eac07507a93e1e36686830dc214043334f858a9a1b647c1c8150fa11cde406873687ab0e8426885dd07a93e062d583ba893b015c08a849d1c7538b62cd822a87a70e841e9449d822a01540278f571c59123e247849d0a253dfe2df85ee9efb0b241ad4f7b8cee1afa7bcc2c106093dde025817e9eeb3dac3b747718ff21dc21e7c3a1079d3dce1cf821f009a008a20dc5b108360eea7b8cf6f0bd92e9613f829a8e5f20443974ba3974a2e8c2894f6f9ed61fa27b6c5b9009a0efa3c5c7cf0f153dae4088750879f13241e74f698ba63d8a1e9c4c907a504f609e835a9ecf04ec3abc04905d205fa384c7090ead02b60f780ac9ecb0e841e74f6387420f427b0c5d91ebf17841584f5787423d5a7aacf3117211c463a6854d0e221f723a1cf550e853d7631382b29eb7110c7acc70d0e913d5e2f083d09de7146477947a58f4a3d5640b87d09ea705cc0b0802282db05740b680229ea309fc15942018a3a08027a7c51b09493d360b280229e971b942a64f4987420f527a3c3a10bc20f5279dc1e91e753d161b783908f131e24390c8070e413d0e40b87a48feb201c3fa4f418a2e108a79fc8110f0d3cf63e887bb902e1eea3d4c72b0fa51c3638687a88e171c2c3df4f3b8a3e0dbc1014f398f161f3c3aa4f3786da3c9a77ac51f1de91b7e36686de9e6b17b4799c78710221fa2798c1eb03de0412797c27f05613cb61b6838a865b0cb477c42b786160d3c15b4f2b81ba080a794c223044a0d6a793c27f05413c96032809b00160412791c70d0e52047a39dc77d0e57204c39d470f8efe047c387872a8427040c1094f2187460e942894f1f88d212f278ec3a10bb201d41e84f1b85823c5a78cc36313e53c5e13f837106b53c561b98f1382ce0e22788c20303fe0dcc0bf4f0f83d6065c1084f0d8b6a0f02785c74f0fbf203c3ac47818e221e0237fc6ff0fbe15e2784c13b00453c1e0f582129e0b11c42534f038ef63c0640b87429dff20743a5c7db0e95205640b88149dfb0e2c1a383049df70cac77cc36b07153bde1b8829c9deb07a40708ef386ea080a778c1e5016a07e408f873b10261c92777c5250a9908060f4816904010e260f48200870f0e2419d83869ddb07941b181f69dd7079c29483770411) (ReplayFast.packedGroup 6 0x3fa289dc37f0726299289cc07120c942062d6804d21014236240908ca26f00b440151358b721f6a899c5c50bd944c61b7838aa25f0144896c7130fbe4152895c045048944a61f485eea22316e488851278b460b5c03f875104593ece2d28fb2a24b14fc7835123826a03a218ac37f062944863de84b8a23f011c1de511d8b36438a1e1c5b9009a0f0a88dd08f010544662e183e10056445e2cd910ea22b00b4042508fa016423a889c59b0b7e3dc48714fdd9fba4166013805120b1444602683c0a21f3f7404144bf898612fc289510da0161fbc7bf510b8b324402884c4991f19441e2d283b11f420fe41448fd4a20b16ac3ed5103809a4312250c04b09411f6e02387daa2030ecc1d890ff88d243f620587af8f421eba862c263218943ee03b8f68a1e30b4c87850f980ea3da287bc3f921eb16941d850f38ba60bd2878c5a3045943be1f986089eeb3dd418850ed8b960942875c0831f7a0942874c0690139439e1ee85ea9f3f07347cf50e5880229aa79acf350761438e018828d1f41438601b82d10459437e01f826f2011437602f8250a1b7132483d50d98f6a1f1286bc2c1060d201e15e88070bdd435627b84d6a1a715ec7b150d186e23c9a867c26f007e4312866c5ad0489432e3c687090459432633b84a88ecb016c2e28764a18f3dc43e450c58b5a430e1238f1b048943062dc8246a17f061c00350bd8b72091285dc03f048142e67cc90b78b363dc285acf6b21671fa42f450b18082026a857c30d03b542b624d817ea157059c854c3730a3e0e22853c0390b3617ac3f48f3f1ed60ec47d083f90512401a831c59b0bd93ece01c83b3045a11f4831442b8b8a3eca212c42509f610aa852c5d100c6428e3ef8250a143188c32944958fd23cfc2278f9c891b125424650938b32424a84fc321071542762a5909b8eee1f4a7bbc13b1eed4266143859087f70fec3d647898b3a028c019829101821e241d850978e563bb284ac3490405424e79a90129f673ecc83850918a823c1a847c7ef0bdd058e0b18142a02700cc809508d8b420eca845c2690139422602090878b560efa842c5030ac9420e1618142a10313bc1e0507f8442008c83ec2c702853ed628f81fe8be33ed46d645ef8be215ac2f74fb5a0f63ed471244a189423c3283dc06b1ec924c62288930a0f30fd40565077986230cc2895075869e0c2a7d9cfb320dd41ce8378599006e1fa479f83b2a0e3016c82a506f8b3217aa836c5d91e91406614582cf0df9404e2008f9ca01f1b0c32f86c09f6b10c47114f2b8b620efa788c0c300453bc629d8f069c5b1be41c948178a3207fa409c501094d20462cc8fe8901f16542f446619e421982406c0651ec5200e1f0900e8ff707a478847e586d23bc23f1c5c51f691f6e1cf88028fb3014482a47cf80aa09423e6c39f20251f2e03190188b9b0e642e647c9842e38b20fbc1e503ed082e0f3820a8f07147c7954229842e08a2117c217045d08b610b822c83f307940fc41f383ca07ca0fac1e503e90ebe1cb83ae876b0e5c1da420d83ce0832104c1e70411081e0f38206849b086412643c987320f22127c219049d1b6e36386da8daf1b1c36b46d58d8e1b5236cc6c70db11d363c1874c8e831e0c3a0472d8f061cb23bcc7db0fb11c1e3bc87068e3b1de438e47058f9e1c123c9c7cf0f251c8e3e787228f431fec3d0479b8ff61e6a394c7fb0e511e6640687988eef204c3bb46fd90261bf23cfc8130f3d1eb640b87ac8eeb20443ba471f90221c7a003c80f000d15e63f285788f8f1f8c2bc44f58f9a13d23e2c7c909e91ebe3e584f48f5b1f1427a47778f8e13d2237c7af08dd1dd63d6846e868b1ddc1a246fd8eea0d12003c6fd000d1c1638280068e0f1c1c003503583d240d2835c5d90799400e0ea9002a0d3018c81242f587420bd27f3c21f1fcd3f263678fc88457167c1154fbb874a3eea7c5c3a31f153e361cf8f8c879f01d41e7441b873e106a7c0c39f1f010f4e03a83d29de707a4779414383da050a333c6cf0ccd1b7636686dc8dc31b3437046e38d9a1b8a1fbc3a307ed07f60f481fc83ff07a40ff420583d20812124c21f0491091e10f82468487087c1214245843e09121dec39f07790f0e1cf83c28c131b44304447b874a11ea120c21f048108560f58214841f07ac10743bf873e0efa1ddc39f077503b636680ec9edb0e7c7b64803882e0efa380c34f06090a960c78022853f0a7c1a482a48aef1fa43f38811101e1c0440180070aee1a02833c06b20cb17647b142e18b620b82154c2a905ed418e166817e8ec71de43b1506189f2134a7f5c3f5084d0bde17b835a9f6b08647da4f85808240222f3c5970bcd20262938f848f7f13d43df84bc8ff3147c7f547ed8cb61a0440487f90fda17a27fec5dd1ff9417e241905d8fa61ece40987b2a0b70b340ab4f4780ea3d1a330c6610a26050423d4fe580ee3d1a24fc49f1fc90ece1cb83b2a0b30424041505789ea1efe3df880d0f9141562e28250a0a701c47a450518b3216fc2f5504f822a020a826c5971fd141167998fe89fbb1c747ee85eaa05f3f7438e480b839e4112267cfbd00fd132e26784ca8e371c6c15e87cf0ed51f8603a902e891b1234289473180be1cc2399c51b094d0f462e98313874201ac1e8418d86fe0c4a002c5c70c021a04402880b10221de43f087330af2)) (q (ReplayFast.packedGroup 6 0x8c2148b6107422d9463183ff16d23bee1eb88be98c70a441d08b6503de07b41478b531ee62d845ab923f00c617446318b0f005a0f6c677cf31020e43aa443cfbd010521ce122821f0b02008a3d5c34b06aa0a8466a8b0919de13fc2888429247e226c1ff844901de189c0f681ef03d62264443821f004616044398889049214cc1f88efb088a22543d583770e9a082a443c1ed03de221c01192431111221e44392438c8609da44ec3770705226e0f681ef1136227401143ffa486100c1ff8b60a4872da42028c9a913307b40f78c63248e008c44e92431131491e44d88972487112c5ff523f86aa0aba677c34b06aa0a840f781ed073e008c2c18f7319aa144427f83bf084e221c32182771987318c9134ca78ae217a2631c1291e612c261a583550542335428881ed09fe07bc5bb8c631612008c10f85830b1630f46778ca71ec6330c1df842720d21d6c7b5911d248533be631821f187a2ddc2c5914d0e9e1f7c8348f6319852c261a58355054233546318b770c4e0e7c1d08ca7198600cc2e88063161230f414685a51f422ce6851874e9613318c1d08cc300c617441cf8ca7006616041228b0919de09bc59c811507b643aa584cc630742330c03185d1073e329c0198b0906aa078c1ec8599247e1e2c3c983b30762404c1e483fd08d214ac3bb87a7088a03bc157523f80c617443b0825099ab14440f684ff03de0884011839f07421604214923f16ee329c661803319aa30f4122826104c62ce4677811507ce491602b85c3248316648874cd5873e329c146889d0802335492092438c8633ba920c3a119860e7c65383d9113148fe27f8511073e10a41d0923d051e167c44e923f16c22d9401c924116e2170c1ec90c6a48313fc288839f08520a3c44e923f16c20ffc3218b68a47f0e7c01884050806326c91f8643194548fe14783a1073e325c2cf85c3216a1f2291ec58107420e7c91e8291113a10146178c97048a09841318b2519460f8444c523d83da07a45b08b6516a61674122825f04c2098c5ae8b0f16e200b41f380570b8617ac3f487ef1e7e402c1d9808508fa06c40dc817b169148ee1aa82b0a4730a3c5a9424383de07b47b98b610b7e08841218023074216045b2824507b210fc13085eb168e2c3c3f7802d00ae402c0419237820e3cc2121c1ef03da3dcc5b08025007e01245878b4907ce41cc2f584810fde2df480585b7246a06e45ae825f048548d60f781eb000245240838105168d48ce0c5820684870b941215231817a07e2917c255064a09ea916c6190c3e1642915c5b10b5e128a914c53f0d2606ac26b46078da2181c28952278446088415750c982ee4322912c1a30352008a911c5270d8e07943bb5221850a0aca90fc39f0746108290ec53f0356084256ac5230a4e2b5290dc197041d486629f81990429485e22187c18e1a1f0290ac53f03320842909c1a7041d4846767920f8f52152a906c4550a4a482e76792098f521532903c0f108aa481610587430a9d480e06e8204a403082c8f3c7430a953b6e27191e69d9f0da405a81f89467149c2948a329aaf3b3c6ab83db1db547fe1eb83e51a7547f612a82b4a3f7140c2138423009646a2302c60507ed47e627291a4a3ef14dc2728560a3eb11a424351f389d6159a8f8c095026d47be2db8248a3db1a2c29e86e0a3d705a481a51d386e6474a8f4c25506111bbe37791cea3cf05a425251e584aa478e38082b0a3c3146478a481b90361b5a8efc0d703fd477637a8562a3b71bcc8a851d982b211e40a151d786f614d436c51d58a72158a8e9c16703f9410637990409ebb03bc7ae51d18b66090a8e7c68d0dc147363638ae4a2a30dac8a8516b8a2a45aa8e5c255056147261b7838ea38f035c79d51c58a721bac2b146bf8b6e1afa7a6c0950672077c09681e1027601b407c8f4ca3871ba48e0c6351fe546fe04a83390bfe09f28dec3f1081546ee2788562a3731bac29c91b788ca159225ec185097946d612d83028c37188430d8590a3670de436b51b189d64692062c0d1018946be27891a4818b031401151ad85820bba8d5c503084d46a62d883c0a34f142421351a58dea462a203c3f1080d468e0b784a6a34314647798389008603240ac8022a33f16d41df519786ea465a8cec8150db1466e23a8142a333096c07e82ae8f731d043dc51978a3245828cac0d503fa0a8414d81650b66091a8c9c36d0721464623884d4a31f1bdc8c2518d866e38b28c5c4650acd462629b84e70ac5461e1f88444a30b0cdc1c9516784d6459a8c1c62301b20a821c5c3230715460629d8f0ea2ff0c8c1c7517d9dfe082a8bdc5dd079945e60a681f682eb05d41c4432f865e0e4a8bbc53709ca158a8bac6f922e545ae29b916aa2d345a4204517389d645ba8b8c0ff1de145be28a8562a2db45a40f9516b89be158a8b4c7a10e7d459e01f809ca2cb1774189516387ee144a8b0c0d504051cd63958734a2bf012c795515d862e3be28adc323072545660c2867d060d455e12a82aea2ab1464101515380ea3d928a8c321071d453e3948748a29b1694871514b838a3f827bad0f105a63dd28a4c051021e01fa8a3c1b921c21d4400050ad8276072402190ac9e1301b47845145823600028a1d0e3022a3ee23abc49b0ead450601581151f72447224ec085093a000289fc5c520c544f6041900b0fde) (ReplayFast.packedGroup 6 0x1d4c3b482bca46b44345b6924b24a62d4c015908f246a020c0d8805324a9494e92583a103da07bc10f85b31ee6008c5b0802500922d249299235028e06c492accdd1695494e38a900b1e7e1fbc846905120de2df45bd85c10b8a180c5c08b570cbe176a925c1ed03de2d9492885c300ae3dcc5b0802d2481443608d811516d12c2658c8be924962c2408a8b4c9613000c31f8be90a22141c27f850d1612494488690772226331a886c02700ae4464041910d188549465a98b652233015c88c4b09800618fc0f681ef1ee649445b08b7b16ca00b48288057161149460f781ed1ee6494c6558cc70b864942929c1ef03da3dcc2df8bf324a3009c83787ef2016493e041805717f1492e001863f249549360878115168d492e1aa8f5f1ec5492609b8f30a48f018c3f1523d898e3d2289ec05707913f7630185da99bb07b40f584c9035d33562cc859b18e201346134c6384760a6a5acc5b1164710541df458983da07bc2c44a938b0a18923c4c6490005162e639842f18ed000e0018be884870464200893c8007000c607414780a606cc03f400380063012003c0a302160302001c34b06aa0a842c5824300062c64003804117e613fc2888041085200f41488405028e101427f8511085241945478bbb07b248f45e14147a0ca2a3c0a3876b97f20f64605440394a20ffe048893d02322ffa0a3c041007e00f435681e913aa0d2c27f83510a1a0bcc2558a7f02aa2a4a003c025161e010401f803d16c22c8c5a9800716e2051c3568b6c828f2d245a98b61069613fc1a8850d16fa0bcc255876a800f16743e48f6b0fd241945b283d91fd1000e5a682430b16009408a800307fe015c00380bf17420ab462f85d104a233bc3ad83db1ed6328c115804d187102fe02b859507c244f2003c0570732045414880250146100c3c48ca3009a012c61c8bc3042e08ac3a787530eaa001c390900b017e051c03f4789822a0f6c3c444038b2a0f842e18fdc87ff00948328115052232fc1ff876705790ffe2ca851103da141c27f850d03de3cfc7b5822b20ee3dcc64b840507ce0ec2059cca318a201542e28cee8007045414882430b1600941a58355054214440f484ff06a22d6411382170b3e438c3a787552016318c923842700060e6402b914300fe0f6c1ef8c9b19ba012c1798bbf05ae273c53f80b3028e001a001c51109fe109c2cf90e30eaa402c3a987210fea1d3c10b8115052201ec012834b06aa0a84001807f07fe04c489c8cb70806185a1ffc02503d224f4484882908060ffc059804b000e051c5df400380060144060840319a9491e321824298c7167c87187530e420454148802518c6030400191430c860454148807b06960d54150851109fe109c49e813122721ab491cccbb07be3332631cc6308060fe47c084970c86333266acb9b227232da5acc2430522162c1a58355054207b40f78b5919aa48e47b9923d89fe14442148c63152948e6148807b06960d5415084ff0a1a09cc357923907f2101461786b70096129c7c052398c86144427f8427152948de3c3808299ab0a44121834b06aa0a8428884ff19aa190c2138e250806294266ac29104860d2c1aa82a10a2207b427f81ef1ee610a45288c638c860ffa5acc115052201ec121834b06aa0a845ac82ad124a190c0984b598486098c1568243022a0a4403d864316b11e26202878896b30d2c1aa82a10a2213fc21381311c4a100c49e476b89020b5c540424386aa0acc2c5834b054207bc0f582430ed600945ac8c63161e010401f8b6116462d4c2ce82bd1f4232067b5876698c70a4415e87670fe63dac824822b18c601340208b1c98c72c9401f8c2e96b3144427f8b7b167a0a4402084291956101452880911279090e1aa82b10566162c012824316462d642cf8fa10ea61da415e8355246e0aca121c35505620acc2c5834b054214440f684ff03de07ac7b9842904861dae0838104848701240f781ed1ee600946318cd50486320414882bd0ece1dac3f9900b209201fc5db81b3037240be5e782f9191132065b083db1901090e0f781ed1ee6020c38a87171e7e1da415e829116c22d242ce908d16da2df412186ad16e133565bd8cab05221014528826319e60f9c4034c6383de07b47b980571902318c5bb8cc699032ddc5b24c6385220af43b387f32092325c5bbc5e105e92d6601285110a0e13fc2868b2316a6310c08a8b59057a1d9c3b587f320164124617804b175e313c03f805716ed313e0dc81b318560be45e54c3d8a5248025bbc2f520ed2d662de85e10baa30c461c80570b2a0f848874b09a05e020a44dc10b0579162e607834b06aa0a8427f851103de07b444d8f730852087c0118b09044e162c91e82b09137162c1a58355054207b40f7889b16460ac411088a100452c8e591923916ed2c8e14682911879226e2c5834b06aa0a8428881ed09fe07bc6408b59113610a41cf80230f570884158458b86960d54150851103da13fc0f787ab19022d645848c27113610a41cf80230442162c6278f63045631cc852874e9137309c14981ed03de226c2028c71073e008c2c183be96132d64640834b06aa0a8428881ed09fe07bc10f8f7310e6008c2148c710742101463988bf07b20f6c63e826f164521ce0f681ef10e51eae584834b06aa0a8466a851103da13fc0f787ab051e0a445a9821f1ee6))) (q (q (ReplayFast.packedGroup 6 0x2dc45bd8b6116ba00e42cd83e320a21fa479f8f6b076608b47cc847d059a2d2401e818082972fa405988970442226440683af04c221cc7ab814b193e24ea0a5c51117d202cc44b84ff04422264211880d075e0d2c1aa8261053621cc7ab814a90e72da464d8cd919a238948a685bf0b3242d21d7cbff0166225c11081ed03de0ebc01f802307422f521d7cbe90166225c4068873044222641aa834b05363d5c28884ff0846052e0a583af08022a3c1eb83e3197d0ebe1d78c9690e70a244398ccd17d921ce01f8872999b088444c8b43199a0f8c5b8828d187133361108899168607b40f78ccd12760e840118025007a33841468c39188616fc8494ce183d22d4c5b88b7b169216942df907320a21fa47b5822d02aa2712666c3c50296327e146842f18852fb65b4828d1c492d0e5a18b60901b0d5444b85d501660acc4068bd597fe2fe45e1c42f18252ca60a78baa963b307c1bf8bec912f48ec91f889722722fe249dc5110a0e13fc2868b65051a41da44cc1ed03de0e7c02080228b1316247b1489791320d2c1aa8b1d05362ffc0598be90006144427f8bd524762ca45e18423112e0f741eb8ca2912f04640f48897121e02448728bf2921f255c48780bd12753206483892d017a249244bc1ed03de225c0114bc383da07bc02080231786225e44b828d17bd2f0e1a5835107ba46a461c8ce3092e12641468cf717860bcc16b889297ab0f145ab8b53168e2dc431d814a968f174403183dd166a44fa44ccbff00060e7c44c8b6116ae0f5c03185d1085e2dec31d8b7120de2cd685187e6913348fc1a58355163a0a6c28884ff073e108c0088bff01662fa444c8b3516870a346174b1d97fe07bc0f68f730a2213fc211821f016600fc0118b1d169a07bc0f6821f007e008c7b98bf3166b100477d4b1d87422fe24f8c63d057a0afc6708289051a0dfc7128c91007e09ac43940b3963a02cc1aa92490565052e4f88b6481672fa400180b3163a2d1c31d814a93e310bc5bd48bd885e2d0a3c3ccab172a0ab4628471b8c7648ea1d7c42f1955052e28881ed03d213fc0f78b71166a334465f8027221a0f7c1cc80570e361e1c1468c39043e3dcc2118ca313e222f445f80b1004601245e1814b0e2a020a0a5cf3f0e06052c1d7478796e22cd46688cbf221a1c6c02b83df004e14440f681e909fe07bc5ea8c39043e3dcc2118ca313e22a3c45f8023009208ec5e18aab029a05540408787075d2f5638d805707be009c2178083228633cc38a856b0e3e001c5d08cef055a317a38dc05707be009c0f681ef0802328c7b98c39051a1c6c0414b4781663da46054b438c762dea596c0831f7a43b2594c63b0005133e02a84cf21d92c9666c83e519552c76059878918152c5e6338c55087e2e3a589c027005a2d82587cbf307b62fe2584cf9b018115de65d83db193d02ce00185770c7e02ca414d06510520f9c1f08b0890532ca41ec8b248167000c2bb860301662fa41aa81ed069607bc59885b11ee60a6c4148b0f163a2cb41468031223a0f743a98b290e4244e4589800707f21892414c34b06aa07bc0f680b316623dcc14d857717d207ac1f483e1221a33345b48d8b1c4a32dc10b828d223a44e4836874f0eaa04c45cd84c9201620a448d80a300a22f5485f91488aef02cc0f681ef0aee2c5c7b98b3196620f9c1f48c9a96632cb41f18b24962f15dc0598be9162e2c3c58e8b2d051a447408c924a962f0fa48868b6924a638922bbc0b317d2000c2bb8b1707ce0f845988b6d16a62d845b2802b0b6210548af83bb1a022d2424b924d168e2df40289127036206cc92a4b3196622c5259ec28d223a320444d4b3186aa3d7a58ac5110a0e13fc2869077162a331a58bc57717d22c3c59e8b1d162b16fc2cd90b5223915de05981ed03de3dcc8a08b0f167a2c942df83d916522cc46808b1303de07b410f83a10046012458a80a31ee62c940198599072e3ff41e78f6516862c5c2578059027215dc2f4514183de07b47b9835507ce0f8464b8f5f856634061aa8f5f05e933a621f8b94973f01440298b9f07a62e12584d065192d2b6e24b83ba81672fa458c80031612443491a802715b602cc67485c300ae4464712842f0862310c5c58cef055a308a674c5110a0e13fc28690772282444c02a8051198e30d662a82ad172d2f2e64b9119185d02ce013910d0bca14440f684ff03de3dcc2118bcb192e326c217843119562e5415680b29797009c5e59245196d2f2e10f802703da07a40f790130802424c3c688bf14d627c42e1871d004608dc24e8049155605345dd4adb9632000c5f48b09246a009c28881ed03d213fc28681ef07422f2c6668ce9186a087c7b98023193e108c0249013080212945e0878d13e22b6c0a7871d093933a68a0911300aa01446748c5d055a2e7a5e5c00317d22c645849235221a494c5ef8b0900062fa458c923524ae443492983a103da07bc10f8f73004601246808cab176e2f2c7bf458d8b1a18925e5c0270fd21fbc79f900b093a051c0d88cdd179534061d080271a021fa43f78f3f20164964809849d028e06c466e8bd49a03414483785bd0b8248f46805257a21a423c92b525983da07bc10f8f73004601245df9013176d2f2e0f681ef17962f547b99013179d495e013849d20b2020c0d8805500a633745e682ad1709494e146911d2497) (ReplayFast.packedGroup 6 0x3f2c0748025008e01141448c2f0b36431a57ec5c300ae02bc0f181eb005a41442cc87e90fce3cfc3c783b107920fe421d84351f96442c0048fc715f924ee60781e9198e32dc20c8b49127603a40128045192e0a2461890511ede1f222f3c01703d248ec1108b571616331c2df85e720a216643f487ef1e7e402c1d98083000211f402981b117a60be464681b920462eea2f3cc0f03da07bc64b839f008e008c2f3804f222d2c2e0578c0f03c607a40f780570b86020c38a871320163cfc7b5878f0fde0f245c08b0b17ae2e2c6558b4b083e1f245f6c28901d52e2e29585c30b32439c5c583b097af2c2c29585c3015e078c02380451956310c2cc90f521ce2e2e1f891009703303c21f842f20a244645c08047008a2f2a5c0cb5d03d207bc59680e501d6049c5bec2971c492d7620c841f19352d5e1108c0f03da07a40f78025005a00ac5a585e7087e2cb40378023073e2f2c14b80eb083210bc64d45e78a2207a428384ff0a1a07bc83b85e7192d2d2e0f481ef1956179c6214b2d83d207bc5ca85e717151f2e01287ca94d7049c79847cb805a00ac6388c270bcf107c168c29701d5005e6078003016600240278bed18fa01bc00b82d10bce2d5c62a8c67004e10bc0418c5920161fbc5ac8b4c8bcf000c63e806f002e303c5f682d10bce01b402780b30b8a1f2c0138b6516962e049238fbf0b2e2d7434c8b7c8f97000c02780b30f0f44b404145e78006013c0598b7118be33cc0138b2c85a3000c004878705a230e465f42d187c2327a00bcc0f0c06000c63e806d00de2fb40278009016618fc3e58017198631340598003009e2fb463e806f00da330c1688b7116ae2e042e190550cbe1f7c5be87e70bcd0b46001804f0166009c04187130fbe000c63e806f009e302c82a8be4802f000c63e806f17da005c00c80b300f6303c0f4922d0b2216cc310878704ee0b444e28a4f017a29aa3e5cc0f0c7e175c3e58cbf16ca31545e98cb7004e0fa4443875e8f97303c5c08027199a30e462f8bd70f9633e2666c3e122352e065b88b4b16ae2e041f087ca998732fc5b28cb7004e0fa488d4ca384ae24aa64fc3e9196e0f9c5df8c96992316641d84c7d80060d5458ac25b055d1e1e00180090f0e2c54626c3e1187330e41ef8cd0962b32fc5b283e9196e18fc58a4c3987c20f6c5ac8ca2985718fc6074b4d98be319c8288c5095b72e6c62c8adb20b22d325f6c00300e20d5403b82ae977f10547b64ba18c7e31da2c1c0450b050ebe02583ae96f7067c0ed4b53838a025a2c1c5b3052e0912201c4030b0610fc66c4b4988323f2a5a1cf31024a000a598c0090076000a1ffc1ed03de0ffa591c6b705dd2c760db914915b73ef412649f18b6a2b6a49dc047082e3f2a487c12b0076026a44bc1ed03de088403b8022912b169401c8fb91f4121ce1f485c5222d20c629a820a90232cc49208c9a901b33648768c588f133c0c1c1478798fa0f8463947598806160e2198431198d100e288850709fe14345cd8ba3085e2e5a1d7c1ed03d2406a168d25116e1052e3ac90ec8167000c5f48b4d021604545c38065163100ce01c85a508064532001c03300060d5405983af007e18fc0c0814b17d20acc1588d0104d20b446058b4d17be444c60943ff8b02160c01143af800600cc3248b4d03de07b41ff80230742000c05980330302052c5f4834b075e18fc325923b04ca09841c68787168624ec1468c39185631341ec837f11551e1e58e88948ed7310c21f8b8a875f000c05980330302052c1aa834b053609841aa83ae87ff000c019835504420ebe31f82b0830316c40208b22829700cc0598cc306960d5405983af007e0a6c0c0814b17d20ffc5a68bf3051a44743a98769149e1dac8328d0111362e1a1ffc03f17bd0ebe0f681ef00460e840a5888b05a31dac5f941819816052e3c480338006052c01981810c7633420c0c0b3112e088444c8033193607b40f7818105a200fc01183a1196e0f6444542d180662da45f4889702960ab45cd810b0166000c712911d0ea61da44f841818166225c11088990066326c2cc8b690a2213fc2118be906aa07b41a581ef04ca098414d8bed1c4a438c7b587e90302008c1d08cb704870f6440841819c4a32441a581e906a200f40488bbf05d60ffc16889cf016e24da019c51109fe02cc44b82211132108c5f4835503da0d2c0f4835103de2d3408c818104d20994130829b00660e84011803d0122024c175890f04860f8c5a18bb7121223e40a689368487328c61c828d048500ce1d78ca3187232fc2008033051a16947d083d708073ce41d843af8a22141c27f850d0f0e0ebc80990930f1a170c384911d20ed0ebe64b8c2f0b8642dc88e41818166225c11088990302100c1d7878787ba0f8c64b43af8806225c0a586270166088444c824b075e325c2188786875f07bc0f6889704420ebc0118be902960ab45a681190a2213fc0598899084610040998830875f100c5f48181112e02cc110889902960ab45a68355069600fc14d83af20261e34384911d171610c46184403a0ca052a1d7c03f1686293a0c0c003112e144427f80b304422264211814b0c760ab45f48b4d06aa07b41a581ef194610040c083a1004600fc14d8c39051a100a0c0cba1086232fa0a5c0b3112e088444c8be903da07a440683af04ca0984439814b16a6)) (q (ReplayFast.packedGroup 6 0x23ca012c0091ed2005e03d8c0f06aa005c01282e118160f841f483e716ba325c288800910523d7a288c3a1181e07a40f7889701d6314414482970b8a30bc3e7802b1e161f22171c21f008a008a012cc0b002e01ec60781e903de162c1d085e70a220094016802b0052225c5ae82e301d621cc5be45118bce162c00b8c0f0cbe1f64288893b181e0e8444b80470c7e326a288c0170b16179c32f87d90742144444b8047008601146388807020e043c7988b948a23005c2c585e70cbe1f6460781ed03de14447b988731c4a31642cd87088a233144288805518e22e5408787ca90e716c43ed47d9981e2d74004804f00ee01c47e587d9020e2d640418c51225e2e5232fc5e70b16005c60783a70cbe21cc004804f00e21f6431f8b49020e1f2e3e580828fb331dc3ec8c5890e7197c2f38c0f10e624ee31f8c5900aa24ec2e28c2b19de1f665cd810f110e1f6249dcba1181d21ce32f923a9023043c04147cb8e26402c3ef87ef20aa2d32384c0550fc5144603d80ef1e62144408381270b7e316402a88108cbf179c2c583a1002e01dc44b80430e12041c5f4810f0cbe3cc45c1465f8f96041c1d08897008a178403b8599021e144432f85bf0fd21fbc8398f6b201621cc0428f31173d1f2e03b90648f0f043c5cd47098b160e8444b8017008601142cc893b0bce01ec60781e90e121c5479f8f6b16161e1c1568c2b1c4a1f2414491228f0f01dc1aa82b301de197a384c3a1112e010c02285991276178403b808300a22e7c156865fa0a21446288850709fe14345d18a6b19b1179e2c580170bce1c240048047008601143c387cb0cbe0ab440385990bde24ee00487e90fde3cfc7b5900b0766020c0008053036221cc5d48cdd178121ce4398c4e900f30bc5db859b195616fc2f587e90fde3dac8058f99028e40ba32fc009008e1f2c02280430742303c4038c2f176e2e542cd805101061c548058f6b0fde08b42f582d70b8216fc6578cb30cbe32aa403c0090f9601140218449074201ec60781e912763e741fc813501d20a2457e871520163dac3f787c920a241bc5d785c1211a201a57ec08300a22e1a49dc78d1e7e1c743f4808320de014402985c1170a0c045d3487382a208b2403cc431896311c32fc6030cbe16bc2ed47cb83d6041c08d81111f8e2e423c3c70900121e1c083811b02223d523c3c7090012179c2c587870106000402a805303622f3466e8c5c8f0f005c38480450086011c00785e70b16402c3f787870f96015443947cba0161fbc38a8f3f0742303c6288b4d1766180c2ec908d20de31ac2e085af18da197c2c84787985e308c2cc91328e13179c2c583a1002e303c0f681ef112e1c241fc841f100e1e1c3e580830e2a1c4c79f87df1f3a30bc628821f0fb2008c0388b2c8f9707b40f7804f00aa008c10f8c228f0f005c2f38709100e162c1d088970f961e1a403cc0f03d207bc083811b01c624ec79c8afc8f97303c20f83f90e2a402c79f87ef1f3a44fc62847098b160e8444b85e7002e07a40f780eb1f960a2408387090f921d54805878781061d4602a8be48e133f2c0838c0f03de07a407582970742225c61180550f0d179e2c583a1002e01ec60781e903de0094016802b00521f2c44b811b05c6107c0758289100d0b8e6178bb70b66160c14b824905c609ea2c5c017181e162c2f38709004a00b401587510f23107c5f9475183d207bc075829705c230ba384cc0f03d207bc3c88b030ea2041c0728b4901c62c2c14482970f1a1c24712475196061e44607875100ae020c38a8f3f160a2c2e1fc8c9116b92c1602b80830e2a3dac60781e903de03ac14482970f9218fc7124751981e07a40f78cb708322d2409380eb172e0a2414b80511862020c3a887c896071e4408d8b030e2a493a581c11b015e303c28881e90a0e13fc28681ef1e7e3dac5828bf31f3a0fe40758289052e1f245819076960b0b846074791981e00240238043008a2c2c58283f901a61e4479f8c91192e2d746178b4b82364462585c0450086002414480d10f223dac3e48bde8f232c2c0f681eb0e2a1e440418085021e06c45fc85c3079212bc79881af170606cc5c24b0b80ae01540288c34960b01140218047015e07a40748107160a1c54041805700aa014c64b8bbb186231545e98599228e0be46464b0597963cfc2cc8b03177630c48a3908d191a33243588cba960716641cb81e300ae170c041871320161e3c3f783c917161b243658b03042e1bfa2f3cc0f03d207bc63980570bce1f2c041871520163cfc7b587ef12762bf40758cd51fd12bf61fc8419083e31dc7ce8c709277303c14482970f92309a3e5c1e903de1f2a2f3c057181e07a40f781070bce009401680e5083e31c22f3c107181e07a40f785e701ca2d2407183f9083e31dc144829718e23e74613878d0e131c243e445e7820e170c58280af03c607a4023804519aa31c461385e701d20a243e4874f0eaa1e3c3c583c907620fc4295844f2215179e0238c710b86303c20c8c77092a41ba2c5c017181e179c083893b18e6321402b858b004a2bf22c5cc851692162a57ec5c3160a02bc60781e303d2011c0228c71184e10bc63b841901d20a243e4874f0eaa1e3c3c583c9087610d4885493b820e303c288850709fe1434087811b12762bf45d18cd9169200247984afd8b86303c0f48afd16ba) (ReplayFast.packedGroup 6 0x35da65dc23705d532de05781f8976f0d8c38d481f976e207a659c5ff0cad31560788c54995f1dec655cf011795328e1bb8bca993f2c4c77f820899372c4c8ac8208992f13e42848428991b1cac15c8c84991317fc3284c858efa0e12112c22517c931f631a80ec98ef0dc48e98f130192036c27b84fd042631340114c73a3ae3d744184c71830a0c1a636c4f723550a0e368828306b508f61b8823d0cea0bb2152c195054931ae032809a98cf0f1c7344c5f8dd23fca62ecf230e91316622983c708853156229880c98a317fc1188274989f138c2388ffe989b07b41618f16981f040c6074c4b82e2480a623c27500d209f2621c23b1f9930e62a08f0e986b057c0b8802298631cec1c24c2f9e06082a615c4690f0d309e912821098470d3c1a4835517ad304e1a7834905d9303e08080229817056c01142c5858a199a5f6c2ed05de01241224be9858a19c47c34be58586008a5efc15f00452f561c48bd504052f5e794909906b52f5602180e697a7045c6bb4bcf858a0d6a5e6c7f50ea50b661b882d8979703c4299820a85b30a7416c835a962f147458b4bc3889e46f25e0c0b9023d2eee14190ee976f1e041c146378c6e43ba5d9c6350ca12ebe3a6878682eb0dcc0ba44a982de12a25d4cb9105612e9e13f8ef6974716445d0825d06092e8634386910b212e7e5c8865097370dcc1c44b9786e208f45cac27f05392e4631786330b212e3e01a912690131b1c4044b1d80aa2c725c5c525240d2e1e2e190e688570f8c2154b8580aa3efa3fcc00b0ff108b62d1822c970711c476d4b81889a46f25bec52f2465051e014814696d30d9c8bc449d804e12725b2c05b04a11dd61ce877488df0e74237476d836a1db25aec36924612c4e29a8b1296b300e487a4b5780ea33725a6c03721192d26033914a96870dd48b041758a3a05d22e6c0610b991e0e0f48782842707ac10945e78b66179a598c04d21792cb60268fe68c7318e412c8f2e964b14ec2768562962f0e2410180a71ea52c4e1bd86d6961709541814b078d0e1a449164b058a2e117c2af438186c20ae41c04b038dce149c2a54afd86ea468256dc25704ea09cc31d8065056929ae45e85910d9e0b1478b493b81aa474a45ec2590c663cba44bc7d10a95225606b91ea910f1a3418348738a46152a414c6350dd203b20c1c18304112036105914f0241201e297818b04111f6629d86fb0ac91f3e2a587cb9f061b5a3c8c5410dc11e1e1f884f48ed719dc8d14759832e0c0a3a8c51f04051c6e05b81f88e2718d436f46cb89621dda129c68904a51b262a080ed0dc218c4129465f846209f22f3c045052e09222e7c5af1fb9162636486cb0dfd15de2958469242e12ea2b5c05520a9143679f8f6b1f6510ee03482692095100e01c85a507650b8e0f681ef05c508b616b822c85a3169401c8402802f0b4400b806b166216220f1c0990136075413a4017802e2c640f1843b17f22ffc2188b43170d10ee1aa802483c72cc4607835503c600940014403a11a0b5c86542d1802e2c620f1c12b169102ce01c85a51f4100960328069055d005e60783510a1a005c01280b303c60b4420182210baa19242f3839f1e5646a491684970d42199a201cc0f0e36005a168c57716b248e20f1c02506aa0e8444b81e305a2000a0f1c01721e6303c00b863b0166303c1708829164a2ffc1f28433172902ce60780170c92078c5fc80b317d2009400b8c0f0742225c2e7865f08063cc4083875117e60e8444b81ef03da008c10f843b03d200b404187150e2e3cfc3b48cef0ad60ec41fc80eb05120af221dc43b18a1100e1d08025112e100c02a8051171d100e1d08025112e2fa40f781ed0cbe008c10f80b3002e303c2e7863b080510ee0f481ef184610ec3e788948cbf02cc00b8c0f0b9e0e84012889717d207a40f7804f00ea01c43c3863b0806160c14b826d01d60fe432f802d01061c543898f3f0fbe0ec4406856b04a22e3c2198c668cbf2f3c6288cab1912172c7df44038f0e197c2018c9b101a00b4443465f83d207bc6218cab0056225404182890e2a03ac79f90f6880707a40f78403051203ac1fc843b21da1d848058083086600b45ca443b98463144015923721e9100e0a58c23112a3142059c02503c6000c059804f003232dc44b807115b502ce0018019004a0d54059889705a301c415740b38006013c05981e3002e303c5b2802701061c4c3ef863b009e331c8768c5500de1d620f1c025002e303c0f1802705a2100c45e8b688807078c0158bdf181e00940f1802d03d207bc14b879101d50b46015802d03d207bc5ac8b13185e106416841e380ae009460781e903de1f6432f81e316b210645a4812701d6041c14482970ed622543e541e38cbe1f641e28025002e48ec2018c0f100e088405781ed03de07ac0378fc70046041c1cf8bc300ae020c389878f0e2a3cfc0f18cd9160e326c71285c921ea16941e483f108764402403c2630b051e1e08d87868fb3015c05980830e261f7c001801700f6303c31d88290fb202cc00181311946201a414cc0f0c92005a403c3c5204a2c5a3ecc06f182643b45f247cf87f22fb23e5cce919551c262c581b9201a1d52012cc0f002e009432f864917a9197e00b863b181d179e2f383db07ca32da2f3cc9707be326a2c5c5a521c1144628888fb029e242a288c15502a2)))) (q (q (q (ReplayFast.packedGroup 6 0xe1a93fc01b001a039a6bec4051af949f609f817a98870dc414e8c43054149ee1bc880882c711d40b14f2980fa07025e6cc35071118465e686109dc30d8c0fc4ed59e523b541ed8ee0a4f30f646a74f2987c20f9c7634a0d941a3ca448c52779eda0eec7c685b505e116a62d485ad05d9497e92f83bca4eb16ac1e047cf8a4e1f3a92fc37302e2011c0fe4bd3a4be2f4a2c6c57f0b1908961b9822505de0bb410f8c34a4e7147c2105269843e49a2388c0b71369081e2948711040d49c650c8b5d136d0b0e069802282c70b0c0b14a938af62a4a8f3c52923ce081a937c34f06923be2936d09301c949ae6d7810f02263492718c67905d910ae73b8e311d0636dc2158e5aa4d3088413952678e562d72007c00f01d5302e2d883ba822f00f4605809c8213045c9338d7d02123492933c10d02223412932c06b007e026a846c7430411045e6da8d65022e341a6d7cdaf211a38f2931c52923ce0822930c0b9016a26e292fd25f1afa0454692525f8232046c6824bd39c7a2f4c68e4f5780da01bc7ab4f29857228225f2c37303d23ca45f2835aa4bb01ac09a525b8ef215323a8c0d70ea1496629483772409495e053803b01cd480629483772401495629184b898e72054780827f18e52d0e28e8b42a13319bc84c51d1812a04d2524c37906ee292217fc1eb05fe08527f8cb3123a23fc421252518336096c184524f82d208125c1c51d17051c260168708a49b14741014701864e09543809156a49701b40d752498b6609226e1c3c71b850bfe17f835a998f0cc46634cf7846633da922c0db02ca07f2920c00b0012041291fc33903bd16be2d7867aa473147c0b29238a1ef064487b523d833a01940ef4c278a7e309a91dc03b03ad27f60a689fc9eb33d6489f50158a7e40520ddc1bb041148e606e81fea4070b1c9015237832e076a91ac68508ee134a919c6850d1e186a918cba91dfd485e270867a9f4f17747d3520788b2048a901c327161547be005801b02fd327e12a837b0a6a2c2c64f83049987330c5e5475984aa0c943ac51e3846a0a7a8dec23504e93c4e2fd8f12a3570ce48d1c5ff04f544b6345912ca3431ce478090e6a2fb1b948c9517986f632ba8b0c2c90609457e12a8cf8a2b3095479747ab86f21eaa165c6cf05960d6a8a7cf01102a31ca8a6c6270da930c61b18c3093fb05444fe4fbf861e3efc5b4514b8466024c13e4fb99f72184a8a3c21f044209d28a0c4e90d261b0289fc3f1089e1112899c23301be0a7a897c03b01c93f3e1b68fcea25b138480a512b831606fa387c70f070d449e27781dca2470c9c182511782aa35ba87ac27521ea09ea5bec0f116f944362e98590a2170d1c183438d86f614d412a831f221644343a586e5103a0e341a38349060a334415851138dca15a2886c255063e442c3a5881d1626475c33e862723c5442e18f837b0a6a185410480ef030a44068ab834f1615362e6c586c0a1ef0b1c5854efd84aa3bf287ac03f23dd439e1bd8bcaa1cb0a7402290e18b5a091a7e4c2c90cde3f22865cf01102a326c1a78c72a17f19cc36150bd86ce05540fb4c7386f631ca85bc04d2181025e0068015012d42663398590a127011402182eaa11b044468e5077801205ea817cf97205d3f1e177804905d9338e15982b100de3f1a5d4c0130012039a071c01f0022038a418c53506f6082230ac37b10610cae30a832a8a13146c21485090955239e1e38e6a86570b041958ad719c62a7415c88eb11ce29dc12a83050d221a1c2ff8beb04ea08e46118ba89df340bc01f82ea86573be41958a76a0e70a140659078a0df189c07782b4a0b3069c8da505582e208fe11f82f0903f01cc15a47ab903e1b62111c2230f55414612d91b500da0ad2825d1d706f614d48be502f85d640341225025858219d43388ba29f6f1b447db5023834e06840114fe78a363f9a7aacf550e712f3e3678bcea037010c02282f09897147c1b98c4a99770dcc0b88cba97bf0d841c247f98e8e1cdc0df478382ea0dcc0f4851f21561e0c3fc8bdf1735404e806912b05d5326e29a837b1e02205464d500d85d616dc1774ffd8b8a17a25e0c44f17813fce17685b317d906ee3a3873703753f9e2708f049f9b146c2104fcb8bfe196230cc62d0c31311e0648c4700453efe39d8382830711a429781828e6b1cd40e14fb98fea1faa7d9c3631f3b053c0fb4f9b833646d27c3c04705353e0e1b8823b19ed3dce008802102f5327e33e8185193d3dbe05b81f49ebf140c06480ac858b11dc34286710589136627484d89ebb0f646a64cf986f633e27abc2c106053d56298919c9e730dc40b880db03f93cc604b8f23007a07f2791c03b012d3c4e2fa85909dff00ec04c4efb828a0baa16fc2df06b53b6e01d829a9b1719f436d4cf984fe0abc79780ef0c4e33e44184d0184ba0ac267cceff23ad2e5e3108b9699ef036c14d4cf3830a0852677c69303560c1a674c18504210486229812099c7185c53b4cdd858208f478d86cf19b9185e13f837104620c6412a829d1e5e18ec13a4615866229da2b6c6170ada1852670c627214133761608f1b0da22e8a66cc4e90332076a30cc61921dd335633b816f05e1334633e86270db53336118829e999303bc3f24cc78cea08e417846c98c460a7a076c0ed0c5a1b22618cc310e35330e814871a897b19f425e4cbf816a) (ReplayFast.packedGroup 6 0x19a436287c50f5a1ddc385879d0fa21e9c78f840b0a9244fc33e865b0c021aec37f86f511c90b962cb83e12089009e5f3824d1636323c66587df0fce009c1f08c9c804f332c3ef87e70eb63cfc6478c57004e1afc17283a7199e2e641f48f7e8d7f2dfc172c6bf0d9e0b942db867b08fa3284643c59907ce40aa5bfcffd0b2a2efc673402799961f7c3f387612016323c2e28c570d62336c2f480550b2a165c66f8c8719fa0fa401382e116fd336e62b86b119961f7c3f38c8f0d7f171435f4b9da0e243b466d8cb922722e7266fc5950b2e33f45df8cde999715ac6474c9d8bde323a64cc35722720aba647cc5704da303263fc2890fd616e402a8c7f0bb233d46478b730fb6334c08d814a991f1fac2ec8cf50512015463f8c75822a052a632c6d10d9e0e848864c5b8da2143c1ac850509fa32d464c83a11f4d021e3f8808698af09348d14bd998b6314c5df8c64973332f46508ceb0bb21faa5bac3e722292dc61f083e719312dbe2cc91368d7f0aec2f4424d849a09ac130843d86a60c0a126cb6f04c209ac126843d0d7d2db61ec8bfc887b0d4c21e8304951f2a3c1ee83e319312a3e65c83d9193910f621e8c088baf32f41ec8ca0887b00fc1ab8f9f087a323c63a8c57151e175c1584a8f820e1fac64c869d07c6332c65c837f02521d945cc443d887a0f641ee86910fd6314c34b90690fe216542cb82bb19be060467e46bf84de3032126c26f16da1afc1268cc08d7f2db41378a8f0fbe09848348c60849b09bc1308b6d151e1f7c630824d17b20d5c15883d50d7d093602f824c96db09ac130835316da0c0a2eec5dd05e92db61308b6d16de10f25b6ca8f16da428c1308be696df0d4c130826b07aa0c125b6cb6d07aa09845fe806317cd1afe13590db074209bc36886cf043e176435f859096db09841358b6186a60c12547c26f0fce17bc60647eb8da21b3c10f839f0b72164221ec5c30b8a315a1d9ccc1194a0f6c59b42bb8b32165c65842178ba22d9478580b280bb190c02e846508be2dba02ecb6108ca117c0748d0508ca117c0748d770c8618fc3229067042e0174032843d05760ecc6d08d951b3a166492343b38b2a03a415d83b31aea03a42e285eb0fce42946cf43b38b2a03a415d84490766491c6bd43b380ca03a41d98d87007e13c404c42bb80ca10f415d87eb1b220f646c747eb9af617142ca87f120d116261478fa0887b3db402083bf077a42c45b680990b6a145413a81cf2546129a15dcda107b236745b68da880bb085c833846508be03a46bb863f00ba10f43f58041077e0aec2c98da11b2a170c2c447eb9af60f646bc42bb8b2a419c15d8d910b8a162215dc5c307b235e415d8d930b131fc4838443d9ad20f646b38d6b0577010427583bc80bb119422f80e9089201742cd83b30b8a0aec2f58d6d0fd20a3c7b587ea8767166c6ca8d91051e170c7b887ea80bb117c02e8d951ada363415d8f6d0b32367202ec59500ba36446b482bb80b61f8a02ecd650b2a01743f18d74842f419c232845f01d235dc321863f0c8a0ab46bf8d9b057635cc2e1839901d2112410b859b0bd61fa43f38f3f1ed61e3c2c487eb051e2dd46b6805d079210dc21e8a8f00720ecc87f8b58951f2dc46d447eb951e274c1148fa101660fc41b3803522da102215dcd7f1b4636846c4828f0bde293c3f582650ed2365c1bf82ba9b3701a46bd83d916e2366c02083bf216216d413286c29aff01a401f826101352dc65b880411af12dc6034809909da0ef46bc4b6d8082026427683bc96c3119422f80e91aee4b0c232845f01d2190c31f8b6100ae2db45b88d811aea16543f14b7188be11943218b6f81d235fa5b6c3e11afd2d86232845f01d2190c9628d7b0bb241941e6801300123e2c5b08b7316e2369c2ab84be96c30f9c5b6855709be0ef45b18b61097d2db629b8d9b16de2db41de83bf093e4b1e2da8f04a58b119422f80e912b2043c6bd91391ac94b0e232845f01d2405c6bd845f08ca03a46bb845f08ca190c0748d7f2586043c1568d64a5870f844ac51b38dce46ca960c36f03f94afe1bb85291f294af6078845524b1168e29d8210845f00d42d1822e895b019c01e84ac8ebb0d44181472196ca001c390875ca57743cc95cd01705694ade06b8424a56b1a8434d8e8aa09f019404c4027804e413a959c02b01054ac602a80829f8b17447e2525ba4b646ca957cfe506051f2e29387caa55b146c25152ab924a01f44bd5077802a41da952c51525494aa60fa92a78f521522952c4a3254714042b152a1a0ba1522782c51509be3c127e9c4f11fa54a7e2e983cca53b0d9c0fb420d86f6083277ec31f1df931461988c50a52f0d8c94b50f7864a43da31bc2870c6d2c9628a8b24845b00d4116434b86aa005c305834b0541441e01c9106a32b0dd48ca42cb83da0b2a8cec527233a152a94dc2ed09420baa94cc36903f14a5e1b48a8aa52b13a47a44cd586663352949c013001203aa948c5270a52148c522528f8a4e14a4491528d86ee201a7d2c3771f494a2e03a8f48a4d717842c841138a521ce43958f010fa6082c089854c9dab011c1df4daf86f62022683cdaf24d6341c08d8db49abb3b546ae52798a4e3e526aecd4524f23572944c07504294a1e2bd8f48a50b0da40fb528383923e5a92dd25b10391f2e3e5854ca33b46743e852819f22)) (q (ReplayFast.packedGroup 6 0x1fae39587ea96c70e8473a800507b23a42464c7a90a9d212e464814f10952d7e46c814f10a92d4e89f8f430e712d1622d854c9683149c8d94b3f829e4aa259bc26f048d2cd62838562966727044634b2f8cf61b0a595c53709a92c9e0cc84d496470dfc71d4b219c8e0dfc71c4b0d8a762c0628c8562938322442ff89c095ff0a3c0594a5d915a0ea445849c989ee0e224e0c39f1cb627041ec8e8293830e847354611a0ba12122c4c59d00720a3c308858890c723641d488d08ffb10bc74b45ef8a2e487a2acc1e910c515561d087fd0ab215546028bf907ae12022acc3a117fa0f641eb8005181915564e487fd07460e942aa85ef0aa6156428945ef8742270400285ee8aab0e8c1d285550ab6144a4e4c8e509023a2a3fec39f17ee399c5f987fd1cb500161d080051cd2193473a400593920e5400c801107b629747408e8b1a5e4ad435686b71d3e3a742d0865b15fe190c324809b013a402474c8e95025206c47028dbf00b212dc0024aff9caa09bc1348e2b1c6a00e48348f0b21e12976359864d1ced27261cf8e670c9a39624e0c3d71cd525f61d0839f12fa395c1ee8e5c92fb0f5c1f18e6c91cb0e841cf8e6707ae39d2405c3e71eb9200e10d821d0df912062408bff18021ff474047ff816e45a23fec5590aa63c823f6c73d0f6a12123f5c7d30f7f14942a5479d86f20e0a3cac7410f0d12062ae8c1f0aba15442ab8c211e410ed624083b486070f9c2cc83028ed73694712828d1d591d8e324829e8dff05440a689c88d8b29744e0814f12f91afe034880a8107014408883e9010519fe029802b036e0212336c53b0ac500ce20080328bdf3a0c73b83dd1cd5175e2188dbc8b9b167c2c445798652076a263c5150ac113162e883df02362e1224ec1d50139126e0338b52892b045402a90ea88173fdc53443038fd21f9c3f78f3f0f1e402c2e1802d205608dc89e83b108d214ac1f887be810f015c01481b90109009e043802714dd025e04b817e85cb10d43d6411787e2426a043c2e5010e009c85b91110606409c6044087822e021c1e2cbfd16360f6c5fb4303869a13f41a9850b0cee2c8c25342e585ca3032174cb7116560f6459342e5810e045c15dcbfd07c22c6a122cfaf165e0f8465c42198be6164208bc11700ca01a41ab82ae822f00fc043802706ae0d3404e8117073e160412282470432243c15082bb0bae192467242bb813a0d341a982e90d5a09066068b6d073e2fda10cc34d06a6093454782e90d5a052e6608ca507ae334a08bc027007e026c04e83570a1e0d341a981170296086417282bb216d08662878357004e00fc04d81170296006c04e8087069a0d4c10f824d208e075410c80c52026090210cc027007e143c1ab809b022e03e4056414b921e04a40564117804e00fc04e83530a16087c011814b05ca243c10c81170322050a172c027007e027404384fd0a16093485b876b222109366508cbd07ae333a10cc02706ae0d3412082470b660a820a5d009208e050a043c14b17ee021c10c802724ca0d5c1a6824c85774044174424d9662460c7b6408782960b940438ca505ca087c2dc824d18c2009c63f8b30810f052c1f482bb0742009c368850f06b2141427e821f010e2cc42dc90b70fd63db48888289049a3e9c16685bd0bb20fe423e8303078a33ac681849719fe196c33687fd0fbe1d7c1e78bdc878b1fac2de85e900aa3db41fc802716620a243f487e70fe61f7c81883c5173a2efc673875f079e2f6a181cbd918d218047dc880e810f32840438cb10606314c03b8fe520ca12bc2638cad196a16fc3f643038b8a015459a85e8810f0e841e286d10d9e087c2db824d0b22316c62985bd010d0aee0a583a10da2143c1ac850509fa0d4c10f8593049a3e9c1818ca105761ac41824303804e42dc888867719bd08660a582e5004e2cdc59390b7222208642cb86771681086610f814b164e16e428283a109fa1b4428783591f4e2d141728b37222211f43f585bd004e42dc1668b33092e2d0432d866d0ffe42ca0a5c21f0432093436786d1074216442ec83570561016e02d814a85d3411c0ea82ee84330ba41f385b70b6616641cb835321a6013c03a807700d62c845998b3b1682171464c8b3f0c0208645a286a50605086610c865b0af21d8c12842e9981a0b9610f85ad18c9097e300867e846f014c0db8b74804f009c80b823717f9093636886cf074249aa11bc24d163608dc0138263181908de013823704b21faa11bc3e100ae009c12f82e505d231bc6458c95092a08dc1188243005a1fa43f78f3f2016324404183f9020e04540878b5f1faa2e4a174c2e507c2170c362840b005a0ba45868b6f0372126a174c599005a12541748803005a0f842e186c503722bfc24dc2430fd21f9c79f878f190e324489e8469090e0fc429590d8892b16dc367867b08fa090c7998c8688170b94658840b036206e40db8ca117722f4424d8f6688170b9465883e10b86015c20587950f261c743f78085093a13140148b6319522ee417485e688170b9465883e100ae102c5e88ca1092a2d8c2f787ef201602140148bb905d242b224ac3e1211e1272205c5cd19421a5c65a42e597ee009c12f82e507c2170c02b8399005a321c648847f209a1f9c3f7878f201644f45ba8083092a2fbc013825f04c62fac0db8115021e2c041f8852b0b2e) (ReplayFast.packedGroup 6 0x21ba0bdc55511d6470c6348d43118e219446389c109c205ec5a1851d02ea0e7c1d286a909560514431855511d6231c4e086b312fa153c3ea87370d6a00442c0824910aa20fc0e18845861e22a241fc07b04fa22420bdc0210aaa23ac46389c118d2038c42f886b107e2194359897d0a9e1f44780928d10b203fc8fe885a8043155447591c3118e27040f8802109c2222c5af88650a961aa435987d3196e25f439588631dda0d8c0a281f917ba02bc4688c1f0c964342010c1f1118e31a41d0802100220e7c0bd8b63108a22c40a78dd31baa22ac1eb84631bad2d8e2aa88eb238631a46a18555118e270447588650d6625f42a787d30e563302431cc691171155663488b9118e270427284eb0aaa218c5b18551196e1adc1d0801900220e7c2ff809d164232941f283d71a452d8e2aa86e5236d218e28b886291cb14e436e486591ca2d8a3cec3630f390f1643280e30789334e27e85050ac931e63e8854e98d31bdc6724b4581aa0a6a587c5271689238e1b48f9c919b0c5c86b48bf8ef23bba459c37b100d22b600c80110131222e293852311c50f161e28e7d087e36d2432c0e3078a10bc2188dba9097442c84f482b804e38941478c788bdf0d5c67544b187ba0fa46a043c581c60e847348db3086639c21d9c3a1073e0f145878f2086772ccc010801109e213ac0bd42a98dea1592071c2a911d62ccc27286f506760e84010801910aa231c46f80e30a7622040d7884a81c7231c15488eb01c614640f48f210aca0aa447583a1003200441cf864308ca02641d940e3855223ac59984f110ca12c415488eb08be17bc311886f252e0e7c1d185170846038c4158b3310ee22e442a88d911023e7439c8f0109ca31a2432c4b1055223ac22f85ef0c7a0e4c31d833510c921de2758b3290cb32dc445484b83160f1c6fc482fa0ae3c7a415c2a922e223aa2c7c027053512c615488eb166613942758862888b3dcc1d08865119a22fc42583c71ba90cee15488eb05b713c459942ab8aaa20ba154c33b05520aac36c86270d9622cc16d852719fe153443b88ad0fa212c48928f4301de44fa16dccff10550aae37b918505550b667ac8bca85570aa445984450676163c2c082ab05b218f48c9862485b3007c00880e519e90aae66981eb05520cec0108011003e0dbc7a291310c7a0b640738bd5258213dc27e851d1e0e05fc15582da85b307ac2c08011199e09fc14e82d9063e091a669ccdf11661b2c29391c30c4e334a66fc8b30d96149c2c186e510aa21bc5f9832f11510aa61548b5f96be1b62154c8b30d96189c154887719be359243bccff10120dec43b42a9855235b637b8f4499a7334c2a642a98c4e1b2c459833b19fe35b42228011003e20241bd8881180203fc09982a901d535b619d88b30d96149c31388090a9a0dec25888771ad703fc8924cdf91661b2c293833b0c4e151c3e884b1102a14fc66f4d69812a46aa52ec337226122ae52e88aa9acf0c847964cff8dce49ea459c33b17b11b668e18d428d97470c4784445a38623c46b384490c4e36bc22244b18d8e189c3e887d3102a3d0c36c86d506820de445688b307e21b2c22044458a4e1b1c67f833b1ace1124313927b10121534456887706821f443e988151e861b541f8844508821ddc07784b1224a22ca464c8c916d1359e8e18d4319ff1914672c5691121234646888f110de228429392a716b932762a2846696bf444c448433b9122470c19d91131a85160e3728f44867733fc1fc83a107460e7c19d8c9d0a3e35a493984230c7a3b4c76f8ee919ca170c2cc8d671c4a160c79a802d1ab609849238ea0867733fc8e1862707460e7c47885271ad221bc404854d06760dec3e988810e5607e40fb80af084613dc28d8f0f16bd35a667f864516c6231a6b3c59900723cd26b2c0ff1e0d350e47886e7117133fe22888c699fb02bc0994cf5873e33d446842a986da2ffc1544cf59cb235f473d4ceb804e0a72672c3a1073e3b4c76f83d91dd1337e8ce91d719bd0aa67d682a91e5909061d08240961f0e841cf8b0e87670ba41d94cdf86f221da66dc369052207e2442c5270a522212669c7d1102a22048eb88f0999f009c1ab834d0539332e07f909099832d7c7764cbda51a3c0c44e4cb9864e47a265bc97d07420e7c72c8e6907b239e265ac363257d32c695390bc995b21bc85e88a896c70e7c5b18e66964f0dd45934ca987c2350a652c3a1073e39a472c83db1a4932860788dc2822f11a408b4c9d87460e7c321863b24e53266078837717ce082a39acf9d029e1cd264ac4ef166532465ce8862991f1524645c7a10fad218e1d0839f11be231c1e388631cad321e37491ec98ff0f1c2204c6f97ce4a32634c855251a237a630cf910705316e226854c961f2c3c58c4c578a921ea47ce4c538e563e7260fceed10aa05344544c05825209da5fcc63523f92fce2a487a916d12f9e3a1854897bb0e7c1d2851b09552f6e351865897b3113422888be97a3009c86144a98cee13bc2544b2781aa3c9a3dcc3a1074a13a429f8b26890f42f43dc848697330084008837517312e761d1839f0a3e118c06b8422973303545a1817f03f92e4e31a82b2970b14cc0f38469175e4a325b6c36b16d92dfe28f91de910f0b044434b758e5632da5b8c3db1a512dbe12a91e90d4209e239dc73b03ed2db6160831705dd))) (q (q (ReplayFast.packedGroup 6 0x1458347b9800a3f722e7c0050b9d1bfe0028afc8c37001430d46c5800a2e8a32dc005172118f60028b9e8bb700145d04591800a48920b6c00502d91436002922c89bb00147a940c5800a0312260c0051e9912b6002907e894f00142ed4429800a1642011c00500450ba67b1858507ed0aee0948c6a849b01248624245807e2cda0a5d0fd0761007624c81c91eed003e6048c210d3a1b145b0800518123084354800f202e1b44367801d029609342ed824517d50936007824d05d229ba126cc21001e1794362834d004e0d4c60486a905da1a7427e824d0dfe12640258f8d2352194c20b830704064a0a126c00f057629620a5c0050d8a0074013835318123084354800f0442179436883570d9e142c0349047049a0acc0a58f850082050c81c809a82970d3427e80691812411c36286ff004e0d4c1768c21001e405c2f2850b095610a4325814a88530d3427e800f0bca009c1ab850f053a194c48784dd08522a0453e8a7f07522fda126c0050d521a742ed83071f0a18f42dd42458bca009c1ab834d0c7a191414e85bb048a1304527401d800a3084362800f1812095c36786d1044209642c8869d094e09341ab82b3095a009c1a9834d0d520bb400e8005001e405c36786d1044216442f286530b62052e0a58aac895b1794013827d0d52196c1a684fd025240f437f83890c9617a42dd8b950fd201047b58fe309ba08a45f144a7a02e0ab4610864517fa30042188b88884301041de424d8b8216fc681401d803a2f8a10cc13b038a00f4286401d97de0b4c60a400f981a308400786b30d9e3084362801d0d4e009c3688357069a093410c85a7053a31ec0138c93186e10841478ce6884329341698cec8433190411180050d9e1b4410c424d800a49a4789401d804e0d341a9801c801f30343628c21004e0d341a9800f003b1a9c176400f98421b1460687b90d66019c353834d09fa142c00785ab008242241e084a7038a02643a88fec801f00141a686cf1042009c36883570a1e13f4323864d0bf217fc2f9829d08420934256859109ba0e2400e800e8f733084362869b0f71208635982cd0d4e1bfc01e834d09fa142c34d87b900ce071409d8fed013205fc3a8908909451ee61a983068dff009c37f8c2d18920b545d8424d94fa224c632824c8dff2f1c16982d71769137601384dd18522d6c1498c828db301a413490468daf015495946cb813200f410246c598421ad4604465b804e166c2cb8c48893b099424e414b951e052a2c0c59b248d15662e190628983009c26082e10c7a15647128c33085e31122acc28d16e62dac5888b4b16cd130601385590b02046c2608c4119e2446466244c18b02009c1478c3b186616545c385c300ae1f9c21784c108622e3415690a3184916060138b1f051e2cea2acc82b19ad1376013855909ba31022acc28f051a2de22aac59d00720a3c86344dd85222d52260c027188a0a3c67d448182563bfa222c4551ddd044e1bb836303f21cac0898c84886b0c3c65e43c588e2137c25141f5829e07d21d9c00504fe0b0478d8c4d03de0d2c84980231eae2c52161c04d1662434486040c7800a031c16143a3800a033c78843a19bea347c0d98dd0873f1bfc362433b800a16cc7ee42e3800a0b8c00142e5801a4012002d1c30009006618690ca802310e484e40058022220443188f1003223ac17287d1000a1b9c19490ca85cb0064475886311e21b9c00888850a950b6e15c8bde8023004464a80048023470c0084249832e038e18d90d68023001400887b9003223ac0cb8c691a8623c446c888b10c6152c19487d10fa6205439591b30cfa435c6564011800a31a41d0801911d6470c3dc80111a86237c46c8e6b000a470c3dc888b01c611a47438c07180610d484e4011800a3c3c00287b9192213dc002801911d6470c3dc8c691a861efc46388650d6a1acc65b82db10c61374445897d11e20de47ca864b0fae1ca42c0801107460e7c2338ef50852092405782e500f63e7c10780ef023a20e2172c86304fa209c15c888885b7006400290ab1e2a474c27b8f07024e119a155c0ff2435007e29686c708d2151c3e888150f761b5c36a84b906820b9200cc2db000b31a415580050db223aa002c0050032004400f84fd0a0a02641d988c6803f2ccc00280190022007c19d85150a2e155c28c84e5118e0264222844b1949007e59980050032007c2a8853b020a0f1219dc0051e4207a4456887707660cec461855916522122155c4c111d62ccc2408555098223ac00282aa8aab114c46344dd86be22a2260cc6911721b2c002883906f2130445082b917be1dfc3bc854f08ba231a260c89101c645621d2cb031f221e721cad0970fa5097e07f8f5084830d7c187838282f70c7464d40218d2632e2002c863118e155447589c102f613cc0108b9d17b22d7c25791c301c60e841ca839f0482208446d88d3075221940028e571cc2396434e86a91cba17243258e651cc6165c72f865b04bd090642a82410aaa23ac0108b9d17b22d7c29385470fba1e041bc8b991ff221141c14241918e155447589c102f613cc0108b9d17b22d7c29385470fa220548d9867d1e020e841d2824109ee13746b281851dd62202120c8c70aaa23ac4e0817b09e600845ce8bd916be001412088650d6a149c2a387d1102a46cc33e81e90746130486b40218042) (ReplayFast.packedGroup 6 0x8662b585d100c63a2480890271d36377459c822c806315ac03185811a5a00c473f82191cca06048828e931b0608ac2b6874e843315ac2c08d2d006239fc10b821917d5160636b85811cfd1b5e015856b085e046c74b86d70e2a3dac3904581805615ac2c0874f0f0b17342cfc6491d251606031856d8fbe43b43218e968ad73a3c2c08e8f0ba2089c12583e107ba0f646968e7f1cca3a2410b856b0082078c88e80650e9e36f43ef8b648ad73a3c113824b1b0616041f083d91a5a399474482170076105c0f18b071752447c28e837509320e22138c2710fbe15aa138c59b204100c60188b471d1d00c62188dbd00ca00c46c1803b214a04943a78785220e399417090b11d2609c42cf85cd051e394c01a82291bba0b4c2508e9a806310bc74b8033051a399484483f900621d4c3fa863b0ada3a4a018c0310e43173431d8e92842f174409581291b0636f4146803116ca1c8410b875b07f239947b590890f923a3a10cc2191bba0b4474d86ad1d1108662e8806304321d6c1284bef97d63e7c7444beb97d6400c7444beb84960c225f2c42f0b7f3da473940538b7e046c1f4842f221e39cc0298e031e8e13247444b379bba08643f4468d8d0e0b2418346318bf242fa2e7c0091ec9104e22f8fde86970efc1e08413081a122c2894273807e43a20ddc6e7133d0316913827f055e096c3468f510c62189c8ab80c506960d6c1b681bb22e209cc2e748d996c22da22e7ca6914ee29e41bc8be484e7332c0ddd22704fe0abc12d86310d1a03141a5835b06da455c534922704fe0abc12d86310d1a03141398f510b9e189c8ab8b3706ee29844e588d914f214d45f28a77235e11944c48131029a0c3c03d81bb030a062c183869314e92f96373919c966f09fc8ab8a1291b309fc5c9435d853e0a6685b8424818b3d44317827f1726489c157825b0c621a3406281ed06b60a641b6835d015e09cc8ab88d90dca102c23291710cb229e44e58a1303f217e439c85db1e022cdc18348d99ea209fc5c99227055e096c318868d018a07b41ad836d06ba02bc139862722ae29a44e58a7903f20de47aa468d84fe0abc7a886cf0da2333c31084a68c630d1c16382c9018a23622e7c3710b9d18b637484ef18be0ca4346862d0c62219435e4be388c64ada42dc31d10b52f7649d9194886b0d7c21a424d804e09325ecc1eb1e2d0ed601b83b497af1654818480b87c6202a407c5bf101d2f3601391029777009c8624b3386522cca24dc03d093523c629f88f0844b003411243c58a2a0f12443c31d110d1afe13286be845f0b5c117420d8a6a08322d6c027219d09162d682448c3b18745dd485981b62162413cb97104d21de1b98876978f14ac62c4839863a20e25dac03122852ec60ba925e97470ca48a0484586ae2112076c6e901d9199e1648666974345e45ef4b9fa1961dea5cec37705b51bb637691ec800b407c00290908953335459884a8973331842a54b918df63d12364c0d90d912e36294854a968b0dd45a24b05960a2272584c03116123e823afc05f21da1d7c7464b898e561f4c2224b8786c60ddc2948cb5070a04346174b79857232fa5b5c37916d52dce1b3871a96d71b9c93c4b6788f6458a5b1c48b1f752d8639587d310e52cd627f8b3485e70bcc35882ea96bf1a9434b82f0837f33a40df4b1586322c52377c5390ddd2c163bd8f01102a2d7a19dc6f516090a4619d8d81052235cc1478d7696bf185483791d683e702d40f94b5b8bfe09da5aace611cae2d4e21f8db091a30ce44684b4b8a2a47123fcc52f03161fe25a1c07d03852cee7358e89096e37f259bc18510612cce0cf903a965317fc8a34b1f86ce3efa58bc53d22590cee1488e27051a3902148c2930522387a139c27f056607a41ba835b058e0b2419d80c901b6008a119c093046609ca58ac2551ef12c465888d171c1a06e46e54b11962234340db8de2962306d40d98d3c8f730acc3dc82ae8bdf113448f42238566088c42a45cf85820ecc36780270bde173c1764b078026002407247018d261c023c4c78904112bf62548f6d19a90bbe160831b05dd2a3e29d846095032d4c38d4447878e111a53ec45d0a9d29ae22d92be94b3062c9314a4f81fe083a4e0c6eb09e2230a4bed0e70e861112002c0f70009084e7838213105523c623c81a309ad089600d8015044923ae0c58e08885b1b1c216842f0eee206436a48df86c602d4646929891b71b9c12048c78dce231a19dc27f0675236613f8f5106770abc793833b05351bce1e384ba8dc314e437986e08e770d8c39d879c8dbb14f436e48d38d8e2e123fcc3770ff20822468c09503c1231e1bc87ce918714648ea448782aa121a0c1c18b030522e6349819f09b122c614880c0915b029c02180049157161418e82c10b0e15ec36246258c061892408c051102122a60388f64914341c47de9148912739fc6de81111a59224637a8cb288c3145c2308564902745cc2758812911714a484685489113049c7ea488587be4512002c0051e1122060028c2690ef00145e64225800a0892437c00517c921ae0028c3490cb001484c4863800a408a152c0050549217e002923290b700148124783800a1e0a42cc005188d21560028c0e909300145eb4845800a308a41fc00518ed03b600280ec9073001466e482b800a2c5a413c00514d5094e00282529043)) (q (ReplayFast.packedGroup 6 0x1fdc744878b0d5a0ed474d407f80d2243c01d80691cfe055c2df80691d12127404e8c190b5a38a401a8ddd03b601fc115415780d2055c0e68e8882af00ec04e407f800239941eb82d080c7018c6de4035806a34b40008e6500fe12bc7f28e7307b629ba0a3c0011cca19247218aff1d25020e3578e9a80ff000473280351a5a020c03f8e7f112602fe1f28135125501fe0418dbd00fe092a041c0351a5a00047328c19055a09347218e971c52014c73f90f30c9239cc74983db00ae172457f8fa30791014e1568e97085e092a01ac6d91d1100ae1378034800300040158e8f204e3a22027c04b210d013670188ad1b7900ae744800109423a6c0158597009612647c691112352390c1fc8e291d260a3c16982290ea63dac3fa87e9194e184a01ac1e31c5100ae000802b1c52444424c8e888057394c00084a11d36165c0258035009a078c71982651c8634b40158e8909323e348d483f91d26173414787531ed61fd43f486130ae217aa026c035006609940268d2c806b00d469681e31c6629bc026c3e1049500d600086bf0067078c71940018002390a014d0171c6500060148e73000200d4714804d010636f40278e8f1bba3a248088e9b00a639fc1ee803280a70aec094826b04c23e7c7298e330eda380a019c04f1d1e000474490111d36165c0148e730b8617ac01a8e290b7200047448fab08fa020c6de8065009a37743f487e70e5e00cc123809d01363e1416681b1024a380c6c18139005e055a019c001006a38a40148e7304c242947194029800200d471480831b7a377474485b90626178471984db0b7a019402680331152027425784c904d6380c3988e52800300d471480831b7a013c7478ddd183230746968029000202fc739805307d244447b68e7f1d12124c20684bf1151014e7198d2d1d1e014c6968e3300aa051c74740bf9a5a00047198055009e3a3c6ee802907c202fc0a3ce7f0236446a05fc04f1d1e377401480351c522efc74980bf022a051a029c5c500aa01343f184950b2a360c749841f052e2222000c04f1d1e377401480351c52000474980531ce602fc08d81151cfe051e89a8d8280a7020c5bb8dbc8003013c74780351c52000480587ef177e44a473f4001809e3a3c01a8e291bba00045df8e7e80030fa408d81470002380c0dc82f91ca500d60418dbd009e3a3c6ee80350062166c71982191a5a09b474985b104a21fa47b5911d0f92360c1448047083e22243128e7f00a63a5a128cd2d1d1e09c41288e7284e300c45bb8e3284db34b40188e331d1e00d42e68f6b0fd209445bb8e7284a30f842ac4219806238cc74782511ed61fa45bb82191ce5094688e87c90b9a360c1448e93083e401a10cc59b0b8617a2041c0831c52013c7478ddd006a00c47198b3d1b060864125d0171ce508662e1859b05c23a4c85a85cc810703bc6ee85b9010600bc0148d831a5a08641388e7308621f6c73f42198b72013460c824a810716e40268c19010634b410c824b84c22f4210cc0831a5a16e4077804f1d1e38cc838875b0e3e09c473984311cfe06047b687db1d260fe46c1810b014622c2041c5b9009a013c7478ddd183230740878219037206cc7298e031d120be471990710ec2402c04192b11cfe0f841a58e730986454a10cc8a11c66043c7b690171ce602fc2188e93082a39fa027cddd009e36f472182191ce60f446968029021e43ec71980311c5201347b4911100ea11f470181b302722c740a38e530e2a09b4397905b21c108660278dbd043201fc73f4219809e175a03fc64300c710fc74b404f9bba018c036806500e201bc7018d2d1ce638cc721804f1d12407474d825100523a2416a84c500fe39fa031cddd1832092c7148bcd1c663da473980631d12444424b8e9b1c861064137826d1a5a394c014821905aa01fc73f8315110901fe10c91051b06045403f83158e321dc435983151d3d10661258e29009a3a247218c19179a38cc7b48e7300c6433414484191d2e1ff473f91050576360c63a8d2c8833390c026864121021adc74f809d1ca60e4c696821906fe25fa125cddd03c638cc01a8e89087634b435686b71d36394c10c8f74844f085c729421983723a248138ddc83c700c4721403389c622a2018c0311ce6086469683d11d1e15ac6de8033020e04949298d82806700cc73282191a5a00c473983d1008201ac113824b03c63a22019c2191a5a15ac6de80331cfe04a420c40338ad636f40188e73006644e474b40338ad636f410c8d2d0b9616040198d83007604948538bef1d1d16060188e73043234b403583e30b0110662b58dbd0072086469680311ce643cc8338e8f08321f243a787df0ebe174670190db1d111066144828f051a3a4c6c1841924ad16067b48e8e8ad7086469680ef006239cc1258271a0ce0ad210cc21904e23a3a10cc56b043239922b5c055006239cc1388e8f0ad643b48388e97227236f22b5c02b0eb63dac88e85cd1b060b8474944cfa1e639ca138c0311ce609c41e9d0f31b7909c674480311ce6174c01583d31c062c74128c6b71ca508662e283e704e1085e35b8e88806315ac01882171a5a00ac1ef83db1cfe39947449105204e360c6ee81150d6e34b472981b90c86133c74b4217806215ac2e880630432399401c83d71cfe3a2410b90031ca609443ad856d9ed643c4115c6ad1d35) (q (ReplayFast.packedGroup 6 0x145c02944978a7614642b24495872e0e6c3ff8bb689270e641cd85331eb6082a23fc7af081110ee0f3839d073613d43a6820888631d1c38584188853053c242441f8a5e10643e1874d03ce0e8c1a1880688330e741cc818b097510562248566880714fc8c84235846a17ec13e43d38656258a1e4c27f068e0b1c14e8f27008a008a1dac25505622c141a7830d193d0ece58783b18f522dca1d1c39b073a1dda056c265212a02b218ac53b04960842181c41518150b8658591e904aa0d3c33e914d05610b4e293852914810b463118f36857f0d845b542bb86ea080a152c0ff05690a3e37588e484e713c4336406184c209ca016c061005909c6030862c800b0184002426d80c222b2135c0611155084e030821284cf01841d9426580c20e8a063c061018d098e030888084a7018443b425180c221aa126c06110c9092e030886284870184152423780c2217a117c06110b508ae03087828453018442c422780c22152110c061107d03b603080ec843f018441c421980c220aa10bc061104d078e030825283a3018441041cd80c2186a0c6c0610d8905b6030865a82af018431e414b80c2176a0a3c0611131046e0308590821b01840b640e380c2143205fc06109b902ce03084c08147018437f408780c21f32042c0610851008e030802281070fc45e3408183fe01fe27b821080c70d7c5b54061911a0c9c594405f8a762c94276864d098d015e1b9875080ab3eec28940538a76117c154405188e2137c26b404d846a2e5201ccaef0e36281a01bc6e712c900d632b86030cb100c637a9176805b040c080802310c6480a015c5ff005309ec01f8274800f087c14280228003001c74780011cca00ac1ec8e73005a16643f880071d1e0004732802b07ce34b41ec8e73005238a401f803520ce01ac74480310992380c3af8e330bc235fc13082f5013a038c06290ba8063001c74780011cca00ac1f38d2d07b241ec7394029806a394c01580011cca001c74783d91ce600b474483e71a5a00c40e681d11c0637747cc874f0fbe437401440318056000473280071d1e0f8c73f83d91ce60f9c696806b0902360c72180071d1e0004732802b07b239cc2cc8030806b001c74780011cca00ac1f38d2d07c639fc1ec8e7300d63a242cc81d50902390c6c191671c5200c68718031051a1d4c71987690bc2226c17a8dbc80672724108402b80560c9c537402b9ca600ac69680011cca001c74780330fde402c11b8e031836305c1818e73079e3a22019c0011cca001c74785991fd217b4739802d800e3a3c2e2802880573a240158e3300d200cc8238ddd1c8600b473980071d1e000473282430fd23cfc5a68e9b0d621aa4729913b1d3d00ce72180071d1e00b473985c3005638cc0008e6504c209947148e530066090c85c8b36806709847148e0300c2001c74785c3000239942aa80390b32305c60d82430fd21f9c79f8f6b0f1e2d64201911d01660f241fc83f108d2360c144852b200e175c0a5402d805200ae0038e8f000239942cc802b248e39ca015c0071d1e000473285990fc6017c2e840078056001c537402b800e00cc7444007805a34b4003802b1c6500ce0168d2d006638a401f80351ce601ac2e99295013900d60168d2d006638a401f80011cca0f5c73f86430576018a016c227000e38cc02a80011cca00b460b8c1b006638a401b80350eb61d8479f900b0f26021474481b1037206dc6ee8e0302761f843ab8e731d363f142d0852b076240ac1f8847f105d00de0008e65005a001c71983db1ce63a243f090f3006e380a01ac0351ce6013487c8e02809b00d473980071c660004732802d21e600de7218b1d1b7900d600390691c6500ce019800780023994003826904c6099c6968e291c86394c016803507b639cc74487e121e6380c6de81b7229215b438a4035806a37740008e65000e098c71485a504d234b401682671ca6390c11080371ce6015c5da8d83009a1c547b585cd00a23a4c73f863b0ff901360008e65005a204433f804c80a30004732800704c638a472182691a5a00b43c240378002399400382691a5a00b41338e531c86098c71480370e2a1c5c7b5876921e23a6c3538e9f06fe051c0038e4304d2028c15f40378002399400382691a5a00b4721881107a500d60008e65000e09a4696802d04ce394c72182631c5206e42c58755201645246de84cf07b6021a003ce4300a238a401b80071a5a000473280351bba043c6de90f31ce60f6c02b870905a2020c7294051806e001c6968c191c86045405f403780fe001c69680011cca00d46ee80371c8602046de80510f1a1c748a440519c86014c2cf80071a5a02046de805100fe00d46ee80011cca30642ce8e890d5a3a6c1da8b8f080a38a405fcd83008a2eea040c07f000e34b40008e65006a377401b90f31ce60f6c02b80810e2a1c6479f8771169a3a6c03f82171ca61a9c0c68e9e80a739fc0298e7f000e028c6968001017e3992051ce7f1a5a046c721407f800e34b401a8ddd037206cc72982f91c05001e01a8ddd183216b4714807f1b06055c6de80071c8636f46c18e7f021a00047328401014616941468b08800f19247498e43052600047328405006e001c3918e890eaa1ab41178e9a82af01fc6c180011cca30642d68e290b4a01a401a8ddd055a390c74b8be51cfe192474984052092) (ReplayFast.packedGroup 6 0x21b423e86e51e8a11f408e817d0dca22dc373887f18fa23ba23ec11d07320e7429184bb0e161f542a5420982ea229a0bec399073a148c25d87c30e9a079c104834302f910c605f903486df0dec3e1874d100d084e1b7821281db03b408ec05311d103b6076811d086211f4257847e886314b4363847d095e15d41cb839d0ade15cc1cd8431087605f43d88485090605440d9909d0da619ac40087f50c1e124c029839909e613047718d4f098701048d444c1898235846af906d001246a2260c06b250e136a249c053072e0e642798ed71d8e3514035906c88ff014c2798c02823b03b4226852d072e0e6c08e841f815e323c204411d823a14b41cb839d073215243e887d30fba1eec21887b30f0212ec1a0833d090a06d445b84158dce0e0a08ec52d023a10542a384198dca156220ac52d072e0e741cc87d10fa61eec3d984bb090a120c0c2814502a219a40408b6d10b9047608e887e81db047407643a3863a435a19bc5490f4a110a18bc3d51ce903b6029839d073223a4477887f0a4603b42a587d10f7612ec0c2901e81db014c4748397073a0e6437287910cfa49543de87b3090a05140a888a701da331c447411d873a0e6c0f3852f031610643e1870b0e9a08241a187c480a7105408e84c3066e014c18b88e110d2107c23f86e0862f014c19b841509820c5c1d1841488ff1a948e4441f80a60cdc261811d11c2230c4344053823a237419b847f11de14bc0298415072e0e741cc86e10cfa12e43de87b3083e214c24291db02aa229a23fc337062e105423f831700a60e641cd8ef10926168a23fc88307473e3c23f86e0866f10540298397073a14342bc81e508621ec419b8555090a120c0c2814502aa19a42d18b6d10e90cde286852d0d8e014c2bc81e507461d142188739098610541bd8807066e211c85e915111450cde2bc837b0a1a14b4363805303ca0e8c3a2880708621ec43cb81f1062e10541cb839d07320fac2aa843b090a01ec0c2867d028a15c419b81d68af310545c8886c8ab33d14436450d823a2372261c6f908290c5e20a86f9118a112420a8559208223bc22485590aca14ec18b86c70aca14ec29084151fa614347a28857107a079c261450d8d8e10540f2843b02fa0c8c8bf867d030a442a18bc449082a047443e8453089620d446591c710d20c5c2864571882a014c41e8155119a210a2acc5170896233a286cfd3109d11fe313867d08fd124e0c280ef0aed10c61ce839b0d8e14b43d6405380a6124c45784eb0926014c21888bb169622ba249c43111ae124c47744c3831605f2249c53922e911fe1ce8399073614ac22087c1097110ee1ce83990ab110c620a84310df210ec29d8b9122e6219a21dc4310df210ec7a28856887710c437c843b172247cc433443b88920dec249847e886310c48c68414886310540f286c7023a10ec46a884d0a5a10c443d85a3030a05f2218c52d06f610c4403443b8df213ac8b9853b10fe159c22484c306f61432139c6f504e50e3e0a28578862f0dec29a81e50d8e0e741cd877709ea10ec40c8741030a2da445288cd062e0dac33e838f0dca2c4a2aac6c70a5a05f208ec4e5023913768eb84330c29047608e841580a622da08ec5550a6e1b945808415023a1b94261c56708ff119441b411d8dda1b942c083970736041c23f8ef1242a03bc8b584c3016e10243d1872d0e8204747b7857110a5130e08383970732218441e807d09b911fe47786c70a6211fc261885688ff0e5c1ce839b03ca02dc23f45818a6e155437285630a2e233a1f9c3f3010915c62b8807d1046053c419457190c2053c46045558df23a2a261c37b0925118628c91dc82fb0e741cc84c280a314dc02841238a32119406b8b7f0dea47ec23040538246233c28b80530aaa13942aa84f102f915b60238f0c8aab15b437a855508be159a2b6c1230a6e0cec467456b801e144a2aac397073239ac72d8495879a3d942bd8009077d11661df83c480eb01d47b141238dde116409185550dea159c2248465092a20ea2aac12306f23f7c2248465106e1436249887e892b220c1bb849288b314ec22c85150246477222cc12308b2143437a91a5092a20b2286c45902461bd48d28b0d106e143443644dd9a4e396c2aa8e6a892b048c586856710c2112424a445991de0de409184dd10f623042b5883308b2124e07884928ad72304232844b1ced137647786c702460e741cd856b09ba079c29a87770e8a4694873883689bb215c26e88790a1a46bc412456b90fe23bc3638397073a0e6c0f385350f5a1ec4242814502460fe41cb8817223e396a091c6ef024623ba2acc3a32241137642b84dd1081143622c849482fb214c46e817d10fd13b637a8496824713ac09144cfa1b21212091c4e502460fe437a8397073239d42868e668247156437284f109d6048c43f84ed106e119424b41238ab21b9427584e509e21b1c1fc8397073a0e641cd84cf0246231442984ed11ba227c03e852d1de60fac88f879717e21eb2267c44908b221e442388c1092e133c430412381720ae442988c500fa0e5c1cc812307d61e64393455989e21394429817d11b91556020806b013105f6297841902fa4a32286c5cf077913b643688d7099e214a26ec87b099f0e5c1ce84c7829e1fb47d944c5858233ba261c3a30f7a12ea260cb9110e112fe37d9192893b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xa04125447d86ea11f22c0c14d029e2ada168d15d06da188c13f82d11f9e439432c457983d6188c1b8827f172e43445e78ccf01be05b462682228aef01f4903457198ba1852137c26f0cb115be88f8f8d102d046608c8af68a830c3c52f425384fe0dd40f58b97179e3e0c0b682b30446040c080825318990896625837305820c748d69059044a09441139072823304644b0856f0a822b4c4d6857108aa0de43738575153609fc77a8aeb161e49ec3ee86270f023cbc15988db00de040455d8f8310de094e27e82528aeb0de437382b917be22fc3bf45738bfe3dea2b7c54102322b4c50089610ade15c64148af88adf26b40f586e706f2237c58f8a9b04b32aec1b8827f172e2f3c0b68f2f14ea096411881cd1729150657b81190ade150437891ce8adf25844d6856f1ada28022b7c45515f2457455d85598a4e2fca08cc11915ed155615c84c188aa0afa08cd1c3148613044b08af915a61b9c08c8a9b0a3f457c53a411995a61b9c1bb82b917be1dec78088150c2a475c077862723fa29d2085c113170e042c08c925889831304158c6350de21b7c81f839306920bec15844c1948625846b684c10a1b1bdc8c944c194022be454d91a11d9d120e19a8a7488fb14648aa83890086110a0b8c37322aa14645cd817108870c540538ef0883f065c194868d04ba0c1c1cdc1cd07910e6628c8272867713ac19d43978a2e117c3ec433f84fe18d43898f2f19c619942ef81cd1e4d0c5e5ae81d38f52316a08ec2c10632327a002c39b11de001480f86e9023a1e420bec231237d0016002887e823b107c1cc8316800b107c002811d0a521304221854b06861f4c931872b030a05f445b81d310a6062c5b488dd114e1a5446641d3823a107c221839709de301a0bec005023a107c221833f0a52152c3e9872b03ee07e41a19263187a05f47c981b50216214c41b81d3000a047420f8443072e0cfc294854b0fa61cac0fb81450686498c0c2817d036a214c1869126872f001408e841f08860cfc294854b0fa61cac0fc80af068630f407788d71f3a214c2868f93021620dc1cb889f16ba233c4478463073b02540984397800a047420f8443067e14a42a587d30e5607dc0a288d708fa229c3d9839d072e120c334850d02fa0c341788231111d1436002811d083e110c294854b0fa61cac19f88d70f660e741cb84830cd211f445381f7028a2db445b44c1873623ba249c5b507750e6e08e8527083e00141ce839b0d8e079484e441f88fe23bc20f86e5231e124c3a0800510a62da419788a68927001408e81e5073a0e6c363852709e9107e20f88b688ff1b948e044418d7617e43338084883f0474373841f023a124c46e8523023a317c31388c508a2110223ec005217a055439e87b50a19107e64388ee88331a3c342808488070a14125433d88c604ca10cc3231fad08261048f068127024c87b808d004507ee0fd912504da0864038840284c714fc08d821481bb032c06e8022842711442a64005800a2374436833d083e047429386c7042621fc20f811d0d8e10642214213872e14fc1318213224a08440a288d704da11f479d8f8d17e10cf6260841f023a149c36388b710a61b9c19e847f02fa21fc453830d098914361cb839d0909130628686e50982461445b450d800a107c08e86c711ba110c90a887e8983107c08e86e70a4e1b1c436800511ba130419e817d10fe0c3466c44c18dce149c0a2816911ae0e5c1ce86110a95098e29f83970732449496080a70422098c0238e5b0992395a20fc005083e23ba221c39d0736079c294909c883f321c46e40ed8dd2473a040c4790346057c84140538a4a110a002c86d01da00140408053072e0e7441b88cf11d2116c291841f028a05a446b92a10909107e02988e90a46116c1cb839b083e15243e9879f081202e444f837503f9107e02988e90a46116c1cb839b083d0206076808102d247ac194829303a6075a149c191033609920e9c095111d0206076800503a602040b28159098221fa040c8d700a623a443f88cf0102033c0618243149d02061cc839b03fe020427b81851e0e03bc226857683a70014076852f03ce0e5c149889f06ea03540fe88d7028a05940e9847c8527001408e852f05261f444678337889a1522149c52f03ce0e741cd87ad066e0e5c5fa8b4f07862f84605829318210cde1cb80cf03a70ef45fa400581da014c28f8337112a471c06b8f1504062dfc91c834711d2074c00244c1a43608261a080f7004500162918145072e0e741cc887f11ae22dc002848511de124c3d886c704121eec33e84bb030a0ca418341d38a46051425783970732079c46b847d17ea2fec603801d03a64aba19bc0ed023a148c260887f106e0e641cd921b01de115419b44c1823a20dc0f385230a1a0d0c2608cab0fa11436291839d07361ddc3e9854908ba231226dc2b906ee32bc5ef44cf844e083a260c4550a9111f61cb839d0736133a076c0ed10a511061cc839b08821e942a4443b868214741078f070342140c13280ad08610d0607d9212867b0e741cd81e721390826291839d0732495421d870b0682206a076c0ed10d905f61ce839b0a9611f43e8833f067a1eb2076c11d02fa03b46b688b711ae062c0c2820910fe407c24942098a4611fc10444938dce23ba23fc35f061e11f61ce839b17320d041a1909c82fb) (ReplayFast.packedGroup 6 0x2edc2b88a248a7314e4525435d81be44cc1ae45ed9cd239e41ec83e11cb2010469245eb8bd617b41ec8b708bdb39b41f38d228bd7395c72e83e11a411446288891311fe05344a545e1a22246a4151420586ea008c11981650409095e64382568bbf0dd41c445cf8a524812055c0ab07ed16fe0d681a5004513561188ef684af095c4b285cb04ae3bd42e785bf06f2149c4ad8921129a25641af84d50bb72e6400c87d08baf22e42e8d017166516fe2e783790a4e172c12b8ef512b6256426a87dd118e1e0433e84830b7d173e12b89528b9b119c73b45cb83d2087a262c31d098917263bc8c5b12b5171622688fc8b8710cc2a645bf920209044a645b98b722e0a2dec4f921a916e68cf8c4e8b6b0b0418545ad86f2236a16fc02705bd16966ab880b19523b1208dc0c9023511de23b84d68b4315ec33d459f8c0e18722cec471049a10641db92ac8237036c08d457784fe15da2cad01722723cba2c8c53f02021644113401b8036164623c91628aef0dd467b455f8192064e0ce8192846703241194539a57a2b6212bc257257a2b6412b92bd04ae0dec77a8bcb1e021f445878aca8a67185c50942578abe14cc29c8a4b12f215c45148f39142617fc62883310cbe095c04c457186f2149c1af85468abf14e45184547861e2e6229cc3750346036c0fe80491749068e29f8f070422068c11345339dea00cc5188a3b1496116c1bc88090c4e456450944d588ae151a0c9c193004513060c9815903b507ee1ba851d09c20aec0fd8388806f00dc4a9448389d2048490c819909b223c4800807109f2008c05382ba889f13a40909219033214fc19c8cd903be48f40ac8023014e0aec27c84d522ca135a1cbc36719850e4e00a800902fd025e01e8096870309541929160867f05b432a433b8172147a16ccbbb05690b460f186de8467036c01141418cc6050423d41139fda3742087c10f231e044c087896115a60ae454d8a7504fe08cc3778af906f246048ac832522ae0954521862701de33e429a86150dca1d2c40e84f10bfe362a119c96102262b4c15c8a9b04fe29d40878af705a22be437390f7064a455c12a915f0466089c52142d195a625840898a7505722a6c31c86350bfe1ba45d986df0d06073212cc5ff06720b42110c257011a46aa10bc5ff0672452a019c27f06ea048401984cf044e090c7af8f068067063c0ac80328227043c10b918d042e044c54d810f12c22b4c12c8a4304422be416c8a01016a03c42b8845315c10b661bb8a9b23c2439c780877b17be0e04372830d09e229d42ff82d184aa43d4361425982262a6c10b810f12c20e6450084f10dea159c7788449199108863778217821e463c57b811315362584569821709822be210bc96102262a6c0878c39148611fc26d41138226043c2788e3e8227043c6b3811283e70d9c0fc411395ee043c4b08ad304fe07cc521821715f21b9c1108b0f15d63bd45008b8702250886373914f0fa1085e57b8961021e2b4c0f98a430a520ddc13f8b9301de082c3a28f010e561dec3e8821714020d8c5db838515d61b9431186190e262ecc2fc81e2842f1b34521852904fe25840f48ef506ea2bac1ad845b1e960cfa0f9c4550a4a20a457c86e706f207cc5758c311f2a28041af8221157507ce77a8a0106c62dac61c8af883870ea42044171899e14040ac907c82430dd4922411f8b22165208cc5f90ca1043e4b08119021e047c22f812115a60ae454d8a750c461bd47e54121935a1bbc57c845f17221bec1cb8a011486439c3a2872b22ba0b4455d8a9b029a0d9c0f9411f92c204644d681c315a61bbc57c83790242290c078811f179504860e18ad312c204644d6810f08be145c29d82170dca125c2af8a0109d609640b88ae115e21cf403e8121029e1cdc0778cf30379085e08c89ad021e070c56982170dde2be41bc83850efa1cac12cc53b08be1bd419d849715e23ecc500421786c60d845008ef51535070e4b08119135a043c377839715f2290c078811f21cd05c6392872b1f660cec578411f8e921ca40908ae0821f26b408c896115d60964372839315a6047c15c837f153629d43778af90bfe043c521853501e2439c3a4870d227e189c8ac410f8dde2be453a82b9153607ac23e8a01176e02dc29887390e7e1cf47a187a10e6e2f0c30586510c4e18bc89f8217021e2aec0a681c2823f26b44b0839315a609643728aeb0232047c521837702e22be429a844f01e2203403e8ae082e314e4371862701e214cc16c411f935a25841c98ad315d6047c5008bb7016e1cfc394857715c1047e08c853b135a25841c98ad304b21b94575847d092e3bc41088a9b02e21124077818501722aec08f830f0e4e1cdc7948ae08727096437284830725147e22780f10ae1096608c89610b3a2b4c12c8a430a3e0ae454d8a750dde457c57c451f8b3a2b4c12c8a4306ee258408c86ef15f2147c5d08a9a84b326b44b0859d15a604640f5859f05722a6c377847d15f228041bc8b1f04b1167e4b0859d15a62bac08c859f140230c41bc86ef15f1167e4b08119135a2bac2ce8ad308fa3bc454d817101de02e455d844f061e1c3a2cecaeb023225845c88a01016e1bec25f80e91b09166e29887aa8b331b3c7be45978286008a090c07d0241001600287068b2b00143e34089800a02222c8c0050e09162e00287028503)) (q (ReplayFast.packedGroup 6 0x2da233fc7d318b519e65ae8a9e8cdf1134953466d889a2fca335c4571115199605c87108cc714940e945e78bce194a32fc32322fe0d1c64d423f8cf205dc11f465b8a4a316a30cc361152915ce1878fb303ee06d49318a39144a15cc5074395836a0e5220ac6e70c310e6e1bc841485cf11341cd42df85ce0b7a31dc51923750e9637383a480ff0d7c03f461d8006043a309c27f22ad10b6298842c8c1f0ddc3c44297864e2dba114c2970451183628a8812873f06c41cf426786e2099a303c52f18dd180e2288adc8bf70d8c4fb45d186c62e622e6c44d1595101e2928548875b2d7454640898b8e1b1c3cf81e707e203cc31487770cba1a0408f8805080e183404443ab84c20a7a08fc3ad0756047a2b9c4e10ae516de0a78aa48b4309d413d803f013116567108b2d1c8d0b2613f82c88b23168435d439b8a4a461a171c5fb01090b2612d82c905c60d6a164c2c904ba0e6a269c25b1f59122627b8fa889070ab413d439788e2113c1cb8098889f010401e84a4872f019c03591908007000c1cb91928833106426b41bf8d8206fc3614419a1f2134a037c1b71a110196037806504f50e5e37b800285ff3fd4693409b84fe009404d803f1db504f60f6813c85b32c1c77f42a188ce341a11dd00f165d07ee3518650837f16dc20c4199854216cc14d406384b606b481d400380c6000c37291ed006d055e2fd91bc80ff0d9c4f6406380c606fc22a852702ae01fc2bc8063000606fc03f86e5154e07ec23884e11dea27b416c899f033228c487387450e564a740a2823b0e65066628d847103d614fc0cc859485b311542ac41fb80c62a9c0df84550a4e2b3c0fd8cb113d908ee339866f02da17320fdcef500fd068e1bd839680ff0b64031807f14662b2c22d81bf02af28c45f390e680ff000c0318acb08b601fc0ab8371037e149c4f680b7242a06ec59f8acf09c209fc0d1823b1f0e43220dfc06305b22b620abc07f00c60b64565845b154e2b6429389ed254e2dca08dc5ff067246f203fc25303f6000c03182d9154e1154372811b0bfe113c56c852703762b3c56585490fa61f543d9873700fe2b1a08dc06314d101fe0a883a91686122418686690d261aea031c0030dce0b64031862300fe281c1b1811b02ae292c65187450e5607e40578ccd14f1055e00186e705b2018c03f85790237281c29284551586046c31c8a4b19461d143958b690bae26c208dd2a70c3501fe77a806380061b9c16c806314962bbc22d85291931018e00182d90dce2bbc37281eb00fe0b141298a07176e02dc39f87a11786182c5cb806280ff000c37382d90a4a2bbc22d8ac306be01fc953803880ff0dd400186e705b214fc0f58aef0dca06fc11b868504fe3c9c14e8ccf023601fc06d82ff0b2215f412385ff02ad06fe29281fb00061b9c16c8ac3090626c4187853f08b62bd40a885490faa1cdc0df42d980061b948f6406382da095a001c00312a6018c16c85790c4609fc8688b97058a05b467142d988aa018c2a2800f08ce2ffc78d425784fe0dc414e8c430ca208ec16c40038006018c1628b9702da095c2e6c6230c3a19442f9808484af0b145cb816d193a042e32b86550be60732001c063172e1ba412b810b058a05b400186230af21874868928f010a02bc2f990a1089215343e9872b1dc22452001c063172e0b140b6837104ae087c160831d20a207bc93680028ae70cc42b9410b8ba21734031810b0c46181c868410b821611143e9872b0c05181e0578b891dc117462e684450fa61cac77080af04fe018c1b88c630345173603182570b9a17441b8862304fe0a7411892bd136517462e6857900c5173612b92bd1376018c1628257088a1f4c3cf837104fe2e5c0b682b30346310c11d860b174a02bc5c089f68b3f0b04349831d18e10d7685e8ace80c7018c4a9806306ba167622889588b2b167c2ce453d88a2251a1aec25700c60d74294854d0fa23c0477581850fba1e043e9872b24b20ddc29e835f0482227418685cd1dda05142ca81db120117360778701120d14f60c2890b06c63bb444e81450b2a0c340da81db11f50d7612b8063129a0d74292854d0fa61cac7768b69028a165429e88f506522dea2cac4e109d2144229ec53d08e248a229ec5110332174481b435da43a2412031c45500c613842a28257243a0a2429c853d0c260d7229ec63b15b10d7629c863d257a149c2a687d30e5633fc31389bb176e0d7451d453989c211c429e868b162e1ba436e8f1d09a5018e22a8257243a17342748c870a72183c2a787d30e5618f467f860700c6189c95e854508ce188c4dd8ee1015e045414f911104fe0acc79785951afe34bc32685ea8a7313a43078e810d6614e431e8ce119fd18f695e8a4a8a733a0435a8e4b09d202846eb854f0fa61cac3e88f010a7237ec0da92bd12f1184e23383f90c46184a1aec62306ba09fc85085ff21c2338c14f45cd851217341fc86230c2639da307c60f0c7725f451845cd8a8a17322cec4e10b3a405231cc47109c248a22cec4e10d1e1672316cad1155242f44f7462582aa1cea30dcac315ea42f450346198a4e496a031cb6b00c60d8c4f24617a2220a7a309ce8b1d0a19343228e831d0e2f5c3f987e9101d184656289e9217a2a82307c9a1155223244f74607946e042c4f94603976e28ea29cc1850a7220c44dd8a3112f2) (ReplayFast.packedGroup 6 0x1e04303800707fa0e1c187802b14c50e1e016800708060224083810f08b6181c2a787dd0f020b9c1fe82eb870e0ae417543fd944228ac18782b9070d0b9e01684030112041c087845b0a9e1f447a18607034e001c17383fd14f10b9e50a861305ce4562201c089005a001c0d38af90a46152c3e88f01251a100c491802b1269100e21d8a4a834f001c5038007005a02240d38af90a46152c3e9872b000e19e2175c02b14ad069e0d38af9140e0d8c291854b0fa61cac0fc80af0fa23c0494682c114960dc413f858f17b1069e0d38a070a461a2a0d3cabd1406198c5b44007811200b420181a705d6172c58787dd0f02041c087845b0aea0b041b981e9082a19f4303831d000e1aa2175c02d034e2c3c3e9872b176e116c20a867d0aea100c1758b15137d0bae1338402834f100c01682eb118e19f458a8932800f435c0d081a71f6e08bc17691ad1f8e001c16f42eb880600b417585330cfe231c33e84d1162a10ec509467f96061f4c39588c70cfa19fc5ae8b15139519fe463867d162a2952299c403005a0224463867d162a29d2140c28121ad0bae201802d01120bac26885330cfe094c490467f96061f4c160872b06e22454499831d1dda08c477d453385d613441bc919d0c4e097c29942eb92c2149c123867f0e560b041b88a7504620c6417581451dda2802201c02d0112100c58187dd0f0216b42688a61005628a230cd15914c1100e22685270a9a1f743c085ad157500b610c802d15b1069616083191976092c585402d8112069410c810f09a228c4534802b864e0954015802d22ae100c880457792722d7448643fd8aee00b430942c984fe0b242cc8621039a05b468043c9827a05fa164c27f06ea07a4793829d199e0324164835b055e040c1e441f58f661cac234814f03ea488c1fe8484834b02240d286190d2a10ee07f8d65149e13dc1a0843b034209943fd812d007a07fa34acd6d15b235b42688a308c3335b456945c389e63a2a0d2c089034a0eb610c89ec834b086456a81a5075a21cc3e9872b16ba2a2a1d6c317151106960d280ff03d609fc7a88ad310e61f4c3958b690b862a9a0d2c1a515a621cc3e887d31e021cac93888b30759069656988730fa21f4c0d28c7315b1170e5cb8371179e05b2268c37b14b106963958a310dee14341978694811302240d289a484cf087c1ac8266834b02243758c8701121b740d2800309a2018c3768aef0a4e0de430c80210b862e6230cc6dd011213440318aef06f2069400186ed0c320c3c4a492bd1449186629283830f561dec3bf8f010ef2153422a84330c2a247a0d2cc870349170e1878a5a834b13442e180638d2607a41b9831d04d60b0416283a300c63edc04281a5045e403482a802305da0a1416f45c381121bc436e861915de35ac2938ab3061e16b43d5877b0efe3c043bc8a3b0b861852378c24709a11bb61b0835f14fd134604486dd0dda134437286e723da27e2268c6dd09a2022437689110006275426d921d13711bb604484d100061b7407486ed0dca1b9c8f6895d16f22a5a376c4d101121b741ca921d0006247c9068a1a89a3022426886eb8dca47b436e86e18dce2bba1cac3630a520ddc2a58b99072a498a268cd6b09a11b7604485fb84322b2a268c219190e022434984d1147a2b344fc8377163e498c55a8573830a0e8a268cacb0bf627dc3498b0306f21f4c3ee872b0f0215cc3ce44c989a2132435c468f8dba2a7a32fcfcb14dd06ae8f48926804306ac0104089a43a0222170c31f05c10226044868f12f105860b981610cbd1a3e643808913621a3c04486e10376113429486e51e8a15243e9872b0dc726445ae89708dc314340dd46bf85720d84535468f8d1e02244d88089089a0dec294854d0f961f443ee867d0f023c04418818518e60e8c865899f1ff21afa347c08913621bdc7a285290d1e2644226854d0fa6499c4b8468f8a5209fc34746df8a8a102a36ec6e715151b5e28880a11add1b3612a82788d7f0c341cd41d3920a02f448d408981121b948f686bf0112074c2ac8529066d1afe04481d30ab21f4478085450a521afc1bb820b01de1c0420546bf8d261f44780854515b220c40c28cb908150226044865a8d5328245108b150d7d0b9e07782e681131aa43ee878101121a4c6438a4b0b5a28a4362cb1514251afe2d68a16848f07a41ba827f01aa2c9c10f8b45033216640fe81cd009222f412346a98112074c518468182e605860b085c781f203f4011418784aa41d48ab408983a602242948693030e316a0c4c0270591061e1bb87d10fba3c043c08eeb0482061465c83a314c102262948c5b190e2b643e884af18e61f4440a91d71626171c7808831030e062430a86c70a521f4c0f383f1089a1eb432e8681100a1dd454588b50111197e15a922104b602fa2acca310dce292a133c31d04cd0eb61d689ee83a735b40e943058c8a0ad20e9c30513760c140e986e5065e1bb45258a29089a1562182c65f0dda1a4c191838b068e0c1412a8a788cbf0dec32f869306460e2c1a38307030a19ac4f9465f83a61b94197850d0d260c8c1c58347060e061441887450e562da45ae8a8283a7197c4dd852522ba074c514465f8dda197c503915d0a521bb4345cac3241e2da232fc5290dee197c34542e78c4e0b9a34acb6916ba285a347d14f0d171f4462d41d383a6))) (q (q (ReplayFast.packedGroup 6 0x11ac38d871d0e4617b2112c2c103d60dcc11287279f6e08ba131c6ad05e1031e06382628b530d3c1a485a88e4b0d3c1a48fc68b5316a45f6406f836a01ba244cfc7205d085624482148e431cac39045c588aa1712391c4490c9a153c235809f1d061f4c7358d2707c21cac38e472192ce260c5ae897a86330c64880471d930229945368fb313891c6e2a28455126224aa131c28520f102060408c4b044e41cc131471988aa24020c1c8070e8e1cdc3a287b3030619a633e84af0a8a44ac8fa830d0cd21bee27986bc843b2bd437d8a06811f023c10e471192421c4450f47178caa195c38ac5f301c51c4690689ba8e1f1b7434744838bfe120c32b453188ba1522149c2c106e6059c8e982930a610046234920100224672383c70716f91c2625a80108e0f1d0c20347058f523b3a381c3c71db100a613a8029249114f622a853c8ca708e471842ad855a194a25cc45113d110b60f28469003e10b425c46ff88a22b1a37dc8e3153d1be604a91bf0dae46ac8f885ff055a179a378c46301b247c414c40079566001c4cd46ed89e61b0a375c3b71f99058e0d081628dbb05f420546db866e26c236bc46323a119b61be86e50cda102a354c6e706f2237a34aca07153e3b3c4b2468b8d0e3f2233fc6e7158519e633b8fe6880f1154203429988c6036431182990d9103ae09a812d08c603aa337c46301ae04ca336c463064e17fc7e581d10d7519ae37486350cad18ae2718b7a8c53118c7f84597811e073c2cb45fb80960efa2e5c13b1f810a8e60582a283871e7c0e145339f1a396a298c1d7012a3be227ac5811ec503e607c9220897f0b1c0ae919a890f40a4418434188c6121a152c25501fe0a941a08a4f22ae06841428023012204b409a80452485061e1bd8f01102a185441880ef030a47f46688186890f0d0410781330342031a219c4f501090e46819830a870702542ff922e82d72e7c1c1410d821a076206ac27f17ba0dd409080d503fa05ac0ac85c686d705940ff433589de47ac0b4829303b50876045802282d70254096415b82b605ac011421b864a44020fdc21b043a1dca0e1c3f10896070a0d1c52b07e2112c63f4031935e00c425f8031135e068c71683351305068e335915d17220dac074853303f625a447c85cb0346262a0fdcb9106d614cc33580e912e20e445c8848712f23bc407781fa87230da41bd8cc3120107ee37d8d851c5a2d7439f87a106d214c45408bc30c4e1b4c30581fb00010dae5c886fb23160e441b5856909d613944c191710dde26c4363843312f214d42fd443392d2262c4c68433131d17ee0f3896716ba1d0433645cb92d225d429d915d22ea02842fd448791ea14ec8ae91750dad0c7e18f8e2c806326bc0188487133d13d612a832702964582243c9a5090e13d44c44487890e19ac29a890101e2328c3a4870d227e189c8ac8988890f26248cb89710dea119425385ff112200d424344a78bf2188432c44878bfe1bd4193814b0d821aec27284eb0cd226b44d48469090e266c6288671094d00c64d789a50062267a28fc349050a2f52018c9910062147c15c89008a3f00c44c48901017219ac28f84f5805625e2236d241209d00c64d2899f00622642235c5cb079910ce377899322e225d429a81e70d8e11a417ac7952179047e6058f810cb100c617a866b06f21b1c8b8897110a225e40f28b5d017a14d439c873f0e823c0440a87a1106218540c28059006213e427b851513521e1c1f880f308d211b423589ad09ca135c33e86db0c5618a4219811e806303bc8b889790a6a25c40f286c708ca00c44d683f109ea11a425a84b313521b6c275862708663b647f282b48cdb261c61589848cd71bbc4d8466384ca080a17ac51908ca1bd42b28537135a268c22583c71cd222a42c082f48813447c148411f823e10222fdc98b222e2632151c3c305450bd67b182f524b9172e45485808b1f25ac4ce8155132916062ec92b888033ae46cc84011d8514ce29980b9016e25a2299c8f3017a23e223fc2331de50cde17686e523820baa176c33705d9100e15c928087fb49fc5d481ae85db001c04483fd15d621cc3e88f0105d90ff615882ea870f0e1c4ef815113e90e1e0a6814f155d0cde41482ea85db28ec9468aca85d7001c57782ed0dce1b9417580071e8a2b2a176c00715de001c19b800701122bac2688a3a85d70bac00386e105d6001c4fb82ed066f00ac53842ed872a28ea175c0070bf507d654a8ecf12b5001e8e1800703ea02243738af905d6292c2a2802b1fed0bae226860685030a0434742e783160dec44542c98dca456a0fac1f508fe001a141c02b081507d60fa828314d200ac16442df86f62b62164c089000e07d414182eb15a50a0e2c1800683eb07d4003808904322b5434789ed050319bc5ae41f583ea001c8be8ad883eb022400382e722fa2b4c56a81f5047b0dd40f582c883eb27b419b866d154e1f4c0fa8acf0cee0dc40f5831d058246b47e382ed050608f416f814b05010b9e044800705ce1434175c55915b2062c1bd866b158d0b9e2868ad2834f189c8f24007a386001a0d2c58113c205444fd402d8c6a097a003c2e7005a100c0448107021e116c2a787dd0f02181c0d381e9000e0e1c16083731f6e292c175830d14f206941428fc3004e08bc176438785ce00b42018089020e043c22d854f0fba) (ReplayFast.packedGroup 6 0x105433e8093149906ae02c83a5118e0c3433e81aa847301640f1872b0fa61114439810f004224d20f1d0bd129e3b3c5424093864a47a200fc2ab242a043c04989ed0a4a152c0cb84690fa21eec40a8a0702ee19f436a9255085e007a0bbc3211095024e155805902ee0d7c049890913b611540ebcb6b005608aa049c059055605dc1af81970a4a152c3ee878101260de4463839b05b619f418681c3a3d2241a049d21b0202065c4e690f701260c9426781d703be012414b4177939e242c4f3857508aa242a0b7c8450c1103e632280f882cf070c3e940e38fa61cac1354059804a01642548cd5047213bc33b816f15fa1ccc23980e280b30164012814382ce0dcc0f482c10e4e0bba058c31b052501660a18059143e016401289d9065a2a2c94b80b102ee2a7a0bdc44d152905de1bb85290273176c2a540b180b200941968a8b06ee498c0c2888680b3050c02c89bb00b209240a1802512420cb451880b102f6292a058c6350a4a152c3e9872b16ba05dc51d405980b202c205dc6350dd21952058c5290a961f447808025065a27b49008eeb01de061418c89ca80b314a42a587d30e564a140a29299016202ec1b487d11e02079c166802503620ccc16283772402174477580ef00b204e40f183110ede162c47686c71005078e3748b930e260d3c1a48287201a078a162c025065a14a42a587d30e562d743e88f01159e2b2c1628ad905be1852162cc8705890b7e077833c858b009419685290a961f443dd81e715a611a444381850976498c8f38343086e4272135cb5d14e10926124826b22ba4af4545426b849214a490891c304d50a0e4be8a8c84d74574128d2bd12fa27ba124c143137648340a18a1e84570ae44df42238cca498450d421580da207a0adc9cb14aa48344994143804a0b040cb824906363e6c787921b0a0204040ad81db03ae050c267803f16bd0636439846920bd04662bb895081a70cb4012c2672386009406983370429040e39c86e3134900968e180d3066e0092071c16d05820c74135818d01c6211487740d3a2ba034c08186e5023206ea081c1030dd2046210ec1e70a961f44780837b233a1f3c30a87091061040e0698025804a14942a587d112f2040c4d8418384462b3a069c22b0dca00948ae80d302ea42a40a281190ab2018c10e86e706ee2bd40c1833e843b00948ae81752152051437281190ab2018c5678ad305be060a069d15d04561b942a282510a52034c33b821d02320a0c3738377067e201c3a2872b0cda1a52141d15d0456094429480d3043a2b4c1128ad908a20b9a10ec5390cf208fc3478145044a4a1422892a681a7094411586e501a60a0c373833f0c0e4a3422487450e560b1410e433f821e2be423182c58c6a2fa438b428384560944069915d0506470c0c585290dca08fc3478acf029e238c39c873d0f761cdc3da86691e3d0a0e8ae8ad281a74574643868f01a61b9c10e87391e02167c77540d38dca4574643823f058a14a456788e30e561f4c2a48449063a09ac069869301c61aec2fc833e84a300948ae822b0dca156408cc6350e262fa434480e30c6e0464168422b84560e8c1ca828307ea42a41ca83f506ee480493180ef030a41cc12882c1063a46d21fad1c3140d0a0e11583a307ea42a41bb88c72402498c33e80ef030a41cc141825087eb0e5408e89ca874745741d183b9a3862b621d1c22b06f61f3c931867d0ae50cf62a587d30e56484494c8953065f02bc19e428384b616d2115c0250456092e8e18a4a845700948ae8a3102f7231c33e86c482ef1ba45f484630e2d040e160817a818f3ec49254025804a031c8ae88290af204ca063c31d004a040c414817722ba06ec17580ff0cee031a112cac70dce2b9210ad15d037505de01281031052457401b868f0a4a11540b18175047d058e3828548820700948ae810302ed04ce19b81ba8207040c01286e50a8a118c6b58133042a0cc40b14215804a1b940818d6b00ae118c07f8545063a04cc10a82b30c5e1bec0e8814b0bf21962099c6750ce205b438b4103804a1b941128133020608ac012813301de457441481bb0d1e00dc2928455047e4a5c3f28c5705722b3a11fca070dce27b2112c32f02ed088e3738af4837706ec4d84177866e06ec41486da82c717fc3764133804a1b94197854521220a0a069c26b0cea19c4117884501c605b48774025804a0bb40158988804b0c740698024818f04cc06340d38cee0b04135816301a6089c7838501099e092c14283f524420abc31783010cce1104071818d0c8a1baa069c51b077205dc06984ab08e6038a063c0ff0582058c82c80c7004504ce28d83b902ee08fc39280d3095611cc3dc40d3877205dc80d850881031a7c5ed4025805600941768988804b00ac040805701fe15e4111831d01a6027483b926f0049034e23180d30265088e04080ff08c604d210ac34f0692304c2448ff316620852040c02b0102088c2a285c28103088c2bc915d0102027c7228d2f0e36153c3e9872b0e461c7403e92ab057225fa111c2250af20b0418e84c50bf21a6c32086470c9a1a9c1d185a9034243bc111818d2036199c27c91a6898b13142bc915d09e6027c08785230a961f4c39587230bda341c7f18bd289e715142794723924a24bc48388e311ed13ce27987228bdb043c29185450a961f4c395915d09e6)) (q (ReplayFast.packedGroup 6 0x3b600c80ef00b20654169852906ee082c780874b0ef620740cb8909139e0d7c1c2822b01da470c4ed419786c22e7448380ed2386245a0cac383139503b68eb86270769038e37484630c6a1c4c34187168033470c00c40bb803e248200cc01f0032038c07680bb02ef254c906828281db243412889b681c7007c00c80e306c603b40bb92bd128105de510891b06f211544048b6b0c4e47f450640ed81c603b400c8059257a14a40bb81950b3a05720cad2bd12c905de95e894c82bb07942a687d30fba1cac3c08eed032e3b82076c0e3241a007c00c892081c7007c00c80e3121226d44be89da81c7006407184db00322452071c01f120a15544de40bb9432483448e40198176038c00c40bb817603b40ae801f14662a2c2e6854d0fa61cac5ae8aca82bb02ec4f640ed817603b45458463003e28cc37f854d0fa61cac14b40ed81da02ec4f7837b00b202ec23184b9138605dc40440ed83ee02ee00c80bb01c72e4c143863509de03b4374850109ee0b442fc922b0ca102ee05d815d032a038c54a865b0fa23c04775818504362952071c529062e2b7429482130706038a0cac0bb0386057600f8059049228a450f852502ba114451b415d8a9a1f4c3ee87810e563b8477681e516ba065c51e40bb88c602ec0ae41778c4e05da0aec1d7032a14a4231815c83f3114463341958032075c23184ef03f20ddc29492630a9606143e887dd0f02175c0ca89d683f312bc23583770a52498c2a581850fa21f743c081dd032a274a0eec4510e05075e231801f0a4a09240eb872b0fa6153443984510bae28d20bbc26b073900660bb8acf02ee006402c81f70a52152c3e9872b03ba27b200cc17703ee14a42a587d30e5601644f690bd14f64a64057805908c60e74314817714f607dc294854b0fa61cac00c876b08a218420fbc01f146107760fc829282ef00640bb81c303ba07dc11cc38314e502ee5c982870c6a19ac37480bb0b4e0b420fbc529241e42f20eec1c300b20d8c1bb85290ba2498c2a5830d030a1f4c39581f7028a077404a8a608387070c1bb9263030a086c4df41c383863c0411c41c3838608e63e88b8c838714a40e1854a832b0d840ca41c39dd606141b087dd0f02227418691c30385065644e830d038505de00f8177047209320bbc01f057d006600f80590032065416f81770a520b162a587d30e560b120bbca2302ee1cac3e984e910e628ba16fc19513d90b160fc8a87052742f453d41f996ba4a1456481551545065600c819523860b141bb852906be2e647f7854b0fa61cac3bc81e7052642f40fb81f9059e0b7c1c18a5285bf2d741458ae90d8e0d12149c293058b14a402c82c505be0b9e02c8a8285bf152c3e9872b16ba2aca162c05913c9065600c801f057e0b140ca82d3803e26ea162c01f04920b141698a390a961f743a08b5d14390b1685e872b0fa621cc58184e914890afe02c8a28852f33f494c4019a386006211cc9bb032b1efc3e9872b217a2fe45084019803e016400c81951466152c3e887d31e022054395862d047213740bb4239902a3c0402c84dd1445065600c8449032a09342948239003211240ca824d05270ddc294835f0a962e6493187d1061a06140e1c21b038509ae8df85ff0bcd093600f824914962c0c3e9872b217a28fa124c01f070626ca0cac01f032a14a40ae83770a5201644e789e70a960d842ed419580b228ac1bc8195233908e62a587d30e5608e20aec54b0fa61cac0eb401988c6153c3e9872b0032057412490bd03e602bc1ce8a6684931b5c4e1415d8a9e1f4c395846302ba08e667e81f282bb0d7c2a787dd0f02057444e830d0fa23c0477581852202070a0f1cb2d0b49070e86589cc82bb153c3ee87810fa6007c0ae86d71365006602c854f0fa61cac231801913ba29ec19792988033153c3e9872b003e070c00c81d799fa3b8200cc3770a52153c3e88059139e279c1b080191731070e02c8a2b19fe065631391fd141505de4db90bd1459057639581e5217a07cc94e8a1d032e290208ccc971e9d007e414801f0556078a05ec4ef02d214747ff84a50ce63b5200fc01f017a05a42778176817b057405e811908aa0aac226893c8233046490680bd02ba1134155845112ad046605e84550556057405e844d122102f608c80bd02ba148c1558195055601645418941076600ac528419580b2250c54b8a850762153208cc0bd13b60aac484918f00b2273c4e8835f03ad02f68c78523032a482c0f2815d0556016405e854d0fa61f74395878102322d749429299032e257205ed20b1292251405e92091dc106568c7819513da15d450341958556065448b419786ca1b1c1bc82bf20320e6a0cac2ab121a105419481970cfa070a0aec01f0a3613bc0cb8f0f065214040ef844f099e05740ed418f849a1b0a00fc01f02b73c3c0cb832902b613dc0b2923b03fd05de194923682e348e40adcf0f032e05c2056cd65149e03fc27b8503032a063c13280ad06d6008a00fc82902b6007c0bb920d153105de00f82ab005624ba0adc9ff003f0aac00f815b02ee42f439587d310e6078e90a810e82ef078c29392150472065c0bb867d021e149c4398f3d085908e602c8945242229ea0f1d21500b2078c39587d3035721cc087415b803e0aac0cb8239035642f439c8815168219f4049815a835701640d586a908aa) (q (ReplayFast.packedGroup 6 0x1b1c3bb87a70f7a11a40d183c70da64952071c0e301da1b947a280f381662a9a076c2cd01c6024c3728f4501fd038e059867f0126035c05686e51e8a0c3c37380930a461b942a2855903164a3423187490e8e1c3439b81c11fee01ec2ff81310cae2b94077862708a2111a056c6e51e8a02b466580d90265030607180c101e603b40598a2909a22b0a07dc9e5072a28a2076c02d01e603b402c80f580562982079c0e3018200b407a91c701b203cc01680f5238e0b3407d80ff81aa29a207dc571018103d606088d9075a030446c830f06be05ec50340f395b210d452540c184320314012899b0182038e071802c81830314060899e81ab3bd42ff8255064e09d40148b2d17c5030606080c506be26c44bc80d50fa221ca076c0ff0c2603b206cc0ff0cdd030601680ff0681022e23180d90c461b2414c826f026d00b601682b1018100b60608d6d018200b404580c51362022c2868103229e0d241c540c1a3860304062808b13610306062808b133e0314012802d0a52022c060899706be045a060c0c50116022406089ac81ab432c186817a818300b4226837b0d8e14a40f3854d0f960fc43e887ad1e0212d4775402d84320354060802d01ab0314079402d818a00940038ccb005a03fc062808b133e022404589ad0a46035407a808b0db605744c840d5811625b406a865b0c4e1f4c8fe8720805b0314045825f005a189c4cf808b01ea022c67f89b081ab25cc06a8cfe81eb11344d240f3811625e206ac44d12d903168c7801101ea03cc29480c50b9a15343e8801104fe470c8a78ad8818b004407a80f3018a113430140c581aa14a42a687dd0f023e94186925901de031400840f78386227207ac62301b2118c0768d690bfe0ab41ce40f385560652068c4ef026a04dc07b80fb01a2090c086401f8a4e007a002c43901ea03cc3d68005096a197423740d58022035400889cb012a05f46b48217067208d42ff86f1202e0efc2f589f281db188c36480ed01b243420cbc3391d79063688f82a281db0a6431440c1855610ea05dc5c5006102c649d80b0816706c4012409383620baa045c1b105d9006e0f6801a810747c413691d08023463c008401fa29e225a00cc0f1010500460088a8b0032022c008801f146229a4294895308b615343e891c3030e2b6200cc0110182006404980bb159e00640608093017613a4045801100b22b1c22b83a91cee396c745864b165a1022049c0190022024c567816909de234453440938116004402c8aa715a60ca404983a9158d024e43987d30f6611a402c818d090a0b5416b8594811700440608aca802300440608a950cb6004404580591ff20ddc29487d10fba3c043c08eeb041622740c280ef061a440452a408b803e287c008c0ed01261afc294808b018200442e4877e8023024c04580ed00221afc0598c8712c902ce0498361113a0c34076844d0355024e008801f1426067c3498092811703b400880c10032065c274808b06720294260819d04ca02ca045c4e906c2067c0458a7306ee14a453783a90a6607d2045c16909c611c4100903503b607641a380c30116165a0cbc011003e065c27480a51425065e0cf801082f7149c0bd40ed8182007c51d83772402498c0778185043629c205dc169170640d402385b8802302ec00886e90e2618d43448e99079a39d421f92008177007c0ca80ed12410046008801f0182136c525837905b61dfc3bc8b0f1475004600881d7017500460cb801083eb498c5cc8185215d065e0bb80188023007c94880c1032e004457c8361022f0ddc09c4011802207d411c86c703ce045c43941f586ee480493180ef030a086c53c401195de0044573417786520cd2060d1c3003e05dc51980c112a607d422a854c83eb254c3e88f0115b2439c518417783ee07d40bb8a7d152107de0fa8177003e1f447808ca3143d07d60bb80c1128105de0bb84db02ee03041bb852906c22e649319201061a061407791011265075e4b2859d065206ae8658c7880231b1c1bb852903ce00420bdc379173105de00f80c1017603b622a85750495030600c802f8ea20d245bf81592472035c2e390790046022c0964019803209c4076802f0a4a030402c82c481db470c0bd802f018205dc076417b81c6006600c802f01da03bc56c837b0dfe173a076c02f03ed030601789ec814b025491f402f803203bc076802f014a14a41bb820b0e8a1cac0bd8b5d018207d20bdc0ed014a14a400c80ef06ee082c780877b1f4a0c343a2872b1dda05143e892bd005e016449b90bd127e18ac0d540c1814a007c01780ed0a520064077837704163c043bd8fa50e8a1cac7768ee106c60e1492c81e500b2336c145828d015e1124920853d059e1bf4115924917c1029600f8711005f03b400c8197005e14a4077837704163c043bd874b0e8a49640bd837706c60e147d2872b1dc23bb40f2805916ba0a2c05290bd059e0d143638aef04e22b9a052c451155500be1fc852901de0ddc10587450e563bb4780877b1f4a3b840178363070a1d2c08381e503ae0b9c16782bd0ece1c7c06080a50425075e1bb83630a5203bc1058f010ef60e147d287450e563bb4770874b24b2079414581d7059e084e1a286c7042508ae2128b2d187d084e071838314f1075e02c84511559070e3bf87790a9506460c884be832f007c0cac3831425) (ReplayFast.packedGroup 6 0x1444908898c80cb0de41af80250006231c0bd919d0cfa0c3418781a712cd00ce8e1800311b200ca029c0252386000c4f78955241a2a32019c0ff135500be01289ca805b000c6b38010804b009401680b300a6022401780331ff6470c04980d901a2149c0328a288113034401691c3004a024c77a8053016602242aa8a8281a3014c01280b30177470c5614089804a014c059894c80cb0dec001813880a7470c012809300a603640168ef5000615c418780bd0a4a470c0018a9f0806152a029c053005a0094125852706f20342029c02d00060094294830f06be03da016cd6d005900ce0698024805b00b429380030a961f445348187005628c2016cd6d07710096029806500660de40168025020e000c4c882db0efe1de438c80330006149c2a64065805a35b44cf40538066149c0168025020e000c13f8ef5047a02ec2a687d1229e014c2868976806703ec016c025005a05c4032817700060044019805386f209fc1ba810703d2000c04488090c4e45640298ce300162e940cc8bd082ef000c008803314ba28c20b8c02d00060044019824a805b0194016802482c7032406a402d800625f401640d584fe16640b68052805b000c95e802c80a709fc2cc8f2f04ba06240e6829c805b079c0a1800323862e2c22a80f1088a0d0c10387d1005a0fc452e8acc805b3d0c29187ad0966014a012c00302c60314016802501aa26220b3c0c501f5058e4808003002200cc4908143017a1b1c29180030439050e0018011018a1872098c7d30fba1cac3c08b690b5a27b208ac971217a26a207fc00316c242f2068c35f01a103ee8e189b081a7470c77a809281a3000c2a340bda3862592045c00301f6266a044c4550bdd01960018ef5002100de9068a82805f000c8e3802c8007470c04580d302ee000c068802f017a15640f580370dca02241b8827f172e094c5e7823f02da02dc03282568113022c8e1852500060344017802501a62bf40c1803702ee1a3c05c80890449034e0458003238603440178025017a156401b857902e20702032c60b00c902f606984550179034e8e1808b0006034406982670d1d034e05e808b0006470c06880250a52058c0a1823e817b470c045802f006d022e0698003017a000c0458d6d0356279205ec50d1505022e001802f129902260b3853080cb2e0464584068007470c00180890306022c2a2802f006e101c3ea840b0e6e17fc8e181bb02a200bc01b8225168601f418681bd030a095488080650b41022e04491c30006060c11280bd005e151407f855902e24854045846703f2043a07fc02f2386022401b84070fa23c0465190e715b102f601791c3006e1174098823e81131b942b486e51e8a463c00189cb0a4a00bc044871b17e5000e8e1802f0006147408a8037017a06ec112807d01fe043c23884e1032a14fc1cb8d26832b06ec112802f006e01f42ac80f11a4e36dc227904e81ff04548e180bd0376065c01780370e0e00ac2ac40bd822a000c28e81c306ea3bd40ca80c9017a03fc23a82210409070e27782cd0dca09640cbd1c3022a1b7a0bbc6e1159504562c18003a38600bc08a837d006e08fc0e1861d02ee00bc30e84ef005e000c2a2837d044a11ac1e38eab06fe065c20541a3a43a043a08ad1c3005e070c30e917d006e08fc08a817782ee06ea08ad1c3005e00dc27781151596068c5b94115a38600bc01b861d0006188c112845508d60f1c2038eab0fa61f5c395879b03e64a740578115028a0fac1d381188383070411f41c3a3860b2411f802f006e070634781ab9d9e068e3d48406832b1474927417788aa05da0bec067035d05de2918bf282bb0f348bd85870b2102264b889a3011226a2017c219005d04ce2ff8fcb04aa00a2076c19323b2008a044c451196100be8e1802f0dca03b4044802f2386175c07641318a4a32c2044c08908c603fc2ff8fcb0cae045e01a861f0c6610ca086cf6d1ab903fe8e186de81db2b4c3738af8805f086401740e38b1e040c2db408b9eca454c038820e805f470c0458025005e034633f8aa6805f148c8e1802f047e022c0dd80e317e5022e2a291c301161b74076408ba38600bc11f80ff06c61b9c372813109de043404580d115de15641128377005e08fc29184570a92222c3e981850e560e3c776410d8a8a470c07f86e7095e043408b8aee826303fc37391c3158600bc11f86e50306186c23481550e7a1ed424280ed01162bbc1d4822481db470c07f86e70a8a1b9408680ed15dd03fe8e1822501fe118c257846b03f1045e11284510dca022c231840b012a35a48df85ff1fca078a07fd1c3005e08fc2a28acb022e03fc5ae870e81ff1cac3e991c30a4603fa08bd1c3005e08fc5538117030613bc8e184af044a11ac473411783ca148c23490bd02aa1ce439e872b0f6a1f4c56c84850a921b1c1fd410da38600bc11f8523050103fe2a48457044903b607f840a81a3470c277802f047e148c25780d1089208941e385491cd61f4c5ba80ec81a313bc25780d120f607741124103829a05444f540ff88c6025436b8339090503b683d8f6500e204b2071c451044900be8e1802e815b02f48f5402f805e038c3728f45095e15140dd846b044a0f1c5918e4906723fda017c0e30dca3d140dd802f0dca3d1407181bb044a02b42ac81e701da05dc0c140ed95962b6423483f10a46))))) (q (q (q (ReplayFast.packedGroup 6 0x3c54010400d80062b5c056809b000602cc5658ad7015e28c40568ac708ca024c4cf84eb159e00343d887bb010202540c2901f15b102ce0018ad7015e1274518400d958e2b3c0068469075210a44f640af958e0f1c0018ad70a5e02b427886ef133e2b640c5836f00062b5c25d846909d62b3a056c003234a2b5a052c16d108a0aca006c0a500062b5c06b800d0a3202b48d48c6d055102b60018ad70a32035c2118503055102960018ad70a322b2c56791b915b202548fb8ad2801b2b1c05280ad001a254c5698009146249047b284531941003600180ad146202945698009001a002c56b851904ca10c440b8acf007a0594097899f01de062c8218ad9041a1d1c3858080814b000c56b85190a6e02942b040ad800613b456b40a58006139456b409b89ca2b4a04ac00315ae02548b88a30812b000c23483f107f214b43638ad703ce1ddc3de91af0062062c0408ac68127000c8d78ad6811b1b3c36880848117022c4df80b9138d022e05a80b714a1020e0018afa810314ac23486f280a7470c00191af00a62bb40018a7708c61be2029c00300a646bc55f8a0515f6000c57b8af308d21b1c0f2852d05e9014e001808109de46bc576846300a629da040c3f9235e000c2778a7700062b8c04a80a5237e17fc8a9810c80a7234404180a48043006408784e900a6000c56b8019021e13a402980210dd2006408791ed0043006408792150042006408784e9011a05a4627820123d62e0c0568347008e032c04580ed032601ac040869909b102360018a470006292404986e5011a17e404d40938006024a056c00315ae14e40518003153a2bec57682b90675028e0018a46813713a43498329033e1af4346867a8127328c780877b05b62a72046c6e51745022e91c81d91f6a032c0c940898152039a040c51d02d211c48f584e3089e16e426081db033a037203fc003153901c620b911e8043006408784e900a60064087827f02423bd41ba820109d2008411b8f27053a03241e1807108ce0202038c019021e064c26081df0046119c6bf808d18d6091421540218032043c77a837509d201c403f8159038e073c00385bd040608cc01082a080ff04841ba838903fa157c2de40718032043c090827f06ea080427484c100e2032415d81fd0b7a07140038f2703322f4c3258649047501c62748193004613640ef83cb0625019619c8059800629da029c53708c100de0018ae28043067403884d8803300648f080208033016400c86f50c761404278856708be02b42b785210a3209cc4e084af0652096401b805314e611a40328e5b075229c2032d1cd146e2b7457290e703ce2eba02cc019007313c41ba80a3044200e2029c95912be256c1e383a91d8d00e6194819b0136077a00cca5d003100de1e685d302b900b68ac8255023605b200cc003005a00144b1800306f214b40ad8a4700322a7415c8a77005f000c2ff922f15c601ec62a401980063bd45768ca30e921c3400c8ae2805b000c8e18afa804b000c195402180060f4a008c003157d001e0018962800b2b5c001c003000a099c02c40058432001c00880051ad6000c0608aba802300140018007018a00940458011000a03ca008c003000e0014062899a800f00840038005000600dc0174007805a001401c861d0022000c4cd800709a2188c5148ccf016500e60088005004a2a9c07a808a8023000c0088d67005a000c0088005005e2a9c22a8cff0c4e1862017c005129900b600280ba8043001401289e4803f00ac53740058006007c0108527005a152c001852703ca0d9c3e887d30e5642f494e8153029200145b480c512f203046b589ac800b205478086c706f6185441891d7162607ec002402d843200842938003003e0314032802d0a950086001801f01260084001816680431fac5b4401f8432000c0178527003e00842a587d30e562da401c8379074a231c8ce830d0cfa189c8f289888073149c001854b0fa61cac5b4899e8043007c0178065004a27b200fc02f0006004413f807f0652007c1bc92bd118e467433e862723ca49441598f2f00a6284a00fc0210006004401c814310e61f4c277802f00fe0ecc395929d028a07cc057827f1596188c793801f053e04641a38a310eb242da03fc0030652254c1bc88c7233a19f431391e5126500e60018011005e009401c40538202107a01cc9cb22be00ac4dd402fa386000c0498039005e01fc30e810f00a6487431e407fa386000c46c89b0805f470c001890312aa00bc46c81a280730084049802500fe470c0018011028621cc3e9872b03e64a740578145017a13bc56c8039257a188c525829f023200ac16140338c5e10ca017d1c30006240c1ca8922805b0094098896a8043009400180330a4e152c3e9872b00422da408a80030066149c2a587d30e56008485e8011005a00bc1bc919d0c4e4564539402f800600cc293854b0fa61cac1ae8021805e043c0128033011201944f689cb071a00844dd402f804a00cc0448065005e27fa059c1eb04fe0db479b835b01be0334163822709a6008a017c0250006149c2a587d10f76205423489ed005e0b8425e8efc8113000c008808906f246743139159005d02260018011004a359c4f64033a386024c05980930066149404440b3828603fc57a4093804a0fd2044c61d02860094001854b0fa61cac5b4929d217a) (ReplayFast.packedGroup 6 0x75476942059a6e05ac75442018dca156c2b541fd9a4a05ac734412388ca46c4091856f15d62bc401081871cb107ee2ff81d6823f17ec24f857b023e004c7b141f99a4205fc69441f79a1e05c468541f59bae376c0b28d0883e707d40f9818302fe34fa0faceb31a7a062476041f39a72059475a41e7830639720f2ce1b0306384a0f1c6b704c5077e0b58e14839345ec8359153056d07060e0816702ee352a0e0cd5503063b320d8cd2f1cce05ac73a411f8afa0edc1fb40e583823492001c0e503621bd400140e5823e06c400184650362144400181c90aba03941c341c983be108469340e598163e0407281c883bf06c4001807d08ca14420eece671d02059c73a41d783ae077472e81671cd907760bf81711cad00de27b84f9006d076e7248e4702d2393a090d1cb04aa47f414388450242194432b85b3180907667608eb302d23aea0ebce691cb205a473c41d59ab605ac76f41d384fe3c6c1e441cf9d5e3a9c0b48eaa839729a415c8a5481f729a415c8a5503d6087c02c81cb01f611f44e58a6106c60c3c03e8734839700b44c440fb94d20ae452a8059005a041c13f898914e618e4275810f01f6027c03e81ba8393194405b805c838f37046e281691b8d071607b810e8033006408741c39a92059c6a941ad9da23b740b58d58815302a40d641c19cf2062472c415184f609f47f28150805b46048c7802c837b12dc69141bb81ee353a0d6c40f07ed06ae00483c0834f394469581b71c01068e27591a8822338942f88d1b022236b20cfc51900324624087419d8362027c03e8d048337176494541958ac619142b0406580ca072c0ea81cf234a104c0ca4197832e3a0a0cac6f5032a41ec0878b3b0d321a8c30681999d0610840cbce6b02d2396a0cad18909f216f48b28b2a812b13ec04a401f87da007a0c9c3ef003d06261f3801e830f112c00f418387ca007a0bfc3e3003d05ee1f0801e82ef0f7c00f417187ba007a0b5c3db003d05a61ec801e82cf0f5c00f416587d2007a07dcf6101f5037e16080de82bb09fc28f40e381c6163a072d11f01c904060e4810082b700344a94141899a05020acc37b02d5055e29a818682ab146440b803d0ff5054e0d680fd04b60e420a8d11100a105266948e79022236e208dc68508ed046629b811a80fb01f400f411788a6007a019c067006502be0ec80ae81e303c400f40fb9fca414c15740f7878e007a071c1b101c503c608c91ff1a720f7c75840df863a4a6a06ec6750ce20292069c0d3078103662f5801e80af45c4152805880a303dc00f40459aba007a010c3a9003f008400f403788321b02010c037063e29ba00fcac7003e2b943778036803f01143a48729003e28dc53785ff006e1bd402b895900422a4415c80f117822b7422f80d9022e2242022c01f146e015c8738958804300841338aac804301140108051146d0086010915f14dd01468c08036804300dc0228021230228da010c0dd21ce0df437280dd006e015c022802113e61d143958bb701f62b72022c05113e63bd4022405181be05241af8057006e28dc4d18051061e189456f414981be00dc37280fb06be015c1bc814881bf037c3728045006e03ee22f86230cbd01160228a6e81bf00dc4d180df08fa27ca06fc379163d037602b895880a30de4120877b102a0c3c29a843516260144307405780ae47e401b4057806e469406e803706f213ac07d8ae115be268c06f880700ae1d144f98f1918a503ee51b9171006d03768d7803680a3061433e8051021d015e556817500ae2b7457088d315bd02ce1e685870b0a02ca062c22303a6247a059cf65002600545b340af81f600c2037c3a100de0372053c919125e249c06f8928812b140c2b140038006029c05981550189000e00180af0129053e2f986910c6609742f1414995ba28dc661895882870efc96383bc8217129c0b6810a82731bdc2b48058822706c40f8814d022504c62c08312816b02d4018412f9ec23d8a05dc0a1091a45ba05ac0a105fd02b6046884880670b9404e402f8176025405a80ad090e2d72012c059000a00b404d802500220c3c12a83271c6e0ae403f9159117a055c019402d805e00b402c402fa386001401580a3010614d41bb807f057200bc02c402b80560162092c6270c6a166c0414103824a1162071c0e302062772092c3c500963c12090c5f505c5046e830856282333acc75d83db1a7904562ff809e817317cc2fc808c815f053c05740b7816e02e44ec410d8d8e020a080c4990b9503de07b85a5101612c207fcb5701ad03ee6ec8d27036637f207bc5a501ee0f941eb8d5081ef351c1ef8ec881eb1aac8b940f389f64212076c47108f205fa072cc0b0c2d037e18781510ff103761d08d110372372206cc45f0cb1035e5d58b1903662f22016c02d0d0e0e02069c5ab0b621962068c03707520302001c00313f900c60018030819b000c57640cb80062812062c003134d03060018af2817b000c57b40bb8006289a05ac003156102ce0018998815f000c55c40ad80062b02053c00312dd026e00189ae812b000c4f14045808a456445e862f0866013631091e2808b184c053804503d20dd4049804d01a901163098255008a0a545ad80a7024a44ba022c613014e456413f8093053a0134022816d01ca0b2c2e340938c16188400b80d481032c1c48740218a32)) (q (ReplayFast.packedGroup 6 0xd6003850509fa009c2b1850f06b2142c1004027806a010c0318027000e13c427580a109ca117c05c8465084241ec2888bc5177205a45de4027800e018c021803509e213ac050802706ae041c22f803105b20a6c5d68059070d018e003806309e2117c018807d1635018e0038043006a13c427580a108ca14445d64059816e2d42021c007006a009c1a982f308ca001c27884eb20ee001c81e84e508be02e48848062806b001c1ab84fd04060e2401a91e102ea057c272807108be02e4232805900862ea491880639eca036202cc00723c2027c5fb8b1b03123032021c3310452135201cc039000d00d600384eb000e13f41c4855d000a067c1c984e51eca001c27e820300e20e24021855d000a067c7ed8393207a00d406c403988be00c201ac3530d421adc183402f800e003c3728cd28057001c28c83750712001c8cb8375007201dc031802b04fe07a401a82fb05ee0974013808d00b213ac01786b10d6e47bc0414059800e11f48cb80391fc2043c7f28b3a806b001c23e8063232e00e403b8fe1006a0dd4798802b04fe097402c807f06a60c1c04685f90da23f9400780450dca021c3614059800e00ac8cb803904ba11f403180771fc20dd413f84eb005e47bc02c8353004e023418385f90d2e020e04985ba80b3001c8cb8375007207a40e980db00b101fe09e823300b101de12d802a80c7001c1ba85190712001c01591970072018c004807700e60e4c07684df1655018e003847f08f204ec34980070a6e139426b403584aa00aa017c00709d60dd4017804b01c21782015c00706ea14640158388805f001c275818c8057001c0178007232e00e41ba81e9006a00ac003803500a613ac0f483750c62058c02ccef3000d014e37a8006806b001c37a8007232e07a401c837500a6074c27580350a32080c95280c90ce60352029c007006a465c01c85190a16141402984eb01ea128a029c6d106a60c9c04b83931fb6052c185857b0bf21a943498f49008900d677a81e904fe0dd42cc8035039a09fc1ba8327216e0a7201ac57b077d00be06d8ef28057074c7ed843c8053349c735816b1cb5001e0038058804b1a1c8b04007804a0df48e18006804b00947ec815a802303dc70b400781060044003802b0146047402c40078022014c0658025000e1b94002831d016205d402c85ff006a018c11786ec802300940038011005e026a008c0530196020c0128011000e0034187820f0056028c02c8025000e0c9c12a81590dca001412385ff00523f2a029c025010600ac0518007001a07c41b1807f0022014c04d830f029a084c6e880a10d1605643728005021604cc02c4053804a001c0f8807f0bae014a03fc26700fe00940038005058200ac0518083063a01640ab8c9f162a1ce43728b5d1f960744066405b8082016a04ec1671a29009609c8024812339340db8dfc811f11a426340798382075202dc047026d015e83b903c809b24b4010892e800b1194002802f87060162002c465009a01fc2328057238608640028361005e1b94322808301460ed402c402f88ca118c02680bf005e1944549858d02420162017c46508c6015c8e18219005e02fc0868005018200c406680a3170a02f434980d101060d84317805b00f20c9c205407988ca118c10c80bf000a1aec360822f13e2085c723405b8c66189c092904b061a0c3c07786bb01ba0042017c05b0152016c04e81310d16053c052857d005e064405680f9011d00be02d809d0262053c34580a508ca01e48e1804d08c6016402b80310196041c12a91570e020244193841d069e2c2c3298185169201fc017814d022637346e78ddb1b560c3c3b240ad89de0ca40c7409d80b601e40268463025a4a4c27a809d01d6011c06c80a98c860ad4159825d069e0d241aa868b0bf202b204ec05b08ca0a148ab805880b702a41a782a7017e027402d85dd224502fe23285ff00b102a607e8465025e027432191cb00b10276094846300b609540df40798a3a01e4093868103fd01e603c9199055e0acc8ab862f013a02a4238812d019e030c2df80bf0959027628e812b23d607fc0b9809c8153015c23291c30a8614740f4820d025a0d34054902d04c901e628e81e92386015c231846506920d5c142828707ee054c0958127019e0e24106816104b6190c03c81c90a86123424f804482a70d24926407982a616fc2658078843b347c35b8d26809b013402dc46500b1013602686430c7e016c10e901708c6087c026864304430c9c13e421d82560eaa02dc05b009a190c10e41bf843e09da02dc1291f5901360df85ff044204ac026846301220efc1448129020e089471d8e6d1af639c46d9805b24a638bc1308e22844b08940b48b531cc10896746843f1b71088e6fc8dff02d237da110c1bf044217fc06c422188c60c9c11a8f6d0fb61d8c13e421f9eda03620dfd017037e0c9c8d141bf843e04ac02683130b0a161c83d916507a2405c628832704ea06fc90b86ba843f087c0948130843f405c326821d864e09ea068c0d10199086e77f86ca842f0044187809a84270c9c02c40fb81f601620a5c14b061503ee24e80fb07320162107c35f000903ee018821300b201f4083820f1ada03ec68e421380ae24ca107c5a300ce126c7918816841b14747e886628417145c7f5420789d61b0a0fec1fd1cb108161028ea483ab) (ReplayFast.packedGroup 6 0x3f5c0548ad2802b004c00381d6802701240318031000e013406c81db002605340da822280270014031809f00b240f402b803d00260054034839300e6042a026c0051fae02a408780870092018c01880070d42190c2ff80e1013e069c0d880010da603dc7248b2315b1012600380a900c601640268005021e015402d813b01b2190c32485ff042a06bc07d8f9700920492039cc5101cd016e02d8063000e00c40268055000a029c0dc81611a45016e003804d00aa03647238e4902d6087202ac087000a02a40318f9f013e002c17281eb00aa016c7c586051911016e0138083016e021c05480590172047202ac063000a0452026c063000e015402681fb013d013602a80a9009a2d240508138809b01540318031000e3f5c02c804d02de1acc86f805b03c602fc03780e3070e39242008b2102ce392a037cde31bbe059c6f0404d80aa01bc71e80071fae018c02c81d71bae1acc86f805b03ba078c05f804c80df01540038fd700c601640eb81750d66437c02d81dd03c602fc1bf80e31baa059c6e9405b807617fc8044055800e0144359807901e23f5c02a812b000e07f202ac17f06fe0032026c37f01c5010e0218d14803b064470c81651c29001e03980a900c6016400380ad003a013404d8031084201ba026c027010602dc17283c1077a15fc2068054803b001c0138083016e021c03980a900b208440b1815f081a04d2003c01d0142013402c8006809b016435981691f01001e00380410142084488886cd0005001e8d483bd01b603ac0034047808e012c05f401d80b2014c079801d0d5a1a8493a8f81008e01dc04984270a02199c38a401d80b6014c0268063018e0354023804100960074920810912010356029805901a50136054806305ca016493a91110152018c001804d1f3e09e202dc05900b6014c0694039873e00e2039c1ed03d6016488880a900c60354172817d035e49d41de807304f2026c00140d580c60ebc28384ff06a21d74183869d04b6051c04980d70071031e054805902b5027604e8e1103be345a04ec09d02ee060c70740a79ba637540b58d0880db03dc03e8d22805f04b4694401d805e0072026c2e506023c3435d402f805e2c440d981b902ee382a021cd1902e2345a017c01d031a2c440da8d1902e23452001c0a9000500760ac806d1bde05dc6f8400380c6067c021800301aa00c2001c059033e007402180bf005e018c0018323021e3e1406f819b063a0e7c06a804d02b1010e0cf8f8501be066c00182fd008600bc02c80630646043c17c831d0d620074888804701d60f0406385931312029c03e8149022205642e085e90fd21f9c7b587df045a093c698400380b2018c0cf801d005e3e148888003008e15b4075810f026e08644c48101022e029a001c05900c6067c00e8f85017e03540189277000607d206ac05301e601dc06a842705ca044a06fc06300a6037a080c11f1a49037e02c819f0c9e044c20d8184803b4444080801d06e6037a09bc31d05e104d628980b98cc2050435d406d82b205540b28dea8087010c7738d6302ee3b92017c19f1f0a016409b8047078215fc7dd911f026a00bc03683ff082202e402380d2833f0f3c0eb404d80fa24bc494804d011e241a099c13303ca06240b28e10813b0274689419581ca05940f34089814607a481a85df0a26011c044419182ee05ec70d418f9a5205c4691418d9a7a34ec0b88d3e830b0b94050809282df05bc0ec417f800a04fe09f820482eb001471e8e3b02ce38e20b9c4b71a9905be0b7816702fe3afa0a8c00502a105be75a81711d6105b6836865682d301dc049413f827e059c0c18d34827f34cc0bb8ea2823f375c0dc8e4a815b009c04180b72212012c24c8417081a0d2c08e857f023e04fc056847a82c716ac02c809b0775058605481c482bf020c05b83bd0776002c2bf857d16c60fdc08e411f809604fc3fd927c81eb125405e811f01f2002c0048f6305d215ec1dd848f01e9047e08f8f8c82b73d941e6857b035505660fb8d0c8087010c6a981651db9055e0d681c3030605dc765415582f605c4686415380d2422a0a7c0a3016e122c08e414d9bb637540b48dd2829702f405184710239050e6938e830312396a092c0f70249047608e8513011a009e1a68026827b37ec6fc81671bed03fe07f803082732d2401e81a1041104ce68b8d1302fe3462097c2e5015d04b6693817b1cd504ae08b818712b504a605e80a3072d049e25081e0824b395c7388e3b1c4639bc3008588810b02140b6816e8247014c04b40078416001a090c207000d047610080068233048c00341138346001a086c195000d042e0aa8006820f3d040034095812a001a081cb35000d03f608c800681f3050c00340f58206001a05dc0bb000d03ce079800681df168c00340ed8ade001a075c443000d0386147800681bb125c00340db862a001a06ac49d000d017e02f800681a32a3c00340cf961a001a02ec05d000d03368aa8006819745dc00340c9a2d6001a061d173000d03068c08006817f205c00340bd8a6e001a05cc553000d02de2a880068163137c00340ad89ce001a054c4e5000d028e28a8006814314ec003409b88be001a04bc567000d024e2b28006811b158c00340878aba001a041c557000d01fe28c800680ef145c003406389e2001a02cc4eb000d010e0b8817b1ab1))) (q (q (ReplayFast.packedGroup 5 0xb40e58f251ea100962eb8023253e00a2011c5d700a6008c19486c10d8645ec093804480470194029800301361b0c0118041233d008e2eb907b032d00862ea82b4803f48d4042401d80a617fc36083d5008a3db413e401581163202009c0f716aa35ec2028e6e801b026c062805c800f000404b4003824600060548001001a001c35b86b500060074035816c8007001c35b80130003003400386b50d6e01640018001018e063c0bb81651cd90006003806300020c9c4c4400180b2001c35b86b5001a000c000804b01a5000e26186588003003400386b703ea003400386b50d6e196402c91a90006002400680070d4a1adc054801f002a06947b280008007003400386b7064e000a00ac059008e46a2000c001002a06cc0b9401f80b2444400386b1026d0076072819503f1005600e80428027075c006c0a900c6016405b8083004e003483d809b1eca002405981ef03d207b407f90770045003600280070d6e018c006801301b20ebc0564013800e018c02c809f06620082006c0050152043c02c80070d6e003406c8071017e018c18e832701ee00e46ea400d800e018c193809e800f004c04d8007002a018c2ff8988800f02a400a929f0d66004c0038fd700c6007c01280d1007600cc0064025802a17fc00f80070152005494f86b3004a01e40788fd7021e00f41bf813e807b01b4494403b8bfe0052012c0150026001c0318067013e3bfc13485fd0bee041c01283f280430e4c81e401f802a1acc0098007003e03cc083401f802a007c35080630076054c184401f8152005494f86b3000e3f5c00f800d80ae003200fc0070152005494f80f1013a06dc3508157037a043a00ac007003e01441e78133002a02a4003801f00a23f9413d8063000e007c01080e5022e23da010c0a9000e007c031805902a2067c4c480150265007e00380a920f6075a00ac1f3036e07e46924013802a02a4009917b1fca0c2200ac3cf0027004c0248007027a005435080130092018c018803d003e008402680550612001c35980a9021e015c031805900c209a436c81e3034a1504037405781e201e41bf817e80ab01640c58a3f011e26ea026c04901dd0086054804d00b22bc40108aea809b018c018818b009203bc02c8055147d007e00a86b30026018c01880a900b20374026818b147e007c02ac0211475007e00a86b3002603740318031015201340c58a3b000e1a84054804d00aa051435980dd00b2062c51f84690bca12143db879b003e01ec0c3819280ab015425b8eb1036a379202aceb7036a37a200fc0f102ae06dc25b801e809b0464087403d809203bc03180311fae00f40c58a30807b) (ReplayFast.packedGroup 4 0x2e006809b001e182c7958303002e002c0108605029d003e002800301363db400680310026006401183bd077e028c02c857d002202f407c80c90dca003c00d8179174e03a400a8291033a2492008c4950021008e006800100430014920804b0006026c01880af05fe0b9417c82fd060a02f408180fd011a13f407a40198136000c3268f81009e421c02c80c9025d004e2ff800d01363db41104011825a3a0a006c003000a11b404f80010bfe0034010813100321c04001800508da04c4009809b0062043c0c580110132120401f82e51ae2381c59e8e1c8023019c00840218006001404f85ff00a6026c01140138006026c0188005039e01040098099021e019c475400d8006001404f85ff00a6000423681310136003401081cf0047108402083bf0ce60c9c090400d8006001404f85ff00a60004236813101360b640cb8f6d0302322414f800c804300140108a1f000a248415c8a30804301fc001809f04fe00ac1ba83310462135456d821a803300042ff81c68027108405881288013161c03a811a8007000400180050bae043c00180230136004c843800b000a3e0402f8009020a16ac32180210d160292009c023231e17fc71f80030046190c0028025005a00942eb8003000a006404d808100464a7c321864912b603047928012805b)) (q (ReplayFast.packedGroup 3 0x4006802f0013014c00580a10186032c007809b0012004400984c90ca206a41ea85af1ec600dc54982dd17b1004e077800a8023002c050913925124192007c34d00690036000864d012a0034324800e801b00040018005021e4a7c2ff809f0375002e10c8001001600340088643257600a2008c0010285003e05e80010c864aec2fc85f3003d002e00581e9001a026c0018005008e03b45d883bf005615f400780130922004405e814b002a3e240664015869a001404d807f02ba07a4086851301560aca008c00d0016026c0078047210e0042009c04701f202fc1fe80ae801f026c0768005004e02dc884848b0111) (q (ReplayFast.packedGroup 2 0x7ac00280530186025405d80b50a2202bc00886af092637cc0c48de68023014c49985ff1be61ae40bd83d51bd90036000800b00a6033a004c00101360034004801120f612540a1401181360014004810f001a000400580a10022028c029808c802306640dd4009801a000400580a10136014c06180090332) (ReplayFast.packedGroup 1 0x53000e0004002809b0012002c001803100fa01ec0068091003a24ca006c07d066224ca005c00b0142003c0068003013600c4004807d00f6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29788 : (runProg 6 (evenMask 217) (s29788,get4 s29788 0) p29788).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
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
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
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
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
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
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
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
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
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
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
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
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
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
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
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
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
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
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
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
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [56, 16] (by decide))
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
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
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
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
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
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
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
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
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
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3970 := (m.poolC true [62] [16, 32] 0 1 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4113 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [16] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [6] [12, 60] 1 0 (by decide))
  have Z5886 := (m.poolC false [9] [12, 60] 0 1 (by decide))
  have Z5894 := (m.poolC false [15] [12, 60] 0 1 (by decide))
  have Z5899 := (m.poolC false [17] [12, 60] 1 0 (by decide))
  have Z5907 := (m.poolC false [23] [12, 60] 1 0 (by decide))
  have Z5923 := (m.poolC false [39] [12, 60] 1 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5939 := (m.poolC false [54] [12, 60] 1 0 (by decide))
  have Z5942 := (m.poolC false [57] [12, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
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
  have Z6081 := (m.poolC false [5, 53] [12] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6295 := (m.poolC false [15, 17] [60] 0 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [60] 0 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6315 := (m.poolC false [15, 34] [60] 0 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6323 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6331 := (m.poolC false [15, 53] [60] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 58] [60] 0 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6383 := (m.poolC false [17, 53] [60] 0 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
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
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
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
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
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
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  intro h16 h20 h39 h44 h46 h62 h80 h87 h88 h91 h100 h103 h120 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u23 := (R u87 Z1148 87)
  have u27 := (R u91 Z1360 91)
  have u29 := Z1466
  have u93 := Z1467
  have u95 := (R u93 (R u91 (R u87 Z1590 87) 91) 93)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s29788 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3845,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z720 u80 80),(R (R Z5181 u62 62) u126 126),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨Z1937,(R (R Z6320 u16 16) u80 80),Z1937,Z1937⟩,⟨(R u49 Z2682 49),(R (R Z7303 u16 16) u80 80),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z163,(R (R Z4248 u62 62) u126 126),Z163,Z163⟩,⟨(R u93 Z1076 93),Z5436,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z2156,(R Z6474 u88 88),Z2156,Z2156⟩,⟨(R (R Z3023 u27 27) u60 60),(R (R Z7467 u16 16) u80 80),(R (R Z3023 u27 27) u60 60),(R (R Z3023 u27 27) u60 60)⟩⟩,⟨⟨(R u87 Z340 87),(R (R Z4749 u62 62) u126 126),(R u87 Z340 87),(R u87 Z340 87)⟩,⟨(R u91 Z1406 91),(R (R Z5894 u16 16) u80 80),(R u91 Z1406 91),(R u91 Z1406 91)⟩,⟨(R u109 Z2318 109),Z6694,(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3319⟩,⟨⟨Z510,(R (R Z4942 u20 20) u100 100),Z510,Z510⟩,⟨(R Z1627 u16 16),Z6094,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u113 Z2509 113),(R (R Z6941 u16 16) u80 80),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3619⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3970,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z5221,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1971,(R (R Z6348 u16 16) u80 80),Z1971,Z1971⟩,⟨(R u120 Z2773 120),(R (R Z7400 u16 16) u80 80),(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨(R Z193 u100 100),(R (R Z4364 u62 62) u126 126),(R Z193 u100 100),(R Z193 u100 100)⟩,⟨(R Z1145 u88 88),(R Z5598 u100 100),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z2182,(R Z6544 u44 44),Z2182,Z2182⟩,⟨(R u124 Z3086 124),Z7611,(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩,⟨⟨(R Z378 u16 16),(R (R Z4782 u62 62) u126 126),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R u91 Z1445 91),Z5980,(R u91 Z1445 91),(R u91 Z1445 91)⟩,⟨Z2382,(R (R Z6783 u16 16) u80 80),Z2382,Z2382⟩,Z3375⟩,⟨⟨(R u91 Z550 91),Z5011,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6146,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2530 49),Z7004,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3675⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4055,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z930,Z5297,Z930,Z930⟩,⟨(R u39 Z1998 39),Z6384,(R u39 Z1998 39),(R u39 Z1998 39)⟩,⟨(R u120 Z2871 120),(R (R (R Z7429 u16 16) u80 80) u88 88),(R u120 Z2871 120),(R u120 Z2871 120)⟩⟩,⟨⟨Z270,(R Z4563 u100 100),Z270,Z270⟩,⟨(R u93 (R u91 Z1281 91) 93),Z5646,(R u93 (R u91 Z1281 91) 93),(R u93 (R u91 Z1281 91) 93)⟩,⟨Z2219,Z6580,Z2219,Z2219⟩,⟨(R u124 Z3103 124),Z7706,(R u124 Z3103 124),(R u124 Z3103 124)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4811 u62 62) u126 126),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u29 Z1475 29),Z6020,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u109 Z2424 109),Z6839,(R u109 Z2424 109),(R u109 Z2424 109)⟩,Z3458⟩,⟨⟨(R (R Z590 u16 16) u44 44),(R Z5075 u20 20),(R (R Z590 u16 16) u44 44),(R (R Z590 u16 16) u44 44)⟩,⟨(R Z1762 u100 100),(R Z6206 u44 44),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u49 Z2577 49),(R Z7130 u44 44),(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3721⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4151 u100 100),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1018,(R (R (R Z5350 u20 20) u62 62) u126 126),Z1018,Z1018⟩,⟨Z2071,Z6428,Z2071,Z2071⟩,⟨(R u113 Z2927 113),(R (R Z7449 u16 16) u80 80),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z293,Z4691,Z293,Z293⟩,⟨Z1345,(R (R (R Z5777 u62 62) u100 100) u126 126),Z1345,Z1345⟩,⟨(R u124 Z2271 124),Z6626,(R u124 Z2271 124),(R u124 Z2271 124)⟩,⟨(R Z3260 u95 95),(R Z7776 u44 44),(R Z3260 u95 95),(R Z3260 u95 95)⟩⟩,⟨⟨Z492,(R (R Z4892 u62 62) u126 126),Z492,Z492⟩,⟨(R u29 Z1502 29),Z6062,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R Z2483 u80 80),(R Z6865 u44 44),(R Z2483 u80 80),(R Z2483 u80 80)⟩,Z3505⟩,⟨⟨(R Z617 u80 80),Z5121,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨Z1828,(R (R Z6295 u16 16) u80 80),Z1828,Z1828⟩,⟨(R u113 Z2617 113),Z7239,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3767⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3855,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z747 u16 16),(R Z5193 u20 20),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R Z1946 u46 46),(R (R (R Z6324 u16 16) u44 44) u80 80),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨Z2731,(R (R Z7336 u44 44) u88 88),Z2731,Z2731⟩⟩,⟨⟨(R Z167 u20 20),(R Z4256 u20 20),(R Z167 u20 20),(R Z167 u20 20)⟩,⟨Z1095,Z5458,Z1095,Z1095⟩,⟨(R (R Z2162 u44 44) u46 46),Z6494,(R (R Z2162 u44 44) u46 46),(R (R Z2162 u44 44) u46 46)⟩,⟨(R u124 Z3030 124),(R (R (R Z7472 u16 16) u44 44) u80 80),(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨Z354,Z4753,Z354,Z354⟩,⟨(R (R u91 Z1411 91) u95 95),Z5935,(R (R u91 Z1411 91) u95 95),(R (R u91 Z1411 91) u95 95)⟩,⟨(R u109 Z2322 109),(R (R Z6749 u16 16) u80 80),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3328⟩,⟨⟨Z517,(R (R (R Z4950 u20 20) u62 62) u126 126),Z517,Z517⟩,⟨(R Z1632 u16 16),(R (R Z6112 u16 16) u80 80),(R Z1632 u16 16),(R Z1632 u16 16)⟩,⟨(R u113 Z2513 113),Z6950,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3635⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3991,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z905 u20 20),(R (R Z5245 u62 62) u126 126),(R Z905 u20 20),(R Z905 u20 20)⟩,⟨Z1975,(R Z6356 u88 88),Z1975,Z1975⟩,⟨(R u39 Z2801 39),(R (R Z7409 u16 16) u80 80),(R u39 Z2801 39),(R u39 Z2801 39)⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z4464 u62 62) u126 126),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u87 Z1187 87),Z5607,(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z2186,Z6552,Z2186,Z2186⟩,⟨(R u124 Z3090 124),(R Z7652 u88 88),(R u124 Z3090 124),(R u124 Z3090 124)⟩⟩,⟨⟨Z386,(R Z4788 u20 20),Z386,Z386⟩,⟨(R u124 (R u91 Z1449 91) 124),Z5994,(R u124 (R u91 Z1449 91) 124),(R u124 (R u91 Z1449 91) 124)⟩,⟨(R u45 Z2386 45),(R (R Z6787 u16 16) u80 80),(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3395⟩,⟨⟨Z556,(R (R Z5040 u62 62) u126 126),Z556,Z556⟩,⟨Z1723,Z6170,Z1723,Z1723⟩,⟨(R u113 Z2550 113),(R Z7017 u44 44),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3684⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4084 u100 100),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z934,Z5306,Z934,Z934⟩,⟨Z2030,Z6392,Z2030,Z2030⟩,⟨(R u120 Z2878 120),(R (R Z7435 u16 16) u80 80),(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩,⟨⟨Z281,Z4596,Z281,Z281⟩,⟨(R u93 (R u91 Z1293 91) 93),Z5718,(R u93 (R u91 Z1293 91) 93),(R u93 (R u91 Z1293 91) 93)⟩,⟨Z2224,Z6590,Z2224,Z2224⟩,⟨(R u45 (R u29 Z3124 29) 45),Z7735,(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨Z465,Z4829,Z465,Z465⟩,⟨(R u93 Z1486 93),Z6034,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R (R (R Z2457 u16 16) u44 44) u46 46),Z6846,(R (R (R Z2457 u16 16) u44 44) u46 46),(R (R (R Z2457 u16 16) u44 44) u46 46)⟩,Z3464⟩,⟨⟨Z595,(R Z5081 u20 20),Z595,Z595⟩,⟨Z1789,(R (R Z6234 u16 16) u80 80),Z1789,Z1789⟩,⟨(R u49 Z2587 49),(R (R Z7173 u16 16) u80 80),(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3737⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4167,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1025,(R (R (R Z5371 u20 20) u62 62) u126 126),Z1025,Z1025⟩,⟨(R u45 Z2084 45),Z6436,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2946,(R (R Z7453 u16 16) u80 80),Z2946,Z2946⟩⟩,⟨⟨Z297,(R (R Z4703 u62 62) u126 126),Z297,Z297⟩,⟨Z1353,Z5801,Z1353,Z1353⟩,⟨(R u124 Z2278 124),(R Z6638 u44 44),(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨(R u124 (R u120 Z3295 120) 124),Z7807,(R u124 (R u120 Z3295 120) 124),(R u124 (R u120 Z3295 120) 124)⟩⟩,⟨⟨Z498,Z4906,Z498,Z498⟩,⟨(R u29 Z1508 29),Z6070,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R Z2487 u80 80),Z6892,(R Z2487 u80 80),(R Z2487 u80 80)⟩,Z3547⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z5138 u100 100),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1837,(R (R (R Z6302 u16 16) u80 80) u88 88),Z1837,Z1837⟩,⟨(R (R (R Z2650 u20 20) u56 56) u60 60),Z7255,(R (R (R Z2650 u20 20) u56 56) u60 60),(R (R (R Z2650 u20 20) u56 56) u60 60)⟩,Z3794⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3868,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z773 u80 80) u95 95),(R Z5201 u20 20),(R (R Z773 u80 80) u95 95),(R (R Z773 u80 80) u95 95)⟩,⟨Z1957,(R (R Z6331 u16 16) u80 80),Z1957,Z1957⟩,⟨(R (R Z2756 u56 56) u62 62),Z7354,(R (R Z2756 u56 56) u62 62),(R (R Z2756 u56 56) u62 62)⟩⟩,⟨⟨Z179,(R (R (R Z4308 u20 20) u62 62) u126 126),Z179,Z179⟩,⟨Z1111,(R (R (R Z5471 u62 62) u100 100) u126 126),Z1111,Z1111⟩,⟨Z2171,Z6502,Z2171,Z2171⟩,⟨(R u124 (R u91 Z3034 91) 124),(R (R Z7478 u16 16) u80 80),(R u124 (R u91 Z3034 91) 124),(R u124 (R u91 Z3034 91) 124)⟩⟩,⟨⟨Z360,Z4759,Z360,Z360⟩,⟨(R (R (R Z1437 u20 20) u27 27) u60 60),Z5956,(R (R (R Z1437 u20 20) u27 27) u60 60),(R (R (R Z1437 u20 20) u27 27) u60 60)⟩,⟨(R u109 Z2326 109),(R (R Z6764 u16 16) u80 80),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3339⟩,⟨⟨(R u91 Z541 91),(R (R Z4964 u62 62) u126 126),(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R (R (R Z1656 u80 80) u88 88) u95 95),(R Z6122 u88 88),(R (R (R Z1656 u80 80) u88 88) u95 95),(R (R (R Z1656 u80 80) u88 88) u95 95)⟩,⟨(R u113 Z2521 113),Z6962,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3644⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4016,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z920,(R (R Z5266 u62 62) u126 126),Z920,Z920⟩,⟨(R u39 Z1984 39),Z6366,(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨(R u120 Z2818 120),(R (R (R Z7416 u16 16) u44 44) u80 80),(R u120 Z2818 120),(R u120 Z2818 120)⟩⟩,⟨⟨Z255,Z4528,Z255,Z255⟩,⟨(R (R (R u87 Z1196 87) u88 88) u95 95),Z5620,(R (R (R u87 Z1196 87) u88 88) u95 95),(R (R (R u87 Z1196 87) u88 88) u95 95)⟩,⟨Z2203,Z6560,Z2203,Z2203⟩,⟨(R u124 Z3094 124),Z7688,(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨(R Z402 u88 88),(R Z4794 u20 20),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨(R u124 Z1454 124),(R Z6002 u44 44),(R u124 Z1454 124),(R u124 Z1454 124)⟩,⟨(R u45 (R u39 Z2396 39) 45),Z6815,(R u45 (R u39 Z2396 39) 45),(R u45 (R u39 Z2396 39) 45)⟩,Z3427⟩,⟨⟨Z565,(R (R Z5056 u62 62) u126 126),Z565,Z565⟩,⟨Z1735,Z6180,Z1735,Z1735⟩,⟨(R u113 Z2554 113),(R (R Z7072 u16 16) u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3707⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4113 u62 62) u126 126),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R (R Z959 u20 20) u23 23),(R Z5318 u20 20),(R (R Z959 u20 20) u23 23),(R (R Z959 u20 20) u23 23)⟩,⟨(R u39 Z2035 39),Z6410,(R u39 Z2035 39),(R u39 Z2035 39)⟩,⟨(R u120 (R Z2888 u88 88) 120),(R (R Z7440 u16 16) u80 80),(R u120 (R Z2888 u88 88) 120),(R u120 (R Z2888 u88 88) 120)⟩⟩,⟨⟨Z285,(R (R Z4616 u62 62) u126 126),Z285,Z285⟩,⟨Z1321,Z5737,Z1321,Z1321⟩,⟨Z2235,Z6606,Z2235,Z2235⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7746,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z475,Z4850,Z475,Z475⟩,⟨(R u93 Z1494 93),(R (R Z6044 u16 16) u80 80),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨Z2466,Z6850,Z2466,Z2466⟩,Z3489⟩,⟨⟨Z606,Z5091,Z606,Z606⟩,⟨(R (R Z1814 u100 100) u103 103),Z6256,(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨(R u49 Z2591 49),(R (R Z7191 u16 16) u80 80),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3758⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4187,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1035,(R (R (R Z5388 u20 20) u62 62) u126 126),Z1035,Z1035⟩,⟨(R u109 Z2110 109),(R Z6454 u88 88),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u124 Z2976 124),(R (R Z7457 u16 16) u80 80),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨(R u39 Z309 39),(R (R Z4732 u62 62) u126 126),(R u39 Z309 39),(R u39 Z309 39)⟩,⟨Z1357,(R (R Z5841 u62 62) u126 126),Z1357,Z1357⟩,⟨(R u124 Z2287 124),Z6656,(R u124 Z2287 124),(R u124 Z2287 124)⟩,(R u120 Z3299 120)⟩,⟨⟨Z502,(R (R Z4919 u62 62) u126 126),Z502,Z502⟩,⟨(R u93 Z1531 93),Z6078,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2495 49),(R Z6925 u44 44),(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3585⟩,⟨⟨Z671,(R Z5148 u100 100),Z671,Z671⟩,⟨(R u45 (R u39 Z1873 39) 45),(R (R Z6309 u16 16) u80 80),(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨(R (R (R Z2654 u20 20) u56 56) u60 60),Z7266,(R (R (R Z2654 u20 20) u56 56) u60 60),(R (R (R Z2654 u20 20) u56 56) u60 60)⟩,Z3800⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3882,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z5211,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1966,(R (R Z6342 u16 16) u80 80),Z1966,Z1966⟩,⟨(R u120 Z2763 120),Z7364,(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨(R Z189 u100 100),(R Z4332 u100 100),(R Z189 u100 100),(R Z189 u100 100)⟩,⟨Z1141,(R (R Z5492 u62 62) u126 126),Z1141,Z1141⟩,⟨Z2177,Z6536,Z2177,Z2177⟩,⟨(R u124 Z3082 124),(R (R Z7485 u16 16) u80 80),(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨Z369,(R Z4768 u20 20),Z369,Z369⟩,⟨(R u91 Z1441 91),(R (R Z5970 u16 16) u80 80),(R u91 Z1441 91),(R u91 Z1441 91)⟩,⟨(R u109 Z2359 109),Z6773,(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3355⟩,⟨⟨Z545,Z4986,Z545,Z545⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6136,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2525 49),Z6991,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3654⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4044 u62 62) u126 126),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z924,Z5278,Z924,Z924⟩,⟨(R u39 Z1993 39),Z6378,(R u39 Z1993 39),(R u39 Z1993 39)⟩,⟨(R u87 Z2831 87),(R (R (R Z7424 u16 16) u80 80) u88 88),(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨Z263,(R (R Z4548 u62 62) u126 126),Z263,Z263⟩,⟨Z1215,Z5633,Z1215,Z1215⟩,⟨(R Z2210 u44 44),Z6572,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u124 Z3099 124),Z7696,(R u124 Z3099 124),(R u124 Z3099 124)⟩⟩,⟨⟨(R u1 Z408 1),Z4802,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u124 Z1459 124),Z6010,(R u124 Z1459 124),(R u124 Z1459 124)⟩,⟨(R u109 Z2411 109),Z6829,(R u109 Z2411 109),(R u109 Z2411 109)⟩,Z3451⟩,⟨⟨Z579,Z5064,Z579,Z579⟩,⟨Z1756,Z6196,Z1756,Z1756⟩,⟨(R u113 Z2558 113),(R (R Z7076 u16 16) u80 80),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3715⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4124,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u87 Z969 87),(R (R Z5342 u20 20) u100 100),(R u87 Z969 87),(R u87 Z969 87)⟩,⟨Z2043,Z6418,Z2043,Z2043⟩,⟨(R u120 (R Z2892 u88 88) 120),(R (R Z7445 u16 16) u80 80),(R u120 (R Z2892 u88 88) 120),(R u120 (R Z2892 u88 88) 120)⟩⟩,⟨⟨Z289,(R (R Z4668 u62 62) u126 126),Z289,Z289⟩,⟨Z1335,(R (R Z5752 u62 62) u126 126),Z1335,Z1335⟩,⟨Z2239,Z6614,Z2239,Z2239⟩,⟨Z3235,(R Z7769 u44 44),Z3235,Z3235⟩⟩,⟨⟨Z486,(R (R (R Z4866 u62 62) u100 100) u126 126),Z486,Z486⟩,⟨(R u93 Z1498 93),(R Z6054 u88 88),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨Z2473,Z6861,Z2473,Z2473⟩,Z3498⟩,⟨⟨(R Z613 u80 80),(R (R Z5100 u62 62) u126 126),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1821,Z6272,Z1821,Z1821⟩,⟨(R u113 Z2613 113),(R (R (R Z7195 u16 16) u44 44) u80 80),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3762⟩⟩,⟨⟨⟨Z139,(R Z4215 u100 100),Z139,Z139⟩,⟨Z1039,(R (R (R Z5417 u20 20) u62 62) u126 126),Z1039,Z1039⟩,⟨(R u109 Z2122 109),(R Z6464 u88 88),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2992,(R (R Z7462 u16 16) u80 80),Z2992,Z2992⟩⟩,⟨⟨(R u87 Z329 87),Z4736,(R u87 Z329 87),(R u87 Z329 87)⟩,⟨(R u91 Z1394 91),(R (R Z5862 u62 62) u126 126),(R u91 Z1394 91),(R u91 Z1394 91)⟩,⟨(R u109 Z2314 109),Z6666,(R u109 Z2314 109),(R u109 Z2314 109)⟩,(R u124 Z3309 124)⟩,⟨⟨Z506,(R (R Z4935 u62 62) u126 126),Z506,Z506⟩,⟨(R u29 Z1557 29),Z6084,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u49 Z2505 49),(R (R Z6936 u16 16) u80 80),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3613⟩,⟨⟨(R (R Z695 u16 16) u46 46),Z5164,(R (R Z695 u16 16) u46 46),(R (R Z695 u16 16) u46 46)⟩,⟨Z1924,(R (R Z6314 u16 16) u80 80),Z1924,Z1924⟩,⟨(R u124 (R u120 Z2665 120) 124),(R (R Z7298 u16 16) u80 80),(R u124 (R u120 Z2665 120) 124),(R u124 (R u120 Z2665 120) 124)⟩,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3850,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z721 u80 80),Z5182,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨Z1940,(R (R (R Z6321 u16 16) u44 44) u80 80),Z1940,Z1940⟩,⟨(R u113 Z2708 113),(R (R Z7305 u16 16) u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R Z164 u20 20),Z4251,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u93 Z1077 93),(R (R Z5441 u62 62) u126 126),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R (R Z2157 u44 44) u46 46),(R Z6476 u88 88),(R (R Z2157 u44 44) u46 46),(R (R Z2157 u44 44) u46 46)⟩,⟨(R u124 Z3026 124),(R (R (R Z7468 u16 16) u44 44) u80 80),(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨(R u87 Z343 87),Z4750,(R u87 Z343 87),(R u87 Z343 87)⟩,⟨(R (R u91 Z1407 91) u95 95),Z5899,(R (R u91 Z1407 91) u95 95),(R (R u91 Z1407 91) u95 95)⟩,⟨(R u109 Z2319 109),Z6696,(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3320⟩,⟨⟨Z511,(R Z4943 u20 20),Z511,Z511⟩,⟨(R Z1629 u16 16),Z6102,(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨(R u113 Z2510 113),(R (R Z6944 u16 16) u80 80),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3979,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z5236,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1972,Z6350,Z1972,Z1972⟩,⟨(R u120 Z2776 120),(R (R Z7402 u16 16) u80 80),(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨(R u1 Z195 1),(R Z4431 u100 100),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1146,Z5599,Z1146,Z1146⟩,⟨Z2183,Z6546,Z2183,Z2183⟩,⟨(R u124 Z3087 124),(R Z7643 u88 88),(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨(R Z379 u16 16),Z4783,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R u124 (R u91 Z1446 91) 124),(R Z5982 u88 88),(R u124 (R u91 Z1446 91) 124),(R u124 (R u91 Z1446 91) 124)⟩,⟨(R u45 Z2383 45),(R (R Z6784 u16 16) u80 80),(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3378⟩,⟨⟨Z551,(R (R (R Z5019 u62 62) u100 100) u126 126),Z551,Z551⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6154,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2531 49),Z7008,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3679⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4071,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z931,(R (R Z5301 u62 62) u126 126),Z931,Z931⟩,⟨(R u39 Z1999 39),Z6386,(R u39 Z1999 39),(R u39 Z1999 39)⟩,⟨(R u120 Z2872 120),(R (R (R Z7432 u16 16) u80 80) u88 88),(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩,⟨⟨Z275,(R Z4564 u100 100),Z275,Z275⟩,⟨(R u93 Z1286 93),(R (R Z5652 u62 62) u126 126),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2220,Z6582,Z2220,Z2220⟩,⟨(R u124 Z3104 124),Z7711,(R u124 Z3104 124),(R u124 Z3104 124)⟩⟩,⟨⟨Z455,Z4812,Z455,Z455⟩,⟨(R u29 Z1476 29),Z6022,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R Z2433 u103 103),Z6840,(R Z2433 u103 103),(R Z2433 u103 103)⟩,Z3460⟩,⟨⟨(R (R Z591 u16 16) u44 44),(R Z5077 u20 20),(R (R Z591 u16 16) u44 44),(R (R Z591 u16 16) u44 44)⟩,⟨Z1763,Z6210,Z1763,Z1763⟩,⟨(R u49 Z2578 49),Z7137,(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3724⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4152 u100 100),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1019,(R Z5351 u20 20),Z1019,Z1019⟩,⟨(R u120 Z2072 120),Z6430,(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R u113 Z2933 113),(R (R Z7450 u16 16) u80 80),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z294,Z4692,Z294,Z294⟩,⟨Z1347,(R (R (R Z5781 u62 62) u100 100) u126 126),Z1347,Z1347⟩,⟨Z2272,(R Z6630 u44 44),Z2272,Z2272⟩,⟨(R Z3261 u95 95),(R Z7777 u44 44),(R Z3261 u95 95),(R Z3261 u95 95)⟩⟩,⟨⟨Z495,(R (R Z4896 u62 62) u126 126),Z495,Z495⟩,⟨(R u29 Z1503 29),Z6064,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R Z2484 u80 80),Z6872,(R Z2484 u80 80),(R Z2484 u80 80)⟩,Z3506⟩,⟨⟨Z618,Z5122,Z618,Z618⟩,⟨Z1830,(R (R Z6296 u16 16) u80 80),Z1830,Z1830⟩,⟨Z2626,Z7240,Z2626,Z2626⟩,Z3773⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3857,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z748 u16 16),(R Z5195 u20 20),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R Z1948 u46 46),(R (R Z6326 u16 16) u80 80),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨Z2734,Z7344,Z2734,Z2734⟩⟩,⟨⟨Z172,(R (R Z4276 u20 20) u100 100),Z172,Z172⟩,⟨Z1098,(R (R Z5462 u62 62) u126 126),Z1098,Z1098⟩,⟨Z2164,Z6496,Z2164,Z2164⟩,⟨(R u124 Z3031 124),(R (R (R Z7473 u16 16) u44 44) u80 80),(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨Z356,Z4755,Z356,Z356⟩,⟨(R (R u91 Z1412 91) u95 95),Z5939,(R (R u91 Z1412 91) u95 95),(R (R u91 Z1412 91) u95 95)⟩,⟨(R u109 Z2323 109),Z6755,(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3333⟩,⟨⟨Z519,Z4953,Z519,Z519⟩,⟨(R (R (R Z1653 u80 80) u88 88) u95 95),Z6114,(R (R (R Z1653 u80 80) u88 88) u95 95),(R (R (R Z1653 u80 80) u88 88) u95 95)⟩,⟨(R u113 Z2514 113),Z6951,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3639⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4008,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z906 u20 20),Z5246,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1976,Z6358,Z1976,Z1976⟩,⟨(R u39 Z2804 39),(R (R Z7410 u16 16) u80 80),(R u39 Z2804 39),(R u39 Z2804 39)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4516 u100 100),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u87 Z1190 87),(R Z5608 u100 100),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z2187,Z6554,Z2187,Z2187⟩,⟨(R u124 Z3091 124),(R (R Z7653 u44 44) u88 88),(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩,⟨⟨Z392,(R (R Z4789 u20 20) u100 100),Z392,Z392⟩,⟨Z1450,Z5996,Z1450,Z1450⟩,⟨(R u45 (R u39 Z2393 39) 45),(R (R Z6789 u16 16) u80 80),(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩,Z3397⟩,⟨⟨(R u91 Z557 91),Z5041,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1729,(R (R Z6174 u16 16) u80 80),Z1729,Z1729⟩,⟨(R u113 Z2551 113),(R (R Z7038 u16 16) u80 80),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3688⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4088,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z936,(R (R Z5312 u62 62) u126 126),Z936,Z936⟩,⟨(R u39 Z2031 39),Z6394,(R u39 Z2031 39),(R u39 Z2031 39)⟩,⟨(R u120 Z2880 120),(R (R Z7436 u16 16) u80 80),(R u120 Z2880 120),(R u120 Z2880 120)⟩⟩,⟨⟨Z282,Z4599,Z282,Z282⟩,⟨(R u93 Z1299 93),(R (R Z5723 u62 62) u126 126),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2229,Z6600,Z2229,Z2229⟩,⟨(R u45 (R u29 Z3125 29) 45),Z7739,(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨Z466,Z4831,Z466,Z466⟩,⟨(R u93 Z1487 93),Z6038,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R (R (R Z2458 u16 16) u44 44) u46 46),Z6847,(R (R (R Z2458 u16 16) u44 44) u46 46),(R (R (R Z2458 u16 16) u44 44) u46 46)⟩,Z3465⟩,⟨⟨Z599,(R (R (R Z5086 u20 20) u62 62) u126 126),Z599,Z599⟩,⟨Z1811,Z6238,Z1811,Z1811⟩,⟨(R u49 Z2588 49),Z7180,(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3738⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4168,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1029,(R (R Z5373 u20 20) u100 100),Z1029,Z1029⟩,⟨(R u45 Z2089 45),Z6438,(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨(R (R Z2968 u60 60) u62 62),(R (R (R Z7454 u16 16) u44 44) u80 80),(R (R Z2968 u60 60) u62 62),(R (R Z2968 u60 60) u62 62)⟩⟩,⟨⟨Z298,(R (R Z4704 u62 62) u126 126),Z298,Z298⟩,⟨Z1354,(R (R Z5805 u62 62) u126 126),Z1354,Z1354⟩,⟨(R u124 Z2280 124),(R Z6640 u44 44),(R u124 Z2280 124),(R u124 Z2280 124)⟩,(R u124 Z3296 124)⟩,⟨⟨Z499,Z4910,Z499,Z499⟩,⟨(R u93 Z1527 93),Z6072,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u49 Z2490 49),(R Z6894 u44 44),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3550⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z5141,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R Z1840 u44 44),(R (R (R Z6304 u16 16) u80 80) u88 88),(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨(R (R Z2651 u20 20) u56 56),Z7257,(R (R Z2651 u20 20) u56 56),(R (R Z2651 u20 20) u56 56)⟩,Z3795⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3875,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R Z774 u80 80) u95 95),(R (R (R Z5206 u20 20) u62 62) u126 126),(R (R Z774 u80 80) u95 95),(R (R Z774 u80 80) u95 95)⟩,⟨Z1961,(R (R Z6334 u16 16) u80 80),Z1961,Z1961⟩,⟨(R Z2757 u56 56),Z7356,(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z181,Z4318,Z181,Z181⟩,⟨Z1114,Z5474,Z1114,Z1114⟩,⟨Z2173,(R Z6508 u44 44),Z2173,Z2173⟩,⟨(R u124 (R u91 Z3035 91) 124),(R (R Z7481 u16 16) u80 80),(R u124 (R u91 Z3035 91) 124),(R u124 (R u91 Z3035 91) 124)⟩⟩,⟨⟨Z363,Z4761,Z363,Z363⟩,⟨(R (R (R Z1438 u20 20) u27 27) u60 60),Z5958,(R (R (R Z1438 u20 20) u27 27) u60 60),(R (R (R Z1438 u20 20) u27 27) u60 60)⟩,⟨(R u109 Z2328 109),Z6769,(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3351⟩,⟨⟨Z542,Z4965,Z542,Z542⟩,⟨(R (R (R Z1657 u80 80) u88 88) u95 95),Z6128,(R (R (R Z1657 u80 80) u88 88) u95 95),(R (R (R Z1657 u80 80) u88 88) u95 95)⟩,⟨Z2522,(R Z6964 u44 44),Z2522,Z2522⟩,Z3649⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4023,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z921,Z5267,Z921,Z921⟩,⟨(R u39 Z1987 39),Z6368,(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨(R u120 (R u87 Z2820 87) 120),(R (R Z7421 u16 16) u80 80),(R u120 (R u87 Z2820 87) 120),(R u120 (R u87 Z2820 87) 120)⟩⟩,⟨⟨Z256,Z4532,Z256,Z256⟩,⟨(R (R (R u87 Z1198 87) u88 88) u95 95),(R (R Z5623 u62 62) u126 126),(R (R (R u87 Z1198 87) u88 88) u95 95),(R (R (R u87 Z1198 87) u88 88) u95 95)⟩,⟨Z2204,Z6562,Z2204,Z2204⟩,⟨(R u124 Z3095 124),Z7689,(R u124 Z3095 124),(R u124 Z3095 124)⟩⟩,⟨⟨(R (R Z403 u80 80) u88 88),(R (R (R Z4797 u20 20) u62 62) u126 126),(R (R Z403 u80 80) u88 88),(R (R Z403 u80 80) u88 88)⟩,⟨(R u124 Z1455 124),(R Z6004 u44 44),(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u45 (R u39 Z2397 39) 45),(R Z6819 u88 88),(R u45 (R u39 Z2397 39) 45),(R u45 (R u39 Z2397 39) 45)⟩,Z3430⟩,⟨⟨Z567,(R Z5057 u20 20),Z567,Z567⟩,⟨Z1736,Z6182,Z1736,Z1736⟩,⟨(R u113 Z2555 113),(R (R Z7073 u16 16) u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3708⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z4115 u62 62) u126 126),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R (R Z960 u20 20) u27 27),(R Z5320 u20 20),(R (R Z960 u20 20) u27 27),(R (R Z960 u20 20) u27 27)⟩,⟨(R u39 Z2037 39),Z6412,(R u39 Z2037 39),(R u39 Z2037 39)⟩,⟨(R u120 (R Z2889 u88 88) 120),(R (R Z7442 u16 16) u80 80),(R u120 (R Z2889 u88 88) 120),(R u120 (R Z2889 u88 88) 120)⟩⟩,⟨⟨Z286,Z4620,Z286,Z286⟩,⟨Z1322,(R (R Z5741 u62 62) u126 126),Z1322,Z1322⟩,⟨Z2236,Z6608,Z2236,Z2236⟩,⟨Z3216,Z7747,Z3216,Z3216⟩⟩,⟨⟨Z476,(R (R Z4857 u62 62) u126 126),Z476,Z476⟩,⟨(R u93 Z1495 93),Z6046,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨Z2467,Z6854,Z2467,Z2467⟩,Z3491⟩,⟨⟨Z607,(R Z5092 u100 100),Z607,Z607⟩,⟨(R Z1815 u100 100),Z6258,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u113 Z2604 113),(R (R Z7192 u16 16) u80 80),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3759⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4196,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1036 u88 88),(R (R (R Z5401 u20 20) u62 62) u126 126),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R u109 Z2115 109),(R Z6458 u88 88),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u124 Z2986 124),(R (R Z7459 u16 16) u80 80),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨(R u39 Z315 39),Z4733,(R u39 Z315 39),(R u39 Z315 39)⟩,⟨Z1358,(R (R Z5845 u62 62) u126 126),Z1358,Z1358⟩,⟨(R Z2290 u100 100),Z6658,(R Z2290 u100 100),(R Z2290 u100 100)⟩,Z3300⟩,⟨⟨Z503,Z4920,Z503,Z503⟩,⟨(R u93 Z1532 93),Z6080,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u49 Z2500 49),(R (R Z6932 u16 16) u80 80),(R u49 Z2500 49),(R u49 Z2500 49)⟩,Z3589⟩,⟨⟨(R Z692 u16 16),(R (R (R Z5155 u62 62) u100 100) u126 126),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u109 Z1905 109),(R (R Z6310 u16 16) u80 80),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u124 (R u120 Z2659 120) 124),(R Z7272 u44 44),(R u124 (R u120 Z2659 120) 124),(R u124 (R u120 Z2659 120) 124)⟩,Z3811⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3883,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u49 (R u1 Z849 1) 49),Z5213,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1967,(R (R Z6343 u16 16) u80 80),Z1967,Z1967⟩,⟨(R u120 Z2764 120),Z7371,(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨(R Z190 u100 100),Z4334,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨(R Z1142 u88 88),(R (R Z5497 u62 62) u126 126),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z2178,Z6538,Z2178,Z2178⟩,⟨(R u124 Z3083 124),(R (R Z7486 u16 16) u80 80),(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨Z372,Z4769,Z372,Z372⟩,⟨(R u91 Z1442 91),(R (R Z5972 u16 16) u80 80),(R u91 Z1442 91),(R u91 Z1442 91)⟩,⟨(R u109 Z2360 109),(R (R Z6779 u16 16) u80 80),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3357⟩,⟨⟨(R u91 Z546 91),(R (R Z4989 u62 62) u126 126),(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6138,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2526 49),(R Z6994 u44 44),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3656⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4047,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z926,(R (R Z5283 u62 62) u126 126),Z926,Z926⟩,⟨(R u39 Z1994 39),Z6380,(R u39 Z1994 39),(R u39 Z1994 39)⟩,⟨(R u120 Z2867 120),(R (R (R Z7425 u16 16) u80 80) u88 88),(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨Z264,Z4551,Z264,Z264⟩,⟨(R (R (R Z1223 u20 20) u23 23) u56 56),(R (R Z5641 u62 62) u126 126),(R (R (R Z1223 u20 20) u23 23) u56 56),(R (R (R Z1223 u20 20) u23 23) u56 56)⟩,⟨(R Z2211 u44 44),(R Z6574 u44 44),(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R u124 Z3100 124),Z7697,(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4803 u100 100),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u29 Z1468 29),Z6012,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2412 109),Z6830,(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3452⟩,⟨⟨(R Z586 u16 16),(R (R Z5071 u62 62) u126 126),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R Z1759 u100 100),Z6198,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨Z2574,(R (R Z7078 u16 16) u80 80),Z2574,Z2574⟩,Z3716⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4128 u20 20),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u91 (R u87 Z979 87) 91),(R Z5343 u20 20),(R u91 (R u87 Z979 87) 91),(R u91 (R u87 Z979 87) 91)⟩,⟨Z2045,Z6420,Z2045,Z2045⟩,⟨(R u49 Z2895 49),(R (R (R Z7446 u16 16) u44 44) u80 80),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z290,Z4672,Z290,Z290⟩,⟨Z1336,(R Z5754 u100 100),Z1336,Z1336⟩,⟨Z2240,Z6616,Z2240,Z2240⟩,⟨Z3237,Z7770,Z3237,Z3237⟩⟩,⟨⟨Z488,(R (R Z4874 u62 62) u126 126),Z488,Z488⟩,⟨(R (R u93 Z1499 93) u95 95),(R Z6056 u88 88),(R (R u93 Z1499 93) u95 95),(R (R u93 Z1499 93) u95 95)⟩,⟨Z2475,Z6862,Z2475,Z2475⟩,Z3500⟩,⟨⟨(R Z614 u80 80),Z5101,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1822,Z6276,Z1822,Z1822⟩,⟨(R u113 Z2614 113),(R (R Z7196 u16 16) u80 80),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3763⟩⟩,⟨⟨⟨Z141,Z4227,Z141,Z141⟩,⟨(R Z1040 u88 88),Z5432,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z2133,(R (R Z6468 u44 44) u88 88),Z2133,Z2133⟩,⟨(R Z2997 u126 126),(R (R Z7463 u16 16) u80 80),(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨Z331,Z4738,Z331,Z331⟩,⟨(R u91 Z1395 91),(R (R Z5868 u62 62) u126 126),(R u91 Z1395 91),(R u91 Z1395 91)⟩,⟨(R u109 Z2315 109),Z6676,(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R u120 Z3310 120)⟩,⟨⟨Z507,(R Z4937 u20 20),Z507,Z507⟩,⟨(R u29 Z1569 29),Z6086,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2506 113),(R (R Z6937 u16 16) u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3614⟩,⟨⟨Z714,Z5172,Z714,Z714⟩,⟨Z1925,(R (R Z6315 u16 16) u80 80),Z1925,Z1925⟩,⟨(R u120 Z2667 120),(R (R Z7299 u16 16) u80 80),(R u120 Z2667 120),(R u120 Z2667 120)⟩,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3852,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z722,(R (R Z5185 u62 62) u126 126),Z722,Z722⟩,⟨Z1943,(R (R (R Z6322 u16 16) u44 44) u80 80),Z1943,Z1943⟩,⟨(R u113 Z2713 113),(R (R Z7306 u16 16) u80 80),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R Z165 u20 20),Z4252,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u93 (R u87 Z1082 87) 93),Z5442,(R u93 (R u87 Z1082 87) 93),(R u93 (R u87 Z1082 87) 93)⟩,⟨(R (R Z2158 u44 44) u46 46),(R Z6478 u88 88),(R (R Z2158 u44 44) u46 46),(R (R Z2158 u44 44) u46 46)⟩,⟨(R u124 Z3028 124),(R (R (R Z7469 u16 16) u44 44) u80 80),(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨(R Z348 u103 103),Z4751,(R Z348 u103 103),(R Z348 u103 103)⟩,⟨(R (R u91 Z1408 91) u95 95),(R Z5907 u88 88),(R (R u91 Z1408 91) u95 95),(R (R u91 Z1408 91) u95 95)⟩,⟨(R u109 Z2320 109),(R (R Z6716 u16 16) u80 80),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3325⟩,⟨⟨Z512,(R Z4945 u20 20),Z512,Z512⟩,⟨(R Z1630 u16 16),Z6106,(R Z1630 u16 16),(R Z1630 u16 16)⟩,⟨(R u113 Z2511 113),(R (R Z6945 u16 16) u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3632⟩⟩,⟨⟨⟨Z35,Z3983,Z35,Z35⟩,⟨(R u113 (R u65 Z876 65) 113),Z5238,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1973,Z6352,Z1973,Z1973⟩,⟨(R Z2785 u126 126),(R (R Z7403 u16 16) u80 80),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨(R u1 Z200 1),Z4447,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R Z1147 u88 88),Z5601,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2184,Z6548,Z2184,Z2184⟩,⟨(R u124 Z3088 124),(R Z7644 u88 88),(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩,⟨⟨Z380,(R Z4784 u20 20),Z380,Z380⟩,⟨(R u91 Z1447 91),Z5990,(R u91 Z1447 91),(R u91 Z1447 91)⟩,⟨(R u45 (R u39 Z2384 39) 45),(R (R Z6785 u16 16) u80 80),(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩,Z3393⟩,⟨⟨(R u91 Z554 91),(R (R Z5027 u62 62) u126 126),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6156,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2532 49),(R Z7009 u44 44),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3680⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4080,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z932,Z5302,Z932,Z932⟩,⟨(R u39 Z2001 39),Z6388,(R u39 Z2001 39),(R u39 Z2001 39)⟩,⟨(R u120 Z2874 120),(R (R (R Z7433 u16 16) u80 80) u88 88),(R u120 Z2874 120),(R u120 Z2874 120)⟩⟩,⟨⟨Z276,(R (R (R Z4583 u62 62) u100 100) u126 126),Z276,Z276⟩,⟨(R u93 Z1287 93),(R Z5710 u100 100),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2222,Z6584,Z2222,Z2222⟩,⟨Z3105,Z7733,Z3105,Z3105⟩⟩,⟨⟨Z459,Z4827,Z459,Z459⟩,⟨(R u29 Z1483 29),Z6024,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨Z2435,(R Z6841 u44 44),Z2435,Z2435⟩,Z3462⟩,⟨⟨Z593,(R (R Z5078 u20 20) u100 100),Z593,Z593⟩,⟨Z1765,Z6212,Z1765,Z1765⟩,⟨(R u49 Z2579 49),(R Z7138 u44 44),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3733⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4156,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1023,(R (R Z5363 u20 20) u100 100),Z1023,Z1023⟩,⟨(R u120 Z2076 120),Z6432,(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨(R u113 Z2934 113),(R (R Z7451 u16 16) u80 80),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z295,(R (R Z4701 u62 62) u126 126),Z295,Z295⟩,⟨Z1348,(R (R (R Z5788 u62 62) u100 100) u126 126),Z1348,Z1348⟩,⟨(R u124 Z2274 124),(R Z6632 u44 44),(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨Z3264,Z7785,Z3264,Z3264⟩⟩,⟨⟨Z496,(R (R Z4903 u62 62) u126 126),Z496,Z496⟩,⟨(R u29 Z1505 29),Z6066,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R Z2485 u80 80),(R (R Z6886 u16 16) u80 80),(R Z2485 u80 80),(R Z2485 u80 80)⟩,Z3545⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z5125 u62 62) u126 126),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1831,(R (R Z6298 u16 16) u80 80),Z1831,Z1831⟩,⟨Z2628,Z7248,Z2628,Z2628⟩,Z3774⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3861,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z750,(R Z5197 u20 20),Z750,Z750⟩,⟨Z1951,(R (R Z6328 u16 16) u80 80),Z1951,Z1951⟩,⟨Z2753,Z7345,Z2753,Z2753⟩⟩,⟨⟨Z175,(R (R (R Z4306 u20 20) u62 62) u126 126),Z175,Z175⟩,⟨Z1107,Z5463,Z1107,Z1107⟩,⟨Z2166,Z6498,Z2166,Z2166⟩,⟨(R u124 (R u91 Z3032 91) 124),(R (R Z7475 u16 16) u80 80),(R u124 (R u91 Z3032 91) 124),(R u124 (R u91 Z3032 91) 124)⟩⟩,⟨⟨Z357,Z4757,Z357,Z357⟩,⟨Z1413,Z5942,Z1413,Z1413⟩,⟨(R u109 Z2324 109),Z6756,(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3335⟩,⟨⟨(R Z536 u27 27),Z4959,(R Z536 u27 27),(R Z536 u27 27)⟩,⟨(R (R Z1654 u88 88) u95 95),Z6116,(R (R Z1654 u88 88) u95 95),(R (R Z1654 u88 88) u95 95)⟩,⟨(R u113 Z2515 113),Z6954,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3641⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4011 u100 100),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z907 u20 20),Z5261,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u39 Z1978 39),Z6360,(R u39 Z1978 39),(R u39 Z1978 39)⟩,⟨(R u120 Z2815 120),(R (R (R Z7411 u16 16) u80 80) u88 88),(R u120 Z2815 120),(R u120 Z2815 120)⟩⟩,⟨⟨Z244,Z4520,Z244,Z244⟩,⟨(R u87 Z1193 87),(R (R (R Z5615 u62 62) u100 100) u126 126),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z2188,Z6556,Z2188,Z2188⟩,⟨(R u124 Z3092 124),(R (R Z7660 u44 44) u88 88),(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),(R Z4790 u20 20),(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨Z1451,Z5998,Z1451,Z1451⟩,⟨(R u45 Z2394 45),(R (R Z6791 u16 16) u80 80),(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3399⟩,⟨⟨(R u91 Z558 91),(R (R Z5045 u62 62) u126 126),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1730,(R (R Z6176 u16 16) u80 80),Z1730,Z1730⟩,⟨(R u113 Z2552 113),(R (R Z7068 u16 16) u80 80),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3699⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4095,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R (R Z957 u20 20) u23 23) u27 27),(R Z5314 u20 20),(R (R (R Z957 u20 20) u23 23) u27 27),(R (R (R Z957 u20 20) u23 23) u27 27)⟩,⟨(R u39 Z2032 39),Z6398,(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨(R u120 Z2883 120),(R (R (R Z7437 u16 16) u44 44) u80 80),(R u120 Z2883 120),(R u120 Z2883 120)⟩⟩,⟨⟨Z283,Z4600,Z283,Z283⟩,⟨Z1307,Z5724,Z1307,Z1307⟩,⟨Z2231,(R Z6602 u44 44),Z2231,Z2231⟩,⟨(R u109 (R u93 Z3147 93) 109),Z7740,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z471,(R (R Z4836 u62 62) u126 126),Z471,Z471⟩,⟨(R u93 Z1488 93),(R (R Z6042 u16 16) u80 80),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R (R Z2459 u16 16) u46 46),Z6848,(R (R Z2459 u16 16) u46 46),(R (R Z2459 u16 16) u46 46)⟩,Z3467⟩,⟨⟨Z600,(R Z5087 u20 20),Z600,Z600⟩,⟨(R (R Z1812 u100 100) u103 103),Z6242,(R (R Z1812 u100 100) u103 103),(R (R Z1812 u100 100) u103 103)⟩,⟨(R u49 Z2589 49),(R (R Z7189 u16 16) u80 80),(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3741⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4183 u62 62) u126 126),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1030,(R (R Z5375 u20 20) u100 100),Z1030,Z1030⟩,⟨(R u45 Z2090 45),Z6442,(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨(R Z2970 u60 60),(R (R Z7455 u16 16) u80 80),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z299,(R (R Z4729 u62 62) u126 126),Z299,Z299⟩,⟨Z1355,(R (R Z5809 u62 62) u126 126),Z1355,Z1355⟩,⟨Z2281,(R Z6644 u44 44),Z2281,Z2281⟩,(R u124 Z3297 124)⟩,⟨⟨Z500,Z4912,Z500,Z500⟩,⟨(R u93 Z1528 93),(R Z6074 u44 44),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u49 Z2491 49),Z6896,(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3581⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z5146 u62 62) u126 126),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R Z1842 u44 44),(R (R Z6306 u16 16) u80 80),(R Z1842 u44 44),(R Z1842 u44 44)⟩,⟨(R (R Z2652 u20 20) u60 60),(R Z7258 u44 44),(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩,Z3797⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3880,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z776 u95 95),(R Z5207 u20 20),(R Z776 u95 95),(R Z776 u95 95)⟩,⟨Z1962,(R (R Z6340 u16 16) u80 80),Z1962,Z1962⟩,⟨(R (R Z2758 u56 56) u62 62),Z7362,(R (R Z2758 u56 56) u62 62),(R (R Z2758 u56 56) u62 62)⟩⟩,⟨⟨Z184,Z4328,Z184,Z184⟩,⟨Z1138,(R (R Z5479 u62 62) u126 126),Z1138,Z1138⟩,⟨Z2175,Z6524,Z2175,Z2175⟩,⟨(R u91 Z3044 91),(R (R Z7482 u16 16) u80 80),(R u91 Z3044 91),(R u91 Z3044 91)⟩⟩,⟨⟨Z365,(R (R Z4766 u62 62) u126 126),Z365,Z365⟩,⟨(R (R Z1439 u20 20) u60 60),Z5962,(R (R Z1439 u20 20) u60 60),(R (R Z1439 u20 20) u60 60)⟩,⟨(R u109 Z2356 109),Z6770,(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3352⟩,⟨⟨Z543,Z4980,Z543,Z543⟩,⟨Z1659,Z6130,Z1659,Z1659⟩,⟨(R u49 Z2523 49),Z6966,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3651⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4027,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z922,(R Z5271 u100 100),Z922,Z922⟩,⟨(R u39 Z1989 39),(R Z6374 u44 44),(R u39 Z1989 39),(R u39 Z1989 39)⟩,⟨(R u120 (R u87 Z2822 87) 120),(R (R Z7422 u16 16) u80 80),(R u120 (R u87 Z2822 87) 120),(R u120 (R u87 Z2822 87) 120)⟩⟩,⟨⟨Z261,(R (R Z4545 u62 62) u126 126),Z261,Z261⟩,⟨(R (R (R u87 Z1199 87) u88 88) u95 95),Z5624,(R (R (R u87 Z1199 87) u88 88) u95 95),(R (R (R u87 Z1199 87) u88 88) u95 95)⟩,⟨Z2205,Z6564,Z2205,Z2205⟩,⟨(R u124 Z3097 124),Z7691,(R u124 Z3097 124),(R u124 Z3097 124)⟩⟩,⟨⟨(R (R Z404 u80 80) u88 88),(R Z4798 u20 20),(R (R Z404 u80 80) u88 88),(R (R Z404 u80 80) u88 88)⟩,⟨(R u124 Z1457 124),Z6006,(R u124 Z1457 124),(R u124 Z1457 124)⟩,⟨(R u45 Z2398 45),(R Z6820 u88 88),(R u45 Z2398 45),(R u45 Z2398 45)⟩,Z3433⟩,⟨⟨Z568,Z5058,Z568,Z568⟩,⟨Z1737,Z6192,Z1737,Z1737⟩,⟨(R u113 Z2556 113),(R (R Z7074 u16 16) u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3710⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4116 u62 62) u126 126),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u91 (R u87 Z967 87) 91),(R (R (R Z5325 u20 20) u62 62) u126 126),(R u91 (R u87 Z967 87) 91),(R u91 (R u87 Z967 87) 91)⟩,⟨(R u39 Z2039 39),Z6414,(R u39 Z2039 39),(R u39 Z2039 39)⟩,⟨(R u120 (R Z2890 u88 88) 120),(R (R Z7443 u16 16) u80 80),(R u120 (R Z2890 u88 88) 120),(R u120 (R Z2890 u88 88) 120)⟩⟩,⟨⟨Z287,Z4651,Z287,Z287⟩,⟨Z1323,Z5742,Z1323,Z1323⟩,⟨Z2237,Z6610,Z2237,Z2237⟩,⟨Z3232,(R Z7748 u44 44),Z3232,Z3232⟩⟩,⟨⟨Z478,Z4858,Z478,Z478⟩,⟨(R u93 Z1496 93),Z6048,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨Z2469,Z6855,Z2469,Z2469⟩,Z3495⟩,⟨⟨Z611,Z5093,Z611,Z611⟩,⟨(R Z1817 u103 103),Z6262,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2605 113),(R (R Z7193 u16 16) u80 80),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3760⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4203,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1037 u88 88),(R (R (R Z5406 u20 20) u62 62) u126 126),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R u109 Z2116 109),(R Z6460 u88 88),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u124 Z2987 124),(R (R Z7460 u16 16) u80 80),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨(R u39 Z318 39),Z4734,(R u39 Z318 39),(R u39 Z318 39)⟩,⟨Z1359,(R (R Z5852 u62 62) u126 126),Z1359,Z1359⟩,⟨(R (R u45 Z2312 45) u46 46),Z6660,(R (R u45 Z2312 45) u46 46),(R (R u45 Z2312 45) u46 46)⟩,(R u124 (R u120 Z3307 120) 124)⟩,⟨⟨Z504,Z4922,Z504,Z504⟩,⟨(R u93 Z1534 93),Z6081,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u49 Z2502 49),(R (R Z6933 u16 16) u80 80),(R u49 Z2502 49),(R u49 Z2502 49)⟩,Z3591⟩,⟨⟨(R (R Z693 u16 16) u46 46),Z5158,(R (R Z693 u16 16) u46 46),(R (R Z693 u16 16) u46 46)⟩,⟨(R u109 Z1906 109),(R (R Z6311 u16 16) u80 80),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u120 Z2661 120),(R (R Z7296 u16 16) u80 80),(R u120 Z2661 120),(R u120 Z2661 120)⟩,Z3813⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3885,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u49 (R u1 Z850 1) 49),Z5215,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1968,(R (R Z6344 u16 16) u80 80),Z1968,Z1968⟩,⟨Z2770,(R Z7377 u44 44),Z2770,Z2770⟩⟩,⟨⟨(R Z191 u100 100),Z4336,(R Z191 u100 100),(R Z191 u100 100)⟩,⟨(R Z1143 u88 88),(R (R Z5501 u62 62) u126 126),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z2179,Z6540,Z2179,Z2179⟩,⟨(R u124 Z3084 124),(R (R Z7487 u16 16) u80 80),(R u124 Z3084 124),(R u124 Z3084 124)⟩⟩,⟨⟨(R Z375 u16 16),Z4773,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R u124 (R u91 Z1443 91) 124),Z5974,(R u124 (R u91 Z1443 91) 124),(R u124 (R u91 Z1443 91) 124)⟩,⟨(R u109 Z2362 109),(R (R (R Z6781 u16 16) u80 80) u88 88),(R u109 Z2362 109),(R u109 Z2362 109)⟩,Z3359⟩,⟨⟨Z547,Z5005,Z547,Z547⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6140,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2528 49),Z6996,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3671⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4051,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z927,Z5284,Z927,Z927⟩,⟨(R u39 Z1995 39),Z6382,(R u39 Z1995 39),(R u39 Z1995 39)⟩,⟨(R u120 Z2868 120),(R (R (R Z7426 u16 16) u80 80) u88 88),(R u120 Z2868 120),(R u120 Z2868 120)⟩⟩,⟨⟨Z267,(R Z4553 u100 100),Z267,Z267⟩,⟨(R (R (R Z1224 u20 20) u23 23) u56 56),Z5642,(R (R (R Z1224 u20 20) u23 23) u56 56),(R (R (R Z1224 u20 20) u23 23) u56 56)⟩,⟨(R Z2212 u44 44),(R Z6576 u44 44),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u124 Z3101 124),(R Z7698 u44 44),(R u124 Z3101 124),(R u124 Z3101 124)⟩⟩,⟨⟨(R u65 Z440 65),Z4804,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u29 Z1471 29),Z6014,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u109 Z2420 109),Z6831,(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3454⟩,⟨⟨(R (R Z587 u16 16) u44 44),Z5072,(R (R Z587 u16 16) u44 44),(R (R Z587 u16 16) u44 44)⟩,⟨(R Z1760 u100 100),Z6200,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2575,(R (R Z7080 u16 16) u80 80),Z2575,Z2575⟩,Z3718⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4139,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u91 (R u87 Z980 87) 91),(R Z5345 u20 20),(R u91 (R u87 Z980 87) 91),(R u91 (R u87 Z980 87) 91)⟩,⟨Z2048,(R Z6422 u44 44),Z2048,Z2048⟩,⟨(R u49 Z2907 49),(R (R Z7447 u16 16) u80 80),(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨Z291,(R (R Z4687 u62 62) u126 126),Z291,Z291⟩,⟨Z1337,(R (R (R Z5759 u62 62) u100 100) u126 126),Z1337,Z1337⟩,⟨Z2241,Z6618,Z2241,Z2241⟩,⟨Z3258,Z7774,Z3258,Z3258⟩⟩,⟨⟨Z489,Z4875,Z489,Z489⟩,⟨Z1500,Z6058,Z1500,Z1500⟩,⟨Z2478,(R Z6863 u44 44),Z2478,Z2478⟩,Z3501⟩,⟨⟨Z615,Z5116,Z615,Z615⟩,⟨Z1824,Z6280,Z1824,Z1824⟩,⟨(R u113 Z2615 113),(R (R Z7200 u16 16) u80 80),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3764⟩⟩,⟨⟨⟨Z159,Z4231,Z159,Z159⟩,⟨(R Z1041 u88 88),(R Z5433 u100 100),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z2136,(R Z6470 u88 88),Z2136,Z2136⟩,⟨Z2999,(R (R Z7464 u16 16) u80 80),Z2999,Z2999⟩⟩,⟨⟨(R u87 Z332 87),Z4742,(R u87 Z332 87),(R u87 Z332 87)⟩,⟨(R u91 Z1396 91),Z5883,(R u91 Z1396 91),(R u91 Z1396 91)⟩,⟨(R u109 Z2316 109),Z6680,(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3317⟩,⟨⟨Z508,(R Z4939 u20 20),Z508,Z508⟩,⟨Z1606,Z6090,Z1606,Z1606⟩,⟨(R u113 Z2507 113),(R (R Z6938 u16 16) u80 80),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3615⟩,⟨⟨(R Z718 u80 80),Z5173,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨Z1931,(R (R Z6316 u16 16) u80 80),Z1931,Z1931⟩,⟨(R u124 Z2669 124),(R (R (R Z7300 u16 16) u44 44) u80 80),(R u124 Z2669 124),(R u124 Z2669 124)⟩,Z3842⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3854,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z746 u16 16),(R (R Z5192 u62 62) u126 126),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R Z1945 u46 46),(R (R (R Z6323 u16 16) u44 44) u80 80),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u113 Z2719 113),(R Z7313 u44 44),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R Z166 u20 20),(R Z4254 u20 20),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u93 (R u87 Z1083 87) 93),Z5457,(R u93 (R u87 Z1083 87) 93),(R u93 (R u87 Z1083 87) 93)⟩,⟨(R (R Z2159 u44 44) u46 46),(R Z6484 u88 88),(R (R Z2159 u44 44) u46 46),(R (R Z2159 u44 44) u46 46)⟩,⟨(R u124 (R u91 Z3029 91) 124),(R (R (R Z7470 u16 16) u44 44) u80 80),(R u124 (R u91 Z3029 91) 124),(R u124 (R u91 Z3029 91) 124)⟩⟩,⟨⟨Z353,(R Z4752 u20 20),Z353,Z353⟩,⟨(R (R u91 Z1409 91) u95 95),Z5923,(R (R u91 Z1409 91) u95 95),(R (R u91 Z1409 91) u95 95)⟩,⟨(R u109 Z2321 109),(R (R Z6733 u16 16) u80 80),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3327⟩,⟨⟨Z513,(R Z4946 u20 20),Z513,Z513⟩,⟨(R Z1631 u16 16),(R (R Z6110 u16 16) u80 80),(R Z1631 u16 16),(R Z1631 u16 16)⟩,⟨(R u113 Z2512 113),Z6946,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3633⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z3988 u20 20),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z883,Z5242,Z883,Z883⟩,⟨Z1974,(R Z6354 u88 88),Z1974,Z1974⟩,⟨Z2787,(R (R Z7406 u16 16) u80 80),Z2787,Z2787⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z4463 u62 62) u126 126),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u87 Z1186 87),(R (R Z5606 u62 62) u126 126),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z2185,Z6550,Z2185,Z2185⟩,⟨(R u124 Z3089 124),(R (R Z7645 u44 44) u88 88),(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨Z383,(R Z4786 u20 20),Z383,Z383⟩,⟨(R u124 (R u91 Z1448 91) 124),Z5992,(R u124 (R u91 Z1448 91) 124),(R u124 (R u91 Z1448 91) 124)⟩,⟨(R u45 Z2385 45),(R (R (R Z6786 u16 16) u44 44) u80 80),(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3394⟩,⟨⟨(R u91 Z555 91),Z5037,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1712,Z6162,Z1712,Z1712⟩,⟨(R u113 Z2549 113),(R Z7016 u44 44),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3682⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4083 u100 100),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z933,(R (R Z5305 u62 62) u126 126),Z933,Z933⟩,⟨(R u39 Z2002 39),Z6390,(R u39 Z2002 39),(R u39 Z2002 39)⟩,⟨(R u120 Z2877 120),(R (R Z7434 u16 16) u80 80),(R u120 Z2877 120),(R u120 Z2877 120)⟩⟩,⟨⟨Z277,(R (R (R Z4584 u62 62) u100 100) u126 126),Z277,Z277⟩,⟨(R u93 (R u91 Z1292 91) 93),(R (R (R Z5715 u62 62) u100 100) u126 126),(R u93 (R u91 Z1292 91) 93),(R u93 (R u91 Z1292 91) 93)⟩,⟨Z2223,Z6586,Z2223,Z2223⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z7734 u44 44),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z460,(R Z4828 u100 100),Z460,Z460⟩,⟨(R u93 Z1485 93),Z6030,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R (R Z2456 u44 44) u46 46),Z6842,(R (R Z2456 u44 44) u46 46),(R (R Z2456 u44 44) u46 46)⟩,Z3463⟩,⟨⟨Z594,(R Z5079 u20 20),Z594,Z594⟩,⟨(R u39 Z1770 39),Z6224,(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u49 Z2586 49),(R Z7152 u44 44),(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3735⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4163,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1024,(R Z5366 u20 20),Z1024,Z1024⟩,⟨(R (R Z2078 u100 100) u103 103),Z6434,(R (R Z2078 u100 100) u103 103),(R (R Z2078 u100 100) u103 103)⟩,⟨Z2942,(R (R Z7452 u16 16) u80 80),Z2942,Z2942⟩⟩,⟨⟨Z296,(R (R Z4702 u62 62) u126 126),Z296,Z296⟩,⟨Z1350,(R (R Z5800 u62 62) u126 126),Z1350,Z1350⟩,⟨Z2275,(R Z6636 u44 44),Z2275,Z2275⟩,⟨Z3274,Z7806,Z3274,Z3274⟩⟩,⟨⟨Z497,(R Z4905 u20 20),Z497,Z497⟩,⟨(R u29 Z1506 29),Z6068,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R Z2486 u80 80),Z6891,(R Z2486 u80 80),(R Z2486 u80 80)⟩,Z3546⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z5126,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1834,(R (R Z6300 u16 16) u80 80),Z1834,Z1834⟩,⟨(R (R Z2649 u56 56) u60 60),(R Z7250 u44 44),(R (R Z2649 u56 56) u60 60),(R (R Z2649 u56 56) u60 60)⟩,Z3793⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3866,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z771 u80 80) u95 95),(R Z5199 u20 20),(R (R Z771 u80 80) u95 95),(R (R Z771 u80 80) u95 95)⟩,⟨Z1954,(R (R Z6330 u16 16) u80 80),Z1954,Z1954⟩,⟨(R (R Z2755 u56 56) u62 62),Z7353,(R (R Z2755 u56 56) u62 62),(R (R Z2755 u56 56) u62 62)⟩⟩,⟨⟨Z178,(R (R (R Z4307 u20 20) u62 62) u126 126),Z178,Z178⟩,⟨Z1108,(R Z5464 u100 100),Z1108,Z1108⟩,⟨Z2170,Z6500,Z2170,Z2170⟩,⟨(R u124 Z3033 124),(R (R Z7477 u16 16) u80 80),(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨Z359,(R Z4758 u100 100),Z359,Z359⟩,⟨Z1425,Z5954,Z1425,Z1425⟩,⟨(R u109 Z2325 109),Z6758,(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3337⟩,⟨⟨Z539,Z4960,Z539,Z539⟩,⟨(R (R Z1655 u80 80) u95 95),Z6118,(R (R Z1655 u80 80) u95 95),(R (R Z1655 u80 80) u95 95)⟩,⟨(R u113 Z2516 113),Z6961,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3642⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4012 u100 100),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z908,Z5262,Z908,Z908⟩,⟨(R u39 Z1983 39),Z6362,(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨(R u120 (R u87 Z2817 87) 120),(R (R Z7414 u16 16) u80 80),(R u120 (R u87 Z2817 87) 120),(R u120 (R u87 Z2817 87) 120)⟩⟩,⟨⟨Z247,Z4527,Z247,Z247⟩,⟨(R (R (R u87 Z1195 87) u88 88) u95 95),Z5618,(R (R (R u87 Z1195 87) u88 88) u95 95),(R (R (R u87 Z1195 87) u88 88) u95 95)⟩,⟨Z2189,Z6558,Z2189,Z2189⟩,⟨(R u124 Z3093 124),(R (R Z7667 u44 44) u88 88),(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨(R Z401 u80 80),(R Z4792 u20 20),(R Z401 u80 80),(R Z401 u80 80)⟩,⟨(R u124 Z1452 124),Z6000,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u45 Z2395 45),(R (R Z6792 u16 16) u80 80),(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3413⟩,⟨⟨Z560,(R (R Z5049 u62 62) u126 126),Z560,Z560⟩,⟨Z1734,Z6178,Z1734,Z1734⟩,⟨(R u113 Z2553 113),(R (R (R Z7070 u16 16) u80 80) u88 88),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3706⟩⟩,⟨⟨⟨Z88,Z4099,Z88,Z88⟩,⟨(R (R (R Z958 u20 20) u23 23) u27 27),(R (R Z5317 u20 20) u100 100),(R (R (R Z958 u20 20) u23 23) u27 27),(R (R (R Z958 u20 20) u23 23) u27 27)⟩,⟨(R u39 Z2034 39),(R Z6402 u88 88),(R u39 Z2034 39),(R u39 Z2034 39)⟩,⟨(R u120 Z2887 120),(R (R Z7438 u16 16) u80 80),(R u120 Z2887 120),(R u120 Z2887 120)⟩⟩,⟨⟨Z284,(R (R Z4615 u62 62) u126 126),Z284,Z284⟩,⟨Z1310,(R (R Z5736 u62 62) u126 126),Z1310,Z1310⟩,⟨Z2232,(R Z6604 u44 44),Z2232,Z2232⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7742,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z472,Z4837,Z472,Z472⟩,⟨(R u93 Z1493 93),(R (R Z6043 u16 16) u80 80),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R (R (R Z2461 u16 16) u44 44) u46 46),(R Z6849 u44 44),(R (R (R Z2461 u16 16) u44 44) u46 46),(R (R (R Z2461 u16 16) u44 44) u46 46)⟩,Z3488⟩,⟨⟨Z605,Z5089,Z605,Z605⟩,⟨(R (R Z1813 u100 100) u103 103),Z6254,(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨(R u49 Z2590 49),(R (R (R Z7190 u16 16) u80 80) u88 88),(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4184 u62 62) u126 126),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1031,(R (R (R (R Z5380 u20 20) u62 62) u100 100) u126 126),Z1031,Z1031⟩,⟨Z2107,(R Z6452 u88 88),Z2107,Z2107⟩,⟨(R u124 Z2975 124),(R (R Z7456 u16 16) u80 80),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨Z300,(R (R Z4731 u62 62) u126 126),Z300,Z300⟩,⟨Z1356,(R (R Z5816 u62 62) u126 126),Z1356,Z1356⟩,⟨(R u124 Z2284 124),Z6654,(R u124 Z2284 124),(R u124 Z2284 124)⟩,(R u120 Z3298 120)⟩,⟨⟨Z501,Z4916,Z501,Z501⟩,⟨(R u93 Z1529 93),(R Z6076 u44 44),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u49 Z2493 49),(R (R Z6902 u16 16) u80 80),(R u49 Z2493 49),(R u49 Z2493 49)⟩,Z3582⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z5147,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R Z1844 u44 44),(R (R Z6308 u16 16) u80 80),(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨(R (R (R Z2653 u20 20) u56 56) u60 60),Z7259,(R (R (R Z2653 u20 20) u56 56) u60 60),(R (R (R Z2653 u20 20) u56 56) u60 60)⟩,Z3799⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3881,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z5209,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1963,(R (R Z6341 u16 16) u80 80),Z1963,Z1963⟩,⟨(R (R Z2760 u56 56) u62 62),(R Z7363 u44 44),(R (R Z2760 u56 56) u62 62),(R (R Z2760 u56 56) u62 62)⟩⟩,⟨⟨Z188,(R Z4330 u100 100),Z188,Z188⟩,⟨Z1140,Z5480,Z1140,Z1140⟩,⟨Z2176,Z6534,Z2176,Z2176⟩,⟨(R u124 Z3081 124),(R (R Z7484 u16 16) u80 80),(R u124 Z3081 124),(R u124 Z3081 124)⟩⟩,⟨⟨Z366,Z4767,Z366,Z366⟩,⟨(R u91 Z1440 91),Z5966,(R u91 Z1440 91),(R u91 Z1440 91)⟩,⟨(R u109 Z2357 109),Z6771,(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3353⟩,⟨⟨(R u91 Z544 91),Z4982,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6134,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2524 49),Z6983,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3652⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4043 u62 62) u126 126),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z923,(R (R (R Z5275 u62 62) u100 100) u126 126),Z923,Z923⟩,⟨(R u39 Z1990 39),(R Z6376 u44 44),(R u39 Z1990 39),(R u39 Z1990 39)⟩,⟨(R u87 Z2828 87),(R (R (R Z7423 u16 16) u80 80) u88 88),(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨Z262,(R (R Z4547 u62 62) u126 126),Z262,Z262⟩,⟨(R (R u87 Z1200 87) u95 95),Z5632,(R (R u87 Z1200 87) u95 95),(R (R u87 Z1200 87) u95 95)⟩,⟨Z2209,Z6570,Z2209,Z2209⟩,⟨(R u124 Z3098 124),Z7695,(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨(R (R Z405 u80 80) u88 88),Z4800,(R (R Z405 u80 80) u88 88),(R (R Z405 u80 80) u88 88)⟩,⟨(R u124 Z1458 124),Z6008,(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u109 Z2409 109),(R Z6821 u88 88),(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3434⟩,⟨⟨Z573,Z5062,Z573,Z573⟩,⟨Z1755,Z6194,Z1755,Z1755⟩,⟨(R u113 Z2557 113),(R (R (R Z7075 u16 16) u44 44) u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3712⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4123,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u87 Z968 87),(R Z5326 u20 20),(R u87 Z968 87),(R u87 Z968 87)⟩,⟨Z2041,Z6416,Z2041,Z2041⟩,⟨(R u120 (R Z2891 u88 88) 120),(R (R Z7444 u16 16) u80 80),(R u120 (R Z2891 u88 88) 120),(R u120 (R Z2891 u88 88) 120)⟩⟩,⟨⟨Z288,(R (R Z4667 u62 62) u126 126),Z288,Z288⟩,⟨Z1327,(R (R Z5745 u62 62) u126 126),Z1327,Z1327⟩,⟨Z2238,Z6612,Z2238,Z2238⟩,⟨Z3234,(R Z7750 u44 44),Z3234,Z3234⟩⟩,⟨⟨Z483,(R Z4859 u100 100),Z483,Z483⟩,⟨(R u93 Z1497 93),Z6050,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨Z2472,Z6857,Z2472,Z2472⟩,Z3496⟩,⟨⟨(R Z612 u80 80),Z5096,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1819,Z6270,Z1819,Z1819⟩,⟨(R u113 Z2612 113),(R (R Z7194 u16 16) u80 80),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3761⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4212,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1038 u88 88),(R (R (R Z5410 u20 20) u62 62) u126 126),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R u109 Z2121 109),(R Z6462 u88 88),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u124 Z2988 124),(R (R (R Z7461 u16 16) u44 44) u80 80),(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨Z328,(R Z4735 u20 20),Z328,Z328⟩,⟨(R u91 Z1388 91),(R (R Z5855 u62 62) u126 126),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u109 Z2313 109),Z6662,(R u109 Z2313 109),(R u109 Z2313 109)⟩,(R u124 (R u120 Z3308 120) 124)⟩,⟨⟨Z505,Z4926,Z505,Z505⟩,⟨(R u29 Z1556 29),Z6082,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2503 49),(R (R (R Z6934 u16 16) u80 80) u88 88),(R u49 Z2503 49),(R u49 Z2503 49)⟩,Z3595⟩,⟨⟨(R (R Z694 u16 16) u46 46),(R (R Z5163 u62 62) u126 126),(R (R Z694 u16 16) u46 46),(R (R Z694 u16 16) u46 46)⟩,⟨(R Z1920 u103 103),(R (R Z6312 u16 16) u80 80),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u124 Z2663 124),(R (R Z7297 u16 16) u80 80),(R u124 Z2663 124),(R u124 Z2663 124)⟩,Z3816⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3886,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R (R Z5220 u62 62) u126 126),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1969,(R (R Z6346 u16 16) u80 80),Z1969,Z1969⟩,⟨(R u120 Z2772 120),(R (R (R Z7399 u16 16) u80 80) u88 88),(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨(R Z192 u100 100),(R (R Z4363 u62 62) u126 126),(R Z192 u100 100),(R Z192 u100 100)⟩,⟨(R Z1144 u88 88),(R (R Z5508 u62 62) u126 126),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2180,(R Z6542 u44 44),Z2180,Z2180⟩,⟨(R u124 Z3085 124),(R (R Z7488 u16 16) u80 80),(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨(R Z377 u16 16),Z4775,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R u91 Z1444 91),Z5976,(R u91 Z1444 91),(R u91 Z1444 91)⟩,⟨(R u109 Z2364 109),(R (R Z6782 u16 16) u80 80),(R u109 Z2364 109),(R u109 Z2364 109)⟩,Z3373⟩,⟨⟨(R u91 Z548 91),(R (R Z5010 u62 62) u126 126),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6142 u44 44),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2529 49),(R Z7002 u44 44),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3672⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4052,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z929,(R (R Z5296 u62 62) u126 126),Z929,Z929⟩,⟨(R u39 Z1996 39),Z6383,(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨(R u120 Z2869 120),(R (R (R (R Z7427 u16 16) u44 44) u80 80) u88 88),(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩,⟨⟨Z268,(R Z4556 u100 100),Z268,Z268⟩,⟨(R (R (R Z1226 u20 20) u23 23) u56 56),(R (R Z5645 u62 62) u126 126),(R (R (R Z1226 u20 20) u23 23) u56 56),(R (R (R Z1226 u20 20) u23 23) u56 56)⟩,⟨Z2217,Z6578,Z2217,Z2217⟩,⟨(R u124 Z3102 124),Z7699,(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩,⟨⟨(R u65 Z441 65),Z4806,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u29 Z1472 29),Z6016,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u109 Z2421 109),Z6833,(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3455⟩,⟨⟨(R (R Z588 u16 16) u44 44),(R Z5073 u20 20),(R (R Z588 u16 16) u44 44),(R (R Z588 u16 16) u44 44)⟩,⟨(R Z1761 u100 100),Z6202,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u49 Z2576 49),(R (R Z7081 u16 16) u80 80),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3719⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4148,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1017,(R Z5346 u20 20),Z1017,Z1017⟩,⟨(R u120 Z2070 120),Z6426,(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨(R u113 Z2921 113),(R (R Z7448 u16 16) u80 80),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z292,(R (R Z4688 u62 62) u126 126),Z292,Z292⟩,⟨Z1341,(R (R (R Z5772 u62 62) u100 100) u126 126),Z1341,Z1341⟩,⟨Z2269,Z6620,Z2269,Z2269⟩,⟨(R Z3259 u95 95),Z7775,(R Z3259 u95 95),(R Z3259 u95 95)⟩⟩,⟨⟨Z491,(R (R Z4887 u62 62) u126 126),Z491,Z491⟩,⟨(R u29 Z1501 29),Z6060,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨Z2482,(R Z6864 u44 44),Z2482,Z2482⟩,Z3503⟩,⟨⟨(R Z616 u80 80),Z5118,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨Z1825,(R (R Z6294 u16 16) u80 80),Z1825,Z1825⟩,⟨(R u113 Z2616 113),Z7238,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3765⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R Z4247 u62 62) u126 126),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u93 (R u87 Z1070 87) 93),Z5434,(R u93 (R u87 Z1070 87) 93),(R u93 (R u87 Z1070 87) 93)⟩,⟨Z2144,(R Z6472 u88 88),Z2144,Z2144⟩,⟨(R Z3020 u60 60),(R (R Z7466 u16 16) u80 80),(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨(R u87 Z334 87),Z4744,(R u87 Z334 87),(R u87 Z334 87)⟩,⟨(R u91 Z1402 91),Z5886,(R u91 Z1402 91),(R u91 Z1402 91)⟩,⟨(R u109 Z2317 109),Z6692,(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3318⟩,⟨⟨Z509,(R Z4941 u20 20),Z509,Z509⟩,⟨Z1624,Z6092,Z1624,Z1624⟩,⟨(R u113 Z2508 113),(R (R Z6940 u16 16) u80 80),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3618⟩,⟨⟨(R Z719 u80 80),(R (R Z5176 u62 62) u126 126),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨Z1936,(R (R Z6318 u16 16) u80 80),Z1936,Z1936⟩,⟨(R u124 (R u120 Z2672 120) 124),(R (R Z7301 u16 16) u80 80),(R u124 (R u120 Z2672 120) 124),(R u124 (R u120 Z2672 120) 124)⟩,Z3843⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29788 ok29788)
