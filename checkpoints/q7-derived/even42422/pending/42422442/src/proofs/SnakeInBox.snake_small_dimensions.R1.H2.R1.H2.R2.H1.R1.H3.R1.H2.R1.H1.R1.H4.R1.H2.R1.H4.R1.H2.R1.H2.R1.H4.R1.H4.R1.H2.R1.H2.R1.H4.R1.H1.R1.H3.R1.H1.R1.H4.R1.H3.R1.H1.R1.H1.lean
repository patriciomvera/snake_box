import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H4_R1_H3_R1_H1_R1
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
private def s34834 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3260741) (lf 8707754990291166740488) (lf 57349)) (node (lf 1368103) (lf 117661435084835) (lf 1368103) (lf 1368103)) (node (lf 11953940559313576148996) (lf 112160789921822) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 15638241481) (lf 1080987063388209216) (lf 15638241481) (lf 15638241481))) (node (node (lf 13356032135) (lf 3219847) (lf 9076861011850404134926) (lf 13356032135)) (node (lf 8707709976289488437388) (lf 109955994943504) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 130305886822541) (lf 1080987063388209192) (lf 130305886822541) (lf 130305886822541)) (node (lf 1974385) (lf 1130484879457419272) (lf 1974385) (lf 1974385))) (node (node (lf 44531361898505) (lf 1144000075715338268) (lf 8707610890496253411364) (lf 44531361898505)) (node (lf 9002857885867424759972) (lf 1080981565829988368) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 778333) (lf 8264952088618760306734) (lf 778333) (lf 778333)) (node (lf 16577650871) (lf 1130537657895387172) (lf 16577650871) (lf 16577650871))) (node (node (lf 466953) (lf 1008901984982138926) (lf 107763951337540) (lf 466953)) (node (lf 1564851) (lf 1144026466008154140) (lf 1564851) (lf 1564851)) (node (lf 1876131) (lf 1144026467618766900) (lf 1876131) (lf 1876131)) (node (lf 3195149) (lf 1130537662727225452) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1204363) (lf 3359067) (lf 792716007184711692) (lf 1204363)) (node (lf 31338833174565) (lf 131952334995540) (lf 31338833174565) (lf 31338833174565)) (node (lf 14430052551) (lf 9371954882630858309662) (lf 14430052551) (lf 14430052551)) (node (lf 68727060930605) (lf 9371909869724328706120) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 1006739467) (lf 13691543619) (lf 7305658332095684329492) (lf 1006739467)) (node (lf 131403519221903) (lf 810743593928343568) (lf 131403519221903) (lf 131403519221903)) (node (lf 130855441318030) (lf 9371729710346070769708) (lf 130855441318030) (lf 130855441318030)) (node (lf 132507057856689) (lf 1130534357481406472) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 7748434236364146507923) (lf 1008895937332641822) (lf 9076626836764408348708) (lf 7748434236364146507923)) (node (lf 93696104730989123407855638) (lf 112160655343644) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9224371956932425629850) (lf 1144009971319963694) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 1040507) (lf 101166881374235) (lf 1040507) (lf 1040507))) (node (node (lf 14832345237) (lf 100066497396790) (lf 8781532985775163473976) (lf 14832345237)) (node (lf 4094074925) (lf 86865713889310) (lf 4094074925) (lf 4094074925)) (node (lf 7315693637) (lf 1008906378532094006) (lf 7315693637) (lf 7315693637)) (node (lf 3473693) (lf 666607517010395144) (lf 3473693) (lf 3473693)))) (node (node (node (lf 4630814725) (lf 3178857) (lf 1044931879969292300) (lf 4630814725)) (node (lf 90068884478223274941366282) (lf 1135030262339436640) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 7047028807) (lf 1080962874132037672) (lf 7047028807) (lf 7047028807)) (node (lf 139104127590573) (lf 1080987069562355808) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 112710479093899) (lf 117658683621392) (lf 6125057705276382412822) (lf 112710479093899)) (node (lf 3691405331) (lf 1144013269854748688) (lf 3691405331) (lf 3691405331)) (node (lf 1089988771729391762) (lf 963864884029161516) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 68727329415221) (lf 1130531059349127182) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 1237015) (lf 13690535971) (lf 828759099599945766) (lf 1237015)) (node (lf 7010591510958326464662) (lf 9371720694350722990108) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 8523620447) (lf 1144009971320127534) (lf 8523620447) (lf 8523620447)) (node (lf 115457101795695841518534718) (lf 138001057972280) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 1294492) (lf 10939433024) (lf 9076870042139403075640) (lf 1294492)) (node (lf 4362592287) (lf 783713200876404766) (lf 4362592287) (lf 4362592287)) (node (lf 1892455) (lf 1080963973643927606) (lf 1892455) (lf 1892455)) (node (lf 3375401) (lf 9076536749378697986056) (lf 3375401) (lf 3375401)))) (node (node (node (lf 4764803079) (lf 3482023) (lf 8560027918612425900046) (lf 4764803079)) (node (lf 97318390292621) (lf 1008892084880637968) (lf 97318390292621) (lf 97318390292621)) (node (lf 127556839325892) (lf 1008916274136809512) (lf 127556839325892) (lf 127556839325892)) (node (lf 13503521126143666995246) (lf 8855446079352376918102) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 25840603750407) (lf 85766403784732) (lf 96767090229270) (lf 25840603750407)) (node (lf 93089501971846011145191444) (lf 109956800512016) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 999917328870719638) (lf 963864884029325356) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 69826975260727) (lf 1130534358420930582) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 118209782210711) (lf 94568939421740) (lf 7305793449980110340134) (lf 118209782210711)) (node (lf 4362543145) (lf 900805692213428252) (lf 4362543145) (lf 4362543145)) (node (lf 6510338129) (lf 98961684168756) (lf 6510338129) (lf 6510338129)) (node (lf 3187075) (lf 1130531063107223622) (lf 3187075) (lf 3187075))) (node (node (lf 29140078370853) (lf 112163609403464) (lf 9076897092324469669996) (lf 29140078370853)) (node (lf 1441187619047702584) (lf 9297978755151535980574) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 16040911047) (lf 1144024264971190336) (lf 16040911047) (lf 16040911047)) (node (lf 3506487) (lf 1098975075229401096) (lf 3506487) (lf 3506487))))) (node (node (node (node (lf 548871) (lf 3211591) (lf 1062924286098538504) (lf 548871)) (node (lf 88859811120685952419553314) (lf 123158994116704) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 125907571875973) (lf 1144026466142371870) (lf 125907571875973) (lf 125907571875973)) (node (lf 7449960491) (lf 112163608494152) (lf 7449960491) (lf 7449960491))) (node (node (lf 2751602697) (lf 3441021) (lf 675621313334919188) (lf 2751602697)) (node (lf 61026049777679) (lf 123151745089552) (lf 61026049777679) (lf 61026049777679)) (node (lf 1062970472097464460) (lf 1144046255204073512) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 62129722695761) (lf 747682759421771784) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1225023080250851336) (lf 810737553727979550) (lf 96768029753380) (lf 1225023080250851336)) (node (lf 9002857885867424645268) (lf 1135030259721961488) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1827037) (lf 7379517380278345973806) (lf 1827037) (lf 1827037)) (node (lf 2023669) (lf 138000521805862) (lf 2023669) (lf 2023669))) (node (node (lf 221203) (lf 1144009973803499566) (lf 127555160834128) (lf 221203)) (node (lf 1466539) (lf 1144000075715477532) (lf 1466539) (lf 1466539)) (node (lf 1892515) (lf 1144013269855010868) (lf 1892515) (lf 1892515)) (node (lf 3244303) (lf 1130538762373087342) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1597587) (lf 3318163) (lf 7231862344203410636812) (lf 1597587)) (node (lf 57728185999399) (lf 139648916504660) (lf 57728185999399) (lf 57728185999399)) (node (lf 118210990497927) (lf 1080958476085461032) (lf 118210990497927) (lf 118210990497927)) (node (lf 139104396091627) (lf 9298239987019668127816) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 11476787339) (lf 86865915133968) (lf 882802293920530452) (lf 11476787339)) (node (lf 8781505959783715651750) (lf 112161863352336) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 62128917192777) (lf 8855247897879028072492) (lf 62128917192777) (lf 62128917192777)) (node (lf 1990771) (lf 1130493675819008012) (lf 1990771) (lf 1990771))) (node (node (lf 3557007381) (lf 1134996726899245086) (lf 8707745998485074772004) (lf 3557007381)) (node (lf 101717107957911) (lf 1144000075715117084) (lf 101717107957911) (lf 101717107957911)) (node (lf 6510321693) (lf 8265042160611307880494) (lf 6510321693) (lf 6510321693)) (node (lf 2056427) (lf 138001998282822) (lf 2056427) (lf 2056427))) (node (node (lf 1302559) (lf 1008906378532012067) (lf 8781541992974418231352) (lf 1302559)) (node (lf 8389107757) (lf 1080950779504033822) (lf 8389107757) (lf 8389107757)) (node (lf 6778560549) (lf 900819986669961270) (lf 6778560549) (lf 6778560549)) (node (lf 3408159) (lf 792716006916276232) (lf 3408159) (lf 3408159)))) (node (node (node (lf 13221568645) (lf 3309929) (lf 9002839847275296391180) (lf 13221568645)) (node (lf 11745452171) (lf 1144037459110920259) (lf 11745452171) (lf 11745452171)) (node (lf 57729796874309) (lf 112162400288808) (lf 57729796874309) (lf 57729796874309)) (node (lf 9298240007368016167084) (lf 1144046260438679664) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 112711552835717) (lf 123158389325840) (lf 7305649325995941199894) (lf 112711552835717)) (node (lf 12148170899) (lf 963870381587218448) (lf 12148170899) (lf 12148170899)) (node (lf 64327135043605) (lf 918844286689673260) (lf 64327135043605) (lf 64327135043605)) (node (lf 13724936101522781798452) (lf 138000521658388) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 3691241495) (lf 117658683621416) (lf 1044931881714122790) (lf 3691241495)) (node (lf 9076653869361651826838) (lf 783712102706954268) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 8523603999) (lf 9371909855430677545006) (lf 8523603999) (lf 8523603999)) (node (lf 17114718399) (lf 1130537659237564472) (lf 17114718399) (lf 17114718399))) (node (node (lf 1835166) (lf 117653516083264) (lf 1044942872669454404) (lf 1835166)) (node (lf 8523341879) (lf 7895990176750040891422) (lf 8523341879) (lf 8523341879)) (node (lf 7047274535) (lf 8855401025763917086774) (lf 7047274535) (lf 7047274535)) (node (lf 3309867) (lf 7305658325498614562824) (lf 3309867) (lf 3309867)))) (node (node (node (lf 2617434119) (lf 3228021) (lf 9076536752677232869390) (lf 2617434119)) (node (lf 97318390243469) (lf 810734797835190288) (lf 97318390243469) (lf 97318390243469)) (node (lf 127556839325832) (lf 13690896424) (lf 127556839325832) (lf 127556839325832)) (node (lf 16175194343) (lf 9372026971011221946454) (lf 16175194343) (lf 16175194343))) (node (node (lf 9961448981879765196806) (lf 112160655564828) (lf 9076626829067826954262) (lf 9961448981879765196806)) (node (lf 134702591025331) (lf 13690896400) (lf 134702591025331) (lf 134702591025331)) (node (lf 9076798001593970114710) (lf 8265105209906579554348) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 13798732086116386390102) (lf 96768030367780) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 963870386419851410) (lf 1008913530458210348) (lf 9002902911963730853926) (lf 963870386419851410)) (node (lf 499763) (lf 1008892084880932892) (lf 499763) (lf 499763)) (node (lf 1843421) (lf 1135006070465888308) (lf 1843421) (lf 1843421)) (node (lf 3318163) (lf 1130538759688732742) (lf 3318163) (lf 3318163))) (node (node (lf 88255274378863047984037892) (lf 963880284506996808) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 565315) (lf 86867056263198) (lf 565315) (lf 565315)) (node (lf 15503777959) (lf 131955086458944) (lf 15503777959) (lf 15503777959)) (node (lf 3522875) (lf 828737103596027912) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 1138821) (lf 3342663) (lf 9076861008551869251592) (lf 1138821)) (node (lf 100617059360903) (lf 139651668271230) (lf 100617059360903) (lf 100617059360903)) (node (lf 8412634141899923931268) (lf 1134993975838146590) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16040943819) (lf 1135019269706186824) (lf 16040943819) (lf 16040943819))) (node (node (lf 79791760605864921497911300) (lf 3359103) (lf 7305649324896429572116) (lf 79791760605864921497911300)) (node (lf 11142328850567594819598) (lf 94562295316496) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 13624729743) (lf 783720897457799212) (lf 13624729743) (lf 13624729743)) (node (lf 1657386792527921232) (lf 1130504670667014152) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 3422740499) (lf 900806791725080606) (lf 1098975077108449316) (lf 3422740499)) (node (lf 65424767508503) (lf 1144052852273938448) (lf 65424767508503) (lf 65424767508503)) (node (lf 1827027) (lf 8855256906177794457646) (lf 1827027) (lf 1827027)) (node (lf 16577798329) (lf 1130512369261789222) (lf 16577798329) (lf 16577798329))) (node (node (lf 1269907) (lf 98966985932852) (lf 135251742343248) (lf 1269907)) (node (lf 2056363) (lf 9371909845535072895004) (lf 2056363) (lf 2056363)) (node (lf 1990819) (lf 9298167918430513791028) (lf 1990819) (lf 1990819)) (node (lf 3391763) (lf 792711608869699592) (lf 3391763) (lf 3391763)))) (node (node (node (lf 1409359877) (lf 3514795) (lf 8781388846397831544844) (lf 1409359877)) (node (lf 57727112224777) (lf 1008923977362178134) (lf 57727112224777) (lf 57727112224777)) (node (lf 127008023044231) (lf 1008901980485435432) (lf 127008023044231) (lf 127008023044231)) (node (lf 139104127639725) (lf 123158993305684) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 24740152582155) (lf 10939269136) (lf 7231952420594004721684) (lf 24740152582155)) (node (lf 8781505959233624260750) (lf 1080959575597105168) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1513271053890756680) (lf 7896026213243641315372) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 16443662547) (lf 137998105182220) (lf 16443662547) (lf 16443662547))) (node (node (lf 46732801187861) (lf 94568939094056) (lf 891802891542118436) (lf 46732801187861)) (node (lf 135802102669479) (lf 774704902110019612) (lf 135802102669479) (lf 135802102669479)) (node (lf 15101305037) (lf 963882482120966190) (lf 15101305037) (lf 15101305037)) (node (lf 14020088513050138345532) (lf 130853695766555) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 10671546511) (lf 1080963977066709046) (lf 1071957873766563896) (lf 10671546511)) (node (lf 16980091061) (lf 774706001621647390) (lf 16980091061) (lf 16980091061)) (node (lf 15638241445) (lf 9371846809433940754486) (lf 15638241445) (lf 15638241445)) (node (lf 3195173) (lf 9076473698983914684424) (lf 3195173) (lf 3195173)))) (node (node (node (lf 11074183301) (lf 3244397) (lf 792714907807285262) (lf 11074183301)) (node (lf 59926403964965) (lf 1144052854756982908) (lf 59926403964965) (lf 59926403964965)) (node (lf 7047094345) (lf 13690732584) (lf 7047094345) (lf 7047094345)) (node (lf 9298240007367613317292) (lf 1135024762163740756) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 918828891447050372) (lf 139646432993296) (lf 8781388851895389683734) (lf 918828891447050372)) (node (lf 16308920467) (lf 109955995140112) (lf 16308920467) (lf 16308920467)) (node (lf 5839052823) (lf 9298059827641410191404) (lf 5839052823) (lf 5839052823)) (node (lf 139104664576181) (lf 137998642053140) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 30238650327059) (lf 131952334995496) (lf 1107982276497424422) (lf 30238650327059)) (node (lf 31339772813353) (lf 918833290499489820) (lf 31339772813353) (lf 31339772813353)) (node (lf 15101321375) (lf 9372026949020989390894) (lf 15101321375) (lf 15101321375)) (node (lf 2089201) (lf 1130512371275055172) (lf 2089201) (lf 2089201))) (node (node (lf 319523) (lf 123158389325888) (lf 1044943972181082182) (lf 319523)) (node (lf 12819292335) (lf 918833290633707550) (lf 12819292335) (lf 12819292335)) (node (lf 7986798663) (lf 9298239977124063477814) (lf 7986798663) (lf 7986798663)) (node (lf 3359023) (lf 9002758780282980319240) (lf 3359023) (lf 3359023)))) (node (node (node (lf 10134560903) (lf 3162487) (lf 882802293517877262) (lf 10134560903)) (node (lf 130304007577741) (lf 112160789479440) (lf 130304007577741) (lf 130304007577741)) (node (lf 13758980235) (lf 138552156323880) (lf 13758980235) (lf 13758980235)) (node (lf 17114718443) (lf 9372081028500401651824) (lf 17114718443) (lf 17114718443))) (node (node (lf 11745222795) (lf 963856087936163868) (lf 1107967979624726550) (lf 11745222795)) (node (lf 103916265447589) (lf 138552156323856) (lf 103916265447589) (lf 103916265447589)) (node (lf 6510272585) (lf 8855446056262632734764) (lf 6510272585) (lf 6510272585)) (node (lf 17114783987) (lf 1130511269615927332) (lf 17114783987) (lf 17114783987))) (node (node (lf 3825393685) (lf 819750800632234030) (lf 882806693846089784) (lf 3825393685)) (node (lf 516139) (lf 8265042150715703230492) (lf 516139) (lf 516139)) (node (lf 827459) (lf 8265042163909842763828) (lf 827459) (lf 827459)) (node (lf 3514795) (lf 138004682096720) (lf 3514795) (lf 3514795))) (node (node (lf 125906229502117) (lf 1080973869248479299) (lf 125906229502117) (lf 125906229502117)) (node (lf 1614019) (lf 1134993975837982750) (lf 1614019) (lf 1614019)) (node (lf 13282160193960349040712) (lf 123151745450048) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3440961) (lf 9076626821371245559816) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 1138823) (lf 3293521) (lf 6789041407241773760524) (lf 1138823)) (node (lf 1035927981531652258) (lf 117653516222531) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 12027736550504451858498) (lf 9298122870339612098590) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 68727060930667) (lf 1080973869248577608) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 109960357789828) (lf 3473791) (lf 9002749779680795328532) (lf 109960357789828)) (node (lf 97318524477583) (lf 1008900880973791248) (lf 97318524477583) (lf 97318524477583)) (node (lf 16040648847) (lf 7895990184446622285868) (lf 16040648847) (lf 16040648847)) (node (lf 16175194345) (lf 137997836746760) (lf 16175194345) (lf 16175194345))) (node (node (lf 14161191059) (lf 112163273555998) (lf 828752496758816804) (lf 14161191059)) (node (lf 65425170161703) (lf 918821195871404060) (lf 65425170161703) (lf 65425170161703)) (node (lf 1728715) (lf 963865983540789294) (lf 1728715) (lf 1728715)) (node (lf 1908921) (lf 1130533259983028262) (lf 1908921) (lf 1908921))) (node (node (lf 10478164998020038606868) (lf 1008913530995081268) (lf 1108015262517346412) (lf 10478164998020038606868)) (node (lf 4362575925) (lf 9372026939125384740892) (lf 4362575925) (lf 4362575925)) (node (lf 7852597349) (lf 9372080995515052818484) (lf 7852597349) (lf 7852597349)) (node (lf 3490073) (lf 792714907404632072) (lf 3490073) (lf 3490073)))) (node (node (node (lf 2483134469) (lf 3228003) (lf 6789149493632830849036) (lf 2483134469)) (node (lf 10920940896786378424328) (lf 1144031961552699459) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 57729259987013) (lf 900818886352863272) (lf 57729259987013) (lf 57729259987013)) (node (lf 132507057823917) (lf 1008923977966157910) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 80999653353768227677749252) (lf 10939432976) (lf 9076626827968315326484) (lf 80999653353768227677749252)) (node (lf 16107577518) (lf 112162266054672) (lf 16107577518) (lf 16107577518)) (node (lf 5704933395) (lf 9371765739143089799212) (lf 5704933395) (lf 5704933395)) (node (lf 16309182643) (lf 1130493675953225742) (lf 16309182643) (lf 16309182643))) (node (node (lf 85771907383428) (lf 13086752808) (lf 1071946878650286116) (lf 85771907383428)) (node (lf 135801968418967) (lf 7895981168451274506268) (lf 135801968418967) (lf 135801968418967)) (node (lf 14832738461) (lf 963865983540953134) (lf 14832738461) (lf 14832738461)) (node (lf 69826975227967) (lf 135251742384246) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 14966579343) (lf 109955995164736) (lf 8781713129760258621496) (lf 14966579343)) (node (lf 1135011022027194524) (lf 7895981169550786134046) (lf 1135011022027194524) (lf 1135011022027194524)) (node (lf 16443547845) (lf 1080976072969682998) (lf 16443547845) (lf 16443547845)) (node (lf 3211559) (lf 7305649318299359805448) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1105927) (lf 3285391) (lf 6789140487533087719438) (lf 1105927)) (node (lf 11068532857727317475340) (lf 783712100156669968) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 128106595147973) (lf 139646432968744) (lf 128106595147973) (lf 128106595147973)) (node (lf 69826572574767) (lf 1144037459110920276) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 17043571204107) (lf 810737553593761820) (lf 6789149499130388987926) (lf 17043571204107)) (node (lf 31339638464533) (lf 123151745286160) (lf 31339638464533) (lf 31339638464533)) (node (lf 118211661586583) (lf 1008918478260535340) (lf 118211661586583) (lf 118211661586583)) (node (lf 139104664461493) (lf 1130504671606538262) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 118208171532435) (lf 139646432993320) (lf 8707691956389057855526) (lf 118208171532435)) (node (lf 3825655849) (lf 9297969746852769595420) (lf 3825655849) (lf 3825655849)) (node (lf 2089183) (lf 8855256909476329340980) (lf 2089183) (lf 2089183)) (node (lf 2072801) (lf 1130533261996294212) (lf 2072801) (lf 2072801))) (node (node (lf 1368227) (lf 139648916504640) (lf 1108013059601662032) (lf 1368227)) (node (lf 17114325167) (lf 7379517371482252951582) (lf 17114325167) (lf 17114325167)) (node (lf 16577798375) (lf 963880277192015936) (lf 16577798375) (lf 16577798375)) (node (lf 3424565) (lf 891809492369981448) (lf 3424565) (lf 3424565)))) (node (node (node (lf 11208351879) (lf 3309943) (lf 7231952417295469838350) (lf 11208351879)) (node (lf 8707709976289488486564) (lf 1134993975837704208) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 130305886871749) (lf 139646433132584) (lf 130305886871749) (lf 130305886871749)) (node (lf 140203773452463) (lf 138005084799003) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 11745353871) (lf 1080949679992627228) (lf 7231871364596804927524) (lf 11745353871)) (node (lf 134702591025301) (lf 131948912214032) (lf 134702591025301) (lf 134702591025301)) (node (lf 794709) (lf 9372026947921477763116) (lf 794709) (lf 794709)) (node (lf 17114783959) (lf 137999715794980) (lf 17114783959) (lf 17114783959))) (node (node (lf 466967) (lf 900827139535339566) (lf 1062950678941237304) (lf 466967)) (node (lf 1548467) (lf 112160655704092) (lf 1548467) (lf 1548467)) (node (lf 1892581) (lf 112162266316852) (lf 1892581) (lf 1892581)) (node (lf 3211529) (lf 1130534363923857512) (lf 3211529) (lf 3211529))) (node (node (lf 1026919682631049378) (lf 1144024269602144328) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 1613893) (lf 8265042151815214858270) (lf 1613893) (lf 1613893)) (node (lf 13282160193960214593576) (lf 1008923970718318656) (lf 13282160193960214593576) (lf 13282160193960214593576)) (node (lf 3547567) (lf 8707745983091911983112) (lf 3547567) (lf 3547567)))))) (node (node (node (node (node (lf 90117) (lf 3293509) (lf 8781541966586139164680) (lf 90117)) (node (lf 30239724216359) (lf 123158993305635) (lf 30239724216359) (lf 30239724216359)) (node (lf 97926681115941660810297348) (lf 963882481047224350) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16175145161) (lf 1135030259721961536) (lf 16175145161) (lf 16175145161))) (node (node (lf 1122313) (lf 3375485) (lf 6051207677487115059220) (lf 1122313)) (node (lf 1433647) (lf 13690535952) (lf 1433647) (lf 1433647)) (node (lf 1062970472097464516) (lf 1135030259721961512) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 62129856946281) (lf 1130485978969063432) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 44531361882121) (lf 89620801191966) (lf 828759099465728036) (lf 44531361882121)) (node (lf 9002857885867424759956) (lf 1135024762163740688) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 761883) (lf 8855247898978539700270) (lf 761883) (lf 761883)) (node (lf 135805995245751) (lf 1130538757407031332) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 1261038683465875464) (lf 1008913530592428078) (lf 108863462965318) (lf 1261038683465875464)) (node (lf 1564843) (lf 963856087936303132) (lf 1564843) (lf 1564843)) (node (lf 1925351) (lf 1008905279020630068) (lf 1925351) (lf 1925351)) (node (lf 3244301) (lf 1108015261108060268) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1335435) (lf 3391835) (lf 6125057699778824273932) (lf 1335435)) (node (lf 22542605918217) (lf 131948912214083) (lf 22542605918217) (lf 22542605918217)) (node (lf 15503794375) (lf 900814488306286632) (lf 15503794375) (lf 15503794375)) (node (lf 68726792429613) (lf 8855446071655795523656) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 9597722763) (lf 89620666875920) (lf 9002758786880050085908) (lf 9597722763)) (node (lf 131403384971407) (lf 819750793317302288) (lf 131403384971407) (lf 131403384971407)) (node (lf 130856783528078) (lf 810742495222071340) (lf 130856783528078) (lf 130856783528078)) (node (lf 16175177905) (lf 1130537656016338952) (lf 16175177905) (lf 16175177905))) (node (node (lf 1220629) (lf 1008893184392585246) (lf 7305793448880598712356) (lf 1220629)) (node (lf 93696104703966975552176150) (lf 963856087935942684) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1810525) (lf 918844286823890990) (lf 1810525) (lf 1810525)) (node (lf 2072827) (lf 101166881923128) (lf 2072827) (lf 2072827))) (node (node (lf 12684861581) (lf 112162401181750) (lf 9002893914660080746552) (lf 12684861581)) (node (lf 4094074909) (lf 900806791724859422) (lf 4094074909) (lf 4094074909)) (node (lf 7315693605) (lf 1080963973643763766) (lf 7315693605) (lf 7315693605)) (node (lf 3490077) (lf 8559955857719852957704) (lf 3490077) (lf 3490077)))) (node (node (node (lf 9463472261) (lf 3211625) (lf 1062946278478807052) (lf 9463472261)) (node (lf 11745468587) (lf 1135030259721961539) (lf 11745468587) (lf 11745468587)) (node (lf 4899528713) (lf 1144013269854748712) (lf 4899528713) (lf 4899528713)) (node (lf 130307497500845) (lf 1135030265090900064) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 112711552835723) (lf 117660831105040) (lf 792723704437309462) (lf 112711552835723)) (node (lf 7717969971) (lf 100059853537296) (lf 7717969971) (lf 7717969971)) (node (lf 7852433477) (lf 1008900880973955116) (lf 7852433477) (lf 7852433477)) (node (lf 68727329300565) (lf 1130533258372415502) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 2080563219) (lf 13691543592) (lf 882802295128490022) (lf 2080563219)) (node (lf 9076653869361651925158) (lf 783712101364776988) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6510338079) (lf 8265105211006091182126) (lf 6510338079) (lf 6510338079)) (node (lf 17114783983) (lf 1130531062167699512) (lf 17114783983) (lf 17114783983))) (node (node (lf 15033680028) (lf 5637693504) (lf 9076897063737167347768) (lf 15033680028)) (node (lf 8523358271) (lf 7379481342685233922078) (lf 8523358271) (lf 8523358271)) (node (lf 7449944167) (lf 1135007169977679926) (lf 7449944167) (lf 7449944167)) (node (lf 3424553) (lf 792724803009429512) (lf 3424553) (lf 3424553)))) (node (node (node (lf 1543626759) (lf 3539313) (lf 8707601871202370748430) (lf 1543626759)) (node (lf 95119232770189) (lf 1080949679992307728) (lf 95119232770189) (lf 95119232770189)) (node (lf 110514207752328) (lf 1080973869248479272) (lf 110514207752328) (lf 110514207752328)) (node (lf 13503584176538450182190) (lf 9298167937122211463254) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 9961376916589078724614) (lf 900805692213452828) (lf 1107982275423682582) (lf 9961376916589078724614)) (node (lf 93091568025198314593337364) (lf 1008916274136809488) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1108007568553951382) (lf 1008900880974118956) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 69826975162455) (lf 747687708499165220) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 118209782145159) (lf 94563637682220) (lf 891803991053746214) (lf 118209782145159)) (node (lf 12416639157) (lf 112160655540252) (lf 12416639157) (lf 12416639157)) (node (lf 6510321745) (lf 963869282075672628) (lf 6510321745) (lf 6510321745)) (node (lf 3195139) (lf 1130533262130511942) (lf 3195139) (lf 3195139))) (node (node (lf 29139809902597) (lf 109956800512067) (lf 29139809902597) (lf 29139809902597)) (node (lf 175926223028284) (lf 9371765731446508404766) (lf 175926223028284) (lf 175926223028284)) (node (lf 16040911015) (lf 13690896448) (lf 16040911015) (lf 16040911015)) (node (lf 3359035) (lf 1107982274484158472) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 155659) (lf 3227975) (lf 1107960283043332104) (lf 155659)) (node (lf 88859811084653856798556166) (lf 131955086876784) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 125907840311429) (lf 963857187447930910) (lf 125907840311429) (lf 125907840311429)) (node (lf 16040960235) (lf 963882483865796680) (lf 16040960235) (lf 16040960235))) (node (node (lf 4899086345) (lf 3473789) (lf 792723704303091732) (lf 4899086345)) (node (lf 11142112669538808283150) (lf 131948911853584) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 8707854107422429315212) (lf 1144052852273938472) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1657386792662171752) (lf 1130494775062216712) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 1225023080250834952) (lf 819744752982736926) (lf 1044931881579905060) (lf 1225023080250834952)) (node (lf 1499191) (lf 1144037459110920208) (lf 1499191) (lf 1499191)) (node (lf 1810643) (lf 819750795330633774) (lf 1810643) (lf 1810643)) (node (lf 16577896633) (lf 828753601303609382) (lf 16577896633) (lf 16577896633))) (node (node (lf 221195) (lf 819754099167117364) (lf 129754184122448) (lf 221195)) (node (lf 1466523) (lf 8265105201110486532124) (lf 1466523) (lf 1466523)) (node (lf 1990891) (lf 8265105214304626065460) (lf 1990891) (lf 1990891)) (node (lf 3408145) (lf 1130538762775740532) (lf 3408145) (lf 3408145)))) (node (node (node (lf 7158066364012550996100) (lf 3375457) (lf 7305649320498383061004) (lf 7158066364012550996100)) (node (lf 57727112241161) (lf 139646433132611) (lf 57727112241161) (lf 57727112241161)) (node (lf 15503909063) (lf 1135001672419213352) (lf 15503909063) (lf 15503909063)) (node (lf 132507057873101) (lf 9372026963314640552008) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 13624270987) (lf 10939072528) (lf 96766956011540) (lf 13624270987)) (node (lf 8781442908838841073806) (lf 95663149137936) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 53331750363153) (lf 9297969755648862617644) (lf 53331750363153) (lf 53331750363153)) (node (lf 7986913395) (lf 1130494775330652172) (lf 7986913395) (lf 7986913395))) (node (node (lf 5704491029) (lf 1134993975838007326) (lf 8781532974780047196196) (lf 5704491029)) (node (lf 105015777091751) (lf 6420241642551826022428) (lf 105015777091751) (lf 105015777091751)) (node (lf 8389369941) (lf 9298059828740921819182) (lf 8389369941) (lf 8389369941)) (node (lf 2072701) (lf 16845766736) (lf 2072701) (lf 2072701))) (node (node (lf 10551816850382935736334) (lf 1008906383028650038) (lf 9076689898154307928120) (lf 10551816850382935736334)) (node (lf 8389107741) (lf 1144001175226744862) (lf 8389107741) (lf 8389107741)) (node (lf 15906709733) (lf 8265042165009354391606) (lf 15906709733) (lf 15906709733)) (node (lf 3473695) (lf 6789077433839769534472) (lf 3473695) (lf 3473695)))) (node (node (node (lf 10000375941) (lf 3342697) (lf 9076626823570268815372) (lf 10000375941)) (node (lf 15772016811) (lf 1144037463741677664) (lf 15772016811) (lf 15772016811)) (node (lf 7047028805) (lf 1008906378532012072) (lf 7047028805) (lf 7047028805)) (node (lf 8855504637150434525356) (lf 1144052857508446332) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 112711552966797) (lf 138549404860432) (lf 738672807629848598) (lf 112711552966797)) (node (lf 16308936883) (lf 1008906378532012048) (lf 16308936883) (lf 16308936883)) (node (lf 102762974726246480931749908) (lf 900814489111822380) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 13724904574675183108148) (lf 1130504671472320532) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 5838725143) (lf 123156241842216) (lf 1062946280223637542) (lf 5838725143)) (node (lf 9076653868811560468630) (lf 7895990175650529263644) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15101321431) (lf 8855446057362144362542) (lf 15101321431) (lf 15101321431)) (node (lf 9408965512754617893054) (lf 1107986673805738040) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 1835164) (lf 123151745286179) (lf 1062957271447371844) (lf 1835164)) (node (lf 4228243487) (lf 8264925058224903012382) (lf 4228243487) (lf 4228243487)) (node (lf 7986864231) (lf 8855446061760190873654) (lf 7986864231) (lf 7986864231)) (node (lf 3375405) (lf 747672310303211528) (lf 3375405) (lf 3375405)))) (node (node (node (lf 4764917767) (lf 3277173) (lf 792724803412082702) (lf 4764917767)) (node (lf 130304007577765) (lf 819741997224149008) (lf 130304007577765) (lf 130304007577765)) (node (lf 127556839309448) (lf 117661435084840) (lf 127556839309448) (lf 127556839309448)) (node (lf 132507192058031) (lf 9372081014206750490710) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 9961448981879698046982) (lf 89620667334684) (lf 891795194960723990) (lf 9961448981879698046982)) (node (lf 99517816152213) (lf 117661435084816) (lf 99517816152213) (lf 99517816152213)) (node (lf 6510272597) (lf 8855401020266358947884) (lf 6510272597) (lf 6510272597)) (node (lf 13798732086116386258998) (lf 138000521789476) (lf 13798732086116386258998) (lf 13798732086116386258998))) (node (node (lf 963870385950048390) (lf 1135001675037114412) (lf 9076689888258703278118) (lf 963870385950048390)) (node (lf 499755) (lf 918844285615931420) (lf 499755) (lf 499755)) (node (lf 843877) (lf 1144013269854847028) (lf 843877) (lf 843877)) (node (lf 3326211) (lf 127553751547984) (lf 3326211) (lf 3326211))) (node (node (lf 88255274414891845003001860) (lf 1008916278633300040) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 581699) (lf 963857187447767070) (lf 581699) (lf 581699)) (node (lf 1908841) (lf 138552156323904) (lf 1908841) (lf 1908841)) (node (lf 3350935) (lf 8560117987306438590472) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1204357) (lf 3178833) (lf 9076870015751124008968) (lf 1204357)) (node (lf 127005875364007) (lf 139651667968067) (lf 127005875364007) (lf 127005875364007)) (node (lf 1026930679425286276) (lf 1144001175227105310) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16040943787) (lf 1144026468960944200) (lf 16040943787) (lf 16040943787))) (node (node (lf 9195012228) (lf 3383707) (lf 738671708118220820) (lf 9195012228)) (node (lf 97318524510375) (lf 112161729118224) (lf 97318524510375) (lf 97318524510375)) (node (lf 16040681615) (lf 7379481350381815316524) (lf 16040681615) (lf 16040681615)) (node (lf 132507192107241) (lf 1130511267736879112) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 82814444134824463330082835) (lf 900827138461597726) (lf 1107982276363206692) (lf 82814444134824463330082835)) (node (lf 30239992635415) (lf 6346391615862070296604) (lf 30239992635415) (lf 30239992635415)) (node (lf 1827019) (lf 9371765740242601426990) (lf 1827019) (lf 1827019)) (node (lf 2007273) (lf 137999850012710) (lf 2007273) (lf 2007273))) (node (node (lf 1269899) (lf 963869287243235380) (lf 1062977067220303976) (lf 1269899)) (node (lf 2056347) (lf 8855446047466539712540) (lf 2056347) (lf 2056347)) (node (lf 8929278100447367282850) (lf 9371954894725486215220) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3277079) (lf 6789041405042750504968) (lf 3277079) (lf 3277079)))) (node (node (node (lf 2483101701) (lf 3539297) (lf 9002749775282748817420) (lf 2483101701)) (node (lf 57728185999369) (lf 1135024764781297750) (lf 57728185999369) (lf 57728185999369)) (node (lf 8486466154191170060422) (lf 1144009971319816232) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 130307900154029) (lf 131955086458964) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 15944059559941) (lf 109964249595920) (lf 7305739396888977145876) (lf 15944059559941)) (node (lf 132503030849709) (lf 1144009971319816208) (lf 132503030849709) (lf 132503030849709)) (node (lf 1513262256791027728) (lf 8264961094718503436332) (lf 1513262256791027728) (lf 1513262256791027728)) (node (lf 16443662515) (lf 1130531059214909452) (lf 16443662515) (lf 16443662515))) (node (node (lf 99516339626131) (lf 98966985670696) (lf 8560181053094384680996) (lf 99516339626131)) (node (lf 135802102669463) (lf 7379472334386467536924) (lf 135802102669463) (lf 135802102669463)) (node (lf 16980386013) (lf 1008918478394753070) (lf 16980386013) (lf 16980386013)) (node (lf 16980549869) (lf 138004682637422) (lf 16980549869) (lf 16980549869))) (node (node (lf 12819095703) (lf 1135007172595253302) (lf 1098979471933440056) (lf 12819095703)) (node (lf 12684992669) (lf 7379472335485979164702) (lf 12684992669) (lf 12684992669)) (node (lf 16443613413) (lf 112162400534582) (lf 16443613413) (lf 16443613413)) (node (lf 3309861) (lf 6125057697579801018376) (lf 3309861) (lf 3309861)))) (node (node (node (lf 13221666949) (lf 3162479) (lf 6051207674188580175886) (lf 13221666949)) (node (lf 59926403915789) (lf 1144052852273938499) (lf 59926403915789) (lf 59926403915789)) (node (lf 5436416009) (lf 5637668904) (lf 5436416009) (lf 5436416009)) (node (lf 1957999) (lf 1144031961552699476) (lf 1957999) (lf 1957999))) (node (node (lf 918828892453707914) (lf 711654507528044572) (lf 9002749780780306956310) (lf 918828892453707914)) (node (lf 8929043885775664726162) (lf 13690732560) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 7986667543) (lf 9371846803936382615596) (lf 7986667543) (lf 7986667543)) (node (lf 16980549861) (lf 1130531059751780372) (lf 16980549861) (lf 16980549861))) (node (node (lf 47832447049751) (lf 138549404860456) (lf 7231952430489609371686) (lf 47832447049751)) (node (lf 3825655861) (lf 7896017197248293535772) (lf 3825655861) (lf 3825655861)) (node (lf 1827031) (lf 9372080992216517935150) (lf 1827031) (lf 1827031)) (node (lf 2089185) (lf 107762542051396) (lf 2089185) (lf 2089185))) (node (node (lf 352291) (lf 131952334995520) (lf 1107994367903793222) (lf 352291)) (node (lf 12819292319) (lf 810734799982854174) (lf 12819292319) (lf 12819292319)) (node (lf 7986798631) (lf 9372026953419035902006) (lf 7986798631) (lf 7986798631)) (node (lf 3457327) (lf 9076545756577952743432) (lf 3457327) (lf 3457327)))) (node (node (node (lf 11208302727) (lf 3211639) (lf 96766553358350) (lf 11208302727)) (node (lf 103915460010125) (lf 86867055984656) (lf 103915460010125) (lf 103915460010125)) (node (lf 1925323) (lf 139651667968040) (lf 1925323) (lf 1925323)) (node (lf 140203773485231) (lf 137997836312584) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 96217938911367) (lf 1008895937198424092) (lf 9076861016248450646038) (lf 96217938911367)) (node (lf 103916265447573) (lf 139651667968016) (lf 103916265447573) (lf 103916265447573)) (node (lf 794711) (lf 9298167914032467279916) (lf 794711) (lf 794711)) (node (lf 16577880279) (lf 891802896575283236) (lf 16577880279) (lf 16577880279))) (node (node (lf 188437) (lf 95668450885678) (lf 891813893100847160) (lf 188437)) (node (lf 417835) (lf 8855337961075482624028) (lf 417835) (lf 417835)) (node (lf 942183) (lf 8855337974269622157364) (lf 942183) (lf 942183)) (node (lf 3547567) (lf 138005084799056) (lf 3547567) (lf 3547567))) (node (node (lf 125905692565637) (lf 1080973874818842696) (lf 125905692565637) (lf 125905692565637)) (node (lf 1630403) (lf 1144001175226941470) (lf 1630403) (lf 1630403)) (node (lf 108807456308923179341512744) (lf 131948912214080) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3473729) (lf 7305793433487435923464) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 1204359) (lf 3424597) (lf 6051198665889813790732) (lf 1204359)) (node (lf 1035923583015338118) (lf 123156241842260) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 12027664485213765386246) (lf 9371909846634584522782) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 62129722712109) (lf 1135017065582329928) (lf 62129722712109) (lf 62129722712109))) (node (node (lf 13422895238) (lf 3506559) (lf 9076536755975767752724) (lf 13422895238)) (node (lf 131403519221927) (lf 1080958476085461008) (lf 131403519221927) (lf 131403519221927)) (node (lf 16040845455) (lf 8264925065921484406828) (lf 16040845455) (lf 16040845455)) (node (lf 132507192074417) (lf 1044920334828765192) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 12013723795) (lf 89620801552414) (lf 8560118002699601379364) (lf 12013723795)) (node (lf 65424633159703) (lf 711654508668895260) (lf 65424633159703) (lf 65424633159703)) (node (lf 2056403) (lf 1008901980485582894) (lf 2056403) (lf 2056403)) (node (lf 135256306679992) (lf 1130534359494672422) (lf 135256306679992) (lf 135256306679992))) (node (node (lf 10478164998020038606860) (lf 1135006073083625524) (lf 1099009162774216814) (lf 10478164998020038606860)) (node (lf 4362575917) (lf 774706000279437342) (lf 4362575917) (lf 4362575917)) (node (lf 7047258181) (lf 900819985864589366) (lf 7047258181) (lf 7047258181)) (node (lf 3375389) (lf 6789068426640514777096) (lf 3375389) (lf 3375389)))) (node (node (node (lf 4630618117) (lf 3260771) (lf 7231871351402665394188) (lf 4630618117)) (node (lf 1400875) (lf 1080987066810892384) (lf 1400875) (lf 1400875)) (node (lf 5436416071) (lf 112162266054696) (lf 5436416071) (lf 5436416071)) (node (lf 139104396091597) (lf 1080981572004216918) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 9887580933094851559428) (lf 5637693456) (lf 1062930883168305172) (lf 9887580933094851559428)) (node (lf 16107577516) (lf 98961684070416) (lf 16107577516) (lf 16107577516)) (node (lf 16309215443) (lf 900814488306450476) (lf 16309215443) (lf 16309215443)) (node (lf 9224480056519836713138) (lf 1130494775464869902) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 98966516703378) (lf 109962102112296) (lf 1098968476817162276) (lf 98966516703378)) (node (lf 105015642742935) (lf 8264916049926136627228) (lf 105015642742935) (lf 105015642742935)) (node (lf 16980353181) (lf 1008901980485746734) (lf 16980353181) (lf 16980353181)) (node (lf 14093884496544902529086) (lf 138005219508342) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 14966841503) (lf 109964249595968) (lf 9003074058645175894072) (lf 14966841503)) (node (lf 1564735) (lf 8264916051025648255006) (lf 1564735) (lf 1564735)) (node (lf 16443547813) (lf 1135019268498227254) (lf 16443547813) (lf 16443547813)) (node (lf 3227943) (lf 738665111048454152) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1006706695) (lf 3375473) (lf 7231862345302922264590) (lf 1006706695)) (node (lf 11068532865973856059404) (lf 900805692213133328) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 110514274869385) (lf 112163608395816) (lf 110514274869385) (lf 110514274869385)) (node (lf 69826438324271) (lf 1135039055815114836) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 17043571204103) (lf 810733699330375708) (lf 9076545764274534137878) (lf 17043571204103)) (node (lf 64325255864357) (lf 131948912050192) (lf 64325255864357) (lf 64325255864357)) (node (lf 122609976533143) (lf 1080976072298594348) (lf 122609976533143) (lf 122609976533143)) (node (lf 1135041812513980596) (lf 1130511268676403222) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 118209782145171) (lf 139651063988264) (lf 8781478932684030279718) (lf 118209782145171)) (node (lf 35737953542185) (lf 7379517370382741323804) (lf 35737953542185) (lf 35737953542185)) (node (lf 1826975) (lf 9371765743541136310324) (lf 1826975) (lf 1826975)) (node (lf 1974497) (lf 1130534361507938372) (lf 1974497) (lf 1974497))) (node (node (lf 1400995) (lf 139646432993344) (lf 1108015258624950352) (lf 1400995)) (node (lf 17114325151) (lf 918834390145351710) (lf 17114325151) (lf 17114325151)) (node (lf 15638257863) (lf 1008916274136809536) (lf 15638257863) (lf 15638257863)) (node (lf 3359031) (lf 96766150705160) (lf 3359031) (lf 3359031)))) (node (node (node (lf 13355835527) (lf 3342711) (lf 828740402130911246) (lf 13355835527)) (node (lf 8707655931444491223180) (lf 1144001175226662928) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 112713566560397) (lf 1008923970718318632) (lf 112713566560397) (lf 112713566560397)) (node (lf 16040911023) (lf 138005219033115) (lf 16040911023) (lf 16040911023))) (node (node (lf 783713206178758790) (lf 1134996726765027356) (lf 7305658340891777351716) (lf 783713206178758790)) (node (lf 103915996881045) (lf 138546787287056) (lf 103915996881045) (lf 103915996881045)) (node (lf 696393) (lf 810743594733699118) (lf 696393) (lf 696393)) (node (lf 17114783927) (lf 1044925283906158628) (lf 17114783927) (lf 17114783927))) (node (node (lf 3825377289) (lf 112161864310830) (lf 1071957878195994680) (lf 3825377289)) (node (lf 1548459) (lf 963882480913006620) (lf 1548459) (lf 1548459)) (node (lf 1925349) (lf 963882482523619380) (lf 1925349) (lf 1925349)) (node (lf 3293449) (lf 1130537662458789992) (lf 3293449) (lf 3293449))) (node (node (lf 1026915284114751620) (lf 13690896419) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 55531042021381) (lf 8855337962174994251806) (lf 55531042021381) (lf 55531042021381)) (node (lf 16175145191) (lf 1080981565829988416) (lf 16175145191) (lf 16175145191)) (node (lf 3178821) (lf 9076680864566774104072) (lf 3178821) (lf 3178821)))))) (node (node (node (node (node (lf 286725) (lf 3342661) (lf 9076689871766028861448) (lf 286725)) (node (lf 30239724199943) (lf 123158993854560) (lf 30239724199943) (lf 30239724199943)) (node (lf 125907840344261) (lf 1080976071359070238) (lf 125907840344261) (lf 125907840344261)) (node (lf 1080992019110461640) (lf 1144037459110920256) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 1140924421) (lf 3391869) (lf 792716007721582612) (lf 1140924421)) (node (lf 61026049810471) (lf 5637472272) (lf 61026049810471) (lf 61026049810471)) (node (lf 990904631520952460) (lf 1144037459110920232) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 62129856946257) (lf 738675560167014408) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 1224988445433233416) (lf 774708756708950046) (lf 882802294994272292) (lf 1224988445433233416)) (node (lf 9002839869819446395028) (lf 1144031961552699408) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 778267) (lf 9371756733043346669614) (lf 778267) (lf 778267)) (node (lf 140204310192311) (lf 96768163627035) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 237595) (lf 1080959579020197934) (lf 1062958375522631750) (lf 237595)) (node (lf 1564827) (lf 1008892084881096732) (lf 1564827) (lf 1564827)) (node (lf 1990887) (lf 1080962874132299828) (lf 1990887) (lf 1990887)) (node (lf 3162383) (lf 1130538762238869612) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1597579) (lf 3490139) (lf 792723703766220812) (lf 1597579)) (node (lf 57727112241189) (lf 138549404860500) (lf 57727112241189) (lf 57727112241189)) (node (lf 13490512007) (lf 112161729118248) (lf 13490512007) (lf 13490512007)) (node (lf 13429788193594314408036) (lf 9298167929425630068808) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 11476770955) (lf 85766403489808) (lf 9076545763175022510100) (lf 11476770955)) (node (lf 131403384938639) (lf 95661806960656) (lf 131403384938639) (lf 131403384938639)) (node (lf 130856783495310) (lf 810742496564248620) (lf 130856783495310) (lf 130856783495310)) (node (lf 16175145137) (lf 1130538755527983112) (lf 16175145137) (lf 16175145137))) (node (node (lf 5704425491) (lf 1008913529518686238) (lf 882795692287361060) (lf 5704425491)) (node (lf 93696104730989123407757334) (lf 1080949679992406044) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 6510321749) (lf 900815588623450158) (lf 6510321749) (lf 6510321749)) (node (lf 2089211) (lf 138001058758712) (lf 2089211) (lf 2089211))) (node (node (lf 14832345229) (lf 100066497560630) (lf 891813886658396216) (lf 14832345229)) (node (lf 8389107765) (lf 86867056066590) (lf 8389107765) (lf 8389107765)) (node (lf 7852564549) (lf 1144014369366474806) (lf 7852564549) (lf 7852564549)) (node (lf 3522845) (lf 9002677715489687502856) (lf 3522845) (lf 3522845)))) (node (node (node (lf 10000343173) (lf 3228009) (lf 1107982274752593932) (lf 10000343173)) (node (lf 11611234443) (lf 1135030264486920288) (lf 11611234443) (lf 11611234443)) (node (lf 57729259986953) (lf 100059853537320) (lf 57729259986953) (lf 57729259986953)) (node (lf 139104127393965) (lf 1144037464345657440) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 95118293049477) (lf 123156241842192) (lf 6789140491931134230550) (lf 95118293049477)) (node (lf 92487031301390908245950482) (lf 900819985864507408) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 5704818709) (lf 1080958476085624876) (lf 5704818709) (lf 5704818709)) (node (lf 68727329300533) (lf 1130493676355878932) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 3691175955) (lf 13691805736) (lf 891809494383247398) (lf 3691175955)) (node (lf 9076653869361651925142) (lf 7379481341585722294300) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 8523604055) (lf 8855401021365870575662) (lf 8523604055) (lf 8523604055)) (node (lf 17114783967) (lf 1130533261190987832) (lf 17114783967) (lf 17114783967))) (node (node (lf 15033680028) (lf 117653516058659) (lf 891820483728162884) (lf 15033680028)) (node (lf 4228309039) (lf 918829992098775070) (lf 4228309039) (lf 4228309039)) (node (lf 7986815079) (lf 1144014369366638646) (lf 7986815079) (lf 7986815079)) (node (lf 3457321) (lf 6789149491433807593480) (lf 3457321) (lf 3457321)))) (node (node (node (lf 2617368583) (lf 3178869) (lf 8781388847497343172622) (lf 2617368583)) (node (lf 130303739125925) (lf 1144000075715018768) (lf 130303739125925) (lf 130303739125925)) (node (lf 1044945627757707400) (lf 1135017065582231592) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 16175194347) (lf 9371954913417183887446) (lf 16175194347) (lf 16175194347))) (node (node (lf 9961448974183116652550) (lf 900827138327379996) (lf 7305739397988488773654) (lf 9961448974183116652550)) (node (lf 101716973740197) (lf 1135017065582231568) (lf 101716973740197) (lf 101716973740197)) (node (lf 1108003719927611542) (lf 1080958476085788716) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 69826975162423) (lf 1130494776941264932) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 819742003734659206) (lf 963864889196724268) (lf 8707755006783841157158) (lf 819742003734659206)) (node (lf 12416630964) (lf 85767544635420) (lf 12416630964) (lf 12416630964)) (node (lf 1585320401457348688) (lf 1008905279020466228) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3219847) (lf 1130534361642156102) (lf 3219847) (lf 3219847))) (node (node (lf 29140078338053) (lf 109964249694280) (lf 29140078338053) (lf 29140078338053)) (node (lf 175926223028280) (lf 900806791725056030) (lf 175926223028280) (lf 175926223028280)) (node (lf 16577781959) (lf 117661435084864) (lf 16577781959) (lf 16577781959)) (node (lf 3391803) (lf 7231952413996934955016) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3260743) (lf 8707908112678497615880) (lf 77978150488493595035746308)) (node (lf 88859811120682653817520134) (lf 131955087138928) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1026932878649893058) (lf 1008893184392724510) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 15906726091) (lf 1008918480139583560) (lf 15906726091) (lf 15906726091))) (node (node (lf 40134926016521) (lf 3506557) (lf 6789140490831622602772) (lf 40134926016521)) (node (lf 11142328850567594852390) (lf 783720896249823248) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 1062970472097415308) (lf 6641611587432091074604) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 1657386792662171728) (lf 96766150270984) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 1204243) (lf 89620801388574) (lf 1062946280089419812) (lf 1204243)) (node (lf 31339772698647) (lf 1135039055815114768) (lf 31339772698647) (lf 31339772698647)) (node (lf 1810635) (lf 7896026214343152943150) (lf 1810635) (lf 1810635)) (node (lf 2023657) (lf 1130504672680280102) (lf 2023657) (lf 2023657))) (node (node (lf 1286299) (lf 98966985769012) (lf 130853695766608) (lf 1286299)) (node (lf 2056371) (lf 8855401011470265925660) (lf 2056371) (lf 2056371)) (node (lf 1925283) (lf 8855401024664405458996) (lf 1925283) (lf 1925283)) (node (lf 3457297) (lf 792710509358055432) (lf 3457297) (lf 3457297)))) (node (node (node (lf 1089541) (lf 3408225) (lf 738667310071709708) (lf 1089541)) (node (lf 31338833158153) (lf 1008923975214694486) (lf 31338833158153) (lf 31338833158153)) (node (lf 14430036103) (lf 95661806960680) (lf 14430036103) (lf 14430036103)) (node (lf 132507057873069) (lf 9372081006510169096264) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 7453250302387237781643) (lf 95668450738192) (lf 1044931880506163220) (lf 7453250302387237781643)) (node (lf 8781505959783715651726) (lf 963865983540641808) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 62127843385361) (lf 7379517379178834346028) (lf 62127843385361) (lf 62127843385361)) (node (lf 7986896947) (lf 138000521592844) (lf 7986896947) (lf 7986896947))) (node (node (lf 5704687637) (lf 1144003926154002462) (lf 9002893903664964468772) (lf 5704687637)) (node (lf 105015777091735) (lf 6641602571436743295004) (lf 105015777091735) (lf 105015777091735)) (node (lf 6241820701) (lf 9371846805035894243374) (lf 6241820701) (lf 6241820701)) (node (lf 14020088513050675347516) (lf 138004279984232) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 10551960982613777399830) (lf 1008906378532118582) (lf 1044936275599687736) (lf 10551960982613777399830)) (node (lf 12685058221) (lf 6420241643651337650206) (lf 12685058221) (lf 12685058221)) (node (lf 16443580645) (lf 8855337975369133785142) (lf 16443580645) (lf 16443580645)) (node (lf 3490079) (lf 675614716265152520) (lf 3490079) (lf 3490079)))) (node (node (node (lf 11074117765) (lf 3178861) (lf 9076861010750892507148) (lf 11074117765)) (node (lf 8633859947400709554314) (lf 1144046257687216240) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 4899512329) (lf 1080963973643681832) (lf 4899512329) (lf 4899512329)) (node (lf 9298240007368015970476) (lf 1008923970718318676) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 774704907278172292) (lf 138546787147792) (lf 8560027923010472411158) (lf 774704907278172292)) (node (lf 12282388627) (lf 1080963973643681808) (lf 12282388627) (lf 12282388627)) (node (lf 1761367) (lf 8265042159511796252716) (lf 1761367) (lf 1761367)) (node (lf 16980549875) (lf 1130511268542185492) (lf 16980549875) (lf 16980549875))) (node (node (lf 3691175943) (lf 123151745310760) (lf 1071953479478394918) (lf 3691175943)) (node (lf 1515577) (lf 8855220867485170778140) (lf 1515577) (lf 1515577)) (node (lf 1843423) (lf 9298167915131978907694) (lf 1843423) (lf 1843423)) (node (lf 2089213) (lf 1130538758749208632) (lf 2089213) (lf 2089213))) (node (node (lf 1335331) (lf 123156241842240) (lf 1107993268392165444) (lf 1335331)) (node (lf 8523341871) (lf 810734798640676894) (lf 8523341871) (lf 8523341871)) (node (lf 7449927751) (lf 9298167919530025418806) (lf 7449927751) (lf 7449927751)) (node (lf 3391789) (lf 8560036922513145774088) (lf 3391789) (lf 3391789)))) (node (node (node (lf 4765048839) (lf 3309941) (lf 6789149494732342476814) (lf 4765048839)) (node (lf 103915728511117) (lf 86865713807376) (lf 103915728511117) (lf 103915728511117)) (node (lf 1679563) (lf 123158993305640) (lf 1679563) (lf 1679563)) (node (lf 17114734831) (lf 9298240000213807661152) (lf 17114734831) (lf 17114734831))) (node (node (lf 96217938911371) (lf 85767544659996) (lf 1044917583902015510) (lf 96217938911371)) (node (lf 134702322573477) (lf 123158993305616) (lf 134702322573477) (lf 134702322573477)) (node (lf 5839167561) (lf 9298122878036193493036) (lf 5839167561) (lf 5839167561)) (node (lf 13798700558169410289718) (lf 1130504672546062372) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 963870386419851398) (lf 1144008874291871788) (lf 1044926379995037734) (lf 963870386419851398)) (node (lf 499739) (lf 900805693018800156) (lf 499739) (lf 499739)) (node (lf 876645) (lf 918844287226544180) (lf 876645) (lf 876645)) (node (lf 3350935) (lf 138004279394384) (lf 3350935) (lf 3350935))) (node (node (lf 88255274414894044026257412) (lf 1008916274136809539) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 614467) (lf 1008893184392560670) (lf 614467) (lf 614467)) (node (lf 62129454243881) (lf 139651667968064) (lf 62129454243881) (lf 62129454243881)) (node (lf 3375425) (lf 8781478916191355863048) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 1335429) (lf 3211601) (lf 6051171644292049518604) (lf 1335429)) (node (lf 127005338427527) (lf 139651668533374) (lf 127005338427527) (lf 127005338427527)) (node (lf 1026932878448541828) (lf 8265105202209998159902) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 9224444023324234301610) (lf 963880277192114248) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 109960357789828) (lf 3408255) (lf 8560027921910960783380) (lf 109960357789828)) (node (lf 131403519221931) (lf 94563637493776) (lf 131403519221931) (lf 131403519221931)) (node (lf 16040845511) (lf 918829993038299180) (lf 16040845511) (lf 16040845511)) (node (lf 16175194349) (lf 1130512367248523272) (lf 16175194349) (lf 16175194349))) (node (node (lf 10134659219) (lf 112161126072350) (lf 7231952429390097743908) (lf 10134659219)) (node (lf 65424633258023) (lf 711654507326717980) (lf 65424633258023) (lf 65424633258023)) (node (lf 2056415) (lf 112161863499822) (lf 2056415) (lf 2056415)) (node (lf 2007225) (lf 1044926383417786406) (lf 2007225) (lf 2007225))) (node (node (lf 1286173) (lf 1008905283517022260) (lf 1071984266475061352) (lf 1286173)) (node (lf 9224227824150015983770) (lf 9371954881531346681884) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1876069) (lf 9298239976024551850036) (lf 1876069) (lf 1876069)) (node (lf 3408153) (lf 5534689829625983565832) (lf 3408153) (lf 3408153)))) (node (node (node (lf 4630585349) (lf 3162467) (lf 9076536751577721241612) (lf 4630585349)) (node (lf 10920724715757726105608) (lf 1135024762163740739) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 1646665) (lf 819754091852234792) (lf 1646665) (lf 1646665)) (node (lf 139104396091621) (lf 138552156323924) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 24740152582149) (lf 13691543568) (lf 828743700665794580) (lf 24740152582149)) (node (lf 11879694508) (lf 819754091852234768) (lf 11879694508) (lf 11879694508)) (node (lf 1513271052884049936) (lf 8855256905078282829868) (lf 1513271052884049936) (lf 1513271052884049936)) (node (lf 16577880275) (lf 1130533258238197772) (lf 16577880275) (lf 16577880275))) (node (node (lf 99516339626117) (lf 100066497314856) (lf 1044925280483409956) (lf 99516339626117)) (node (lf 100617327796375) (lf 918828892452913180) (lf 100617327796375) (lf 100617327796375)) (node (lf 15101304989) (lf 1080976072432812078) (lf 15101304989) (lf 15101304989)) (node (lf 9335178535360133824700) (lf 138005085290612) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 14966579351) (lf 1144014371850010678) (lf 8707908139066776682552) (lf 14966579351)) (node (lf 16980091053) (lf 918828892587130910) (lf 16980091053) (lf 16980091053)) (node (lf 15906676933) (lf 963882482657837110) (lf 15906676933) (lf 15906676933)) (node (lf 3326245) (lf 792723703497785352) (lf 3326245) (lf 3326245)))) (node (node (node (lf 13221798021) (lf 3211631) (lf 6125057700878335901710) (lf 13221798021)) (node (lf 11068316684945203691532) (lf 85764591550480) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 57729796874249) (lf 123151745286184) (lf 57729796874249) (lf 57729796874249)) (node (lf 69826572574827) (lf 1080987063388209236) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 918828892453707908) (lf 89620666974236) (lf 9076536757075279380502) (lf 918828892453707908)) (node (lf 1482805) (lf 5637668880) (lf 1482805) (lf 1482805)) (node (lf 65426780905495) (lf 112161729445932) (lf 65426780905495) (lf 65426780905495)) (node (lf 16980549813) (lf 1130537656821645332) (lf 16980549813) (lf 16980549813))) (node (node (lf 84023517546408279781031942) (lf 138546787147816) (lf 7305739406784581795878) (lf 84023517546408279781031942)) (node (lf 35737953558569) (lf 8264952078723155656732) (lf 35737953558569) (lf 35737953558569)) (node (lf 17114587351) (lf 819754092523339828) (lf 17114587351) (lf 17114587351)) (node (lf 17114734817) (lf 138001863278660) (lf 17114734817) (lf 17114734817))) (node (node (lf 417827) (lf 138549404860480) (lf 9076861042636729712710) (lf 417827)) (node (lf 17114325175) (lf 8855247890182446678046) (lf 17114325175) (lf 17114325175)) (node (lf 6912794663) (lf 112163608395840) (lf 6912794663) (lf 6912794663)) (node (lf 3326259) (lf 828759097586679816) (lf 3326259) (lf 3326259)))) (node (node (node (lf 13355786375) (lf 3252619) (lf 1044931880103510030) (lf 13355786375)) (node (lf 130303739076749) (lf 963857187447488528) (lf 130303739076749) (lf 130303739076749)) (node (lf 1663115) (lf 117653516222504) (lf 1663115) (lf 1663115)) (node (lf 16040943791) (lf 16845766683) (lf 16040943791) (lf 16040943791))) (node (node (lf 10671480967) (lf 1008892084880957468) (lf 792724804888477732) (lf 10671480967)) (node (lf 101716973625493) (lf 117653516222480) (lf 101716973625493) (lf 101716973625493)) (node (lf 712777) (lf 9371954890327439704108) (lf 712777) (lf 712777)) (node (lf 16577880247) (lf 1130512369127571492) (lf 16577880247) (lf 16577880247))) (node (node (lf 3825393673) (lf 95662008434734) (lf 101166881570872) (lf 3825393673)) (node (lf 94905178124558540946620442) (lf 9298059818845317169180) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 942187) (lf 9298059832039456702516) (lf 942187) (lf 942187)) (node (lf 3383707) (lf 138005219033168) (lf 3383707) (lf 3383707))) (node (node (lf 125906229436549) (lf 1135017065582231619) (lf 125906229436549) (lf 125906229436549)) (node (lf 1663171) (lf 918844285750149150) (lf 1663171) (lf 1663171)) (node (lf 13282128667113555558440) (lf 138546787287104) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3506497) (lf 882780299124572168) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 1335431) (lf 3211609) (lf 792714907673067532) (lf 1335431)) (node (lf 1035927981061849222) (lf 123151745450051) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 12027736542807803314182) (lf 8855446048566051340318) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 68726792478765) (lf 1144024264971288648) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 13422895236) (lf 3539327) (lf 792724803814735892) (lf 13422895236)) (node (lf 105015240155279) (lf 1135001672419213328) (lf 105015240155279) (lf 105015240155279)) (node (lf 130856783528134) (lf 8855220876281263800364) (lf 130856783528134) (lf 130856783528134)) (node (lf 16175194289) (lf 1130531058946473992) (lf 16175194289) (lf 16175194289))) (node (node (lf 14161207443) (lf 86867056287774) (lf 8707691955289546227748) (lf 14161207443)) (node (lf 93694038668630720082395158) (lf 783712100156768284) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 2056395) (lf 1080959575597252654) (lf 2056395) (lf 2056395)) (node (lf 2056315) (lf 1130537658029604902) (lf 2056315) (lf 2056315))) (node (node (lf 10537312397) (lf 1144013272338382900) (lf 882806687403638840) (lf 10537312397)) (node (lf 4362575901) (lf 810734797835272222) (lf 4362575901) (lf 4362575901)) (node (lf 7047258149) (lf 112162400370742) (lf 7047258149) (lf 7047258149)) (node (lf 3391773) (lf 7231790284410349322248) (lf 3391773) (lf 3391773)))) (node (node (node (lf 2483200005) (lf 3309923) (lf 828759097855115276) (lf 2483200005)) (node (lf 3154485291) (lf 1080987068958376032) (lf 3154485291) (lf 3154485291)) (node (lf 57729796874311) (lf 963869282075574312) (lf 57729796874311) (lf 57729796874311)) (node (lf 132507057627309) (lf 1135024767532761174) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 9887652997285959254020) (lf 13086916624) (lf 9076861015148939018260) (lf 9887652997285959254020)) (node (lf 1466419) (lf 963869282075574288) (lf 1466419) (lf 1466419)) (node (lf 14430134419) (lf 112161729282092) (lf 14430134419) (lf 14430134419)) (node (lf 2007157) (lf 1130511268139532302) (lf 2007157) (lf 2007157))) (node (node (lf 98966046916740) (lf 109955995164712) (lf 1107975676206120996) (lf 98966046916740)) (node (lf 135802505322663) (lf 8855211860285916020764) (lf 135802505322663) (lf 135802505322663)) (node (lf 1826911) (lf 1080959575597416494) (lf 1826911) (lf 1826911)) (node (lf 14093884496544902398014) (lf 1130511270958104632) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 8191210140077751713934) (lf 13691543616) (lf 9076861034940148318264) (lf 8191210140077751713934)) (node (lf 4362592311) (lf 8855211861385427648542) (lf 4362592311) (lf 4362592311)) (node (lf 15369543845) (lf 1144026467752984630) (lf 15369543845) (lf 15369543845)) (node (lf 3309863) (lf 8560027915313891016712) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1543577607) (lf 3408241) (lf 7305649321597894688782) (lf 1543577607)) (node (lf 11068532865973856010252) (lf 112160655245328) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 128106595147913) (lf 109956800512040) (lf 128106595147913) (lf 128106595147913)) (node (lf 69826438291503) (lf 1144046255204073556) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 25839664226311) (lf 819744752848519196) (lf 828759098526203926) (lf 25839664226311)) (node (lf 64325255864341) (lf 139646432968720) (lf 64325255864341) (lf 64325255864341)) (node (lf 135804116066455) (lf 1135019267827138604) (lf 135804116066455) (lf 135804116066455)) (node (lf 2023543) (lf 1130512368188047382) (lf 2023543) (lf 2023543))) (node (node (lf 100615985488007) (lf 819749701120606252) (lf 9002839861568947552294) (lf 100615985488007)) (node (lf 4362543157) (lf 918834390011133980) (lf 4362543157) (lf 4362543157)) (node (lf 17114587295) (lf 900818886352961588) (lf 17114587295) (lf 17114587295)) (node (lf 139654890127584) (lf 108862053679174) (lf 139654890127584) (lf 139654890127584))) (node (node (lf 1466531) (lf 112163608395811) (lf 9076861061328427384936) (lf 1466531)) (node (lf 1441187619047702584) (lf 8264961087021922041886) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 15638257831) (lf 1080973869248479296) (lf 15638257831) (lf 15638257831)) (node (lf 3408183) (lf 1044931879700856840) (lf 3408183) (lf 3408183)))) (node (node (node (lf 11208417415) (lf 3449251) (lf 9002839848374808018958) (lf 11208417415)) (node (lf 8707709976289488486540) (lf 100059182333968) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 130306960629957) (lf 1135024762163740712) (lf 130306960629957) (lf 130306960629957)) (node (lf 17114718383) (lf 1130480481410842632) (lf 17114718383) (lf 17114718383))) (node (node (lf 9346855575561) (lf 1134992876326379548) (lf 747687703466000420) (lf 9346855575561)) (node (lf 134702322458773) (lf 139646433132560) (lf 134702322458773) (lf 134702322458773)) (node (lf 794697) (lf 7379508373079091216430) (lf 794697) (lf 794697)) (node (lf 16577781975) (lf 1130531060825522212) (lf 16577781975) (lf 16577781975))) (node (node (lf 172041) (lf 95668451049518) (lf 1098979475960266808) (lf 172041)) (node (lf 1548443) (lf 1080976071224852508) (lf 1548443) (lf 1548443)) (node (lf 1990885) (lf 1008918478797406260) (lf 1990885) (lf 1990885)) (node (lf 3326217) (lf 1130538761970434152) (lf 3326217) (lf 3326217))) (node (node (lf 1026919682161262724) (lf 13691543636) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 11953940565910847266882) (lf 9298059819944828796958) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 15638257865) (lf 1135024762163740736) (lf 15638257865) (lf 15638257865)) (node (lf 3195205) (lf 891787498379329544) (lf 3195205) (lf 3195205)))))) (node (node (node (node (node (lf 90119) (lf 3162439) (lf 1044909887320621064) (lf 90119)) (node (lf 56628540203047) (lf 123158993305667) (lf 56628540203047) (lf 56628540203047)) (node (lf 112713432342661) (lf 1135019266887614494) (lf 112713432342661) (lf 112713432342661)) (node (lf 7449976939) (lf 1144046255204073536) (lf 7449976939) (lf 7449976939))) (node (node (lf 2751537157) (lf 3416479) (lf 6789077440436839301140) (lf 2751537157)) (node (lf 61026049810447) (lf 117653515862032) (lf 61026049810447) (lf 61026049810447)) (node (lf 1062962225558880396) (lf 1135039055815114792) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 62129856913489) (lf 1130493675550572552) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1225023080250851340) (lf 774706001822973982) (lf 891809494249029668) (lf 1225023080250851340)) (node (lf 9002857884217955877012) (lf 1080987063388209168) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 104576584825608356753915930) (lf 819750793988456494) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 9372058511608756486326) (lf 96768164323366) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 253979) (lf 1135002774548742190) (lf 1107994371796418630) (lf 253979)) (node (lf 2056383) (lf 1080949679992766492) (lf 2056383) (lf 2056383)) (node (lf 1892547) (lf 1135006070466052148) (lf 1892547) (lf 1892547)) (node (lf 3211535) (lf 1130537662861443182) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1335443) (lf 3539291) (lf 6789140486433576091660) (lf 1335443)) (node (lf 31338833174537) (lf 138546787287107) (lf 31338833174537) (lf 31338833174537)) (node (lf 127008023060679) (lf 1008900880973791272) (lf 127008023060679) (lf 127008023060679)) (node (lf 13429734148749317144620) (lf 9371954905720602493000) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 13624254603) (lf 89620801110032) (lf 828759098391986196) (lf 13624254603)) (node (lf 7010555477762724118670) (lf 900815587817930768) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1071978770662473870) (lf 8264952087519248678956) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 1085498367919587504) (lf 1130484879725854732) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 29139004465171) (lf 1080950779504255006) (lf 8560172045895129923620) (lf 29139004465171)) (node (lf 101717107957927) (lf 1134992876326158364) (lf 101717107957927) (lf 101717107957927)) (node (lf 8389402717) (lf 7896107279136445759534) (lf 8389402717) (lf 8389402717)) (node (lf 2056435) (lf 138001864065092) (lf 2056435) (lf 2056435))) (node (node (lf 8117414155484147122316) (lf 963870386754863158) (lf 8707755016679445807160) (lf 8117414155484147122316)) (node (lf 4094009373) (lf 1008893184392364062) (lf 4094009373) (lf 4094009373)) (node (lf 7852564517) (lf 918844287360761910) (lf 7852564517) (lf 7852564517)) (node (lf 3359007) (lf 9076464691784659927048) (lf 3359007) (lf 3359007)))) (node (node (node (lf 11074084997) (lf 3260777) (lf 828739302619283468) (lf 11074084997)) (node (lf 15772000427) (lf 1144037461594194016) (lf 15772000427) (lf 15772000427)) (node (lf 5436416069) (lf 900819985864507432) (lf 5436416069) (lf 5436416069)) (node (lf 9298240007368016167116) (lf 1135039061183922288) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 112710479093893) (lf 123151745310736) (lf 7231862349700968775702) (lf 112710479093893)) (node (lf 12282405043) (lf 112162400288784) (lf 12282405043) (lf 12282405043)) (node (lf 7852433429) (lf 1135001672419377196) (lf 7852433429) (lf 7852433429)) (node (lf 68727329169461) (lf 1130494775867523092) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 5838659603) (lf 10939433000) (lf 96768163971110) (lf 5838659603)) (node (lf 9076626847213796245654) (lf 918829991964557340) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 6376054815) (lf 9298122879135705120814) (lf 6376054815) (lf 6376054815)) (node (lf 17114783935) (lf 1130534360702631992) (lf 17114783935) (lf 17114783935))) (node (node (lf 15033680028) (lf 117658683621440) (lf 8560181070686570725444) (lf 15033680028)) (node (lf 4228309023) (lf 783713202218582046) (lf 4228309023) (lf 4228309023)) (node (lf 7047274567) (lf 8265105215404137693238) (lf 7047274567) (lf 7047274567)) (node (lf 3195179) (lf 7231871349203642138632) (lf 3195179) (lf 3195179)))) (node (node (node (lf 4764852231) (lf 3195253) (lf 9002749776382260445198) (lf 4764852231)) (node (lf 103915728511141) (lf 774706000279355408) (lf 103915728511141) (lf 103915728511141)) (node (lf 1044945627757707400) (lf 1144024264971190312) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 132507192090799) (lf 9298239994716249522262) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 9961448981879765196810) (lf 112161126055964) (lf 828744800177422358) (lf 9961448981879765196810)) (node (lf 101716973740181) (lf 1144024264971190288) (lf 101716973740181) (lf 101716973740181)) (node (lf 1108007568553853078) (lf 1144008871808499756) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 69826975031351) (lf 96768029392923) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 963857191810515078) (lf 1008900885470511148) (lf 8781541983078813581350) (lf 963857191810515078)) (node (lf 516157) (lf 963856087936139292) (lf 516157) (lf 516157)) (node (lf 1843423) (lf 1080962874132135988) (lf 1843423) (lf 1843423)) (node (lf 3293443) (lf 1130537660177088582) (lf 3293443) (lf 3293443))) (node (node (lf 55528894341157) (lf 963880277192015939) (lf 55528894341157) (lf 55528894341157)) (node (lf 175926223011896) (lf 112160789757982) (lf 175926223011896) (lf 175926223011896)) (node (lf 16577781927) (lf 123158993305664) (lf 16577781927) (lf 16577781927)) (node (lf 3473723) (lf 7305739390291907379208) (lf 3473723) (lf 3473723))))) (node (node (node (node (lf 1106053) (lf 3293511) (lf 9076842994153359736840) (lf 1106053)) (node (lf 88859811120685952352403462) (lf 138552156643452) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 918844288368394372) (lf 1080950779504394270) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 15906726059) (lf 1080976074177642568) (lf 15906726059) (lf 15906726059))) (node (node (lf 4899282953) (lf 3539325) (lf 7231862348601457147924) (lf 4899282953)) (node (lf 11142328850567594852366) (lf 810742494416699408) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 16040681671) (lf 6715398563727063498796) (lf 16040681671) (lf 16040681671)) (node (lf 1657386792662138960) (lf 138000521560072) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 1543675923) (lf 86865915412510) (lf 1071953479344177188) (lf 1543675923)) (node (lf 65424767508519) (lf 1144046255204073488) (lf 65424767508519) (lf 65424767508519)) (node (lf 2056413) (lf 8264961095818015064110) (lf 2056413) (lf 2056413)) (node (lf 2023609) (lf 1130511269750145062) (lf 2023609) (lf 2023609))) (node (node (lf 1302683) (lf 112162266964020) (lf 134152230699088) (lf 1302683)) (node (lf 1400987) (lf 9298122869240100470812) (lf 1400987) (lf 1400987)) (node (lf 1990851) (lf 8855446060660679245876) (lf 1990851) (lf 1990851)) (node (lf 3490065) (lf 6789032397843495747592) (lf 3490065) (lf 3490065)))) (node (node (node (lf 872488965) (lf 3490145) (lf 8560027917512914272268) (lf 872488965)) (node (lf 57728185999397) (lf 1008923970718318659) (lf 57728185999397) (lf 57728185999397)) (node (lf 15503777927) (lf 900815587817930792) (lf 15503777927) (lf 15503777927)) (node (lf 139104127639757) (lf 117661435084884) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 1155085) (lf 100066497314832) (lf 1107982275289464852) (lf 1155085)) (node (lf 8781505959783715618958) (lf 1008901980485435408) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 62128917192721) (lf 918834391084875820) (lf 62128917192721) (lf 62128917192721)) (node (lf 16577896691) (lf 828739301008433164) (lf 16577896691) (lf 16577896691))) (node (node (lf 29139004465157) (lf 1144001175226966046) (lf 9076680879959936892964) (lf 29139004465157)) (node (lf 101717107859607) (lf 6715389547731715719196) (lf 101717107859607) (lf 101717107859607)) (node (lf 8389369885) (lf 112161863663662) (lf 8389369885) (lf 8389369885)) (node (lf 14020088513050675216444) (lf 138004548419692) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 10551960982613777399822) (lf 1008913531129298998) (lf 1062950674377605176) (lf 10551960982613777399822)) (node (lf 12685058205) (lf 6715389548831227346974) (lf 12685058205) (lf 12685058205)) (node (lf 15638241477) (lf 9298059833138968330294) (lf 15638241477) (lf 15638241477)) (node (lf 3522847) (lf 8559964864919107715080) (lf 3522847) (lf 3522847)))) (node (node (node (lf 13221601413) (lf 3195245) (lf 6051198666989325418510) (lf 13221601413)) (node (lf 1417261) (lf 1144046255204073539) (lf 1417261) (lf 1417261)) (node (lf 57729259970569) (lf 109955995140136) (lf 57729259970569) (lf 57729259970569)) (node (lf 9298226494919463764140) (lf 1080981565829988436) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 918820095354028164) (lf 139648916504592) (lf 8707601875600417259542) (lf 918820095354028164)) (node (lf 16308953267) (lf 1144014369366392848) (lf 16308953267) (lf 16308953267)) (node (lf 7986667591) (lf 8855337969871575646252) (lf 7986667591) (lf 7986667591)) (node (lf 16443662517) (lf 1130512368053829652) (lf 16443662517) (lf 16443662517))) (node (node (lf 5838921751) (lf 123158389325864) (lf 1098975077242667046) (lf 5838921751)) (node (lf 35737953558581) (lf 7379508363183486566428) (lf 35737953558581) (lf 35737953558581)) (node (lf 17114603743) (lf 9371954891426951331886) (lf 17114603743) (lf 17114603743)) (node (lf 17114833121) (lf 891820488761327684) (lf 17114833121) (lf 17114833121))) (node (node (lf 303139) (lf 123151745310784) (lf 9076861041537218084932) (lf 303139)) (node (lf 8523341855) (lf 7379508364282998194206) (lf 8523341855) (lf 8523341855)) (node (lf 7449927719) (lf 9371954895824997842998) (lf 7449927719) (lf 7449927719)) (node (lf 3457325) (lf 8781397851398063046664) (lf 3457325) (lf 3457325)))) (node (node (node (lf 9597689991) (lf 3342709) (lf 828759097989333006) (lf 9597689991)) (node (lf 130304812916909) (lf 900806791724777488) (lf 130304812916909) (lf 130304812916909)) (node (lf 15772262603) (lf 131955086458920) (lf 15772262603) (lf 15772262603)) (node (lf 16175194287) (lf 9372081019704308629600) (lf 16175194287) (lf 16175194287))) (node (node (lf 10671480971) (lf 963856087935901724) (lf 1062931982679932950) (lf 10671480971)) (node (lf 134702322573461) (lf 131955086458896) (lf 134702322573461) (lf 134702322573461)) (node (lf 712789) (lf 9371909854331165917228) (lf 712789) (lf 712789)) (node (lf 13798732086115580952630) (lf 882795697320525860) (lf 13798732086115580952630) (lf 13798732086115580952630))) (node (node (lf 1543675913) (lf 1144008871808360492) (lf 9076861025044543668262) (lf 1543675913)) (node (lf 516147) (lf 7896107269240841109532) (lf 516147) (lf 516147)) (node (lf 942181) (lf 900818887158333492) (lf 942181) (lf 942181)) (node (lf 3482023) (lf 138004547862608) (lf 3482023) (lf 3482023))) (node (node (lf 99517413499013) (lf 1008916280780783688) (lf 99517413499013) (lf 99517413499013)) (node (lf 680003) (lf 1080950779504230430) (lf 680003) (lf 680003)) (node (lf 62129453998121) (lf 117653516222528) (lf 62129453998121) (lf 62129453998121)) (node (lf 3408193) (lf 9002839845076273135624) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 1597573) (lf 3244369) (lf 792711609138135052) (lf 1597573)) (node (lf 819750800901554310) (lf 117658683621460) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1630279) (lf 8855401012569777553438) (lf 1630279) (lf 1630279)) (node (lf 1941613) (lf 1008916274136907848) (lf 1941613) (lf 1941613))) (node (node (lf 109960357789828) (lf 3441023) (lf 8707601874500905631764) (lf 109960357789828)) (node (lf 105015240155303) (lf 963864884028997648) (lf 105015240155303) (lf 105015240155303)) (node (lf 14966907023) (lf 783720898799976492) (lf 14966907023) (lf 14966907023)) (node (lf 132507192107185) (lf 85221278613512) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 12013707411) (lf 112160789782558) (lf 7305739405685070168100) (lf 12013707411)) (node (lf 65424633258007) (lf 7379409283991684235292) (lf 65424633258007) (lf 65424633258007)) (node (lf 1826971) (lf 95663149285422) (lf 1826971) (lf 1826971)) (node (lf 16443580601) (lf 1130531060959739942) (lf 16443580601) (lf 16443580601))) (node (node (lf 10478020865789331144716) (lf 1008905279020490804) (lf 1071986465498316908) (lf 10478020865789331144716)) (node (lf 1548349) (lf 9298239962830412316700) (lf 1548349) (lf 1548349)) (node (lf 7315726437) (lf 9372026952319524274228) (lf 7315726437) (lf 7315726437)) (node (lf 3424537) (lf 6124985639985762959368) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1409392645) (lf 3195235) (lf 792724803277864972) (lf 1409392645)) (node (lf 10920940896786378440712) (lf 1144031964036055126) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 4899528773) (lf 98960341893160) (lf 4899528773) (lf 4899528773)) (node (lf 132507057823949) (lf 139651667968084) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 24740957921293) (lf 13690757136) (lf 9002839851673342902292) (lf 24740957921293)) (node (lf 131953275027628) (lf 98960341893136) (lf 131953275027628) (lf 131953275027628)) (node (lf 12396716473473078722576) (lf 9297978762848117375020) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 16577880243) (lf 738675560569667598) (lf 16577880243) (lf 16577880243))) (node (node (lf 810733704834072708) (lf 10939269160) (lf 1062939679261327396) (lf 810733704834072708)) (node (lf 135801968418983) (lf 774704903452196892) (lf 135801968418983) (lf 135801968418983)) (node (lf 16980353229) (lf 1144026467216113710) (lf 16980353229) (lf 16980353229)) (node (lf 2089087) (lf 135251742343195) (lf 2089087) (lf 2089087))) (node (node (lf 12819095695) (lf 1144014369366499382) (lf 8781695115361749106744) (lf 12819095695)) (node (lf 16980091037) (lf 774706002963824670) (lf 16980091037) (lf 16980091037)) (node (lf 15906676901) (lf 1008918478931623990) (lf 15906676901) (lf 15906676901)) (node (lf 3162407) (lf 6789140484234552836104) (lf 3162407) (lf 3162407)))) (node (node (node (lf 7231862348606289805445) (lf 3244399) (lf 792723703900438542) (lf 7231862348606289805445)) (node (lf 11068532865973856059428) (lf 774704900767711248) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 7047028745) (lf 131948912050216) (lf 7047028745) (lf 7047028745)) (node (lf 69826572574823) (lf 1135030259721961556) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 1171471) (lf 774704902311346204) (lf 792724803948953622) (lf 1171471)) (node (lf 64324987412517) (lf 117653516058640) (lf 64324987412517) (lf 64324987412517)) (node (lf 135804116164807) (lf 963882481986748460) (lf 135804116164807) (lf 135804116164807)) (node (lf 16443547829) (lf 138000521674774) (lf 16443547829) (lf 16443547829))) (node (node (lf 100615985488019) (lf 139648916504616) (lf 8560118003799113007142) (lf 100615985488019)) (node (lf 4362543159) (lf 8855247889082935050268) (lf 4362543159) (lf 4362543159)) (node (lf 14967038111) (lf 8264961099116549947444) (lf 14967038111) (lf 14967038111)) (node (lf 2072817) (lf 1130531062973005892) (lf 2072817) (lf 2072817))) (node (node (lf 1351843) (lf 138546787147840) (lf 1062977062656868432) (lf 1351843)) (node (lf 12819226783) (lf 819741997895434270) (lf 12819226783) (lf 12819226783)) (node (lf 16040927463) (lf 109956800512064) (lf 16040927463) (lf 16040927463)) (node (lf 3391797) (lf 882802293115224072) (lf 3391797) (lf 3391797)))) (node (node (node (lf 10134610055) (lf 3277175) (lf 1107982274886811662) (lf 10134610055)) (node (lf 6936768500368374268044) (lf 1080950779503951888) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 15772246155) (lf 123151745450024) (lf 15772246155) (lf 15772246155)) (node (lf 17114718439) (lf 138004682096667) (lf 17114718439) (lf 17114718439))) (node (node (lf 11745222791) (lf 1008913529384468508) (lf 6789149506826970382372) (lf 11745222791)) (node (lf 134702591025317) (lf 123151745450000) (lf 134702591025317) (lf 134702591025317)) (node (lf 6510256201) (lf 9298239971626505338924) (lf 6510256201) (lf 6510256201)) (node (lf 17114783975) (lf 90170356006948) (lf 17114783975) (lf 17114783975))) (node (node (lf 188425) (lf 900815587817930787) (lf 1044936280431722552) (lf 188425)) (node (lf 1564861) (lf 9371846795140289593372) (lf 1564861) (lf 1564861)) (node (lf 106994141370981130044981282) (lf 9371846808334429126708) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3178761) (lf 1130533264412213352) (lf 3178761) (lf 3178761))) (node (node (lf 810742502000967812) (lf 1144024264971190339) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 1728707) (lf 900806792530427934) (lf 1728707) (lf 1728707)) (node (lf 13282160193960348811304) (lf 139646433132608) (lf 13282160193960348811304) (lf 13282160193960348811304)) (node (lf 3522881) (lf 8560172030501967134728) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 1597575) (lf 3277145) (lf 6051207673089068548108) (lf 1597575)) (node (lf 8486322024707295297670) (lf 123158389325908) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 98531217821732469624815622) (lf 9298167906335885885470) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 68727060930661) (lf 8265105225299742343240) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 1138699) (lf 10939293712) (lf 6789149498030877360148) (lf 1138699)) (node (lf 131404458762415) (lf 1144008871808172048) (lf 131404458762415) (lf 131404458762415)) (node (lf 122059348295822) (lf 9297942734051098345516) (lf 122059348295822) (lf 122059348295822)) (node (lf 16175177961) (lf 1130533257969762312) (lf 16175177961) (lf 16175177961))) (node (node (lf 14161436819) (lf 963859941058854942) (lf 9002839860469435924516) (lf 14161436819)) (node (lf 93696104730989123407855654) (lf 900805692213231644) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1663131) (lf 1135002771931004974) (lf 1663131) (lf 1663131)) (node (lf 1024123) (lf 1130538757541249062) (lf 1024123) (lf 1024123))) (node (node (lf 12684861589) (lf 1144013269854871604) (lf 8707746009480191049784) (lf 12684861589)) (node (lf 8389140541) (lf 819741997224230942) (lf 8389140541) (lf 8389140541)) (node (lf 7852630117) (lf 100061195796534) (lf 7852630117) (lf 7852630117)) (node (lf 3440925) (lf 7305577260705321746440) (lf 3440925) (lf 3440925)))) (node (node (node (lf 4630683653) (lf 3342691) (lf 96766419140620) (lf 4630683653)) (node (lf 7181033515) (lf 1135030259721961507) (lf 7181033515) (lf 7181033515)) (node (lf 44535120453641) (lf 1008905279020367912) (lf 44535120453641) (lf 44535120453641)) (node (lf 139104127590605) (lf 1144031966787518550) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 95118293049483) (lf 117653515821072) (lf 9076897043945958047764) (lf 95118293049483)) (node (lf 3691421747) (lf 1008905279020367888) (lf 3691421747) (lf 3691421747)) (node (lf 16309182611) (lf 94563637657644) (lf 16309182611) (lf 16309182611)) (node (lf 68727329415253) (lf 137998239399950) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 98966516703364) (lf 109964249595944) (lf 9076861023945032040484) (lf 98966516703364)) (node (lf 135801968320663) (lf 9297933718055750565916) (lf 135801968320663) (lf 135801968320663)) (node (lf 6510338135) (lf 1135002771931168814) (lf 6510338135) (lf 6510338135)) (node (lf 14093884496544365527102) (lf 1130512370469748792) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 15100797085) (lf 13690757184) (lf 9003083065844430651448) (lf 15100797085)) (node (lf 4362592303) (lf 9297933719155262193694) (lf 4362592303) (lf 4362592303)) (node (lf 9003074085041038983332) (lf 1008906378532257846) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3326247) (lf 9002749773083725561864) (lf 3326247) (lf 3326247)))) (node (node (node (lf 2617319431) (lf 3457393) (lf 738668409583337486) (lf 2617319431)) (node (lf 97318390292645) (lf 963856087935844368) (lf 97318390292645) (lf 97318390292645)) (node (lf 128106595131529) (lf 963880277192015912) (lf 128106595131529) (lf 128106595131529)) (node (lf 110621361578709332567834670) (lf 1144052852273938516) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 25840603766799) (lf 89620667170844) (lf 891809493309505558) (lf 25840603766799)) (node (lf 64324987297813) (lf 112163608395792) (lf 64324987297813) (lf 64324987297813)) (node (lf 1108007568553951430) (lf 1144026467081895980) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 69826975260759) (lf 1130531059885998102) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 118208171532423) (lf 94568939257900) (lf 9076626837863919976486) (lf 118208171532423)) (node (lf 3825639465) (lf 8855256896282189807644) (lf 3825639465) (lf 3825639465)) (node (lf 1843297) (lf 112162266153012) (lf 1843297) (lf 1843297)) (node (lf 3162371) (lf 138001997496390) (lf 3162371) (lf 3162371))) (node (node (lf 1351717) (lf 112163608395843) (lf 9076870070726705397868) (lf 1351717)) (node (lf 1441187619047702584) (lf 8855256897381701435422) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 16577847527) (lf 1135017065582231616) (lf 16577847527) (lf 16577847527)) (node (lf 3424567) (lf 1071953477465128968) (lf 3424567) (lf 3424567)))) (node (node (node (lf 13355901063) (lf 3187075) (lf 9076626824669780443150) (lf 13355901063)) (node (lf 8707709974640019669132) (lf 4295294992) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 121509793800333) (lf 1144031961552699432) (lf 121509793800333) (lf 121509793800333)) (node (lf 9372026984762366017710) (lf 1130481580922486792) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 44531361898509) (lf 1144003926019784732) (lf 8560036937906308562980) (lf 44531361898509)) (node (lf 6936804533563976614036) (lf 1008923970718318608) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1549291054145634376) (lf 810743596075876398) (lf 1549291054145634376) (lf 1549291054145634376)) (node (lf 16577781943) (lf 1130534359360454692) (lf 16577781943) (lf 16577781943))) (node (node (lf 466965) (lf 963865983540813870) (lf 1107986675215024184) (lf 466965)) (node (lf 2056381) (lf 1135019266753396764) (lf 2056381) (lf 2056381)) (node (lf 1876163) (lf 1135019268364009524) (lf 1876163) (lf 1876163)) (node (lf 3178765) (lf 1130534364192292972) (lf 3178765) (lf 3178765))) (node (node (lf 8412526040113556504708) (lf 13690896451) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 11953868501719538221060) (lf 9371846796239801221150) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 16175145189) (lf 1144031961552699456) (lf 16175145189) (lf 16175145189)) (node (lf 3227973) (lf 8560181037701221892104) (lf 3227973) (lf 3227973)))))))
set_option maxRecDepth 524288 in
private def p34834 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x14829a2c5530a4144e689c93438b9a10729a0c4790a414cfe3788592867b01849924337866e0cf41ca46ef8dde44d299ec4590c094cee3f5887aa673220441b857690f320a443c533783b208723b4c769100521c643f88708ddf0604377533590124ad2999c1d100be4ae62e992b8a6630cc410e46ef8e324462375c24b072915ce37785730dd54cbe01a92fca65b07442ea820ca6571774940532982ee432a993c19d00960352992c3eb0ba2133c20f5323853649fa990d1090536086a98fc6ab0dd909b60e8868105720a0c107831b0e1e44f2130c26d04c20e5298ec17d21254c6e91f8808a633003c00d931785f204f298ac01b25fd4c4e41487bca607203c98185f0a62320a43de8849041e4c3e2f8930d85061a0415c530b8b1619fa984c27109020342983c5970be94c1698085f4a60720a44245301a536210297fc19d02714bf61f485a50986100a20dc3eb0835139e1f9845b254d1396272851109cd1abe35785b90b254bee2628402906b0fc441a52c380960674961479386361e4a97cc033005e40b226ac5d109aa107a0dac1b525b50d26414877a868f0d1c1c08348a5ef010c9695291839e4a423c9c1d10f254bd602392f380ea0262978c8750f114bbe009800f02c94bb600781668f271724034820c861321643c9430586120de418252eb8aa6108426f523d810248f2974ccab1ad20ea46514cab873e0e641cd8caa82db010c049801901a105a60b6801b02d14b9e0eb804d03ed1946236849e8c9b19442bd864c8f9f21843e752e58b8e17d2971c23d051d4b8605180cca5bf0f441a052dd8b2200aa96dc11502cd46c62bc857b0cfd46b68d691b10d0646ba44cc28f0e42226296cc7eb1095201e2da922c84a721fc403841c83d3073c01c825303d14b5e08a813ca5ab028c07d52d381460342968d18b231a1a0c8c4421f8bce087a967c3f10a6210523f4c89d06ea1fe43f452cd897a155c26f52cb86424b2644b87df90fa1f7a963c3f10b7a1052962c2790502091406752c38146033a960c80910cf220443352bf85ce04da95ec1db048a00aa95dc7430cfd3b560308ed4a5730c3c10652b7803a164a95ac5d5083b0fac20e52b3853e1d2433f486b90b221aa958c05302714abe0ec85e30b254ab63db8776a5571edc420481990522062954d29b10253b561f5841d0122201c43f877691133d2416c8ed49037222443e881aa3ff1c7c8ff52a78092104a952c5930e4e1ad429052a386ea1fb444987e2a5430efc1ef529f873e1cb2200c3e908014a761f58418a53721fc4035299839e07a2396c71f0e594a5e0388094a52b1c7c1d2872c8d631c9c358529387d2166c22484008d631ac4290529185b2167401e81eaa51f166c22585f4a51b090c05480fa81ab045409c40d381a6004406a528b830e0f1c0a481aca4e70efc9395289873e149c29f813f8aca0f8c41788310fe904ee09d8013027d02760eb80470b760bdc0fe409b813a003c04d476580a6103a3b1c00d0eca1d8a415c5650e7e47d4415479790fa1e5a943c3d90e954a162d7840ca50716740f4528183b20cbc10e527f83b2177410d527d8dda15bc2fa527b8362059c08e8491092e148493cc1c90a6a070293bc2cf072949d61638342a4e70e7c1f1527180a604f2937c11502d51d2e392874aa4db0fc40eb8055005549ae2da847d082921b693585f490a721fc42947698ed221b2935c7b1108549a62de80550821499e29c81caa4cb20a4401526383421482930c1b102ca008407d47b191021ec292fc11707291ed617e813c8edb1db43da40ad832602b292ec29705260e5240fc859103d496e298925988da12123d3c65305591dd63d387751056159292bc725043e178c2f3874aa4ab179c10e525382360592928c11502c9493e23684a2a49b03e41565237a46e1592925c1d90bd2087a924c1bf1809491e3a9874d1c05491630b82568f0721d43c1485190ea2142921c53109094906351869f231148fe44087fca47b17a410e523b90a221d43ff52398f3a20b23e6c8870f9948de442882c903b200c41487b28fb31ff4440881c8f3f1f6443e879ea3e315dc8f887faa46b17d4919c7fd1102210a918c57723e22132917c0891f6948b6305864890b7216c346522b8fb221f4444489184860aa242fc3e71119216e448889310b51dbe3b7885ea42b0e9c90a52298696489e1c482b0a44b076c0ee8394a447090c13e522188e2148290fc723076a191439a52038e3e480a902c3bd2409041e3b7878d020d48763f7879d910e1e723c7d20b07bd1dc63b8878ea4370b8c3f787d7910e1f5a90cc3f507ee148290bc0c903de09fa90ac52f0c421cc2909c2c7241d48461cf839d16e9483e12183ad072948360c2852f0331482e44287eea4130ae413e5207877e0ef46845205857e0c82901c52f0e5d20d62dc84128f6f21fc3db47f7913a0f7c3b9c7730fed1d863b088350aed226639f88990fa721843e947d191261f42900c115005547fe346873110ba22164438884a3fb061c1e083e3035e47ee3f691f991261e9a8fbc89b0f5b20c43d651f5912622428f9c577108247c643f8834a3df0f8c8f6c89111261fb28f5c3bf0f470e740c283e3016e1fd40cd83e78ee21e8a1f2c79d110e1e2a1b3c3e706ce0f928f4c1870a860f040d651e788de120a8f2c357077a0f928f1c4730939) (ReplayFast.packedGroup 6 0x9b403880930dde4e6c0da805d0bd644ea401c0710362200c04944198b8e0fac98284189def0fc495348038026059a0dac05d04da200c91e91191dee05fc8498071084217a40da83f3022a0764022802b08ea4b6c0d8932109453bde02e826d247a44642f481d907e601c477b8ef90866136426d817f2126011408a802b08ea14840d080d4a0bf1e143fd4803a1fa442402e939b08b6449421a826d00e23bdc77c842127564eb4849880300ca49ec82f48038dde166c2e481d125f24c444014fbb88963eea990c1d900ba09b40389320841b17240e8887b04194eb602e87bd04d94eae210830b00ba09b492ac07124a94ea616a819502750a0603981d90532086a13dc27b06f60a029b1c50d0945432e33786a684db0174136807326c6432a136d0cb00ba43f4034826d00ea4d8a9cfc6830be14e6e04d805ca733012422d8098a72b028407252f9807e4be29bfc19d026e008406653778c16191a98bc073012509b602e86ef0bd609b4865807101364bee049913b80921182898c1b302c91ef602284d580e2024a136c6ef226211042e383eb00ba13440b98179083e424c88c880f008a20a40498849003609b42f88599262e44ea136d1090dde44c42e383eb0882134420f880f10521ef40bc911904da1352909c2b9241e0aea816c3d124251356377913100ba43f403984d5086a10e49bf44d5a1fa135402e937721250cfe08a833e8ffb0b5409e44d580ba43f403986ef2732135440488810ffa4d5c816803725f2449489ec0490125135602e9395227a01cc37791310b8e0fac20f84d5099a432c19792faa73305fc88c539580e6212a3dfc7eb0f7d4d4e1149352a7230f5c0e4537780e64d8219fc33f02d54dd60229296a68311c42445331864e0e52994c46d09114c760378094a60f4aac2f953018c16478a97dc05d24ab05ac0098092a27315549434fbb807e4a3c91992f890f74aac2fa478983b20cfc92a477ba60217ca222c7631011098628c84e880bb1bbc7dd877b04664464130806100ba44c2130cfbb0dde1dec119911922123bdc77c822b21fa098404085e9043a48f4865816f273d09863778fbb0ef608ac87e81d90466446489883eb0b8e111413084cd083e202c43a878910f6424c0bb808921960cbc03e92510362085c0d4905f050603a243dcfbb0dde1dec11590fd03b208cc88c910910f64e6c86542618dde3eec89884450ef608ac87e81d9046644648849377065e01f410b9139101621d43c491090dde3eec3bd822b21fa01f40ec823322320cbc10b829920be0a5c1418ef91dee05a40b581a90042004c08d80e924ba03f481682610346033295fc1d90662179c10c51378ab644d6236849c843b076410e821b064e497243dc16f1f75212e0ec93308ef73eec37784571f764bec87e805f0dde4bec87e85c9257e0fcc42584cd1f764ea484991352196136426e84db00fe44f443d830b24a24c1c892877b226d4c1e377928f0ef72124414877b27314bee95f937526523eea97cc3e90b364bea95fc84b099a3eec37785eb226211a41f585c700c2107c4078829109205f484992e5251e1654892841387e2104a89bc0530dde3be477b85f5260e165489b841524d64d02425cfbb0dde4dd49bb92bf227a171497c8115263a01fc91e926f21fa0c2c0e8805f041a1efc3f5884b27214c7637792bf227a17ac8988469099e317a97cd31d1f754afe9bb937522123eec77c8ef706664ea4849811524de05a400c800f00b201fc03b81b32262417c9ca92f9033a4afc13080cca75305f47dd53a7a43a0f729c6c3eb27194e963588521023a13029d1c27105754e861d781ca88070fa4201539fa126067c179813aa73b0744106535383a217249a9539b865e01f494082170bc60a6425053998362417c99392f9a05a4be49cbc0fd0121087e03e81d9067e087a89cc29b22714e563be87eb10221bbc93ec5c7083921ee2e481d1041a1efc3f5884b10f649f2994d23d26514e4e0ce8136a7234a3c2fa91250b3244ec17c9270a47b076491e538f81e200aa9c6c4d1083d017602f805d03b243f202ec05f00ba43f4865923d865e48f29c5c59925c94cc62f39330a5b31df496c85f2a71319f49434497892e14829c3c3f300fe137421948378c0e19842bb8855110220da209c05308254ae6113805f0ba64ae2415c5411055213e440884ea6ff4dfc89244a588da1482250c4a10a2612929c2c5a509921b2a9c1c1a902cd1e1643f878490af21d442b53818362059a9bfc04901291f8e44987e306e94dde865913582ee3eea377d1350dde1c649bb537d86ca0b9c17982b9053e0a541ca537b875a0c1a9bcc0cb02714d769ae9342a6ef4dd488c807102f2432a9bad11903023eea9b9c6ab10f14dc62b5841ca6df117404d536d83b248f299dc04501294ae695c86ab0dda4cec3df53658e020d1a377c6ef1f7644d438c936522314d7e050935ea6d715bc37653698e0213929b1c17326c54d9e1f88412a6cb05fc9b1d09326c30114049535fa64a4d76072935ba5e2202a9acc5190a26137a99ac7fd110201b499a53578086024a9aac04301294d4e186820ca6a3127c28c84de90f3203c43c86eca69f0bcc1738394a573074495c534d8c0e189a8f8c60723e14d2e0ce80cea69306740e0527f853249fa9a3c3eb063613549969313a626203a23fc47f08f6)) (q (ReplayFast.packedGroup 6 0x1a249815097a12e4c2480d47bb80ca10d402e87bb24d6202c40892f1102e1efc87c84b70d021a2415c828301ca03a410780a10292433e80f9309219d43e62af81c9035203a414182b90d0212d23ddc435219243140b990910f764bfc81547bb80ba02843dd8aff0a9a194457547bb80ca053c0a580e30f0a4bc440987bb096e4c3410750c589e620ea417c26f01361184024882f2236024c0389346905f026c13784610092024c0388019275e10d402e882f222e431493584d110164a6c40b884121f203fc8139309223a449e2cb86890be143e621a805d107612ca80ac5b5082920ee27c8af4905f08a40bc883a8eff0f8c194d1ed0e7d09be04d843500ba01d422d826f20aa43fc87c9357204603fc050931f00760ca43ff855f0f0602ec2fcc19503950ca687c85f9204509be04d845b00ea10d402e877f20c2416c2e4859b224e41649ab9015263e48fc42185f10d021a1c344906520c61784305882f04de4d84827426f9d723adc04982b90576004c14a826f072a0ca40b9905286530ca40b551278b9208a49478843247e4c7c9ab90148eff026c03a843500ba449c3bf936100ea4d5c03281d12252433484a93cd205d44a603285c9225203fc80f8173203544a693d859b225149ee3fc927aa2531fec91f8785108617c434082b905760a0c07481a9038249e41d981a68eff01d49b0807526ae01940e8877f0b92166c89480ff0126406c00987f902d61fec91f830b0f6e210c987820ea253166c9ab91290126406c00987f902ce1fec91f81a90f0a210c98780e88eff1dfc817512987d2028498f803b27061fea893c09b08b601d421a805d224e4f2403a9357205203fc03a9357205202842e480650126004c0b3816b03520c2c071878525e221043dd820f05060a2489582b90d021a5c2f8859722511dfe01d80a101fe0fa49e59383098a1dfc84a80bb008a065406a53cb87d203fc050938327954f3601f80a107d2043c262800d27971fec1ff53c9a6c24ef486353838f0a0034071810d27054d1e0bc90cca4f74c7c80d50d382fe413a418d0f5220e20c438791128ef71074343877a907710d4864926b2536210493d9347219a20ec38490d2a78f1ad426053c58b3617d29e1c53109054f060d480e2a0bf039482f83fea77f05e40b9908ca6574324863901f00ce028499580e4a77b05cc84753bb82f2440a98fc03b252541a6388906906364c7a9dcc5a508054ede0b9908aa76b156c1e981bca7670ddc1a553b18cde12829d7c5c90baa44ca9d6c2c706014eae02492f2a74b0b24090539b80e6025a9c5c2cd0241495e92b9102a71301cc90245f980764a4c25985f7902e1ffa2b5c5f90ad617da3dcc4d1203d15c60e8830d26a608a410687b90ae21d8a9c3c8410be14dfe2da9328a6e315740de4ef588e202b2779cef31dea1482914c3d124514d1e186830f21a94d0e0339305265a1e242ee821b050603a43c392f1247e202c20e856b0ba21004897532d80ce408c87c80a101c64cae3c392f1247e202c9b88400a64316ac3498604a62703fc8125311a0be038a982c06724d6202c97880e30142409297cd1f90359206640c8848a58f166c2f9527ba4d64c4c93d52b9898a0ffa95ac5b508214ace01b8762a54f05fc84a52918a22146424f52838b5e4d9a930c78920d1495e8859215845243d2902c29b1127178c10d487d8a1221f2443c54d0ca122062f4843290ff176c219487d8a1a127a43bd219274921d6025937e90c30154963485980ee498241fc1d924ad20f60378092867f01f419f483b88824e2a41cc30f25711abe1f886ae906301b49a3482f8d3a4aca414c1cf250506660c281988357061c0d541af830e06ba0f6c1cf03d907ae0e781ea833706140cd4197830a065a1fec3e907f90ffe1f483fe904f0d3c90241ad830e06b2107c1d1041d107e1f5841e84170744105420983a2082239dc7210e751d0639087408e7b1c8439e48258e3e4852397c71f0e5d1cc638f87308e7f1c8439f47f988964be23d7c7f90f5d1e963fc87a48f9320c43e447eb906220ba3ccc8310f310b163f582c48ed71fac3b5477d8fd61df23b3c8290ecd203e414880e8f8b21843e2478d90c21e323e1c87d0f851f1e44387c68f23221c3c84113910e044a3eac8930fa91f6e44987da9047216443b481790ea205a3afc8810ebd1e064408780801b21fc0064577907e15da410c83d0aed1f9e41d85768fcb20e42bb4507904e141a3eac8210a0d1f2641285068f8f208c28343758fce0dd23c8c7e506e90b163ea82c484831f24120475f8f8e0902089c791022500363af800c8ecf1d9c006476b8ed60032942c58b0c914a060339342a4ff01c49ab527b80da4cb219ec443067907a62d181e8a4d701b495a5269845e4a423b2c3f10ec9492e1f8926aa43f0fc4942520380fa4a02090c19102411aee39386ba849b076c126421b83b2086a10cc1d90431069e0c681a683ff075c0ff41fd83ae07f20fcc1d703f107ee0eb81fa842f076410b440f87e2103a20ac3f108291856394861488670fcc21942d383ba0b4a260c3f7098107de0eb81f6837b063c0de47358e461cd2892c3ab240510461f88410881b0fc4206478980fa1e2288cc559271144262f29386a1fb01f4995509380f249fa77cc08124951bbe1f8926884db14dc90f41b580ce01b482a405d80ba) (q (ReplayFast.packedGroup 6 0x117c21a90fd0f12418c99180672106423c96d81a9000e4d0c978803b10164c9481a508fa11e409c0bf901aa11f019c050803b01ca40c497884c510164c9484d508380ce40a49af912ea0d3002c0e1809b08ba01cc2509323220d418e04d81c308ba128282fc4d1218d41563078146a063028482f502f890210520e1c1c3082e026c230800b00924c5a811c687221d20be2f3821a8f0b067418241c380ba070c005807326ae026c21a8093009211842f4821b26261e1488547c3a18e40a403193948f0b0a0c882902501424c7c01d87fb0ffe1e143c188170f86001a184c24b0b2503a628885190945039e9939024800f03a400380e68387002c039809b26c2070c04993570092118491e936d065620c40e481c124f2069c1d9875b0575070e02e81c301fe0c24005805d01fe01cc9ab901f02f2409a3c3c4d30dd90c26005807326c2026c21a805d24fe12dc815902f2036170c34383090adb1fe42cd810c838715b403180070386002c0399205013610d402e878721aa433486885e7204515b682a9063001601cc90284a1001601cc902809b086a01742f4830904364d5c98b804524f61fec3ff87850f06205c417903105061a1c2b650678d460aea0e1c00b00e6481404d843500ba070c00380630f0e128486690d10bd2408e343821b050615b62b684b48f0f002c039809b086a017493f84d500260124022816b02ce11840d485e904360a0c0738787247e408a0e1d055001601cc90284a10386418e9a3911a8387002c98b804500e64d5c2f4821b26da026c22d9205086a01742e283090386166c3fd87ff247e1e143c18817108620bc2f88687206141560058073013610d402e84d5009211842f4821b00e61354009816703520a0c0748787247e05ac022804924fe408e0e192a72235070e93d81c29ddf0cbc0b44a87a552107228bc5170a3e127a3ddc5830c8d12de039920526ae40c2184c00b00e617a404d845b086a0174882936d0436070c07f93572051070e039920522560a0c343856d05260a5c88a8eef1de2070c1848337096e157c41881c7033e1eea418c55b037915b62e18813102e214c42286610ada17c23ddd08f0abe071c1d78709225a131c16e8aba8613431c88a912f068a134c1638a87157a0d6c56b41c3a22a1354022817f211d05563098147814a0932086d2330be1002e0a39057028e43d404d8435038601740a3810d2186002c989817301c7010c9ab93152115002e0e1814700ba026c21a810d2186002c26885eb0106038c1a687ba81c74eec861400b813610d40e1805d24d64a6c42085d5028e0434861800b2626010c9ab80192216105c21a805d08c2449c886848126964eda005c147013610d40e1805d2216043486184d1086a49ac40887bf00ce4d4c881880d0612202c97884171062408c17c81a901d2038c101800b02a90be62af81c8821b49ac40481d100ce0fac038927f26264c1481281a901424b6c0b3908b021a4aca0e1c14721ea017404d8147220e10d422e807508b64d5c9898065220a4094050803b22164c7c3ff87830176065440b82f9096606a40e145f787a60722137c075012506d62fb84b4828f026c21a826f08ba117c0a3905520ba416c0da85d520c6414c268841f101a208c0bc905920d21c5c833506389aa00b4022904f098a418699a83fea04749ac95484b2828f026c137845f08ba10d402e814721f6408c86081790e3243da811c07124fe13548118013005a03fc0b381a92659051e1379061028d20be07f882ea0c3017404d843520c249ac405881725e220243c0923f00ca425483180ff21060114049801b25fe407c0bc8719204d420e02e809b086a49ac404923f20c242548418719277d418e02e809b0bd610d4041882f21220114049801b25fe407c3dc9062a123026c2f5843501064244841d083007e4ae284ac80b102e4bc44048781247e019493f84d5005a011484a80ff2572406a84ad2fd105e1c4c8195061813610d402e926b10164bc4032845f20c203fc814804326ae49fc00d90c725fe4ef2830c09b08be17ac0419061218e4246268906382f21eea830c07124fe1354814801301424f040b34147813609bc22e8147008649fc8649357003605cc87c4eb988da120a0a3c09b04de117422f912307d201940e885eb086a020c02e902b01fe028401d8eb920c20d34864805d0f7643142598815028e1d8a830d0c902f2445a75cc03b00ca074403884d5008a424426293ca9d6f0f541ca482f814200ec07187c3817612cc0d481950387157c0e146978d3a0ae217cc0a126224c7a137c26f013610d402e846100920be482a906120ba4ebc0da84d520a6134420f881125361efc420912720c64d4c82c8eb91d6e05cc82784a10d2e0ae4141820f06164df217cc09b04de1184024843500ba0be487f90fb00ce171c20e929b1082449c88084d521821f0c07f902304e212040b647c3a1f613440418a8702f208d43e187f106ce2b5a17cc09b04de1184024808300ba4ebc417834d05f244cc049801b00e2433426887bb01fe40bc0b992ff21291eee5438ad704721f0c3f8836685f3012404d80930032006c038843500ba1eec07f90cf02e64474935929b1082449c84b813924e206340ce82e705f23aa481985990be21a0434382b924260a7c818511da05643e697f9090a19f4324867926b0b2e) (ReplayFast.packedGroup 6 0x44fc8f0805521a51ff62d487fc8d671acc169456d8b7a01542b6511d843640b499b510180a216ec17e81fca1f3013c2075061a0c24662866c5b90829424e1268394a107184c126506180b20a6c2f1821b00fa418282fc45523b5023e017805b272d016602c83491092433484991dd011e477c2b5868723b5016682f90f300d64044841805900be016c8b79081036201ac808817d030242f48de832f24a1420e866806b2022420c826802f011e024408191daa1a316f486850d385ee07f2868c05526cd433e01785c302061a1c96c8090a19b424c8ee806b08ae4042841c06b2022417c8799327210504de0ce811505ea04da3bdc5c30ef543260298834a18f11649b350c580d6114c80844978922125a860c5b121370bd40fe509585b6425284bc5a9080142562d381eaa12701ac80881810e3246f2848c46f0c29423e2ed8604a0d30b1c1a24f8583624d2210ec08104393e0e2e7805f02020a2404880b9a55a082a047d1df0172023a139d1cf00d6113480840b981724774035901104e645bc111913f00a2420a139c06b20223e0c035901121fa06048de40b9801e01ac808822b046608c48b791bd233244fc02a8051009a473c85e904d089e02e48ea806104e643cc197821705060a6484080a101fa4d72139c06b02de404205cc06b202208cc8de822b22de48f40b790f2811f477c139904d017201ac0479010817301ac80880b923ba15c489f8223045a45bc8de90fd1f0705dc879457180d640447c28f830b6207f483490f30ae245bc113908f237915c603e8570a11f01ac80882f5210705f485e506980d640440ba816f237a0bd485e40b980d64044044802f1f0a3e0c1158233046245bc8de9199227e41a400d808100fa01e48ea90f3210205bc0509281217a202417a878103ee04dc1278195017141a6834821d0af207f40fd82e504be49741ca832b042d41a613382f103ed41962f4821aa0c7097c1ca427380d64044139913f0462088c11691dd22de46f487e9061a1e6417e0358177202109ce035901120c246f4139916f0456417a830c06b202208cc82fd19923ba09a440242739f0a3e0c8cc827304d207ec97385790af60b9410e925d00320864126832b072909ce1788272a0bb100491985f285e70bcc421505b858e0f441a250338a12138a402c5b103f50b6602085a9204e0b64402876d03d501ae0359198a04f1314201427384e607da2b8c5dd0b6215b699b821b03fa40b40fd42818b7a07f204bc38304f901ae80f857122de01ac9c48097094106d62de81fa812f15c48b7938923be01cc14090bd036a4134021809708b611748e791dd23b6170c343856c836b15c48b7938923be0a0485e806b2102476c07f809b08b611748e791dd0ff21a1c0da4571a03e0a0485e857123ba409c0389033239e00fc262809b08ba41848ea505984d207ea813d0f3050205cc85e4571850242f42b88225227e011c26a817321e500de08780a1006e11161f58445038515c62e4901f00d642040328281217a416489f8047204e46f47dd91cf0b7a07ec134904d014200dc26a90f3021e15c2813c06b21020a0485e901f20b244fc2e48065013a47842cc85f510821edc813820aa0b31724032803d0b3a4164414824f20b621043db820b05060ad282dc5f30d020aea82cc5c910d9414e02381f6a09f154c927501f886a026a449c30d04190a06022828109aa43ca179c7b103d50a06022931722de0a048ea8075012a10d422d845d11264772140c045262e45bc035908100c6050420b84d10baa139414080930136006c21a81c310221efc827830b203e0d940e481cb05e60bd4418819d07060f5c13f82b4a09f01ac840820f204f0a0c14482b90d3a477a80fc045029204e40ce81bf209a29d407f91da850305e48de406b80de01ac89e91ce80d701bc049806b22de026c21a901f005a011c022913f217a16a411291dd08ba47542629335080501ae81391bd013610d4037909305020a648ee85c10bd2085c80d91d5065e4134879806b083a202491f931f23b5409e80f9027227e40d60378800a04f08bc11091dd212645ba80fc06f204e42f480f91dd212645bc81991cf007e131441e8047227e16a404d843508ba100c99a91d4a067012422f8096a057093c15d501fa03e409c85e8fbb239e40a6037913ca04f01bc9b0501f8b821724140916ea03701bc9ab4697a3320a8434b4893a3b6473c449859b0b9217d4421923f263e4d5c82647fd80821ff40f54893844a44fc400c047012512362e4822b0415121e243850d09191f0e31e86a6896f0a94449400b8056055c07d400787a60d12001c00b000612dc82e8073000e414c049804502e6413a3dcc2d50275001e91e905900e6001a25bc003001601cc04d8435012600b4024804520b6413c82b920520ca173426283ff0ff64a6c94e81c3099e498482941c380d64e32072c6ab25fa1bb44118800800f4d848694003801601cc04d843500ba070c22e845f26ae000c07f931326c2024c8159029096e406c0169281098a202491f83fe8007002c0e1809b08be117421a9069000e01cc2ee821b05064d5c3e18067206a1ee480f841b1012202c91f92f101ca000c97e903302f21c5c813503580ce028401d80e526564bc4268880b08351f0e033905f0f864d6c20d4007a0d2002c0e1807326ae177410d82830136)))) (q (q (ReplayFast.packedGroup 6 0x5054251541780a6473a3bac775035d505696a807b0939504e3678592a67f1bdc99f541182664af29b8c3db26e14c36023930ca7bb11e423e8520864b171c2cd92e5006a210c420923f2536100c27793dc86470c941b78322891b017c246540f8b36043499747fd8f621ff2a06c05308294e7e2cb939ea81716bc2735409879a0a3aa03c2df03d51dee036877aa60f19543744f5d8abe1d72105d30704153d4e43d820a9e9f3d4c7ae84471e9d3d4e21b843b1ea55016037849ea53301042d49298870b01ec1c252b7803e4adaa01c64701921922817c5b5009e40baa00c59b08014ff630587430d2a19fa91bd2370e614e161b181689e2b01349fe4efb80a24c32744c05526193a167448e851d353b8e382834a8ed31da49c24e899d123c541118efa9d1308ac1188ee29d0b3a241128e84a7ff1a842ee93e4a7fb16dc13a81faa7f71a842d5908ea61b09ac98653f98322064c0ec808100554fde1118090a7eb01f41978216a7e715240d753f18b2e08ac2f953ef8a5e0eac39853eda3f60f82832c08120c94fae3f783dca7d34f9c12b50cf88aa167411890cea7cf1f3c3f953e58b5618129f1c6f909bd4f861f9849c870b0e3c1c28193031e03ec24c82a8a7bf06340c781c4a183152486053dd80c2107a9edc60b255d4f661f883f308cd4f5e2e285f4a5bb07bc13b458f8322064c2c792dca7ab040c45553d3831a063c0e04e15899e38529e8c30f18694f3e1f984a684a710d412953cd87820f822b6c5e9010215b20fcc2f703f14f2e31586370b252a9e55584f7154d4f261fb83f309c14f162939198a783155c380816109c54ec621080f927614efe1de831d07c21f7c3f846118e52184429053bd83b6076415353bb82b2057c01553b984920ab236cc3f107ea120a314c6350c52164a368c6d10db2164a9dbc52927294ebe2369397090548e62949395247215929d4c1a72192121a9cbc5b921924d9c1b5c0c7034d097628c851309c5096612e836b04b109862a98261094d4e561d380b703354e36236848aa70745c42268fd4a6fb0e6c93d42af8aa610b425342ab855e0e0c155535f8df244629adc6dd06854d4e1ef934ba3da1cf2145c7d105154d1e2f38218a68712f4090533d885a1942996c079042d4cae9b684a0a647196498ac3cf0a921cfa988c47501594c3e0578254a61b16dc0fd52ada55a1cc2895c12322554c2e08b813ca6131614985530582324f1a981c32f00fa49423d3c0d70f4d4bfe03e8216a5b316dc0fc52b98e421c7c71652b38cb21cea956c23d1106222c3e887cf0ede0a3412b82250d154a9e88484a0a50316ec2db8734a4f708f412d526b8d8e4252930c42f094148ae329873ea427084496f52018ece2082316c6390c5a164a8f0c3c30e79477e1d286c70e5d477632c873ea3b70b1c18151d5a4161cba8e7c5b526cd46f63c7872ea3330f7c8b7d20b0e6144fe28c8488a12b0e9484a872ea267178c10c512f84464522896c42b0b2544ae35e8302a253080c18f50f382460c12869c0790055431e32c885aa18b01fc928485b90b61cfa860c3cf0e7a47dc0d750bd8252066284ad22b05c542061839061871209e282fc7c911354136373873c8f2b1e540c150118b7607e23cac79d0f293b562da8277048e191a0fbc05103ed20760a086dd06891ee62d881f88f6b1e343d547798b62011c0fd46978b5e4cf22b8c041212a207497e44b780ee48021bac11705a501ae2e4805f091a0dd49ce405980d61a5c02c4375857e0f14139c28f0fa60dd209bc4c92771023e03c84b680d701ac808906122de42f404782230ae2014489f408f84e601ac808908100b6023c8e78035026e02441a488491daa1de49e291dc8ef301ac808908100b609cc04791cf006a04dc04887b50ef248fc3dc4ed58f6a09cc03590112102016c04791cf006a04dc0488779247e41848b785c923ba1ee60359011006a1c5c97e91e08f6b46f43da827300d64044840805b011e473c01a813701221de43c090bd032a067482680a101751ed6139806b2022420402d808f239e00d409b80910ef21ec485e87b500a244fc2d487b903d51ed60359011217a05d406a90f2826f42040358137202109ce139808fa17a014c2b8808e8eef1f8c3e5825a8ae342f4830916f00d640441118227045644fc8de90c123b9023e840806b2022476c08090c5011d04de08091da811f15c4047904d217a014c03590112102016c0488177030200cc87991bd026e44fa2b8d06122de01ac808908100b61ddc1a487b710923b548ee85c908ae15c49ce90d30f6a46f276ac777253642f4029906122de16bc8ed90c524d6431c8ea457186922124830916f00d640442e484570be9023e2b891dd217a014c047883523c21664830916f00d64044115908101fa0284017805b26ce16f489f8ed50ef2417c0484ed580d6404401787810f6202ec9d481ea811f41848b7806b202215c48ee85c9210208ac21a808f0eee1edc02d939d069221243da8ed523791ed6830916f0b9201ac808822b217a014c18690f30bea04542ce8599227e1ed48f04ed5a0c245bc0359011210215c48ee85c90456023c1a4884921a617d22b8d08100d6404407e802f217a014c830916f225247542ea84431daa088c2b8913ea25342f42d78053218d448e3f683e2a17b42f4035817d2021434e2ca859d0b32) (ReplayFast.packedGroup 6 0xae4101870f039607241ed8de70a72032c2ae874b034e44cc09a8fc301261354a4ac06f26e1523e2ae81c8a8cb01cc10b530ba8ca185c1cf834d06c60d9c3f687ef23f21f4444287310a0214ac3878e55261644641cf948f19c636fc69d928b077a08f41018c0d292a0a32985c1cb0c2e0e7c1a683670fde221439885230e1e14ac88c93d3075a1fb43e883630e4a522406581a7039236fc63b8d3b05ce15741ed83bd04060e54985874aa913185ca445499875a06340d382e7241d525e054824ca90b0b941ca5465869a0d8ca42947f183a1c3c0e5839f06ce1fbc442948b0fda1f44a4794650c421cc429581c91a7636fc2ae83db077e08f410194730e955196044853906ce1fcc3e2878d0fde22141cf8cb31936338c101852b046e1cc43449465021530761a683670fda1f448fc8cf11902372c6a583bd047a080c610828d183a1c3ca4ac653292715741ed874aa9231b2c43587e6a91f31dc613948d8a561884398548b99b21884a44c731290f14ac718548586c60d34a3f82b928fa072c1d685390196069c17a827aa8fb0d9c3f987c50f1a1fb43e883ad1c8231b46db8d3301120ef41018237046a077c13d8279015e08ec0858687051950760ce8306a617194c11d828c96ab2e546c88d6516aa507468086171aca0e7c9859272a83b185c6c8839f22321bec6ab83bd07c64c2e3f7888528392d563a88d6516aa340493987ef110a4c2c6b28b5528fa3402848c247212151f6a3e927296ab35941cf8b55290a4c2e6c78ca70c4235941cf941c96ab35f4a4387ef0f3a2d5412183d90e4a063429c83b301960e5413f81a700a24c2aa43c36706c230faa42c88f0ee60f8c1de8d5729071bec88c5481877a1e3aa3fc70f223151f63f78d7d0f3a51e45aacb55286a360aa3cc53928df032c994546b90461f9aa34c1cb28970ecc065827ca83b1cc42958d829843037ca0e4b959b2639bc61085231c0a0e7c5ca861728dd2e567378c21289638143ae946b19ea391429c8b9528ee1e743f79468a8e31dcc1f1546b9c0a51c4301946b1909512e70294790fde1e747228539289551ee1e98394a8f30d341b35059809a4162a3ac1530a8e06b2a26c519090530867378e05073e1d746108617289a51bea378730a8cb02bc9944c219c0a5194a388603190a0d8404483670fda1fbc3f987f10fa21f6c3ce878d0f8a1e5ca358cf528ee39145ca83af1cb2373c1de947518420c0c18081b5033a121a610c2bd184251e41904c2185920e041d78a4b148e05040a4814f184239942ab81bd01ae03b40798105005602bc09a81a6a8d738141b083670fe21e5c3f987c50fda1f6c04483ad1cb2373c1de947b040651ac6a7547b846a077c18082bd063e51e636e871a9cb30b1c18183010246077c0c18e59046a13bc0a0820126ca3992a3bc52f272951c61cf945928df223c3b9946986ce0d8464254658c0638141cf83631b9e47943f7888528b21c3ca34861728c951a67028c851b9e47943f7879d28de2e541d787f10f2e1fcc3e2878d0fda1f44044834d1496291ca348e4528ea51c4a3b8307034e06d4026846b04de1182a3bc123030605040a78e6504ba06742445471875e0e041c482e505960b24173946d034e02bc06080c7020a00ac06b9470a8eb33d470283bd190a353c15a823d04061a9ca39c653051951c633382b1212208542c9546d880a16faa34cc8501120d34a34946ca8df50d472c546d875a32140448dcf28d6353c101823503be0c1c09181830282053ca238e64a8d70acc8655469875a292c523838905ca0b2413f8279015e1a74a0f8105172a035c06280bf005610942505467904a14bc42f9394a8cb5134398546386c20d9aa30c5930dfe084c1a1545f871209faa2ec6bf2671516e13d827f04860ae2a2cc6bd289a1cba37fc6f50dfe164aa2bc1df057a0c02a2ac2c71b9d514e3e887eca8a3067417f544f8cca19a42c94007858e001aa26c52b1cb1512e72c9435172951262a984a2a88f108427246678cce19ac2c9544586ae0f729d4c5392751431e1e690c690571c84415432588720c92a07c457281d1dee21e877aa7e317249f853c5873e4f1210ec5e904394d76033935ca72f16e49cb51dd879a47729bfc46d26fd4e7e2e1939ea80f16649eb53818b4e501a85ec3a32179409e03b9380807f00fc81341138312044a90ac22f24290b160ea82c48483074c120475f83a61d7aa1bc549286d41361e4904ca8871534927541f8756507aa20c5312651425e0209096a7fb177c9fe41f98b7607e28efc52b23bd1a5e2ed8696a65f11349974137807e04da94ac78f252950ae2ad942aa87f16e4a0653f987e64fe20dac055036922060408880a87b1c8c0c683b70e6a18fc31785210976164aa1dc3cf23f247d42a49437035a1b740a084e2a873223c3b99272a86f0f3c39e512b875614bc3ce8885033244ac89254358a5604ac1d58198a09b151482654338dea1bfc9e5543187360f729cbc40d0a724e5aa17c52d272950b62a491f923ea06b4188873ca8570f5c07c81bca85305dc870537fa6fe1212869c2c921a5509e28781a6a76b05849da5425a3ea1cfc39d8505062a1f8a3dac1af0f6a0422a11c547029606b2a10c46d0a6e191424450d385520ab405190d2a0c30eb48308300a83f14bc0cd541d829206aaa0dc19b28331e944478730a82b)) (q (ReplayFast.packedGroup 6 0x44a432e82c3270d1b9637086e5270f1d849c3555f847e196c146554daaa25532a50d4b12a860f743f691f5189652848268c7b2ab2557663084fb18ed556eaa68fcc8e5b1af439655598aae180c210846908c20124049807101ea555e94884e0aaa34d1c77c821700fa139221cc2d50e8a026ca58839f2a860f743f987c503925544aa580890ea2353c6e78e27040608dc7e191331df2086410b932d0ab6493c7ec8579001e104421c8fd6aaab026c7ea95538112022c630555185aa1d1404d94b1073e550c1ee87f30f8a552c04487511a9e373c7138203046e1a74aa6954f9df24cb4250554d88a23f2aaa5c751190954d6163950d205a1c9ca9a5549877a5112a63c123298d551e0a786e70645551602282feaa870d841ab8c4aaa83307ca11935f1cc530866a68c1f18423732a90d5211b9954fe1c48306a8ab0d5ca2a553d873e1cbaa9dc7050e9554e63f68366a8a30634a288394aa6f19bc926431f863e1ceaa9ac2c7205a0f443949460a917522c12a54138bbe1c1a987d30f28260c12a99c3ad28be0bfaa98c60308d154be05781a70a72390a9bed37d07361f34a8a52618cf600ac9c792608497092ca6a54c5a98a1382a96c42108c554ae0ef8300aa530f6433c82a90bce524aa93c0af04fd087e1ed855d2266087ca495525870609faa91c7250e4639baa90cc8304063532a8fc4210941547629c8e44a1a70e041c490d2aa3747dc0d6481da86e20740d655198ab619bca8955178a16146424555158fde0f8aa89c0f9249d54460ee94d28f4f4c543d393f2a9af19f4a6b550f8e52091c1ca550d875a07c436b8300a9571524a55550ba84a0a32a84c83f249d1dc63b881088f570ebc38f87cd0f220af43d58e40aa0f188411e8256a997032ca65550585961b3c181530f83e21b5c18247ab85fe14e40ef930f034d041e08387aaaa070134068483f81ea20faa7fd1fb03590dce2978730863f0dcc142831ea9fb0f2c0d754f9910a1cc29c7c0f7271d53c60c882c9241d51a629783ab28d20662a75c0f329e1453668d8c550572080c8a6436b826a0daaa73c359040641bc9969140a99b07bc049548b83be0bfaa34c85f22491e863e787a0a8a30eb41319450a67f09fc3518276a4cf0eb431c81f104fd0a2e1df9273047a0a2c3f6523ba476189a89cc133026a00aa5aad4230e9347ec1f14747a3f606ba3a2c33f0de31d445ca433f867e4ab45aa8b950e921bc237bcc9b29b232ca378c6f7056e53343a387450e120724392818f0df6087ca8092670de2072c1d78301036a53941ca857b0b6e072c12684710182122a378c725031e1bc437c948a9727130429046f7a99a1d1c3a287090e1a0ae437b483f81de00aa10fc21f107e01e49b846f7a99a0eb439281c9031e48941cf86fb29620f8c3f788850de21bdc10c9501170a4184a3481ef03e2091c99f92b701264f625c2c7250c2e190c31991388e932e545aa92ad067e1d243a18653073e2e1415b94f929620f8c3f9876f1726539c2f5868b2266188464d8cb329b2309aa73c39f29620f8c3f7888529d61c6aa45c2c9098212925c9cb930402539aa29c39f2916223c3b992731a652e4e6788d4b077e08f4939945305192e163a487430ca60e7c3928b9329f252c41f187ef0fe622143b78b8529fe17ac34582b90c2e53f483055019b6e34cca6c8c6ca9fb0ae4a7e94f528f953fe1cf94b107c61fbc4428b850e354de60259378a9fb51a413181cb29f714e49944b858d7a2e14396c72d0e5e185c291852b28de38c2a7cc2c7068a0d0c2f1807d04352e4e1d686531a960efc93987ed0fde1f445c982b92266539aa7bc6bd0e5e14ac72a4b93858e0d0c895820117260a340c6823b072951b6321946ca9eb0d5c6db54e79a96372c64094d984060d548a0433fa9ce2e545aa92ad22320cfc0e451398e624cfc2919218871f0e241bd838f06110cfe384913929b20f6407c942b05760cfaa79c38906f60c02a78c0ed00554f3e1fa93ce867f0ab4155838906f60cfc18154efa9860e241bd94e4a9d71af4a7554ed85961aeaa75c72d0e5e1884a74c52b19c5539e33e8b948ed31da409b54e586020c0ca71c05103f5538629591fea9bf0d5c6594a3d86ae372a51dca3b147a164aa6ec62119b12e1635e872f224a14ac5c254db8f1a035c08454d98cfa0724a6bc3d92926090c07c942b0f120ac289cc6f9227153562398614a9a70b2401546738a7219cc0e454d184860eb40c685390196483c13f82eb034d19ce339867907b21c940c7855d2432533e1d6920f244a0b2c2c95419875214bca0c9476a99b524c0e454cb8a72069aa64cf15060d531e35e83068ee31dc43fa52ad972a2d543a892aca98b146424e54c3855252ec156447188de11c412654c187b60722184d22506120e52a5fc04d100952f602692e0a9630efca5854bb80f24cdaa5cd477296f48741b354b5882a11aaa59c275060d52c61de8d0ea95f0b2c1ca54ad87e20fcc23054ab81be06baa54c2cb060d529ea2f8306a7c30fd49f054a580fa20faa51d3ed251552866188c4b174e0efc9f68c20a0c70eb41729062a937013c20a530b804205aa956d30b2936380466183a90c420d8c62a8da128fe346c1e2870f039215741ed8df10e9614ac32992aca9374c2ca4d549f8d6a164aa4ec1411061526e1d6836318aa3684044947f1a36) (q (ReplayFast.packedGroup 6 0x7b43d99265007d506e1d5852f283555761018fc2aaab09941ca40798de20b0caae94272b12072403c82c7139a274410d85e72aaa0d12ac4cd1b18aa086410b932d0bba01f4ac180df10622fb2aaec2c32b1236840e482c7068227344e8955cab130b0c68d86f12ae2315280bc83f10613e467c89017020641caac1cf912b0641ba8acce8f1e4a08cc796407980f24562ac3cf911f1a03fc7ed558588da129aa13c073284d560e1199074ab0301c40b2557f9f8641ac07e9036aafb3c9478482271d1d55ee0bc8fa8aaf30eb4182830303de534aabbc4212aeb154c24e557380e22e9aab8c20306b24502a13c3ad26c24d5c04981ef05fe0e2413b46f18de2509cab7c363042e01f499688310391509ea1383630de155b68fa873aa98b154ca625427aace0b0c37881c9284e556e0448d1b1b42080c15c834d0ea2381438c95692ab6376aa13c2c32ad9418e1d6906304d20bd4a13556d8136072415c8df12ab255ae2778df8aad355646fc904d25934b24aa3556785863152ab2c3950a3a02b2ab1c13905fd557e0378093002203ea1f2d41f07ca04120a9c547079e41340a9951a8ce70f2c339479587561e5490654d185d60e52a38c08929a11bc60e482c3139a27443789471058e557c1a285e7043601e4418555f858e55760ae955582ae55540e55545875a4c5c0f79544a8e3085c996915980fa20c2378c2c30572346c4e689d128e20eb43788e05079a4564163834306821b740ae815702c237e42a2955516d21cf48958894aaab063c1d6954f257a00ac1ca80bf0a3a06c4056554f875a07bc09a82fea2b30b0c68d82b90de23154044824f1b4253448ac809aaa8343640a79523aab237e28acc43518aa346c10183591c0a0ae434086a30d3a1a948ac915b22ae165c9cf865b1086213c31346f18586315404482d50e6e1bc404d94d128fe3682a68c20306b23f12a3fc2c70df60d0a610c0c518411f7e038816a86471f7c191514fa29e024aa3ec0f9054d51c61618e02a51b01dc94652dd84860a9c44880d70ca617b62f693f2a3ef004c0b5514fa6ae4b72610c3ad033a02fca6982fe947f10d42fa46738cb252ac2f6d1f726290b0e161867328e251f46a683bf19060d841b387ed0fe647e43e887c50572353464180891cda290c51f82d506c654846108235046e17b42ce875d043e1c3c38a91512926453c35586530d920a34432823f0ec151f63398c8306c20d9c3f887970fda47e4a38808903960eb41b18dcd28fa26b460f942b0282060c091947ea9131b74329873aa8fb19cca3883631b9a0ef4641836106ce1fc43cb87ed23f202245228a4128fa072aa38c67319060d8416183670396063404494712aaa19cc5228a4103960634a9a8dcd077a1fc43cb87ed23f20d84044947d875a548c73783d92a8253c4a3e947fa996390aa3ec123026a060ca75954ea8e3320c1b082b91faa5224a90946522812e16a38888e8ce7557c339947d058651fc3ae4673a8fa072c0c68673111e1dcc5c283668ce751f40e5818d0ce62e16aa19387205a54d43928a468ce7072c16182d50e8a026ca3e839f2ac655740448e910eba07243398e0d095a3fa2339c3ad031a0f64912855d29a22e1432186732925558e71184fb1ca955862a291dca8fb51f4aafc2c32aab1cdc3ae554f82824dc2a3ec2d50e8a51f41b0955ca8fb0b0c15c81cb031a51f41b19489858e3c943ae81c907aa1bec2ae874b068a0d0c2f1815d223951f616183670fde0b543a2809b05720e7c38f94b12aaa51f411d955d01123a340e487910eba1c64387821f1fba3f8c7e183151b9617bc6d5547d85860ae41b387ef110a0e7c0e5954f291251f2aa7c3ad2996032c17a8276aa9b4bbc26a554b856654de1218e58a9430f5c907538786c2253a161c2c30566090c894c1c91cb30f5ca9b4c15818a09da161c2c319060d840448d4d077e0d9c3f687f323f247d43e887db0f8a1d4473794ab183e26a416383d306c6395c2778e6317971c040b083449353320c6a695211b9a41343728e631c4a1cb604d8bca8873077c11a42c3873e072c1d682c3087226a41e183e30fde1fcc3f888850f8a1e5c3968bdd86c60b1c1cf8d3b01120d84295872f0d7a0c0418181df024608d40c18201028213bc9b28d428e5b0d8c1d6839f07860f8c3f887970fe61f143f788850fda47d48fc82c729561cb4180830303be048c0448361046a060c1008141068e4d941a086dd07a61cf42a28c14974f01bc41849a988720b0c4d487511a9d26a61d683bf073e0f8c3f787f30fe21f143cb8361110a0d8c044875128b2396221cc2c3058e0e7c0e583ad129e252c61883bf2a960f8c3f687ef23f22214a558ba707a6156c1b18c770a561cbc35e8301060607bc099883f037a0574993802b257a4c42161c39f039652c4aa183dd0fda1fcc8fc91f50fa21f6c3c687c5087252844d4809b058634a427d8d3a858702241618dab09f636fa5e5d54d046d0b0e340904d040608dc11a955f039e16745e5954d13da0b0a5e5c5eb1c3e556c899954e935302244d48d0f209a350caac8bcb135b152494549a9886a1a04a5586e5135226b45ee95591b8e151439e873f0dc61b7c32d9129051204140578db70a7218f49945129846e08d42ce93868dcb10d4340904d040608dc11a81cf0b3a557c16189232ab228ba161c6e50e76) (ReplayFast.packedGroup 6 0x1fbc3c2951d015e39140d3952ba652505c92c4eaf873608f40ef82570c2e541c9948e408f0b1f341d7952b04aa3abc0ef8784a48b14e41d783012916077c9229328ab3301fc0b542c5858a15daa45c3af015e0674a4542ed88da128c33282eca9d31af46618cf3073e49cc3f7888529d21cbaa3dc2c728f5565e4c18981075e067406380c106060e041638d0f209a350c2ab93bb0379565601686bd2b2954ae3e6952b0f21565668d8d4d1936353c69d839b2b2751148eac52b23a95646180839503be08ec12b558f910a1cc42958d3aab1b0c042db94e4a8af515c12b54e79966539c613558b8112041209cc1190271562601081388f431e8412d55838b6e48b2a85c3cd0fa2542aa22c3c307c54806a5894451a1d081e1038205240155c603b8164863f0f148fa87db063e1f8aa95c2bd2a560952970c04f25c1556e2ab81bcaaab02240c155418df60d12a80c3e3243a0992a60c55d0cda11b4a4991090939434e2ad90d307e61942a5dd20b224952ce1e68659051d5266256810aa8e303fc34654518a021cfa869c55b249e3f3636b86cf289d3e4e9e5842b093930861e283cd1b9d0bf6117914881571474055847321250bbe7e28fb3045e3f32176c4a30cd2164c9e585b909050ba60818f9285cf499401542e59a1e353c8268d43202e20fc98893ba84cb14b417e402d84ca0d340168723075a30849ef81cb039214ec177824307ae0e54a78922529320b9c17482e50e1e1c6406280bf0e6a0d9c320863104e21fcc176878d21a6253ca6794eb297600aa869c0af05960b54897945107e24f6c869545181123e647eb8fdd1fc63f840858449241f1aac3b442ef805a0bbc01694510c8a072c29d81c927be099439183ad0daa0d8c38c94b3298231b490781a7026a2e9c897932d0112561a907d451005a19140e586d504ca31b439193df0a7652cca6083ad244a1c641b1864103920314a3882c9082a48348978219042e161c03e9016a25f483c885912f1fb952ce1d68381070651c413b82f5034d51c61d6819d2965514601681cb0a760eb436a8734a41f51c4115823121e9483604d9357229f01d42304c21805a1b541368de68da314b41ce82fd82560662132c02d05fa072c13286d127be1c8c90782cb29e240b412183ad244a14ec0e486d50e6a1904318826b04e20c1409a914f135e30828a7c02d05fa072c13286d10e464f7c81681c9075a489412194f1241e0b2c3a686d50a761cd4320863104e209ac1828135229e550c0168723075a489412194f1241e0b2c36a87350c8218c4138914f06ce1fb48fa920d14963082906d04d184248642ab8a30a29f2744610c59329d64c4433d802b182b085415846d1805a0bbc13242fd805a072413283d705df1d5c15c42ed8486453c0378073054d0996906802d0e460eb4a2893df0396072490792250a76099417782ed034e0bf42ad921885fb1c8c29d82fd0c62090c60a94f129d6308436894bb842a0a9aa28d391241b4834016872327be072c29d82650e660bf61d682fd28a20e24176827885fb0eb413d82fd034d099629d8723075a1cd413283892a0252ec1825501875a0baca914265875a0e541328300a41b17dc01686d504da31b41d6838103920e0ca86802d0daa09b40e594270a761cd41808275036e5504a80821928ca48342ee95432b0640f4aa3c0fd1fa95406a809545aae23682aa0cd1b1a76550c8be84c322e1548e13a81a6a9ab0224aae4ba789aa2e9c04954c1875a0b94aaa54719f6a08947e15427882a21840278276982b0eb40f78c148053005c01481388587178c33f402d805a4e441615347817e02b23ccc65326290b0e01694c1005a0b0c3cc934706564afe77c8da11c0a315495f9133265a085ca32807d0112509a9a3c79905863814016906518aa0e040e4954501120f4c0db81b31b4244cc9a3942780f209846fc520d98aa509c0e4808907a63f541ac8da08fc30eac9064799858600b4a3881c907a606cca6a8e051a360ae462a87990136556a3ccc02d07a60b0c62a80891b42080c1c083ad2a82548c1a686e7029e551c86d87e10e161e6418381230305550662a808904060d340ef82350f821f6caa39522a8e353541618d1b005a0ae462a81c907a606cc6d0820328e2315404d83592a8155e621184a0a9ab0b0c01681c907a606cc6d08d1b18aa080c86b8089029e55746fc809b28fb55643ae511d811201e27d8c4bb0de61b3ca764e598c5a2fb6a6a859281db11b4abb40798dce053c7d8402d805a01e40768bed223a07225f6c1c901da00b41218e590eb903b60e48079005a0a6414d80ed26e21e24a494079858600b403c889117da00b4121947d00f30724016807901da19f4ab3c70f292503b601682b30eb901e6161802d01da224403c8bed97da19f496e8e0480f300b40768078aa370f3c2a4951b262903ce07c82b081db0724161802d05661d744e689d1039619f439294f104860ac4a4980f301da53ac38481352af152ee0ce8276a23b063c12187252a5240b488e94bb00fa4dc2a66c07d28554b761e792dca92b1264272514f875a453a378c2c7068101e6121947c805b01e4ab781c905861bc403c8d1b2ace093c16a83631b4202243d9955d299a00b2932c07129291ece04495732ab900fe8fc89ac805b080caae90f526c2026c049909d086a00b402491430b52))))) (q (q (q (ReplayFast.packedGroup 6 0x4c440158de7085a56149fe84e48d7f1964a8587ec867f072c17280ab075e14ec36a8735005a1d5c15b8cc3067e11c6163958c867f33d467886590c2e32cca6f91e522fa45ec3f687f30c160b0c33f85d70bc247d43b786f722ee45ccab0868d0b3212b420c42e58156072c1d7853b0daa1cd430b802d03921c8c0c68c9b1a9e346c1e1839b063a1fbc3e682e5058e566a172c1c9005a346c6a78c9b073602ac2ad81cb031a14ec39183c3063a1fbc3e68d3308da14843f691f5130626041d786d50e6a185c687904d1a8612f4a1e86fd08560cfcac8838908e2069c09a82e488e3260c4c080c7107e565a19fc1b309c90c761cd83e285db154cac240ab805a02ac176831d056e0cfc6798e03047a0efc1cd83e30fda1f440e4855d07b611c437d947f0e960804a394471843e37341ab952122810cfe05581c907b61574176802d056e0c7439281cb075e0634361833f058e1bec1608345072a1d2c3c2847102aa14e443b958d29f50cfe05581c9043e072c176831d0d7e00b415b86c30c420ea439b82d50f561cc42958df11b7e0cfc93983571c2e1fcc8a084ad01161e343b7810905121a323d5c88f0ee649ccaa28c548f0b514c6f346c38d7e08f41d48737075e0b547008e41067e49cc1df85390fde1f3444294f70d8628f4163948b1d5e0c02361ce2301160ea47908fd50f56499409a80948d7f00b439b82d519860cfc66684fb19c50c760168c9b1a9a0bb46a58621075202ac39b82d5039215741ed8d1b0e8a34a4256831d24021bec3a58d3b0ca6538218ec02d19360ea4ac787ee85db1d44055c75d03922f740558e6f05da373416382c11cae13bc73142ed805a0f347018cf307360f8c3f691f50ab61c8411e8a451482072c1d7950b209a194c7318fb11c8614e42368f93093a55dc21593cb275d049615a86a68227128c2508473225902ae5ee81cb05aa539c11e83a9015638145ca8e4524e60efc3f787cd110a51641d4924528aa5472055c1c917ba539c0e5802d02260ea416382c1075e0f4c0c682ed06060c0409a81330342067418e80f501de02ac092926d09090c762ad831d249e1a54994431d9c7213bc71842ed87a60b1c35e8709068a0d0c0d881d921a6379c8ea8e3085830f4c5e5411383922f74a7382ed022504965028a090055044e1d481cb024a5684160855b075256841e6823d022636844d789ab1b7e36dc6e392730a5614e42a287ed0fde1cc48fa87cd0c2e1cfc92293290ca60b2406395088227156c1e6823d07521c7c0c6831d01ae044c29c846d097249cc14587ed0fde50943e68653248a12741c682cb0592130424b44b9aad637c218ec55b075208f438f81bd2b461f2c3f694451bce491432882c92b310b0635e87090e5e14ac6f88a1b1c6236fc72690d306ae1b9c0a781b121d1049611e83a9039600b49c18125135e26ac7c98db6824b155c1e683a9047a1c7c016831d01ae044c092927305161fb43f794250f9a194c92293e103ba3e4a092c9d1139a3e4a089c3cd047a0ea438f8de71406281c71887d324e60a2c1ab852b051e1fbc3c2865b110a02c405a872f0d861afc1038125097205141608112863b155c1e6823d07521c7c1d7802d037a53a40a092730fda1fbc3f887db2a1622143cb86530cb6493c5018a071c620d5c29587850e5e02c405a86c30d7e41e415e831d0fc60624103507986060c040918861030603f42619078a7071af49c18da11b7e47568ea9272a7071c242ab83af031a521c0d884e509c64f24210850b0a3612f49cb9225202e04d40d380c725ee379c7068357056a4e0aa43c6bd0aae1c7ca7492730fda1fbca8588850ca61cbc927948685db07245ee94e705da072aad0c88f2b421dcca228da0ab3f063490c853914110bb6acf81b703760e041d4823d05da36844d58db724e6434c9f3924485db0e1c1c083a9047a1c7c0c695a105da568c3e587ed248a51146f355a3a3ea542c8268653249e38e2176c6bd0d9e0bb439755a19106223c8fa8773209a51146fc42ed8a4614ac90c8a1b05da38c2acfc23d075200b40db83cd0e3e53a493987ed0fde47d4442959f0ca6542c4d789ab1b6e3f347c9559f836e06ec1c083af279e493c5028e310a561cbc35e959ea9d3379c4e889cd21a63e4aa73cbdd0392072c1d7802d12d2259ca7382c707a653a41818ce3026a04cc80b816109de33a2a73cbdd005a33d41e6896712d207240e58cb3198653a493987ed23ea41346748f932b42155c016896712d2072c0c695a529ce04d409981a1107e405c9dd847526220e44ad154e7805a330c93987ed0fb6537c65981cb075e0c0c15e95a701ae0ad4a7355a78aae06f40a0831d040631b2ad2c557075e06340d2819d06060c141c682c9009a20fc80b80d1014e568e29084d9252156861d783812b3f0c0c09a8133107e0e0c2ab81b3033a4c44015842d2b2a1b7439d84e10ca614641575595a52213a25eec1cb075e00b46a68c9b1a9e0ea4aca8d1b07860f8c3f787f30fe222143e2879717ba30c2acac1cb1a9a00b464d81c90752346c6998981130656546a78d0f07920f8c3f691f5209a350c7c9cfb10aae11b4acf86951f25567e23685392652120c0ce81b5060920762a483cf23f247d440e54f585fe16ec18147d38fa61fcca7a9430ab3b0f4c1a1559b87a65642a8ec39f0e3e00b467a83af07ba) (ReplayFast.packedGroup 6 0x3f540c1807306264502173c81901560b9c0e4833f0cfa0e2492680aa867f08543ae42e7842a20640e583af031a02ac01682d50d7e07245ca858706060c0409a8133034206740eb82e70dee28f43ae87370aba1d1490c836b29d60512173c969067e53ac792906f207a0e5407e82491faa0b9c3ae4587805a02ac1d7818d0d7e280c2c38a3d0eba1574acf8bcb0cf21b5c36789a897971c24a494a3d9e4a3cbc3108a3c972b36846618e010c420ebc5e5958d17292f2e6618e010c420ebc0c686bf14062e568bc8a0986b23152501c5b30c91085610a8389225202aa0fac13503ea0c1210ac81903960ebc0c680ab005a08545208a4519e6373470183bd073607241ab8f2528620e543f7823b0f9a522c81e952f026a04cca758983a0de03fc8ba42158ea208522c3c6bd1305085640c81cb0156072410a866f0b0d19ae3fb873e8b0f02ac016866b0afe161ca77466b875e0c040eb8303026604d405594eb27720aaca66802a842b072c05583af1032063436b86cf042a19ac38989a9143e52b427d89ee93531afc2c98309139a26ac1ab8f24842b1b3c36b86bd039200b43848983075208544e886e59496564c50f4215815620643c281cb075e063435f85930dca1e1409a82148dcb072c05583af103200b417f872d0026003c02681a70a16142437282ab037a4db426f816a9307330c19f8cb319c60ef41cf852b2379085609994eb27720aac10a802a90334e4405547b384924c423c2c1db03b20aa2396c2ff29ea07ea37bc5b70c911bae37387408dcb03e405546c3858e1b5c36794608d7f1ca4375468b8cea19ec2c945ef8b061922222c15d02ae00aa18fc389043303e4a15821900fa0a9a18bc3c90a9250dc18b81ac85231c9ca57421f809601341824219855a0a9c0a6c5e3266d02c605490828157087c3a680ab06c602c20a2d5871f2203f4080903e816317bc610821f039614ec01683b101560d3436a87350e321d5c148823d0162022462a8c85189632041cd831d0e421afa058c02d0bde087c0e586d50eae02ac1a683b10a761cd438c8291047a185c38782b518421a2c05780b1016a069c0918135028a36846e78dcb063a19643f687f30fa21dbca389408828b08f430b8c210d860e6c18e87ed0fde1fc43e6879704ae060c0e7814d028a0c7c3728ef928ca08647ec8fdd0b821104222431f84060c6c1898c851e723cdc18f46e59e0e3c143c291508d8731547028e011bce12e432c862f2aa2453433f955d0bc21354272468b843e0ec40e5853b0daa1cd430b802d01560ad42f7937d1b42315434582031f1a519481b468b8392067478a830707023154ab787b326ae5572148c617056a308467a8cc31966309c67883670112080c32c87ed0fe647d43e8876f209a0a443468ce901fe554481b8cd92aba120490645ef843e1d3405583631a9e343c055834d005a326c68d839b07860f743f691f503921c3c8268d430aae34ec361842125d6139428c81b1093d087e0558363043d0dae932809484b314e41d7836a843f0724372821f07b600b40e583af056a09646a68c832a42373404487b31f864d849ab952f206d096601681c901560ad4372821f0e6e0d3416a871f255a026c2f78259073e52c41ee87ed0fde1f34345823d2aa63f0c74687e30e1e1c643a88fe31fba307418a9507044a312a345c09b1966309caa9955c84b309646d045ef869a326c68d8c311a520ea4a5883dd0fe61dbc3a895671a96194c31085ef0d151b9601681c9035202ac1a686f718421c543ae870f0e321cb43728e6f1c06320c1cd83dd01121fb43f991f50fa21f6c3e289a88dcb1bdc01680ab03521cb411e8c21056a0d3438f83a90dca3154642894f1896252c63683dd0fda47d4a85855b08da41343298c7b0d4e12747d8842b27951b9601686f70d020ad404486e513063f8c7ee8fe11fb617142cc8451096220642f84983813655646e384ef1b7d1b96055802d03521cb404482b505aa080c3728e05172a3914145809b01ae557477c87d38ab61942372c0ab005a30840d4872d0752022438f823d056a0d343e983dd0fda1fcc8fa87d10fb61f14372809b1d1a55747f187e3042e0c5c03e8fa88fa7080c1a692bf2ad2026caae472d98420d346798cf5198632cc613839f07ba022410187ed0fe647d43e887db0f8a41343728ce90e5a33323d5d36126ae069a3c2c3170fc51bde055834d1a9e346c68783670fda47d48268d430eba34ecaac86c389f634a212cd4d518a902ae055874d04b111c625e8520867f537c66142598156072c1d7853b0daa1cd4016847104b10b968f6831c84b30b9419f823d039602ac1d7853b0daa1cd430b802d0eae0adc61082591c0a373c1cd831d06ae1fb43f78f231e421f34a2b87e284b308f40e581c901560ebc29d86d50e6a185c0168757056e1c8c0c687210d8609641cd831d0fda1fbc8fa87cd2b220af43c885051e42477451e4259831a0ebc39192250a761b5439a8e0113a209640d384b9026a04cc41f901727764c441c4958c84b327440c683af244a185c0579055033a0e5418282c903be013480b82590f9647d4ab08df9277603046f346c3847a02ac0e583af0a761b5439a861707020c040ef86c307364fa418e46c383960ebc1c0830103ae0c0c0ce8133026a02ac391818d0a7607240dd9219036e06cc1c187350972)) (q (ReplayFast.packedGroup 6 0xbc28abc5810b1a193a840c3c107c503ee008800f01f5388e1d6908084c7098c711511b8b6a103287fc5b529353ef61ce839b073e2cfa3a3c3c10e8d0bc617894849d6f1c941638eb6900306d4400846a85df3ef488d90ff044a08c4177511b9f7a08cc11482eea1ff3edc11590f69f7b3ef487f8221045a0bba87fd15704463faa7ded11b21fe089c7de54ab89562a0aa53c3ad009e014ca535149a95645048a482331f8552aea558fdd04523f52a55c22b044e45daa4fd1f92a71522e219858509814b16962827b04f2012ca9f548789ae125aa3fc55f039551d61cd839f12d551ce293953ca8e3149c6f5546589563842a2cc3af031a515e91294d3072951569058366a8a718f4a3c542d8a1a12725c2c39f170a54f2a12c3af031a162ca4b8290a81312ac69153f38b1609329f4c5270a4a38d29dfc1a70056142c09053838a32129a985cfd502fa429a96cc4f915c12a761cd839f15391dc63b88366a4f732441d48d1e9e43006498547cb8f9649ea19cc18f067206f2146c23d051932060da92d925ce121a3e5cc810f950dce1d5879d110a507c1b980af1e413c8e2d5922c9127017c44940259e4600942c9433986720e528bdd3bd2ae10d461a88c4b187e0d3c62a433986724e0a046c08d22f54ef6010801b01f54ee690c949f0a41009695b802501f54e8624c8460a7370774013801d02ce0d2a9c3c2d307294e0e08d86b78d6e0b4a9b1c1e118a94cf628592eaa65716cc36d47f78fee4132950c39f069e477c90592a0a5970ecca65525380fa494a95fc225200d1bae1e486eaa55b0f34a5547a787a21e9a3cfc79f19e5434e9b0804521a54a9615f8130a4db0464938526b80a209da926c501245549161cc839b194d484e0b0942aa41b09c415b520187320f8a8fbc39f0e61475637984bb09bd45ee7ee84411fb145e62a9818d0a7211b499480c701824eec8bc83870a4212f441f933d005545e62ab818d202e06748a6c4bd02420e34290512d8bca4a92894c23d07421e42879c63d2895434e00d813ca17b0044010813ca10703140d3507ba45a182c6a750798d621b6a82ace4329ba3902823c35d296e42f27c9c3b507293e4608e85209f1b09dc3058f398b6e191a098c3a302622e9a791c023003a03ea3a5c6fb0e953c8630b827a9e0f1ae425e82d28aff0f3c2bf4f058a124d8a757c3c30cd53a3625f86ba9cdf0afc1a793be9c471c9c16883949b9f1b1c295812d212937361ce83e28dd715143754dbf884211a26dbcba710be477a372c35d274e42f2098c1310dc9353e2bc867e825f053c0974c3198621fb2699d1f923ea206498a80d71a65352e236829b094534ce32982b099c70f54a9d4cd98bb6164a640d1f523b931ee06b93b4854749cc8fe87ef0a0253e2058c2a3016104be1e486e725964132093c127025e1daa636c5b103f930c68fc8818984f08c48bb47a7a3f247d440e83890f4d30862d686da97bb14bc85e4ba7874614b40988198947b14bc098926a94071e743f783bd07c11e9e1e787a68f3f477c67143c7878e51d2140c05505010d6e1cf8355a9760f721a8c3511aae0d6c6d0435186a20d546b246e58f3e0b8a33cc0130036024a18fc5490359095e8238fe901fa41ea10cc39b04ad085681e954720dd02ae4d691f701a100b60e58215015607240168bdd0576086436a83630dc9086610a874d01561c8c0e5818d076207241eb92250a7600b45ee831f034e04cc09a8a030daa0c4c15d942b0ab608645d3921904760e241248679147a4eec03e82f50e3212e4155912f2afe0d9c3298c27190a312c3f6839b0e420f0ca12431f876214ec36a8735057607241eb831f183b0674a644bdd8eae08525e5c39b04b52e5630684a6947b0ec4ac6873494130c0c0288300940706e490c94ea935b006400780d0935315241e781ac92d30f3ca16494f80864e6a40cc3cf27e51cb6396804705fd161e90e94308aff0f848fd89ac8627550c5048da0842b4e842c381c9042a02ac163836303960c4c0c783d1005a20642bf83d106c6206416386bf0d861c2400b89d1129e4e1c1a1809301123a4492e4819802a2734912894b01260d840448e908e8b157407c846d0cfa128a2c3c215005a0aec0e4858703951bde21384688de309240608ef48b0f02ac01680f92856546433785871c1a13ec71845878ab60ebcaac84a30942143423a9599002604cc06881a686d71af4879433f88420b9e2a99556842b08541b182150e1e02ac88c81c901561d7407c866f26560aaa10ac0ab005a072c0c683af042a0b1c1e886bf05ce290452281c90d861b92173c1cb042a02ac01682e703921b942c387250aba567c0e482c70dca0cfc1b546e5867e0b1c18983d1075e06342bfc303026a04cc0ce86790afe539233cc02b29d60924ab24587867e0e7c35e86e5058e0dae1d783d1031a1afc361433f87a207649de81b10de10b9e0e58215015600b40e482c7062627344e883af07a2063435f86c306060c0409a813329d600ac12482e68627057490942e787a20e541538c55100a08440499158842b02ac10a875d0cfa02ac10a82e7071207243ae95291032530a173c2e71c0637341de802d19e60d5ca1887f10f2e1fbc3e68f211e4a3c8c0e4839b148a290440c81cb075e06340558395047609243c8948b207a54bc0918135026653ac015906f01fa) (q (ReplayFast.packedGroup 6 0x1284351869f0d021d5c38a83630e1e193c9b685b7225e52ac8c6919124823f6c8c791572301087634a855b094611cc92793cf0d3e55e410e846a8c5344e40e5421d8b6a193c39983b10c6a218400a8053295218a2055c0570ab61dfc34e924f043a157c35290cb22f20ad40e584a1285601fc1eb86d70d9e156c251847508e6147428693cf075e2fb408986c3227202ac0d3517989421c6c884942b056944cea5694e12512388427b8e52a197156c251847508e612849e79579084a11ac400c86110021b3c36b8593002a1052400c1cb060a04d44004bed831e48941eb82b4954f0ec439a495b8a8247823bfc55f0efe072a461c475093d20e68ba8fdb228e464441c918e8eff087402b855b075e256c3538669219605748a4865311861d5c3a8855b296a31e43bf8aa70ca20fcc8bc4aa7a7d252ac839918923163f6c8a3882b08ae165c02d83c904191dfe2a094c9299a0e7c1e1877e92b717fc389869929ca4f3c1658bec9187157c46181ca92730e041bb830091870874461415da266086c1e9815d1061230e30190cb0d4e11a483291490c0611a4210848f08d606d49ec83af0ab6063ca5a8fcd06020c140d082c8917b3be49da88808ac315041e1839b027d13b62a094ba843b0874a3f42f18a820f0c09f421d8ab6063c02b83af0e2a0bc434e82b5279e493c25184a128560f5c286851d08ea087403f82b1244a44e41c483072a06069a178c3630e321c543ab834d0ab6015c3a884ed0ca619bc89988bd05e214e4994819d0ca214e412c83af0ab6063c1f9848f295e4d9c8688581060e45e416442f18ac246247ed82f108ae022462d45618ac253849df8af306ce0f0c19448bd88d655640da912f299a31e41b383c30a820ca2276c7190d4d0bc69df8aa7077e4fa49df8a9d027e1504579408d8042004c0684057a8fe1d5c02b808d0d320bc434a849928f24fa423480570d3a1a64178808f22921a54a3c94ab27aa0eb424d86530ea2157c2768fcd249513b649c947b12b5126e0eb94d484c70eb4962408d8abe072417883ad00ae126c34e86650cd2126434c86950ea2157c0db81b10eae1c3c0e584e52a6251e49ea93e904c60e44046827884c7157c0e5947927aa06c438784e50e2a06dc07a80ef031e0eb491294e71c460236131808d117a230c27688b2811b538404644938a761cd2178c55f03960bc402b849909261a542af83af283a0964a57853907e2492ca9893aea83b0bc402b869d09321a640479149283a53a4a5591891fb6460c1929180a83b015c24c869908d10bc62af81c900ae02c424d869d0932124c34c86950ea2157c0c781b703621d5c3878715011e072c2729531075e0bc4a7c853926525094164941ca9f34fa4a55808c85e344bc1788f2d1d1e08ac784547b878620aa831c5150a3a1272663c3ab198d30760eb81db267d20be0c7947a842f0324a53848680af157c0e482170abe015c31e87c3a8f2072a02bc1b1036e03d4077855b031e085c2af805727c220bc0e586a3075a4f54a888c1d0f860bfa60ec1d704d2224a417c6a3075a1c540e593d520c6544418387c3a58604cc95e933e84c707c40eb80f501de063c1d68893107e098c2c94057836203d4077855b042e1f0c2af93e129f21a9c88d8c1d0abe072c88d81b1036e03d407780f9075a20bca7d82ef00ae544417f94b5227130761d68715039653ec02b9511183a4cfc0ed889280af04d40628056a9f7075c78a81ef112553e638c87130d3e41840f7924aa9ef013c9b354dd873a066aa6ac1db04f152f62928de2a90b0e7ca22540f8b6e193a10bc7c30abe503c10b5425a1a252bca5e8486a81f11b40e581c904b214e42ad80f929aa4f8409280f504b203bca8881b1036e03e429c83af0c56473ca4b925928b2067428d8121107e075c31d82fea77f13f4568532d843e4b4a56ac4f915a9455e2e5940e91270ebc89c9511277d02361a6870f09ca53341b387f50fd615942a0853f295a31e40468e20842f157c0e480f9056a072c0db9425036203d4077855b075e4f7c3e193e1042e53a44178bed229252ac7ed918922ea460487091470b36113c4494bed8bf617fc389869f29ca07741c48bec842f0ad43ab83630e32085c353915722725374a55912f0b6e193c3949484905f4cb44179068a9df11342b854aba956316aa74c6ef081a1d942dc8304a9cf068490c9138a9c312aca6fc4f91c115376855817d1fb5535634f92830905534e29385251be9492e0e480f52495350627c8d40a99b13e42798deea9970f0c5c254c989f213cc72854c389f237daa5dc4f91cbd492e92581ca8f871f0ca9854a780aa529aa16c55b03911426284942c98f313e463c54b589f2251aa56c4f316091f0ea3f87c300f60fcc2af86a50d4607240db80f901de0ad4a3c93d52a2252b4a8694b4a95b54441d7818d0e2a418c2358307082a160489c53d5826a03140f780572a661c54a534b938a6e120a164c2c9172518ee38a83068c6b18d431d84148f871f0ca3f4b93871a0b2c5c9524b900203bc0e44801875e5444181830103ae44e23e1d4ad075e0634210807b0abe180c353846b249616d420a87c3090220040d38133204e0fcc0e481b701f2405c8329225225e3ab474793d51e5552be29c8482a95b180c2af81c901f2419412c846b10c244bc27c8c68a9370e0418354858c1e) (ReplayFast.packedGroup 6 0x201434c867f093e023c15080f9070e1c9450a92dd123124ee97a869b29c24cd47078f2d141a3ddc2d0901f05863c5c49d94251e723aca707d33529c2105c80f8ebd1c1e1194023883d12753af697a93351d7a0b0ca708a0d128a105c28e85150d123c641158e9f206a127a75ecebd25e94cd697a869d1e5a4bd434e8ebd882e147428a849f011e3c244a2822b1d794b4e026826925a6127a79cd33529f53af681a8e8e941b1ca43918f388d37538420b87290e463af47ab85b10d3653e47ac469b9d7a3d5c7aa84170e52147428a87250d361a043428f5b1e4e175c33f82a1093d1a6e97a86171d7a3d5c2d894e10e520e44393837f03ae175c2c9801703f6540c13e869b1419540e75e8f570b62540a49dc4170a3a24ea75ecf5529c2407c2e3951d1d7a544440788491e4e54848938f58aa431ca439185b704d6193aa8ec945082e40d4749822b1e1e023c831551180ce49f2a84c08f093d541e2eb9062aa07416479354fd8b621ca4391869f0c8d05b6134816ca9f700ec20054f98c8e1a4c8314eb5a6ae3ad2a02c51d0a2a501404952f5882e418a4a2d4e1128a407c62d84170e521c9c0eb84610b624bd2a74c1791e85539e6328c5d0d8e30e2a72c6e126710b0e394872505360b0a84dc05121354fae0c08f4ca667089c99952f58bfa164a80fd01f25ea10d486893eaa9c3147428784851e2a120aa6ad4d51d2a114c7af54d5888610ec74c54a988a210ec7b053f7a7ee111c21b8f5ea7ef3d4421d8f54a5eb10d4a5492f527ed52a6a5494a7086a115c8688f56a97f529c796534b8a3a143c744934b091152b630386830c4d4fdea54843527ed52a622594a7089a3a7421a92f4a94f075c2d88cd8a75f1aac9d7545d806a4a4a278c7290e4e0fcc2784625909e5174312547b88a23a62a1ed233277d509e17b86da99b31ca439383f319b15096026826925a550761f9912c9d8f05f476354118d3a3c6a9fbd0d11d254fae9f58e9308863d429f5c437089a3a529ecc44b08a23d52799c5e11e654f56394872703ae0fc42de859295df2bbc3108af0a79f130c2d286ca8ba3133c2e886eca77f17242fa53af85ba1da2105c5c9041520ae32c882a8eeb12bc06f8774a7070f042a1813ea0c30ea431090608eeb150c2938774926b11bc2444933926a24dc1a78932a70300cc9fb534b84d206d2987c269297d07b602081eca5b30f0c2a292c5a696521294ac79d0fc1492e0f0835f2205490627c8e1aa46f2bbc2558e0e895312a42578adea31f2204380936ca31b0e643109294a2f314d40d3516d857e04ba618cc3106cd455e1cf862122de0c72553c6d5154d1fa6390823d0fd2477224dc49b094144ce2ad951298eb0e7463a403d807a4e023d9c0f10f653a361688e8c849719d412550ff80660172035c22b00d5432e29d943ca06303fc818403780ce00da005c0770015418629392369f9b13f427c8dd69a0f0f246834c1d873a307272ccc59188a054c5d04e2387860efc1de8d12998f13f427c8c5c98f30ea4397419b874e066a63ac3a7198d30769d3819a97db3f6c11191469277145424f482f8782508a400c0df29f91f0e28a851d09451a562a984e08a2314449c1462980fe10ca27bc019001e0332278c5e90b25015e02b82f889375124219426389fa4b6210ec78909bd02ae118822322d9015e2af805701560874131869d075a1a5424d86690cde1a642ad84f702ba45243148651093e53a41fa873309e118a610e86990d3a13dc02b866f0cd202ac0ae91490abe098c1d6869509360fcc7e6906103e213c6a278fb109e113de2af805701560874131869d075a1a5424d86650cd21a642ad87150e1e13dc3289291093e1dfca7683f50e66164a27bc55f0156087434a87c307e6087433783630e2a157c05582630eae1a741d6869509361a643a8877f0e66513c7d8880084c71a64a98846b084a4f6434e83ad0d2a126c7e687c3294e0eb4430826304f25044711421d8eae015c2ad924f279e02ac3a8855f043a18a435186a5056612845f694e90e6620bc2788c1d127613dc4a3482f80ae02ac2ad924f0abe087431486a50566128445e87510eae1a8c5f694e90e66128c28e93cf075a0bbc0eb825f183a20bc4004bed8ab6128c28e8519279e0eb40c7871506c61c3c3bf94ed0e66200412e811303664892400d3e9299a532427e839f240e44cc2a092d929c204fa314c6290156015c2ad88010abe08745f644f189e231742758c5e89e313dc2788c74983b3ec421586348e671b5c3994bedaa6e156c92784a1117a4524a55907323123f6c8a3918d08ae0a246174801a79e0eb42fd85ff0e1a1c4c34f84a309361464a7686348eff529c207473383e216fa31ac593048e3962314c7190e1e1c541a680ab2a6e157c02b821d0eae156c92787510946128435385190a1a22f430b863929da18d431481ca8c6b4fa49e7912f296a31e408994cd29920e7c398888507864faa314c3ad05ea548a10ec55b249e4f3c1d695790c0654c4251846b084a1464239847510c2087435188010e2a529c20a95110b0218a4183421d8d4e087431c83ad21fe218420a8c1d00a64c3a10ec639075a1c5438794ed0c5a076ca1340ab80ae02ac10e86950ab6128c239924f09421a7c31a87570c9e1b5c2db871b12724424418463580ae156c0558695249e087488d84a308e6)))) (q (q (ReplayFast.packedGroup 6 0x4d72198c3a90c42149c398429b8c16353c323426f8082100a02ac055000a4fe42b641fb8dfa137a0fbc1c31db107ce1d5878f27dd02f679484cf1e750276355932525821b2a002c005017a3a3c137829a800b020c00293d503e602f4a5f950708d2027205ec0bd000907ce041800527aa17ac04e842308d102f69a58860813b4344002c09d03e641940408393013a529c79681d7013a07cc278859526da07eca538005010602f480f86891e4e517491f88430ad645641988f3b0b8a17c20f9c1f71e4e02f40fd901f000a0274a5381f71e5a1a24a2e923f108607ca0fbc1fb013a529c00280bd203e07dc7ab80350b4210043ff881707fa1c8c39284b3096a105e2af86810eb90ff604e94a7000a02f4a70810102063b04a128eb283ef00140fb8f0f04560274a5380050106538480f84c883ef02f40fd8689000a538480f945d247e210c9f883fd04663c3438a91270b8607dc78d43fda03e00140fd80bd0d12517491f884327e2538463792c70b8650420fdc00501060274a53846b013a529c00294e1203e147462d81fb2a423ddc1158f1920ca17a404092050532126a0fdc09d294e00140eb8f2d1e5e08ac2db84f11e110276a70809d03f63d8ca908f2883f702747a881fb1ec202f4002808308ca538480f851d0a2a517462d923f0456210c7889509273e3d920fdc005013a3d4401a8083017a538480f87290e4e075c2d883fd1ec6168420087ff10a207ec12782f71eca175c2c9846313c10bde342934c83f702747a883fd1ec6001401a901f0b4210043fd87b70b620fa4394872703ae1ee440280170b2617642ee81fb1ed23c447b3933305ee3cfa1fed4e129f9001604e8005294e0ff2002c09d000a0ff674a829b808e5012002d4e1000a0ff414d8e9f2a423a3a14dc075082e189475a84170aea18940eb87270e520fcc7bf85e10b2616ec7c084c30b3601d405e94e1203e1c9401d931f247e210c14d86810cfe3cbc24c8283240a3b0c78c806520610a6e80f85f10b920a6c78c462587e65384394872703ae16dca908f330b2515d61f987290e4e075c7ac8f5b0b6e17842c94417a9c2105c7ac95211e4d105e80f85c3017a1a1c2cd85f1108648fc98f807529c23ad478a95211d590ff600294e11eee5484796400584de00121c9d20505eb0a643e1429ba0ca19bc71941f79e3a130c34e8e32800b0a6c1f980bd29c2407c394872703ae3a747508e930b2e1a242f083e90b2616ec75184171cfa1a6c8938843108248fc4339293026e0ff40028e810c4a15d41c98e8b1d1e09a497382d505ea1b24748822903ed1a6e74e85c90b8a3a2c7528081240a212c8ac84c988d6316a20bc6890b2e4c7c91f88430be21724745839381024814747429b817a407c1378e9d1d26170c747829b1cfa4c7c91f8843224d0a6e32994e1284a1f0a137c04704dd07ee2e085d70bb217747b28f691e22181c35581d10ec107e60c08f4283e74fc4784416da5fa48cc94740bda9c202f43c18f6e817b02f47aa809d1ebe529c7b6859b203e05b47b88393273d05b60f98f41013a3d7ca538f6d017a3d542cd901f0e521c942f084c902da1a0433f8f2b04d20a6c7588f13287a53ea0b6c09d1ebe529c7b681f31e8213240b6901f0ad6210c7b98f55247e3db42cd84c307f907ce04e8f5f294e3db405e824f1eaa407c0f98f13010207e47b892051e5507e62cd939f1086213ca5641f3813a3d7c0b68f73017a3d540fc81f3294e3db42cd901f03f60e4e421923f29f628520fdd3bf045609bc74c41f9a94e3db42e481d10b360fa41f9901f0e52147439383930a2a143c0eb912d2136164c7ba8ed10bc21aac09b91f11ee105b604e8f5f294e3db41f98f550e521c9c39181d70b76440427885931da21704a138f131e8208a47dd40bd9eaa02747af94a71eda166ca70901f06fe1c8c1c681d7017a3ac420b8f6f29f648fc421816d1ee616ec8808a0d03f240442788c71184a1cb4789862127e23a620b6cf550b3653ec91f88430d7a07ec7a0939f1ee205b4264c23304523cac74c93891e25105e3948723281d07ee0fd8f550e46130c71a41fb9eaa166ca7d923f10861c3c7ba85c5098617c43108cd4817b3d5480f804d25ce07ec16a85bb1ee602f417a8ed10ed21aac3878f74817b02747af94a71eda01340fd85bb29c202f40b641f7984a18744a0876082db3dcc7aa84c318d10276a708919013a3ac479584170a3a145496940bd9e8208cc74c816d1e550276a7089450d36246449d8f6d082e02743c180bd1ede166c2e3901f0a3a1454a7d923f108613240fb82f51e8208a4789939f2a123dc2264c59b29f648fc4218f730e463b442648cd51c6a18842f84783aa423caa05ec24f0d36246449d8f6d0b36407c7b780bd1ee2181c34187831d6248eca7d478392321e0a05ec919017a2856758878384d23caa05ec919049e1a6c49d8f6d0b36251420b901f0a3a14541c3803b29f61ffca8487831e2608ac74c8047206a3afc05080bd032a13540de81c0813b166c80f851d0a2a16ec795952120b23dbc75894fb0ffe2144506824f295a3dc4a848f13045608a404e4a0d8b7607ec0fc80471e8208cc74c409d9d3202747a0493b882e418c48c84170d321ca42eb851d0a2a1c9433f849f05423caa48cd4e1082e1ca428e87270a2a1c940eb92f5127616c42eb8593002e) (ReplayFast.packedGroup 6 0x1438e85f5108221243db8349091a196c11f8f711dfe39dc01981eb1052100c1d0806a8013019400287230e4a3b947898f1b1e12073c2ce8687040a170c1fe80091086211440b870f1e3e01a499c86071e321a8c3ae855f096101a635587151e390196002822b04623b92005c0010b46246438c876d007a00140058eff1e36167402f820c801700042d18919000a01a402f806500161c3c78140698b46170c00089190eda0014394851d0a1e1c8c7728f131e121674019868707fa210c3d881eb10520b5412780691d5607a42e78f1880d31db40348000840b001477280330b861a1c1fe88430f6220a4127859d03d60b548678eab00d321d476340658b86001402f939d0f6e2104a03800b0e2a3c02005c59d0419000600b809b0b46246438c876d007a0d34002871d1d1e3a647458ea11d0e39cc0e885c90d0e167411283fd0ef6210c4208e95247e1ec43db885300ca39fc03d885f015e028c1058009000201a40f588291d060e848848ea5040a0824142865f05064b540b084330b12425c005804f1d25197e38e87251b62366c39c865b07be4ce43f686ad0fc508161d0800903a2081418c82bf0eee539432f47778c12181c3bb420b800a3a1c11285c907fa210c3d8885f00f621043db859d04160a0c38792d51d4a1e4c0d88e8290bf001474387290a3a143c3918e7d007207a44148e9f049e173e351885f0c91019614480650415168e38c85a301363a722d1c7191eda1db401e8f79000a3bf478b8223123200cc7c1834d0e461c942d185cf0eb924ee32a93388b9f1c8c3928c4f18ca319c54094851862040c3f78ba30f3a06fca0f8b1e8b471c643b6803d1ef23cb43518f770c0e001477e85a30d023db478b8223123200cc7c185cf039e0d3439287150e1e1d6c7bd8f7d0d563184627893d18ce52ac6188761174621349a69133049e0ad248cc71901723db448c94a88173026c437403d81723cb4795845101723cac79680051dd6167478482250b92194c38a870f0bea3cd479d884310821ec43db803d0f263b2476b937510920d2442087b710861ec479680051dd6167478482251cea1c743918e8f006612346328403105207ac11e83a900d502e634e87150e1e026c05c82a105712496002859d0b323c0205cc51d0a2a127c00287290e4a178433f8283123202e44928ea51d0e39fc74585c50b3a01941128f52924b24942ce8033046224fc420893b0f6e1234789493fa77e17d42e28f1e9277210442487b7069212342018eba924b00147728f011e0608ac24692ab280d02e60028efd1eda3c5c7be8ec10ba6019474e8223020202e248cc9191eda111c2298f5710963a7248cd3d9109621be22b947a909701d489e476d9096023c28e85150eda127a425d0630edb020444085150a3648f442584e285eb0bd483240e58082039205cc0b9270107b635585a7279e21bc2ff876d1b0a18840f6491380ea4d5247bc049252d23961ae8542919349cc8fd92ac827f12bc09f426188560982459c38906f60bfa42fc64d0b6a121225cd4cd0971213e00992ec8adb13e4673402987860c7200bc0290ada005a3ffc59b021916861ce85a08ff715048ee4783895e0f344154017802e1e0a3f4c3cf28450fce2938c7885fb495c1f9822105f91ee61e687e88d930e44364478f97da01721f9d141044a45da014c3f300511e0e27c89e48eeb0f0418e472d877e0f8a364c00504f11a6e1e08dcc8a8720bc8fd93cc8953149c1cf938287e312a491b402980521d5c1f885428a9f04f40d343f193a229141ae83670fde22148ef8a1e8053150c4e8835d13a200a447b83670fda47e41f88a4b0eba0f0c2a7855b0aa62494a118a3087e31c94a47959e805327441f88a45073a1cb4014877514960f0c364869a8eeb0fc43a68a448053065401446c986ae0d744d78999058e1b22396c9d1073a0d343968363135e0ef434dc3dd0fde1e7434d472d93a2266450f852d208d1b661db81a68d931b541d883028bdb0b1c1ea95408aeb0e7c8de43a5874a1e3c8ef454f8e46063429d921887ef48740cc43f5873e55221f9c56d002e26ec00b83f307ea15341fb849f0ca6035c2ba818d0a6a06fc2a7891313f20f042f64575802e0fcc1fa854d093e23941ce81c1036250ac4bc8575077e1e743f783dd06c224fa2bac0170ae9132615f8a3c803f152c2704017802e10d400f8095099119b62218457089a471a2fcc5550a41142621b84411fed0fde2a693e087e30fdc2fc83f307e219b47a785088cdb0fcc1f893f6899313241f983f10cd91a6e1328a1e8cdb18947f9843b1fe9189622384371ff9132622684c88b771a6c3f043cb87961dd21fbc56d07ed16861e183e08adb0fc41f98463003e005c0494543919200b44cc45098ace15a490c43f787e618944f788b307ee12bc2d089e113e622542b689e50a1213ac329866d0cde27a44fc89790a860f3439f43f78c4a27bc29783f307ee16ec2b2853d0a7e15044f493e313f11a6e42f93ee8c4b2784298856c8be71af409194688a9f1c942a792188b7720b42d0c79d0fc204ac4f2457584ca27922b6c3f507e21b642428617015e506a2a1c53d0a8615049e48913298227e2264c3f307e2114c22191c4821b4c7c224810c86570cac998449b8c16183c1564455ab120332201c05b0202115404843fd8b3a17ca07ec0a101fa)) (q (ReplayFast.packedGroup 6 0x18d2222c0171125100e00b945687fb005ca2c43c9802e44e21c7c01708890c9600b86c28643005c3454113802e044a18cc017289d0c5600b90168613005c9c742f5802e20fa179c01724c10b9600b94ea85bb005ca6742d9802e0c22161c017071d08fe00b95348467005ca19422b802e4f6a106c0170c5907f600b946083f3005c86541f7802e199a0f6c0170dfd07a600b93ba8387005c9e5416d802e4af2086c0170b2500ae00b802a8067172402f859d045a00cc086939d06a60bcc9df410d8b921674116887a80d31a849d1406586c649d201ec04703f9000601e806900ca17ac000810d0e36463c28e85152a12418a086c01703b21ca428e87270a2a16e427892af093902e608a939280830f0c17291e0807b02e40348065000200f4086859d00823cf47a8822f0b8e4b9442188410f624a6c93481c303023b3476d8e93008a01f404a40418b3a010479f85c702da08c47928e9127123d1c0f485f10d0e3d020f4c5c71086210491f929b0ff2070c76593751db105b62e3859d064a4b947dd8e9110862104765816d253607da020c59d045e15c40f481ed064a3d9c0fc8041247e4a4c7af41ed8b3a3a549728843247e425a0f4c22f0ae216740f48f6703da07e642193d70e123da20f6c2d91d9e05b40bc8edc83d301cc11782d90b3a4b94421923f2676253ca7d8ea682db045402287fc821b001428e85150a1e146c7768ef11de6171c02e816d1d0e0434775416d84660c92086c59b000a253c9c48ea91dfe1a1c086403d80d20004002816d1dd60014776803d03023a1a0b6c06903b213c405c8065000207a401e816d03da1a0416181f91eb61a1c7aa41f9845e1654020857103f24a643d88843251e4f5c2e18ea11f1205d48848ee083f316540fc85b31f0e170c91a940083f314742878723090607e47bf86871edd07e63108e1083db0764278803d02da08bc2ca856b108648fc0f68041080107b60c08e9282db165479e8e91008208c40b681f90d3a07b20fcc04102da165416181ed9e8e170c82e416d8d020b0c7a385c30d0605b47a285b31e9107a60008f25002e01a444080b903b201942f580010e5214541c387230e4a146c117936d20ca319463393c10e022e8c38d943b0d86220c61c91df18b902e605c806480d3019404d886f03d2019400080050e4a01a4633872318ca0dfc1c6875b18c2313c29381f918720c0435e94ca83d31c8c392875d00ca0004002872500d2319c3918c6506fe0e3462781e918720c0435e8c5d0a56532a0f4c06500021c940348c6707861c8c632839f0abe07a409181ed041a311c15f834f212a3c341d283df0b3217243f685f523ea211c826881f09fd083603280010e4a01a4633872318ca0e1c1c6820c83f30194000872500d2319c3918c65070e0e340fc8c47041b0d0c38086dd25b2317a0fcc0650bd6000404d872500d2319c1e1872318ca0e7c0f48123057e0d3c84a8e9107be1af43f6871b0fb61b740bb882683db1c8c000806500d2001404d8c65073e1c94633852f163e0d747768e911e1a167402f820d037e15fc5d141e980ca0004002872500d2319c3918c6506fe0e1c1c682ff187207a435e87090686311c1e481ed18c6313c1a78575231a14bc6118b1f2596316a0f6c75b18c2313c293834f0ae902f63ad81ca80d3001405e80691dd902f6002822f04523b92034c22f044a3c32032c09b00ca01a43528001000a0dfc391838d017a3a44743870d0e263a941808ea305b607e42ee93ff0c0a3a7c2d78e93098607b46c341f99d4a00147438e91070e0e34745834304424f4205ec06500d20004352870d0e2602f40fc84530a3a143c115869727f6120c62d822d04463c3416182f48457146c28a84df000a0e341bf8301045608b461c8c5f05b63e2c2678f668457146c28a84df04563d3470a8f3e845706047a484c709863b2c79e820b80a64a0a0fcc00503023bb205ec00500ba1a9438680bd0b5e1a5c30285dd29aa07e411682231e1907e61c683870bba0d0c28d851509be1c946338c5f188e1b9c9f540bd817a08b47a040bd8e2600141c6837f0602082c7b994ef1ea901a6032809b0e461c9c0008069184202f42d78f3503f23a3c79384c3089a35ba105c7231e92082ca7340bd8e1a01a41c3838d017a07641a181d91e4a55f449940bd802e1c9c394870d0e4601a461085150a3633642c984df0bba07e405e957d1879082e79e844d1d21082639487230b56191a102c3570afd07e60028f251dd60b6c79a41e9800a07a47768f0105ba3b120f4c88905b60b7c765406b8b561a7c3244069800a0dfc1c6871306010196000806503f23a72032c00100ca3d0c94b804502fe3b4a032c00129d23b7a01ed38905e9002e04a8009808a069a000c5a300021c54492400180021db438c803d1232168c032800b00120d34002871d00d24efc42188410f621edc24683c50e1e3c0c73d803303d620a415f91290fba05dc19040698b461db438c803d12320004032800900d2210c9df406983d201ac2d1876d0e3200f448c8001001217240e887b100d24ce20f4c76d1232168c0008065127901ae3b68719007a24642d1800100ca002c0048315063217241a6871d0e461c9435586e10bea38b442087150f6e39e47c38de1091a0a141cf92a307bd01a63b68719007a24642d1800100ca00243928c670b92) (q (ReplayFast.packedGroup 6 0xef40ba89af13690d5605e86ff0ea604c41b1875b06a91bfe1a68027017a1bfc3a0c3c107860ef44948a5113d226ca37fc67714490d56297834d03b6075c1aa8a4d136a1bfc1de896d10be30741d686172a4d0d561a683c306aa168433b83ad0fde2214510882512c101e60eb858700f10bfe1d682fe8dff515441245f383ba075c9bd436b8c420ef442f40418fde1e743688a24804f1d4c0988027069a25041d6836b0be628cc4b5854506ae26cc46a86dd008117ce1b58131004e0d3405e81d70b0f14bca6594850d7a1fbc3fc830486d704c4013834d12820eb405e8a5112da0daca0f87a5111e1d6c4128a4c80f314bc526915700f20bfe0ee81d7060217cc17f4079875a25b2013c131017a16240ec859103ba01e436e870706c625041bb83ad0682009c52886ff12d90dae05b88ce804f009c00e8167026225041d680bd03ae0dac519854512d6075c05e813106d60f0c4a083ad06ee076400a81db0046161c0669039286206c43f6901923ea1d0432982890562261a2c3c0b711950dae1e1839d0a5e0daa03cc131004e007446a816b017a076400a81d70b0e0eb43fe89b3146629444a986e7029e435486d8223012601e23fec13106aa1ff451b435587860d523fec9b512ae053c3fe87950112233a3fec12b1451161e0988027003a23540b580bd11ce005400e80930b0e1ff44d98953223a232a3fec3c3073a14bc1f087ed23ea41344ae87a3115d161e52889b512da233c1de858728ed0d561ce81dd03ae14bc1aa94c70ff9239e09888d5017a28cc4d389650a5e0ef43d188c086d70d541b587fc91ab07641b18909068d1bfe29786ff119d228e24b8421000102f605e88eb11e502f605e88a30b1a160400a8023026225041d68649019a510447348a3914623ac479813111aa27ce0448719002a007404981d903ba075c742912f05760ae40e094a11d3a3a1c1128e8a91d713e447549ef869e1cbe1cf94810e5d0dbe4cc836f1b9d25160c789448cef0e7433b48b989f222e24f4c3d303b207740b08ee293cb150439f49e18e4208f432c950a93a306dc9a7499d923213024c9c3af22f1262e2938b84928b1c941ed92248eef411426990208d8702dc36146d98a761b62186c945061a1ddc86e430d86360c348a04945a2fe0c3487149338e7e1a142b24925a2063f5411191409213076400e802703ba059cace816a91f70d3c1b348dda90a23663f785f58f3a22142fa457f832a0702264c1a9038104c6098899102621d64264857f037e1d4c51288eb0fba28a22bfc4c906ba0e640988759144a246c45c81d903b61d4c9e68a290fda23242bf897d13a2269236dc70f0695132609889c082eb0f041e1892c82631d642c081d9002a009c2c881dd0db604f44928909038213240ba83d30ea626bc46e852b026223644c9899d0da215143cd87fd23ea0d349ad91e08263005400e86c70262228c04989e111a923762778a3282eb1d644928909038213240ba88dd073e1b1c46c898b0da2251450148dd8eb224240e084c9133624cc47d89b30746280c368417591ba266c47d81751365237646e946911b123764f2946911b927961ae898d857e373a264c98d11be275427789c7135e26844a284c8935f07640ee83d302c21c041a54909924a0054013813d0b0216443ac86db003a06fc48489af13aa22c43638093126e27860448fa4935f26bc49488cb13c21d4c52849e18a920f041ae839903b2076c900857f10ea1fb44d9898713a30f4469949af935e1d4c49689bb878626624d7c3c11333253c8ef4909837e1d6448449258eb2266409681bf12132634484899b078214ac3a9899d0a9252143f68b850b262492098cba70f3a1fbc1d1835d02620dbc1ee4999825604b446c498f92520f5c4c3497987461b924a7c88f0ee648024a2c35306ae26324a0c015004e07740eb9562927f063439183b7244924f63f6850125f11d1e3a383669267266c1ae89d4924b263c36389fc8f0b0ddc1a0466d87a20ac20bac34f254905c65778a9282df05bc7d690e702f642220b7c16f1f4205d485a416f82e205bc7f44625805a2b8a284c66d0c4a14247f940cf855a1e1417240198032003c06749198aa610843284893a7da06b2444c71f0a561f1a43ac3c10e9220023c9c79d0da11dee3f692008acf1e4c2b387591ba1159e6e08da3037e1dec2b3842109f636b22b3c77b0ace21d43a98dd290eb2f7c56689b11192344443a887a8ef71dec6e4487b85ce12840a086532a3521d606b90c10dba139426f92ef023a0c22437c4bd02b2138a42fc39f22de0f8a429c53b0c8a51ba423c4210d2920fe1e19200904f090c05f80f126211ff61ce83f70b411fe609192948f271e4c6e547dd87861f6e1cc852f0dc91e4e27c8dc08ef713bc6e04677a74e0992188c6770ce20432186c311061a45423bbd0e3061e435a3b6c29f05711ce694892ea887b10f425892a924f91c762c18363058e16142bc81fc8dff52dc9ca46c382520d74a5b81968b53175c990426f8b521314137468b8c1617840864667873e420232fc5490b2518d63cd88830be9173e2978c1d0b9e07ca316c407018e12122fad41f27de173e05785a38c2e51022c9c3cf23f247d440c873f01ae15d632994428ae3482c1fa450f871a1c8c1bf800505fe1b6a25bc04f205e10542dc8734802f005c25b44f1802e) (ReplayFast.packedGroup 6 0xa74457944902a623020e3c751007d010601f875111722944012803f117227541e182b328ea25ac0ec81db063a1fb402088d5125234cc10283d113650106012803f117227541e182b312d60c743f691f503b2076c2a0873f0ca6010469982b101f224a2020c025007e22e44ea83c3056625ac18e87ed23ea150439f865305060f4414e898f1366054c507904f146500fe45c803f1eba010401294d70575010601283d90e4a00fc2af8041038d0ee61cf8527095e0bfe31091fe807f009445c85890b0216440ee803f0eba4f7c462802d0e4a0f6416c82ff038e535c1dc42ff807e22e43ae8725004a0f64020c041057500fe45c82ff13aa1b9446a8929031a0aec45c82ff0ea629444ea88cb0262009400a801d07fa024c04483610b1a0d9c81687ed007e26ca17fc8b90ea60bfc50a817505760f942958a2911720f942958501073e0f8c3f691f5142a009439f865309ce0f4414e85f3288608144d145f3a8862452273c1d903b634cc48d43fd89ce255a17fc2bb11621d4c4ec8131004a00540ed801d0046139c17f8093011216341fe876d053a510c4de458d83b23a2c4b88221044a3a4438c8e9c85ff22c446f89f305fd139e01288b909ce1db414e94431285139e0ec81db12a624dca428a151415009601282b887cb009c42f85f3170901060c683b3244900963a882b5117200944ec898914a249cc3f7879d110a01043138a10804b0ad401283e50c4e26f21f2c9bd0c7a237c49b88b913aa22c4a3f89cd288202bc04483e501ae1a74a21402591720ad43fc80250b1a261c4a9884d1482150444f80bd038e0e7429483e3141e1fb43f7863d23ea1e7439f94dd0ca602bc273489f8c4e283a426ca151252037c1b08c308b1b22e415a87f9004a163450a80270c4e21322f9c6bd0c2e27e40ce85f30261213648a88c912f51636a4287ef110a1e7445c82b50b1a010605e87e1224a048c35e85f30081163615a87f90b1a189e065863d13f11636a4287ef110a1fb48fa839f056a1a0412781cd12f628144a188a10a4e256ca39858d1309009615a8681049e22e40e688cb113e22b493987ed0fde47d44428025118a1504293895b28e61cfc2c6c85f0b96167c355865b0ec221343134025915a232c93987ed23ea47e42c685890b02164450a854d004a229c4d493150296194c4608a1781d250ea50ac1bf004d235637281bf1481139e2c09329090e44dc29c84e711aa0102506c54d2859282e3f68d331205280e257906093f3076c0eb83b304fd27ae293885e91730b8c3ac88b9118927a60ec81d71249274e1cf820493832b645658945157d08769b6821c867714dc39a406386760cd41ca400d821e018c00649b1859a4d0a4d7c5bd213526ae2858421276221f442c84e0934b0acc9114493876e124a4cdc013001e05aa4cad31b026d0c9e1978327024126461d494550e6124f61e0831d127a455a4c2c5410cd70f0c1b0866a93030e3ca1548e788424da2192c3630649144e28988e68a1f1c9c287462d8a7218b2472c39911c925f61a9916c82bb023c0ae486f8d263c8a364c55710dd02e602580b88bdb0d8c2f642c387060b0a2b3c56716bd00f62d8803c86ff0dfc36449738c6642424b8c0051d0d259e0028eea840f074410349618e42542a0fec3d103f90c961e883248227154c089495d877e4df23bfd11b0efd05762f1815c89e30c6427842c987160b224a2c3991cdd0e4614c8d4a85e71624179423f86c608fa161c391058525060d482f8927f0b3c35d4909895612bc63148eb876e09b432280cb25964404a2d4825848643ca3fec1d927351d0605780cb283602f237fc7231f250b8e3ac87230ffa0ed417193df24490eee2a090c685c71d640e5882507ae0f4c0db83bb0eae23ac17187590dfe1d044b942e38eae1d644d588eb148e00b44ca89cd073226041a783dd0fda47d48268a2d0ffa0ed42c685890cfe0b8c286944891e70e6409f48eb8ffa0ed44a2882491cf146424784de8ffb1d5c3fe48d580ae00b2415c7130e691ff600a80230ffa033449f875927221d640e4801500461ff4068846d019a24fc0c681a503461c8c2c68589128a06ec0db867f01d21482412c75903911ff63ac81cb0ffa0ad43ac9391127d1ff600a801d01261d640e581c9127e06dc0a2473988421ce23fcc3c3077e2622336c1d903b619b2171c58d0b120a0c33f858103b616440eb8759139a28ec4d58a47005a1964390899507320afc1a783e30fda1fbc3f991f52a161f5c3c6876f2ac208f451689670ff21a3430b873504fe1af405782e302fa042a3fcc4ad13d603b450246ff927e0eec2c68589050619fc412882b0ffa29342a087f90ab606dc37f47f9927e0f4c3fc89b09057274c4ec84af1055209629289c114421ff629d83bf095e1ff4280852514521fec863889d0c2e1dcc55383e3073226423fec4af077e20ac27c8a288e830f4c1eb8985130226244b888ad0e82150425787f98aca20cc3b991e48e8314944be46ffa49e12bc50546e5804e29022c3c12906be1e5203cc6c50d8215da020c0bd073a01042948079144a266c2758a330e821b9203cc07909f226421aad495292501e66db852912f20f041de891b134a13cc4d78a168083009c05e8a41132a36dc50d4027804e02f403c8741073a01041f14079817a0d54013813103ae1d6c3a9858700f2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x7369ba8347061a0f1a072c4cf01c903f60c08fc281cb4dd402284e5263a0aac693405987ca0fac3898719079617f42ec85dd0bae15e42e0809b00b2160407e844501ca45747e290f7099e139a072c35903023ecc7e882db099e1aac2d380e50dda3f1c439805310ce12a436540fd8bae17742fe83cb0e320f9404d80590b0200042fd8579261e0feca7181cd05d60bec12f83c705720d641418f0b20720e5414e906d01fa3f122c0d15b03023f3a02cc5fd01360f9438983cb0b821604110822700b20c3c1e381cd00da0e3c7df41cd8e3217ec2c185790b0a0fec17581cd057101661e58581044e08842fe809b0bb2175c7e090131df60164342900a8b0317f404d83e500021c4c38c83cb0bf617642eb85790b82160498783fb29c60bac17d825f0b123d2c8e08ff120960e5415c8283053a03f483f458987ca17042bc85d70bb217f41e587190e26026c2c083fb1df616248dd91bf0d0a46ca2c4c3e500da4c9440688231012219c26782d503a21c642fe85d70b821aac9e786e90b1243448d0458987ca0fac2fe87190b82195499c859f21a2467a2c0c5811fe2088c890458180da0fac99284cf1012203491f882309e23edc88f932f08264452278c1d104463fb47f786ab0b4e24ec37444e78d560cf40e785a71012203499c8823260d12a626193671f8d11167e9818122bd0fee0288c6c87cb176c2ee83cb0e320fec1f2844509ce455411690fb0952175c8b38efb22ca1a148b1444589ce176c2ee83cb0e320fec1f284a90bae11141138223222e3bec8d386852349139e2ed85dd07961c641fd83e50952175c8018fe71f9208847dc8efb20021a147fe43e587ca3f62254c3fb0e261c641e585fd0bb217742ed84a922aa3f248b4916b214208b49d790fb21a24582254c5db07961c641fd84a9044e05fc7cf44a99fce05f48594445a352089c80143fd8702489a1fdc5fd01350f968b9822722890f663fa87eb0fda47d41e185410a4e24cc4f543cb8bfa175c2ed83cb174644dc62d43cb8bfa0f646308c4f0bf60f2c63283e509510f662fe85d70bb60f2462d43cb8eb20f2c2fe874d18ce0f0c2fd85eb18c215041ec8c23063a1fd43f58c5b0a6e0f9434885650c2e14a441583b7163d0f964848a8087b317f4389826d18b50f2e2fe874d18ce0f0c38988630ee60c7462d826d18450f1e2fe85fb0bb2175c6d683c71b62524c5ec91190e9a1d4c6848daf1b560f2c56243c78bf617f46d68d9b0bae176c39b871307b236ac3ae8da704da32b41cd83c70a4a36a21e3c54107860f1a1eccda70793153489a43c7827e2b121c7c4cf26e64c921a1d0e5099e43a2094c343025204b45b64343969e04ac6b743258c162e5216fc2df241d0c86355878686371aec28585190912218200ac01513010c6600a868a862300541884315802a1c7200bc015002d0c2600a8cd885eb005427842e5802a1112171c0152771094600a83c8847f0054a0e4233802a0e3a106c015064907f600a83208227005408941f9802a0c620fbc015062907b600a830883d3005417a41dd802a0b920edc015047d076600a823283af005410641cd802a07f20e3c01503f1070e00a81f6826300540f6410d802a07a2015c0150385009e00a86ae80470054086401d80560056098802703ae07640118015003a024c38c912e8263076c0ec81dd02620d0c0e381cc8263008c0ec802703ae0bf43898939026207342fb81c683b7008c0ec802703ae1c3417e41cd802a00740138023012627a20e3c02706c20d644d041c582e605fc86e417582e605f47d441518df2524a079c3cd1131009e0a88027126e28540794027804e054617188aa804f009c4a98903126e008c0ed81d701e6054449883b304f209dc4a186170e8105461e0839f07c61fb44a1865f12ae251c29591570ea22542079d4b51295009e49b8027038902f63b9948480834a2c8fd91e4807f14bc8234025847a52ca011c1d903b6009401f82b30082071c33780f300462434458895f13b202f4236817501ae0a7440c90c11a661eb436e879b113651dc46f8151138e41343fe89a082eb03cc486866d289226840a989c6817b26f4011c1c7004a00fc33780f302ea0f64020839f05660f8c3f687ef23f21e7401180bd125a25b4a3b88ff02a228dc2a383c7035e26d406b866c82a300fc23680250cde0ff414e944880470e7c33780f302ea0f8c3f681d9002a076c01180d1122a284469983d11346061c8fa91f90cde03cc0ba839f0e3e1a04141858103b200540e68819135250dc98a831701b6036418d81510b961b843f186090cc221543af88a10ec64ce44fe8415016a0fec81d40f383b2076c1eb80f2817b0104a4287ef0f3a1fb48fa83d9007e009433782b311725464128890528ee02f41f2829d07fa247c96c904d0dba1ff448543fd8a72063423685890b0200542c881dd2aee000416c81a326ce49621f2c46d288619b4a2489211216247c373895a84a300fc2368041290a1fb48fa91f907860f64012866f056607640ed85491a6606b4a1b865f07a20a74a2483e502a609444b243e589a6269a128d4850fda47d4a1b83c30a9247e40d68819030e1fd43f587f30f8a0e7c38f896902a60c5c18d8a2d12921f8c293856513d60944080823487b300fc012866f038e01040ec81db119e52143f688b52a3211b44538d3307a2) (ReplayFast.packedGroup 6 0x7e2304c4af117517de11e80f28be7014c86491cf092517760c289cf06c225322e0d02f0925169e06b89188b4b12f40ac8133274916460c281ca8ae70614503852513fd141e15d87a6896f0edc29d84b70db2014ca1f84150b6a124a254c3d306c641a2241c02d118d0b7e3a68a48830b06144e1818505be13ec4dc43cb89e2134ca1b41858eb6141c0c2848305be0f2c48e448385be120c1e0875303821d642b98a53095214ac51545738cbe1fb41b3948506c225520c2c18505be120e4ef84fb13fd061616f858d090606fc2b982df07de0fb447189e70ea61d640c289f713ea4ae42a286350a5e1f522b9c4f511e225fc3ac839d077e28d41f185cf0fde05fc94a448385be000424181b108da063c298854d05be000429084bd090607a42c685730b4a0f242c884e527fa51022d2c46d031e14c42a682df0002148425e848303d212ec2c6842b0932164492d937f2756014c0118973056e05d480e8f99020642aa2c8c3e9009e010c064804b056e05d48544483831e11b4298854d0a421634a218651085613649b8867f0af6182ca2094f7090516362368531031e1534a1580f92886194433d862909b2160600085208ae71d4c4688573115206fc452839d07860f8c3f7879d0da222ea2b9c8b70cbe1fb43ac94851199141e16f850713e10f962a4859307c9141e27d8a22879713ec48842df87960b7c2838759125606fc47e45078eb20b7c283839d0ea6294c1e183e30fde1e743688a2685bf0b7c2b9850711ba141c4ff94850f261fba2b9c2df0ea6141c1e5892f145636dc4cf86d109de1e7451c87ef07ea0d9c4db834d05830b1c16042df8ea60f2c2c085730b1a164448082df0eb623e216fc8e9099a0b7c28383c30796234c2a58919036203bc07a899922ae532c42f84e111b6235c35e8617097a085c00e45918a0e0f2c2c8458d8ea6141c1e5858d0b2306fc49783c30eb6249c8ab885f120e185ca3c89168b1b13bc47845898fde52122c1c4210d2a531417384bb097a1a649d081f9081207a22c0c3cb0a5e14ac2b9c8ed037e2472283c7530796243c4ed875913ae06fc47085070a8a26fc4e484210796243c48c83c9036203e432984e512ea18d436e83cd2ad9141e1e5890f037e238429781850e3e0fbc1f687d50c6a26fa1e5c759079513c60c383ef07da141c3d781ac87970f2c2788a3509de289a278c3cb0ea6294c273c549079e0b6e16d80d7035e43043d686dd11361e6421084c3a6b255da1e5c7530796152428084c31202276c1e08a2b0cee0d844ac44c393b60f04254875b149d12a68ab885f12de185ca3c8a1287971d4c1e543e58fda52121e5c3cb07820e7c254874907c912a60c384c307da0fbc44484a889870f041cf95148797276c0c383ef07da0f2c1e788950f5250dc0d694230dba0504a2389c8895305e41cf93cd0fda28ac2c989fe888b0e7c9e643e5935206b41e089da879722244e143c78df24baa1c7c4d325b10b7e21088f085b7108443d4289a90a270a137c4d503ed099e0ce926b0279097e0ee81bc841f00b458441df84860de41668279134a013400e41cda8ca390a09bc7310a5638da07ec3ed07de1f1a075c62f0045027603d887e8133012422f928280b3266c94b404789a6133c872403d8c4a35c201bc09900b20f941f587130e320f2c2fe85d90bba175c2bc85c1013a00f407e915d238646fc03684cf264a2024406923f104600dc88f826f09e23bdc8d1403780da4c94405885725e217ac9879049006e05f47f7403783be01b40e88083008e4c3411c931d23761f0483e860723f20a2401b80a101d626a433140fd87961c643898059013202740bf803d8bb2177485b90a3217e0884113830f21323e941e3803d0ef2099c8ed409d80b20f9438c83cb0bfa17642ee85790b8203f404e8ef7026e427c7cd822321a2423209bc137214a089c7d34137826e01b426786ab061e097a04ec0fd00b20f9438c83cb0bfa17642ee809b013a427c09bc1811f2d02760368137098602741af90b91f364c9498d932e826f3e7411390b0813b01b409b82271f4e02747ce4137a17242c404ec5a5013903f60bf83e501fa01b42e084c707d61c4c38c83cb0bfa17ec2ec85d70af204dc77b81cd099e1aac9928809101a05f440f882309fe13c4374855f1f6e1cdc37781b504da1d720e6c5790bb217f438c8ef702fa3fc209bc09b00da05f47f88fe5132a4c9207ec7190bfa17642ee817f22be1aac07e91530ed20b7c16a90f702fa00f47e240fd8bba05cc86c817d11ee3f1204cc0590e32177404c914102fe427204cc0590e320f2c2fe85d9013242bc8bf8221044e05cc8898fe321c6011c94b409987ca016438987190bfa17642ee85d70b82073403690a722fa4c9407e8809061a4c2c91f8071026e02640249170839b0f9438985d70b820c3c07ec06d099e4c94406881110461efc2e88573041e1aac32c919a81cb05fc7cc405987ca1c4c38c83cb0bfa17642ee85c100b203f403681cd01ca089c18783c7068e4dd41c78fe084bf21e499240e5839a0f9407e80590e261c641e585fd01ca3f548be8223067a440c404923f265e43448b840e5839a03f402c83e50e320f2c2fe85d90bba175c2ed9375068e0f1c10180e4839b03f402c8719079617648bf85fd0bb2177411381cd1fc503f602c87190bfa17642ee914101fa)) (q (ReplayFast.packedGroup 6 0x14c44e2846d0bea22543c5885d0e760c8405780c9283e506c3d286170c3e186444791250d7a37bc0958db71ac60b24085868906e30eb42a8818f06e2148409c8303060e1c6413490ac86e30ae41bf410b81fa0dbc355810b0d1e02242e291f3280d0dbe045949886433794a20861727de22341f394351bdd07ae1d4948c820f041c40c41d5810a1d6c04281d503d637946fd836f17d61d4c6ff865f11060c821b7c6170c4251e466043218a9a37bc29591df0e62358c1d482591982032c9659479104e496c12891cf01ee109432841eb9bf62fac0708d190ce61d4c6ff41d5837e021604280e11cc637e40168d8b06ba0dbc7264085a992072c0e494cd03d60c840ea8084840f0acc41241d5aa3213e4717408581c20dc42ad8751040e0ee43f687ef0fe61f34442878d0e3a03f429c852723ee185c99480af0c461874a3991f5073e1c7c1df823d04aa073c1f985410e7e1cf427c86530cba1aac0ea924f0fce06240c580d710460a2c08280850dd90ee693994851a91081e070824f095634c471f8e0b077e49cc2a089eb0fda185c8fa873f0c06194c0924085810a081a1b8c75106e2514c2d3437181fa149c6988e3f14020efc9398541299627ac3f6859f23ea1cfc39e865d0cb60bdc355923086431d441cf852705e20fca0f5c0e107465324a6681c90bba03842938561016a39a471d8745064102d629391570cc20ee4198862106e20d841ae888b0f9e1dbc5e582190d2202d42ce81eb0b8613f4436432181c2149c2b083210a4e455c1dc83bf077a194c3578d488df70d841ae8c3c8bbb5334a6481cb03921bec3a0839f0a4e17723a0d4d70e8a335a374c36118fd177637485dd07e51bee37d871d89f234e237dc3bf13d6185c27c8ce128f238ba374c2f11cd11b961df8d488d5f524c37d8d0c8cdb535c3ae462788ea4d1a2f9d4f1205a05aa2d3c4f919c11646a3b8cd685af12bc71d41d581fa47d41e6823d0fc61cfc39e825503aa1ab432e82d7292116261ab94a289070b1c8954433811207847da43f389f2394a1d1c4f9095e393a190c4f91c9d0c5e60c8d470ce6399a0efc1d703bd0b168fa922b2885038641d8aff0eb20382088c3c323de4772070c0e114ea20ec57f8483160620ec57f8ad702221d4c582411182221622143c39f0a4e0bc2088c79d0221049e43b8830822350d457a40e192822bfc3a9832102222c0c070885315d5038658283a3155a03845809323113a1dcc1e78a5f1b9a2b5a088c0e116022c141d18aad264622743b9927315ad03861f98321160a0e8c5568549079e1c840c388bf15ae5214a1c839f0fda1fbc8fc91f51352206439e873f01c2172c143865b062e1e4408886ad024e297ca298aea824f03f489293ef024e167c1624321960a0e8c5568a97047a2b5c1cd83cf030e1c8418e87ed0fc60c5c8fc89a9103215248fa873f0e7a172c356865b26462c0406b865306420fce3ab8b02864303f418e87ef110a22fc575944315fe0fcc4f583210c4651aa18bc3cf0e42061c8fc91f5062e1f8a1d1cb050b220e8c58189410eb22bfa1ecc433003613021d1c3cf157a2b5c1cc83e30fda0a0c45f83a315fe197c57543a381fa15241e7839907c61fb48fa873f0e7a172c4c589eb07b21b043628836824f03f41d183e30fde1e742978b8510be507c3f086070142049c03c4591960a250457f85a70a922b5ca42839f040a1fb456483d1058e164440e45dd87b252122d3c759160516461b18ac900822b5a2b9c0cb2881120e0df8a5e87df0ddc40e40fd81fa06542c843ed873a55221f4c5af06210db637e86f300450b7e3208734814f029c00e42898fda06168fa84c281fb03f40c282891486287416f8997030a03f424142df8a5604b41f4428981fa061450e84ef145e13ec4f682890be6248c3a68a49139e15242ee85a70e8d0a260c280fd05be061407e8289145e17cc49185470ae60db2144c57301fa06142f98923030e28741f783ed0e9a29243908549079e1f2444d94370dba0a240c280fd09ca108427d89ec8be7061407e88f5139e231c50e84ef145e17cc521853b0e4613ec4f68a070c13155c0c6846d1232148431684bd03d117ce0c280fd143a00b44cb856386ba0dba278c5451d5d132e2ab810d03790fae4a791f68797035c173435586aa4dc21b6c721079503f607e84f911d90a260a084f081fb061414485f30d5e19b40e484f901fa15cc3ab856309fa278c31383eb08422464429918301f20ada07ec4f90996150439083c30eae288c304813f0aca0db407e4507863a141c3f646e184ba5122261c4210e7e1cf432986dd09851abe27c88ba8be717cc27c8a2a8be70a243a6866c81fb03f441645c1876e17cc9cb85c10db11a2e06080c7003916b62d685ab092519b627c8a268cc714e423689190c5a55dc03b801d0622028c9bf46618c422642144c66109f2247427c88bb051213e451584f9138613e42798a19051213e4331875114460e7c29386f92926194c8ff83b90c2e258ca3c89fe8cc713e451586090ea2288a222d1e902f21112330c1a9030a0722265c4f913850fa61f483ef0d8e477c40d84ca87970fbc1f6818720be0f2a144c2890c4f13cc31343cb879e0f2a313c4f914310a2627e84f90c4e149c2a0856510661dcc14446278c12278c511860313fe11b42a984212aee18968ea8461080a) (q (ReplayFast.packedGroup 6 0x1d5c03c411b8f660072085c0c5003903f60f281e701f9037e070811b021637e40168d8b19d20e8406f86c31715037e0858df901c2046c0168d8b06ba0d9c3f887970fda33a473080790716399409381c901be11b42568e1f0c5a14ec0c6802d1b161c8c2ad85211c9a04b40b58d43285603e4378811d0ca20054acc416b8fa200b46c583a1047a1964012896101ae04046e3818307a65272093cdf901c201e40e4802d1b160e8429d818d06ba0d9c3f9876f0fda1c8c2ad8e3908da049c6a1942b01f221dc24986170d1a194c92741278ab614ec0c687d10e4608f432c80250d1a258406b86171b8e124c1e981268217072c0e480e10746046ca66838b021633ac73485610a4a393a085c0e100f2046ca66838b021605ac29d818d0e46156ca15846d01f221dc249861707e615041e1885b0ca6128a0b5c5a703aa0c743f691f509f2394c3fd8d388217335c1cd810b0a4a38ba08dc1cb039205ac6fc80e1005a01e41f388eb1cc2037c16b811a82d701e41f388eb01c20724a66853b031a164c0b582d7876a0f5c0c6824302861c8c41380f92856005403180c5056212dc36c81fd00a216b436986410b7d05ae16b811b831a090c1eb86ff01f250ac08d816b0fbe1acc03e8493054e09c41b286fb04ad164e1eb8243076a1c8c55382910c8218c401183d7048603e4a1581fd182a17ca2c8c6410c62008a1f3c07907ce214c71c43e787160f9c070807905ae164c0ea80790b22214c698459180f2168c42985908bbb108c01145a380f214ec553861707760fca1f3c3e700f116466bd85912401164e4298e3a8b231fb427c91f50ff6394a1f3c8531bc90e2e3a6807885af214c16b43238646225a1b8c57d25090c5e29086b9098108de8fd948483ab0f0c37241af8cba196c1b8934c82170b5c1788e3e81fb1abc38f40df895e38e203cc0791bfa021407e80df1832042c73585490b261fb41b3836118f9042e3a9808481bf01e46fe808501be03f43a281bf1cd62e3c1e181ae81bf037c03c8d4701c2075460c810b01fa070411b8e6b0a9221d4a29839b19d908de042875501bf01e407081d5010a0c5c06f41d5821601e46a38085077e06fc5c781af873a0f8c3f7879d0da23942085c0791bf903f603c8e3c81bf1d4c7354079810a075403c80fd01be1d4c0d7810b063a1fb411b875b1cd2197c60b423782160c743f691570a56394c32f8c0a835f33bca4283e70fd9037e04280fd00f2037c0ea80e10e8a08dc0df838b0fda1fbc8fa879d28ee54645c883c3171a455c92681ae871752145c894670eb639a21bec52b23ed08de67781bf11ba2ce207ec1d500f2021406f87531c7e03f43ad83c3073e03841f187f30f8a1fb48fa91f906fa193471d8cd71806188449e8819262a50dc0a080d70ca61b7491482bb18d608040448361046e1a1c8c5437d873e36d41028c0286e732c41028bb881fb03843a981bf16f616443ce837c80f3038404281d501be01e43a980fd038206bc32980fd285605041b985f506fb1fbc1b394850dd10dce1cf8b9116460f0c044836106ce3abc3f885010f2e2e140c184c717050a8e1b987ee83c71b2c435871c835f03e4a2141438e4e49da07ec1bf02160e7c1f187ed0fde47e48fa888528f203f430b865323ee1404295873f1ca503f60df94792886185c06b91f70a0214ac0d78c0a80f3075407e808501be1d4c070875b0286042c1cf8b7b00f20f8c2978e3f180625e41c5837d0fde08146bd912b06c636d20a1c10b031a01e2085c3c30782306a03cc243073e0f8c3f687ef0fe647e48fa88850f8a280471d8e3f18064c5410288191352194c32b86551b6a035c06c80db02860f440ed82b11af631ac100835d011208dc11a868303c64a7c3a3807881fb021406f81d5037e535c5bd8e3f0c3a521206fc0850eb603f42ee81d5010a042c34780df1a8a32648ab852b1a71037e34780e124e6037c3a987ed05460f9a06fc0e124e61fb43e891f908da15343478ceb182e08f406f8801051e1404329885f282a168a151d1570c4214ac1518c0a821703f407080850216351464c94670c45042e07e81d50bba02143a9810b037e0efc1cf8b39171a2e448ab83b98a02044207ec0850eb603f21b8c8510e8103f604285dd03aa0e7c07e83710d1e2f241f187ed0cbe1d4c6a44371837e2d2c2fa87ef0ea60ee207ec0fd0bba075407081c124e61fbc442839f28f2185c8fb85010a5621d460540fd83aa177404280fd0217236493940fd810a17740ea80e10ea60efc236854d0a620e7c0df927311de2e345c887ed0fde1fcc088865923ea22143c6876f0a021ceca9e91f70d7a167c30b8619288202bc064810b0d122e0c4cc8b530592131c1b8400d81fa003203cc0fd00f11d1e07e876a8e8303f43f2471f81fa20822bbc0fd0aed1c7607e87e68ddb03f43b046af81fa1d9a348c245046517760ea85dd01090a8e1cf80df05451a3e1e083bf1791188e0df8b4a8bbb177469892730c3b1fbc3ce86d11c5d177607085dd0ea634c471f88c9180517760df8b7a87cf2ee432f8cee864351048e7925a83ab02143ad81d5038237ec070808503aa2d9c1f38551031e3794298858d01f250aca218651084a519c6608321015e0324061941b003a185c08e8eb908fe101439381fc87cf03845b38dfb0ea637fca338cc11a3219641e685511bca) (ReplayFast.packedGroup 6 0x137c9ac850b034e06c4142813523aa164c16982e482430b449a1403782c6056c00e4009801210c40048121006e0a2413042c18dfa1cca144c4b708ce0f0c2a0826305120f0c16044678a762a9c7d886410c62098c2c8836d0bfa109c23384e50c4e1352160d201157109860048ad4806f002401b8262837b0d8c16040378012157c21881c90a1a00dc0048ad5017a157c0de875d0c0652143f7888528e61af41b2871a837b002456a83c30a8206f405e4037801202f456a82610a0600da130c009017a2b542af82610a070f0c2a081bd8dba4b1205ec4f915f502b605e889c806f02b40d783b3006e4cf40d340ad8d92155c1d981bd09ca097428183830852042c0d380ad04a114360b088e684c316941d981b703621394281807b0216069c130875c8a07142c819448b835e0722218c4f915f90ee6163834a870f190c319802285630ac400e42e5aa1e091a12fc4f915f10486429855f0dd100262af81c90aae048406580090b4a0964281825f259614e41d98fb105ca06f41c186b91dea09441c3842908624d9c95b863308de122a1c3c1210012032c172855f0392155c2d282590a0606f41d9825f0d720e1c29c818d08da246429093672a2e18cc1b684e485cb002409082590abe07242d281e884db1b5413641ef890a505c24441218abe072400485a5024207bc0ce80bf018a07a43524261826a0ecc0c6807b084e05b4148829b03ae09fa0f7c3b304c2157c0e4800902421a0c2d282e503920ee40f781e885cb155c1d981a70a16138c270850d037a0e041c180ad0dca10b417246e5876607bcaa7870b060d1446384870f060509862af81c90012169409a81e904c10a6e00294d084c3157c0e48557024200242d2813504be1a0c1d981bd07061ae420a86e505ca098421684e10a220a6c90446e5815a097423b836c8d730e0c0f89267057209da341c53b154e18c4320836d1f62164436c81350daa1c8c2d28557031a1bec12e84310bb609440b6871b13a202b2090c55f001207242d2815f036606c40d78121076600dc0d3850d050a07bc1dc463b87860f3468343b98eba4cfc1c4863b11650a160af810d02da02b201bc135006d06be05f86e4824314ec55386310c820db47d885910daa1c8c0c686d9026a09440b680ad269e4d642ed871a8013002496580cb0abe072409082850dd1048600492cb0abe07240ac81af24e21a0a01bc15f02b20ee2004c55f0392002409080370abe1d742c1871e869f07a425e834e8d4b155c0de83812686007421682e68a9f142c25e854e801300dc0044593a4e2011423342478bfa180401140098abe07240d886b9018a058409094c307661d7400482470b26069a30ec365013645246634593818a3c1434e82ef81360512123c55f03921d74aa581b102c24dd40288e230abe1d740a286a50d3a12841b2955122121c6c17786bd1316322a004c557084226ac0049530806f157c0e480370aae0ecc37d842d08561ccc36484e30c3a12ec2c884930da6008c06282470b261b62399c6f30e12186201bc55f039205640af861d0c4e06cc0b081210aae12dc3ab83b3031a1ccc8ea82d32a1e13f427c8e1d1cba119c01b85ad00451cce210871f89fa13e470e425f87ae097a38ec35706ba356a37dc4e523aa1c2437e86188243157c09088530dd3514c3ae46c5908e0002341c0cb0eba18f4243450382be06c408682b182da3bd2142c26d0c8a155c38486c909c649c4a8b41afa596072432280cb0a720564938938c82431504390855f039204842818525297a4fa46bc83c307320d749008eaf0fda194c0d7814102c206cc0d88db3057e25143f1820104760a141588d2e835f1504a158d2f02221d5c71941218abe072412786830242058436281af0b4d1ae60af815902da1ae2372c0c502191b162af954b0eb91a3e28d84de82431a0c2af81c9049e50ac09093b5035e1a3c17346c38976138a090c5a70d0604842af81c9036e50ac2ab824f035e1d7438080c50766138c9b4850b097610ac83281a703ae0d2c028945e8243157c0e4942b0aae093c0f481210b4d1a562558dd4824312f40c68695035e108424882cd000214840d081208d7305641d9810d027a02fc0d3850d01591a0e2af81c907661d5c341816102b2057c0d981b10c3a031431386d900a2516c320863106da1ae4360c2b902891ae629d87230abe07242ab818d04861bfc1ba858509764cdc290851305611a0e3ab855f039250ac15c868310620e0417384210d72026c06281448d7310b430e8093097a05140ce81208d071d5c2af81c928560ae429d85570766063435c84bb097a07a406286d904ce0144123945b0c821a0a35cc723092e1382347c4211f991a0e2f980228c4f0314311c0450db1187609e801d017e1b6230cc591092517ce37e842b09c90d3e24b8694835f0f0c2a0834f073204fc0d743eb89761aea085c0bf021509867d883eb0dfa19a413043eb83ae0bd42ff8732869f13e46bc41af87320f0c2a093e909f227ec6d98d2f1c6a0d3c4f783eb1d5e1b1436081ae8b7f090c15982768b4f13e46f145a38842119a2c9c05104fd0f9e1a9898c877304340b6862685530cac0a181c305510e8e00d800f02790e2e01081172125079e9708eb883cb52dc36841d587724e520b5c3b704da032c32293a881bf01e43ac80de824f25cc01140df81be)))) (q (q (ReplayFast.packedGroup 6 0x145e39580788a07002406f431587a20c52276c3c11125033e1eb80ce893b00cc1f8874d07d251fc25b952d00ae20f2227c0d7142d0fa6a8f85170bbe1ce21f0c3bf07862aca1c0c39f073a2dfa1b6c3bf078634da186c5530842475437c944726b21ce4abb83e900ee19c412392fa850f154caca41138e020db2019c2f9070200cc18682870f4900ce1c0800902260c3401981bd27d21efca5d43b189f239721c0c11328e20c346f685410aca20b44428deb070231e46f186c7006606f46af4381801213e465f430d8066098e0b08682843f13e46fa41138e46157c004803307a605849da81cb02261d5c15b94291fb5086e1ab85a083ff0efc18e41a59f621b5c011417180ae4bca089c53b076e063c2a9805725ee07a436c847108e60e2a026c1ff00a2013436c40578086188a019c057084200cca98830d0226557c19f411388420c34aa695308067157c0e480570066157c08980f501de10842a981cb10b206dc1d785a504a213840e6944703ee142c384821f034d044e02b84210f25015e2af81c90066015c0b880f501de044c01980090abe072c42c81a5075e14ec12881cd0daa4cb40d341718066015c0898263034a044e01987c11df2086c089842d00ae157c24c81510eba0ec407783f10012072c0db85a50a7609440fb81a725ee01343c78cc68227086c2af8033085a015c7d8855302e2556c9b881cb0daa0ec41c08493070a5124074811308ea1a5412894f4870b46c418c421b8066015c42c821a80af026c02b421b89b210ac77c818f00661f042af83f102e21d340e586d51f62154c29d84930ed2044c2d685b70f52331a0b8c55f0eba05c40a84033806600242af93df0396072410d83b70aa6098c42c81b709c214643a480b10939098e3ab87928437157c0e480330aa6086c8ea830d0eba1be41aa8263259a140a186c6030b0654c2131c5530df24d4210dc033034a1d4400487c6839b1c3c27241a58abe07243ae86f90f2621641aa40338f823be401983850932108400080090abe072c0e48859036e06943ab853b076e0fc424b94870e92525c30784930e2a1c4c968809b04360c3462641a5806612642af81c902a21f22019c1a508423be43e0855300121334251847300661d5c13186a70c9e16dc0e682fd198d07362a981a5094611cc019875700121f042668ef90842157c0e4815104c61a9c327857d0c2e4fa423a824d01d24f7c000834d0b620e5c0e684211f9a388c1f093c50fea1fac276856484c71d5c38c870d0e26026c41c81cd839a098a019c0090aa60694251847308ea093478280e90abe07240a881cb27be10840008ef90f820fc43ae83b7096e0bbc39a864b0afa16b42db805d0b62026c8c49175228e3f6c8c0844f006516c638786950d9206cc9c342ef8d9a1b4c08941a588423be43e081a50d3218720d2c4210abe072c9ef842b1df21f042a983f102e21d3429d867f0ed2182c26c84930e2a026c2d88cc682e310841f8848f0abe072c0e493df00021f042a980090eba4dc426c8521034a0bbc326817123151f2600484210f8f098c0e68fcd27d21efc3d247c180120ad234ac70f09c507362af84ab0d2a50240e68d6d1c124a846d347bf99560bc20efc24303bd17e63a485f88f7713e455547a98f5201723cdc0490829145e21085170842154ca8f879b25221da23b0d2cb01961d823d9c60b0bae1a4c33f47afa0ae41d4112906a8f53451c11291888d5f036c06c86ae8a9f139426f92ef0a9d077e10881df27a60e52167c17f1f41077e167821303bd17e639285f8850b20c40ac84cb08ea0a122aac55519c51c0e25d87028f4f11cca2447a589f238da3cdc42110f91e66085819d02b626c23c9c5530942127c9ac84730f251c0e381893e8f27177c95d4791a30211347ed478b809243323c3cfb1048d0396985818101c91de62bc87ba8b6345243c7870d0b62423c272421b81ea17cc10d877922911dfe27c8e188ef318142d8878e8edb0434272476b8322497a00cc01926a91da6308867e8ecf4b5403b8763885a13923b0c27704fa426a3afd3bd01f604f213ec27d0b6e09da3aac21102c64d923a4c51b1e0e0e523a0c51d2aee00021b6c36d0d6e543a399c45708963fd2385c3a324a11bf6230804908d11bee1d692168dd311c40f646e58a1651322f2c3bd077e2a8a2c1d13b0b0517662f285d908d11b0620685b90efd1ae621094c48d4b0f0c1de8be2877712bc1dd41f183e21b5c300946c8d071c141aa4643a1a209ea312c5530842180c31280ec8c4f189c57e45838842154c2c1810d01de230a320c15f0c1118c602492b48c4f29945608db7162118260f482b088e306442384591a02a09fa16fc3b50da60b7a004c00928fd14361da85fd0e26164439a42b18562030c00e4503a2f6524c0f48671062210241238460891743448e7827e88cf11a423185af08290fa621095772a5a0fa4234428985124b2a168c5390c11002600482d084c301dc92840098012098437c84670abe122c28592eb04c5122e1d9848b034d09862af82d109160024168826108ce1d449af83b3034e49e40d8809b0d81119e37c85550abe119c26c81c90e4a0634a49848f24c5119e37c855509be0724172c1b1252109862af842103921be42aa83db04c10b4600486f90abe0d540e442898a72032ca95426182c206bc36483b3031a) (ReplayFast.packedGroup 6 0x3ec401180bd15b62a4432c823d01e6035c2158650817b02f427c8df283ff078ca3f82591eba1b347d885a503a3155c0e841d38c4a3f320c2c3db276a15543828161011e0ee2092c2451de902f63c183bb0a46185c5534085824a1eec09280bd010a06142db83bf0d060f8c3f691f50ff61d34560418583c61d3413684310a8204441cd849c824b16dc0928085017a061464684af0e9a34142b0852519fd06162d381e30a6e1d345538617095e06f471181850fe61dbc346865301da11120c2c31d23ca323a092c5b7010a02f409281850e9a13e46c441858a821e0c088852507363292092c1e30a6e2a9c30b83bb0b4e078c29b874d154e185c25781bd0c461fcc3b7868d0ca603b438f40bd810a02f409281851542074c2db8a8c83a7149c2af9157051617920c2c527077e455c2798503093904962db8125010a02f405a84f9192d049604280bd0a4e0e7c25782f1016a078c2af83bf2512140c27e84f90ada037c39281cb05a2332a05ec085082e1c940f1947f09fa13cc06f84f905a2386a042c085017a049427980df02c21c04a2383f0824b1d5c146812509d6361a092c1e309fa061205ec085024a097c3ab80bc824b021409282a903a6078c136874d1c4607fc12ac4f91a7907fe0ff85a70e4609520ffd1e503fe32d212ac4fd0fda1fbc8fa879d04aa33e471593b705a22e6212ac4fd0a821cfc27c865301da38620e9c1e31ba20ef48f287ed0fde47d43ce84fd1c52074c738825509d6396a12ac72501be140c67b93b705a22e5a0e9c54109e61cfc06f865301d907460f48255249e194431b8318824b04940f1418581be1d5c3128d74824b13cc06f84fd0eae13e43128e1a810b04940c2808505ee340a042c3bf0e56157c939898b13d61fb43f787f523ea1f443e687eb09e607440428503037a4ed42ab8ca91b2e035c1ea865325c50616092872b0abe074c0c2828b154106160e981250ea20bdc68284f3078615041cf85270e56157c0428503191a15841f184ab0fda061467e42f78e560a362af828b837a1c220e9c125077e1d440f1872b0abe49cc4c589eb0fda1fbc3fa91f50f9a1fac27981d1010a06f43ef4125824a149c0e98acd0ace34448f585b71969074e0f181250a4e1cac2af83bd09e6021428181d30e4a0544329828b156232743d18b4d05a21112145c3f50fda1f44279850305162a6c1468a8a85170fd43f687d109e6140c2af872b010a078c2df852723d60a3459282d107e1074e3958f5c824b1d4471181250faa074c27c8d0a83a713cc0f1872b0abe02142939273131627ac3f687ef0fea185c8fa879d0f9a1fac0e884f30a0632e41458ace824b1d443ea81d3077a0e7c293872b0abe078c1ab83f5278a1cbc3f687ef0c2e167c8fa879d09e6021428182f70a823abc4ad84f909fa194c2e586070d560494365860310ca25dc37642f789e6140c6508ab305170a2c12c85a504a9074e1de852706ae0fd49e2872f0fda1fbc3fa91f50f9a1fac0e881d285174e5431284fd16ed074e2af872b09e602140e981e284ab14e42ab846d03d24ca424f842d0d15074e312871e83a3167c1cf85270a821cfc4ad856509f2197432d86ab09fa1b2c43288690dda214440b81d303a2073c17b84b5051603fc12a47d58e56157c3ea875d09e6157c3958085006613e427e86251add1f7e31284fd1aed1f563a882a888933fa47f584491fc91f3e1bc93b28e6b1c34a4947338f9e1ccc39a47cf888e11442298ff68f93401c2208ffc8823014c20847c780fe059a3e0c115256105d60ba908502ee3e623a4d11b0e911dfe15f877e8f0b0de43c247bfa9121ce21f5c6b107d51e9629084bb03f91e3e06b8272843308f40ff93e704311d2e1ab874a8eff0d7490d9200809b0edc29d928100991da60f08c4a8ec30784887474b87861fda1eac3d50e95027604e84a28eab128c2508475084a09423a4c86104fd1cd68e4844d200d1c2627980848a231444a4946d3829e052c5ed46cd89e601e2241c36309051a5612881a68537053c0a58bd6800f0eb40c783d306c60b1c8ed8a090602543ca86829b0262001a348d4631855188e8f28cb903fe344a181c38906f60c0a003c691000d183e3b5813c8b6f13cc28145a789e6037a0f1c4f30066037a09fc6e303c500ce019935f0b4e188c35286950c1e0e6c3d28541001204fc2928cd5063a1fb48fa84c30b6d1a563ab85a70c461a94004830d0d9a4fa409f85410d2904fe27c8ae9027e38ca366c03305f24ec42db46a587860ef46de4315a4260722106c3c3078230220fac70107a206341d78363062a0b1c7d883c50eaa1afc011815b041a53d40fa801d0602092414d46959c962bcc66f80b51c9116261e085888c1f0024307468f80ae024a341c39b07322a3a327c55701f210ac253462385f2484c01945bf89f233920efc00503bd0f161b1905a855313e46c2427d848616fc9e9827d000a0aa2146c3c504060a3230ec4710039183e27c8cd4893b13e454a444589fa13e469243f189fa1dfa019c5b707e2169c019836d093a1e942a084c3113622743d6877309f238d42228c0087e316dc019849d0abe51f2186c39b073e3372019c0330ea20c341f845b789fa537a24ec757093916c61d98760870b06448a640b5895e02d217dd30907090a6e17d829a8b4314543474335866a494a2c1c3c10d49)) (q (ReplayFast.packedGroup 6 0x398a365c00917f11ace00489ca8d5f002470146838012376a33dc0091c0119be0048d7c8cd7002455f46638012360a330c0091ac919760048d8e8cb700246c8464f8012364a31dc009153118de0048cf28c5f00245dd46258012330a311c00919e118560048c3e8bdb002462a45e58012320a2f1c0091675172e0048b688b7f00245b845b7801229822d3c0091909164e0048c768b070024544456d80123182258c009096115960048b088ac3002468d455f801239022aec0091ca915660048c1e8aab002471245418012381229bc0091c89149e0048b0a8a4b002467a45118012389a283c0091c19140e0048ae289fb00246b844f9801234a2279c009199908de00484f31b2e0f3c6c784f91b1a508c3ac8d95046e359a27cc00909e6365c2a48d8f1ace1d646ca839f040a35643808237103226a406b81410dc2194c3358c40846f13cc11b8d9689e700243a98d8e85b7152416d44eb81f20702257c2431f1a488a24ec76500a60c82222c5ab26ed10c639387290045025e1bb809687e3002465986e719d10ee61068c0104f230121d8c0090f3e329a18ac0091bcd0be6080906e85bf002466193631ac90b560049244851b0ecc0b6810b04ed09e6295915684cf1bd449f42558a9a148210fc3c30a0d083e0048aec83c70024107402d801200b2042c0090109077e3108cbc83af151c43a40858ed232ca019c2df00450026a3f81e3010a0be4a8c82f900120b5401981e309e613e427e850301be2aec6c48d6f194a1504292872305a102d623693448013078c00481df010900264a081d707320d740f18085016a150441f8eaf0fde194c44284f90b4e002410f828d0aae544a10fc5a705aa078c042855f04aa072205ac1d70066087c0048511086200cc27c83b10ada02d472f4255a426071a10fc0330771075e0eb808503c6077ea8c82f883af075c0ef84f90a822b5427985030aaa37ca0ebc1d709e6037c10f82d503c6021417c81c78aae0f5c1db87230a72063423682d12856099c23885210b82057c0e386b30d1612eca8b85b305b1077e01994c283af02142af84f3062a037a079c3b3031a209c33782b304860f440a1853f0426077c0eb8278810b0be404283f109e61114aac80de810b13ac24e83f1010a12bc12a408589d60fc407982f9010a00cc5528a5907c225e2275c2f90066078c2af84f301be13ac16887230eb913ae1f88444895f0fc4079854105f202142578565105a1e742758541078623ca24ec3f1006635021f8c55f0396127427c84fd03c60f3417c808507e213cc06f825f0ca6279444e8773107e55646eb425f8ab6063c89b842d04bd0fc601981e308da127417c808509e6037c1f882d12aee246431684210e5219fc2ef80ef0ed90fc62a08fcd0a6e0fc212fd1350a7211b43a084710856148434584bb04bd127624e82f909f200cc27e84f31c3a5564729449d8a4e13e424e80331bee39741df80b5095e339c94485028a4f157c0e5803329761446391803303c60be427980df05a21c7a24ec431006700cc17c80850e8a078a019d47f0ea216dc0198559093a13e40f184fd09e6037c29380b50a223862293c511199512762ac85b700660d7427c8527093a198457c45598e9a13cc06f81e309fa14449204033a99a00cc2888fcc8aab280c65f42a9a4da0aa22a9c07102cd14fe159889089d713ac5a1453787320442191c6e7064514a687c874882bb54640ae42678cf6193a05ec0bd1a01049606181248277099c09d434f831e0d3a1c5c59302790b5e42982d6848306441c54187a3f2061c1e7881904821f8a292cd8714063612291c6211c9514460c68539055212ec2ac872508da11c437c8663288d046e345811a89d702f45d38d16896b03a417d92908957134c87044a7a1e213448e944a5a09a47b447d42c385861852191c32320990bfe1d482fe855f154c3d282ae87df0fbc241441782a6367a1f9c58307c50906357824087774d642f1957485ab0b5417c43b989e60fca1d3c46f048d0cc623681ed0856154c0fe84a683370e9c3d0819a85fb4d6424242f78aa611b437442d585aa078a178c50b227d0b56279855f05aa02f406f81cb03bb0f5c2d2825903ba1bc426542ed8afa15e4383428d851a3042154c7250ab21292146cc0f06622eda145c7ed28c509b62f9860484bf00ac99441ff814600720e9c40724b1003600690e081e714a42928b48817b0be4042c1d3017a021467d80f3299a2a9468e84af001205443a68c9124f6194c68f94d305fd03ce69081e30b4e34742a08aa5095e00247d881bd192218ec83092391a3e2d0c29b8aa704b2169430b863f0c5e216c079802283a702140f1855f0eae074c38440bd8b6e02f404281ff0e9a2adc65192e91ad2149c3a88d67095e280c310853f23fe358c329815083ff021405e81fe848b0bf4829914882bb156c832815d226907fe55b8d6b03fe359c3c185251ac107fe0f181d309e6358a05ec0bd010a157c0e5855f03fe002425c41ff83c607fc3a687510aba063c122853908da0ebc39285ed06c63adc1ea887729e60554ac19328848b1574236818f0e4a14e42908259075e0f6c1648395048a4dc40fb80b102661442122c11d1e424fcc26041ff8e4a00cc1688fcc817b021405e94c281e7194c0f4842b05d902f60f181ff0b4e14dc553862f0c7e09b43ab85410aae) (q (ReplayFast.packedGroup 6 0x1b7425a852108ea0074086842d050d093e2d2813503d21c241d781bd0f4a078c1fa839f0a561fb43f788850e62185c12781f3041e19644f085391232258431d823b26f2122c9c6424f8e125564126c4fb0a05062e0de87a50eca0d5c1f086770e11062620586e481d718fc07540fd88da12d45c940dd873a0fdc39640158396004600887510cf500460088625002a1be43978161288e0a2418a401583961d940088625002a0c52058c2c10a76156ca23842102b206bc8ea86d90a1a0e2a00ac8530d5e1bc401683e70cc100463408765005a19840e580110e5e00543ae85410e4625f406f86f1062a0b4427d8682802b00443b2802d0cc21cbc3dd83e70de100460e58a0d0d021d94008875d0e4a0c5429c846d09724ed423880f507a900460e58765005a19841278681009a1d342a08011002a02c415b85610cb21d842f640b1849e50ac07c80b105760aaa058c293065e492c2f640158022072c1db872307a6063c1ca8015285603e403183fc802b072c1db83d30e46063c1ca82bd00221d342a087210eca00b433083a1049e1a0415b8561047a19641e68f310f1e0372008c74d0a821c840e583b70e460f4c3b2802d0cc20e84127818f0ca6004406b80f9016215841ca823d079a17dc15e850504e50046340824f05760f4c41886530eca093c0e5802d009a03740088249002a015c2f682df245d0046309801081bb1d342a093b501be15141e98831049e072c3b2802d009a0edc3918a0d0cc20e84359818f00c60e5419c82a7057a15843dc83cd0bee06240c58f371dce181c06e86df0dc6186c07e4011849e055412686d900224b5a1eac24f0d021d343dd83d528ce172c18a85390d164dfc91693288c870f04a4f94228c5f46b431791b90d1246da317d1ad0c5e1a1c8da462f8d0a46b22f1d0e702ee3fa2165c3ad05961b3c180405b80b62a1c2f140ab80ba02ac95f8fca8c47188c229845108763ffa311c7c908ae110c8e845e3887e12ca023c047235515d61bb95248abf1b4c0a48c0287e30fc41b083591b390fc6628835718910fbe6d986e71c6d0cee8e7840f106a0cea1bdcde906e7157c1b98b7d24920dec71d882f23f21fb4a318c6e86f738cc2af837316fa0dec723839f0ea6158c724813f07de36e4102924887df0dcc5be81f3037a07d460288c91a690dce2af83730eb2391a1b9c373027e36dc7194373832a07041f7879d0fde0dcc0de83ed1b710fbe3688e3286e70dcc724837b1c8e1f7409f81f3078614bc3d18cdb075a38ec1ce83e325b21fbc37384831b710dee3ac855e86e71d4c2af41f38ee607cc3ac8b0c858b0f0c9a941f383e629dc3b982c5037e298a162cadb058a1fbc3ce86d115f10d6e0f98a77037e1dca162c773058a521456d41f383e62b6a156c4bd027907ce1568b0d03e6158c57c42ad8eb21dca0f9c13f055a0d8c0f9814102960384380936926ca416c83242ad959a1dcc15682c58ea62c3a156c7730eb22c344e98ada83e72b6c0f98b0f135247e43f687730eb2521458641f38ea61dca056d11b0c8501960f98065015a1d646768545055a3ef41ad8bbf0222327c1e183e319ba03e416287ec86b702b43ac85450222327c1e18153196e0b1c1b183d1103a448a156c0ad0eb233b40df8bbf0fd247e43f68690815b00b431d4065815a0dbc032872b0e6e06fc3ae4065815a0dbc1cf81f3055a2ee42a28111175a299c96c8bb50dba1b9c12c8baf06c60f4403282bb17364c5c04483611fa90ab606f94850fda47e43f440ad873e0f0c05682ad06e60d6c1f143738c5e521446c8bb486b70d8c16387ed07de1fba156c39f055a0dca056c0ad01be0ab6a4292d90fde0fc437385f5195d02b60f983c3015a037cab0854523c21cfc36e8653055a1e7ca4288d919290ab61b183d3058e0d1415d94850fde120c1bd81b1055907ce2ba8bbd0c4633140df836f0ea633e43ac8cf7073e0f0ca808ce4807b0e7c1e1854506c219dc0f98eaf06b600f496c4575998a33ac1e0942323f21fb4a318c2886df178c1b78759167d0dbe1b78b310fd62d044dd8b3686df178c3ad85e309922c4c52b8b310fd62d045968759167e3ef41e18b3d166a52143f687f323ea1e342ba8b39037a2cbc59b83570a56466430b81e728822464057836f166515d62f184c916261fac5a085450fce1cfc0d885748fd71d4c2f147e7967a15142f1942b16622cac08887591f7907ae09f865b03d6198a17dc46d0a9a221c17d84a283cf14c40f394408fcb02dc5a345ef8af217ba3e5c5311d711d263a4818102fe3e523a4cfab02fa421a355c0b71701148e66f85231c91197659a862116fd181e32c885b01fe00b43e583a10cc102f63c1874907ce02f22cfc68309f215b4a6c8740846f14e492c413f8cba1d4c32e823717aa04fc0df8b56827f365c6b383c31b0a19dc1b08c40807b181c355859f027d0026004803c8fc700244e0443d801210f21a8c00906a11f7e00490548627002418947d5801252c23ddc009248d1e960048aca8f430024557479f8012326a3c1c0091a9912ce00484b28ee70024583476d801239b23b4c0091c851d960048ad889ff002427f47498012343a3a2c0091aad1d060048daa8e5f00246d0471f8012385a384c00915ed1c160048e308deb002460646f1801237c2376c0091a751ba60048e568dc3002470f46cd8012) (ReplayFast.packedGroup 6 0x3ae4064833a80b3016490142158a920862094c19502521f846ba405980b217a42f383ba841f0ef41e18db084031d441008753039108063a9801080b348f487e832f040205041a68059041e11a410f82151dde016487e820f08d2087c197820102820d341118229046b38842778e1c84530c8c06f42238aa2369c0d88650843f43f4107846900b20cbc03e8141069a05343c492ff0ea6524c943874d0d961a0c29e855504330e7c27642158dc21d041918510841f0cbc92a4059a1fa0cbc21a80590c45024e049914f013507ee1149215036a450a0f1c1ed056107462778708838f1a0410f41c58a9201020d7c3ab05460f7a042c0850e89069ea8c82b4831741bc0d890dc825f1b9c0978369058906260e4801101be13bc2ae41718abe1b4c6da415fa046442a0acc43105b105568c9868523290546298846d04a904861bd8c710c423092089c6af028e1b34089855907820542089c1210cda044a090c78302aa04842ac41558d5e0efc0a386cd02a3508c8fc828a828f00540e441138c6e1abc3b683610aca0aec0448367005a1fcc32d87690f8a078411c82350bd60804122836519020174089868904321e0a090c01501be13bc3744113a9061d72086c6ab15e503760e2908502f2429a068ccbd016e2d8a05ecb7516c22db44dd8b76816337547088b6b1a4614bc09580dc80673ebc0b98fa2802b00543ab8010802b00cc0088751002a0c54111876880870ecc84140338022072c29c846d2ab2155c0c7800104be11c429086650cd212ec015802303120742008c043039600cc3ae935f00221c940a886f9002a155c0c7826306aa144c3ea80b109b2148429c80bd01a2198c27d800881a30d741d28704817b155427d86e8816300cc3ae935f0df20d540d887928087072c019875d02a219c49af80110e4a1be41ed810d002a155c266843508420b44a2383c723aa4d640b094a50a160c4412387d5017a1654021839707660f8c32687df056e1fbc8c991852296221420c83b1044a0862021c16107b6063c2fc81a7035e0552019c10d039600542ab818f0e460edc36c803307ae50ac9098159035e071c25b80b10842475416983950d7e029412380d10086168a058c0332856057c08681cb0db24d5400a9213038e12dc0d780f90a761c8c2ab818f01624d4426c852108e6123c17784930c9616b43998506816300cca15815f021a072c36c9355002a03e41eb83b70e46155c26e870f0672128414a80e4806704340e586d90e9a14ec3918557031e00cc23682d1016a031c23885c103d203f2019c033085607ea019c10d03961b641db8723002a155c0c780330226108405891d5135a0adc0908161036606c41698395028e05543d341218d1e05d2019c10d03961b6429d855702b20e14090808d08e600ca089c1130396043436c818b0f2610b40b8810b056e03920c5c10d03961b6407a81b126aa042c15b8174822704340e586d90e2a124c906811301ea06c49aa8174822700549da8364821b044c1e9801506ca085408983d707a6083c77c810d002a0e8c0c5933b07060ddc09181cb049a0ae43ab81e2849b0c4c7ea808b0b3d078e18982b528a614a40f1808b08910856089818b07b6072c0d982150eba16b41364215821a00541d1818b2676044c1e983d703960d9418983fb036e067410a86a10aea0ad2107c1130366044c2ab84e1036e4a420c5c113002a155c21081b309c2139425e870d0715044e0e58557031601140298113084255642d191d50c02091c389870d288e083c3ae83110e69083e2ab824e8227044c0c5804b00a600540e584fd0d061c7c2b185550a76496428341fb8aae07ec17285f28227062c02980450e6610d408681130316012c0298045002a072c389824d08564f94107849309321cd43ae424d821a1c3438c84e502c20932127c1b1064a124a126c08b06263f9c21b8fe48227062c02980450aae044c8ea85090bf617fc01181f923c5044e086808b0225088e3378705137614da089c1cb03160114029810d0e660054025820f01f212442158113088e1e4435082b528f213ec3824113839617fc0c5804b00a2014c0228013002a155c0c78fd70d420ad41d9811304fe0bd40d0838907d5083e9da83650626095c22384531fc9078e27e86830e3e1d04903855507321b1c3bf41dd89fa1a0c38f85110eae26ec2aa418b802a42f40e584cb0342005415692d7108e00041a740bd817a1bb20c2c859028904b60ac8640821b1d940868565002a19ac2b18708821b0054335876506ba0e643a6852707861c24086942b0f420f7c3f691f5049a1d5ca2381f30dba4aca086c0150cd605843d282bf02821c2409687650e9a149c1e1839906ba48043f187ef0fe21f5c3cb82e10306088c2c14015821a1d340ee818b021a061400a802d0f4a07cc2b2863b06d614ac38441dd8ea204320c5c1cb03ba03d4077802d04a2062a0eec1cb021a00b49b883db035e0a1412c820e821b04340e581dd005a083a086c02d039604343d087651f62078c29d86d90daa2a9c057861712ba18ec30c8275035e10ac0e6830483c71e8408687650b4a06f43d285271f62078c1fa839f0fda062c31d820f13c209640e8835a83174b2c107410d837a1e943b2835707c2149c3d08557031e062c2db85a5026a07a412787230a761d5c55381f30cb20d9c3f691f50e76))))) (q (q (q (ReplayFast.packedGroup 6 0x4ac2dd94690c2e1af4032853108da4ca475c821708e24de4868812d293607da032c0250161013626480258012004434181bf17ca0a2465d87530eb61d646f08ddd1bbe197c1d4862111061cc42958dd680233754004c0250166019469683bf001201340088e2d24e61fbc70985f5017a0a2470e827919a501360328025009a38aa059c065004a384c0128e1d15ce002406d8e2d0a661c8c11a854b01b20f04059831d0fde11b43ce8471285e02f40c685c10a423ae492d84bb0c7e031c19880ea81b7009406c83c10166013471591570a56387206cc025001201945ff826300ca00940088e2d01662b9ca5c836118cd02ce05980250012036c66980d90e9e334206ccbb30e56036206dc065004a036c05e82891c25036e0ca80b3038103660048cd10cce09143f640b3831202cca6b818f004a02f406c80111c59036601280010a5e411c6bb902d043e083c1ab86771c3902ce0128cd3285603e433e92a7223101963a98008804b002407e802501e6036c03280d901660f0c004852f0f46043c649822924e5043e07e80b301b201941e1852f0f462ecc0128ccf2a32332207ec00901b202cc07e94850fda197c66440fd801200941e1831d0fda197c3ad837281b3004406c40db831202f2059c011016603660048025049902ce00480d9017a036c06580b304b20c82059c00901b202f406d81bf073e02cc03280251ae62f3c103854910ea33f206dc0b31ada036405e839f01b6087c10281890012009407940db8012036405e818d0002019401281bf205a036c079c75b17f5036e1cf854910ea348a06cc0d9043e086c3f7879d04a21fbc2fa800881b303641cf80b300220f0c1f187ef0f3a04a206cc3ad073e0f0c24195148167036405e80b307320194008802501b638a45fe854910ea162469580f3043d036e05980d9017a158c5fb839900ca00942a488750b12349410f80f31c3103662bf80b3801202cc13183c306ba004433b8e1a816700241e181bf0fb602f2032c02503e601363ad8008804b0f0c004804d0a6200940328189017a0e741f187ef0f3a075432283b504325082032c025009a0f0c004858d031202f490883e30fda1fbc8fa879d0bea34ac11d91dc804b002401281f5004a29bc136804c804b01341e18065017a0094059812517f902ce03280bd004a0134004865f04da0a243f6877519a10096004804d004a03f432f828a80cb01341e18009073a0f8c3f6865f00ca0f0c1ce83e30fde1e743f691f5009a002405994dd28a200941e1839d07c600240268065016615343f9878d0ca6493c06b958a816702bc05b94410c8a2eca032c3c3073a0f8c3f7804d001201942fa8bfc80cb0f0c1ce83e30fda05ac026c3c30e4200240268adf00ca02f41ce83e313ba097c5fa87ed0fde152433991f923ea093c442873f0e7a47f40d687a30eb253740cc86570caa036c06c8e110166043c0c393ef0e8e1ab430f857680cb2b7c026800917ea19cc0e28d23043e38243ac80651c2226ec6b6404d801206fc02680bc804b316c1e1800904b62e8c2c68c2f0cb209cc611839b063a08f408887ed12c215143e8821f01be31ec01242738012096c5d1858d185e0f0c0df80bd073a0f8c08887ef0a021e742fa94dd18ca02bca10425b8d02002432f87ed0d361dd4a4280bd184623ac63241d580120e742c68265073a2b8466581d51a4908ee28081990256386a0b5c65f001103f60c4816b17660f0c18e87ef0f9a1fb43e891f507361a04004818d0a62000439b854d02a208ec5e1802501ae170407e423b88da0edc0c680010b8252bc24286170c7e02bc06380c104b608ec139821f209a037c17b8471055e1a2a139c3d1072a050c16682f301d509b61f2800883bb1fb43334125851204920c4c1bf0011013612f825080231d64004c1c9001209b42888011043e129400a86e08023140c016826d03ba07240048503005a072c1368511078648043f691f503121d7400880df2ac213e416b84f3009a0aec2b6809b086509b63a685550012158c38f4263837e02f212fc79d0fde097ca428e1084bf1d6428342518a0e1d6470894351c11093e05e852d1c1109363ad8e2883eb1d6457241d789de2a120e3c35f06b235520d9c1b306c20d7c33041b38bda0d7430a4065831a1a040fa836303b6071c032412597ee09e45d940bd817a2dd43ac85be817b2d8405e824d16ed02f605e83c30b7e093c5a292730fda47d439d865904a102f6131821f0ae2075c36e825f162e1cdc395824f168a09cc599826d16d60e0c2df86c90eb602f40d981b7169e139409282fb085a1bec00e4273a4e61fb42df8263043e1cac90889e104a109b60eb825f162e093c5a292730fda1b742df8263043e1b2439b872b24222dac3ad8b7316da02f432c852b169e2584398823b0c2e1bec09681f6849f097c58b824f0b7d098e0eb870104be2c5c0eb81610e6e1cac05e84a9169d097e2df94850fda197c5b541d78b7e075c128c75b16e5075e5b7824d16ee151439592110b7e04440eb8b45162e093e2c68b6a849b1d4c2df42459992197c3a98cd28453236466441d78a8e0f041cf8a5b03ae47f41f18b4516d6035c3f6854d0cbe493c33e8b7680cb1d4c0328cd284470f041cf8b54843f366c10f8daf0e821d4c6d88741290a369c3f687ef0cbe17d45ec81bf16b5087e3ac87408433) (ReplayFast.packedGroup 6 0x5f40c0908b220600ec8128103006900ee08a804b01720074052934f055644c201ac0031f6a005c88280090302440c02c90f502fa422c02e807f006a00ec937830b06660a5488988151026174c91f887105260a2c277936a8077000c7da8017220a54b40044017805e442c0018fb50b5e005c2098066802f005c0018fb500ba040c080902520ae3e140334017805e442c22c9107002e000c7da806102fa0604845910300b243d42ea803b10221df403180908077000c7da806104f9005e017910b0b5e000c7da801702fa5034845401780063ed400b825700b9005e017910b00063ed422c8407220e017405490f5044e1754881801700631c44889401780063ed419e817d0112021c404908b00b61e043e0932720ae06548128017013e02ea017c0030bd600bc054912e805f00c401d884110921edc017805e807701b401880031f6a08d401d85eb12ce3ba451f826d0b32165c888910d08d2049423c847d00ba21dc24a815e806317242e290f50f12444a017c0031f6a00c401780e72115017e1a4806d00be43d4054c0031f6a060402c910280bf000c7da823500be05f4246939d0122422c141830b0f8206740c2403b807601b62f5800301b500ee0018fb5007650fc033c17d211500ee0018fb52222166401d8181220500ee01d910700fe000c7da82350bd6016487a912f00be172451f88410f6e4e740be830b2116014c92881b101aa4c9c0a281bf004900ee0018fb5046a17ac03085c702fa0604845910300a600ec1298a3e80c700bc073403b822a44bc03e832f27ea4c0c0a6801d0492033a013c4e501bd000e01382bd0006116c883845f2216171c131803b211609d4406881f050e131c38a91108077434c01382bd0006116c131803b0432073403c403b8006012426a402780060124881817902fe430c8458071022a4ac496b802724a206fc0164027a20600ec0bf908b02f2430c08a8003057a117c885845b220e171c13a880d256206840cf807100920a3496b9327101e2124411801d07f2017418582c7060216e4a1f93410562182c01391130ba215bc3548a3f045607ea01dc17f211605e4861811500060af422d91072562067c0248071003a259c774806d00ce43d482b81b10152018c9284003a20a098c15e803b204a09cc883800304ea203440f8287098a038a13ac26304ea0af2001c2bd00764094139910724fe0ab419f800284e701d49ab403ba20a098c15e803b04e6415c03782af098a4d8484542af857e0a1a139c05d015e098c15e80d7262609cc0018421220d09ce03382af04e50afe3ec829284c71334001805d057a0afc883845d08b612648859105221e057c2cd85c30546211440b8262857f134486184cd1006000a159c4cf09a20acc88942bd857a441c122805c857b01740ea8229220a502c88542b38666430a129c25310810ac6811843c855f4aa414a42ad8b9a1754887808f21e90aae196934e847341ec994404786861344023421f81b6014c08740938126036a078c0f10eb61bd2078c0f1055e3042078c2ab17d229cc37a8239174a304ca3187ed23ea1fc43cb83c301e22edc1568c010c2e4b2c065885f0246496c280821f093a130c1c78c0a855f1d6437a42ab8ea61bd211ccba517d21bd458d82ab182630043a78c1111b2518a078c1c1174a29cc5f494630fe61f143c687ed23ea1bd429a836101120e6c60787530eb2304c60883c30a9a188442f83b90a02044439f8bc70ca6493c06b80f101ee1dc40828687015e08e400881e117a50aae37a875918220e7c1e182ab0de90ab637a857318010aae1f188d918010a9e2f08628804f177c013410d8c9a148c0869042812310d404842a3886a17c214ac43509650a4e21a83fe851710d42004287886a13fa142c435083d09f621a841c84eb10d494e4273886a106a136c4350ad5098e21a84b080131134004425f8896002212dc4ad0011095e229800884a313d4004424f88860022126c4410011091621d8008847710dc004423588ae0022114c4510011087e1b0955480b710fc02d42178566085a056d0f90159086e349844484331d64016421787a209f2107c43105c5081e21882dc83ef0d841ae8357186907d62d7841083ab111c00441d18b26158c30a4113822617920d6c0cd0bc5069627d800883331bcc361418b89a2133c8714189a1be134c8c341738f7a0454032807f08d6014c00e80d5217a14d40df92db030e152c0b9871a830f04540b2870125b505ce36b8193084e13640d2843108ee1482045c08b001105ae3f28c9482ab12fc0fe412da5a204b40aa412589b2136c9ee410f824a043a0a3cfdb1fba1a1c7ef4127897e1264093412da5a21a1c3449196825345d417c8fd4824b05e43a4410d821a337a059c25701660ba480c410f8e9205cc0bb8f9a81fb0604abd40cd83020332075c0eb02e605f47d640f3a35e05fc85d40eba11205dc7d040db8e6611ac00440d98606100a066c1791f5902f6790899b019902ce08080ff1f1d02c68ba903d01fe062a032c4690c460022026c4650a120022016c02d004b051c0e880e080230ebc34a40098012375c00884ef1bb1004600880090eb21a0a008c009002232ec6ef800915a21a0c01280bd0eb6519c6ee4011801201345f2868300ca163400840658012377c01280bd0d0601345f285511bae00046db8d5d075a)) (q (ReplayFast.packedGroup 6 0xb40a7854b030e015c01b83b3048606fc0c6815304c206641ba81b3072a0a7400f81190275007e0168535031a125c00f41b3805a00dc0df8057030e053c0a982610a361b120a9c02d0a9614d40c6810f2ae212f445180e680c700b40df9349005a053c2a58057006e0ecc0df853524b64dfc20980630842153a0a7c02d030e015c0228037037e06e40b480df02a607240d9814f05362f841c78be282a7052c0d981cb02a61fa41e791f90fda073c56192011569073e0448c4511ca30d20e5c1c90396022462188e51cb1072e56088e515b907260e481cb14f629b42528a68839702245d08b9d094a2eaa0e4ca6b01122e7a0dcc753005906ce01d8faa830f00dc1b24057806e00ec0168037030e15341d985350f5601bc03a865100ad061e016854d0766090c0df8535031a0d9404d86792a9a1eac0378075093e0cfc250851d01be0a7c1ca86b7008d02fe3ad802c808b1d640164037805a1d640168045076645e405f85350086061c3cc80370e021d8a0c3c02d037e011496580df0366061c0af41b389de378a0c3c8e5044635fa0a6c14d00490116016818d04860f441d98143037e14d40dc80c500a2011402981b304fe4cac0c3871901b5071e2d58308830f014c022800f038e213c0c3871b03921de42ed82fc839354b49f241c7868e1c3410f41b987a20ecc0c681b90766063404f83d1071a4b5c36d41bba4b600b20dcc09f25ae0e341a041b38a7e070c31c89a4834f1c6408741a180062494110822d1f85065610192c90dd5061606d81b5225d05f614083fb01b500b601681c882bb0574a14415f89de03c20aec10302ee4082080d051020242aa08bc1bf0842246407a80f90362024408287cb2882079c0278608822737cc3ad86f0820b12f400f40c1846a08a47ed40b39fba095c8c440a184ae09140ea8ff2810b02147b582351d2d021612b82291d3500965698025010a1d4c579408581422ae410c8af1073e00940428a71040a2b1c1638363016647d440e931507a22aa43ad865903e502ce0508ab904322bc404281dd14e102860508af10eb20092050cad30ac62ba2042c0a1010a2bca050c02515a606fc52e80a106c22a0a050c3c30cee2ba2043c547008102163a9802480af00e404d84610dfa135441e82e70942037c0c4874305da1e6a01cc09b0c0219e422e81bf0e1a00e406f8553031100e6a2392eb0e724d6426a84bb01f607f4abb400ba6aa002a016c00d0395005e2a283c323de478200ac4ef01bd00360df802d02fa071c0d380150ea205f40df80150eae071c640802500060b7c0d982d5001a02bc0d0815f0c060f0c0c283dd01121fcc3c6810501ae05743e9912f084a4d5a00ac1bf02fa071c640800305be0b5400680c1018e067400b801501be00e40af874b010a0f4c119805702e900e60be81bf038e1d3400bcc8100060b7c0d983670fde221408981d10762021c0f5400d82fa06fc29c80b30db2045c0dc8017032a06e40df802503a640fc08b9073014205f40e38c810006068416f81b303761c648c4859d007202cc8558365276a037c0e785390db24ca4340875103b2057c8c881850dc61ea4151832f001a21020e9c11702fa06fc01281b9038e320400182df036606ec38c80170a7202cc36c81950ea2074c0af9041030a08940ae9036832b1d740ca925883a7045c0dc81bf034205f401281c71902000c16f81b303761c6407f907506ca4ed406f80170a7202cc36c93290d021d440ec815f20ee061437187af0ffe4c5c20390708377260c81e41b982fa071c0d3411782fa14e40d081d302fa20f40d88539038e02cc994906702e902ce0be81c7034206fc0128539031a0784203813d21a6046405982bb028a07dc0dc93dd265102ce0be81bf034207840cf81c70a7206349948407027a046408b90d325ae1014012862b03f614540dc81bb0482005c92e821d06a20d94059421d82620d2a0fdc02527ba1a8c0fbce8f1e56040c75641e1846e05f20e3c1bf02fa4b2c0658539031a514c429925905521d720d3c1a7057506860df80150317094406f4189831606220c2c6150b2626ec2f2417d82fa06120cad2652279015e33c805704dd06160df80df09de1c120bec1bf002900ee0fb803a82bf14942d381e10c9d05562989340829b096c1bd4125a33a00247f4410982123fd412791c48213002411d8ffc81cf137c386806481c7378c2968b6281ab152c9b6821d003d033ea7f83f2817719745be40b9873a0e6c1b740a98116096c08440a583223e42035c46f00d5027e12183d1205a183a048c46d2aee4ff4a23408783c2000a036c54b23f2113c40c4067894e134c26790ea80c71bcc2108dbf048e19d48f14061833a043a02fc1ed02a205541e4405b8512070201dc1c7188a0d4c61b403589021a7c06d4031a00a08ec7fd402f805e095c0ea8fd6805f3f6c0049180802f0514012400380063ed400b81772185005e0018fb502fa06048459103005e005c01d402f806a441c017910b099e00c200bc035220e00bc88590fd21ea17540018fb500c2005c8828009050a202491f932f2632444201dc0031f6a00d4883802f221643f487a85d500c2005c882800900b649bc266803a80b700d4883802f221643f487a85d500063ed40308017220a0024159803b850a202491f932f0e2e444201ac0031f6a259c774807f00ba) (q (ReplayFast.packedGroup 6 0x17a40018081006a4e6420392032856054410e808f20ca02040e0811b02320162019c061141a023c0408035273217a4001871920ca480c9b6846d041611c41b19271006603aa01ac08f00c20204001871924b24d5c06d4003811e000c01a8055817e1a5a01ac003011e01840e59259038e4f4c0a885ab00aa0874047936d20ca0f4404080350e1a011408f868b038213ac074849b10de500c304411f823a047c1a24055a6de023a001c055043a023c040806100064e649ab925880ab023c02a82108007086c001822d045e3f7210ec08f20ca28341c8421b8436000a047c153011e056210dcc271fa9085e6b4800d16b20e740dc8d99288a1fbc3ce86d11b0d028623180a083ef012c0fb92c284273b5413d410182023e6202cc17500b20392108c1cb1e2a06ea105c88102a60a940ac4209841a0f8a102c07f00c904e608c81392562012c0dd41fba60a05420fbc13902a102de5788cdd016e2dfa0f5ca0d0a41057e2a1815e83cf4f7420a41e1972213bc5c440ffa15603fc82841dd80c212220eccfdb046246220eac00102a107469aa81ba821301240844181859e3fa2004c18103aa00248044181830207440ee80d50396013c94181d883bb07440ee8257239507760e88181243e076612b91d683a306047fc900d0b5e10342d794f701a9060611a82292011025606a8151009e4d9c2be857907b100c6018809b012a476411a900a812b08a412b900e806309440e8803108da1c6406f842d012a16ac2d781c880631c64018409583b200c6018824f030246aa018c0951fe200c40bf820b1f4d076643f93d303a20c2404a8061016a13640d6810f03aa095c2098ffa812b07440ec9355012a01240dd41d984a201c403a802683a3026c0e8921f03b1074690f81d083b33fec0ea900a83a3095c00491cc822f02e475740338452095c01940d99d1a1c0c0b240cd875a0362037c06f03b2487c0e8409d817e0532037c06f0136446c06d406f941a01bc00085ab0d3e011438c86470436183488d809b013a045c9e9852109b2053406641d9839e18c403241d181360282084d31d02a5028605081088387008c0e182c282ab06d443080c302a9073e0e88229039d07460e8824503aa471a0e8c1d12391074e0228afa83a308ec8e841cf849a097c8e2419380c2064c910406da3ea4c54329806c808f2fcc0238bee824b042c3f64117824a075412b8fe4805b045c0164105820a00b20aac1550059072e3e5802c807300e4016406d80da00b202fc05f005905ce0b9802c83934f0c016415182a200b20dfc2fb005906ce24e802c830f17d4016417d8b1a00b20acc3c90059054e443802c829f264c01641438b9e00b209dc6350059042e32f802c81f745e401640e9a88600b206ad4410059027e967802c80fb490c01640738a9600b2037c5690059018e29a802c80c314c40164051882e37da023c061178201440234061805a1534030842101da19d48ea81fd048e101401b406194da018402d8bb080c300b412d83a90c42022c078852b05fe1cc4329888b29b6510a028c02d110a1a0439b872b0bea2c5407891df179a14ac53682830cb2014412d828905fe2ec2028c02d12324ef4028944128f21a2c0ce82b700de01dc0ba4051805a24649de80ed0842063483d87b301224ff494692cb00ee05942d082ab02e5011e01685310e562f0432c83cd0e6e1a0444a885d2ac2477439d85170a7a140436e804707d21084076944701f61d9c8ea932904720e1c3d984d50ded011e536825b05fe1a345d8861728f2070201dc07d0c91007e01685350f5500160168535031a06fc12183b3003e014403187ab000a45e4085803b07a2050c10982cd02b20e5428d938b064e1e2403e839306fd00ee1b2816900c1001601685350766018c3d5801f00760d9401683b3048606341958213037e4d242188005031a090c1e883b30286085c13f8387041216d406d403b805a06fc028806325b614d41d987ab003e090c0c6804700760f440a1821300e60cdc3b5810b013e05f413f409f805a14d40c6807d00461834260825480fb16ac2d9871a80e70e340028431068a1c34000846b076616d402b827e808f00b40df805100c64b6c29a83b30f56037c00f8243031a011c2a6936d11020f440a1934902fa09dc13f920505321f0c251809f0c1a091c10f4047808e179c99b83371e7e134476c4063874600b400f807300fa08441b283b3037e015c8bc4051805a007c1d981bf0a6a01448bc8043262e018c108807d06ca015a031c02d02161e6425e80d480a30e8c031813d005a06340df83b3003e018c085813b052e152c074824300a209fc0a7925d0dfe146c39380d509c6137c995832f038e1c6a0a7c02d0a9603a49028299066a0974251413b8766090c09d40e98bce1c0499b4063803e006c25e811500c64cdc380802d0a96138a031c02d0a96179c2f484e880af4d2408740378842118200fc02d00ae061c031875b07664b2c8bc801f029e00dc01d80e902a643e40a6812482a71c3439c40e9805a14d402192cb01b60194210840e80c700b40c380e90a361c9c3948001048e05cc03140e9805a00dc0df870b005a053c2a580370766090c0c6819906ea0e540748063805a061c02b814f0a96138c38683b3048606fc9a4806301b6087c0be859081d3007c1d98243023204ec14f80e8803f) (ReplayFast.packedGroup 6 0x1b60c6806c8123076c002408580a6069a014c70d0df90096014802480db40b4002406b890e01ac03e405b824e025a014c1b9005100d60618387019a0072014c05b017e00d404281ab023e0f0c0f980e1012200a43f6806d01e209e40228a78812306ac1e18a67151e042c3bd405b806a021408f80e1017e06ac1e181f304322a741f187ed00da03c453c827914cd00d60488085023e038402d81c10356139c429947901e229e430b803480b7021402d409183560d341ab80bf010a03840e092cb019651e40db81bb0c6606fc0d9875f01221e1c0b94085941a0384030818f001a11b4016817d0b0212ec25e813902860d340de808502a603d40f4809501d906f605f82b701ca03740388095252d050e0d5811f078606f433b814303a506f6006800314a9047e02281ab023e03840068afd14ca1b44313879d037a1fbc1f68ace823f2bf408f81cd153e02fc0f981ab04f207120e6cafd0382214c58881ab023e14ac42f81c78c2e51e20e2c04516210386070800303ad070e20281ca836f0634001800503b629f20d5c00314fd06a61d793ac834328341c683168337244c0dd4081817e02020cac359032902d603080b4832311840e7418b817e32220c2c06123cd05e605f8ba882ef02fc643416d817e315a066c1910199057605f82ba8087018c0214127817e0ae208fc11f079e0f0456e411f94da0f0c53d40d18ac6239407840cf81a20092043c0bf06f601046048c070a8a521496c839f02221fbc36e8bc5110a0f1404391df17a101060228040807b00340c780450372033c01e84ef024d033e2778e34807b01141c080bf06f606e401e852b0ac605548ab814d0fde1e74132811f16a100f64fd8e3716f21f7401e8c68810f009402280f1015238d2020c0411812021c6de40418a8a033c1cf8c07008236ea067c545099a05c410680cf0e962f6a0aac3c3004a06e405f80450d4a2e041bd8e4b28ce337c82381db1b0105361f1920123ca0e7405c8b5103b62d720a4c1b9170205248fa91f916c606e45c083c3029a03e405581a516f105365b183c3063e2c620a4c141285601b458c41259bc60f3c00a82db0349038e5b18d15197a009411e80d101c6066a076c15908da283424f806100ca02842eb85af00f6008c9808488815306a40dc8045017e0f040a4839f029a049472e90811c6e1fb43f787f323f21e343b7882f01be061c5c480a90ca603b448c825b05121a343108ce681db035c24c81ab02824da2054c0e901da035c054414d81e201ce1cf90810fda47e441780df00e650ec28c91f5262a194c40c80d7289105260a48357029a396c10a8e5c829b0d5c1b38041038a1fbc2808e5f110a0dac8fb8ce70c2e38dc06a818701962e22092cdc51b860e7c84081251b65049e1f78e3716f2378c1ce8016824319e42a940c980c601d43d540ad89aa0192008c063002102ae3df951e80f302ac15d405d814e011403c870f015a036c07589af00ba1c3c053804500f2015405f8fad21da43c487f82310b3a17140eb8a3f10864d243d8815d205620a2056c4d302ee402a055c0050571029e02a84210399015638c80550136019202ac05503150216030842b085a18241c380c90911013e28e851f0a3211fc046804f014d01a66d2814917e5015605f871900aa01cc030809b010a036c0008201085a054421584bd09761364055806926521a2c02781c126ce50ac8d840ab88da018406d84a300f64dfc00982bb00b101ee02781fe80ab026c05f806f00121c6406d86ef029a011402a836326da02ac360812080ab1c641b2807b05760ae4909805480f7002406d86ef029a01ec0568120823f076c1b740cd8e4e12fc0a840c182720542052c07702a5027e4278167013e0292059d17502f24382025c04b08a9028e98e809580920742047c0cb0025020615d818880f7076402e4055800a0702026cfd9099e3f8a01ac36724160df2015c0730dee10a4218861c8027018401183871269003e1358269090d000e01a804d0026003c2129367006a0134009807b01d2212c02a800f084a00ac034842f006610b400185bd1d0a0252034c5b5063100ae2be93668027283401a804d00aa11b4030801308461014203802b00d20ae415d80810b16163c10786b11d1a078a040c023070e092a034c04d006a0154009842300664f4c0a8806902320474425817480d3013401a80550026101c001884b22920614304816d0b62070202fc4ab232100ae026803500aa212c001805f005618f40c2402b941a00d402680550026000c425805f080e11b403093d30846101401586b10066054435a8e8d003a0554897402b805607e4353405f809a00d402a8013084600cc0308407080a11b4351869d265203a405193d3003a054425f812703860ad2009c001006a0134425808502a2017c03480952916004c8e7406989b202fc15c82bb2856016a02fc035009a212c02cc0c10165013601a806124b209cc06d821100c249640e580350006176c34f871927ca117403481a0806b01840a98159009a072c92c80350b52406c231404d82a640a403093d302b2054c00180650d321c4c2d785d70c0a10c40dc8719080e017c15c87b30cfe06849948613100a0a040aa944b038207dc0db80f5019900d60a9806124b2406c0264003a7a6023c2f48035000600ce21884050001000e047803320ca)))) (q (q (ReplayFast.packedGroup 6 0x70401d8009001e004400b80db0336064200bc0110512005c425815d00b1005e08480648023006c02680170046015c2128479031a018c008802108b636fc211803302a213049e380e10e35004623c8481080a101c22d8045031a018c015801102961c6c2ec8119006618cc0fd805f82ba037202bc04d01b601d49ab81ba8047008c00d80a70e1e005c026804501be01e41b28057026a019c02f80c70902024a02fc05f00c603ec3bb87cf012a41940dd937f03fa116c0a3406780be067486981070eee126404a814680af0ecc06592cb000a03243af81068047006c0538715002e0134022825901261014038814f213604cc0118135084a046c093828c8047130403685dc802f013400d80450372005c02b80230e2a029c033825901260354038c3af00c64d24065847b036a047c183406781be000c1b387ed23f2019c32980d5019632ac278882f1755019e03c812c80af06e402b862f0e2a1c3c746806705e2121ca7686bb080e04f41bc80fa80cf109434540578b16161405680d5084a0334063811a802f006c02281b9031a018c1a680230afa162c0b780df28f203540d193492a0a32ac00b871b08da038200bc6dd0262005c38e4023809a006c0e1842300460614237845b00ae0772026c0650dfa20f40a9400f8076070400d87190e1a1c4c02686010bfa019c27280df0102062406592cb011e049c00282cb05d602fc007406788ba11640dd801b0e32015a026c03b0382006c3868171009a019c04c819a80cf00ec0e0801b02e21c640d6404d80ce009a00dc18d00360004026807f00e2073c47b806480e306340ea851900ee0264038935500f901de03f804501420a240ac815310de01dc03d80d480ff00040c6807f0f8e13640a8407f8002013608e81508037011400d804d022a0474965807f01b601942028dbf02d201b4098809f014901b60c680630e5201b204fc0af013d02960c6871b0a1e054204fc71504ce057401185e1025901fe33c804c80db11bc0f5404d803600d40b3804d08421bf426a404d806a036c03286f7080e13640198177003900d6038820480371c6438986010bfa00d422c845f080e006c073810b023a023c0ae8805014a05940d4813d01c9006e01a85fd0c0210c4389870d009a006c74683a7013d01362fe8601086205a403580df006a117c22c870d0e32409c0838129269201340bd810080d7049c036815c806b01ac090803480d717f430084310e261c34022806300fe03cc06c8387048e01ac237813f0d1503ce2148071014101fe389870d030a0724123935900fe036201ac6010bfa10c4022846300fe06ec0e593d302a20474260858b026a03cc01a40bf9d120c6a054c6010bfa10c4133824708e64f4c0f540258152009203cc0bf00f1013e506804e831728340f34179817e084a04fca0d013d05de506819281ff03fc01240e7941a039a058c0b10049043605f810c82030404012417184b600920b7ca0d0331022e045802482d705ac01240bb817e02ea0b1c0bf0bdd056e05f81be825304a4012414b941a41e20a2c0bf0a45050e05f83e8827f28342384135817e0dc2092c0bf100d047e50682c88233283411f410b941a4752083c1450049040ea0c802481ef519c01240f3817e500a076ca0d0c2103ae05f930881c3283435840c5817e39c2061c0bf1aa102d605f8e5c815f02fc32440ad817e19fa04bc0bf0c9902260448024812b040c0124091817e159a041c0bf1cb501ce05f8b8680bb02fc09f4051817e2e5a023c0bf056d00ee05f837b0372002401d8003008a062c0398176807700540018178802b02fc1bd4013831a0242004c009017e2fbc0dc8e070026139c06f84ef1be5004e05f81a51be500260048be7001202fc0dc804517e2011c00a80f0801307040048013012e0094339803b09ce037c2778d16807711b40318055051206f40ce81ee802706e46f680250ce63452004c0090372014401281b904b6004c27380948027037c005c00309de314a004c1c10016002406f805d08da052ca8d865301d2056406b80f704a218b4211811b004a28342368549079e063403187b5020e020c05781bb01aa4dfc01981e7013e04640754009802601740c68063001200ec25e80ad09ca511c21680550d16046c0dd81b3009205ba056c6dd09ae0f2c860403b941a138c36e90c101ae11b419f858080130504a8d89a90ca61eb444d94370dba002401d84bd25d612f40c68001016900eeab880e8801305044d487ad113650dc36e816302b61a2c2738063008a002430b93288017025c02e400980aa00240cf815d01360392004c0bf00aa018c00580fb001200ec30681ee812f06e404ac00318b101a606f84ef1bed004e00981c700bb06e4028c1251bd9004e002818d03b6017450682592596032c028809502d2431426a80691f62039c05085af00260bc42fe91ce812b283412c83b3035a20f4064865080a306e438c8069014e037c277805080d34314056405d800a06340ed805d269201a4037805501e501a606281b900d202540b4842124fe119a04ad0ef04e24382034c06909ce05c202ec1b9141a00141d980fb026604d40f6818d03b601740b49581218a4a44073405d800a08640c681db012a06b438c805c812b283405f8005076603ec099813503da090c0c6809b01921d5419f84af053e037c148941300cd) (ReplayFast.packedGroup 5 0x4cea012c09d011601547f481ad0362442412881a5006222f406f8fcb02c20c3c6d94023831e030200ec0550002063c007809d02a2005c08781b102a603a426c82a6802f005c425819a802f054c07a80a2801f015404d8016800f06e400280070842007c0a181b101ea03bc08280290039001e002800d01be003c003802189de2d92003c0df00d2001c00a800302d9001e0228007002713bc6fa40078026345432c9561112a1e744428bdd224a357c35e800718a206546ce4013800604ec8fa95611859003e06f800f073a004c0108545288a04443f7879d0da21fbc01181871a5d008e0228d3e80430e7402280211aa61cb43f7879d0da2397a010c39d0a5e411c0108d8106da34dc1d683e30fde1fcc24187c51b7a0fc40938c73035e022410184388043000c0c387ef24e630ca009c0450026031406192730fde061c00a4013873a0114a2287ef002a1e740c386d10105003e002800d001e2e040018b28801f001406f8545001a0114009802100a2024401186bd000e003c02e4023a99614ac039402181be151401087ed23ea00348ee8b4700062c72010c045001a518ca428b26803f511c0d8814280370f0ca2285450651005e045818080270d5c097401186ae2e040f28e36801f158c03987dd0169002611e865923ea1f44ab0873b051e037c36e80d70e710016008800f001201140dc8005069a004c05380df0c86021a009c71900aa004c204801e80271c6402a834d008a13546df80df270a190c00d40058022003c01d800502e2022c207805300920602002c1c1001e004400b80050c02117c0428414800b003c00880090076070400b81b9008a00140ce819f287e014c38d84150dba15f42bc857b0b6a00840098126804321840bc812d0ca6083418682090fda1fbc8fa88850e76051409b8e4a80270084383801302b9001643080630372063408780dd00921e6c3c593170afa15e42bd871b060a0084383878501f6049c00292df135a023402781a080430cfc35c82a10159005e0dc8017006a05cc00f85b90e36008417681650cf236fa010c71b006a1c040b3867901ca05740098126803f1e6c20a8dbf109d005e22c845f002e03940ae804308cd005e22f845900a6119a008c1c1001e002400b8011003e064406d807501264d84021805e803f004400b834d014e037c0c880db00ea007c1cb815e8023005c06d8011006e048200dcbd101a2301a00bc011037218042fe8431002e02843868679007201ac0209581004d005e00886010bfa10c40dc806308ba0114a96801701be021c020864300d603f200bc71308ba54b40b487c7023a02a2008c045034a03c40128e34801f)) (q (ReplayFast.packedGroup 4 0x3a4022802d0846194c33a80df000e002c004801300360e641cf82168027322c594803f188500260f88206800f0014000817d005a037c0038013001213bc089401389de32fa004c02d01be0034010802d01be011407b8012800f003407c80e90ca605f401680df037202e400d8007001213bc673400982fa00b40dc800d03c2011400180f71915001e27780b4800300140068001008e001c00481b9002e00740258018803b00b4030800d031e06c405e815301d2055c21180eb015a2674076401989ee4d5c0ba4017837201840228047001a063c06a81bb26fe04940ad8163080e10c40ac81b10316212c09c81748013001c02280050002011c00680d3012e005c0918009208606e405d814518ea065c3ce87ef288a00540ef8dea8013011406780b702d60e0400a83bf0e5a1fb43f7879d0fc20dbc00481b91701005e00680d3008e005c06e8019036203fc80e4017869a011400680d3008e06e4086801701be151438c8015012e011c0968653022e37ac0ef80e2803303740a0817f0161005e0dc801f02861c3c0d880dc800f00040238055000e02748ba817f011602cc85593751fb5001e02a80050002011c00b802f00b216bc20980e4800300140038001001a0074011806f004a006403281f50141006699d801900b655ca012c02500ea) (q (ReplayFast.packedGroup 3 0x37c90986a5029a1fc43cb83f10011002e00381a51bc50026045942b0282060c091800e800f03e4006818f008a001c005803d01be484c00483c3029a47b4055400b802a37ac65e8b6303be040a003c00d000e002490980df037200f46f64009837237b40088dbc800f011407c800d000e002c6f59463007a0f0c004400b801a001c0058b6328c600f43f6814901bd002e297942b0282001c0448587031e002c6af81db07e21e540958de2801703e40c79463007a0554004c7ed01be47d40554007808a063c5908c71000e30ec0ed8c5107e2079463440078fba3142001c005000206e41eb80f9001a063c001817d02a6) (ReplayFast.packedGroup 0 0x5031e003400081b90006001c04e800b007a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34834 : (runProg 6 (evenMask 217) (s34834,get4 s34834 0) p34834).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H4_R1_H3_R1_H1_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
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
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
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
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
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
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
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
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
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
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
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
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2635 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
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
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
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
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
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
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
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
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3939 := (m.poolC true [37] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4165 := (m.poolC true [13, 42] [16] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4311 := (m.poolC true [19, 62] [32] 0 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4597 := (m.poolC true [37, 42] [16] 0 0 (by decide))
  have Z4601 := (m.poolC true [37, 47] [16] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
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
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [12, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [23] [12, 60] 0 1 (by decide))
  have Z5938 := (m.poolC false [54] [12, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [12, 60] 0 1 (by decide))
  have Z5946 := (m.poolC false [58] [12, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5981 := (m.poolC false [3, 23] [12] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6057 := (m.poolC false [5, 27] [12] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6353 := (m.poolC false [17, 23] [12] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6401 := (m.poolC false [18, 23] [12] 0 0 (by decide))
  have Z6403 := (m.poolC false [18, 23] [60] 0 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 27] [12] 0 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6477 := (m.poolC false [23, 54] [12] 0 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6485 := (m.poolC false [23, 58] [12] 0 0 (by decide))
  have Z6487 := (m.poolC false [23, 58] [60] 0 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 58] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h12 h24 h38 h44 h64 h72 h76 h80 h84 h96 h103 h104 h106 h124 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u108 := (R u44 Z2242 44)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s34834 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3637,Z6851,(R u1 Z3 1)⟩,⟨Z936,(R Z4597 u38 38),Z936,Z936⟩,⟨(R Z1735 u38 38),(R (R Z5278 u38 38) u106 106),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u124 Z2668 124),(R Z5743 u96 96),(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨(R u65 Z130 65),Z3868,Z7165,(R u65 Z130 65)⟩,⟨Z1147,(R (R Z4789 u72 72) u84 84),Z1147,Z1147⟩,⟨Z1969,(R Z5408 u84 84),Z1969,Z1969⟩,⟨Z2840,Z5964,Z2840,Z2840⟩⟩,⟨⟨Z360,Z4187,Z7496,Z360⟩,⟨Z1355,(R Z4890 u72 72),Z1355,Z1355⟩,⟨(R u45 Z2297 45),Z5516,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u124 Z3035 124),Z6392,(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨(R u44 (R u12 Z585 12) 44),Z4402,(R (R Z7644 u24 24) u104 104),(R u44 (R u12 Z585 12) 44)⟩,⟨(R u93 Z1489 93),(R Z5164 u38 38),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u113 Z2510 113),(R Z5624 u38 38),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3373,Z6680,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3733,(R Z6920 u24 24),(R u65 Z28 65)⟩,⟨Z991,(R Z4658 u106 106),Z991,Z991⟩,⟨(R u103 Z1796 103),Z5306,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨Z2749,Z5778,Z2749,Z2749⟩⟩,⟨⟨(R u1 Z195 1),(R Z3939 u38 38),Z7218,(R u1 Z195 1)⟩,⟨Z1184,(R Z4813 u72 72),Z1184,Z1184⟩,⟨(R (R u103 Z2026 103) u104 104),Z5430,(R (R u103 Z2026 103) u104 104),(R (R u103 Z2026 103) u104 104)⟩,⟨Z2879,Z6016,Z2879,Z2879⟩⟩,⟨⟨Z455,Z4234,Z7520,Z455⟩,⟨Z1383,(R (R Z5079 u38 38) u84 84),Z1383,Z1383⟩,⟨(R u109 Z2328 109),(R Z5541 u96 96),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z6449 u24 24),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R u80 Z710 80),(R Z4470 u96 96),Z7693,(R u80 Z710 80)⟩,⟨(R u29 Z1505 29),(R (R Z5197 u84 84) u96 96),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u49 Z2528 49),(R Z5658 u96 96),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3455,(R Z6756 u104 104),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3793,(R Z6976 u24 24),(R u1 Z45 1)⟩,⟨Z1065,Z4702,Z1065,Z1065⟩,⟨(R u44 Z1826 44),(R Z5348 u84 84),(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨Z2778,(R Z5807 u38 38),Z2778,Z2778⟩⟩,⟨⟨Z282,(R Z4026 u72 72),Z7307,Z282⟩,⟨(R u29 Z1266 29),(R Z4837 u72 72),(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨(R Z2133 u106 106),(R Z5458 u96 96),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z2953,Z6148,Z2953,Z2953⟩⟩,⟨⟨Z512,(R (R Z4277 u38 38) u84 84),(R Z7567 u24 24),Z512⟩,⟨Z1407,Z5101,Z1407,Z1407⟩,⟨(R u45 Z2385 45),(R Z5571 u106 106),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3237,(R Z6504 u104 104),Z3237,Z3237⟩⟩,⟨⟨(R (R u80 (R (R Z824 u72 72) u76 76) 80) u96 96),(R (R Z4526 u96 96) u106 106),Z7728,(R (R u80 (R (R Z824 u72 72) u76 76) 80) u96 96)⟩,⟨(R u29 Z1556 29),(R Z5224 u96 96),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨Z2575,(R Z5689 u106 106),Z2575,Z2575⟩,⟨Z3508,Z6804,Z3508,Z3508⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3830,Z7089,(R u1 Z92 1)⟩,⟨Z1124,(R Z4763 u72 72),Z1124,Z1124⟩,⟨(R (R Z1865 u104 104) u108 108),(R Z5377 u84 84),(R (R Z1865 u104 104) u108 108),(R (R Z1865 u104 104) u108 108)⟩,⟨(R Z2810 u39 39),Z5853,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨Z317,(R Z4147 u96 96),(R (R Z7335 u24 24) u104 104),Z317⟩,⟨Z1328,(R (R Z4861 u72 72) u106 106),Z1328,Z1328⟩,⟨(R Z2237 u108 108),(R Z5488 u106 106),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3012,Z6280,Z3012,Z3012⟩⟩,⟨⟨Z557,(R Z4342 u106 106),Z7588,Z557⟩,⟨(R u12 Z1430 12),(R Z5138 u96 96),(R u12 Z1430 12),(R u12 Z1430 12)⟩,⟨(R u44 Z2440 44),(R (R Z5601 u96 96) u106 106),(R u44 Z2440 44),(R u44 Z2440 44)⟩,⟨Z3318,Z6580,Z3318,Z3318⟩⟩,⟨⟨Z894,(R Z4556 u38 38),Z7846,Z894⟩,⟨(R (R Z1629 u16 16) u64 64),Z5256,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u113 Z2613 113),(R Z5716 u96 96),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3578,(R Z6826 u24 24),Z3578,Z3578⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3644,(R Z6858 u104 104),(R u1 Z11 1)⟩,⟨Z958,(R Z4604 u38 38),Z958,Z958⟩,⟨Z1754,(R Z5284 u38 38),Z1754,Z1754⟩,⟨(R u49 Z2694 49),(R (R Z5754 u38 38) u106 106),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u12 Z158 12),Z3876,(R Z7180 u104 104),(R u12 Z158 12)⟩,⟨Z1167,(R (R Z4794 u72 72) u84 84),Z1167,Z1167⟩,⟨(R Z1974 u104 104),(R Z5414 u84 84),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2852,Z5978,Z2852,Z2852⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z4202,(R (R Z7504 u24 24) u104 104),(R (R Z378 u16 16) u24 24)⟩,⟨Z1359,(R Z4896 u72 72),Z1359,Z1359⟩,⟨(R u109 Z2313 109),Z5522,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u128 (R u124 Z3079 124) 128),(R Z6404 u24 24),(R u128 (R u124 Z3079 124) 128),(R u128 (R u124 Z3079 124) 128)⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z4418,(R (R Z7661 u24 24) u104 104),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u93 Z1493 93),(R Z5177 u106 106),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u113 Z2514 113),(R Z5637 u106 106),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3385,Z6696,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3756,Z6949,(R u65 Z32 65)⟩,⟨Z998,(R Z4670 u106 106),Z998,Z998⟩,⟨Z1800,(R Z5323 u84 84),Z1800,Z1800⟩,⟨Z2762,Z5784,Z2762,Z2762⟩⟩,⟨⟨(R u65 Z232 65),(R Z3983 u72 72),(R Z7228 u24 24),(R u65 Z232 65)⟩,⟨Z1196,(R (R Z4817 u38 38) u72 72),Z1196,Z1196⟩,⟨Z2047,Z5439,Z2047,Z2047⟩,⟨Z2893,Z6048,Z2893,Z2893⟩⟩,⟨⟨(R u12 Z471 12),Z4246,Z7526,(R u12 Z471 12)⟩,⟨Z1389,(R Z5087 u84 84),Z1389,Z1389⟩,⟨(R u45 Z2333 45),Z5546,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z6460 u24 24),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z724,Z4493,Z7701,Z724⟩,⟨(R u29 Z1509 29),(R Z5204 u84 84),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u49 Z2532 49),(R Z5665 u106 106),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3462,(R Z6767 u24 24),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3799,Z6989,(R u65 Z65 65)⟩,⟨(R u93 Z1082 93),Z4707,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1830,(R (R Z5354 u38 38) u84 84),Z1830,Z1830⟩,⟨Z2782,(R Z5813 u38 38),Z2782,Z2782⟩⟩,⟨⟨Z292,(R Z4032 u72 72),Z7311,Z292⟩,⟨(R u93 Z1286 93),(R Z4843 u72 72),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2156,(R Z5464 u38 38),Z2156,Z2156⟩,⟨(R Z2968 u60 60),(R Z6188 u24 24),(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩,⟨⟨(R u12 Z518 12),(R Z4290 u84 84),(R Z7572 u24 24),(R u12 Z518 12)⟩,⟨Z1411,(R Z5108 u106 106),Z1411,Z1411⟩,⟨(R u45 Z2398 45),Z5576,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨(R u128 Z3246 128),Z6524,(R u128 Z3246 128),(R u128 Z3246 128)⟩⟩,⟨⟨(R (R u80 (R (R Z828 u72 72) u76 76) 80) u96 96),(R Z4531 u96 96),(R Z7742 u104 104),(R (R u80 (R (R Z828 u72 72) u76 76) 80) u96 96)⟩,⟨(R u29 Z1566 29),Z5229,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u49 Z2579 49),Z5694,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3524,Z6809,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3845,Z7093,(R u1 Z102 1)⟩,⟨Z1133,(R Z4771 u72 72),Z1133,Z1133⟩,⟨(R (R Z1869 u104 104) u108 108),(R (R (R Z5383 u38 38) u84 84) u106 106),(R (R Z1869 u104 104) u108 108),(R (R Z1869 u104 104) u108 108)⟩,⟨(R u103 Z2819 103),Z5859,(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨(R Z325 u39 39),(R Z4155 u38 38),Z7351,(R Z325 u39 39)⟩,⟨Z1337,(R (R (R Z4869 u38 38) u72 72) u106 106),Z1337,Z1337⟩,⟨Z2241,Z5494,Z2241,Z2241⟩,⟨(R Z3020 u60 60),(R Z6354 u24 24),(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨(R Z561 u76 76),Z4352,Z7602,(R Z561 u76 76)⟩,⟨(R u29 Z1469 29),(R Z5143 u96 96),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u128 (R u80 Z2477 80) 128),(R Z5606 u96 96),(R u128 (R u80 Z2477 80) 128),(R u128 (R u80 Z2477 80) 128)⟩,⟨Z3326,Z6596,Z3326,Z3326⟩⟩,⟨⟨Z906,Z4568,Z906,Z906⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5261 u96 96) u106 106),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2617 113),(R (R Z5721 u38 38) u96 96),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3596,(R Z6831 u104 104),Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3651,Z6876,(R u65 Z20 65)⟩,⟨Z979,(R Z4618 u38 38),Z979,Z979⟩,⟨Z1761,(R Z5296 u106 106),Z1761,Z1761⟩,⟨(R u113 Z2719 113),(R Z5759 u38 38),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z164,Z3880,Z7206,Z164⟩,⟨(R Z1173 u24 24),(R (R Z4802 u72 72) u96 96),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R u103 Z2016 103),(R Z5420 u96 96),(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R (R Z2866 u24 24) u64 64),Z5988,(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩⟩,⟨⟨(R u1 Z420 1),Z4215,(R Z7509 u24 24),(R u1 Z420 1)⟩,⟨Z1370,(R Z4903 u72 72),Z1370,Z1370⟩,⟨(R u109 Z2318 109),Z5528,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u124 Z3087 124),Z6416,(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4442 u106 106),(R (R Z7665 u24 24) u104 104),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1497 93),Z5182,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u113 Z2519 113),Z5645,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3403,(R Z6736 u24 24),Z3403,Z3403⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3763,Z6955,(R u1 Z37 1)⟩,⟨Z1005,Z4676,Z1005,Z1005⟩,⟨Z1811,(R Z5335 u84 84),Z1811,Z1811⟩,⟨Z2769,(R (R Z5797 u38 38) u106 106),Z2769,Z2769⟩⟩,⟨⟨Z250,(R (R Z4006 u72 72) u96 96),Z7238,Z250⟩,⟨Z1200,(R Z4822 u72 72),Z1200,Z1200⟩,⟨(R (R Z2051 u38 38) u39 39),Z5448,(R (R Z2051 u38 38) u39 39),(R (R Z2051 u38 38) u39 39)⟩,⟨(R u113 Z2927 113),(R Z6072 u104 104),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z478,(R Z4254 u84 84),(R Z7531 u104 104),Z478⟩,⟨Z1395,(R Z5091 u96 96),Z1395,Z1395⟩,⟨(R u109 Z2357 109),(R Z5553 u38 38),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R Z3182 u64 64),(R Z6477 u24 24),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u80 Z755 80),Z4498,(R Z7708 u104 104),(R u80 Z755 80)⟩,⟨(R u93 Z1533 93),(R Z5211 u96 96),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2552 113),Z5671,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3489,Z6777,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3813,(R Z7041 u24 24),(R u65 Z69 65)⟩,⟨Z1102,Z4730,Z1102,Z1102⟩,⟨(R u44 Z1835 44),(R (R (R Z5364 u38 38) u84 84) u96 96),(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨Z2786,(R Z5841 u106 106),Z2786,Z2786⟩⟩,⟨⟨(R Z296 u72 72),(R Z4047 u72 72),Z7316,(R Z296 u72 72)⟩,⟨(R u93 Z1299 93),(R (R Z4849 u72 72) u96 96),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u44 Z2198 44),Z5471,(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨Z2979,(R Z6204 u104 104),Z2979,Z2979⟩⟩,⟨⟨Z524,(R Z4298 u84 84),(R Z7576 u24 24),Z524⟩,⟨Z1415,(R Z5118 u38 38),Z1415,Z1415⟩,⟨(R u109 Z2412 109),Z5583,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨(R u128 (R u124 Z3295 124) 128),Z6536,(R u128 (R u124 Z3295 124) 128),(R u128 (R u124 Z3295 124) 128)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4536 u96 96),(R Z7770 u104 104),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1590 93),(R Z5238 u38 38),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2589 49),Z5703,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3536,Z6815,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3850,(R Z7108 u24 24),(R u65 Z116 65)⟩,⟨Z1137,(R (R Z4775 u38 38) u72 72),Z1137,Z1137⟩,⟨(R u109 Z1906 109),(R (R Z5388 u38 38) u84 84),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u103 Z2827 103),Z5871,(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨(R u103 Z342 103),Z4167,(R Z7375 u104 104),(R u103 Z342 103)⟩,⟨Z1344,(R (R Z4874 u38 38) u72 72),Z1344,Z1344⟩,⟨(R u44 Z2247 44),Z5499,(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨(R u124 Z3026 124),Z6364,(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨(R u12 Z568 12),Z4374,(R Z7633 u24 24),(R u12 Z568 12)⟩,⟨(R u29 Z1474 29),Z5152,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u49 Z2493 49),Z5612,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3337,(R Z6616 u104 104),Z3337,Z3337⟩⟩,⟨⟨Z927,Z4575,Z927,Z927⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5266 u96 96),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R Z2649 u60 60),(R (R Z5733 u96 96) u106 106),(R Z2649 u60 60),(R Z2649 u60 60)⟩,⟨Z3616,Z6837,Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3694,Z6890,(R u65 Z24 65)⟩,⟨(R Z984 u84 84),(R Z4651 u106 106),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R Z1786 u39 39),Z5301,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨Z2736,(R Z5770 u106 106),Z2736,Z2736⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),Z3884,Z7212,(R (R Z191 u76 76) u84 84)⟩,⟨Z1180,(R Z4808 u72 72),Z1180,Z1180⟩,⟨(R u103 Z2022 103),Z5425,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u128 Z2871 128),(R Z6000 u104 104),(R u128 Z2871 128),(R u128 Z2871 128)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4220 u38 38),(R Z7514 u104 104),(R u65 Z441 65)⟩,⟨Z1378,(R Z5064 u38 38),Z1378,Z1378⟩,⟨(R u109 Z2322 109),(R Z5536 u96 96),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u128 (R u124 Z3096 124) 128),Z6432,(R u128 (R u124 Z3096 124) 128),(R u128 (R u124 Z3096 124) 128)⟩⟩,⟨⟨(R Z694 u16 16),Z4452,(R Z7680 u24 24),(R Z694 u16 16)⟩,⟨(R u29 Z1501 29),Z5189,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u49 Z2524 49),Z5652,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3437,(R Z6752 u24 24),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3769,Z6960,(R u1 Z41 1)⟩,⟨(R Z1015 u24 24),Z4691,(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨Z1821,(R Z5342 u84 84),Z1821,Z1821⟩,⟨Z2773,(R Z5802 u38 38),Z2773,Z2773⟩⟩,⟨⟨Z268,(R (R Z4022 u72 72) u106 106),Z7246,Z268⟩,⟨(R (R (R Z1252 u72 72) u84 84) u96 96),(R (R Z4829 u38 38) u72 72),(R (R (R Z1252 u72 72) u84 84) u96 96),(R (R (R Z1252 u72 72) u84 84) u96 96)⟩,⟨(R u45 Z2090 45),Z5453,(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨(R u113 Z2939 113),Z6116,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R (R Z4272 u84 84) u96 96),(R Z7542 u104 104),(R (R Z507 u76 76) u106 106)⟩,⟨Z1402,Z5096,Z1402,Z1402⟩,⟨(R u109 Z2364 109),(R Z5566 u106 106),(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3229,(R Z6487 u24 24),Z3229,Z3229⟩⟩,⟨⟨(R u80 Z759 80),(R Z4515 u96 96),Z7723,(R u80 Z759 80)⟩,⟨(R Z1552 u96 96),Z5216,(R Z1552 u96 96),(R Z1552 u96 96)⟩,⟨(R u113 Z2556 113),(R Z5676 u38 38),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3500,Z6797,Z3500,Z3500⟩⟩⟩,⟨⟨⟨Z88,Z3823,Z7084,Z88⟩,⟨(R Z1118 u24 24),(R Z4754 u72 72),(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z1847,(R (R Z5372 u84 84) u96 96),Z1847,Z1847⟩,⟨Z2796,(R Z5846 u106 106),Z2796,Z2796⟩⟩,⟨⟨Z302,Z4138,Z7321,Z302⟩,⟨Z1321,(R (R Z4854 u72 72) u96 96),Z1321,Z1321⟩,⟨Z2230,(R Z5476 u38 38),Z2230,Z2230⟩,⟨Z2990,Z6252,Z2990,Z2990⟩⟩,⟨⟨Z551,(R Z4311 u84 84),Z7583,Z551⟩,⟨(R u12 Z1421 12),Z5125,(R u12 Z1421 12),(R u12 Z1421 12)⟩,⟨(R u109 (R u103 Z2422 103) 109),Z5594,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨(R u128 (R u124 Z3302 124) 128),Z6552,(R u128 (R u124 Z3302 124) 128),(R u128 (R u124 Z3302 124) 128)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4550 u96 96),(R Z7806 u104 104),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1594 93),Z5248,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2603 113),(R Z5711 u96 96),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3566,(R Z6820 u24 24),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3856,Z7118,(R u65 Z126 65)⟩,⟨Z1143,(R Z4782 u72 72),Z1143,Z1143⟩,⟨Z1956,(R (R Z5402 u84 84) u106 106),Z1956,Z1956⟩,⟨Z2831,Z5942,Z2831,Z2831⟩⟩,⟨⟨(R u103 Z346 103),Z4175,Z7491,(R u103 Z346 103)⟩,⟨Z1349,(R (R Z4885 u72 72) u106 106),Z1349,Z1349⟩,⟨(R u44 (R u12 Z2255 12) 44),Z5505,(R u44 (R u12 Z2255 12) 44),(R u44 (R u12 Z2255 12) 44)⟩,⟨(R u124 Z3031 124),(R Z6372 u104 104),(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨(R u44 (R u12 Z575 12) 44),Z4384,(R Z7638 u24 24),(R u44 (R u12 Z575 12) 44)⟩,⟨(R u93 Z1485 93),(R (R Z5158 u38 38) u106 106),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u113 Z2506 113),(R (R Z5618 u38 38) u106 106),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3352,Z6660,Z3352,Z3352⟩⟩,⟨⟨(R Z931 u84 84),Z4588,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1712,Z5272,Z1712,Z1712⟩,⟨(R Z2654 u60 60),(R Z5738 u96 96),(R Z2654 u60 60),(R Z2654 u60 60)⟩,⟨Z3620,Z6843,Z3620,Z3620⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3639,Z6852,(R u1 Z4 1)⟩,⟨Z941,(R Z4601 u38 38),Z941,Z941⟩,⟨Z1736,(R Z5279 u38 38),Z1736,Z1736⟩,⟨(R u124 Z2671 124),(R Z5745 u96 96),(R u124 Z2671 124),(R u124 Z2671 124)⟩⟩,⟨⟨Z141,Z3873,Z7174,Z141⟩,⟨Z1148,(R (R (R Z4790 u38 38) u72 72) u84 84),Z1148,Z1148⟩,⟨(R Z1971 u104 104),(R Z5410 u84 84),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2841,Z5968,Z2841,Z2841⟩⟩,⟨⟨Z366,(R Z4190 u84 84),(R Z7501 u24 24),Z366⟩,⟨Z1356,(R Z4892 u72 72),Z1356,Z1356⟩,⟨(R u45 Z2301 45),Z5517,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3041,Z6396,Z3041,Z3041⟩⟩,⟨⟨(R (R u12 Z586 12) u16 16),Z4404,(R (R Z7652 u24 24) u104 104),(R (R u12 Z586 12) u16 16)⟩,⟨(R u93 Z1490 93),(R Z5172 u106 106),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u113 Z2511 113),(R Z5633 u106 106),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3375,Z6682,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3735,Z6946,(R u65 Z29 65)⟩,⟨Z992,(R Z4659 u106 106),Z992,Z992⟩,⟨(R u103 Z1797 103),(R Z5317 u84 84),(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨Z2752,Z5779,Z2752,Z2752⟩⟩,⟨⟨(R u65 Z221 65),(R Z3978 u72 72),Z7224,(R u65 Z221 65)⟩,⟨Z1190,(R Z4814 u72 72),Z1190,Z1190⟩,⟨(R (R u103 Z2027 103) u104 104),(R Z5432 u96 96),(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,⟨(R u128 Z2881 128),Z6020,(R u128 Z2881 128),(R u128 Z2881 128)⟩⟩,⟨⟨Z459,Z4235,Z7522,Z459⟩,⟨Z1384,(R Z5082 u84 84),Z1384,Z1384⟩,⟨Z2329,(R Z5542 u38 38),Z2329,Z2329⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z6451 u24 24),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u80 Z711 80),(R Z4478 u38 38),Z7694,(R u80 Z711 80)⟩,⟨(R u29 Z1506 29),(R Z5198 u84 84),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u49 Z2529 49),(R Z5659 u96 96),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3456,Z6758,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3794,(R Z6977 u24 24),(R u65 Z62 65)⟩,⟨(R u93 Z1070 93),Z4703,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u44 Z1827 44),(R Z5351 u84 84),(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨Z2779,(R Z5809 u38 38),Z2779,Z2779⟩⟩,⟨⟨Z283,(R Z4028 u72 72),(R Z7308 u24 24),Z283⟩,⟨(R u29 Z1267 29),(R (R Z4838 u72 72) u96 96),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R u44 Z2150 44),(R Z5459 u96 96),(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨Z2963,Z6152,Z2963,Z2963⟩⟩,⟨⟨(R u12 Z513 12),(R (R Z4278 u38 38) u84 84),(R Z7568 u24 24),(R u12 Z513 12)⟩,⟨Z1408,(R Z5104 u96 96),Z1408,Z1408⟩,⟨(R u45 Z2386 45),Z5572,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨(R u128 Z3242 128),Z6512,(R u128 Z3242 128),(R u128 Z3242 128)⟩⟩,⟨⟨(R u80 (R (R Z825 u72 72) u76 76) 80),(R (R Z4527 u96 96) u106 106),Z7730,(R u80 (R (R Z825 u72 72) u76 76) 80)⟩,⟨(R u29 Z1557 29),Z5225,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u49 Z2576 49),(R Z5691 u106 106),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3510,(R Z6806 u24 24),Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3832,Z7090,(R u1 Z99 1)⟩,⟨Z1127,(R Z4764 u72 72),Z1127,Z1127⟩,⟨(R (R Z1866 u104 104) u108 108),(R Z5378 u84 84),(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,⟨(R Z2813 u39 39),Z5855,(R Z2813 u39 39),(R Z2813 u39 39)⟩⟩,⟨⟨(R Z322 u39 39),Z4151,(R Z7341 u24 24),(R Z322 u39 39)⟩,⟨Z1330,(R Z4863 u72 72),Z1330,Z1330⟩,⟨(R Z2238 u108 108),(R Z5489 u106 106),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3016,Z6350,Z3016,Z3016⟩⟩,⟨⟨Z558,(R Z4343 u106 106),(R Z7597 u104 104),Z558⟩,⟨(R u124 Z1443 124),(R (R Z5139 u38 38) u96 96),(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u44 Z2446 44),(R Z5602 u96 96),(R u44 Z2446 44),(R u44 Z2446 44)⟩,⟨Z3319,Z6584,Z3319,Z3319⟩⟩,⟨⟨Z897,(R Z4563 u106 106),Z897,Z897⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),Z5257,(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2614 113),(R (R (R Z5718 u38 38) u96 96) u106 106),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3589,(R Z6827 u24 24),Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3645,(R Z6861 u104 104),(R u1 Z12 1)⟩,⟨Z959,(R Z4606 u38 38),Z959,Z959⟩,⟨Z1757,(R Z5292 u106 106),Z1757,Z1757⟩,⟨(R u113 Z2708 113),(R Z5755 u38 38),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u12 Z159 12),Z3877,(R Z7203 u24 24),(R u12 Z159 12)⟩,⟨(R Z1169 u24 24),(R (R Z4795 u72 72) u84 84),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z1975,(R Z5417 u84 84),Z1975,Z1975⟩,⟨(R (R Z2862 u24 24) u64 64),Z5980,(R (R Z2862 u24 24) u64 64),(R (R Z2862 u24 24) u64 64)⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z4206,(R Z7506 u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨Z1360,(R Z4897 u72 72),Z1360,Z1360⟩,⟨(R u109 Z2314 109),(R Z5525 u106 106),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u124 Z3082 124),Z6406,(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),Z4422,(R (R Z7662 u24 24) u104 104),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u93 Z1494 93),Z5178,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u113 Z2515 113),Z5638,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3393,Z6704,Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3758,Z6950,(R u65 Z34 65)⟩,⟨Z999,(R Z4671 u106 106),Z999,Z999⟩,⟨(R u103 Z1808 103),(R Z5325 u84 84),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨Z2763,Z5785,Z2763,Z2763⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z3986 u72 72) u84 84),(R (R Z7230 u24 24) u104 104),(R u65 Z233 65)⟩,⟨Z1197,(R (R Z4819 u72 72) u106 106),Z1197,Z1197⟩,⟨Z2048,Z5441,Z2048,Z2048⟩,⟨(R u49 Z2895 49),Z6052,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u12 Z472 12),Z4247,Z7527,(R u12 Z472 12)⟩,⟨Z1391,Z5088,Z1391,Z1391⟩,⟨(R u45 Z2335 45),Z5549,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3158,(R (R Z6464 u24 24) u104 104),Z3158,Z3158⟩⟩,⟨⟨(R Z745 u16 16),Z4494,Z7703,(R Z745 u16 16)⟩,⟨(R u29 Z1510 29),(R Z5207 u84 84),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u113 Z2549 113),Z5667,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3464,Z6768,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3800,Z6990,(R u65 Z66 65)⟩,⟨(R u93 Z1083 93),Z4708,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u44 Z1832 44),(R Z5358 u84 84),(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨Z2783,(R Z5816 u38 38),Z2783,Z2783⟩⟩,⟨⟨Z293,(R Z4042 u72 72),(R Z7312 u104 104),Z293⟩,⟨(R u93 Z1287 93),(R Z4844 u72 72),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2161,(R Z5466 u106 106),Z2161,Z2161⟩,⟨(R Z2970 u60 60),Z6192,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R u12 Z519 12),(R Z4294 u84 84),(R Z7573 u24 24),(R u12 Z519 12)⟩,⟨Z1412,Z5109,Z1412,Z1412⟩,⟨(R u109 Z2409 109),Z5577,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3263,Z6526,Z3263,Z3263⟩⟩,⟨⟨(R (R u80 (R (R Z829 u72 72) u76 76) 80) u96 96),(R Z4533 u96 96),(R Z7743 u104 104),(R (R u80 (R (R Z829 u72 72) u76 76) 80) u96 96)⟩,⟨(R u29 Z1567 29),Z5230,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2586 49),Z5698,(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3527,(R Z6810 u104 104),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3847,(R Z7095 u24 24),(R u1 Z103 1)⟩,⟨Z1134,(R Z4772 u72 72),Z1134,Z1134⟩,⟨(R (R Z1870 u104 104) u108 108),(R (R Z5384 u38 38) u84 84),(R (R Z1870 u104 104) u108 108),(R (R Z1870 u104 104) u108 108)⟩,⟨Z2820,Z5862,Z2820,Z2820⟩⟩,⟨⟨(R Z326 u39 39),(R Z4162 u106 106),(R Z7362 u104 104),(R Z326 u39 39)⟩,⟨Z1341,(R (R Z4870 u38 38) u72 72),Z1341,Z1341⟩,⟨(R u44 Z2243 44),Z5495,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨(R Z3022 u60 60),(R Z6356 u24 24),(R Z3022 u60 60),(R Z3022 u60 60)⟩⟩,⟨⟨(R Z562 u76 76),Z4362,Z7603,(R Z562 u76 76)⟩,⟨(R u29 Z1470 29),(R Z5148 u38 38),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u49 Z2490 49),(R Z5607 u96 96),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3327,(R Z6606 u104 104),Z3327,Z3327⟩⟩,⟨⟨Z907,Z4570,Z907,Z907⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5262 u96 96),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2628,(R (R Z5723 u38 38) u96 96),Z2628,Z2628⟩,⟨Z3613,Z6833,Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3689,Z6879,(R u65 Z21 65)⟩,⟨Z980,(R Z4619 u38 38),Z980,Z980⟩,⟨(R Z1762 u106 106),(R Z5297 u106 106),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u113 Z2720 113),(R Z5760 u38 38),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R (R (R Z188 u72 72) u76 76) u84 84),Z3881,(R Z7207 u104 104),(R (R (R Z188 u72 72) u76 76) u84 84)⟩,⟨Z1175,(R (R Z4804 u38 38) u72 72),Z1175,Z1175⟩,⟨(R u103 Z2019 103),Z5421,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨Z2867,Z5992,Z2867,Z2867⟩⟩,⟨⟨Z429,Z4216,(R Z7510 u24 24),Z429⟩,⟨Z1374,Z5058,Z1374,Z1374⟩,⟨(R u109 Z2319 109),Z5531,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u128 (R u124 Z3089 124) 128),(R Z6420 u104 104),(R u128 (R u124 Z3089 124) 128),(R u128 (R u124 Z3089 124) 128)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4446,(R Z7673 u24 24),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1498 93),Z5183,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u113 Z2521 113),Z5646,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3427,Z6737,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3764,Z6956,(R u1 Z38 1)⟩,⟨Z1009,Z4686,Z1009,Z1009⟩,⟨Z1815,(R Z5339 u84 84),Z1815,Z1815⟩,⟨Z2770,(R (R Z5798 u38 38) u106 106),Z2770,Z2770⟩⟩,⟨⟨Z258,(R Z4012 u72 72),Z7239,Z258⟩,⟨Z1231,(R Z4825 u72 72),Z1231,Z1231⟩,⟨(R (R Z2052 u38 38) u39 39),Z5449,(R (R Z2052 u38 38) u39 39),(R (R Z2052 u38 38) u39 39)⟩,⟨(R u113 Z2928 113),Z6080,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z491,(R Z4262 u84 84),Z7533,Z491⟩,⟨Z1396,Z5092,Z1396,Z1396⟩,⟨(R u109 Z2358 109),(R Z5554 u38 38),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R u128 Z3195 128),(R Z6480 u24 24),(R u128 Z3195 128),(R u128 Z3195 128)⟩⟩,⟨⟨(R u80 Z756 80),Z4506,(R Z7709 u104 104),(R u80 Z756 80)⟩,⟨(R u93 Z1534 93),Z5212,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 Z2553 113),(R (R Z5673 u38 38) u106 106),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3495,Z6793,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3818,Z7054,(R u65 Z70 65)⟩,⟨Z1114,Z4731,Z1114,Z1114⟩,⟨(R u44 Z1836 44),(R (R (R Z5366 u84 84) u96 96) u106 106),(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨Z2787,(R Z5842 u106 106),Z2787,Z2787⟩⟩,⟨⟨(R Z297 u72 72),Z4123,Z7317,(R Z297 u72 72)⟩,⟨Z1304,(R (R (R Z4850 u38 38) u72 72) u96 96),Z1304,Z1304⟩,⟨(R u44 Z2199 44),Z5472,(R u44 Z2199 44),(R u44 Z2199 44)⟩,⟨(R u124 Z2983 124),Z6212,(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩,⟨⟨Z531,(R Z4306 u84 84),Z7578,Z531⟩,⟨(R u12 Z1416 12),Z5121,(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z5586,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨(R u128 (R u124 Z3296 124) 128),(R Z6538 u104 104),(R u128 (R u124 Z3296 124) 128),(R u128 (R u124 Z3296 124) 128)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4538 u96 96),(R Z7774 u104 104),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1591 93),(R Z5240 u106 106),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2590 49),Z5704,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3540,Z6816,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3852,(R (R Z7110 u24 24) u104 104),(R u65 Z117 65)⟩,⟨Z1138,(R (R Z4777 u72 72) u106 106),Z1138,Z1138⟩,⟨(R u109 (R u103 Z1911 103) 109),(R (R Z5389 u38 38) u84 84),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2828,Z5874,Z2828,Z2828⟩⟩,⟨⟨Z343,Z4170,Z7390,Z343⟩,⟨Z1345,(R (R Z4875 u38 38) u72 72),Z1345,Z1345⟩,⟨(R u44 (R u12 Z2249 12) 44),Z5501,(R u44 (R u12 Z2249 12) 44),(R u44 (R u12 Z2249 12) 44)⟩,⟨(R u124 Z3028 124),Z6366,(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨(R u44 (R u12 Z569 12) 44),(R Z4378 u96 96),(R Z7634 u24 24),(R u44 (R u12 Z569 12) 44)⟩,⟨(R u29 Z1477 29),Z5153,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u49 Z2496 49),Z5613,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3339,(R Z6620 u104 104),Z3339,Z3339⟩⟩,⟨⟨Z928,Z4576,Z928,Z928⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5267 u96 96),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2651,(R (R Z5734 u96 96) u106 106),Z2651,Z2651⟩,⟨Z3617,Z6839,Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3710,Z6903,(R u65 Z25 65)⟩,⟨(R Z985 u84 84),(R Z4654 u106 106),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R Z1787 u39 39),Z5302,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨Z2738,(R Z5772 u106 106),Z2738,Z2738⟩⟩,⟨⟨(R (R (R Z192 u72 72) u76 76) u84 84),Z3885,Z7213,(R (R (R Z192 u72 72) u76 76) u84 84)⟩,⟨Z1181,(R Z4809 u72 72),Z1181,Z1181⟩,⟨(R u103 Z2023 103),Z5426,(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨Z2873,Z6006,Z2873,Z2873⟩⟩,⟨⟨(R u65 Z446 65),(R Z4226 u106 106),Z7516,(R u65 Z446 65)⟩,⟨Z1380,(R Z5066 u106 106),Z1380,Z1380⟩,⟨(R u109 Z2323 109),(R Z5537 u96 96),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u124 (R Z3102 u108 108) 124),Z6436,(R u124 (R Z3102 u108 108) 124),(R u124 (R Z3102 u108 108) 124)⟩⟩,⟨⟨(R Z695 u16 16),Z4462,(R Z7682 u24 24),(R Z695 u16 16)⟩,⟨(R u29 Z1502 29),(R Z5193 u84 84),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u49 Z2525 49),(R Z5653 u96 96),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3451,Z6753,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3771,Z6961,(R u1 Z42 1)⟩,⟨Z1042,Z4694,Z1042,Z1042⟩,⟨(R u44 Z1823 44),(R (R Z5343 u38 38) u84 84),(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨Z2774,(R Z5803 u38 38),Z2774,Z2774⟩⟩,⟨⟨(R Z269 u38 38),(R (R Z4023 u72 72) u106 106),(R Z7267 u104 104),(R Z269 u38 38)⟩,⟨(R (R (R Z1253 u72 72) u84 84) u96 96),(R (R Z4831 u72 72) u106 106),(R (R (R Z1253 u72 72) u84 84) u96 96),(R (R (R Z1253 u72 72) u84 84) u96 96)⟩,⟨(R u109 Z2121 109),(R Z5454 u96 96),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2942,Z6120,Z2942,Z2942⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),(R Z4274 u84 84),(R Z7543 u104 104),(R (R Z508 u76 76) u106 106)⟩,⟨Z1403,Z5097,Z1403,Z1403⟩,⟨(R u109 Z2365 109),(R Z5567 u106 106),(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨(R Z3233 u64 64),(R Z6488 u24 24),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u80 Z760 80),(R Z4516 u96 96),Z7724,(R u80 Z760 80)⟩,⟨Z1553,Z5217,Z1553,Z1553⟩,⟨(R u113 Z2557 113),(R Z5678 u38 38),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3501,(R Z6798 u104 104),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3826,Z7085,(R u1 Z89 1)⟩,⟨(R Z1119 u24 24),(R Z4758 u72 72),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1848,(R (R Z5373 u38 38) u84 84),Z1848,Z1848⟩,⟨Z2802,(R Z5848 u106 106),Z2802,Z2802⟩⟩,⟨⟨Z305,Z4139,Z7330,Z305⟩,⟨Z1322,(R (R Z4855 u72 72) u96 96),Z1322,Z1322⟩,⟨Z2233,(R Z5477 u38 38),Z2233,Z2233⟩,⟨(R Z2997 u106 106),Z6256,(R Z2997 u106 106),(R Z2997 u106 106)⟩⟩,⟨⟨Z554,(R Z4312 u84 84),Z7584,Z554⟩,⟨Z1424,Z5128,Z1424,Z1424⟩,⟨(R u109 (R u103 Z2423 103) 109),Z5597,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨(R u128 (R u124 Z3307 124) 128),Z6556,(R u128 (R u124 Z3307 124) 128),(R u128 (R u124 Z3307 124) 128)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4551 u96 96),(R Z7810 u104 104),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1595 93),(R Z5249 u38 38),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u113 Z2604 113),(R Z5712 u96 96),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3572,(R (R Z6821 u24 24) u104 104),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3857,(R Z7120 u104 104),(R u65 Z127 65)⟩,⟨Z1144,(R Z4783 u72 72),Z1144,Z1144⟩,⟨Z1957,(R Z5403 u84 84),Z1957,Z1957⟩,⟨(R u103 Z2832 103),Z5946,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R Z347 u72 72),Z4182,Z7492,(R Z347 u72 72)⟩,⟨Z1350,(R (R Z4887 u72 72) u106 106),Z1350,Z1350⟩,⟨(R u44 (R u12 Z2257 12) 44),(R Z5510 u96 96),(R u44 (R u12 Z2257 12) 44),(R u44 (R u12 Z2257 12) 44)⟩,⟨(R u124 Z3032 124),Z6378,(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨(R u12 Z579 12),(R Z4386 u38 38),(R Z7639 u24 24),(R u12 Z579 12)⟩,⟨(R u93 Z1486 93),(R Z5159 u38 38),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u113 Z2507 113),(R Z5619 u38 38),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3357,Z6664,Z3357,Z3357⟩⟩,⟨⟨(R Z932 u84 84),(R (R Z4593 u38 38) u106 106),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1732,Z5273,Z1732,Z1732⟩,⟨(R u124 Z2659 124),(R Z5739 u96 96),(R u124 Z2659 124),(R u124 Z2659 124)⟩,⟨Z3632,Z6846,Z3632,Z3632⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3641,Z6854,(R u1 Z6 1)⟩,⟨Z953,(R Z4602 u38 38),Z953,Z953⟩,⟨Z1750,(R Z5281 u38 38),Z1750,Z1750⟩,⟨(R Z2677 u84 84),(R Z5746 u96 96),(R Z2677 u84 84),(R Z2677 u84 84)⟩⟩,⟨⟨(R u12 Z152 12),Z3874,(R Z7176 u24 24),(R u12 Z152 12)⟩,⟨Z1161,(R (R (R Z4792 u72 72) u84 84) u106 106),Z1161,Z1161⟩,⟨(R Z1972 u104 104),(R Z5411 u84 84),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z2843,Z5974,Z2843,Z2843⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z4194,(R Z7502 u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨Z1357,(R Z4893 u72 72),Z1357,Z1357⟩,⟨(R u45 Z2305 45),Z5520,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3044,(R Z6401 u24 24),Z3044,Z3044⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4406,(R Z7655 u24 24),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1491 93),(R Z5173 u106 106),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u113 Z2512 113),(R Z5634 u106 106),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3382,Z6684,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3739,(R Z6947 u24 24),(R u65 Z30 65)⟩,⟨Z993,(R Z4666 u106 106),Z993,Z993⟩,⟨(R u103 Z1798 103),(R (R Z5318 u38 38) u84 84),(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R Z2755 u38 38),Z5781,(R Z2755 u38 38),(R Z2755 u38 38)⟩⟩,⟨⟨(R u65 Z226 65),(R Z3979 u72 72),Z7225,(R u65 Z226 65)⟩,⟨Z1193,(R (R Z4815 u72 72) u96 96),Z1193,Z1193⟩,⟨(R (R u103 Z2028 103) u104 104),(R Z5436 u106 106),(R (R u103 Z2028 103) u104 104),(R (R u103 Z2028 103) u104 104)⟩,⟨(R u128 Z2884 128),Z6024,(R u128 Z2884 128),(R u128 Z2884 128)⟩⟩,⟨⟨(R u12 Z463 12),Z4236,(R Z7523 u104 104),(R u12 Z463 12)⟩,⟨Z1385,(R Z5084 u84 84),Z1385,Z1385⟩,⟨(R u45 Z2330 45),(R Z5544 u106 106),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z6452 u24 24),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u80 Z712 80),(R Z4486 u106 106),(R Z7697 u104 104),(R u80 Z712 80)⟩,⟨(R u29 Z1507 29),(R (R Z5201 u84 84) u106 106),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u49 Z2530 49),(R Z5662 u96 96),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3458,Z6761,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3795,(R Z6980 u24 24),(R u65 Z63 65)⟩,⟨(R u93 Z1076 93),Z4704,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1828,(R (R Z5352 u84 84) u96 96),Z1828,Z1828⟩,⟨Z2780,(R Z5810 u38 38),Z2780,Z2780⟩⟩,⟨⟨Z290,(R Z4030 u72 72),Z7309,Z290⟩,⟨Z1278,(R Z4839 u72 72),Z1278,Z1278⟩,⟨(R u44 Z2151 44),(R Z5460 u96 96),(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨Z2964,Z6180,Z2964,Z2964⟩⟩,⟨⟨(R u12 Z515 12),(R (R Z4280 u38 38) u84 84),(R Z7569 u24 24),(R u12 Z515 12)⟩,⟨Z1409,Z5105,Z1409,Z1409⟩,⟨(R u45 Z2394 45),Z5573,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨(R u128 Z3243 128),Z6516,(R u128 Z3243 128),(R u128 Z3243 128)⟩⟩,⟨⟨(R (R u80 (R Z826 u76 76) 80) u96 96),(R Z4529 u96 96),(R Z7733 u104 104),(R (R u80 (R Z826 u76 76) 80) u96 96)⟩,⟨(R u29 Z1564 29),(R Z5226 u38 38),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2577 49),(R Z5692 u106 106),(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3512,Z6807,Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3842,Z7091,(R u1 Z100 1)⟩,⟨Z1128,(R Z4767 u72 72),Z1128,Z1128⟩,⟨(R Z1867 u104 104),(R Z5380 u84 84),(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R u103 Z2816 103),Z5856,(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨(R Z323 u39 39),Z4152,Z7344,(R Z323 u39 39)⟩,⟨Z1335,(R Z4866 u72 72),Z1335,Z1335⟩,⟨(R Z2239 u108 108),(R Z5490 u106 106),(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3017,Z6352,Z3017,Z3017⟩⟩,⟨⟨(R Z559 u76 76),Z4346,Z7600,(R Z559 u76 76)⟩,⟨(R (R (R Z1460 u76 76) u84 84) u96 96),(R (R Z5141 u96 96) u106 106),(R (R (R Z1460 u76 76) u84 84) u96 96),(R (R (R Z1460 u76 76) u84 84) u96 96)⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z5603 u96 96),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3320,Z6588,Z3320,Z3320⟩⟩,⟨⟨Z900,(R Z4564 u106 106),Z900,Z900⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),(R Z5258 u96 96),(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2615 113),(R (R Z5719 u38 38) u96 96),(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3591,Z6829,Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3647,Z6869,(R u1 Z18 1)⟩,⟨Z960,(R Z4608 u38 38),Z960,Z960⟩,⟨(R Z1759 u106 106),(R Z5293 u106 106),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u113 Z2713 113),(R Z5756 u38 38),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z160,Z3878,Z7204,Z160⟩,⟨(R Z1170 u24 24),(R Z4799 u72 72),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨(R Z1976 u104 104),Z5418,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R (R Z2864 u24 24) u64 64),(R Z5981 u24 24),(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩,⟨⟨Z406,(R Z4210 u96 96),(R Z7507 u24 24),Z406⟩,⟨Z1368,(R Z4899 u72 72),Z1368,Z1368⟩,⟨(R u109 Z2315 109),Z5526,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u128 (R u124 Z3083 124) 128),Z6408,(R u128 (R u124 Z3083 124) 128),(R u128 (R u124 Z3083 124) 128)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z4426 u96 96),(R (R Z7663 u24 24) u104 104),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1495 93),Z5179,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u113 Z2517 113),Z5639,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3395,(R Z6719 u24 24),Z3395,Z3395⟩⟩⟩,⟨⟨⟨Z35,Z3759,(R Z6951 u104 104),Z35⟩,⟨Z1003,Z4674,Z1003,Z1003⟩,⟨(R u103 Z1809 103),(R (R Z5329 u84 84) u96 96),(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨Z2764,Z5788,Z2764,Z2764⟩⟩,⟨⟨Z244,(R Z3994 u72 72),(R Z7232 u24 24),Z244⟩,⟨Z1198,(R Z4820 u72 72),Z1198,Z1198⟩,⟨Z2049,Z5444,Z2049,Z2049⟩,⟨(R u49 Z2908 49),(R Z6056 u24 24),(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨(R u12 Z475 12),Z4250,Z7528,(R u12 Z475 12)⟩,⟨Z1392,Z5089,Z1392,Z1392⟩,⟨(R u45 Z2336 45),Z5550,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R Z3180 u64 64),(R Z6472 u24 24),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R Z747 u16 16),Z4495,(R Z7706 u104 104),(R Z747 u16 16)⟩,⟨(R u93 Z1531 93),Z5208,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2550 113),Z5668,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3465,(R Z6771 u104 104),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3810,Z7029,(R u65 Z67 65)⟩,⟨Z1091,Z4718,Z1091,Z1091⟩,⟨(R u44 Z1833 44),(R Z5359 u84 84),(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨Z2784,(R Z5838 u106 106),Z2784,Z2784⟩⟩,⟨⟨(R Z294 u72 72),(R Z4043 u72 72),Z7314,(R Z294 u72 72)⟩,⟨(R u93 Z1292 93),(R Z4845 u72 72),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2189,Z5468,Z2189,Z2189⟩,⟨(R u124 Z2973 124),Z6196,(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨(R u12 Z520 12),(R Z4295 u84 84),(R Z7574 u24 24),(R u12 Z520 12)⟩,⟨Z1413,Z5111,Z1413,Z1413⟩,⟨(R u109 (R u103 Z2410 103) 109),Z5579,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨(R u128 (R u124 Z3291 124) 128),Z6528,(R u128 (R u124 Z3291 124) 128),(R u128 (R u124 Z3291 124) 128)⟩⟩,⟨⟨Z830,(R Z4534 u96 96),(R Z7746 u104 104),Z830⟩,⟨(R u29 Z1568 29),(R Z5236 u96 96),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u49 Z2587 49),Z5700,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3528,Z6812,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3848,Z7096,(R u1 Z104 1)⟩,⟨Z1135,(R (R Z4773 u72 72) u96 96),Z1135,Z1135⟩,⟨(R u109 (R u103 Z1899 103) 109),(R (R Z5385 u38 38) u84 84),(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R u103 Z2821 103),Z5864,(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩,⟨⟨Z340,(R Z4163 u106 106),(R Z7371 u104 104),Z340⟩,⟨Z1342,(R (R Z4871 u38 38) u72 72),Z1342,Z1342⟩,⟨(R u44 Z2244 44),Z5497,(R u44 Z2244 44),(R u44 Z2244 44)⟩,⟨(R Z3023 u60 60),Z6360,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R Z563 u76 76),Z4366,(R Z7606 u104 104),(R Z563 u76 76)⟩,⟨(R u29 Z1471 29),(R Z5150 u106 106),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u49 Z2491 49),(R Z5608 u38 38),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3328,(R Z6608 u104 104),Z3328,Z3328⟩⟩,⟨⟨Z908,Z4571,Z908,Z908⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5263 u96 96),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2635,(R (R Z5724 u38 38) u96 96),Z2635,Z2635⟩,⟨Z3614,Z6835,Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3690,Z6887,(R u65 Z22 65)⟩,⟨Z981,(R Z4620 u38 38),Z981,Z981⟩,⟨(R Z1763 u106 106),Z5298,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2731,(R Z5768 u106 106),Z2731,Z2731⟩⟩,⟨⟨(R (R Z189 u72 72) u76 76),Z3882,Z7209,(R (R Z189 u72 72) u76 76)⟩,⟨Z1178,(R (R Z4806 u72 72) u106 106),Z1178,Z1178⟩,⟨(R u103 Z2020 103),(R Z5422 u38 38),(R u103 Z2020 103),(R u103 Z2020 103)⟩,⟨(R u128 Z2868 128),Z5996,(R u128 Z2868 128),(R u128 Z2868 128)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4218 u38 38),Z7512,(R u65 Z434 65)⟩,⟨Z1375,(R Z5062 u96 96),Z1375,Z1375⟩,⟨(R u109 Z2320 109),(R (R Z5533 u38 38) u96 96),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u128 (R u124 Z3091 124) 128),Z6426,(R u128 (R u124 Z3091 124) 128),(R u128 (R u124 Z3091 124) 128)⟩⟩,⟨⟨Z671,Z4450,(R Z7674 u24 24),Z671⟩,⟨(R u93 Z1499 93),Z5186,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨Z2522,Z5648,Z2522,Z2522⟩,⟨Z3433,Z6748,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3765,Z6957,(R u1 Z39 1)⟩,⟨(R Z1010 u24 24),Z4687,(R Z1010 u24 24),(R Z1010 u24 24)⟩,⟨Z1818,(R Z5340 u84 84),Z1818,Z1818⟩,⟨Z2771,(R (R Z5800 u38 38) u106 106),Z2771,Z2771⟩⟩,⟨⟨Z259,(R (R Z4014 u38 38) u72 72),(R Z7240 u104 104),Z259⟩,⟨(R (R (R Z1248 u72 72) u84 84) u96 96),(R Z4826 u72 72),(R (R (R Z1248 u72 72) u84 84) u96 96),(R (R (R Z1248 u72 72) u84 84) u96 96)⟩,⟨(R (R Z2053 u38 38) u39 39),Z5450,(R (R Z2053 u38 38) u39 39),(R (R Z2053 u38 38) u39 39)⟩,⟨(R u113 Z2933 113),Z6084,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z502,(R Z4266 u84 84),(R Z7540 u104 104),Z502⟩,⟨Z1400,(R Z5093 u38 38),Z1400,Z1400⟩,⟨(R u109 Z2359 109),(R Z5555 u38 38),(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3209,(R Z6484 u24 24),Z3209,Z3209⟩⟩,⟨⟨(R u80 Z757 80),Z4510,Z7718,(R u80 Z757 80)⟩,⟨(R u93 Z1535 93),(R Z5213 u38 38),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2554 113),(R Z5674 u38 38),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3496,(R Z6794 u24 24),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3820,Z7082,(R u65 Z71 65)⟩,⟨(R Z1116 u24 24),(R (R Z4752 u72 72) u84 84),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1837,(R (R Z5368 u84 84) u96 96),Z1837,Z1837⟩,⟨Z2789,(R Z5843 u106 106),Z2789,Z2789⟩⟩,⟨⟨(R Z299 u72 72),(R Z4126 u84 84),Z7318,(R Z299 u72 72)⟩,⟨Z1307,(R (R (R Z4852 u72 72) u96 96) u106 106),Z1307,Z1307⟩,⟨Z2209,(R (R Z5474 u38 38) u106 106),Z2209,Z2209⟩,⟨(R u124 Z2985 124),Z6224,(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩,⟨⟨Z538,(R Z4307 u84 84),Z7579,Z538⟩,⟨Z1418,Z5122,Z1418,Z1418⟩,⟨(R u109 Z2420 109),(R Z5587 u96 96),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨(R u128 Z3298 128),(R Z6540 u104 104),(R u128 Z3298 128),(R u128 Z3298 128)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4546 u96 96),Z7789,(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1592 93),Z5243,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2591 49),(R (R Z5708 u38 38) u96 96),(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3561,(R Z6818 u24 24),Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3854,(R Z7112 u24 24),(R u65 Z118 65)⟩,⟨Z1140,(R Z4778 u72 72),Z1140,Z1140⟩,⟨(R u109 (R u103 Z1912 103) 109),(R (R Z5397 u84 84) u106 106),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u103 Z2829 103),(R Z5906 u24 24),(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R u103 Z344 103),Z4171,(R Z7489 u24 24),(R u103 Z344 103)⟩,⟨Z1347,(R (R Z4883 u72 72) u106 106),Z1347,Z1347⟩,⟨(R u44 (R u12 Z2251 12) 44),Z5502,(R u44 (R u12 Z2251 12) 44),(R u44 (R u12 Z2251 12) 44)⟩,⟨(R u124 Z3029 124),Z6368,(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨(R u12 Z573 12),(R Z4379 u96 96),(R (R Z7635 u24 24) u104 104),(R u12 Z573 12)⟩,⟨(R u29 Z1483 29),Z5155,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u49 Z2499 49),Z5615,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3341,(R Z6624 u104 104),Z3341,Z3341⟩⟩,⟨⟨Z929,Z4583,Z929,Z929⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5268 u38 38),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R Z2652 u60 60),(R (R Z5736 u96 96) u106 106),(R Z2652 u60 60),(R Z2652 u60 60)⟩,⟨Z3618,(R Z6840 u104 104),Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3726,(R Z6905 u24 24),(R u65 Z26 65)⟩,⟨(R Z986 u84 84),(R Z4655 u106 106),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R Z1788 u39 39),Z5303,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2743,(R Z5773 u106 106),Z2743,Z2743⟩⟩,⟨⟨(R (R (R Z193 u72 72) u76 76) u84 84),Z3886,(R Z7215 u24 24),(R (R (R Z193 u72 72) u76 76) u84 84)⟩,⟨Z1182,(R Z4811 u72 72),Z1182,Z1182⟩,⟨(R (R u103 Z2024 103) u104 104),Z5427,(R (R u103 Z2024 103) u104 104),(R (R u103 Z2024 103) u104 104)⟩,⟨(R u128 Z2875 128),Z6008,(R u128 Z2875 128),(R u128 Z2875 128)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4227 u106 106),Z7517,(R u65 Z447 65)⟩,⟨Z1381,(R Z5074 u84 84),Z1381,Z1381⟩,⟨(R u109 Z2325 109),(R Z5538 u96 96),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3105,Z6440,Z3105,Z3105⟩⟩,⟨⟨(R u80 Z708 80),Z4466,(R Z7689 u104 104),(R u80 Z708 80)⟩,⟨(R u29 Z1503 29),(R Z5195 u84 84),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u49 Z2526 49),(R (R Z5654 u38 38) u96 96),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3452,Z6754,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3773,(R Z6971 u24 24),(R u1 Z43 1)⟩,⟨(R u29 Z1044 29),Z4696,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1824,(R Z5346 u84 84),Z1824,Z1824⟩,⟨Z2776,(R Z5805 u38 38),Z2776,Z2776⟩⟩,⟨⟨(R Z272 u38 38),(R (R Z4024 u72 72) u106 106),Z7285,(R Z272 u38 38)⟩,⟨Z1254,(R Z4832 u72 72),Z1254,Z1254⟩,⟨(R u109 Z2122 109),(R (R Z5455 u38 38) u96 96),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2946,Z6132,Z2946,Z2946⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),(R Z4275 u84 84),(R Z7544 u104 104),(R (R Z509 u76 76) u106 106)⟩,⟨Z1404,Z5098,Z1404,Z1404⟩,⟨Z2382,(R Z5568 u106 106),Z2382,Z2382⟩,⟨(R Z3234 u64 64),Z6496,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z776,(R (R Z4518 u38 38) u96 96),Z7725,Z776⟩,⟨(R u29 Z1554 29),Z5218,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2558 113),(R Z5679 u38 38),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3505,Z6800,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3827,Z7086,(R u1 Z90 1)⟩,⟨(R Z1121 u24 24),(R (R Z4759 u38 38) u72 72),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1854,(R (R Z5375 u84 84) u106 106),Z1854,Z1854⟩,⟨Z2805,(R Z5849 u106 106),Z2805,Z2805⟩⟩,⟨⟨Z306,Z4142,(R Z7332 u24 24),Z306⟩,⟨Z1323,(R (R Z4858 u72 72) u96 96),Z1323,Z1323⟩,⟨Z2235,(R Z5479 u38 38),Z2235,Z2235⟩,⟨Z2999,Z6260,Z2999,Z2999⟩⟩,⟨⟨Z555,Z4322,Z7585,Z555⟩,⟨(R u12 Z1425 12),(R Z5129 u38 38),(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨(R u109 Z2424 109),(R Z5598 u96 96),(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨(R u128 (R Z3314 u96 96) 128),(R Z6570 u104 104),(R u128 (R Z3314 u96 96) 128),(R u128 (R Z3314 u96 96) 128)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4553 u38 38),Z7835,(R u113 (R u65 Z876 65) 113)⟩,⟨(R (R Z1627 u16 16) u24 24),Z5253,(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u113 Z2605 113),(R Z5713 u96 96),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3574,(R Z6823 u24 24),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3861,Z7125,(R u65 Z128 65)⟩,⟨Z1145,(R (R Z4787 u72 72) u84 84),Z1145,Z1145⟩,⟨Z1967,(R Z5406 u84 84),Z1967,Z1967⟩,⟨(R u103 Z2833 103),Z5956,(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨Z354,Z4183,(R Z7493 u104 104),Z354⟩,⟨Z1353,(R (R Z4888 u72 72) u106 106),Z1353,Z1353⟩,⟨(R u44 (R u12 Z2260 12) 44),Z5511,(R u44 (R u12 Z2260 12) 44),(R u44 (R u12 Z2260 12) 44)⟩,⟨(R u124 Z3033 124),Z6380,(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨(R u44 (R u12 Z580 12) 44),(R Z4394 u106 106),(R Z7640 u24 24),(R u44 (R u12 Z580 12) 44)⟩,⟨(R u93 Z1487 93),(R Z5161 u38 38),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u113 Z2508 113),(R Z5620 u38 38),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3359,Z6668,Z3359,Z3359⟩⟩,⟨⟨(R Z933 u84 84),(R (R Z4594 u38 38) u106 106),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R Z1733 u38 38),Z5275,(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨(R u124 Z2662 124),(R Z5741 u96 96),(R u124 Z2662 124),(R u124 Z2662 124)⟩,⟨Z3633,(R Z6848 u104 104),Z3633,Z3633⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3642,(R Z6857 u104 104),(R u1 Z8 1)⟩,⟨Z954,(R Z4603 u38 38),Z954,Z954⟩,⟨Z1751,(R Z5283 u38 38),Z1751,Z1751⟩,⟨(R u49 Z2682 49),(R Z5749 u96 96),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u12 Z155 12),Z3875,Z7177,(R u12 Z155 12)⟩,⟨Z1164,(R (R Z4793 u72 72) u84 84),Z1164,Z1164⟩,⟨(R Z1973 u104 104),(R Z5413 u84 84),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨Z2846,Z5976,Z2846,Z2846⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z4195,(R Z7503 u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨Z1358,(R Z4894 u72 72),Z1358,Z1358⟩,⟨(R u45 Z2312 45),(R Z5521 u96 96),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3051,(R Z6403 u24 24),Z3051,Z3051⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4414,(R Z7658 u24 24),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1492 93),(R Z5174 u106 106),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u113 Z2513 113),(R Z5636 u106 106),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3384,Z6692,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3741,Z6948,(R u65 Z31 65)⟩,⟨Z997,(R Z4667 u106 106),Z997,Z997⟩,⟨Z1799,(R Z5322 u84 84),Z1799,Z1799⟩,⟨(R Z2757 u38 38),Z5782,(R Z2757 u38 38),(R Z2757 u38 38)⟩⟩,⟨⟨(R u65 Z227 65),(R Z3982 u72 72),(R Z7227 u24 24),(R u65 Z227 65)⟩,⟨Z1195,(R Z4816 u72 72),Z1195,Z1195⟩,⟨(R u103 Z2029 103),Z5438,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R Z2889 u104 104),Z6036,(R Z2889 u104 104),(R Z2889 u104 104)⟩⟩,⟨⟨Z465,Z4239,Z7525,Z465⟩,⟨Z1388,(R Z5086 u84 84),Z1388,Z1388⟩,⟨(R u45 Z2332 45),Z5545,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z6456 u24 24),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z722,Z4490,Z7700,Z722⟩,⟨(R u29 Z1508 29),(R Z5203 u84 84),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u49 Z2531 49),(R Z5663 u38 38),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3460,Z6762,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3797,(R Z6984 u104 104),(R u65 Z64 65)⟩,⟨(R u93 Z1077 93),Z4706,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u44 Z1829 44),(R Z5353 u84 84),(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨Z2781,(R Z5812 u38 38),Z2781,Z2781⟩⟩,⟨⟨Z291,(R Z4031 u72 72),Z7310,Z291⟩,⟨(R u93 Z1281 93),(R (R Z4840 u38 38) u72 72),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u44 Z2152 44),(R Z5462 u96 96),(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨Z2965,Z6184,Z2965,Z2965⟩⟩,⟨⟨(R u12 Z516 12),(R (R Z4286 u84 84) u106 106),(R (R Z7570 u24 24) u104 104),(R u12 Z516 12)⟩,⟨Z1410,(R Z5106 u38 38),Z1410,Z1410⟩,⟨(R u45 Z2395 45),Z5575,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨(R u128 Z3244 128),Z6520,(R u128 Z3244 128),(R u128 Z3244 128)⟩⟩,⟨⟨(R (R u80 (R Z827 u72 72) 80) u96 96),(R Z4530 u96 96),Z7735,(R (R u80 (R Z827 u72 72) 80) u96 96)⟩,⟨(R u29 Z1565 29),(R Z5228 u106 106),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2578 49),Z5693,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3519,Z6808,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3843,Z7092,(R u1 Z101 1)⟩,⟨Z1132,(R Z4769 u72 72),Z1132,Z1132⟩,⟨(R Z1868 u108 108),(R Z5381 u84 84),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨Z2817,Z5858,Z2817,Z2817⟩⟩,⟨⟨(R Z324 u39 39),(R Z4154 u38 38),(R Z7345 u104 104),(R Z324 u39 39)⟩,⟨Z1336,(R Z4867 u72 72),Z1336,Z1336⟩,⟨(R Z2240 u108 108),(R Z5493 u106 106),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3018,(R Z6353 u24 24),Z3018,Z3018⟩⟩,⟨⟨(R Z560 u76 76),Z4350,Z7601,(R Z560 u76 76)⟩,⟨(R u29 Z1468 29),(R Z5142 u96 96),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u128 (R u80 Z2471 80) 128),(R Z5604 u96 96),(R u128 (R u80 Z2471 80) 128),(R u128 (R u80 Z2471 80) 128)⟩,⟨Z3325,Z6592,Z3325,Z3325⟩⟩,⟨⟨Z901,Z4567,Z901,Z901⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R Z5259 u38 38) u96 96),(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2616 113),(R (R Z5720 u38 38) u96 96),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3594,Z6830,Z3594,Z3594⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3649,Z6872,(R u65 Z19 65)⟩,⟨Z962,(R Z4614 u38 38),Z962,Z962⟩,⟨(R Z1760 u106 106),(R Z5294 u106 106),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u113 Z2714 113),(R Z5757 u38 38),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u12 Z161 12),Z3879,Z7205,(R u12 Z161 12)⟩,⟨(R Z1172 u24 24),(R Z4800 u72 72),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R u103 Z2015 103),Z5419,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨(R (R Z2865 u24 24) u64 64),(R Z5984 u24 24),(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4211 u96 96),(R Z7508 u24 24),(R u1 Z408 1)⟩,⟨Z1369,(R Z4900 u72 72),Z1369,Z1369⟩,⟨(R u109 Z2316 109),Z5527,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u128 (R u124 Z3085 124) 128),Z6412,(R u128 (R u124 Z3085 124) 128),(R u128 (R u124 Z3085 124) 128)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z4434 u38 38),(R (R Z7664 u24 24) u104 104),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1496 93),Z5181,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u113 Z2518 113),Z5643,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3397,Z6720,Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3762,Z6953,(R u1 Z36 1)⟩,⟨Z1004,Z4675,Z1004,Z1004⟩,⟨(R u103 Z1810 103),(R Z5330 u84 84),(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨Z2768,(R (R Z5796 u38 38) u106 106),Z2768,Z2768⟩⟩,⟨⟨Z247,(R Z4002 u72 72),(R Z7236 u24 24),Z247⟩,⟨Z1199,(R Z4821 u72 72),Z1199,Z1199⟩,⟨Z2050,(R Z5445 u38 38),Z2050,Z2050⟩,⟨(R u113 Z2921 113),Z6057,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z476,Z4251,Z7529,Z476⟩,⟨Z1394,Z5090,Z1394,Z1394⟩,⟨(R u45 Z2339 45),(R (R Z5552 u38 38) u106 106),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R Z3181 u64 64),(R Z6476 u24 24),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R Z748 u16 16),Z4496,(R Z7707 u104 104),(R Z748 u16 16)⟩,⟨(R u93 Z1532 93),Z5210,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u113 Z2551 113),Z5670,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3467,Z6773,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3811,Z7039,(R u65 Z68 65)⟩,⟨Z1095,Z4719,Z1095,Z1095⟩,⟨Z1834,(R (R Z5363 u84 84) u96 96),Z1834,Z1834⟩,⟨Z2785,(R Z5839 u106 106),Z2785,Z2785⟩⟩,⟨⟨(R Z295 u72 72),(R Z4046 u72 72),Z7315,(R Z295 u72 72)⟩,⟨(R u93 Z1293 93),(R Z4848 u72 72),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u44 Z2197 44),Z5469,(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨(R u124 Z2976 124),Z6200,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨(R u12 Z522 12),(R Z4296 u84 84),(R Z7575 u24 24),(R u12 Z522 12)⟩,⟨Z1414,Z5117,Z1414,Z1414⟩,⟨(R u109 Z2411 109),Z5580,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨(R u128 Z3293 128),Z6534,(R u128 Z3293 128),(R u128 Z3293 128)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4535 u96 96),Z7761,(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1569 29),Z5237,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u49 Z2588 49),Z5701,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3531,Z6814,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3849,(R Z7107 u24 24),(R u65 Z115 65)⟩,⟨Z1136,(R Z4774 u72 72),Z1136,Z1136⟩,⟨(R u109 Z1905 109),(R (R Z5386 u38 38) u84 84),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u103 Z2823 103),Z5868,(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨(R u103 Z341 103),Z4165,(R Z7372 u104 104),(R u103 Z341 103)⟩,⟨Z1343,(R (R Z4872 u38 38) u72 72),Z1343,Z1343⟩,⟨(R u44 (R u12 Z2246 12) 44),Z5498,(R u44 (R u12 Z2246 12) 44),(R u44 (R u12 Z2246 12) 44)⟩,⟨(R Z3024 u60 60),Z6362,(R Z3024 u60 60),(R Z3024 u60 60)⟩⟩,⟨⟨(R u12 Z567 12),Z4367,Z7625,(R u12 Z567 12)⟩,⟨(R u29 Z1473 29),Z5151,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u49 Z2492 49),(R Z5610 u106 106),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3335,(R Z6612 u104 104),Z3335,Z3335⟩⟩,⟨⟨Z926,Z4572,Z926,Z926⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5264 u96 96),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2647,(R (R Z5732 u96 96) u106 106),Z2647,Z2647⟩,⟨Z3615,Z6836,Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3691,(R Z6889 u24 24),(R u65 Z23 65)⟩,⟨(R Z983 u84 84),(R Z4650 u106 106),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1765,Z5299,Z1765,Z1765⟩,⟨Z2734,(R Z5769 u106 106),Z2734,Z2734⟩⟩,⟨⟨(R (R Z190 u72 72) u84 84),Z3883,Z7210,(R (R Z190 u72 72) u84 84)⟩,⟨Z1179,(R Z4807 u72 72),Z1179,Z1179⟩,⟨(R u103 Z2021 103),(R Z5424 u106 106),(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨Z2870,(R Z5998 u104 104),Z2870,Z2870⟩⟩,⟨⟨(R u65 Z440 65),(R Z4219 u38 38),Z7513,(R u65 Z440 65)⟩,⟨Z1376,Z5063,Z1376,Z1376⟩,⟨(R u109 Z2321 109),(R (R Z5535 u96 96) u106 106),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u124 Z3093 124),Z6428,(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨(R Z692 u16 16),Z4451,(R Z7678 u24 24),(R Z692 u16 16)⟩,⟨Z1500,Z5188,Z1500,Z1500⟩,⟨(R u49 Z2523 49),Z5649,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3434,Z6751,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3767,(R Z6959 u24 24),(R u1 Z40 1)⟩,⟨(R Z1014 u24 24),Z4690,(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨(R u44 Z1820 44),(R (R Z5341 u84 84) u96 96),(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨Z2772,(R (R Z5801 u38 38) u106 106),Z2772,Z2772⟩⟩,⟨⟨Z261,(R (R Z4015 u38 38) u72 72),Z7245,Z261⟩,⟨(R (R Z1251 u72 72) u96 96),(R (R Z4827 u72 72) u96 96),(R (R Z1251 u72 72) u96 96),(R (R Z1251 u72 72) u96 96)⟩,⟨(R Z2055 u39 39),Z5452,(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨(R u113 Z2934 113),Z6114,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z506 u76 76),(R (R Z4270 u84 84) u96 96),(R Z7541 u104 104),(R Z506 u76 76)⟩,⟨Z1401,(R Z5095 u106 106),Z1401,Z1401⟩,⟨(R u109 Z2363 109),(R Z5558 u38 38),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3211,(R Z6485 u24 24),Z3211,Z3211⟩⟩,⟨⟨(R u80 Z758 80),Z4511,Z7719,(R u80 Z758 80)⟩,⟨(R u93 Z1536 93),(R Z5215 u106 106),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u113 Z2555 113),(R Z5675 u38 38),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3498,Z6795,Z3498,Z3498⟩⟩⟩,⟨⟨⟨Z87,Z3821,(R Z7083 u24 24),Z87⟩,⟨(R Z1117 u24 24),(R Z4753 u72 72),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨(R u44 Z1838 44),(R (R Z5369 u84 84) u96 96),(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨Z2792,(R Z5845 u106 106),Z2792,Z2792⟩⟩,⟨⟨Z300,Z4131,(R Z7320 u24 24),Z300⟩,⟨Z1316,(R (R Z4853 u72 72) u96 96),Z1316,Z1316⟩,⟨Z2229,(R Z5475 u38 38),Z2229,Z2229⟩,⟨(R u124 Z2987 124),(R Z6248 u24 24),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨Z550,(R Z4310 u84 84),Z7582,Z550⟩,⟨(R u12 Z1419 12),Z5123,(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨(R u109 Z2421 109),Z5593,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨(R u128 (R u124 Z3301 124) 128),Z6548,(R u128 (R u124 Z3301 124) 128),(R u128 (R u124 Z3301 124) 128)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4547 u96 96),(R Z7803 u104 104),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1593 93),(R Z5247 u96 96),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2602 113),(R (R Z5710 u96 96) u106 106),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3564,(R Z6819 u24 24),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3855,(R Z7116 u24 24),(R u65 Z125 65)⟩,⟨Z1142,(R Z4780 u72 72),Z1142,Z1142⟩,⟨(R u109 Z1917 109),(R (R Z5398 u84 84) u106 106),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u103 Z2830 103),Z5938,(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨(R u103 Z345 103),Z4172,Z7490,(R u103 Z345 103)⟩,⟨Z1348,(R (R Z4884 u72 72) u106 106),Z1348,Z1348⟩,⟨(R u44 Z2253 44),Z5504,(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨(R u124 Z3030 124),(R Z6370 u104 104),(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨(R u44 (R u12 Z574 12) 44),Z4381,(R Z7637 u24 24),(R u44 (R u12 Z574 12) 44)⟩,⟨(R u93 Z1484 93),Z5156,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u49 Z2505 49),Z5616,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3351,Z6656,Z3351,Z3351⟩⟩,⟨⟨(R Z930 u84 84),Z4587,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5270 u106 106),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2653 u60 60),(R (R Z5737 u96 96) u106 106),(R Z2653 u60 60),(R Z2653 u60 60)⟩,⟨Z3619,Z6842,Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3729,Z6918,(R u65 Z27 65)⟩,⟨Z988,(R Z4656 u106 106),Z988,Z988⟩,⟨Z1789,Z5305,Z1789,Z1789⟩,⟨Z2745,Z5774,Z2745,Z2745⟩⟩,⟨⟨Z194,(R Z3895 u72 72),Z7216,Z194⟩,⟨Z1183,(R Z4812 u72 72),Z1183,Z1183⟩,⟨(R (R u103 Z2025 103) u104 104),Z5429,(R (R u103 Z2025 103) u104 104),(R (R u103 Z2025 103) u104 104)⟩,⟨(R u128 Z2877 128),Z6012,(R u128 Z2877 128),(R u128 Z2877 128)⟩⟩,⟨⟨(R u65 Z452 65),Z4230,Z7519,(R u65 Z452 65)⟩,⟨Z1382,(R Z5078 u84 84),Z1382,Z1382⟩,⟨(R u109 Z2326 109),(R Z5540 u96 96),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z6444,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u80 Z709 80),Z4467,Z7692,(R u80 Z709 80)⟩,⟨(R u29 Z1504 29),(R Z5196 u84 84),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u49 Z2527 49),(R (R Z5656 u96 96) u106 106),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3454,Z6755,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3774,(R (R Z6974 u24 24) u104 104),(R u1 Z44 1)⟩,⟨(R u29 Z1057 29),Z4701,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1825,(R Z5347 u84 84),Z1825,Z1825⟩,⟨Z2777,(R Z5806 u38 38),Z2777,Z2777⟩⟩,⟨⟨Z281,(R Z4025 u72 72),Z7290,Z281⟩,⟨(R u29 Z1255 29),(R Z4833 u72 72),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u109 Z2128 109),(R (R Z5457 u96 96) u106 106),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2952,(R Z6140 u104 104),Z2952,Z2952⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),(R Z4276 u84 84),Z7559,(R (R Z511 u76 76) u106 106)⟩,⟨Z1406,Z5100,Z1406,Z1406⟩,⟨(R u45 Z2383 45),(R Z5570 u106 106),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨(R Z3235 u64 64),Z6500,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u80 Z807 80),(R (R Z4519 u38 38) u96 96),Z7727,(R u80 Z807 80)⟩,⟨(R u29 Z1555 29),Z5220,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨Z2574,(R Z5688 u106 106),Z2574,Z2574⟩,⟨Z3506,Z6803,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3829,(R Z7087 u104 104),(R u1 Z91 1)⟩,⟨Z1122,(R Z4762 u72 72),Z1122,Z1122⟩,⟨Z1860,(R Z5376 u84 84),Z1860,Z1860⟩,⟨Z2809,(R Z5852 u106 106),Z2809,Z2809⟩⟩,⟨⟨Z308,(R Z4146 u96 96),(R Z7334 u24 24),Z308⟩,⟨Z1327,(R (R Z4859 u38 38) u72 72),Z1327,Z1327⟩,⟨(R Z2236 u108 108),(R Z5480 u38 38),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3011,Z6272,Z3011,Z3011⟩⟩,⟨⟨Z556,(R Z4326 u96 96),Z7586,Z556⟩,⟨(R u12 Z1427 12),Z5134,(R u12 Z1427 12),(R u12 Z1427 12)⟩,⟨Z2435,(R (R Z5599 u38 38) u96 96),Z2435,Z2435⟩,⟨Z3317,(R Z6572 u104 104),Z3317,Z3317⟩⟩,⟨⟨Z883,(R Z4555 u38 38),Z7844,Z883⟩,⟨(R (R Z1628 u24 24) u64 64),Z5254,(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u113 Z2612 113),(R Z5715 u96 96),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3575,(R Z6825 u24 24),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3866,Z7126,(R u65 Z129 65)⟩,⟨Z1146,(R (R (R Z4788 u72 72) u84 84) u96 96),Z1146,Z1146⟩,⟨Z1968,(R Z5407 u84 84),Z1968,Z1968⟩,⟨Z2835,Z5960,Z2835,Z2835⟩⟩,⟨⟨Z357,Z4186,Z7495,Z357⟩,⟨Z1354,(R Z4889 u72 72),Z1354,Z1354⟩,⟨(R (R u44 Z2263 44) u60 60),(R Z5514 u106 106),(R (R u44 Z2263 44) u60 60),(R (R u44 Z2263 44) u60 60)⟩,⟨(R u124 Z3034 124),Z6388,(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨(R u44 (R u12 Z581 12) 44),Z4399,(R Z7641 u24 24),(R u44 (R u12 Z581 12) 44)⟩,⟨(R u93 Z1488 93),(R Z5163 u38 38),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u113 Z2509 113),(R Z5623 u38 38),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3372,Z6676,Z3372,Z3372⟩⟩,⟨⟨Z934,(R (R Z4595 u38 38) u106 106),Z934,Z934⟩,⟨(R Z1734 u38 38),Z5276,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u124 Z2665 124),(R Z5742 u96 96),(R u124 Z2665 124),(R u124 Z2665 124)⟩,⟨Z3635,Z6850,Z3635,Z3635⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34834 ok34834)
