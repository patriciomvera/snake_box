import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H3_R1_H3_R1_H1_R1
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
private def s28417 : Store4 := (node (node (node (node (node (node (lf 77978150488493595035746308) (lf 1080971124496269356) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11142112669538808283150) (lf 900814489917128748) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 16443482261) (lf 12349177868) (lf 16443482261) (lf 16443482261)) (lf 135805995245751)) (node (node (lf 92368171745412) (lf 94560953008144) (lf 92368171745412) (lf 92368171745412)) (node (lf 101717107859607) (lf 9298239976024551850036) (lf 101717107859607) (lf 101717107859607)) (node (lf 12986944728738600517712) (lf 114360350015526) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3514795)) (node (node (lf 12282159251) (lf 1135024762163740688) (lf 12282159251) (lf 12282159251)) (node (lf 97926681079912863791333380) (lf 1130531059349127182) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7047028777) (lf 9076734940747651481668) (lf 7047028777) (lf 7047028777)) (lf 3457357)) (node (node (lf 100616656707719) (lf 1144031961552699420) (lf 100616656707719) (lf 100616656707719)) (node (lf 1663051) (lf 1130531064315183192) (lf 1663051) (lf 1663051)) (lf 17114718443) (lf 117660831105040))) (node (node (node (lf 1089541) (lf 1135006070465789987) (lf 1089541) (lf 1089541)) (node (lf 3691421747) (lf 9372026947921477763116) (lf 3691421747) (lf 3691421747)) (node (lf 135804250415255) (lf 1153029266142167052) (lf 135804250415255) (lf 135804250415255)) (lf 206716105818200)) (node (node (lf 15944059559947) (lf 92364077334544) (lf 15944059559947) (lf 15944059559947)) (node (lf 101717040857256) (lf 9298239977124063477814) (lf 101717040857256) (lf 101717040857256)) (node (lf 1925315) (lf 15973417070) (lf 1925315) (lf 1925315)) (lf 3391773)) (node (node (lf 221203) (lf 1080956277062172700) (lf 221203) (lf 221203)) (node (lf 14430036103) (lf 1130534359494672422) (lf 14430036103) (lf 14430036103)) (node (lf 16040960235) (lf 1153055658985029712) (lf 16040960235) (lf 16040960235)) (lf 3539297)) (node (node (lf 1333122667058069512) (lf 810740297004122152) (lf 1333122667058069512) (lf 1333122667058069512)) (node (lf 14027415751) (lf 1152998479547695112) (lf 14027415751) (lf 14027415751)) (lf 1657386792527921232) (lf 107214061027356))) (node (node (node (lf 11074117765) (lf 1144024269602144328) (lf 11074117765) (lf 11074117765)) (node (lf 11363716799950764785684) (lf 1080959575597350958) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 729161) (lf 82473304375316) (lf 729161) (lf 729161)) (lf 141304224719085)) (node (node (lf 1171595) (lf 819750793317302288) (lf 1171595) (lf 1171595)) (node (lf 1548349) (lf 138546787385420) (lf 1548349) (lf 1548349)) (node (lf 16443580645) (lf 127557845188696) (lf 16443580645) (lf 16443580645)) (lf 3457325)) (node (node (lf 29140078370853) (lf 95662612267036) (lf 29140078370853) (lf 29140078370853)) (node (lf 57730333745221) (lf 2097179) (lf 57730333745221) (lf 57730333745221)) (lf 68726792233005) (lf 3309943)) (node (node (lf 3154485291) (lf 963862685006004264) (lf 3154485291) (lf 3154485291)) (node (lf 53331750395977) (lf 134149546344456) (lf 53331750395977) (lf 53331750395977)) (lf 7986913395) (lf 131954482479132))) (node (node (node (lf 13355786375) (lf 1144031966183538774) (lf 13355786375) (lf 13355786375)) (node (lf 9002857885867424759972) (lf 900818886621462580) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1728715) (lf 936849887629803542) (lf 1728715) (lf 1728715)) (lf 140204511772910)) (node (node (lf 12013707411) (lf 100062001020944) (lf 12013707411) (lf 12013707411)) (node (lf 1548473) (lf 1130511267736879112) (lf 1548473) (lf 1548473)) (node (lf 16040927463) (lf 1044943977549987910) (lf 16040927463) (lf 16040927463)) (lf 3522875)) (node (node (lf 125906229436549) (lf 100062001020956) (lf 125906229436549) (lf 125906229436549)) (node (lf 119311039013061) (lf 1130538759554515012) (lf 119311039013061) (lf 119311039013061)) (lf 69826572574827) (lf 3383707)) (node (node (lf 95119232770189) (lf 8855220876281263800364) (lf 95119232770189) (lf 95119232770189)) (node (lf 1728659) (lf 8560181037701221892104) (lf 1728659) (lf 1728659)) (lf 16980549861) (lf 107213658783784)))) (node (node (node (node (lf 1335429) (lf 878300895061114926) (lf 1335429) (lf 1335429)) (node (lf 11142328850567594819598) (lf 94564443062316) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1098999269854691476) (lf 129751768203276) (lf 1098999269854691476) (lf 1098999269854691476)) (lf 135805189939383)) (node (node (lf 109962438189190) (lf 109955994845200) (lf 109962438189190) (lf 109962438189190)) (node (lf 135801968418983) (lf 963870381587398710) (lf 135801968418983) (lf 135801968418983)) (node (lf 1585320401323098192) (lf 134151559610406) (lf 1585320401323098192) (lf 1585320401323098192)) (lf 3457291)) (node (node (lf 14429642887) (lf 139646433230864) (lf 14429642887) (lf 14429642887)) (node (lf 13490495621) (lf 1130512368053829652) (lf 13490495621) (lf 13490495621)) (node (lf 128108608430249) (lf 1153040265016705092) (lf 128108608430249) (lf 128108608430249)) (lf 3424599)) (node (node (lf 6715398561535624495238) (lf 1135039055815114780) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1925323) (lf 1130534363923857512) (lf 1925323) (lf 1925323)) (lf 140203773452463) (lf 131948912074768))) (node (node (node (lf 4630585349) (lf 107214598144054) (lf 4630585349) (lf 4630585349)) (node (lf 12282405043) (lf 7896017207143898185774) (lf 12282405043) (lf 12282405043)) (node (lf 972895731106496662) (lf 1153035863212032012) (lf 972895731106496662) (lf 972895731106496662)) (lf 1040507)) (node (node (lf 42334217707533) (lf 1144006672784883728) (lf 42334217707533) (lf 42334217707533)) (node (lf 516147) (lf 1080973869248512072) (lf 516147) (lf 516147)) (node (lf 8929278100447367282850) (lf 108864805060676) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3522845)) (node (node (lf 10478164998020038606868) (lf 810742494416699420) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 48933166964805) (lf 1507355) (lf 48933166964805) (lf 48933166964805)) (lf 16040943787) (lf 3342691)) (node (node (lf 128105521160359) (lf 9371756729744811786280) (lf 128105521160359) (lf 128105521160359)) (node (lf 14027382927) (lf 82472499068936) (lf 14027382927) (lf 14027382927)) (lf 141303419363561) (lf 100060054863900))) (node (node (node (lf 13221798021) (lf 6443073603) (lf 13221798021) (lf 13221798021)) (node (lf 101716973740181) (lf 9298122879135705120814) (lf 101716973740181) (lf 101716973740181)) (node (lf 761939) (lf 114359142055956) (lf 761939) (lf 761939)) (lf 9445872513900345000124)) (node (node (lf 1433743) (lf 1080959575597105168) (lf 1433743) (lf 1433743)) (node (lf 4094009373) (lf 1144052852273938508) (lf 4094009373) (lf 4094009373)) (node (lf 15906676901) (lf 129757942218856) (lf 15906676901) (lf 15906676901)) (lf 3375413)) (node (node (lf 88255274414894044227608610) (lf 1135002771930857500) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 57729796874249) (lf 138002669437008) (lf 57729796874249) (lf 57729796874249)) (lf 139104127639725) (lf 3449251)) (node (node (lf 11611234443) (lf 1144006672785178664) (lf 11611234443) (lf 11611234443)) (node (lf 53331750395921) (lf 891813890416492552) (lf 53331750395921) (lf 53331750395921)) (lf 16577880243) (lf 139646432993308))) (node (node (node (lf 13355901063) (lf 138546787385379) (lf 13355901063) (lf 13355901063)) (node (lf 9002857885867424645268) (lf 963869282075770932) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1810525) (lf 1153035863883120662) (lf 1810525) (lf 1810525)) (lf 17249050865)) (node (node (lf 1946329107) (lf 109956263641104) (lf 1946329107) (lf 1946329107)) (node (lf 1597507) (lf 1130531058946473992) (lf 1597507) (lf 1597507)) (node (lf 16577847527) (lf 1044953873154637912) (lf 16577847527) (lf 16577847527)) (lf 3195205)) (node (node (lf 8412526037914533249156) (lf 109956263641116) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 119310502109321) (lf 1130522267014070342) (lf 119310502109321) (lf 119310502109321)) (lf 69826572574767) (lf 3506559)) (node (node (lf 130303739076749) (lf 7896017206044386557996) (lf 130303739076749) (lf 130303739076749)) (node (lf 16443449555) (lf 1153035862943596552) (lf 16443449555) (lf 16443449555)) (lf 1135041812513980596) (lf 1144021519011135528)))) (node (node (node (node (lf 1335431) (lf 98961147199523) (lf 1335431) (lf 1335431)) (node (lf 131403384971407) (lf 963864884700430380) (lf 131403384971407) (lf 131403384971407)) (node (lf 1761367) (lf 891813890684928012) (lf 1761367) (lf 1761367)) (lf 1112522164304265398)) (node (node (lf 9597722763) (lf 131948911755280) (lf 9597722763) (lf 9597722763)) (node (lf 1107986675685277862) (lf 1144014369366573110) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 1990885) (lf 1153035864956862502) (lf 1990885) (lf 1990885)) (lf 3457297)) (node (node (lf 5972877333) (lf 774711497837576220) (lf 5972877333) (lf 5972877333)) (node (lf 1630279) (lf 1130531059885998102) (lf 1630279) (lf 1630279)) (node (lf 132506789159081) (lf 8560226107782356140102) (lf 132506789159081) (lf 132506789159081)) (lf 3440987)) (node (node (lf 8486322024707295297670) (lf 774711499985092648) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 44535388872717) (lf 1130537662727225452) (lf 44535388872717) (lf 44535388872717)) (lf 1974385) (lf 139646432993296))) (node (node (node (lf 2483200005) (lf 1135014320695902262) (lf 2483200005) (lf 2483200005)) (node (lf 16308953267) (lf 7379517380278345973806) (lf 16308953267) (lf 16308953267)) (node (lf 1777753) (lf 1153056753933271052) (lf 1777753) (lf 1777753)) (lf 2056435)) (node (node (lf 11543879818) (lf 900814488306286608) (lf 11543879818) (lf 11543879818)) (node (lf 94905178124558540946620442) (lf 1080973869248675912) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 7047258181) (lf 17181474884) (lf 7047258181) (lf 7047258181)) (lf 3162407)) (node (node (lf 1228942) (lf 963864884028997660) (lf 1228942) (lf 1228942)) (node (lf 57729796874311) (lf 16845946950) (lf 57729796874311) (lf 57729796874311)) (lf 68727060930667) (lf 3178861)) (node (node (lf 128104447385737) (lf 8855256902879259574312) (lf 128104447385737) (lf 128104447385737)) (node (lf 16040681615) (lf 1153012773199069192) (lf 16040681615) (lf 16040681615)) (lf 132507057856721) (lf 5100822556))) (node (node (node (lf 4764803079) (lf 138546787221571) (lf 4764803079) (lf 4764803079)) (node (lf 103916265447589) (lf 1144009971320225838) (lf 103916265447589) (lf 103916265447589)) (node (lf 778315) (lf 1107986673335975956) (lf 778315) (lf 778315)) (lf 14093884496544902529118)) (node (node (lf 44531361882121) (lf 963869282075574288) (lf 44531361882121) (lf 44531361882121)) (node (lf 1548461) (lf 9298239994716249522262) (lf 1548461) (lf 1548461)) (node (lf 1892455) (lf 135255768875116) (lf 1892455) (lf 1892455)) (lf 3408183)) (node (node (lf 99517413531813) (lf 963869282075574300) (lf 99517413531813) (lf 99517413531813)) (node (lf 114912455614661) (lf 138005085356148) (lf 114912455614661) (lf 114912455614661)) (lf 139104127590573) (lf 3375485)) (node (node (lf 8633859947400709554314) (lf 1080956277062631464) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 62127843385361) (lf 140749837500424) (lf 62127843385361) (lf 62127843385361)) (lf 8389566579) (lf 900827139132686376))) (node (node (node (lf 1140924421) (lf 139646433230915) (lf 1140924421) (lf 1140924421)) (node (lf 11437260579116744491030) (lf 1144013269854945332) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 8389369933) (lf 114360215797796) (lf 8389369933) (lf 8389369933)) (lf 3195139)) (node (node (lf 12147925125) (lf 1144024264971190288) (lf 12147925125) (lf 12147925125)) (node (lf 680003) (lf 1130484879725854732) (lf 680003) (lf 680003)) (node (lf 16577781927) (lf 140753864425588) (lf 16577781927) (lf 16577781927)) (lf 3162439)) (node (node (lf 30239724199943) (lf 117653516156956) (lf 30239724199943) (lf 30239724199943)) (node (lf 128107132035209) (lf 1130538759688732742) (lf 128107132035209) (lf 128107132035209)) (lf 16175194347) (lf 13086457872)) (node (node (lf 1062952877763674252) (lf 9371756731943835041836) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 14832836805) (lf 78074720927756) (lf 14832836805) (lf 14832836805)) (lf 8523800663) (lf 900827139401121836)))) (node (node (node (node (lf 1597579) (lf 98966986031156) (lf 1597579) (lf 1597579)) (node (lf 130853629149326) (lf 1080958476085887020) (lf 130853629149326) (lf 130853629149326)) (node (lf 103367511432038939215151126) (lf 1098979473544347660) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 7986913369)) (node (node (lf 13624270987) (lf 783718697226534928) (lf 13624270987) (lf 13624270987)) (node (lf 12416639157) (lf 9371909859828724056118) (lf 12416639157) (lf 12416639157)) (node (lf 1990887) (lf 13960151120) (lf 1990887) (lf 1990887)) (lf 3375385)) (node (node (lf 153937533648916) (lf 900812289282998300) (lf 153937533648916) (lf 153937533648916)) (node (lf 15503794375) (lf 1130512369261789222) (lf 15503794375) (lf 15503794375)) (node (lf 1049465172316979368) (lf 1153049061244076102) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3440993)) (node (node (lf 57727112241161) (lf 9371720700947792756776) (lf 57727112241161) (lf 57727112241161)) (node (lf 100344237589254090412032012) (lf 140754334695542) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 62129722695761) (lf 94568939094044))) (node (node (node (lf 10000343173) (lf 109957605818435) (lf 10000343173) (lf 10000343173)) (node (lf 64324987412517) (lf 9297978763947629002798) (lf 64324987412517) (lf 64324987412517)) (node (lf 729175) (lf 114358739402766) (lf 729175) (lf 729175)) (lf 14020088513050675347516)) (node (node (lf 25839664226315) (lf 1080958476085461008) (lf 25839664226315) (lf 25839664226315)) (node (lf 1466539) (lf 1080981565829988428) (lf 1466539) (lf 1466539)) (node (lf 7852564549) (lf 127557308317776) (lf 7852564549) (lf 7852564549)) (lf 3326247)) (node (node (lf 1368227) (lf 1144008871808172060) (lf 1368227) (lf 1368227)) (node (lf 57729259986953) (lf 16846258284) (lf 57729259986953) (lf 57729259986953)) (lf 62129722662989) (lf 3457393)) (node (node (lf 1044928033423917192) (lf 900812290893873192) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 130855844003982) (lf 114358336749576) (lf 130855844003982) (lf 130855844003982)) (lf 1085498367919587536) (lf 10939531292))) (node (node (node (lf 4765048839) (lf 117654187327555) (lf 4765048839) (lf 4765048839)) (node (lf 134702591025301) (lf 7896026217641687826484) (lf 134702591025301) (lf 134702591025301)) (node (lf 104576584825608356753915930) (lf 12349259798) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 141304358953199)) (node (node (lf 1225023080250851336) (lf 1144013269854748688) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 16980091053) (lf 1144046255204073568) (lf 16980091053) (lf 16980091053)) (node (lf 7449927751) (lf 17181884534) (lf 7449927751) (lf 7449927751)) (lf 3359035)) (node (node (lf 125906229469349) (lf 1144013269854748700) (lf 125906229469349) (lf 125906229469349)) (node (lf 114912455614601) (lf 1130517868833275972) (lf 114912455614601) (lf 114912455614601)) (lf 1135039063399415980) (lf 3473789)) (node (node (lf 11068532865973856059428) (lf 9372080988917983051816) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 7718232147) (lf 8560172030501967134728) (lf 7718232147) (lf 7718232147)) (lf 7852564533) (lf 963877533915988008))) (node (node (node (lf 4899282953) (lf 1144046259834699888) (lf 4899282953) (lf 4899282953)) (node (lf 11437512784544503480342) (lf 9371909858729212428340) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 6510338135) (lf 1071957877390688292) (lf 6510338135) (lf 6510338135)) (lf 3350935)) (node (node (lf 5838659603) (lf 138546787221520) (lf 5838659603) (lf 5838659603)) (node (lf 1728707) (lf 16845471756) (lf 1728707) (lf 1728707)) (node (lf 7584161895) (lf 8560181070686570725444) (lf 7584161895) (lf 7584161895)) (lf 3457353)) (node (node (lf 88859811120685952352403462) (lf 139646433067036) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 8560226109437932765320) (lf 1130533262801600592) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 132507192058031) (lf 107214597963792)) (node (node (lf 25841409253391) (lf 8855256905078282829868) (lf 25841409253391) (lf 25841409253391)) (node (lf 14564237461) (lf 7969660049559096819724) (lf 14564237461) (lf 14564237461)) (lf 69826975031351) (lf 94564442800163))))) (node (node (node (node (node (lf 1106053) (lf 1135001675037114412) (lf 1106053) (lf 1106053)) (node (lf 11142328850567594852390) (lf 9298059827641410191404) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 16443285653) (lf 114358605185036) (lf 16443285653) (lf 16443285653)) (lf 140204310323415)) (node (node (lf 109960357789828) (lf 95660598853648) (lf 109960357789828) (lf 109960357789828)) (node (lf 135802102669479) (lf 9372080995515052818484) (lf 135802102669479) (lf 135802102669479)) (node (lf 1585320401457348696) (lf 118758396592166) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3383707)) (node (node (lf 14429642899) (lf 1144031961552699408) (lf 14429642899) (lf 14429642899)) (node (lf 11953940559313576148996) (lf 9933119508) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 108807456308923179341512744) (lf 1153035866970128452) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3490125)) (node (node (lf 127005875314855) (lf 131948912312348) (lf 127005875314855) (lf 127005875314855)) (node (lf 7181279307) (lf 1130537661385048152) (lf 7181279307) (lf 7181279307)) (lf 140203773485231) (lf 10939531280))) (node (node (node (lf 872488965) (lf 1135014320561684532) (lf 872488965) (lf 872488965)) (node (lf 3557187603) (lf 9372080991117006307372) (lf 3557187603) (lf 3557187603)) (node (lf 135804116164759) (lf 7674737324360576057356) (lf 135804116164759) (lf 135804116164759)) (lf 206716105719896)) (node (node (lf 15944059559941) (lf 92365419511824) (lf 15944059559941) (lf 15944059559941)) (node (lf 516157) (lf 9372080996614564446262) (lf 516157) (lf 516157)) (node (lf 1925283) (lf 16376070260) (lf 1925283) (lf 1925283)) (lf 3440925)) (node (node (lf 221195) (lf 1134999473395925020) (lf 221195) (lf 221195)) (node (lf 8486466154191170060422) (lf 1130537658029604902) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15906726091) (lf 1153051261475323992) (lf 15906726091) (lf 15906726091)) (lf 3162467)) (node (node (lf 101716168335525) (lf 7896017203845363302440) (lf 101716168335525) (lf 101716168335525)) (node (lf 16040730827) (lf 78074452492296) (lf 16040730827) (lf 16040730827)) (lf 132507192107241) (lf 98959536447516))) (node (node (node (lf 13221601413) (lf 117653516156995) (lf 13221601413) (lf 13221601413)) (node (lf 93091568025196665124454420) (lf 1135002771931103278) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 14564384969) (lf 91269397528596) (lf 14564384969) (lf 14564384969)) (lf 141304224719069)) (node (node (lf 11745222795) (lf 95662612267024) (lf 11745222795) (lf 11745222795)) (node (lf 4094074925) (lf 139646433230924) (lf 4094074925) (lf 4094074925)) (node (lf 15638241445) (lf 129756868477016) (lf 15638241445) (lf 15638241445)) (lf 3506477)) (node (node (lf 29140078338053) (lf 963865983540641820) (lf 29140078338053) (lf 29140078338053)) (node (lf 48933166948361) (lf 2097403) (lf 48933166948361) (lf 48933166948361)) (lf 110016382146554406048989228) (lf 3375481)) (node (node (lf 3154468875) (lf 92365419806760) (lf 3154468875) (lf 3154468875)) (node (lf 62127843418185) (lf 135249057988616) (lf 62127843418185) (lf 62127843418185)) (lf 16577896691) (lf 138546787147804))) (node (node (node (lf 10134610055) (lf 131948912312355) (lf 10134610055) (lf 10134610055)) (node (lf 9002857885867424759956) (lf 900818887963639860) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 2056403) (lf 1107986673470193686) (lf 2056403) (lf 2056403)) (lf 141304359002353)) (node (node (lf 12013723795) (lf 1080963973643681808) (lf 12013723795) (lf 12013723795)) (node (lf 2105533) (lf 1130512367248523272) (lf 2105533) (lf 2105533)) (node (lf 16577798375) (lf 1071971072872398928) (lf 16577798375) (lf 16577798375)) (lf 3350935)) (node (node (lf 6641602578041397330052) (lf 1080963973643681820) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 128107132035269) (lf 140754334285892) (lf 128107132035269) (lf 128107132035269)) (lf 62129856929839) (lf 3408255)) (node (node (lf 130303739125925) (lf 9297942734051098345516) (lf 130303739125925) (lf 130303739125925)) (node (lf 16309215443) (lf 1153030365385375752) (lf 16309215443) (lf 16309215443)) (lf 139104664461493) (lf 1134999476013858856)))) (node (node (node (node (lf 1597573) (lf 95662612439086) (lf 1597573) (lf 1597573)) (node (lf 91277957943849737030778894) (lf 1080958476085723180) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 1098997070428668052) (lf 130851279847436) (lf 1098997070428668052) (lf 1098997070428668052)) (lf 1144050111280365782)) (node (node (lf 109962438189188) (lf 5100503056) (lf 109962438189188) (lf 109962438189188)) (node (lf 135801968418967) (lf 100062001201206) (lf 135801968418967) (lf 135801968418967)) (node (lf 106994141370981130044981282) (lf 17181229094) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3244303)) (node (node (lf 14429905047) (lf 1135039055815114768) (lf 14429905047) (lf 14429905047)) (node (lf 125907571875973) (lf 1130522263658627092) (lf 125907571875973) (lf 125907571875973)) (node (lf 132506789388489) (lf 1153049061109858372) (lf 132506789388489) (lf 132506789388489)) (lf 3490135)) (node (node (lf 8486322024707362447522) (lf 1144046255204073500) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 1663115) (lf 1130537662458789992) (lf 1663115) (lf 1663115)) (lf 16040911023) (lf 131954482479120))) (node (node (node (lf 1409392645) (lf 963877534855512118) (lf 1409392645) (lf 1409392645)) (node (lf 12148170899) (lf 810743596881182766) (lf 12148170899) (lf 12148170899)) (node (lf 1108004270019068054) (lf 8707836057283482812428) (lf 1108004270019068054) (lf 1108004270019068054)) (lf 1007723)) (node (node (lf 42334217805837) (lf 783720896249823248) (lf 42334217805837) (lf 42334217805837)) (node (lf 516139) (lf 1135017065582264392) (lf 516139) (lf 516139)) (node (lf 1876069) (lf 114362363281476) (lf 1876069) (lf 1876069)) (lf 3178789)) (node (node (lf 10478164998020038606860) (lf 819749693805658140) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 57729259987013) (lf 1507451) (lf 57729259987013) (lf 57729259987013)) (lf 15772246187) (lf 3178857)) (node (node (lf 128104447402121) (lf 819747496258879528) (lf 128104447402121) (lf 128104447402121)) (node (lf 16040730767) (lf 90169080578056) (lf 16040730767) (lf 16040730767)) (lf 132507192074449) (lf 107214597963804))) (node (node (node (lf 7231862348606289805445) (lf 13087014988) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 134702591025331) (lf 9371909855430677545006) (lf 134702591025331) (lf 134702591025331)) (node (lf 761931) (lf 17181081620) (lf 761931) (lf 761931)) (lf 9445872513899808129212)) (node (node (lf 9346855575561) (lf 1135002771930857488) (lf 9346855575561) (lf 9346855575561)) (node (lf 8389107757) (lf 1080981565830070358) (lf 8389107757) (lf 8389107757)) (node (lf 16443547813) (lf 130857453863016) (lf 16443547813) (lf 16443547813)) (lf 3391797)) (node (node (lf 88255274378863047984037892) (lf 819754091852234780) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 57730333745161) (lf 138003206307928) (lf 57730333745161) (lf 57730333745161)) (lf 139104396091621) (lf 3539321)) (node (node (lf 15772000427) (lf 963862685677174824) (lf 15772000427) (lf 15772000427)) (node (lf 62127843418129) (lf 936849886690279432) (lf 62127843418129) (lf 62127843418129)) (lf 16309182643) (lf 139651063988252))) (node (node (node (lf 13356032135) (lf 138549404860512) (lf 13356032135) (lf 13356032135)) (node (lf 1499191) (lf 98962489573428) (lf 1499191) (lf 1499191)) (node (lf 6510321741) (lf 91270471270436) (lf 6510321741) (lf 6510321741)) (lf 141304291885296)) (node (node (lf 1946329093) (lf 109957605818384) (lf 1946329093) (lf 1946329093)) (node (lf 565315) (lf 1130537656016338952) (lf 565315) (lf 565315)) (node (lf 16040911047) (lf 1062968271664152664) (lf 16040911047) (lf 16040911047)) (lf 3227973)) (node (node (lf 8412526040113556504708) (lf 109957605818396) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 128106595131529) (lf 1130531063107223622) (lf 128106595131529) (lf 128106595131529)) (lf 69826438324271) (lf 3539327)) (node (node (lf 846771849111306380) (lf 810742497369554988) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 14564352149) (lf 8560262102494514708488) (lf 14564352149) (lf 14564352149)) (lf 2023543) (lf 878297596391964716)))) (node (node (node (node (lf 1597575) (lf 98961147322420) (lf 1597575) (lf 1597575)) (node (lf 131403384938639) (lf 8855401020266358947884) (lf 131403384938639) (lf 131403384938639)) (node (lf 65426780905495) (lf 972878683977744396) (lf 65426780905495) (lf 65426780905495)) (lf 1144050110474928310)) (node (node (lf 11476770955) (lf 138546786828304) (lf 11476770955) (lf 11476770955)) (node (lf 1107986675685277846) (lf 963870382258569270) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 1876163) (lf 1153049059096592422) (lf 1876163) (lf 1876163)) (lf 3490065)) (node (node (lf 5972877321) (lf 783718697226534940) (lf 5972877321) (lf 5972877321)) (node (lf 12027736542807803314182) (lf 16845668388) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1080992019110461640) (lf 1153035867104346182) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3318163)) (node (node (lf 1384489) (lf 7895981175048344272936) (lf 1384489) (lf 1384489)) (node (lf 59928820162573) (lf 140754334613612) (lf 59928820162573) (lf 59928820162573)) (lf 62129856946281) (lf 139651063988240))) (node (node (node (lf 4630683653) (lf 1144021519950659638) (lf 4630683653) (lf 4630683653)) (node (lf 16308920467) (lf 819750794793762862) (lf 16308920467) (lf 16308920467)) (node (lf 6510288983) (lf 90169483231246) (lf 6510288983) (lf 6510288983)) (lf 2056427)) (node (node (lf 94567463469188) (lf 94563100622864) (lf 94567463469188) (lf 94567463469188)) (node (lf 1548467) (lf 1135017065582428232) (lf 1548467) (lf 1548467)) (node (lf 7852630117) (lf 114362497499206) (lf 7852630117) (lf 7852630117)) (lf 3211559)) (node (node (lf 303139) (lf 94564442800156) (lf 303139) (lf 303139)) (node (lf 44535120453641) (lf 16846028880) (lf 44535120453641) (lf 44535120453641)) (lf 62129722712141) (lf 3244397)) (node (node (lf 128105521160329) (lf 9297978760649094119464) (lf 128105521160329) (lf 128105521160329)) (node (lf 16040648847) (lf 12349145096) (lf 16040648847) (lf 16040648847)) (lf 141303419347153) (lf 13086851100))) (node (node (node (lf 1543626759) (lf 138551552344140) (lf 1543626759) (lf 1543626759)) (node (lf 103916265447573) (lf 9298239972726016966702) (lf 103916265447573) (lf 103916265447573)) (node (lf 778267) (lf 9002893894868871446548) (lf 778267) (lf 778267)) (lf 14093884496544902529086)) (node (node (lf 1224988445433233416) (lf 98962489376784) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 2072765) (lf 9372026971011221946454) (lf 2072765) (lf 2072765)) (node (lf 7449944167) (lf 17181802604) (lf 7449944167) (lf 7449944167)) (lf 3424567)) (node (node (lf 95119098552453) (lf 98962489376796) (lf 95119098552453) (lf 95119098552453)) (node (lf 119310502125765) (lf 138005219573878) (lf 119310502125765) (lf 119310502125765)) (lf 1135039063399416036) (lf 3391869)) (node (node (lf 1417261) (lf 1134999473396383784) (lf 1417261) (lf 1417261)) (node (lf 62128917192721) (lf 7305793433487435923464) (lf 62128917192721) (lf 62128917192721)) (lf 7852679221) (lf 92364077334563))) (node (node (node (lf 2751602697) (lf 139651063988320) (lf 2751602697) (lf 2751602697)) (node (lf 11437512784544503578662) (lf 963869282746941492) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 6241755165) (lf 127554355527716) (lf 6241755165) (lf 6241755165)) (lf 3219847)) (node (node (lf 98966046916740) (lf 117653516156944) (lf 98966046916740) (lf 98966046916740)) (node (lf 1614019) (lf 1130494775330652172) (lf 1614019) (lf 1614019)) (node (lf 15503777959) (lf 140753998643318) (lf 15503777959) (lf 15503777959)) (lf 3211591)) (node (node (lf 56628540203047) (lf 6443073564) (lf 56628540203047) (lf 56628540203047)) (node (lf 128107668906121) (lf 140754334302278) (lf 128107668906121) (lf 128107668906121)) (lf 132507192090799) (lf 107213926793232)) (node (node (lf 8707709974640019669132) (lf 819749695282135084) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 16443482329) (lf 828740406157099020) (lf 16443482329) (lf 16443482329)) (lf 8523800631) (lf 94563100622883)))) (node (node (node (node (lf 1335443) (lf 98962489499700) (lf 1335443) (lf 1335443)) (node (lf 130853629116558) (lf 1135001672419639340) (lf 130853629116558) (lf 130853629116558)) (node (lf 103367511432038939215052822) (lf 1107986672799105036) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 7986815065)) (node (node (lf 13624500363) (lf 810740295393411088) (lf 13624500363) (lf 13624500363)) (node (lf 101717107974313) (lf 1080963973644025910) (lf 101717107974313) (lf 101717107974313)) (node (lf 1892547) (lf 14497022040) (lf 1892547) (lf 1892547)) (lf 3408153)) (node (node (lf 153937533648904) (lf 92364077334556) (lf 153937533648904) (lf 153937533648904)) (node (lf 13490512007) (lf 1130522264866586662) (lf 13490512007) (lf 13490512007)) (node (lf 1080992019110232232) (lf 8707836094666878156880) (lf 1080992019110232232) (lf 1080992019110232232)) (lf 3473761)) (node (node (lf 57727112224777) (lf 6715398561528040243240) (lf 57727112224777) (lf 57727112224777)) (node (lf 100344827885064449117683724) (lf 76974940848136) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (lf 1657386792662171752) (lf 107213926793244))) (node (node (node (lf 11074084997) (lf 109964249792584) (lf 11074084997) (lf 11074084997)) (node (lf 64324987297813) (lf 900815589428756526) (lf 64324987297813) (lf 64324987297813)) (node (lf 6510288969) (lf 118756785979406) (lf 6510288969) (lf 6510288969)) (lf 14020088513050675216444)) (node (node (lf 25839664226311) (lf 1135001672419213328) (lf 25839664226311) (lf 25839664226311)) (node (lf 2056371) (lf 1135024762163740748) (lf 2056371) (lf 2056371)) (node (lf 7852564517) (lf 129756331606096) (lf 7852564517) (lf 7852564517)) (lf 3457321)) (node (node (lf 1400995) (lf 810743593928343580) (lf 1400995) (lf 1400995)) (node (lf 48933703852101) (lf 16846274670) (lf 48933703852101) (lf 48933703852101)) (lf 68727060930637) (lf 3482023)) (node (node (lf 1044936279962468488) (lf 8855337967672552390696) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 130855843971214) (lf 118756383326216) (lf 130855843971214) (lf 130855843971214)) (lf 1153054011731837136) (lf 6442999836))) (node (node (node (lf 9597689991) (lf 1080981571400237142) (lf 9597689991) (lf 9597689991)) (node (lf 103915996881045) (lf 819754094670823476) (lf 103915996881045) (lf 103915996881045)) (node (lf 1810643) (lf 107762206408726) (lf 1810643) (lf 1810643)) (lf 1153061709118619886)) (node (node (lf 1225023080250834952) (lf 900819985864507408) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 4228309039) (lf 1144052852273938528) (lf 4228309039) (lf 4228309039)) (node (lf 7449927719) (lf 891820490707484740) (lf 7449927719) (lf 7449927719)) (lf 3391803)) (node (node (lf 99517413499013) (lf 900819985864507420) (lf 99517413499013) (lf 99517413499013)) (node (lf 128107668906183) (lf 1130522266879852612) (lf 128107668906183) (lf 128107668906183)) (lf 1135037413930598572) (lf 3506557)) (node (node (lf 11068532857727317475340) (lf 783720898263105580) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 12470512451469747699730) (lf 1153029265873731592) (lf 12470512451469747699730) (lf 12470512451469747699730)) (lf 16980549875) (lf 92365419511843))) (node (node (node (lf 79791760605864921497911300) (lf 1144052852273938499) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 101717107957927) (lf 1080962874132398132) (lf 101717107957927) (lf 101717107957927)) (node (lf 8523620447) (lf 1153049058962374692) (lf 8523620447) (lf 8523620447)) (lf 3416479)) (node (node (lf 3691175943) (lf 139646433067024) (lf 3691175943) (lf 3691175943)) (node (lf 1613893) (lf 138001058463756) (lf 1613893) (lf 1613893)) (node (lf 7584161893) (lf 1153030369411907652) (lf 7584161893) (lf 7584161893)) (lf 3162443)) (node (node (lf 100617059377319) (lf 117654187327516) (lf 100617059377319) (lf 100617059377319)) (node (lf 8560262138234951729288) (lf 1130537660848177232) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 17114734831) (lf 109964249595920)) (node (node (lf 61026049810471) (lf 9297978762848117375020) (lf 61026049810471) (lf 61026049810471)) (node (lf 16443449493) (lf 90169349013516) (lf 16443449493) (lf 16443449493)) (lf 113039213249465437307715638) (lf 94568939520044))))) (node (node (node (node (node (lf 1138821) (lf 1135014320024813612) (lf 1138821) (lf 1138821)) (node (lf 11142328842320922066958) (lf 9371846803936382615596) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 1098999269854691524) (lf 118756651761676) (lf 1098999269854691524) (lf 1098999269854691524)) (lf 140204310323383)) (node (node (lf 900812293645844612) (lf 98959536390160) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 135802102669463) (lf 900819986133090358) (lf 135802102669463) (lf 135802102669463)) (node (lf 1585320401457348688) (lf 127554489745446) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3178761)) (node (node (lf 118209782145171) (lf 131948912312336) (lf 118209782145171) (lf 118209782145171)) (node (lf 11953940561512599404548) (lf 16845537300) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 132506789404873) (lf 8560262135479863541828) (lf 132506789404873) (lf 132506789404873)) (lf 3162451)) (node (node (lf 100617059360903) (lf 138546787385372) (lf 100617059360903) (lf 100617059360903)) (node (lf 5167996939) (lf 1130538760896692312) (lf 5167996939) (lf 5167996939)) (lf 16040943791) (lf 6442999824))) (node (node (node (lf 1409359877) (lf 1144021519816441908) (lf 1409359877) (lf 1409359877)) (node (lf 7717953587) (lf 6715425586424339398702) (lf 7717953587) (lf 7717953587)) (node (lf 135804116066455) (lf 7969930265536739541004) (lf 135804116066455) (lf 135804116066455)) (lf 206715971502168)) (node (node (lf 24740957921293) (lf 1080956277062172688) (lf 24740957921293) (lf 24740957921293)) (node (lf 499763) (lf 963880277192048712) (lf 499763) (lf 499763)) (node (lf 1990851) (lf 16510287990) (lf 1990851) (lf 1990851)) (lf 3473693)) (node (node (lf 10478020865789331144716) (lf 1144006672784883740) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 1646665) (lf 1130538757541249062) (lf 1646665) (lf 1646665)) (lf 15906726059) (lf 3195235)) (node (node (lf 128104447402149) (lf 810740298346299432) (lf 128104447402149) (lf 128104447402149)) (node (lf 14027415695) (lf 828743704423596040) (lf 14027415695) (lf 14027415695)) (lf 141303419363565) (lf 98960543219740))) (node (node (node (lf 11074183301) (lf 117660831105100) (lf 11074183301) (lf 11074183301)) (node (lf 11363716799950764670996) (lf 1144009971320061998) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 14564376776) (lf 12349243412) (lf 14564376776) (lf 14564376776)) (lf 141304224653533)) (node (node (lf 11745222791) (lf 963865983540641808) (lf 11745222791) (lf 11745222791)) (node (lf 4094074909) (lf 1135039055815114828) (lf 4094074909) (lf 4094074909)) (node (lf 16443613413) (lf 130856380121176) (lf 16443613413) (lf 16443613413)) (lf 3359023)) (node (node (lf 55528894341157) (lf 95663954444316) (lf 55528894341157) (lf 55528894341157)) (node (lf 57729259970569) (lf 138001864130628) (lf 57729259970569) (lf 57729259970569)) (lf 139104396091627) (lf 3408249)) (node (node (lf 7181033515) (lf 1080956277062467624) (lf 7181033515) (lf 7181033515)) (node (lf 44535388905489) (lf 17180983304) (lf 44535388905489) (lf 44535388905489)) (lf 16443662515) (lf 138551552344092))) (node (node (node (lf 11208351879) (lf 131948912312387) (lf 11208351879) (lf 11208351879)) (node (lf 9002839869819446395028) (lf 9298059832039456702516) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 2056395) (lf 7674728322658879438870) (lf 2056395) (lf 2056395)) (lf 17249067261)) (node (node (lf 945853788350218387) (lf 1135007169977434128) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 2105529) (lf 1130517864806744072) (lf 2105529) (lf 2105529)) (node (lf 15638257863) (lf 1107999869891428432) (lf 15638257863) (lf 15638257863)) (lf 3547567)) (node (node (lf 8412526040113757855906) (lf 1135007169977434140) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 114912455598217) (lf 936857579513495579) (lf 114912455598217) (lf 114912455598217)) (lf 69826572574823) (lf 3441023)) (node (node (lf 130303739125901) (lf 9371729710346070769708) (lf 130303739125901) (lf 130303739125901)) (node (lf 14430134419) (lf 7969930263337716285448) (lf 14430134419) (lf 14430134419)) (lf 16980549813) (lf 1135014319756378152)))) (node (node (node (node (lf 1138823) (lf 107214061273134) (lf 1138823) (lf 1138823)) (node (lf 96218744414351) (lf 1135001672419475500) (lf 96218744414351) (lf 96218744414351)) (node (lf 1098999269451923604) (lf 135249326424076) (lf 1098999269451923604) (lf 1098999269451923604)) (lf 1144050111280365750)) (node (node (lf 1006739467) (lf 117653515763728) (lf 1006739467) (lf 1006739467)) (node (lf 135801968320663) (lf 1080963973643862070) (lf 135801968320663) (lf 135801968320663)) (node (lf 1892581) (lf 7969885243834116915238) (lf 1892581) (lf 1892581)) (lf 3375377)) (node (node (lf 963870385950048390) (lf 1144046255204073488) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 15369543813) (lf 1130533258775068692) (lf 15369543813) (lf 15369543813)) (node (lf 132506789388457) (lf 1153051260133146692) (lf 132506789388457) (lf 132506789388457)) (lf 3359067)) (node (node (lf 8486285992611741450374) (lf 1144052852273938460) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 59928820162635) (lf 1130538761970434152) (lf 59928820162635) (lf 59928820162635)) (lf 17114718383) (lf 138546787147792))) (node (node (node (lf 2483134469) (lf 100062001127478) (lf 2483134469) (lf 2483134469)) (node (lf 16308936883) (lf 8855247898978539700270) (lf 16308936883) (lf 16308936883)) (node (lf 1108004270018969750) (lf 1153040261258608652) (lf 1108004270018969750) (lf 1108004270018969750)) (lf 2072827)) (node (node (lf 94567463469188) (lf 810742494416699408) (lf 94567463469188) (lf 94567463469188)) (node (lf 516123) (lf 1144024264971223112) (lf 516123) (lf 516123)) (node (lf 7315726437) (lf 118760409858116) (lf 7315726437) (lf 7315726437)) (lf 3309861)) (node (node (lf 85837127663780156267462668) (lf 900814488306286620) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 40136939708425) (lf 2056376) (lf 40136939708425) (lf 40136939708425)) (lf 9224444023324234301610) (lf 3211625)) (node (node (lf 101716168319113) (lf 7896026211044618059816) (lf 101716168319113) (lf 101716168319113)) (node (lf 16040681671) (lf 1153011673687425032) (lf 16040681671) (lf 16040681671)) (lf 141303419363537) (lf 109955995164700))) (node (node (node (lf 1105927) (lf 131948912148547) (lf 1105927) (lf 1105927)) (node (lf 99517816152213) (lf 1080959575597514798) (lf 99517816152213) (lf 99517816152213)) (node (lf 1007709) (lf 936849887495585812) (lf 1007709) (lf 1007709)) (lf 9335178535360133824700)) (node (node (lf 44531361898509) (lf 1144009971319816208) (lf 44531361898509) (lf 44531361898509)) (node (lf 8389107741) (lf 1135024762163822678) (lf 8389107741) (lf 8389107741)) (node (lf 15369543845) (lf 17181769832) (lf 15369543845) (lf 15369543845)) (lf 3424565)) (node (node (lf 88255274414891845003001860) (lf 900818886352863260) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 99135164195684672269221896) (lf 138004280049768) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (lf 132507057823917) (lf 3187075)) (node (node (lf 11745452171) (lf 9298122875837170237480) (lf 11745452171) (lf 11745452171)) (node (lf 62128917192777) (lf 972878683709308936) (lf 62128917192777) (lf 62128917192777)) (lf 9224480056519836713138) (lf 774711505823563816))) (node (node (node (lf 1122313) (lf 138546787385411) (lf 1122313) (lf 1122313)) (node (lf 30239992635415) (lf 1080962874132234292) (lf 30239992635415) (lf 30239992635415)) (node (lf 8389402717) (lf 1153012775078117412) (lf 8389402717) (lf 8389402717)) (lf 3162371)) (node (node (lf 3557007381) (lf 1080973869248479248) (lf 3557007381) (lf 3557007381)) (node (lf 581699) (lf 1130538755527983112) (lf 581699) (lf 581699)) (node (lf 16040911015) (lf 140751985377368) (lf 16040911015) (lf 16040911015)) (lf 3293509)) (node (node (lf 1368103) (lf 1135017065582231580) (lf 1368103) (lf 1368103)) (node (lf 128107668971721) (lf 1130534361642156102) (lf 128107668971721) (lf 128107668971721)) (lf 69826438291503) (lf 13086851107)) (node (node (lf 1062952877763674276) (lf 8855247897879028072492) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 14161584277) (lf 1153040260990173192) (lf 14161584277) (lf 14161584277)) (lf 8523800691) (lf 810742501865848876)))) (node (node (node (node (lf 1204363) (lf 107214463926324) (lf 1204363) (lf 1204363)) (node (lf 96218677297294) (lf 9298122878036193493036) (lf 96218677297294) (lf 96218677297294)) (node (lf 103367511432038939215151174) (lf 1062950676525318156) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 9372058511608756486326)) (node (node (lf 13624254603) (lf 139646432673808) (lf 13624254603) (lf 13624254603)) (node (lf 1107986675685179542) (lf 8855401025763917086774) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 1876131) (lf 13154844740) (lf 1876131) (lf 1876131)) (lf 3522833)) (node (node (lf 5972860937) (lf 810740295393411100) (lf 5972860937) (lf 5972860937)) (node (lf 98531217821732469624815622) (lf 11141079078) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1080992019110461608) (lf 8560262136579375169606) (lf 1080992019110461608) (lf 1080992019110461608)) (lf 3375457)) (node (node (lf 22542605918217) (lf 774711501327269928) (lf 22542605918217) (lf 22542605918217)) (node (lf 59928551661581) (lf 1130538762373087342) (lf 59928551661581) (lf 59928551661581)) (lf 62129856946257) (lf 92369915805724))) (node (node (node (lf 4630814725) (lf 109956263641155) (lf 4630814725) (lf 4630814725)) (node (lf 8929043885775664726162) (lf 7896026214343152943150) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 6510288983) (lf 91268994875406) (lf 6510288983) (lf 6510288983)) (lf 2072701)) (node (node (lf 11543879812) (lf 963864884028997648) (lf 11543879812) (lf 11543879812)) (node (lf 1548459) (lf 1144024264971386952) (lf 1548459) (lf 1548459)) (node (lf 7315693637) (lf 127556637229126) (lf 7315693637) (lf 7315693637)) (lf 3227943)) (node (node (lf 319523) (lf 1080958476085461020) (lf 319523) (lf 319523)) (node (lf 57730333745223) (lf 16846094424) (lf 57730333745223) (lf 57730333745223)) (lf 59930564993069) (lf 3375473)) (node (node (lf 828755251310133384) (lf 9371765736944066543656) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 130855844004038) (lf 107761266884616) (lf 130855844004038) (lf 130855844004038)) (lf 141303419314385) (lf 117653516083228))) (node (node (node (lf 2617434119) (lf 139646433067075) (lf 2617434119) (lf 2617434119)) (node (lf 101716973625493) (lf 9372080992216517935150) (lf 101716973625493) (lf 101716973625493)) (node (lf 1007699) (lf 1153035863748902932) (lf 1007699) (lf 1007699)) (lf 14093884496544902398014)) (node (node (lf 10035389073414974177288) (lf 1080962874132037648) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 12685058221) (lf 9372081014206750490710) (lf 12685058221) (lf 12685058221)) (node (lf 7047274567) (lf 17181818990) (lf 7047274567) (lf 7047274567)) (lf 3473719)) (node (node (lf 125905692598437) (lf 1080962874132037660) (lf 125905692598437) (lf 125905692598437)) (node (lf 128106595147973) (lf 891820483057057819) (lf 128106595147973) (lf 128106595147973)) (lf 9298240007368016167084) (lf 3416479)) (node (node (lf 59926403915789) (lf 1144006672785342504) (lf 59926403915789) (lf 59926403915789)) (node (lf 16174948553) (lf 7674728314962298044424) (lf 16174948553) (lf 16174948553)) (lf 8389566565) (lf 92364077555752))) (node (node (node (lf 4899086345) (lf 1135039055815114819) (lf 4899086345) (lf 4899086345)) (node (lf 11437512784544503578646) (lf 8855401024664405458996) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 8389369885) (lf 134151425392676) (lf 8389369885) (lf 8389369885)) (lf 3293443)) (node (node (lf 1237015) (lf 6443073552) (lf 1237015) (lf 1237015)) (node (lf 1630403) (lf 9395462156) (lf 1630403) (lf 1630403)) (node (lf 9076870068535266164902) (lf 7674737355146901635140) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3293511)) (node (node (lf 88859811084653856798556166) (lf 131948912148508) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8560262142083443769540) (lf 1130522267685158992) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 140203907735783) (lf 107214061027344)) (node (node (lf 1062952877763625100) (lf 7896026213243641315372) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 14832836757) (lf 81373255860236) (lf 14832836757) (lf 14832836757)) (lf 7986667575) (lf 94563100811308)))) (node (node (node (node (lf 1597587) (lf 107214464090164) (lf 1597587) (lf 1597587)) (node (lf 1071952929991475342) (lf 1144008871808598060) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 135804250415303) (lf 140749837533196) (lf 135804250415303) (lf 135804250415303)) (lf 7852597337)) (node (node (lf 909820592747806859) (lf 819747494782369808) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 12416639145) (lf 1135007169977778230) (lf 12416639145) (lf 12416639145)) (node (lf 1892515) (lf 15570763880) (lf 1892515) (lf 1892515)) (lf 3424537)) (node (node (lf 153937533632520) (lf 963862685005709340) (lf 153937533632520) (lf 153937533632520)) (node (lf 127008023060679) (lf 1130531060959739942) (lf 127008023060679) (lf 127008023060679)) (node (lf 1080992018976014504) (lf 9076770976141740277840) (lf 1080992018976014504) (lf 1080992018976014504)) (lf 3490145)) (node (node (lf 1333088032240467976) (lf 7379481348182792060968) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 100344827939109294114947084) (lf 7674476113383164837896) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 1657386792662171728) (lf 95660598911004))) (node (node (node (lf 13221568645) (lf 1080973874818842696) (lf 13221568645) (lf 13221568645)) (node (lf 11363464594523139899412) (lf 963865983540887598) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 6510288969) (lf 130851414065166) (lf 6510288969) (lf 6510288969)) (lf 14020088513050138345532)) (node (node (lf 9961448974183116652550) (lf 1144008871808172048) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 2056363) (lf 1144031961552699468) (lf 2056363) (lf 2056363)) (node (lf 6778560549) (lf 130855843250256) (lf 6778560549) (lf 6778560549)) (lf 3375405)) (node (node (lf 1466531) (lf 819750793317302300) (lf 1466531) (lf 1466531)) (node (lf 57729796874309) (lf 16846323828) (lf 57729796874309) (lf 57729796874309)) (lf 68727060930605) (lf 3539313)) (node (node (lf 1044936279962452104) (lf 9298059825442386935848) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 130855441318030) (lf 127552476479496) (lf 130855441318030) (lf 130855441318030)) (lf 1153054011731804368) (lf 13087014940))) (node (node (node (lf 10134560903) (lf 1135024766928781398) (lf 10134560903) (lf 10134560903)) (node (lf 134702322458773) (lf 9297978767246163886132) (lf 134702322458773) (lf 134702322458773)) (node (lf 1810635) (lf 118757322850326) (lf 1810635) (lf 1810635)) (lf 140754603163894)) (node (node (lf 82814444134824463330082835) (lf 100060658843664) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 8523341879) (lf 16845438984) (lf 8523341879) (lf 8523341879)) (node (lf 7986798663) (lf 936856486981271620) (lf 7986798663) (lf 7986798663)) (lf 3440955)) (node (node (lf 125906229502117) (lf 100060658843676) (lf 125906229502117) (lf 125906229502117)) (node (lf 119310502125705) (lf 1130531062973005892) (lf 119310502125705) (lf 119310502125705)) (lf 1135039063399366828) (lf 3539325)) (node (node (lf 11068532865973856059404) (lf 7895990184446622285868) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 1761491) (lf 7674737322161552801800) (lf 1761491) (lf 1761491)) (lf 139104664576181) (lf 92369916264488))) (node (node (node (lf 110512261111943) (lf 1144052856904466556) (lf 110512261111943) (lf 110512261111943)) (node (lf 101717107957911) (lf 1135006070466150452) (lf 101717107957911) (lf 101717107957911)) (node (lf 8523604055) (lf 12349390886) (lf 8523604055) (lf 8523604055)) (lf 3449251)) (node (node (lf 5838659591) (lf 117654187327504) (lf 5838659591) (lf 5838659591)) (node (lf 11953940561512800755778) (lf 1130531059214909452) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 7584161865) (lf 7969930296323065118788) (lf 7584161865) (lf 7584161865)) (lf 3375437)) (node (node (lf 96218610196615) (lf 1080981565829988380) (lf 96218610196615) (lf 96218610196615)) (node (lf 8560262142083443769480) (lf 1130538760359821392) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 140203907735727) (lf 5100822544)) (node (node (lf 34637770711055) (lf 9371765739143089799212) (lf 34637770711055) (lf 34637770711055)) (node (lf 16443482309) (lf 91268860657676) (lf 16443482309) (lf 16443482309)) (lf 140204310421719) (lf 94564442988588))))) (node (node (node (node (node (lf 1204357) (lf 1144021519279570988) (lf 1204357) (lf 1204357)) (node (lf 11142328850567594852366) (lf 963864884029259820) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 990910679371776148) (lf 127552744914956) (lf 990910679371776148) (lf 990910679371776148)) (lf 140204310192311)) (node (node (lf 900812293645844612) (lf 100059182235664) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 100617327796375) (lf 900819987475267638) (lf 100617327796375) (lf 100617327796375)) (node (lf 1585320401457315920) (lf 129753513033766) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3293449)) (node (node (lf 12282159239) (lf 138546787385360) (lf 12282159239) (lf 12282159239)) (node (lf 15369576645) (lf 138001058529300) (lf 15369576645) (lf 15369576645)) (node (lf 132506789404841) (lf 8707836088069808390212) (lf 132506789404841) (lf 132506789404841)) (lf 3359063)) (node (node (lf 127005875364007) (lf 139646433230876) (lf 127005875364007) (lf 127005875364007)) (node (lf 12175328511995280900106) (lf 1130533264412213352) (lf 12175328511995280900106) (lf 12175328511995280900106)) (lf 17114718439) (lf 13087014928))) (node (node (node (lf 2483101701) (lf 100060658950198) (lf 2483101701) (lf 2483101701)) (node (lf 7717969971) (lf 810743595539005486) (lf 7717969971) (lf 7717969971)) (node (lf 1108004270019068102) (lf 8560226075896518934540) (lf 1108004270019068102) (lf 1108004270019068102)) (lf 1024123)) (node (node (lf 42333143965709) (lf 1134999473395925008) (lf 42333143965709) (lf 42333143965709)) (node (lf 499755) (lf 109957605851208) (lf 499755) (lf 499755)) (node (lf 1990819) (lf 2097336) (lf 1990819) (lf 1990819)) (lf 3490077)) (node (node (lf 10478164980977407000588) (lf 783720896249823260) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 44535120453701) (lf 140754334040102) (lf 44535120453701) (lf 44535120453701)) (lf 16040943819) (lf 3309923)) (node (node (lf 101716168335497) (lf 9297969753449839362088) (lf 101716168335497) (lf 101716168335497)) (node (lf 16040730823) (lf 1153002877594271752) (lf 16040730823) (lf 16040730823)) (lf 132507192107217) (lf 107214463729692))) (node (node (node (lf 13221666949) (lf 6443073571) (lf 13221666949) (lf 13221666949)) (node (lf 101716973740197) (lf 963865984212058158) (lf 101716973740197) (lf 101716973740197)) (node (lf 778333) (lf 107762072190996) (lf 778333) (lf 778333)) (lf 9445872513900345131196)) (node (node (lf 1171591) (lf 95663954444304) (lf 1171591) (lf 1171591)) (node (lf 8389107765) (lf 1144046255204073548) (lf 8389107765) (lf 8389107765)) (node (lf 15906676933) (lf 135254426697816) (lf 15906676933) (lf 15906676933)) (lf 3457327)) (node (node (lf 88253503491431971867082756) (lf 1080959575597105180) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 48933703852041) (lf 138001998348358) (lf 48933703852041) (lf 48933703852041)) (lf 132507057873069) (lf 3424633)) (node (node (lf 11745468587) (lf 1134999473396219944) (lf 11745468587) (lf 11745468587)) (node (lf 62128917192781) (lf 882806691161735176) (lf 62128917192781) (lf 62128917192781)) (lf 16577880275) (lf 139646432731164))) (node (node (node (lf 11208417415) (lf 131954482479200) (lf 11208417415) (lf 11208417415)) (node (lf 9002857884217955877012) (lf 9371846808334429126708) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 137453719142602) (lf 7969930271034297679894) (lf 137453719142602) (lf 137453719142602)) (lf 17249067249)) (node (node (lf 1220629) (lf 1144014369366392848) (lf 1220629) (lf 1220629)) (node (lf 17181409464) (lf 1130522262853320712) (lf 17181409464) (lf 17181409464)) (node (lf 15638257831) (lf 140751448506448) (lf 15638257831) (lf 15638257831)) (lf 3178821)) (node (node (lf 8412490009117514285188) (lf 1144014369366392860) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 128107668906181) (lf 1130517868967493702) (lf 128107668906181) (lf 128107668906181)) (lf 62129856897071) (lf 3473791)) (node (node (lf 130304812884133) (lf 810742496027377708) (lf 130304812884133) (lf 130304812884133)) (node (lf 16309182611) (lf 8560226073697495678984) (lf 16309182611) (lf 16309182611)) (lf 16443547829) (lf 1144006675268616232)))) (node (node (node (node (lf 1204359) (lf 1135014320159031342) (lf 1204359) (lf 1204359)) (node (lf 131403384971431) (lf 1144008871808434220) (lf 131403384971431) (lf 131403384971431)) (node (lf 1098999269854576788) (lf 17181016076) (lf 1098999269854576788) (lf 1098999269854576788)) (lf 1144050111280234678)) (node (node (lf 80396297311661228071944203) (lf 6442680336) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 828762948696850582) (lf 1135007169977614390) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 1925349) (lf 7969930279830390702118) (lf 1925349) (lf 1925349)) (lf 3408145)) (node (node (lf 1543675913) (lf 1144052852273938448) (lf 1543675913) (lf 1543675913)) (node (lf 1026930679425286276) (lf 16845553686) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 128108474212521) (lf 7969930297422576746566) (lf 128108474212521) (lf 128108474212521)) (lf 3391835)) (node (node (lf 8486322021408760414342) (lf 6715389554328785485864) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 59928820162629) (lf 140754334580840) (lf 59928820162629) (lf 59928820162629)) (lf 9372026984762366017710) (lf 138551552344080))) (node (node (node (lf 4630618117) (lf 107214598307894) (lf 4630618117) (lf 4630618117)) (node (lf 12282388627) (lf 9297969756748374245422) (lf 12282388627) (lf 12282388627)) (node (lf 1108003719927611542) (lf 1153051256375050252) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 2089211)) (node (node (lf 9463480452) (lf 819749693805658128) (lf 9463480452) (lf 9463480452)) (node (lf 417835) (lf 963880277863219272) (lf 417835) (lf 417835)) (node (lf 7852597349) (lf 127556503011396) (lf 7852597349) (lf 7852597349)) (lf 3326245)) (node (node (lf 1237135) (lf 94563100622876) (lf 1237135) (lf 1237135)) (node (lf 48933703852103) (lf 16845930564) (lf 48933703852103) (lf 48933703852103)) (lf 1941613) (lf 3309929)) (node (node (lf 128105521160357) (lf 819747497601056808) (lf 128105521160357) (lf 128105521160357)) (node (lf 13624729743) (lf 91268592222216) (lf 13624729743) (lf 13624729743)) (lf 141303419347177) (lf 109964249595932))) (node (node (node (lf 2617319431) (lf 131954482479180) (lf 2617319431) (lf 2617319431)) (node (lf 134702322573461) (lf 1135002771931267118) (lf 134702322573461) (lf 134702322573461)) (node (lf 761883) (lf 1071957876316946452) (lf 761883) (lf 761883)) (lf 2089087)) (node (node (lf 44531361898505) (lf 98961147199504) (lf 44531361898505) (lf 44531361898505)) (node (lf 1548469) (lf 1144031961552781398) (lf 1548469) (lf 1548469)) (node (lf 9003074085041038983332) (lf 130857722298476) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3359031)) (node (node (lf 88255274414894044026257412) (lf 98961147199516) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 99135754527527676485861384) (lf 138004548485228) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 139104396091565) (lf 3219847)) (node (node (lf 15772016811) (lf 9371909852132142661672) (lf 15772016811) (lf 15772016811)) (node (lf 53331750363153) (lf 1044936277747367944) (lf 53331750363153) (lf 53331750363153)) (lf 2007157) (lf 819747502097350696))) (node (node (node (lf 1140924423) (lf 138551552344160) (lf 1140924423) (lf 1140924423)) (node (lf 65424633159703) (lf 1135006070465986612) (lf 65424633159703) (lf 65424633159703)) (node (lf 6510321693) (lf 12349374500) (lf 6510321693) (lf 6510321693)) (lf 3187075)) (node (node (lf 12147925139) (lf 1135017065582231568) (lf 12147925139) (lf 12147925139)) (node (lf 614467) (lf 140754333794312) (lf 614467) (lf 614467)) (node (lf 16577781959) (lf 140753461772398) (lf 16577781959) (lf 16577781959)) (lf 3342661)) (node (node (lf 30239724216359) (lf 1144024264971190300) (lf 30239724216359) (lf 30239724216359)) (node (lf 119311039013001) (lf 1130537660177088582) (lf 119311039013001) (lf 119311039013001)) (lf 140203907735787) (lf 4496523280)) (node (node (lf 1062944631225090188) (lf 9297969755648862617644) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 16443400341) (lf 1153049057083326472) (lf 16443400341) (lf 16443400341)) (lf 7986896983) (lf 878300894926897196)))) (node (node (node (node (lf 1335435) (lf 98962489376803) (lf 1335435) (lf 1335435)) (node (lf 130853629149350) (lf 9371909854331165917228) (lf 130853629149350) (lf 130853629149350)) (node (lf 103366625961301253300994070) (lf 1071957875780075532) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (lf 7986913385)) (node (node (lf 11476787339) (lf 774711497837576208) (lf 11476787339) (lf 11476787339)) (node (lf 1107986125593821334) (lf 9298122883533751631926) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1925351) (lf 13289062470) (lf 1925351) (lf 1925351)) (lf 3358995)) (node (node (lf 153933104447496) (lf 819747494782369820) (lf 153933104447496) (lf 153933104447496)) (node (lf 14430052551) (lf 16845684774) (lf 14430052551) (lf 14430052551)) (node (lf 8855486620552901755048) (lf 1153040265150922822) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3408225)) (node (node (lf 57727112241189) (lf 9297933724652820332584) (lf 57727112241189) (lf 57727112241189)) (node (lf 100344827939109294114947140) (lf 1130538762775740532) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 62129856913489) (lf 107213658325020))) (node (node (node (lf 9463472261) (lf 109964249628744) (lf 9463472261) (lf 9463472261)) (node (lf 1482805) (lf 819750796135940142) (lf 1482805) (lf 1482805)) (node (lf 5973401673) (lf 12349194254) (lf 5973401673) (lf 5973401673)) (lf 14020088513050675347548)) (node (node (lf 1171471) (lf 94564442800144) (lf 1171471) (lf 1171471)) (node (lf 2056381) (lf 117654187327564) (lf 2056381) (lf 2056381)) (node (lf 7315693605) (lf 118761215164496) (lf 7315693605) (lf 7315693605)) (lf 3309863)) (node (node (lf 1351843) (lf 1135001672419213340) (lf 1351843) (lf 1351843)) (node (lf 48933166964745) (lf 16846225512) (lf 48933166964745) (lf 48933166964745)) (lf 68727060930661) (lf 3408241)) (node (node (lf 1044936279962468516) (lf 900812289551695912) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 114362766901390) (lf 108860778528776) (lf 114362766901390) (lf 114362766901390)) (lf 1153054011731837160) (lf 117660831105052))) (node (node (node (lf 4764917767) (lf 139651063988300) (lf 4764917767) (lf 4764917767)) (node (lf 134702591025317) (lf 819754093328646196) (lf 134702591025317) (lf 134702591025317)) (node (lf 614427) (lf 90170020102166) (lf 614427) (lf 614427)) (lf 14093884496544365527102)) (node (node (lf 1225023080250851340) (lf 1135006070465789968) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 16980091061) (lf 1135039055815114848) (lf 16980091061) (lf 16980091061)) (node (lf 7047274535) (lf 17181868148) (lf 7047274535) (lf 7047274535)) (lf 3522871)) (node (node (lf 99517145063557) (lf 1135006070465789980) (lf 99517145063557) (lf 99517145063557)) (node (lf 119311039013063) (lf 1130512371275055172) (lf 119311039013063) (lf 119311039013063)) (lf 1080994218402152620) (lf 3441021)) (node (node (lf 11068316684945203691532) (lf 9298239969427482083368) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 16107839688) (lf 7969876220142187741192) (lf 16107839688) (lf 16107839688)) (lf 8389566517) (lf 107213658619944))) (node (node (node (lf 40134926016521) (lf 1135039060579942512) (lf 40134926016521) (lf 40134926016521)) (node (lf 11437512780695877238806) (lf 9298122882434240004148) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 2072797) (lf 17181212708) (lf 2072797) (lf 2072797)) (lf 3326211)) (node (node (lf 3691175955) (lf 131948912148496) (lf 3691175955) (lf 3691175955)) (node (lf 1663171) (lf 9396248588) (lf 1663171) (lf 1663171)) (node (lf 1908841) (lf 7969885260326791331908) (lf 1908841) (lf 1908841)) (lf 3342663)) (node (node (lf 88859811120682653817520134) (lf 138546787221532) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 7969930299079227113608) (lf 1130531063778312272) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 16175194343) (lf 107214463729680)) (node (node (lf 1433647) (lf 819749696624312364) (lf 1433647) (lf 1433647)) (node (lf 16443449541) (lf 828743704692031500) (lf 16443449541) (lf 16443449541)) (lf 69826975260727) (lf 107213927055404)))) (node (node (node (node (lf 7158066364012550996100) (lf 1080971125033140276) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1466419) (lf 9298239971626505338924) (lf 1466419) (lf 1466419)) (node (lf 119311441649815) (lf 7969876222341210996748) (lf 119311441649815) (lf 119311441649815)) (lf 1693418338862825560)) (node (node (lf 1155085) (lf 900812289282998288) (lf 1155085) (lf 1155085)) (node (lf 12416622761) (lf 1144014369366736950) (lf 12416622761) (lf 12416622761)) (node (lf 1990891) (lf 15839199340) (lf 1990891) (lf 1990891)) (lf 3375389)) (node (node (lf 237595) (lf 92365419511836) (lf 237595) (lf 237595)) (node (lf 15503909063) (lf 1130533259983028262) (lf 15503909063) (lf 15503909063)) (node (lf 7449976939) (lf 1153049061915164752) (lf 7449976939) (lf 7449976939)) (lf 3514795)) (node (node (lf 1333122667058085896) (lf 783718700582027304) (lf 1333122667058085896) (lf 1333122667058085896)) (node (lf 100344827939109294114897932) (lf 7969624018563054534664) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 1657386792662138960) (lf 95662008287260))) (node (node (node (lf 10000375941) (lf 1135017070347386952) (lf 10000375941) (lf 10000375941)) (node (lf 11363716799950764785700) (lf 95663954690094) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 794713) (lf 17181032462) (lf 794713) (lf 794713)) (lf 114852565098911132447113276)) (node (node (lf 11745222795) (lf 810743593928343568) (lf 11745222795) (lf 11745222795)) (node (lf 137451571396778) (lf 131948912312396) (lf 137451571396778) (lf 137451571396778)) (node (lf 15906709733) (lf 17181573200) (lf 15906709733) (lf 15906709733)) (lf 3391789)) (node (node (lf 1351717) (lf 900815587817930780) (lf 1351717) (lf 1351717)) (node (lf 44535120437257) (lf 16846340214) (lf 44535120437257) (lf 44535120437257)) (lf 62129722466349) (lf 3252619)) (node (node (lf 1400875) (lf 9371846801737359360040) (lf 1400875) (lf 1400875)) (node (lf 1712209) (lf 130851011411976) (lf 1712209) (lf 1712209)) (lf 1153054011597586640) (lf 131948912074780))) (node (node (node (lf 11208302727) (lf 1144031961552699427) (lf 11208302727) (lf 11208302727)) (node (lf 6936804533563976614036) (lf 9371765743541136310324) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 2056413) (lf 17181098006) (lf 2056413) (lf 2056413)) (lf 140754603163886)) (node (node (lf 10134659219) (lf 963870381587218448) (lf 10134659219) (lf 10134659219)) (node (lf 8523341871) (lf 138001058430984) (lf 8523341871) (lf 8523341871)) (node (lf 6912794663) (lf 1044942878038360132) (lf 6912794663) (lf 6912794663)) (lf 3506491)) (node (node (lf 125905692565637) (lf 963870381587218460) (lf 125905692565637) (lf 125905692565637)) (node (lf 128106595147913) (lf 1130537660042870852) (lf 128106595147913) (lf 128106595147913)) (lf 1957999) (lf 3359103)) (node (node (lf 11068532865973856010252) (lf 783720899605282860) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 1990867) (lf 7969885227341442498568) (lf 1990867) (lf 1990867)) (lf 16443662517) (lf 92365419733032))) (node (node (node (lf 110512261111941) (lf 92361661317136) (lf 110512261111941) (lf 110512261111941)) (node (lf 135802102669491) (lf 1144013269855109172) (lf 135802102669491) (lf 135802102669491)) (node (lf 12986944728738600517712) (lf 107763280150566) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3482023)) (node (node (lf 5838921751) (lf 1080981565829988368) (lf 5838921751) (lf 5838921751)) (node (lf 11953832472922519257092) (lf 16845488142) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 7584161833) (lf 8560226106682844512324) (lf 7584161833) (lf 7584161833)) (lf 3391821)) (node (node (lf 127005338443943) (lf 1135024762163740700) (lf 127005338443943) (lf 127005338443943)) (node (lf 8560262142083443753096) (lf 140754334384208) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 16175194287) (lf 13086851088)) (node (node (lf 61026049777679) (lf 900814488574951468) (lf 61026049777679) (lf 61026049777679)) (node (lf 14832672917) (lf 8707610877302113878028) (lf 14832672917) (lf 14832672917)) (lf 140204310421687) (lf 107213927219244))))))
set_option maxRecDepth 524288 in
private def p28417 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4dc0b54169826e05a20b2c13702c9059e09b8166831304e40c4452d8c6614b2324c62d0c91191e316864686470bd41914235827a08d20b1c13702c51936316864c9a730b3469c430f85e60c3a6c5c0671b1538ce2778e329b53019c6d4465f8c5e197a6bbc06b1aed367e1798d9e9c9b0ae414841f5803e126c0c641ef83de0ad40fa40bd88ba0ee2046c08d0179392e07980150159392601e83749c8f131c12946a78d4e0ac438f86de9c87037c7214e4580be069c70f46b98dc61ae2721c28d021938e62748e388bf713542fd4e4189d214842544d8b82720a346c54e3f88c210ba71ec139050613c40c54e1f8272387a71dc3890aa50ffe705860a87db0ffc1f64dff898a37fa0bbc13502ed38e632c860a8323019c09c828d032138de26a83129ae304e46b847118186007a384c41508b21c243a487109ae30a046b84e1f89e2387a6ccc2eb0052366271ac58d0cc10fae1f584669c670bd40348425064538c630084a89c5f011c1874dad88f636b236cc7610db20ac2716c5c30c1538ae09c8d70881f00e4041440b8816116c2074e2985a207aa3a7c03901011bce26084e30a291ba6374874f00b21bca713c0370101389615a82149c4700dc0414e2188c2109a129c2f300860c3a124c25304920afa709c51f0a85381e208860e9baf0bb41378dd71c321d0670986f486070bac1814725807e02ba2fdce070d710a2614482be89bb1d3c392848a882713741768dd708261bd42fd87130e81063e09c818e8de71bcc6e84e1f8506063a70ec2eb00520c0a70dc1cf057d386609a84df02ed36a62738da89c2f0f742174e159ae61bca709c7130d6d384602d805d0261383e27486591c1b3784705c49f0b1d382617584b90605381e37186f7062510ae1ee842a9c0b00fc6ec4e0384de01526ebc4dd08260c52049c03f002a024c6eb82be8d0f1c4c3434e018982146202ac13500a937fe32085528e7f00ec03080868d171cfc345405589ae01540bb426982ae03c4132c269056609926fec317084d35c60358d708abb04dc02081628ab3037c079448f8aba123c2ac4dfb8c4e11c4054839f0a8207746fcc7590d831cec3604df78382081a6fac4cd02d50fb61f684669be702440564df18b8617a26f7c27f057d37b6247858e829702a44b9402d826600b40ea814a8c27024400f460f8c1e12643094deb997632f42c98cb89bd304e40c8c4f10321379e3b586e185621b943704de584ea378e3b286d38e921b4a6f0c4e90cb218326efc1ed03ea07240574ddd8c1a182c14684289bb70a142144dd9812202ba1efc3df0b99375e12480f28a2f145c64e4dd58276072400f4dd38cb2163a378c0510de1374626f831385da0c4a6e7c2ed00b20c526e6c229057d33a630c8ce89b9704e427684a89b931ac434246f185da0c4c03d86f10e9a1a126e3c617167d371630b8b7c9b87071c10a45c7895218c42e384669b83138428a4dbf81d21d4e00086ab0e9a19b233dc7530cf636f638b84828e8f1d5c310867d8cfa1d1a6ddc46d0c6d0c0617583009b731d343784db78266052a31cc6270c7136d602e80828c6f189c31b4db38c4e0b1c31c4db185d612c419e8300816b179432440b18162001405a4daf8c5e181c32e4d358bc2176c254444b8c5217c4328439f8596150431e439b8736112c1cf467388e214ec69a464b8c5a192432585c3098a12a2045c1370076132c12b81ad02d102260458003011119c600086730ce136b624286571b5734bc38a469d8e921a7228bcc9b0c3632920d2c4c3034a145a6d4c139050206a40c74d9b85ea366a6cec28d1b39369e11882be9b4b08a41484da381be0432330c62f0cc136861ee84669b3f1334024830e8ddb1c4c3764d9d8b8618426cdc41f06ae0c8a357c0e1057d19e633c86ae9b33358c1814d97814e02a449a4d9582a6007a6c7c3a91b1d364e23a846f1435364626485569b1f0e9c10c4d8d8c5e064427684f10cc1362e278818e9b1304e40c84d87838e36162c68d83819208626c0c49f0bd135fe0648d7d838e08626bdcd6d090935e6317858d0cbd35de09c84f303211cce39f87329aeb18b43254d738e9e1ba26b8c4f3031d1c1e3b087069adf1a4c38b46bf8eaa1afa6b6cd310e2d1c2e38f870a9ad719f43844d698dda1c4c3564d6785a235426b2c6cd0e921a8a32dc62f0cb5358e374874f0e5935862eb82c70c75357e29085548e6b1cd42ce4d5d8d9a1d243ab475f8ebe1d843644d5b838e085a28ec4e30a250fbe1f784668a37146c246851c9ab307ac15f813f043e08fa6abcd290eb5355604f852f1aa11ce6274860c8e6b1d7c3b087348cff19fc39c4d4585923512350c2c50d41354e09d813d057d35460e381f09a9f13fc2cf4d398c4e34e2350c62708ea175c31d46938eaa1a82340c6810d2535360a882d503d51b2e3aa86ca9a970bdc17c84669a93091c69f4d339a6616826a3c53d03b9351623a853d0c79350e1148d3e9a831d4c3aa869a9a7f071c16a82be9a7b047c23a81288d071a0c38384189a77088413a4d3988ea18ea391c6ab0d631d34358466f8cde1c8c24546c78e761b1a362c7610d8934de06f801e9a6b167431e8d338e6e34c63aa87529a5f1d843af4d2d813e07c2695c2d503d934a634086a69a4f047c052812b0d1f035c244c6a10eaa1a3a243c489088e121a692c3890769) (ReplayFast.packedGroup 6 0xc3a7a9c431080d3d4633c848a9e9f12fc2d8836d0a253d36265840c93ff24b405389fe9e9700f401c84069e93139c0c64f4785ea0ef26e4cdc900f502d623b82d701693d16055812a9e870be417a84289c5f0f5418b80c91c5d149e319852708cd3d0609d813904293cfe2378ec09e7b040c084801e9e770f7422184069e73073410c4f378a96151425445dd8bba178c2544f3588f63aac6d584829e6701cc06d4f3188de3442755c2dd1d553cbe2378d111ade120a796c46f1a223cae6b784848e43121c06b81df8d2a1c820edc1df054e076a794c0b7077938fe71f83bc9a230b24052812a97cf33fc5f3832d1a213c9e0bd821a9e4b11c47508efc9d8b163410d439f88d63b141cf4f2382f60a52784c57d0cbd18e62eb82cb0a7a18e43ab87590d9a1b04784418b89e2062a790c46d0dc93c7e0e087129e3b0f940724f1b85a635d278cc06503113c5e0e0853f0156077278ac4ff19993c4e161814104893b2e0738eca9c1712647054f1188e218f26f3c6290be608846f386549d2b172474a4f0f8e8e34e2786c6211d6a19520b2c4c902c93c2e77e8d5702593c260a081d9055e08fa780c4ff1e013c1e2b486529e0b1b0c694812c9e07059426584c90c993c060398bee9d5711ec7554eff8382077277ec54108e2052277dc471073d3be6154823e9def0aa41204ef58c8207ba779c185051d3bc633a86da9dbb15342a384a89d8711f476e4d5d88ea357239bc70b08311cd639a859d08a23b0c39b4eef8ad2195a776c4bf03d93bae0a881b49dd308a41314ee783020a3a371c6e3072d3b96276818a9dc734bc32b4ee187c2039276fc19519093b762f886549db713fc2d04ed9859a11d4297863c9daf05447698ed58c8207b2706c4e91c193b4e0a882609da30f742144ecf8dca2532766c31f09513b2e2e782629d9305bc1394ec780ca007a762c75b0df611fa39ac7350cad3b0e36e839c9d8303b40944d5d84420b1c2eb86e501da35741204ebf8ec634c43724ebd84ce3aee15c81ec9d7315044c44eb78c423ad633e876487d30fa42334eb38bf21952758c0ff04e93abe6b282429d5b0b74755c5f30ca93aa611086d89d4b3a941cc4ea79d3a045a752c6f90d491c2e38587688dc71b8c3ad4ea389960592750c7590df20e7274fc2fb072d3a76349869a9d3707ac0e585528ec3101402387609d3313142f4849f0aa5058e02281629d2f05ec10a4d378a022fba031c0631a6d05d626f81749d2b038411a4e6780ca399a129c4cd06c2094a3a4c0650e913a4e36c86bd03b93a0e0228e829d230afc747c5c504693a360c68d43031d3a2e0338281031d3a2602284cb04ba05a2743c1d1057d35c60d18d709cd307fc7344e8583c20afa1d7c3af08cd3a0e0d784c31d0309540b446f18982144a189c32d0625136626c802301a21bc273fc229052539f6279818c9cf7132c0b44e7985aa3542374c4b900661ba26eec4e11bb939de01d81ee860712f46db8d69060539d626681689ce71d4c0a34e7186de0222737c4cd02cd39b601d81628dd31ba41814e6b80760202734c4d7033205d2733c2131ccb13b46c4474984261d226b1c101003d33a66b18ce887d70fd41f54d9d89e236721f7c2f707dd1a5e24186970e2d398e114825e9cc313c40c641cf839e12a2200c38b015d0fbe20083ee9cbf039400f4e5d806e389c00680ae9cb731bc1728c769cb3138425f85a30a29395e03080809cab0e3c6d84e5380ba0202728c27d0219393e01983029c9703bc0724ce9805e33a2721c5c31c7138be2bf83ba9c5b08a41304e0989c614626fdc0331c1137762d485129baf138c7164d8d8cea1ada6b1cd631a8d35866a384b100661cb46b983029a8f12c4281432389d60c8a6a2cdd10e831d046fa4d27897e144a674c3911b611d363a68dd08ec3131c187475588c20eda3a6c6f70d7205d23a4c4ed03191cee27983228e5311741db472785e638ba38fc4f11bb919ce31386728e3b0b246934413807e392a1ffc4e907fd015e02b84128e270b2c6fd470f82723632386c63308cd1c161658d468e07019c721470180b2375a31fc61719d10e7e313839e816b18b405a444b88fa112a094c11f02510526313863e826704cc0a4414f8266053a0a3c133028d0536099814c8257047c095412d823e04b2092c11f0249049e08f812685fb0bac17e42ff85d60bfa182c2eb060905e609a8178862b0bb418a4175826a05d2329c6290ca5195631486548ca318a432846ff8c4e3512372c6271ac118ee313863a8c7b189c31e46578c52195a36bc6e50dad1aa637286a88d2b1b9434a46fb8e3e1c72371c71f0e0519de37186768ceb1c4c33a46f58e261bd2047c73b011d1be639d87008dbf1cec37c46bb8e761aea348c73b0d211b363a486cc8d2f1d5434b466d8eaa19b236ec7550dfd11663b0845881bb1d8406e46cf8ec21b3a1edc74d07b50e1e3a6838680031d34000448b8e52122a36dc7270915116638684588d2f1c3c22c43db8e0a0f6a1c3c6fb070d0ac636f82b08d131b74158466d8db60ac206ec69701b9023e344808e800319b400046758cea000233bc6770001386602e8e269beb016470c44b7826e37d21efc63107bd00b625b802c9ba301646e84d9b80d2366a0d2c4e70349173631885cc83a304ec0e8465d8c5e19720c6c1390319062e09c818a82d7)) (q (ReplayFast.packedGroup 6 0x21ac0e9862f057e072463780ef003e00fc01c804718022ecc64a80a700ea35a213cc2d505ce0544437886b04f2424c0e381ed0cd63e567d085471f2942662af90978da61d94329509395b62a7416a82e70cd617cc6528151212642560de8e65036d424e0a885070b5e18342e18f849ccb017c6f446f180be399213cc2d505ce054443781d30c5e199c37881c71a7e07b46a6822d212600dc01f81b504ca09e46bf5093838e3534317903510de21ac2c68ec68de32a740c99019036a06dc6378c7d2126198465284e10bea09bc5668c590212425464d83730de142562208ab3006a0dac64a5093a03231f40db81b5149e2a74437886b0cb2138c65081ff186e031c0978c5901fe2b342fe90930de3020c378803904c9424e18b83710a1e349425450918abe35fa773c1071dcd3f4682a8fd118f9423e5e28fd11915423623e8e689f4315347d0508b8be62a2a82ec1c71b0515f62be905ca113042c14950879a9a0ae412f508580e62f127dcc6071f71420e23883930c7938fe0338e3ea1031d54214507f831635dc0c4806708592eb65d6819717dd41f607f85f904ed41ee01c825ea0f308ac06f825ea0ab415454e507787aa022283ac2b904cd41ce2298654a0e30aa46888a089b0715fc6c1506f981e032c61f4f078be63c1a836c1fb0ca541ae0a881eea0d316242c18ffea0cf0f2c55b4ff79fee10a2832c5eb0cc1418e29f8ac2a0c314a47e5505f9a96192a82ece351fe613c410b505b82ae097a0ecc52f0c82076409f8260a03b162410b84f10cc13f362f58fcca033407480c8660a0b307142b18206a0af1904132505593a605bc527505382de067a828ca9b1f5e2582827c31707753e5e15c8f96a09b04fc132504b827a4002824c9d11e22270a823c09f1efd411605b8130a08718cc0e582bea083157c2dc503f83fe167a81ec2d5057e097c0ad8dd48d87173c200468181ae1a04361503b93be3ec44a2501f818e407a81cc4750c7940de10f86d883f70abc0fd8272a06b08ac69f471188ea0b348188128818b031438850338c0e0a4a818cd571a7140be36086a4a05b25841548a8aa05725141548a3ea053291c7588a36a04f0fb4131502580ce0632811c52103d9408616a82b9049a07aa80fc0c1003d40760c8870f2037019409850199cce1c3c80bc0670261405607f8118a02706fc15f501182de31f2807c2b9056a0982806c0c5201a04c27a3c2f71e8d403610c821b05720ad4805c70304c5402611685cca00f0984131804502cd40163fd87ff0951400e238847512e514b61c4852ca00308ac00f4fff85aa34fc6a98ffd845a12a27bec2cb08ea3df47d84ffb8d3a046a7e1c6051f853fe60e6801e82fb05f4062821a9fef11841da4ff58082099a7f9c2171fd608627f8c62f0c0a17fc0e7cd53039e0afa7f7c21f057209cc0b6821c9fdb03d40b682769fd701940c74fe9845a0afa267c3070bce133a7f3c491091a18427f2c22d04cd07ce0f982669ecf0bdc7b34fc985aa3f227f1c0670e1d3f864e182a9123d3f7e6a58dd49fbb00540864fdb816e3f6607a81309faf02047298fd580b604c27e9c16f19153f4602f81889f9f03346074d49838e0b546a481ea9f9b03d413a4fcb812e07427e4c1ed1f8f091c15f4fc58b1212a27e1c5ff09513f0621c811a9f7f387464a4fab8a823eaa7dec0a901ad3eee69c80e70b9e102a7dcc57b0cc13ede34982a89f6b05447c3825e9a6714ec1e58d331e2314ec7884fb382b206f27d8c4751a213ebe37f84751aae34420f9c2b903e53eb6039811a9f5702a40ee4fa986de2eca7d3c5710aee12a27d2c3d50b793e8e0a881bc9f430b540ae8f6d838e07b2777c0a91e653b4e2b98579095136b63148dac9d83135c7b64ce9867a33a2734c2df1ddd0c4e02883129ca30b14760440185aa3b4a1edc03f08010c0e0278e68806b00d4181412181c6394206ec12101b9048e17883da811f048c047438785de0e1a7c1c2c91e893ace16e8eb29ee30b347c14efd89d23dc20bac05902e939be1658efc8e770124737406b80d61cea25bc049096d390632f8e410cb93e7e23583c709093d162398f449f3b11bc162843f090635bc79f4ecb859a11d43498d3102523b2c69c4f9b82f60a3a759c47d1d650aa623982a89f3303240984f959f2a12a4318822d1a7d3e5e1158ec69f2b05fc2bc8d5a9f27199c32f4f9188f211bc2414f8f821604c27c6c4831f1736ac32a4f898af6197a7c3c2b9056605440f64ec7842e08640488ec69f0b0b5475d82609f0711d40954f818796035a7bfc12b1efb1aa43ae863c9ef701946f442a9814e04aa13cc4c51eb509de13c82a904ed30d602e8da2986730cc61a819517452abe220843f08722aba7bcc41d0c1d35a625e8d689eef016c1db474d80b21d326b4c035060235a46db474d89be1d327bac0ed02493dce25883009ee3148432c85a50b1d0d461a88d9e9af735ec31e4f6f80823dba7b2c4bf1ec93dbe26481e902cd3da602d8f688e471c8c6db4897912e2644052891a9edb12b40cc85029ed711d4166863c9cfb01ac73e4f6980c20eda26cc33309b13d9e17a83b49ecb16bc28a4f6391d2222405588b0912f21fc45080ab112d3d8627385149b0336042aa4f5f815622aa7aec0470ab10c5602883149eb714846e54f5985e60bd41bd4f5782b607aa7aac4c706c2) (ReplayFast.packedGroup 6 0x4c21f7c5f1152509b62c68e3509e23fca023c2d5009a0b9c0898139038e011c13681511c7607b43de8f951b0e19aa136c2d5009a0b9c0898d69038e18bc80e8d431d1a3fac80b425986562f720fec229051d044e7d0804d8226013414f82991fa1051e03a8441023503ee3038660809b044c02381fd05ca0a6414f804d00e638445e2404d809a000c4cf89af04da38441f78bc500e20b6c48f87df0fb60b540e98237097a096407d812f028d12f623a82cd05aa099c07381290d521d7431e852f1bbd0fbe70882d504da09543098bc51896043c62f426d923e11d416682d50572091c1f741fd808e044c1728299053e3f5413681fd097a01cc5e2896108ea0b3416a874f1c4e099c0f785cf0a5e05243ad8d29205912f60e9823700e612f40398bc5128a11d416682d50e9e389c13381ef0b9e14bc0a4875b1a5240aa25ec16f0ea631ac3a780890102310c1928021007a31fc25e814f0d5a1bb472741fd84da3f5416a82b903d6027c71381fd176225840399045214107f615c81eb013e087c313812f176228dc4b08c3300e6047c1668f71175e07f40fc86a697630ae40f5809f03da14bc0398753128a2ea616684751efd1d4e0b78bae84db3f5416a81d3046e267c4d7891f05b61d4c80d8ea717620084078826701f711d4166811f0fbe1f6c3138b43057e06fc5d480fb01ee04c405b8c41021e310c094826d0d4d31068508bab014239ca5d4cba918ae310403a811518ba00d41fb8c5a97630b5480d8bb0a08f38140f54bb18fc20b545a18bb121260afa753c91f08ea0b3416a874f1c4e411a3a9c91f135e0b540e98237025e406c8378b43057e072485b802101e21d4a6dfd0311ee12e8e2d583768ea703d43ef87db0ea601bc0a3cc3f18ee312c05c8dbf028d1d4e5d58ea7175e2e8c0a380e902e202e43a950b98eba052285bc7dd0fc2007c79e80df1396099c2fa84390b9e3c3a837c91f08ea0b3416a8e190e9e411e0f782670a5e173c0a4875b1a523f8280dc475059a0ae41f7c1ed07de07aa7eac2d502b6091c12a80810c2642145d8c7e116860afc7708dd48c2704bc30946f183c60afa309cb43057e0784267d06f1789060680f81308227011c16a8fd51c76054408981390f7a184c11481830802410c0c081bd208e2f320c0c2d51c7604e40a8822904be10040c1818103562ec404184cf02620fec1468516899f0b5411490430f7a04bc14985c309521314267461382a2184c0de84e720363622309cd7702a204e416a805f0de22ec46c48083091a125c30983bb07aa154c6ef461397621ef40a882d50c26097c3de90b581de407a309c2b90456184c6a64c3997462fc40688c38a15711741de50a98b6a16a41dd504785aa42a280dc065202d03365d18b9b019a2ee27eac1131fa208a480d811305aa3f441148e7d00ce04bc080818d093613b47ea903d057e03c46ea4fd588ca0ef27e0c05f215538ee0a882d5059a38ec200825f0b9e039c69c8d571a7938ee23a82cd05723e1c6a683ef8a5e411a089c11302a206d45d881b705aa0b9c71d8fc10802097c7ea83eea093141c25443ef89820b547e0904301061444284866b0c5e354c1f74fc1857235346ec81309c7705440da8bb1036e0b5402e812f01060dc41af850f0a221424335862f1aa638ec200825f20860fbe2ef83ee9c773e1c71d83b68227011c0898229051e41244cf80f504520b540858945148e01cc765869b1f814126089804704520a3c097810b20d2412411482d517662cb463e8c37032a032c15f8c6f03c23002824c2d504520b9c48f89cb1d961d8c84f89d50cce4122089c047215a044a859cdc10a2a42c627186608227044c858899e8227044c8599011123e2ecc61b8075019e26e464c83d52091044e0978113216726bc858c0731765044e8088bb318b2044c03a80ff193626e422189caa15f0c5c1da50ad9c2242ae16a874f1c4e02040ad825f210f0ae40f54bb182a20b5401c8037210d2eb65d68bb0a15305742608260a14f13c4032818ca14b14546e084e30cb5428e271860ca0cb157c83250a19ee2122406943ef87de12a284fc2df1d853a9e1668ea71a7941261668fe11aae412284ec24d057d426e367869ea11f0e041ce507b839614b2834c2d500ba41a4040501b852613c480d818ca0d3056c83d4fd183123c6480b4eeda0f20174086457d89d2382c30640478afa071c023829f13a601cc7e882e51dd93ffe01b81ea9ddb0b545e2805f1dda02027e8c57d1f43071c7abc0c9042915f6023829f0532274c039905505ca423a2b9c15d1f09011e023886f10d60b5484d857d0452410c7ab81c71a8618bc318866b1f4215cc2548187042d3d5e4e9807310de08a45d98b2d1eae0a3c149805f1cc13d5e114810702023ffa2bec0472136274c0398fd10afa35a2776ce271ead35a60e38d830cd515ce7d085730af235a4769457d93a60b540398fd1038e21bc317857d203a2b5c7f984ff20d232740ae8eec9fa33f445d9509b85aa0b9a7ffc74f207935a63188ffe979b177c2544279980a2eec0658c3a808f0b541738279179a011c3354bcd84f2054416a822904be10046b481bd0a222acc1fd807508822f326b4c86b10de08a4773815105aa097c01c80830a2206dc0c18d69212703bc6ea4d6983da0afc3188edc808f08a4773815105aa097c4c2819310de))) (q (q (ReplayFast.packedGroup 6 0x3360668c390196033c60140979e0e025c7e8c2e50169052e052814a9f4b14447d24f07812e011c14f829905ca3c1c80b8fd120aa40744b08fd5135d40760e0871302de270a80bc945133e3f560528073181e39745e24fd1812e0a7c14c8fd119153d467bf891e9e0f277c4fb89951fa23f4a778c10b20653ac62fa8eb09c8f0f7420684090886391a385c70b082931762b48c5c9dc31a7408c4ecd87720eec1c48ecc9d3b097c265826281330eec04c83b487db0aec1f64df980d20432679d01f04563b823fecf3d02611fe62628d5e829311c429d81488e6b05b40dd417380e6274a02fc1b7037a017c6c440978ff22514023893302e60b5c3168df90ffa19a43328983130e1cd4326814b0a5e25142b482df1266070404b822912c23c1c3b187670d7e1b1c33f81db0406166c09f816d02de13dc0db891e812f14bc4a2893304c20afc09f852503a2076c04b86bd1a5e405a39ac46912e602a429f87348ff3047c0b982d71bf21fe467987fd0cca3a7416480a5038240f481b821f04523f0436c8629089a2b6468886a50d82418c77f4e9d808e02c450480a7180133ce02389df014a3f7a677d013206d1ff605a81728ff305cc382c6690169093681781dc83f7042c0fe417382e62514023893303822614389897282e7047c6fc8047059e40747ea901d03f60b3c6fc8173014a07043828229206d05ce16681fb059e37e40238a1902e608a48224173808e07ec50c87f90ffa11d4166901d023e37e474e9051043e08b4677901902e634f47b880eb01d2028467987510c7a14c41264cf385b6189c36c81c5049b328c63e85d50ba205c20b9d019043e011c16d87f90ffa0b34313811f046e1a7c35486d90eba070c0e28d390baa1744679824d209a064c63e8c6f02e63d440994cf3988a03ac0748c7d02e305cc0b88ef099df28643358a1d0ad217cc677873919e5414616682cf1bf2011c822c26301ce34f4354875d1e2228220fdd01d059e047c6fc804703f63f5650d8e4f0592070481b821f207a3f5450d81c105b62cac36c503d85921a7c35e8125207a075a81bc2c904c2098c09f80e7208907ee80e82cf023e37e431382cd03f602940e08fb10d3e1a9436081d7027e098410f82290db23b7c7e041fba03a0b3c6fc804703f608a41308263008a414481b505780e60472828c2cd01ce34f434f8d2f008e1fec3ff82df1d86284485a8f8e83f7011c2c8901d059e37e44fb81fb206f3b7c50e41fb808e11d416681fb20e12fce16d8d2f0d9e41b436c41fb8be60b6c3fd87f90ffa1ffc23a82cd0c4e047c34f86a91a5e1b3c3ae86531a7218f42b6856b03f617542e8866f0db21cc410f854304c2098c053804501de02c481b901f03fe2fca81bc2db0ff61ffc367827704e603d410f818101de098a382c1c1014a0b2408f86271f621a7c35286c103ae1c1409f8a9b04c20b6c81b504d93ee3f448088994a08b3a9c092503d81ce413281dc05b010140760238a4f20761aa43ae804713be3bec51f4df98bca37e280dc2292111405e5df908d12c23e3c4bd4ff380e6267a7f5c3d101b53f561148a9c9ce713f42d04df99ce6173c0238fd5130a24cc0e08df912e539be4c38ff312c137e61658e6f1bf23eaa7eacfeb1fa93fce2f98ca509de18327f5c0a5008e3f7e0588c009fab011c50d8d93059a011c2e78d390eb634a48384fc185b60b7c54f4fa19a521da27cac69f05522b027bfd0311f613b7e33382e69d4f40bc0eb4e738b9e011c7394e9da0a227da746c6a9217139ce5278945206240ea04cc46501320e247434e4f943602944c24e3b88c6117c2034e118cce3e22706c4e1216137a601f8dde8e6b0f2c16f85690e6931ae74e811c97572eac6398edf17792eae5d58199033631aa6b4c10702023f7a65ec317085131fe02d805f0429145e316865d0cbe13a482f421381962eca0cec0730339011e02382d504260a7c0a88517038e0b9c76b8d4d03da08b42a8864104ca38143928219042a00647ad4517808e084c14f8517045217942004517808e0b54109829f05ce19940a88c570c5a354c70685510a921904200900f04ca08b46a6803f0e4a003400c84a918fe31046f484e7037a020c6b48a37153e2a6c54585690796145c1b78cbc9ad306f47088d6915860f2c28b836f193138466b48ad89c1b011c109829f02a217947c24d698be6329263fc1b7036a14240414c578cd20b9a5dfc2db1e0d084e10982e518ad2ebe5e28c8b032a31da378c2d5048e1bc25d5cbab032e2eba109c0470c5a2efc6a1821298bf09d461ec0f51f31084e0238bbf0c5a34fc09e8fa1187a084c2769017031d30f616a82e70c5a40d40e38d7d1fe6126c062815b03d607b4702905698670b540ad8ffe977f011c5df8c0b8cca02d25dfc0471866315c33489d5133e27442b487e1008e18b416a8c5f0452410c63f8bbf188232825dfc2d504520afc14881fd025e04040858107207a0ffc6ea8bbf187a00fc0658c0a98ff08a47e0906903f9317e4ea899f13a215a44d78c5d8be6316e6528e0d1941315e05a8046988313b42c74c3380e642b45d94bb18cbe19742c08fc28fbf0b542f185510c8d1f6e334854f0b6d1d4e4c185691289184e05381268a5b0b3415444bd859a34f2089c3190775013676e852d0951011e0268113008e0a7c14c84bd09da35fa25ece8b1fd6) (ReplayFast.packedGroup 6 0xa1c10a50179b0629ea806c1c71aa207b40b4c041098605a27fccc0f0aba31da7fac6a114fd31ae3898acb01da3944104c43918d5081610482ab04093fc628a84c108153fbe31c89829fbf130c0f74fd58d521d743504fd188ea37ce6f986a09f8b029c5354fa181da104e600841318893df623a8e509dcf03b4728869f0d461aa436c86cd0eba06fc7734d55859a11d43498d311aa93d462978eda822308843b187650d961b4c33e824104ea04443104f41807203ca779c6a30d521b343ae8ee7847a18f409f852f03d909b60e3826c9d1b14b46ab8f109cf71d44372426d84da16346ad4d559ee2355431e4e759766387c6224e6f838e27da72fc0491ce9391635186cd0479387e3a7800f8072003c0794d93814e364a70dc4751be71d6c6948e509b7f001c00780809b2711d41668e8d1ee1358e0f881ed008239ea6afc017001202ba677c2f905e61012661c041007e097a1f7cc3707de2a7a61bc5f30bea2b3a109cc01042630da2c1c5831f8920be1de831707ad148e29183bc812f02c44174047808e3f4404b4c07814a303a5fec263008a0982023c047016239ba5e1c6651af1286600c800b015921ce16b85e508ee1932433cfe909511c4e03989d0893f130c260826481bf0c5c840409781be0a6404b4497819215fc10d4173893e125c308409781be0a7c04b8d9301be0b9404b8d7901be0b8414f82e5012e011c3898a9d1c9e274c0b98adb0be6219c6618c0e90cf095c4338b9b181a2fec72285c317fa18340cb84e3180d219e8198fd500062f0c70f85c321462eaa389c0df05c20a7c1728097008e21cc5a182bf037e1c4c50c8cc3181e029480b8866998740cc01f8ff49433011c43985cf1efe25ca439cf0710cf2f147ea882f8296303a3a5c1071de51b5e36b874a8fff13c430847f9827604e410b469b871236822bccc9f18de0754600417d84be3a740b340df812e011c16782e70d36037c114817d1c9e26142bc87f91ff2274c677817b1f3618c4148810b1c711fe60c987f88ff73e8432b457982fa025c06f8229008e3d043fc420f8c66386a0bec0df0452025c16782e702fa15e4335862f0cb20afc10782908af305f406f82290d36025c16782e7008e19ac3178ef10cc21fec13182610af2403402287bd10e51fee11480970b9e40dc7bf853d0f7a25ec7f884391d3a13141fd8cc28af3098c1308045014a33bc15e8af91be608620bec69b01be15e40c9804700e62ecc7ea8e6e81bf025c16782e7008e037c0be8e4f0cd630043fc858d059e413450c8219007e00dc0978c451766043c62c47f99c9e30040b98fd5176509a62c2858b095105f606f869b059e0b9c023866b02fa196413487f9130614f464f8ca3194a357c30b84bf19391fe67be8faf0a822afa134c5cf206e14f43fc8c9e82fb025c16782e70cd618bc6a980470ff605f43de89830a7a09a46b1417d812e0b3c6a98047014a3ebc433826902f91fee02385cf206e14f42478c9e82fb1fec60040df808e037c7278fde81bf025c2bf869b012e36fc0be80df0f721ef4596826881bf025c02380a501be1ffc8288df281bf064c1678edf105e037a0bec0971b7e05f434d82cf1dbe173c8228f7f0f721ef4652860f0b860f74306817f0a0e085c10d81b705720734097825d02ae397a6dfc69b059e3b7c04b80471b7e1fec737c14b180136fe2e790451efe3d440398bb3194a022430785c30c1a0f742218e6f09e23b9c2144d639306247c27f8c9f193a12fc28a84970aa928661678df3105f413410c47ff814a30023fdd05120651a6e04b804714361fec34d905514311ff60838d628d37025c16780471266286c3fd82291d961d8c76f869b14391fee02387fb0ffe286c04b82cf05ce1ff4335862f143236fc2c6826984d205f441788729b7f011c2e78dbe9433286449982cd132a13fc6998a089b270ae44fbc0c91f32407403382148ffb011c4fb8a1b12660b346c98097059e0b9c76f8a1d0be636fc65285cf0ffa3fbc34f9070a0ab08a40bd82911f360b3c173866b0cb23b9e097821a8af30b3c04b82e70cce08a47fc826304c2011409b90550abe15e482d8ee702f63e6c148812f02163a5c30582bd094a21ca82dc22913aa1f8448f8ecb01de1d8c062844b1f1e272a82ac2291e821f8407780c504363ce40c2801e9ff3173c7a8817b1f363d04148810b1c851a6e34d8f9b1e82042c2af844b14211a6e0238229143624cc765869b0ff61ffc04b8f071b7e173c131826101ce0114077811d018a10e47c78a109b7f052c6df4f419f3637860978f2690e70b3c6a98263057e03bc7fc482f857208ac06282188ffb183c6f084a5045a3fa41318261039a011425382110ff9037e1678f410432086c79c82b9201e098c022905502fa05fc06f84a510e620bc30685f31835037e00f80df026141564ea89af200e17cc248848d0c1a306a7f7c2cf05ce199c50e89f70be60b743fd87ff1a5e1b3c7598a111b0603247cc8fef039a403c13180451e793fa63188fe8a0a300fc0208264a09b0ae40e680ad007e416a822d03d1efe2a742f98adaa07b25842f98986a06f2b5c7bf89829b7f286c6df89329ea33d444e9501da03a0862819cdf3015a00340e68f39203b0854276818e8297052c49980a71411405e039891e9fab389c01b800d01593c1e03989949873198409884250775)) (q (ReplayFast.packedGroup 6 0xb743678c5e8ebf025c0498d6505a2071c31682bf18b6087c1628e851eea40b42f9809f05ba03b472881eb088e04fc32a875f04793a1604b80931aca0b440e3862d057e363462d821f1d093636168854f0cd23632742c69f05a20b1408f86291d0a1a8c366869d0d4a1be416281d315162a6c05380ed079608f409f8f6d0a5e0e6c7cc803501ea42e2742c2dd20bd363623b8d749acb071c0238d6514fa29ac166852d0d521d7478890169acb047c31482c519b21a7c62d904d05ba088482f4cd9858a0aa48678ac098bb157c3284c5b838e2cae0648e968487173c12149af84424322432c5f10c411ee62df83ab0b6d1d4e1638f108adb02dc86642b1826e04e40db4111875604c2049c0470222247c4d2899f13aa047c1628093135e0884864869f1fc1089e15082e68127044411389d305620b9402389a5123e03b4316809705a2247c4e180a7181e312c04987248563044404b82d1044e274c02389a5123e27544cf856d05cd089e8198111812e011c088822712a628ac53f82df0562296c2f987530cd229ec5df87630eca1d9c34986d30d2229ac23980a707960aa430980db054a043c13a4753808e218c53f8a5b0be628ac53d856921850ac6168829d215a19a40238a7b14d60f2c53f8a2b14f615a46508c9907563e3c8498a72844f025c0888227056240f44c387b90cd21d4c40cc2e518b51ee6431903d130e1d4c86142b1812e089c08882c505a21ee41588ac3153e0aa411080ed0d461b3412085cf08ee0b9432442b1808e0b44162811f1f8218a440c902b146e1a7c3518d29044217cc07686cf0d9a0ac48148241047a06fc2e7813f03da07ac23b820b1c8d20663dc82e51032218e2a78d8c90333f0402380ed103215a46258cd50416382c39c8c0f19b2029c845481981da18a4162886310ca2a6c55f82210be60aa4053869f0d4a1a8c84486cf0d221b340e181c504ea09cc12080f703f217642e980d300e205c23dcc0471d0a0b4417382c51f8218b402387b9153e08840768b2b188a386c85e80a715851ee616882e70cd2011c6b28a8b18ba2afa113c227130e03b44c3829d008e206456142278222025c16890ad0cd20a7431687b90ea642846508477044d1ee6023809702220a743dc8e85947e35960768819814e205e622820b18011ee6168829d215a15b607686690c5a11dc0238c45041642f40538abf0ad232841139093156d089e7c783b11b41082e702803f0ab204c2088c09703a6011c088895314fa205c40d8a2b14fe047c23a82cd05be082c52d87b90be6206453582a90d3e1aa469790c90eba194c1138d390c7a157c2b6856b0baa14bc33786ab02660b942db81af18ed20660238a5b0be628ac16f8953059a047c40d8817012e074c53582a9014e1a7c3548d2f21921d74329821f044e34e42b6856b0baa122c33c813305a20b9c59690bd1d0a31ba3dcc04714fe28ac53d856914b619ac862420b808e04445158a7f05be254c53e82cd08ea189c08f8819103a025c168829d0f7229ac154869f0d5234bc362875d1d8618f4539852f1f1e042c05b80c1018e082c36c81bf03e207b4435c153015d1ee604b82d10cd642b2088c0971aca21ac4c28945130e0b1c16f866b0bae1ee44b0903d0442044432a844708a63e5437247b9930a251414e85d705a20b7c16387b90f7a400c37287510eae34bc36286cd0cfa3b0c4bd8f8f021602dc06080c7041608fc09f8ff5036e06f40c1901303d607bc15c8edd0c020a4a809c037015d3fd627b85110c4a11044b54ee7891a163a435c09705a2047c162886b1f82432c7734f95a1921d42773c2c5023e2b6c54f862708ea08847734e3181fe416a70dc11f013e00fc09280f30d3e038480986d890d73594023866b218e21ac56d8e1b1fe921ae04b82c5023e3f440768f9510de21ac16f862905a20a7469786c51d862b347c7810b016e031c10586d9208e05540a9901f045e410c1478293030638c2823c1bf05a2411c622420b855e087c821828f052605b40c1860104163b74254855f02aa14340f785b9037a0f5471150cf81da34f2866c16d04093bce16284751de634f26b2c09705a242b47e08d65130a25144c38961207a189c16385d70442044432a844708a618ec5f987509acb025c16890ad1aca0b1408f90cba09a088486390c90d3e1d4415486a1158135960768d64a19318a42f98bf2a18f3f44527504d9fa22a726b2c2c515b641346b28d3ca18b17cc861ccd50afa3362860c52f0b39052e6978ec280b30bb402c4097812e052c85f4fa185ca3e8285fc0b1217b0b9460050bb8b86183285cc075022d3fb67cc8fed092d42de0588c06a163359409250ad853a0b9a817c4e509513d163318f889dff3bfc8178f44a14711dc3254e93a0d23a4a850c9870ea632844bd909387fe17c465246898d9a1a227e0cfc1146e0b745285089823e2a6c07682210d4e0492838c0ed024a41be35186cd20dd41b62e7906ca0df41b42e78240a0db11dc32450698a5e363623b8f1a82eb00fc2ac405980b236340ba50619d2e0ae47cd4ee19dc21a8a108c21120c1360629e8ca31b02327a831c17b1c9a3c8c0978e96a0bf1b3c36c81bf1f32032407a821502da09c282dc2dd0bf2379475950558cce3c226c0c4c51b01413654f82210bae41160768240a06f274c819c91f08ea011c6f989a4850f) (ReplayFast.packedGroup 6 0x129424d86108c730f0c73942c1815614fc77f424184820b046bc865f0b02161c04988a3118e234c32e85eb0cbe157c447863911c2088416d816f1d921b4436a8d310d8e080c0e088b705a21e1c3c186890d42241a13ec27d026118e632e85eb1b5e18e4168809311a623f444787870f0610e466b8689120d18e60498905114613fc46988b7028218e448382d31d0a386c63949f79d0a050463b468988ee34d4324444d830e162c10d42c18126223c12088a3120a234c48482c10d1203247cc8ccd11c227dc16e8221037e071c2268141116d33367c7828111fa086c27f847d0be210e42af86950ca11a2604989051212231c2b488a309fe33546668dc109c237b228bc2cd0d2634c47b89039013e1a22120c2410126234c447865f0b02161c28b88e10f0e1e0c32e8d5d120e0b4c85145179b5e23f432e85eb0872234c3c1888f19ae241c16984770a2d335e2eb8f0e8483335c14e80931212234c04988e104420b74314888f023e0b140768d3d120e0b4c120905f2192231a120c69f0d92090269ec2c51faa34f2120c2c501da394412084690b9e192266bc09311a62414160c2e7111e0b0416982d101da241c45b8d3d1aae1bfa13dc2bf04f60852635ce95057d312e0c181ba90d70cac01a4713899617a213ec27d057d0a2e25f81b684fb0a2c625423f806e3762049c0931c3e08fc13e409384fa387c16882e70126064c023865d044e0a1409880c710d639ac38984c321491c4e0498193178a3c54389486b84fa197470f82d10126064c023822705ce0a0c5d7827d0cba387c16880930326011c11382e7050a04c40638daf00da1d3c7138ea3200631ac66b886a9d47261453e8ac101da029c5fa4c6b8126011c0c9898318d629ea73dc3b307560dd2727c235057d386e16990a5098212fc3234c4b81c626be2e482348e7b11dc20246fd935e39ea34aceb50c4509f613e8ad91c3627540238a7f130e0b1456183cb0552029c35286911e6509f6023827d14f6386c4d28c4b008e29ac37e83cb00e6036c34a873d20d23b6a625c04704fa29ec435c04714fa21ac4a9427d9c3e3a8c7278e1b0c5a0b440238c4b038e0b9c15f827d0541312e049804709fe333428d8c4b1fe615a47548cd498972f146258371197e0f2c07689729d5339646e084c10c8d3a8e70d8e1f0126011c0398cd798962f147eb8037007607bc63b823b1d32335a727ce1b13062afc16282a90d461a743528691014e393a746c6090859393e0768713022e3f6c0694e1f9c3e011c4f590b712a5387e70d8e4f1266011c78380ed18972f1470f8c4a9c9f024c02381411c9e0b4c7428c769c9f024c0a080471ff2393c0528fee9d0b3a8c0b286469c37064c0494db3987e35660ff8c8a84fb09f47cc4cd982163e625f9cd2f0c5241cc5f949af858e114e69789af08a63ab2621c3e3084d171e27785c6962b17ac3104b03878a036a417c441023919ce0e082c30cd9017e24684c900bd172e41783b88adb0b6415f44f982aa06da22ac50d20910e5e26485528293159c27c859e81bb18bc6a98148812f15b414a4093812e03746c3809281bb03740498097047f11dc168862f1aa619940a4cf1b0a92145a06ed0370126025c16885cb01ba011c4a989610442251416d89850c5e11544b990031c220b1c31385d703a6260c29d83cb029219cc3a887570eb234cc0df86d90d9a1be427e8457047e00d41cb4673858e35640f886cd0a5e1d5c6d94455a03203744c28945013e25cc708804712a60b1c2eb898307960524339875908aa1a440ff80d68d1314bc0f741f985b63aa206ec04701ba29f45358e110fba29ea06ed01905a20b1466c869f0d4a1a8c34886cd1fa221a44368a4f153a03b416d8221047a090409f85d30bb207e406e862b837e07aa0fccac1014e047c31780470c561b6470d8c4518860b940fc8f891f022b5a315c20b1605115663e82e5191503de21c901481bb0b6c08f86d908aa18ac57b8b150142028c0b880f701b9113607682c5023e317c11e844d0d1117162e285e89c8b0afc09f8d65843e317e16280ed1c8a39422e5c0970126172c02382d1215a199c14e8953130a175c651898312e63a6429d8c9e98b712a47e185870cc1172e049809705a242b433380470b9629f453d886b94d61f761668e8c8b97336404b82d1215a024c14e862f0d521d7407685cb03921a8456080a7188a1c9485e45cb85a2011c15f85cb045e2b040538c45180200fc07945cb857e087c77940958b960f9411a4093812a024c04b89d505a21f74316804714fe261c16281c703a60afc10f8d8d01da2b645618473014e0aa41e586a50d461be43668241047a173c09f8f6d03d611dc297839d07360e0417d80351b42082c192844508151f760238a7f15b60b444c381c701da316c54f82211de50256049809510d6011c4d2891f058a025c0e38fe113ee03b431682d9038e0afc118821f058a1f843ee86a30d9a08f409f81ed0a92154425481871ead21ae04a90368b9b05ec6ad43e787ce17323afcab7014e25ea37ecfc512a509d600a8007015d025604b8093008e02544a98c5b12c240f411082dd1f32032407a8d7d213209d204ac093012e0b440e380471aca18b415f821f18b636343af8a5b14d629ec23980a70be60f2c7188a7318be1bf423b83dd08ce0e041ce852f1aa23db404a886a98bf)))) (q (q (q (ReplayFast.packedGroup 6 0x18fc663406b8096006c33381fd059e0b9418685b51e8e04c41d08e3307da173c2f385df00d60f7418f876107fa1c34823406ba05201ac21f821b20923f046d28f7e87db0c341d087611b3e09941f682608ec310fc4ce430d9e8e04c41dc83bb08c21174232838b00d209746a99079003e03c4203809904be0c342ef82291d9a37e20fec8730bca11dc2d985a5077211843b080988037012c00d409988c21174204401b87aa0b3c33482e50036110c5e685a90afe15dc2b88099076e0de417b846507160c1c6a981d110cd02662b885770afe16a409882f5075a02640fe85df07f60fa47d382bb026e097a04cc13109223ecc71c8099031a36946fc4bcd87aa3d1c1dc83bb08c211741c4838b06b60c6c1a98f750b7203c481e401b82620b9433482cf07aa006c1dc8355071216bc800401b87aa16a42bf85770ae20dfc1be8f59060e0c5c0fe85df1c863e9c6e58da5003637e20fecbcd1fe606ec254819103f92f3604c9007045237e21aac3d51e8e16e408983b90776142c1aa846108ba11941c484051aa62f32679cf8b0909330677187149877362c0984bbb87160eda44fccb719822eec61d8349019e227a0c6cee5031a041c0984cc5845a3e9a656c13100ce3d1c64183bd08ca0e241c581d11e0d320e6bb8f8f00d51e0e688891b124602a43c1499d816230146608bbb195a09e41a28f6287bf086c6628bbb195a330461d8c83068a07fc0cc899c842311340e88dcc83fb08b41ef404b8096169410882d5076616b42d486670182031c1728fa31abe1d2409781fd087e04bc06082d513fe3aec0f7815b1b3e33cc7518d15088927fe09b90b884230b9402585ad0b52169433382cf10e608441d980c1018e04bc6af89ff0376399c5968dcc93ff40a405b87491f8207f474a843f13fe22726afc37d06f20fe41fb82f30612412c13148979756094459b8add03322c5a115c2f502fb11941da4099800e08ac077817c809704bc06482e5016e02648678431112e0efc1ea85b30752121c43987170d260b3c22283dd085e012c0dd81bd1f4638247bd8d9f094208a47e582bf1c3e357c3bf8f830ee1387e3cd8ecb1009357e243871b0d221c8406c8b3716722cc45978339072a20da025c89707aa433c33385b310e6111481482cf07520efc2188099025e031c06080c905ca02dc70f8fc103fa227468a89ff1d76012a44bc12f05ca031c06480990cce3d9c7048e1f03fa3f042dc852f219e10c406080b7112e3a5424387170dba34c41678669205222744ff804b013e02bc66190510576173c1f48dbb07020e744e3404b9c9633cc078815b00960fdc13249ffa05227fa44bc12f05ca031c06480990cce3d9c7048e1f03fa3f042dc90cf086202dc221860f218e0b3c3349029113a225c75a8d5f03ca3aa275ace4b19e60c240254e4b826e04ec0f5404b81e2056c0254897a0523fe475a83c9112d38267f990b50379026609780c701920b942da85af1ece0b3c8678ff5013238247f9850719e603c40ab825f036a08a46c44099859e3d9c09780c106b602641da8ebb08c211940f78e4b02b63ff2704ce0908893fd624a8ff5093d382628c8e091a4b139470b40999ece031c06080c906b6141428580991a4a412a75dc0af02b63aec66150b582ae33ce85a8cf2a19f0b9421f8c9a87c30f8472550cd88de11ac44550cb80f2046a864c0750235405e1169016a18f0c6427a50a191b642847ee48db91e23cd446d50c58efe0f043bd50c385f2129424d860d084d428e76587169a2b0be4252849b0c1a10ba682d0a31a0a0cb468a50b9827607b285bd0a317ae42961958bdea1470ce41a28cf69fbb23ec1e088f09c3f3c647308e7e93ff121c38d86911ff21c8406c8e1f00ee27fa70fc4870e361a4406c80770e3a387c4b44e959fba3a5444f50a18782426679a88dca127141c6c44ea3996e32b47518bbb180a0e4406888e8a11735b431d50898be6257a7fec2d5018e37547834d258012002c04c8d251ff93dfe7bf889d91523cd444e4f7f933211ec24187150e2e34bc6988f7f1e5e34e44cb4f7f9226427c48e4999924a27647bf89989f1b11ec7c64eb59d6a41d64e48f3513553fce09b8ff2a0e7367c1325049a09206e282dc45d04b941360788157009541267ab81baa08f0c3c00484a89c9708ac725503da06e156c00f85e701de103281cc46d08de248a81bc4950946156a819c1ef03da377c15c8cc284bb367c12e4f5784aa3d5a816ccc3015d40ae2f38260a05311b4237846b12ed405e2ef83de9f8f01947e3501588da11ac47c425d880e0974202500186fe0c1c2ad43e987e60fa27fcc721112e029c05489109feb03c485a4ff3827206d27f7c6931f053f1e73086609dff04dc2648eff0ab53af616a8ebc9dff0b540f1815b1dfd09461288fc69fc318bc6e64fdd879e0f044504fd589a6140a7e2c2b9056a099a7e0cc7d1766066464e4f95898613046ef81ef03da00fc83a4f7586a60d6c20685b90bce156a7abcd9f04ae102a792c3cf15553c1e6a98effa0020afa779c45d07693b2628086249d6b0f243904ea99fd23b72751ccb717760cfc6564e95879226da70fc3c901521c8270dc461077933ce0978cf29bdb1bec2434d3d8cfa335e21f8622999b326c5d9811518890d3621e8075079e0d3220ac479082931ce0068fdc8f0715041658f248dab) (ReplayFast.packedGroup 6 0x1ad426e868b0a3e2e1c7b78afd01960232591c45f08c6368c20646158c6218bc2778614961f2d345a8861d16952bfe0148e5480d718cc31882f500d51c4e2cb8b3a862b0c540d18b2c89e318c431784f10c150c5618a8b168bf718c43178350896f0bcc09b84cd08be18cc23285c7164a100c30b8b22883b0cac6fd43159bf20c5456e435189de107430543159c960c541a88339009e17ea1a8c3150d621cac35b86870d6635cc72584d7165a064c318862d096e0d4457f87131b5e1334179863308ca117c09b8d99095e2dbc5c185c70c362e5a57fc351080634b4587435186a2100c6968e1d16be18745ad43518c6218b4389835116de18745b444b79c962cb409b8403096e0bcc2668afe9bcf185c6684dc5895e2cf26cccd990692379c2814d998c66119422f8b6716f6171c6e24b0f961e0d241a28b58961f2cbc26b8503009e00a47b9807b07962cca25bcb2d08060c543598d731c9634b470e862f16ae2d7c30b8b61053a3de218ace4b165a0c541a4834b068a0ce459a8403096e056459782f3026e2bfe319846508be2cc459e85c71b8d12de5978b33096e094e02482bd056e094a18ac193165a392c18a83f789ae2cbc2018b3d07ee12c46cc44038c6218b438943159c96064c181c30309ae0fdc18a8b3c87ef18b431784af0a0616443358b42862b100c1fb8b05022a2cd2181cdaf009e1cac6dc8303167613ac71b8b3086070c0c57f872b1b72133417984d7009e05dc319846508be04dc0978b0f1c0603fc59f83150b8e2cc2662c6851b72381c662471384ae1c4a725cb2d035e2cda129c2531eaa07c23a0c6310c5e182c306841104d61d046624e438c6618c417a902e9c6712c470ec3451c392bc6011802515e138c627281ba9af7185c6bd8e089c3f0e541804615883a18525b1c339068a2d5a419cb63065a2bba415c8330be220aa704c61b169537e60d68b2c9bcf165c5988dcf89d62cea6d7c6330c6204dc17984cd095135ee1fb8b5096a7186c5a94d5f96d62d741968ae89a5b12c42578b5e87fb0f1c29d83fc9a133424485854111ed342629f853d11f133ce27084ed03710a1e15c828699bf15a46d6414f859614f41fe4031806212ec0a74bed97da337c5f14ce184d637d266fccfb0686345a5f6ccdf17da0cb46844cdf86520cdc5ed4cc784d61ac46fa4cc589be373a660c6550ec61a4c25e4cb588c211742024aa981e6102a476caa911da0f0447b4aa9879e0f245544caf88f633ca474c3cd07a623a2656c2d105cd32061698646987710fc24341f385aa05440f94bcd844238c25e4c22d04d23e5a5dec59d0cfe1c6a4cec43b090d26662bb83b4931f19946d748db88f210cc241489f858a04a244ec0651e91219e8538c3a8f070b7c7c6425d84ba0d1419c8ca88ec30a74831461388e6184a393c46d20051c361628f3e87cf08cc1f3463f8ff23b1a2b9c2dd1bcd13ce16a8ed687fb11b46bd43f9898215ca1f6c47b1982120a1efc46d08de1f121d0c2c9025507d609c81f486b72ee40ca8c8086ab355c77d430d8d263dc404f82d503e20ae476541fd9d963dc415c8d2c831b288c296893880d713cc254404b9b16109a00dc04b003601ac2d285ad031a0d5417282d513fe04c4222841f076e07f417b838b06190d560c6806b0b5a16a42d2801b00960b941ad83b706f20bdc1fb83f906a90d6e16a89ff05ea0eb40fe815d1f4e18c411685df07d6098a1aac2d513fe3e14131815d1989063603585770afe16b42d4801b00960d541728fa3031a3f0421f889e86ab01ac00d82d50b4a27fc2d685a906fe0df47ac83ad05ca0c1c7d38631045a177c813431b978e0cac5e4425d995e0cb465a421399be0cb4670404d8952072c026406b8096006c035821305ca3d1c16a825d077a0eec1c585b313fe04c40fe8445061b056c79e425d8262107c222421380d6012c00d82d505ca0c342d981fd04260ef4230905a8427012c035801b05ca0b5418685b303fa367c2da8fa31afa320c21f83de83fb0b54819411397ae42945f5406b80963d1c00d82d507aa044c1dc83bb08ca0e241c5831b0cd20b946a9806b06b616e477f8edd045a177c130406b8096006c1ea83bb077211941c4838b05ca0b546a981310cd20c6c7a383550b5e3bfc1bf90790612007a00dc04b003601ac10985710afe16b416782e50262111420f83b705ee11941c58d531e7a07440788fe903fa179c7d341fd88c211740fe421380963d1c03584310036199c167866905ca04c481480b1088a3e3c1ee841f077a0eec1c0845d08ca0e2c1df85b51aa63cf424380f10e2e1a4c0fe85cf07ee4134109889d0f06266479a898e842702c4814821311b6140403c8bbc84232ef45da832b176d07f6839840c80d7012c00d81fd0cce0b3c172806b0b5216b42bf85770ae208443948755076e40a4058825d08ca0e2c0de81d1031a37341fe4211826238cc64181bb1f82369481c843f113a02c413c406b8cce012c00d81fd02620b941678f47205202c418685b500d60ef4230845d08ca0e241c5825d1aa641e40de83a10bce177c254821107da101c12f830f0572000c10c810d20fe0ff67e0843f04f222721f6cd5301e2093c00f82bf00ce086c0e843a188c2117412e81bd08ca354c1c590291e8e04c404c8405201e03c439382191fd2373479e848d195a182c21f8fc11efe)) (q (ReplayFast.packedGroup 6 0x872017c4e1005d0c66141806d077e00a46d784f7043a0c641be43018d721022141c0291b5e0a0c276821d06a60d9c26883151cbe01a41808599095a0bfc281872b1b722cc46e88b16860300a410e8367166d0bfe03682bd112e2cb2141c029043a0d4c017421d9b3e00a2017c3bf02f900a6191808d166e04dc191802900d6132c18a8e2b167a2cb41418dc680532cbc10e802900d200bc191808d166e166457f8d730e5a0e5a014cb390052087418a8f6f165e0e4457c4029965e0c8c0468b37005e00a40368323011a08741df83f706fe01a418a862f096236c43738d730d621cb417f89c908060c041ae85911fa9100e17f8323005e100c58f84d7009e05dc13585f30c2a3342201c323026e01ac26585fb1bce2e421fbc069062a26dc17fc323011a00bc09b8b3716720664264806b162d00be017831505fe2b8c01d8081043a0efc2328f7685ff2b7417f86b286bb0bd43198631026e13246e784a885ff018401d831506ba021a17ec6170c3a2bb42fd8ae685230c5401d8e56843b087414882ff005e01a418a83f716ae2dac17584b509860bf4741840316122dbc6fd86e70bda2dcc2da85148bdb134427084e309ce2db45b88b190a3e170409a866e87ef023410e8b3685fb00bc5a3421d85222cb4191821d00d22b7417e8b1703320fda1cbcec1162d0c8e0178b30843b00bc10e8323168d087601d806106b20872191c31508be118c0458e7108090bfe59c83010b662d0a17ec315057a363c73e4291805e2d9c0468b7705fe2dec30b861d16fa17ec5ba402f86460c4431984650c5e0bf401784e10522163c1a8c0c9076d0a462d48b42805f2cdc17e8323062211941db83150e922c5c017831503320a4456e43018c6618b41cb42fd86220c8c0be429180b639aa0b3c4e102f900be59782ed00d20c5431986310c5a18bc09b802f00660a4425a816709860bf41c789b7138e1f5c3e989c9060212a437384d109c2138c28289c50b2a14c45ca85ed0cdd0bf6017832305fa0bfe2018b4885fb039c4194167805e039c22f84631e9a0a4425a802f00660c8c1768069062a18cc318862d0c5e04dc0b382fd16ee0e3c4e387d70fa6272418089c50a6212a4373859509a21ac45c4866f1b9613a458e8b8d0bee37d217ec16705220c5439f838f0b3227120b3c02f00d2164417e8591052212d4017803306460c4403483150c6204dc5bb838f136e1f5c18083790dd600ec399816703a6384c7d38b88852300bc19180690c6618b41488b790992154c2c8835116ee0bf626a8d60852300bc0738e3b005e039c191806908be118c20684cb05fa04dc31884650c660c54034831109960a4422187d1136e26e425483c7133226ea148c40309960c4418a863308ca18c431782bb05fe17ac3a087d9139e17cc4d682911b960ed23a0c5eb0c6618c431782bb0be217d43f489b5052213c66e5817c85ff2cfc3178dd7166d0bf6319862d09aa35842c88553167100be034831508be18bc2318b051d12101439f82fd005e0e444db87d713920bfc22186e71ae627044e186b10e5a17c43a08ae509e2135467483d311412b9631986310c5a04dc26184a909c614142a98cd08e8301a4580874109e318bc5c684f10c1e338458e42fd8e7e0c545828e8908c6117c202832300d218c4316862f15ca2bbc57e852f071e26dc4e482fd088635cc4e0872d0be22c045c78b8d0cd638e42dc4b0189aa16646a34afd862a2bf435c84c916712bf618a8b4f1ede2bea577c4b109722e2a572c741062a2b8657c8f6f16711d062618069062a18cc318862d0c5e04dc1c789b70fae272422184a91382138c28285f10cd62e6239fc32316651a2e0178e1e86a316bc5bf432386461a2c21883508d170c8c218868a86470c8c596471f89aa0c4a191c73f06461ba61728b9886471ba4172840308be118c206832300d20c5435c8255091a0a841418e71166e2bbc59381990e811ba639f831100d20c54318862f08c62d6c5c2840317061ba458586b9091a182c6ed860c8dd30c4431884630c5e1c7c3748b1a8e7f2cb420183230e7e2cda419c45f08c6103239fc61716791ae60228e808d6b18b4317866a86470c8c1b686b386a21a2e231845f08090d4618a8e891c750c8e18a851b0b6a2d0a034c32506460d446cf80690d661a2c41946b38d660ccc1968b588d672b941938ae080d30c8c1928d9f00d20d445718b57067e2d9c5b9868b8c5a18bc2da866a86a30d441918069064a367c6af435180d20c8c3458b6315c60cac5704323864a0c540444059826a0162034c32500d20c8c359406980d2023419283511b3e2d722e3c08d166d0d46034834906960c541a8873b0b8e185c6bd840316f6094c5c145c785ea04dc22f863308ca13342e383150e762e141298b7c86a318c43178b5b0d6a0d445b046b58c2e2d142018b5e8d6701a4570868b864a367a26ec61715d501a60348345064a2b74191c3150e7d05e609a85c104de122c35c8178843b0c540434069862a02340348ae9064a1cfa046c1370986390a034c343067e0c9418a8b7717022d34034808d162217ec5c68e2b163a09bc15e83a707522e2410e8b0103fe01e44cd408d8bf60c5415d82971f3239f2034c5fb171a100c5c585c109720bac17d831500d2366c20f8d71064613441d48b1d17122c0409a804f03fe2c8c13581790d66) (ReplayFast.packedGroup 6 0x32ac17a82f3195200cc199832305e62ed203cc033064a004c005808700d200cc03c8330865f0cec5e9832f17a90cee19d832917b90cc6192849b09260bd4179833117aa2f74195835486630c9424d849305ea0cc4193833d0a322f82198c3250936124c17a82f317a60cc428c8bd880f301a401983250936124c17a82f306ce01e438b807b090e0cfc19983490a3233e203dc34300f501e6019835d00f21f5a1b3c03300f21f821aec033064a126c24982f505e60c040b38cf506720d5628c8be680d301a412e425384a612f2191c32506b901de1aa8f8280d3002c00c80af00660c941eb83bf08ea126c249806906fe0d9c3bf8fb10fee10ec24387171a623dac372835d0a5e0c8c00d906b0a321f5c03b8d3686cf00cc0b3836686ff0efc019869306cf1c5c4ce4115822a14b2034c033064a01a41aec0130016020a034c06900650c8e3bb852d10290c6638b848680d30bd41798cb10b6a01a2188c57f061b03247a342fd88ea1b8c7b542e986ee0bf41ba4033806609767e88310811b0b3c02bc22905323b2a019c03300ae023438b81678d2634c47b883951ed502360b38c3a80930c8c430403382ce30ec02b808d05e61c5c38c86931a621a7425e8f711ed600cc024825d0dce10c422188450efe12f40748f710eda0ba4050800100de03f408d4115814e3a9202bc16706320dfc0b382f306ba340c18c808d05ea0bdc02b80a701560d9c08a8d390eb61bec243843106ea0ed42d4878a822b059c18c805706ce0d747b3816705e60d74681808d0936124c17a811508620ddc1ba8cdd0b5206cc28a41158bae059c179835d1a060c6404684a5090e33f438b8443061a38e42d48d010c2e33fa02bc2f502ce0bcc1ae8cf51a060c6404684a51876045438a87170e523bcc6978d3104ba157c69c84430ba204bc4228e3918ca112c68080ff00ad0c366988f6b0a5e200440f82e506190d761ae816706320dfe7b8836b8d261c5c61d435d82ce0c64046835d0efe0d9c1ea878a86cf0b3423a83fd1e2214ec22886e286bb027c1ae836b014e02941b3436b8c6a128424985b30aa50d9e0b38319022a0d7404682f30fee30ec38b825d06de110c1fa884508f20d9c1f98f9d0fae07cc40a436780e60b945e34115822a039c25e86930d521c5c3ae84871a7210c42e78cee822b0bcc17c81150eb61bec7a98486822b0bcc17c81151a710d761798cb0868f11d431a8493094a0bcc3c38311008e1b942f4875b081634a407384bc863318d424984a50f0e0c4402385d70bd2007400582f301da03cc6294167811a059c4258167059a0a0c3ad8d29062b0aa43c3428388ea1b941884167850610c423a816706021c5c18a4167850611d40b387170631059e14183bf08ea0bd418c87150886059c697884506ba3bcc2af834686bb213c1a9c3d30efd0d1e225857b10ad0c66218831588860c54241428385060bcc31a8493003a002c2528787008e17a455443118f0e011c40e428385e60c64141831086473d0c17a810b21850c6618a83bf05ea3d0c17b812f076d0c5623d8479077e0bd417b8861076a15ec42d83d30f010c4623a8303887e120a180c2cd05ff1a4c69890831ee10bf62888080811b20ec3bd808d079220da148c2df0cad023641d8c3b011a0bcc141c71704bb1a4c6988fbb0979094e6ab8f6a843b173c0738710842318bc6a5416785e60be43498d31097a34e407381158b9e1032046c431106e04541668475107602342414115906e0bd417b8115107611ec42083b50af620f43ee877a822b20dc41d83bf059a121c046c7170d260aa43bd407b85ea0bcc1a3833719e901ae28c8ba31b8101a612e821080a30b2c29e846d0c79012625a868a805314847738552804b00944e884fd1371009627f85011561008e012802300922dd40148daf062a397c5a4825716f6187430c8b7d09c62dda024c051062a00a472f804904ae3a245838069062a00a41b2808880d3045456f4051862a012401280291cbe095c5a54049862a00a40128049099a1ae422f8463081101260128029043a0d8c58740258052008c18a873b04a62cca011c029062a012423283bf004600941b48f69010d00960148daf004a13bc1df84e902f900be7048b5317090096012802f16a62d2c017c0230052133418a845f08c6022c1804025804600a4012836b166d00961df802900460a4418a804908ca3ddc0434023804600942e38b30804b008c5988137005213340358b2d096e00a46d784eb0e260c5472f8051026e133403584f705fe0c8c5968257005e1344034804f004a01ec343872f1b8a140a028c3150052397c596825700462b8c575808d05fa2ba2011c311077e18cc01482f30c62133427880291b5e008c0288b37165a3a0c5828115166a0d9c6cf405186220efc0b38ae880470a0c56e84f7062200a46d784f5005e0c5472f80690c5e014417f830306320c8c03d802315c10c8e017831501a22b8218cc685198e3312181c02f062a2c7c5908f6f09b22bca141c283162e0c540148e5f09ee0bfc028802f00d2009459c8f6f15f203446e48302804b00a42668315004a0c647b78b0d0d722d3a18cc029099a0c540118af10d722bea141c0291b5e13a418a8e5f15da2b7c12b84dc805f00bc56e83bf052200a418a804908ca40ec1db402f850601b41df80291b5e0c642e3802f06fa))) (q (q (ReplayFast.packedGroup 6 0x1332059c76901171bec61d40338abe063c04580330efe15fc3ba82df08d602cc1f6832b05ea004c00582f308620ba2045c55f031e11ec1e480330afe203416f86570ec61a4c19580b305ea002c1798019072e02bc3d9802d1e62095c1f687f705a619a4218854f03de0c6c1bb808b05cd0cae86283c9079e20da12bc78f0792214a0c7c0330166384442b818f0b52169470882f505e60cac420837506f210c412b806d05e632ec6558487072a1c6c34880db0f250cae17a82f3078232e4655832b1965095e1e48792831f00cc708885701661e4c1e48cbe816702cc01985ad0b4e0e5c2d583bf1c22157c1aa818f08f636b424282a305ba1c5c41486930ef20aa43d5418f86aa0b3c24d801300160b9c0b3829f19021fa4040818f0f26095c0398bac86ab0b3c1aa40b3806616b470884ef0166059a277c55f077e00cc1cb8dad08f6121438b869305be15fc2524353821610ba059c8570016006443180b30f96201c0558c0e865f0cbc38643518afe00ca199c14117f506ae5ed81ab17c500ce12e8353006506ae1958bee806706ac199866509de097401984310abe0d44043c08710ee201429f88528667140c199435187d60d42281c033035618bc1a1433389de00cc218833304b913d63cb802d0fc913be0d5855f00660d44277825d0c5e10c41a1802d08de121c1f587170e3614bc349867f0b3e13fc3f284f185a2002c728882302a2377a277c25d086213bc3e283eb0a761eca277c66504ba10c41f5852f19020fcc78d44eb9f0e10ce14f840086a306ac3e0802d10ee18bc1a180328357128424d858f03560d421f5cbbd090d0f3641585f30bea218219bc02303d90cce199833686bb039c04f812686831284249855710e612b20d5c1ab0066157c1a0434385ee0bcc17c83eb07d20d0a1a0c25d077e10c424387150e2e34bc698835d02ce10cc23d86570f821ecc3e282a31e210c1629d859c835700cc2af825d03560b9459641ab8c5a10c425084930aa610cc03d8336806700cc1df825d0abe0e5c1e681ab0866137424287150e2e34bc34983050252039c1a0430585460b1432b88250bca0c1226ec25d08f611e40244433805a0e5c1df816710a611ec6d6848505461e3c7db87168357126c25083cd0b1e00cc1df80690abe1ebc3e581ab02210f361e68665003a002c1a080b501e50b0616482c0879b097417a800b05f200641e6865905ca109c26e87c510a6217421980af0f1e029c60244dd8942124c2a9825d005a1f043d987b70a7610cc67543cd84ba12842498553079a1f043e287b30a7610fc69143cd805a214c12e800b003202bc3c780a7050710fc61641ab84ba0e5c24d8493003a004c005847b090a1c5469786510bd60a0c0868761010214547ac416782ce21f203dc023057a0adc0f6403385ea0974179843f00660ddc1e68cb68067097417a843f0026002c179808301020dd40c981ab03660bdc17a83b7025e126c25083510b1e097403484dd0cb21994275807b005a00ca275cd1d1a1e323c3808c6686a30bd417b835089bb0bd417b82f90cba0edc173812f056610a414786d489a309741a9c4d1078e0d4a26cc46f0875134642783c90f1513363d0802d101d0f361e6878b079e20f21e6c3d3079a1dea03dc07b0f81132e47683c711d112e619c8bd4896f1be438d44b58f1e3cc440244b19fde1c5a256c8150fde3e0c3d344a58f421c34404443b8902100e6b7870c87ef03b408c439788de11ac3d9431b85b2153c32342138636084c5e7425d84ba1ef21bfc6690a9e3c6a12ec25d10de0d9e316835d85ee0be423b846686ab0a64173434b859e0cea1a4c2d704c50c6e18d8339068a336a1a3c2f305f217941a1c47708190d0617982f9067f11dc203433b84520a6413143378f661f14250849300160bcc00c80b30ab61e6c77d85410eb6343461786fb0722121a19ac22905320a3a199c02d10a61284249800b05e60064059855b100a02ac7c18c21185e1a4c1c7831886633e0c197cd6f090d0ca627f8cd6864f0f24242432381ea043c09880b701a90c566d5847e82cf00b43e54113907e00b43d74087810e213c2a08800810f14ec29e87f680f31dc4016878e80d3002c1928013010601a417982f5010e044c0b3807884b337b43ad407985e60bd404380790225059e2da8bec8227341419b834b068633e2043c06904b2059c2da80870225059e17982f517d9021e17a82f302ce0ca419a8bd880d301a4043411385ea0bcc089430585e60be439e42598926126c192825905e60bd485b851317d50966249849b064a0bd412c83290682144c5f0428385ea0be421342598926126c19282f317ae0bd45e983350a262f620b3cbd306822f82043c2f505e6021c5eb8bdf064e2f92043c2f505e6021c199833f19ed021e17a82f319fa0cb4687407b87a61dc2019c87707a61e3a016c02d006610c421d834680f30c9424d84930a2501a603d82f505e60cba016c03305ea021c016833f064e0c8c5db402d810e01a403c802d02ce027c7b886a90eba0a0a0d8c34504b1059e03480790066128424d849305ea129442581670d521d747b58efb0a5e0e548028c23065a0cac0f78b9d0362309a0b3c84b059a0c52016c193090e1c5c3498d3102ce12f47b88d391ed600ac25c83050dde19e40168c711efa20540a887f71f621dfa043c06905e6) (ReplayFast.packedGroup 6 0x12860a981b485e702a40538938857b24242f988e08187342445988b90a7622ea032c2bd038e0b3c6a98d3f00ca0bcc061438f98c231340878bca85e70b3c179806503d209940e38fe9098a032410ac219071e0852061cd2b02ba01042524065857a350c69f81c7059e35340f5815b00ca1284061901c872703640ef848484d3011c4754065859e071c0f582bd1cf213247f48d5304d235f40328d5a85e7071c15e82cf05e6408415f42f3838e0bcc69582cf057a4272179c2bd1a86071c1678d53007e40d41c982e70b4a0034702901d0b1a13d433542bd859e0aec011825f057a15540f58cc305ce18b431780ef05e619aa2aac0b1059e18b431782e70cd60b3c15d802304be03c416782bb0046097c07782cf05ce0af42ad85790b4a05ac2aa457984321fe4062455b859e0aec011902a8aab008c319863106820ddc2d481b7031e1f32179c023057a0bcc0f585a5072500360068003015d13d60a881c71eda353427985510c82414425244f18b1a35f218ac3150cb9137630185fd0619134621a8f90899b14bc84744ad8a5e21ca0f3c4091eba10120bbc3dd1bf9013e18b83b6804f009c0ca804f0e4605da048c1e303ce0afa040ce530261004600480110101002e048803f001512a62f28e4710e50c562748d750a420c52069c0d3091204aa031c6111fc2182a005c00b00c512960058bc8809b002c02644a18016412a24dc00b0d11124e00587fc88ab002c62d4269801609a221dc00b0b050fd60058ecc87bf002c7d34181801606021e6c00b17610ed6005901e818b002c06241cf8016073a1cbc00b1f850e4e005863e871f002c7ad437980163b721bbc00b1da50d9e0058e4086b7002c79e435180163cda1a3c00b0bb90d0e0058dd48683002c6e5432b801634d218ac00b0c950c3600584a8803f002c00f42f98cd6024a17bc46d08f63e3424182a321150bd6236847b0655097623d8dbc8423084412e89e70a7627b212ec5410a7a29b2108ca6f13de14fc540406980d22cb20fac00b1fe611520b5c02316262be40ea8b3882cf16bc2aa407980462c5c589819515b901a61728b428093002c0f881ed01223652019c2cd01563c2a016c2b9056a097a00ec14103b5004e009801d184a0e3c60f401d87260e5467e40139a3630ac1c88d06801700cc00580130f2608ac03c401384ba002c3bf846b002601a43c58049006611ec24287151a5e39a46bf8774802701a4268400b84ba002c009803305ea0bdc1de80c906ce0f7c0b384cd087e1e0a005c03305ea0bdc1de825d006608ac108843f08d201a417a82f7016e0ed41df84870e2e1c6c3498d310d22007400580d900e613d2005c04905a2002c6ef8151005a1f1437287a6805b012401684f0803b12842498552802709741868013006617ac33082f505f20c5400c83cd02d6109c316834280330a646d24013806617ac330806900920b4424d801d0026002c00c8d8903ea0a74856866b0c5a0c541148dcd0a0610043218d68862b097418a83d318761c5438b8d2f0d260d04252833706761f2a1a0c809104a0cee23d8e68866f10fc197431584ba01a43e08879103e0c4623d8f9c84af0f4c089c2df19bd021e61f8d5919a901a612e8087066e38440b3847b087e120c38b869302d60124168803305ea002c17b82f900320c4418a83bd022604bc03480af088a095c21783f307ea17ac19d878309490cde1ef825c864f11ec193431580660bd417b83d5076905f618a8eaa82d70f7c0b3843f1e6a1eac0168830810f3634024c25d02fa0efc1a882d302d63844334839700921dc43cd87cb0f6611ec054843f1e6a12143d5871b0d223ccc85687968093097421f825d02fa0efc1a8816b072e021c02484810e2e1a4c21d87050959012612e8e1108f611e41a1804882d70de412e817d09ba1c5c34987151a5e0cdc3e083470f9611ec73483770682002c249816b0f36286424d843f1e6a1eac1ad855b0f2e145427f84ee8ab70a740bd857919363d3c0db435b866e0d4416990ad0f821dc424d84930026002c04087970a2a3c021a3c35b06a10d0626e82370e2e1a4c1a08350866f09741a8846f09ba1c5c349870d066e1ddc3b982c90252039c1a3433784ba11bc0be83bf09ba1c5c3498d1106a200cc1158807066e0c36019830c89bb09741a8817d077e00cc2428487086208ac26e435182fa0efc12e83510ab600b43cd87c100a2022e045875a8ab701e401982f505ee1f14402846f1e521c721a8c25d1c2205f41df816708f60d443cd87c508da121438b8d311df61eca281c2991cfd066e5d681950336324a277c2e5193912d617281bc86f30e5c12e418f831e31ba1bbc7750fd634443d0435b806608aa1a8c46f005a3cac25a433788f6121438a87171a5e1a4c79888011cd21faa115c6650cbd05f617a803305ee0ed2043c03305ea05f4316862f045612842498555010e0cda115c3d5045601a4316883f0fe21284249855b106e150459c43378cd62e4a115cb2d04560d4401984a10c5a124c2ad833706b60b942db435b856e18bc24d849305ea16d41b684450a3242b40978d1486a3128431684930ab6021c35a8b92866f00cc7a3432b8cf618f2115c03304550bce15e833685d30d6c63840338066097212bcd4b056e0af401181ea831f31f40cb8c9c80670d44019818f0abe0e5c6d6836705be)) (q (ReplayFast.packedGroup 6 0x34c436f8d871ee212f469c863d069a202c04f80e70b9e14bc41a81f30696110c18b87d520fe209c0b78c8c8e031df417ec6e7055a04547088789078e0bf208ac2ad0dce11bc1e481148733126c1cc44b78dce38443be83d310990e6637886ef0dce0ab43c888550792121c25b83988df31b9c21f86ef10f61b9c156878d1c2221d41e984870e2e1b741cc88508de310fc37346ef8dce11ec156846f05e20bbc314811f087e1a5a375c58108750f7e16983de8dcf1e1437382ad08e62122373c2ef05e21b9c4388629055a047c37784590d3e0ab402386ea8ddf1b9c43882ad08fa21641ee80471036394407686a30d3a155441c8443062e37f476885eb01ea042c41682dd094d180e2b786028dcf1b9c24d886c882f19841ee841702611bae728881a8dcf1bac2eb86e68dd70ab481882ad08ea394437342ad855a1eea374c19702610ab621f82ac875f0ebc217469580863cea343c4431bf912962ba84a4882f0ecc21744158c0e406a156c7bb0dd21dbc3dd841708f618a420a82eb05e20bb4177869709060ab438a871b07da3e3469786df0abe17ac1a687ad0d2a1e7c73487bf0d0e0f545b283c90f611a563da82eb05da1a1c0648e1b084e2d541b083ba882f1f2420b8e110f7d105e3b784150f760bac17683d3090e1c6c36f834d0f5a105c09886870d2a197c1d58d128d2b0b9464b4417882a1ed43b787bb05d60bb438d86df069a1eb438c869d01ea105c172811b0232110c03680e71999105e32e8421084a345a20ac7bb082e03d407f87a90d2a1f0c236847905e20bb4241802f0e2a1e9438384150a051a5623b869500121f2234ac6e90d2900be236802f0dc9105e3dd82ed05e211e420b8d6b0e32120c374c46b0f6110562f584148dcf206c02387848dab05bc13b46958daa0ab434a46e381ce0d2a36ac62905e20bb4177847d0be21c221ccc2eb05de029c23983988d730c84041411585d60bbc08a42fd85d60bbc17e46b386123cea358c2a51d611a5617882ed08fa17c43858ec28d170c5c2148ff721020f8c1f285a91cf60ddc185835a8d1342bc32c8dfc8d0f0c5c3da46858a763daa17ec53b05f91a061678dcc8cf7055428681bc8bf7078412845839fb6046a291c047120d147e1f08180868b121c0ef8f328673071c159822f03da3544020801e865b0ce4685832d1a310ce61a2833919f513767928ac0869308a41a444bb892a35bc0b5432788e20c9a253ce51213634ea24ec4e3050a17ec85d849b88ee00220bcc46d1d7e3aaa029c4ff00e63b6c2cf811b01b206840cf86250c46147c2b28053097605e210bcf9b1e4605ec15c85eb18ba085a0eac67f0d761a4427f80731e663b6c0ea81a0892b11ac19344938152070434085c684d309a4531445587a63cb218ac5210a4500260048314887700242c1400b8012002a1fac00909b901260048048809b002402643df8012126a1e6c00909250ed60048454872f002421d437980120fd21bbc00907bd0606004818086cf00241e6435b80120ed2062c00901890d460048396868f00241bc432b80120dda186c00906cd065e004835a82cf00241a8413d80120d1a09dc009065504e6004830c803f002400f41378a5e4102004c67b026e064c24e800905a212544ff8f65032d04de0b38009027204ec09e813705a227fc253867b05ca128c0db85af0cd519ee5a1849482cf04dc00482d1027607b429781670fc619ec04f8ba90f2919ee09d81371c5200220cdc19b175a31b40cc8c7a829f0f4c0a7465b85523cc4506404b9c56012a325c5f11d86190e21c86948c7f06ec01d81b68c3b08bc78e4617898613941af85188c2b116c18b8729025e10a2305c46d0bae1d1c3724007800e000c08644a986da111203cc9a9124a27544e780790e1902460118090867b11dc254403388e600ca0d8c33d0361180e331865e8bfb00e472945fb898237c2018c23b006105c609a81708bef0b6c5f9404d87be013202fc4bf00bd17b601186f08b8f0b2c7d543f9897e0fe2128c02304a1037616c80dc8b07137432e431585a60c522bdc3cf07a626ea2bcc3dd0adb110c65e43158cca0c5411544f5887e0bd2253c13b027a18bc15f44a38c5a15b224ac57b00110eb62f98bf2856f11841d684268563006c023416b858a0aa20b3c62d0af102b67fd871880f31a4c38b84d0805f35b446d4017887e3cd2008c4390bea1882004c583002218b40048017015a40dc0b540118022125425385830c5a17a427a8b3c802300bc2c182b70c5a128c24a813d026e004414f82e704c2097c0b385cf01ce171c0b588030e221e62008c583056e18b403c80110bed01e62c182b10b06004609c801100f10ac614c85ec805f160c15b862d032e0ac42fb8299005d17de3f1813d026e098412f85cf01ce1c443ca42b1853e0ac2017c62f0fce0adc24e84a7027a04dc30687cf0be617b45c6826104be0fec01745ed8f9e129c317849d0c1a1f9c2f986e8832f04e409b8b371626065c58b45838af2160a2eec36506de102a2c1c583027604f417082be8b07354c2c182cf092a129c2f484f505c633c22c1cd5305c6160c2e38c0f026e075463b45c78012005c056419598ea32240ca8bc08b07354c81b82e319a515ee09d813d05a20afa2bcc2d31aa5156e2fc8d3a8aab01d441744f58fda175c40144c98c0e38d2252c6030cb5) (ReplayFast.packedGroup 6 0x2944b845c187a6419a12bc97b04ae250a2b5c6311b4d04561a8865c80a704540294171822a05c22a1c1150ced000608a8000896f045436d448b822a122a22cc1150cdd0c0e08a867485fb045433842ed89fa188a0cec48901a9053e0e085c6826f01d4581412380ea3faa06cc2db1a75006600c8acd024225ec23a80471be629ca00cc0d90032048c6c39055024216340648e351af23e6410d82e504320b8c6ce87030572098c09b819d1f5e1f7450341238032036409081230cd6053c16881c701923e640338b43057d053e0a7846d142624c450b843f07a630ec7e88f350e2e27a404689f48247006406c812108da4174176843f02461a4c38b848709060f2423d8abc85db26044b8893108f610fc1e4839e806311ec1c3401981b200640908e11006204dc0ce87dd05d906767e88a74826f11b44be830307a6022a018ce11024200c409084b1026e157c33085eb087e121c38b87191a6219f47b5819d05f904de0908137087e121c38b871b0d2634c433f8f71097a14b469c8f6b013e039c2e7852f03e60bf46a789c085fb1a4c090852d157104de21f84b1026d06762c98cd6826f121c38b869302473ec434b403192fa10fc1e98c3b0e2e1c64698867d00a224c409b85eb024606742e7803106522472018c2cf053e05448078fe10062383484a419d8c3e164c6dd41378cc2157c091c3eb0a7625c2031c29f1f4500c67f480628033036409080190cd60454236814f04a2048c42f8a4b13022b4c1e98c3b05fa1c5438b871b1a5e1a4c69886bb0cfe3dc425e8d391ed6052404f80e70b9e17542e8852f0a6207cc1a5848b033a19e40184123896211ec236814f04a20b4417e84850e2e10fc79a812302260d5451a412392fa015c54a40198032260421f8123090e0f2455e41238e2e1a4c2968abc803311ec09183bf07920f3c00c813705db3f44534413788da0bb4181401988da116451e82cd08da0b7c552843f1e6a1e0c09b8a890bd614142888503204a006222cc47b128610fc3c184830bd61c6434e86e6870f10fc797412388f611b424287170d2634c409183030a5a1c34534412388da11ec24287171a621a4c25b8123128612f469c843f1e6a039c2e7834b1469048e0e9846d08f6121438c869d0e2e34c434987151a5e164431382df1b5a19542b585eb0dce047c2968f71097a34e47b580a101d212cc2e085430e620e1c09184588dcf10fc79a895f0a060d5407a801b00da046a25bc47b096e250c79689dc896f11b423d84850e2e1a4c25b8f2d0d2f14b450344b792623c7c4b844b187a60f2455c4403858e0ff217ec46d0732260453c840305f90e6623d84850e2e1a4c22a81130731115653a870d12f90e664a1870d1451094612883d31425053e0a7847b13023ebc569419d8676273c54c816f03390bf6236848508f62b4c3ee8abc84a3285c4ee81131425036609082510c5e384456883d301b20bf453b833712fd0bf61e98c3b0e3619fc38b869305fa2854798897e85fb071c0328fc9053e12c206cc12104a2384456883d318761c6c33f86910e2e1a4c21f8a4912fe0cdc7988a77142a0b3c1cc82e508aa273403984ff05fa40fc06c445582a2115480c81b7193612a464c445582a208a412f80e70c262aea1ccc65f0abe167c27f89cd06730a7c656425182422b541cc8ad108aa292456883d315aa11ec19c897f05a2071c23784850e2e1c6c349867f0e1a29dc0328251053e07b4258cf51139911561e982df19be11bc4bf439995aa11ec4bf83991f3a29da1ccc12112fe11bc23d82cf087e3cd42418a970e360a6434882e700362aec03680a70792036a0a7c14f12fa01dc55c433992fe2b4422a8a1486071b944a842fd987613fc38d86bb033d0bc61148eca85d733b45e88e7119cd0ab61a3833884bb3be432a41218242097447e847b0936240a12ec88d120223f4166812108f6240c70888ff087e23cc78883c704b1048609088fc826f11b417a813707d9048612e81210cca240c15688ff04ba223447982eb1f3e22d438a8d2f1cd22314071c1c71f320324251806781c6370c143806702190ab612e8669024109764468901059a097447f83fd11e5097612e86670241097648188f31202433444683030e2a1c5c69786931a623aac7be8f6b11be0974468412185e20ab448081211206037623b80dc82430bc4156890111e60bf447f8f9f0e2a34bc73488c5038e128c7cc80c9195a370c033812085fb0ab4480886305e10ab61568903111a0b3447983fd1f1223fa156c88d059a23cc1fe88ff05e20ab482e88c4855b223416688f307fa23fc156852f219a0b7c17e83bf0b76157c1a6c43f07d90bf616f82f1111a0b3447983fd11fe0ab429782d105ce43342428dad0e2e157c34985170b761c341ea88d1088a3d5a178c8b505e2240444680b51f3a2342178c88d00ee23ca177c2cf04520a6485142ed8eb61bec18142eb89623e7a12ec52f10e62404239822905320b3c175853b11fe3b7c4818ecb11fa10fc12e42eb85d618d41aa82ad0cd50bae1148299059e23f421f8ecb0e2e121c1e38e1111fd0ab616688fd1c2213d448141158de20e6437c86ef055a1e4408a8854855b0e6437c86e7055a11bc17882ef0c4e047c34b847905fa210c70887010dce0ab423782fd059a0bac17684b7109a3f442438faf10261c5c38d87f50d26))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1e12203c44307ba0c5c3c28dfd0642142428783631c1e172c1c48cb507ea04ec33540bd85ca149c3d980bd0b6a16b40dd8d77077a0e2c37440bd82620b9429387b30cf60c3c066867b00d20ac42038729017a35dc3cd440782ea19a41ee82d1080e103420f85c521520afc0f084b48f67000c0a984b5212606d2293c2e507ae0de43aa83d706f20f743d8866b08ee0eec3cd852718810ee60018153077212d427381b48f633f8c0dd8e0d0e55001600284a08f53000c0a987a88f5f2524372893a8f5b0ae40e582930c0204e23d5c103068618723d4c4b5036a14246c444a189421ba23d3c1510de10de66bb83788f4b1c5c3bbc7770d261c0a0d2c2950526139c0d282b9046214e40f647779a621a4c7b88ece89434064250475587761d54707842e8ee708c4026461d84fa0254213409d85a21ba40e4809d1a9a119413e8e20820b041430e473f82aa1cfa072c1ef03e205440aa82b906861dcc072473d82a61e2c69381ee8773362439543799c621caa190c3bb076e38841c4873c84670c8418f8d770eee0ee41c5805f0a260de40db878b012208cc00f477786421dda3d0c79f1c461dda3cfc05f0a42154c332858e8eef1ddc0f7472b83761cac0da479b837606d42618ddc8f3337fc2064797837233cc6c4473d89d2374a0d6c1ad0e7a07ba3cac1ad1bbd1e4e0aa81b88f230f241e7843f0bee3cd4542470b9ace1c2c0f6437586ea0df401e8fd68f1f3364737478d81923e64374841f07160f5c1db41b183621e023c5c153036d1e2673581ea898f34e431b89790a76262a18ac7891bbe131c18a478980860c2c3be478785a204c4081823504a11e160dd831707ba3b440c88dfc810b071c63f808500763ffa3c0c919136e26fc19389bc8eff0ae40e4902c8efb3a6c0f7477b82a2403c6a6442b825e10aa3bcc13102121dd40dd81b70eef054c04147758322320c213418b85be1dd20c4cd771e323b940c4818b1c7d1dd66d98dac862b0c542a946b989320de2231cc7f1c4d02562318095057d10a665e86b908511dce1f180950ee3410c09c476f87a60f24520476d87a60f244e244f98a1a13e23b4c22120891d7e375865e8e8f0f1c0894341868239323a0c2d502a20a6c8358de90e651cfe0e581388e7b00dc6ef473b862e006c1ea8e490e011cce16a8fb48e633cd448b472f87a60f244ba472b8986144a391c1c709451c4e65f8c3f019e2f12385c0411bb11c2618483748e072aac4b6816b14c91c061ea8317028a065c0608bba8df316d47e046ef8e921b9e11482968d2f3f3c65f40d181a2303a25cc023213906c65f381b1097233d2345c109032e0d0c04e45f7879e0f24556432d890e077c06d41ab865a06aa2e6c3dd1da210bc21885eb1f191156117828e8733153c6a84395838e07aa12bc57d194109461a182be828b0f5434540dd80323634059801905a618b412881c7195a0374064827a81bb02cc06e8019024202d40a24251824203740598019016a095a070c29f05cd037600c80dd0167048405980e1142225ec05280471f4229ca059c1210032199433480e1072a02cc23783991426285c128843f07a6044c61d847b0e2a1c6c38c8d2f0d221aec33f869d0cfa014c4c9817b05ca11521ccc39907a600c456940b3872a24c44c0897d016611ec1e98c3b0e2a1c6c69781d5123a05ec14e8455842e418c09785eb18ba086a1cac39508de115468883990d3e0f4c6978ad31d562a5222ac9f5002e285a1ccc46f06d634421cac97d07a60e62059c98112fa250c19d83d301650436039869681c30b940868065038e0064334866505a618b409082bf072a29cc4bd80ed01c215ac11785cd139601cc6228f4117650386539897b01da183c5498c3718a203840798ab7007e029c60d4395838e07dc0a2856b0b9a0e5437385f718761c5c38d87190d261a4435d867f0d3a19f419b8455087e014c4d146e7923a10fc320cc9b193201cc7d484448b9b418c71c85cc8733257c4c080b31d5505161ca823b073217dc61d8715028a34bc7558a888733257c00b8980821b006417286690cca04841ca86e7021a095c5658a73148e2b3c4bd856901da328462290bd193205d40884257872a08ec12b83990bef0cdc53c410d8242006433286690dce043417282d30c5a08a434081c9205a19042f585f70a0519061148625181a219c14785f7879a056c77a8bfc821b00643348665024204342fb83950476095c3208c3b028b1c5438b8d2f0d2605ac0a28a78821b048400c86ef05ca0b4c08686f103d221ca086c00d007e03bc08681808de300b476a82648ddf19a433286ee8bef29cc5238acf15262adc4bd82c502d6088461b85f70d3d1bbe85e86e78ebe0e5411d8257014e190655c8abd022628f2312c1511a9a07bc320900e8b8330ec6d5833a8ac70a7c74844b180e6264a00ac01501c23a1a1cac5c109622b2a091c3cb09fa110431c807502460e541a741459d5629620a1c143028a19da2a4c0a90a7e077211dc46f08d625c20d0c07309fe415c0d0823b0c4914e62a88549027113ee27d85390b4114ce2b185330b391b6e14485c90ffd0c9e2968d6f064d1a5e27f90528cf30b14095427382e209ca1e8c3d11ce519de18184b68ceb11b42428d6d1df507f634981fc8ce317cc4fa466fa112260212bc97d04ae26022e3c5c70152029c49845c7940e) (ReplayFast.packedGroup 6 0x37e03d82d11f920b9a02ec09505a20b9c06f8f8f054207842708e591f2a37042d5805c83c3037c18a8e5d03c202241ea836f074e025416882e705420dc401d815d1ca61bac2be842c86e3037c04a82d105ce0a840f0831501120f540f581ef057204c42fe8267098a02d43be431583c20e9c06f809505a20b9c1b88f8f03120a8418a8f890ae215dc1ea85a70bf607b46ef82b9007e010c133813d0356066c3c0431586e2037c04a82d105ce0a842fd80df012a0b4417382a103c20f5c1d383151c161ce41ee8443084d0c56168865d0b0210ec3ef8131062a10841bd4371812a133a0f0c09503c207a6027837083c3025438940df812a0b4417381e901be16ac0d9871281bf0b4404a90ad01be00340f48275013e0384173856d077e0f541d383a30b4e388c03d879702aa07846cf837707c6119c234807b05a242b430e856308620c6c156c1ab055915b600685bf009e15b20f4c09505a20b9c2bd83d703d213840d7850f0dd6163c217c1cb204507a606f857b07460e9c1eb800d012a0b4407090ad085e07a40f2879706de16940ef80288b4b0b44317861c885f037c006809505a2038485682e700f610bc3cb804102aa1bac70587868af7037c04a804f0e2515b60f48796809f003480980370716013c04145278ebe40643c9442f806e1e5206fc42f0a4e169c06f452783de054c26e442f812a0b44173842f09c206bc15881eb039610ec2c7442f85a2025485680df07ae0f3c09884dd0212054c3cb43cf80fe137206fc09506e101761e787130112389c1b9805d01bd0f3e15880cd03de14641f3861706e642021b8c697187d0d962bc83d6830b15e4044409d830a027415f433f8cb210ba18cc1c705a21c2a156c7770631027611881870559025604e82e500ca0cfc0e382d120ba032466c866b012a18b413e8687013a3e640818cd905ca01940e3833f20ba19ac251823509220324168862d04fa35fc3c78ddd056e1e340a980e509690ade15b81de867f361c04e41df8c5a077a13fc27f0ee1077e23b8da082ef38341e7414588860f746fe857907aa0c5c0848197028a0c241bd86f3080905161b88e6b031d02760a2837d028a077c0bb836f06ca0f54172809d05a23f5c098803b006e00e41f381eb005a0cfc74c85dc82ef05140ef83d5013a149c2218f8f062e15b4374838b0b96383c0bb456d807e010c1bd856d0cd60cfe1ee833e8adb38347f84527828a1374221814503be0f5418b809d06120dec15885151b82138c70d8dfc89bb04c408186e907161a2a1e7c515056312fc7ef41df879e0ac40a28317013a0eec0ef85a502620f9e70c8e771ca5077e0ef814485630ac41e7c14506fb04bc2bc42b1828a0c5c0ef90a90427110c1be41df862e110c190416993b23b2c4924145828a05a433483d682d305a40a283a9013a02241e7866b056219ac2da85b305ca0efc05b812f1c2e429c37c8781087e01d40ef809f03de397c10943cf828a199c1eb4145828a19a41f34145828a027404484dd0cd60ac4188c3cf079217dc4b4831114c1139673e90a71c2d137604e8089013a05a426e86670a3605142bd82e51f8113763a48fc68853275c490852d13890656790832f124505a604e8089013a0b9421486670cd205a41df81950a3a1be20cac131087e1e0407a84870e321a740a3416988520ac4334809d019a05141e483cf1d2a149c85484e502d239f428c84dd14c213042eb81948a4f0b947e0851d9f1e0622214c3d707cf132c0a2c2e5193103960a98ffe813b027407282e5025e0f9c21481450099077e24381df01a9013602d808302a600dc0f7854d009910a61f3809d025e039402d82e5028a0de60418153006e07bc2d7878b212a0de21f3c09d025e039402d82e505a20f9c1f983e581060f941f9c153006e07ac0f782b91de20a3c33581830aa21eb21f3c0e505ca0274097828b00fe0f960c083e5088610a2145c05b0106054c01b81ef00be0a2c73283799aee385a145c73d0f160c7c28e8e1682f319ec097804c81cb0b9404e81a5025e03940a2c4430289039604e812f05ca069433d80e5009b05e43008609009905e670b8293063e1dca072c09d05ca06943d98dd90cd240a4333879100d204bc33d82d1018e0ac40c082891ef606ec2da85af0a0e03940738c3b0e2e1a4c0bc8075177105e638184bd12b625340bc896e85130f742158e17075e0c7c1f983e7009906961ee812f0ada04bc1688069017a0a241bc81a505150de603486070a4e19aa144c12f05a212d40dd815302aa060c6ec87ad0ad607c414485390517105c33540bd86f2385c7bd81bb09c61caa04ecf8f02620b9405e809d0516110c02e841f1b6a388c0a981ef0b4a16cc1dd4359959205ac541428b851601fc380428b85160184041428b87ba054c01b81ef0b5e1de204ec0bd06b2027422183d708ee18b41ee846708860f74145838902a600dc01e80390f3207ba04ec2e5013a02f21acc0bd05ca0d62030c05d00c23b421acc2d10cd608cc04e844307ae0a2a119c03704650a2e6da808300c21d52119c00302a61c3c0f7828b0ef902761ee809d006e10a402e80831bfa0c5c70783210b9642ac1b283db1e75027611983d706b201fc04e42338642018418f83170f4208ca05ecf8f0179149e23b86010c1214e4395864d0512072c09d40bd85ca02f422184070a22)) (q (ReplayFast.packedGroup 6 0x15e4221812f028a0c820bbc8a511322284454846b0e8d043e172866502ee06447e08089021e018622180608323146c70685150af2110c1fc82b1060e13040ba840a82ef002c45288a7114210fc1e3853b090e1c5c6988f6b10fd043e7358e2702ee063a068c8a51132044c454408585be2302027c9af04a10016002812f0af20212002c005010a0ce416882e701a20c5c856813102120f742218427032215f42e583bb2156119402787ab02a601fc0dc40d185a242b4317865d0cbe160421d850f04fa149c0e49013079d02b6319869a810b132c1eb8005197d016e71181ee809f0d8c24e8404800b0b44002804f053a042c056808500b60f92056c04f02160a7400282d107e60692027c00505ca04bc02780ad010902f648683c711f502b602d85790105021600282e50349013e027807f0515013e3d480bc8043054c3359019046606d2002c0211f1e0b9402786e9000a0e2c0ef404f85a2039404240058262042408182e51f1e0b44335862f057e001437484dd0716172c2c3879f1f0e156474780ad0106177402740ad880e1ec2002c0e500090086098810902060b947c782d103960d0c0568665004102163d483b88043054c042878b036a00dc0f782b1004102160c88d771b12310404284e7096900860a9878b036a008403f83d70d72144a056c131020604241a181c91f1e19ac11984a0810b0eec70d842706de0f5a005c00b20ba021204ac1c718fe071c2318788810b002c064800b1b8602546568d7d09da034474582d10af2021405640d181a20b440058095195a0a7c0e38e97062e2d0c221861c81a3002c6e18095195a069c056c3d70e2500f61eb81ac804f16f42dd84bf030a349428c400b821e02b4097803d012a0b44005865f0336009c1aa80d100b6389c735874f03de0f540d885bc81a3043c0568095001600f4097819b004e0b441ea85bd0b7632fc28283471fd207940688bc4804f0b44173822707aa16f42dd889d097e14140c28027068d066e01e8d8d012a043c04480ad025e139416882e70016197c81481ab06aa0c543c88cbf18760ea438b87191c2e1a4c33e85eb033632bc16e82df133628c42808cd6833710fc02e819b09ee335a0d5c095021e02b4097803d05a2002c32f8227062232fc1d48e17035e17ac3048347187616dc38c84f71a79043e056812f007a025416882e70016197c85680e10356043c0d9852f0a9e16f41df90290752385c2f58c3b0e2e1a4c69881e1195e0a8c16e82df0c7a28e20f0c43f03c23dac1ac41e1931a182c4ac41ab812a00f40058fa5012a0b4407090ad015a04bc01e800b0cbe0c4465f83a9074a385c2f58f7b03be40a40d58caf05ba0b7c49e8337144906ae61d87190cfa385c2f580691b423b441f88cd709ee1ee40dc81ab027e02445338d6512dd06c6282837306be0d1c0d88c4280bb40a449289d900ba3dc2056c1311f1e02b41688095044e03d401e800b0cbe07841df83d5016a30ec38c869d087e046c86480730f0102b604a813101ea07841df821300da10fc0568486842700f404a81e107aa01a416880e1026204240818f8f05ce002c267817504261ba43c38343071612442b183bd061e107c205421387ba133c04f83bf026203d41688153042616c428381ed03960f7c814827f090e1c5c38c87770d3a432213fd029187610f43d24213899e010c0a9809f026206e43ed8c830eea40a421882ac830b1804304827e807b00f409782e906ca0254005865f05a2084c0c242e9807a04bc1b282e8862b056c12382551e3a0d6a174c0950016197c1688213197e42143b64213a15a32fc1e983c90e5e2b1c54681e988de005a01ec0950016172c22e838b0dd207841eb81e9007200f479d41e98016172c04a81e107ae0e2c374845d099e0f6c34a41e183d21c4a0d8c60d21763f9202ed075014e1cc449240218a4213842d1858e80170174010800b06fa0222014c4c504cd009e11882968017002c1be805c8017025416882e700ba0eac1d980210e9202540148577001609ac0d78347004d06be30081e0804f074c3dc85190956130c0138baf1d29009e6388be91922344c26f8026801700a402e83ab004206bc04a800b0a9e01741d583b300421d240d783b1005215dc04a800b068e18c41f1846708d21e442d182a1025e17b476883f105d206c2005c2a10aee0ecc3dc85191c02124415884c31d7a1ce40058e16805301741d583b3035e382c18a82130c5a00a403d421385a204bc70b86091bde072c2c741af812a3e240d6c4cb197d008602e837d0041043e16881ac80430174087805b05a20254856819307660eac0e98083006e054c01e82e703de06cc0108f890a9e40a43c88c711a06347c4358d12804301741d9809505a2043c0978e1709d20b9c0d9805b0106054c217803703de00f401c802103260eac0e984cb0b1e31c437584ab098a36dc35686ed18aa340c68f8d21083a344a087c2d1012a0b9c02e82d1012a0ecc1d5810f042613840d7850f0dd610bc288858e821f01741688095215a0ec41d58371035e0e8c7c485a30a1a0ddc03d81ef07c63814233812f08d21e4408743a386e2138402e80950756132c28982b11c0a04bc087cc5518d2043c5f4437180ba0b4404a90ad1cce0ecc1d581b902aa1bac1b885bf06ee04bc04885c91c2d0dc6705831587661ce40f0c12f1c2d) (ReplayFast.packedGroup 6 0x8ce119808b12160b04449408b81163bea119c005117622e461d87171a621a144404227800a11ac23d8113090a1c5c69882270466096678f8f2d131108ce50f83271269089e4858efb117105d61198005036205d4708843f04b2089a0bac43f03620014119864f02ea11ec1368f2d04ff0e7c4a4426d924e0c9c4f1417582ea232a124c4870e2e1a4c124425b915e0e7c4724233887e38440d884870e2e1a4c002846b0466096c0c68d111e3e263212dc4870e361a4438b869308d61e0c2f5825b046a344478f8f3512c9096e0858f8f0a0602dc7de8251849e24dc25d89ee849f34c4349852d1e4224a211ac46b013a0c9c79a89fa813b02744954233890e1c5c349800508d6079423d87830bd60274119810b0a0608d4124cf83073e224a11ac881065e22b2119c8af11ca01dc443422794aa3bec4f241b9945a1c344a3418188d61ebc1978a2f0d0a28b2082c10b020a06020d8c43f0362126c23581b907820f2400281af116211ec24187170d263e0c44441b9844e19a424d8005016206e40d98c0e8373089c33482d308ee19242ed8d750a96151409c870503720014316846b0f0617ac18f8e170206042c6d0823507163a1a0dcc4870e2e1b74113866905a611ac00281b908ee077c2668d74844f10fc11381b109960f5c002849b036602c460142278362132c1eb8227090e1c5c34980050162079c6cb8c02844f06c426583d7000a11ac08980b10372300a109c9671f0627f20fec5050b7906c600284430361079e4488f83117106c61ee8dfd0af211dc169862d0206042c0ef80ad071607440cb82bf061206c44d7824f08090216042888283cb225445e81e1887e0cc20dcc1b9014e02a449341b99ebe220a0d9c2f3112a02ac45e41b188ee1aca0d7c5f71fb906b616287688357096c25c419185ba06420d4c2d90731069e31a801881bb001406e41a5838e3a5a0d1c2db0759066e03d8fc8832303fc2ad409b813607420c7c0f50af105f600288b2827b198c30182d702fa04f422d86470a96059c1fa900883170b2c2a084f4830b0b3417f871682fb0b5c09e864882f311bc235894082eb22ac4618175119905de33a8efb0a821144750417588f619d20a2c2d70bc6191a087c53f0b39039621f809d88f605f2043c8f711f615a446140859f0622aa005c49f0a290016002905d000a336400280c9001600146bc82d105ce071c6be8dc30b16021419c8fe91d1638ac39c8e16810b0b44002800b05ce370c6be858b0542068c1ca8f6d0b0a3e640ba83df04ea001416881c71d32154c723849108be393a035c1c7013900f621f90a0804f23946aa88868017002c82e80048037042c3038416801700140e3800b00ca0a6414f826d0cd618b46a482490679002e00283dd038e0b443c780c91b0e3e646bf82e50b16161433581df027611dc1c5864d03ce1ba42a8844302a6039428981bc800b001400d80270672002c221857907aa0c5c097904f06ea0edc2bb85a30a160e2c1f3806b06121ba2005c00b000a0b4400d82e7004e36347c4835506720624866843f2142121c38b803d025e0c5404180850b9a0ecc18f83a90b7616f42a685188107243c28b8894807b10fc24387190d3a04c407a803d010a062c65785f3118100f647890cb1151009e00d800507ba3e2401384430af20f546fe810b025e185482781e70aee42ea013c00500363e2400590cd05a20b9c6c6803d215a042c7c78087087e11ec24187171a62013416f83ed0b9a157c1d48026807b001400d8f890016433416882e71b1a0a84043843f08f6021424183ed0e2e1c6485086dd1a621a740269099007a04bc2e683a9197d00f62af83dd026236cc07a81091aee06a46c4811921560ef42db8499091a039c1c0852f0bd23a7c20640399a62043a00dc03d000a006c01c844300b500e60448151053e00e428f81090105016e1ee801b0e761c041ea83170b5205da026c8cb1e4222fa01ec00500b60b940268f8f0216002c6c68667010e433421f84e5052a17ac3c1803d1196175c45f404d821615e47c7810b009a05e202dc00500b60514221857907aa0c5c09790a906e9051602d8189000a0a840058d8d0cce021c23d90cd087e022424187171a6242840a286f9193105160ca889a80b70b9421f800b000a36343338087010a43341f68f8d0bd60f74343855f000a002c8668667214205140c28d771c2e04bc08483bd07760e2c2d986e90f66054c02d418580d213e40c2812f018e03041bc82890f66007a0c2c131083e42a43c58db5037505161ee842b0ef216d465b4087921e23647e88894810b0b74042406188c20eba01ec78305ee232a01cc039005a30ca002c005007a0f7428e81891cfa429c1a9403d80c20014168803d08ee1924056813b063e0b9c16884771aea154405a83dd054206141a9403d80c20b4417383dd000a0184005803d088637f42bc8285054204bc80a81450afa021c4608017119905162bc8443062e0b4432f81450dd60c1c2f3837b0bfa102a0bbcef31e950186002806107ba05dc3358477015a31040c785790886362c6fe418f9cfa0f5c1dd812f09c905de0c48e7d01f613b4812833e828b146c70684430a2a130c15884bf060e13040f6840b03921c92087ced903f9018617280050016043c0bb81451f82063c04480611cd5051633581df071611dc172851b062e))) (q (q (ReplayFast.packedGroup 6 0x6347cc857f1b06125c2de82b51b520b9a0c6c08b0036415401e86692052063466c8e2f0f2102b64458e51119d022e00d905501160026002803d141e23ec21f8009044d022e00d808b03ca0b4c05641e588f6006c045800520aa00f4814818d03ca0d5407241e598761c5c69886932052016c796823312ed016e02d892e8117001400d9055007a079450788fb011610fc2368227890e1c5c3498d1112f10796334902908f6001400d9055007a06340f280e5844e3cb4072895c844f03944f941e588f640a424287151a5e1c5c7c7810b05c60b9405b8217035e3cb448d8073072506be6988a0d125e3c8417889e6831b06c40d7403d803600f402590550035012e7cc84c91c6a16340648c390b96040c08484250842108c1eb83890716007c1fa818d00963b120c6c30b00fe143c1bd417f8d0a14b445c409d93f627e43ee892a807b001400d803d013a0efc1e383c9017a132c23d80c919b2413c47181e70abe0b743fd409d82fe02740548005016242f4607409d82fe063401e800508d602740d98939066e30ec4f887170e361c6434986910d3a049c073832307ba11dc2f28409028e110c502409d800a02c4316801b08d6125438a87170e361c6469786930dba1a4435d867f0d3a19f40f2809d014e0aa4115839d05460e046d6855f044d027623d81f7087e014c04e891104a3042c10b422b8a5e125438d86910e2e1a4c23580a705520a8c6d6855f01ae02dc2e5845d217a3c6a0f2c935066e03944f6820d13f105fe0c6803d08d6006c115801b000a11ac0f2847b090a1c5438b871b1a5e1a4c33f81e71f0614fc0bf8edb0216085c43f422b8c5a001445e847b090a1c5c3498235041a08aa113c0c90b9508367c7810b0d02083419a410f8152043c604403d844e0f24235801b19b238bc01e4227831a006c1698669015b02b4173417f81ca221a056c477015a05fc24b418d844e063211ac8811ca222b20c6c005046a11ec0d98c3b0e2e1a4c698818d021a3bec4c6423588d6121438b8693031a19d47c1896501ca26320c6c235031a079211ac251087e08d2128c46b0457039445741ff8d2611ac0ff8177127107fe12881ff11763f44440422799b2006a10bc29d042d07fe12888ac83fb157c793417f8cd21c141ef818702fe0a820bec887015224aa035c02300d505e67288f8313dd05de7288f8313e105c614c8064821f14fc75c410d9ee23e0c511409b9f0602ac1264099823e1a9c688406188ee077c056809a80630ddc0fe401b803605e403080050036276c46180310ede30ec38b86931a222502018c061003600c47088a44806311ec03080050036276c461843f1e5e250200dc01b00c200c4004808788de433439785c112e900c6030801b006200262378469205200244bc403180c2006c237844f088e11a40029029125e0b4c33487051aea0f740e0894f0a8a0b0c2b983df12ba182418f8352803710fc03080050062021c04c801b021a043c1e984870e2e1a4c6888979093625da086ca0b141a283c49783d304561994197855f0ebe279c1f5852f0289006e00280870162006c0868717090e1cbc26580a508863012086c6931a62344402889748037282c507892f07a63f4400d8c3b13ce27cc80c87170e361a4c69886bb1ee212f47b58d39021a028405180e90a6e14c42e8899102e20a7c63e409991f6222c0bb88f702fa1bfc3ad8d290df60f7425e8c3b01ce0efc2658099088637f42e785eb1e1d021e21f82df08f6193c24183ed0e2e021c2b48693141634444ba403180c200c202dce5113cd00c600280b11c22016c0d78031141e25e40458c068063384402d81af0c5211ec16f81ff038200c44bb8669087e3cd43c1848312ba17ac38a87170d8a042c7c78503016e253c100816d052e087c5a0867283ff11ec002892f087e3cd47ce81fe835f23e447d888b08f63e7438288ce80b700140588e110362089c5078979087e34440528fd10d2629c438b8487035e110c02d8c2c844f11ec1138031087e3cd43c1848312ba17ac38b810b1a62140c119cf21129d089e497843f1e6a3f440ffc78313e6279c2f5810b0a0506c621f88fb111611ec84c8fd109060bbc467418b8dea12da0bbc8f9093623ea0bac29f0375026622183dd0132102c34483070ebd043e562849b158d022e3348667159101a65138e51128101860d8808b078e0f240348061121601dc448406180d2022c1e481b100c2232c03b888280c301a404583c903620184708890f00ee2252030c06901160f241e083bf036211ac0c588ef062e0b7c21f834d0f063cd42af85eb00c22392034c08b07920f1c1e083bf08d6001445588b11172384445e82df062e001421f834d0f063cd42af85eb115e0186034904f215e3bcc0858060811706c40ba810f03fe022c054817714a614fc529846b087e30ec390871707d602dc36e855f073a0e042e5417788d605da045c1ff021e06c404588ca83ff043c0ba8005036222ac4f089e30fba249a087c1b102ea08cc1448227000a123c058843f01523c7c23584870e421c5c38d80b70d2619fc688898d131204c47c7810f0a7e3f8c0ff8bfe851308cc002848f0512287c61d843f0e361a4436f867f0246280c0588937014e3e0406d80b700da110c13c4289887e121c38b871b0d26093c33f852d126a14ec31c8edb125a244414f844319d5) (ReplayFast.packedGroup 6 0x243c44a80050242134438b86931ca2236438c867d0d3a1c54367843500ce239c07f85f504ee046c66b806d033213dc03188a880cf0014090889509a21c5c3498e5111b218b4025890d017a0b4438d867f1b9a0a640b8877f04a203442568eda8097225426887170d26394446c87150d9e36341688895121e020c6aa803902a2233414c88a90116239a01ec5f90e6d009e38f801b9c2a38ca004c02705a6006c115843508f611ac24187150e2e34bc3498eb3007a0f1c1e481e70cd2012c4438009010a3e641738281092d012e349846b1f061c1411a403d845611ac23d843509061c546978eb3003602c4002804b007a019c0be860f0be23032033c04b08d611ec21a84830e361a4403380c51dde1c5c35f87151a5e112c84f8ec30abe0aac15185491242038c4a340c588d611ec21a84830e3219f434e871b0cfe1aec34887151a5e24d408989270192249c029844b03fa2442033c46b009b0b4c334847b086a120c38c867d0be241b4310404b88d611ec21a84830e2a34bc75987170d26012c440804d03ce019c29f80c90e2a34bc75988870e3619fc2258edb0abe3c9c43f404d88d611ec21a84830e2a34bc759888711020b4c33490ad10fe0d544fb888480971a4c169862d086a11ec26c8f83115a22bc14c82291b9a1c142f2887304c214946c84027803608ac21a847b08d6120c38b8d31004e0f2402588811df6224a025c69306023e0c45d4027845611ac23d843509061c546978eb30036009c01e804d009502560878936809b08ac00d80b1009a11ec21a846b09061c546978eb3004e02541678299018a24dc05483450896248c2af80e39bc2085a062c2290e9611ac23d84830e2a34bc2f8844b05ee157c2e78ee917fa03bc0628f39003d025623d843508d6120c38a8d2f1d66009c38b8d3103fe0e7c054834512ae0654046c29d1801013623d843508d6120c38a8d2f1d66009c84f847b04fe09b201ec46b08f610d414b8482804f11ac24187170d26096c12482351102023445d401b845611ac01e801b078e0f2444884d10e2a1c5c69786931d66394447188d502e2009a00dc01b000a038c115803d0036013423d843508d611fc38a8d2f1d661c5c3498095050609ba04ac22b007a006c026847b086a11ac23f87190cfa1a7438d867f0d761a4431682d105420254089820d12760a646e6877f046609463128338841b044c23d843508fe1c6433e869d0e3619fc35d86910e2a34bc3ce843500a617c422589130aca15843108cd7053a17642e984fd193612dc49f8c9906de0d843768fbf1765025623d843508fe1c54697909f128d0136235804d08f610d4235847f0e2a34bc848844a809b11ec21a847f0e2a34bc75987170d26094403384d9004e044c45f8299041a04a407385e50691009e84f88c8803700f41158027078e0f24485801b1121009e115847b086a11ac23f87151a5e3acc38b803d05a201341448027012a0a5c4b2409588f611ac23f87151a5e3acc38b832712c614ec04a428988d6094413783271542044c51c426f92c6044c49e425191c6044c460404d845600f4026826e812b34c423d846b0c7a0a8c8488656809b013423d843508d611fc38a8d2f05a219ac15090ad012a0ab484289228467014c489404d88f610d4235847f0e2e0b4402681710512224444984031109013623d843508d611fc38a8d2f0e2e019c698823300ae0132033c8910226220a01ecd8d007a08ac21a83c908f611ac24187150e2e34bc82e82330602094201ecd8d04560014033905d00790ab60e38ec308960a8c2af82f5043214bc18c403d88f610d4235847f0e2a34bc15687151a5e11ac14b803c855b3acc84f88c080cf0b44002826f038e15ac033854d068e0cac0c38d5a80cf05c40e382d11ace01ec18c81ed001a09d415f8d7d034a09ec0208e2700ce0b9c07985ad071d0a8623d843508d611fc14bc7170d261c546978282851313646aa88d684df11ec115843508d611fc38b8d310e2a34bc144826f06aa427c3d7426f88f610d423f87170e2a34bc13787190d3a34c416882e50be2427c3d7894904520bdc2e78ee90802039c82b8912851707c40f782b90392054c1e68292851311ec21a846b08fe1c5c38a8d2f04de1a4c141c20d055109be69882d1009a0a64119803904a3427c4414233a13e232a026d09f009908ae23d846b000a048405983c9092a037438b80b10b8e1a4c614822b07ae08cc08982510192133c1b7828284a327747c18942846725f47968a128457048424a87170d2603741e480b3045611ec3078c310cde3cb4338422b82420f240598c2901ba006416990ad045641dc5d0422b896201cc7c1891c841b0a8c76141d593c23bec52941b182a21dec1ae8264830b13fc64c8c9b09523272072c5cf0021022e07f85f50da9012e4b28675125500f679a893d213e257a00dc18509a1002621c85f10f05001600d803d0116001407281b107a6012c004419f887e13fc0398cd7033e09bc08d41b1809623ea072c04b158d001600d808b007a06c411583d308f60014072846f125e30ec38a871b1a5e0754755891b04a22572072c22b07a611ec0028cd901c906c601e801b087e11ec327888b219a06c47ce909911f2233c316820c845711ec00281e4844f23dc6888a0a83cb25d447b83871415063607385e50695022e04583bf0036)) (q (ReplayFast.packedGroup 6 0xd4404a852b014e0fa4615408d853208a413585eb059e2ff428f80f5051a106c6a28c868117164c29d861f012a173c3718612810b0f240ea8259126a14b450f407198e604c202fc48f016234c434983c908d6017c04a8675049d019e002849b003100e603681ba804303fc06c401b8002126c0008d8700023844235800901ba10d41e4847909021c5c69886930e2a1b3c00d8067004201c401c82a3054a3ac449e40218552184c29682a3054a039c75880631471006e0008e1108d6002406e8435079211e424087190cfa1a7438b86930e2a1b3c0028021003600e480c80850116259402e801105b63ac449185cf043e10ca045c46b01ba10d41e4847909021c6c33f87171a621c54367853b07fa18dc2ce82a3054a173c2af866102e63f9c2a9805d1d6213ac48b408592c603fc013811b085201b414f8eea80730b443178dcd0016072c2f385df0769006e708846b01ba10d41e4847909021c5c69887150d9e00e400d808512ae259407f85f501b1021623c875307fa252c15186b0803711ac06e8435079211e4240871b0cfe1b7c34887171a6202144ab805d0292048c0ca896d053a326400d8c9a810b14cc16881d30c5e14ec3a986370b3a16843d185d50ba2157c2b384f709fa13fc22c8661129a2454355829d0266326464d8c9f18de0dbc04881e30db606ea010c0011c2211ac00480dd086a0f2423c84810e361a4438b8d310d261c543678005014e0aa4309852d05460a94073808500c640640458f81065a02dc039813100423ac4046402185a20a7c0a8802081173ac4550406385a2018a042c46b01ba10d41e4847909021c5c34982a9054a0a8c30980e901d605ac29680a70e361a4438a86cf0116208402e8eb1134e297414e808480c7020c14c8e6280170b4404182991c590026031800b0002302c0008009086a11e4708846b09061c5c698869303ce0f1c124888102fe22ea02fc1791ca208447b540399a621a4c0458f2112a9002e01c800b00c5008677681b4801700046c38001181600140008e1108d6048421a847909061c6433e869d0e2e34c438a86cf05aa02ec07f800b01c2197405e85eb04ee02e408d400b824202ec07f901905aa002c14f81510042377c0db805f1c1a154c3cf81730cc1002e05e81190236039c03682e51f82383400540bd914e2294342887e8177221c472868511c502e60cc8cd6811b245c4d986851361022e540870d1311020e0a8862f05aa37340e48229208605740ad8351079a19843778130807300040318009007219943ef836680730a6416a80010c5e08a4235843508f2120c38b8edf1b9a1dfc69880050072224c44883c70a76061431b86c310fd00e6235843508f2120c38b82d5000a00e448583c7030a229c0a8840100f3179c3be407192920ff44a3406783720f1c0c0406380020014090849b08d611e421a84830e2e34c43498063110a235c3428e1111a9018e386802f1125017638c867d0e3619fc27f8d4f20ca335a025c1cd1b990026002812080030024000401b86ae0d84254836f192e325464e8bb300360c4a013c0ff1f590006002804b004e02c40d983c908d6018c02e823700ce262c4c087c7127211e421a88db0a7e0d1419683eb0e2a1c5c38d807100de1c1c35f86dd0cfe076c1ce839b09f616840a68383070a134c3558db908b2000418985ef01f2106a033c3c903c2285c51084d10fba1c5438b8a230d9e1a4c2f282a90c260a8c15280e71d620d2c109405d879201744c0843501060d14046807880c706cc1e48063059e019c4c0893908f210d433a8345131a249433480e080cf0dac382810c80c70f2402e898112b210d40178345131a01e41698669215a259c30785f518610176235836b02ed009e033846b0096037421a83c908f2120438c869d0e361a4438b86930e2a1b3c168805d004e020c03180b912ce249404580f681730b44154861305460a940738eb1136a038414f87a68117038414f80e70f4d018e039811b01fe018c4b3408388d610d41e4847909021c6433e869d0e361aec34887170d261c5438386cf0106022c4ac8967044203fc2fa82771d62432420d82db0e99022e154816b05460a947588a5e804f0174033846b0096037421a83c908f2120438c867d0d3a1c5c34982d1000a009c14c8229011602e407082510efe13ca05cc925031a184a045c07320ae039c08d834b01ea173c58a8502804f11ac06e8435079211e424087190cfa1a7438d86bb0d22020c03c829d19363264222835706c20dbc2548c97192a2ecc0138c9c810b0f247c080db1936326405d80b9088a0d5c1b084a90a86325c64a8c9d0dee1c7a041c07300c6262c0d0895880c7029c06d405d80ce11ac02580dd086a0f2423c84810e3219f434e871b0d761c5c34987150d9e0b44335806306720214041805d1316067c4b34085853208a40b4807305d5019e6c6846b0096037421a83c908f2120438c869d0e2e1a4c38a86cf000a018c033860f0106259c07f85f501ee039c0428fad00b9021616880e1053e33942d9873281070aa429682a3054a3ac45514067809603742358435079211e424087170d26018c69882d1000a0a64114864102d21d040a884010a5e097c2e780e70c6e184c4c6406380c62634017895880c714b41ac404b88d6001444a812109a21c5c3498d311f0622f4025890d0d0a) (ReplayFast.packedGroup 6 0x40a446d87171a6234e42e78f6b096614bc34984bd01d2039c7b8802b013e03fc38c867d0d3a1c54367843508f2046c02d81f3018607942fa85d119ae3cbc050806f0a6209dc26b87f30ced016e21a902911b61c6434e80ff02361c5c6988d391ed612cc34984bd01d23dc4015867d0e2a1b3c02d8027014201bc21487d30a8614c42fa85d119ae122c26b827680b723dc45085f506510166708801680af40a446d87190d3a1c5c6988693086a11e4547895d11ba3cbc7b884bd1ed634e44f9809f01ce14bc2e781f3135601cc02b8393016e04c407a8fac80af0f4c7088a8c805f0144000803d000a006481488db0e2e1a4c056902911b61c6433e869d0e2e34c434987150e0e1b3c362843508f200bc7ce8a57102229bc07f8fad0bea03dc0088f6b1ee2432408d82770836335c07480eb0966174405080cb00de137c17e830300b21cb425b82db20b23b02029c6630c06197c32e85750bfe0d440b38144807b00f4028c49b002d00f681480170c5e0004002801911b61c5c698803d059e08a46e6805300ae25dc028892f0016018c82181c901e2179c1e683510a05015e2c882cf04520a643498ecb00be0b3c041800b00c6039c093809f00f1014e11482992052014c708897480a70b3c3498ecb158a004c02f403d802e40a400280010032236c38b8d310d2600bc7288a6f1ee23dac04f852f007a29b410882d1119e0f4c02e89a1053a0a2c0f885170bfe181439f403d8d2600f44f38fb1119d00f6333865d1f2615bc1a880130a2e0a74142815f119e2684098903b2109005e000801712f200140008017157a00f454880ff086a11e423784d10e2e1c64349869d0cfa394453888fb1f5a3cbc4e48a0f009b0a7c07281b0807b000400b8979002e0004002804d007a0b4c3168abd08de134438b86931ca2016c538403d800a000400b8abd009a2b2423688db0e2e1a4c6988979098e12f472885cf01ce0d2c5384017800a00040268053002e10d423d805700d21124237803d12b901a600088db0e2a1c5c69786931d660cec4ae8a331d86112c151855f025635fc0334057951a07a44ba4017951208ec00b405380e2015c0268001010a10d423d8053089211bc866808712820f4c2f884870e2a1c1c61e841880a7000404282d30c5a014c02dc2990452373443985e50a4a09840488d9080a7236c38a8d2f06761c6433e869d0e3619fc35d86910e2e1a4c21a847b00d202b422583d30abe014c0648d7d00b63cbc793891a810b25d423784d10e2e1a4c7288a6d12ea134438a8d2f08f607940b8909f148101c6002804d00022ae44b8823b08f610fc7ce848314d21c54697833b147a05c40908f2f140d015e81480050002013400c88db0e2a34bc75987171a621a4c02b895d151e2a347b886ff1ed60cec04f89f30a5e359c519405780020134002801911b61c5c34987151a5e015c4bb8ac51ca2017c19d8a6f02e2290a02bc00111b61c5c69887151a5e015c19d805111b61c5c03882cf053208a40d780651d962502038c8db0e2e1a4c38a8d2f086a11ec02d802f1f3a0ab451340578d2625d41138e5105a2015c536403d9d6603fc01e404d800200140268469088e11bc11d902912f210d416987051b1a19a4324894f125e173c2f88bcd0586257431090ad0e861d1448d8d2f0d96050412e406791ba02944f9405f941a344447c404d8002019c0268705009a236c38a8d2f086a0b3c02f897912ee3acc2f8909f05ee25744a085cf04520a641a582610e962ff407781ab039a007a02fc8db0e3219f434e87171a621a4c38a86cf1a5e10d402f8ac9097a34e407385cf06962a4407f85f5023609dc311806d02da066427b817520e9017e69886931d663b0c84f82a3025204ac073809f00be2a3c52181710cb623e202fc2f51a7214bc2e7834b146639e44f98fb111b9013603888db0e2e1a4c026805e80e3236c38a87171a5e1a4c698802f1ca229c4537909f059a01c2017c977005e253a038ce51025629bc513809f1ed614bc6b3805b1f6202b2033c001000a2af4002800112e211ec21f8f351f3a120c5448a690e2e08a414c82cf1d961c1455d405f92f23944538403181da3b8200dc65f0ade3c2432e862f0b86172418d82bf03a23f2c038401385a23b7a004c2d308ee3c6c324854b0a8a176c018813a8003000424d846b0002002400d8067086a0f2423c84810e2e3844002805f059e004c0648d791f3238d41728d851d8a0ae46ce900a802700240008e110036019c23c846b086a0f2424087171a6202c4247808b00be1c6434e871b0cfe1a4c38a86cf010a004c2af8095014e0aa429682a705460a940468eb1180604441d383d701ea0c947d68997053e35146084095860a0252046c7170d261c5436282a90a5a0a8c10189e281170f24796810e80270024000801b1c22019c23c846b086a0f2424087170d2634c4042805f091e02c438d86df000a022c192807509fa0d3c1eb844505f6004a045c6610bd6384423c846b086a0f2424087170d2634c404287190cfa1a7438d867f0e2a1c1c367808b013a03fc01380110832106c66b827707b2135425781350e9a3744299818a811719842f58e1108f211ac21a83c909021c5c3498d31010a1c6433e871b0cfe1c543838299011a14ec0458095014e305a046c62f059e37343308e111db602342e785e70c6e)))) (q (q (q (ReplayFast.packedGroup 6 0x1c416282a90d461a742398e111b1a07f4040c13d05ba03b42aa85f3029a063c25340718466363433482d3004e00340d080b1015201c485681811d0a0cca038c027034202a416180b11c22067c314866905a6084c11082dd00e205a41738f99019238bc2bf8497043203d40cc816d1b5206fc1e282710b6e1b4429786dd0cda115c227839c80e30b7411082c30c5219a40e08af51d25009e01381750316003402bcfd103b1009e01386690476199409a82d3001a07640c581df044e015c1268cd91f1e042c172824b07620e942bc856919c60f0c08d405788e618a416282dd00ae00e4125405784420b74239862901da0b1408f8453177e1a7c35e86c90ec604b4038823d0cda027c0e5813f0c55009e00681d9031603b416282d30482089c2398d8d08ee072c32480ab0b9e04b435186cd035a3c4c12690ad02f1003602b8027001a02545e186650126089c11d818b03960b041254057808e00340c5817500a3072c01bc077044d009e7088094801b0254708800d0182009c1ad819707c1003604a80471b0e092c02b824d02620424081901905aa18bc0138343001a014415f81790102096c3af80df048e12fc5d54027808e02546c3824b00ae093480c82d502b6009c0f781ed007e00dc7e2800d00a205e432e86f31755009e04a852f004e19942a8875e804f011c0c5817504a62ea4073809f004d02f63148627027902560238289012a0934006878f031205e4125816f19160a24006878f04960254126817902de06241728c7c80a300340bc82e5202100360c582cf053e05441738051013e09d400681710a5e2ea40ba862d017a19141ed8da082e305440f68f8719860d0a028c0510c4a05d204ac2cf053205c47c7810b045239fc0fd80c7208618043048e61012a04e2144c22703160b3c0e58f830d521d74144829919b23e3c0858e7f03f6092c0638e61058208ec85686691df603ea144c1cb03163e0c354875d1df605d4144824b05821c1411d4289826a093416e818b1f061a7c36782c9023e18a482f82af051208ec1288fec851314fc04341eb8302029c0bf402785aa07bc01381ea8073047c11080391ca10a1621c828380be111c00b427f85923c140ee427781da42c411e42739fa2011c062426f891204da136c43910c909a611381cb0a7e08ea12fc2bb0046097a12ec24d03b22f3409a40598bae016211ec22101da08f212dc24d02f240441254253808e03ec129818a84b30acc84340b98c5a0b5c6e6822910e6179407880b90a4a2ff413385ed0aad000600082f884af0004134425180020af2012c00100490906000824081270004049424f800221a2126c00111c1092e00088c6849300044ef42438002293a11dc001120908de0008ad6846b0004560423380022612115c001108d089e00088f4843b000451b421380022582108c00114b508360008a8a83ff000454341fd80022a720fcc001153d07d60008a1083e700044bd41e980022b2a0f3c001159907960008ace83c300044f541db800229aa0ecc00111a5075e0008a7283ab000453d41d1800229f20e7c00114fd072e00088b68373000450d41b7800228220d9c001134906c6000899e835f00044ca41a98002274a0d0c0011265067e0008986833300044b54195800225ca0c6c00112a5062e000888e830b00044ea41818002247a0bfc001138505f600089d082f300044514177800226e20bac001120d05ce0008a3e82d300044a24167800229320b0c001157d057e000898282b3000454d414d80022aca0a4c00115b105160008ac2827b000456d413580022422099c00114a104ae0008a1c82530004558412780022ad2091c001154d046e00088ea822700045314111800228ea087c001140101ae2a6806a81a711cc05380d2821b00044a28961130e261437e895281f7000429140478002011a072c00107dd038e43287430e8a34bc3658ef70ca9038666c812081bb0a74830406b838e15ac19581c70ad6356c0c3806b068e07b200ec141003a075c29782af04863202004c3d50011036631481f881a31a3c33c403d859200f205cc5e70171032e1698c56818b000451540c385b609ca05ec2d90de1019e053806681770b2412683a0817303c40b08fc4815b179c12581ce813b14242878138813736a42de4097859e0a7c76f409582b240aa046c10107c1015e7c780fb082a181c08586e705361d22003c0070ab1014e09c81f51895006e331805305ae197c02b85750035022e16b81d8810f0b2404d408588e6129a02fc0ed0232017c00b40838be601e612b8ca480e30b2478b406989fe192a02cc43900b1017e002869880bb0b94622405b886e0bb202cc5f11d6e427a02bc663094a04f2028c1511a9a1dec10e802c809b071c168862d0cd2153c0d4831b05ce0c6406f82751ac609ec2b1403d81563a9c7c14039a0be1a7a018cf8f0216025a017c2d90aa21304326402b992a32641c88c008053029c7c0848902d5009e3be82b90051006e32e801b0c21005e0188e50800b1124341400180a2001400c8435005e00f400b80012052236c38b87190d261a7433e8057005623e44bb802700be01344e3402b800a00640008017007a00bc02b80ff2052236c38c867d0d3a1c5436784350056222c01385f519ae246c13b811b09ee0a7c0b680388057000400b803d005e001400c805700b2) (ReplayFast.packedGroup 6 0x4ac0c881f4807b000c03081db08ee3c6c297803d010d0186164801705a60884838404f85a6093411381d90316088407682c508e641bc44f400380de01e400181590292013c5e6800d03d1013e03081d4800708ec006815f00ee011c0ea80ed000605f4042804f011f011c2ac8c44810b023c001815f03d201dc0428075025201b40be804703aa03b40978c450126011401f84b5019a0db421c8278810b000c0be815f009f011c04981e9009e02143b1404f809e19940a4847d213e085c0b3408f811e07a2042c6930109023e0af804703aa03b4104808583aa05ac0b04083879a115400f400382be011c0ea80ed00e601dc02381930106000c5d9874f1889020e0c98077010603cc6df8bb28107064c03b8fd717490206172809280f31994027c061009d01de172806f812608ea030c0470475013e0ea82371fa2057a024cf611ab500e62d4866a805f33242ca8cca804f04f43338236803b07440f0818d00ee076a00bc017044e02ac0c54017815202940ca400d804e003400b801d1f1e042c05b802f0af20b347e8825703b601d415480a7078a0672017c195003a042c0178579033100be00b8027003a3e3c05b8cd902d20f1424981a100ea11c4006818d0216175c37284410eae1d6434e867d0d221554764862101aa039c0c085eb013e041414e815304b20a4a00ec039032a005c013801d005e05a47cc905d1c5e03d40d081991df635040a3402f803a384401c80170e4e18d400681f70219007601c8195003a00bc11080170c6a009c049815f0a761d4c1e587510eb21b3c33f8049033e013c0b482db060a0f442af81990cc23f342bc404f9b0e0b9401880b1091e3052024c15f0ea61d6433f875101260884163862705ba01240b4905f05ca2ca2024c3cb0ad20c1201cc01d005e357400b402f802e00747e88212803b00340c68027002e0b3400e80c503b60aa401786a904ae1d74717868503a900be15480a704dd00760068027002e08440c682cd07ba076c15480a70d3e1a9435486cf0d221b043ae8137029e095c0f083170af2110c168842701ea040c08485eb0daa06cc7b587dd0a5e075403d83d50a221c240274017803a005c0ca401d802e009c00e8235005e3634049402f8cd200bc33481610cca0514314800d03b60b1431680ed05a2047c10682210be60b7401c81731f3203240e38d7d20be03d413e86990102046201cc1f700c1007600b8027003a02940db401d802e06dc013801d0b2242fc049401d8592047c00b800d02c208d40ed80ed024a1a7c35286a30d821b347a281450c5219a4169801d02fe42b4106822105ba1b6482f81c102e5005e0138017006202c401c90bd012500c605380a90341005e0138039006201240378017016e032401380930cca021403c80f505ca020c0b480ed02d61a8c34e85790aaa0442041c085011e020c0af408f8442023a042c2130052056203cc079026605a416e85f3010901e61108079011f0b140b580a70d3e1a940d186911f02052203cc2db02be067c5df85f31bc634ea00bc0270072024c018804900de023c04a816b08e61a94351867f0d9a1994172813101ea005c04c815903f208741e585690b3e186c03c4099835a186425382db05ba04ca04ac0270126084c0b4815f0cca0b94041c19f0ad2020a047c2d90c5a00347cc8d87038e35f43918dc301ea09f42af821f02da020400b819f04260b742f9909704e1005e2398016810310c415b406f812607f41198237058a03b40b580a704ee1a94351813f0d221a74037813105ca03d408b806d00e606a40da800109e24062037c0b71f0101260188039004e3e3c05b802f046600a411b402f804e024c3168f8f018e0b94171810b19b2012430086090a7201bc15f828f0f5a39840aa81ef047e12d423b802e80df0ae411781ed03e201041ad40499f1e031c0858cd9052a0a4c15c822f0462012473e8e168093060c29c80488063009c01c8093001a06340e881d5014e0f2c0378cd91f1e263c17280c5016e073c16f856901ae1a3469786c50ca617ac018406f804e003404982110cca073c16e85f300de3e640648d7d0e4603d42af821f1bca194a037c211039e17cc0ea8093018a01862b488188073003401c81d11b1a00340c6802703c20b2403082111f1e02dc33482d301a642b403981b280c30b4c0068f45039e0b740c681e11f061a7c36782c90c5218b408f803d0db2087c15f80610be63fb201ec1bf0382360c0624039804e01c416282a908e61a8c34e8095007a00e40fe8e11010100e601380b1058a0aa435286910d3e11cc053811f1e8a01bc09b8039011e0f54601408f8222049c08781ff0382036201cc2c51c5e2bdc09381ff05ba00e2037c3bf00de3e64065857f092e19a404d406f804e0b1415486a30d3a03b403780b7019e04c407a811680df18b401380b1014e00341698bf517e204bc1ee847700c231ac1d7403d804e02540388473014e03b41628cd91f1e3ee405b803d0cd20b4c85680d1078a0efc154869f0d8a11cc05380d300e606c40c281af02ee0b7c0e0820704fe0c5c2af852f1de635d201ec2c505521a7c36286a508e6029c076824f048602f409e81b905be070413f8df701a61c7404c803d040214d426d806f071a0894111808f028502560138071058a0aa4351869d01da02540858d8d0aaa15e40a64095804e)) (q (ReplayFast.packedGroup 6 0xc6472e8275008209ec0798ba4800b011c002801d004641740624023808e007401b82df1c22073a00ec01d000a00dc023809300460b7c0e7866500be0742011c047018a071c5958022803b001401b804704220b7416d81cf1b0e0312002c04703c2029401b82a30556007400180931f5e07441698665039e0b7c00a80c5001a03247cc8287089a075c07a820f08fa10e42f884770276193429781dd0176001435e401d9c22073c16e82df0422031424b8f990502032c00e4037808e00dc0e882d300c61644334803d03b642b423981b300e600340eb84391b1a07841648d110d46034c34e858280c7011c01b81d10126199400a81cf001a075c23e8ec3087217c43b187650d2635ac03180c501923e6414380f50e4610640f084491a21018e02380930cca073c00681d71d861d9c33f86c70d221d8c3498015000615a40ed83cb014e0aa46a7859f01b60a9c0d984f700da080c14e8734806f011c03181cf001a075c01b814b0d3d00de1668047006d018e708805f808e000c3ee81da801f003c207405b8bae063202bc47d0be210e47864051828206a2027c4390be211f407140258036013c012819902263f440cc811301da16440a6803d05a642b408d812302ee022405380731742082c5d3404f804a0664334814d1fa2095a012c11b0332095c0128fd1029900960498665002a009414e800d088a2abc64d402582ee0224012851b00e602045e7404b8a520d02024ce99193d00ee125827302d100b60e98d808047024c00181b3018a13fc27782d1201a396425f80488037011c005401580160054109800d008e08447e8803d0b22024c30780e5004500560058015005a006c00681e501ca03fc142402d808e073c016803d001a011c16682dd03ae3b0c3b18693006f0aa40ed402d8be61644049800d0c1e008e1728ca48037002c00a800d179a3f4400bc0b3007a16440494015808e0634009c00d033e2f340f9400b8316002c00981d9002a005c0e582d105ce19a402f40178316004c02b81d3002a002c0ba8669002e02c460e401580260764005859103160b941708fd102ea00f414e81791b1a27dc0e540138016004c00a90551f26199c04b824b0ade006c80c81791fa6093200dc2cf04520a6474e8114802b004c1678015003608a414c834b1cc61d2c74e820f04be012c04685df003e04e40ab803b030e05e47e084e31b49006e0c5800b0b2200f409a8067049a3ab43b18d311ed614bc16684750c76173c00a801300363af4037401b804601a40374015826a092c00d87650da6005414c829f049a05e40b7907d009d0056125813500361d9436987631a621a4c3b582df0c520b3c0c5811f002a11d416684bd1d9618ec07580e9043e08a42ea85d10dc2093412881c3038a030a00ac02d0015004e167801500260b9a016c70502e9004e00a8013026a019c07382cf0016062c3348175097a1c4407880ef0d3e173c6978ead049a08a413081ab0036092c0e6874b003d006e84f804e802b004c09a806701ce002c2c8818b05320934128803d05ba3302009c00b20aa199c04b865d02f2004c12a8e3d175e03c47eb40138016062c00981cb003600dc0ba400b802a126c02d818b002a000c0ba800b01ce018c028802d00ee197c1728065091d01de03b82e5053e05e472c8f14805b01440c5801500b605d400580e700c60b3c317802d0b1201dc17280791d7a09a466940798bbe02b203bc2cf05ce09942f38076805b197c172802d1b0901460c5801500b605d400580e700c618bc034805080ef196480b839680d334fc123806480c7000c125805100c6093480c806902a205740bc90b309fe05bc642406980c60934167800d024210e42fa8f0f0b9e09941338fc505ca066c116865d1fce0c32005c17500b6062c00a800304a612f4388853d0d46173c0e5869d0016093407b804e80b7062c0ec805b00bf3f440ba405b802a19941204015802a092c0c58077049a01e40ec813500ce016c09a85f101c1016e0068121008b10e47cc80f500bd00560c58077049a01e40ec80ed058a04d403386290006047c0fb82df0ad239a43b187651a6219f435081750c5a0b4c23b8085001a04842f8826d00b601a432585cf023605e427b864d053a021c00a804500fe06f200ac0f30ab208bc3578293037e149477e866d002a08e40488c78810f313c1ff8c50810b062c03b824d048201e609a8067000608a4167829900f239a43b186bf010a3b2c0ba408585320b3c114862d10e602d42f2868104c206fc0f181cb0592022a03cc08d05320b3c114824b0e960d5435a866b009602e400f4077809e04d403382dd0be619543b2867d0da609ac00184110c1e104409a82dd0be609ac12e8eb120fa004407f82cf00d2192c10f816d0b9e05e427b829f0376318c61a826280e3003400c406f83963bec113406788fa013a018c031002e06da01ec003007a199c334813d03fa03ec0e88bcd00cd00f6001803d03fa3e2407d81d102ea04f411982c501da0184092869f0d9e0644033c00d03cd01860538234807b000c382803c809f0034090403d8006363401e81a1042600f40c68017007a000c02781bf0382360c0b4404fa0d20b0c0ee81950d7a1b3c7088071033e06440f9403d8006013c01e806701623844006860f01ca303201ec003009e00f40f081b702d61a7c3678e11001a) (ReplayFast.packedGroup 5 0x16e40178002802703b400240118016004401580130006415400a40138022011c0c685910066005c11980130bae361c2c881a105ca00b2009c18d0056004c10940178056005a008c02b002200f411985910066005e3328014802305a4023818d0056084c2eb80170bea008436b8010802f003400b402b8016011c0c6805700920604029802b046600340f9819f0002016482e8168805701240c0800b008e014c0ca8073001a07cc21c802b1b1a0b940194053801600c4058805280572ecc64d8e5d01120dbc1b4802a80af01240c0800b008e06347088003006613fc3328233058e34cc0ca4049801a07cc14e804902d203247cc817b0ec23a5c08381011d8a086c2f581cd003e067c2af863f08fa13dc321865080930a7402d80570cca38441198003003606340ca85d70a760124651405b853a329a02bc19f001a07cc23e800b00ae000c2b48e690eca1d9c33e867f00b608cc169826d0b9e11dc0ca864d0796430202dc00b0c6a000202bc2df001a07cc33482330036016c02b4053801601340398b9b1b7e3d047368bf50666014a02fc1cf0bae04f200bc00b034e005a029c0ed03410136002818c808700340fa40098cd2002201cc659007101060598f1b003100ce049800a804b01d4012402f9bd600bc6f585970b32333a013c00501da00c405880410066009c5fb4041800a0b140768031024a1aa43ae86a30d9a02c478986a1006b00d40dc40278066009a01dc6692159009e01880b118320fec01a8027182500ce0588031000a03b414e81af02fe00cc01a81a8806f001401a85d7035100d63348c0e804700ec121401d85a200140768023113e1a8c34e801d0a5e151c2a7854d008200d42b583470aaa0094021811d20ae01b401b829d00a5010e218843900320c747464041803a153c00280ed0046227c351869d01ea042c00c803f88720fda01ac01d03c6153c297800505a200d4036807500e6009401b90ad0a2212d201bc17f006e364c0d44035803a153c00280ed0046227c351869d023a009e21c8070803b00140768023113e1a8c34e801d023a10e40068d8d0031008e234847508e60dfc11a401d806a01d4012851100da0a740dd818305a242b425a81530cd219ec00e8591000a03b404782d1000a3f4411a8027048611cc0b580230d3e1eb4697909f016500d603a807305a2074c00282c501da05fc239816b0d461b3401181c9006e091409f81ef015e010c01f8035188d00de2eb8d8d0351008e03d8e4503d90076168800501da011c0e3804d165615ac011807b03da007415f813f00e6087c62f84750351008e0e3854d00d602fc10a401d838e0b446b3807b03da))) (q (q (ReplayFast.packedGroup 4 0x49434f86a31a5e1a7401e803e804300a400d802b001600d400082d308ee19342e7804d00260b14006804100763c0c72d804f004100d6015800b003a006c005804d008600ac0138031016200dc1998fd10069010e005855d02c600c40098bf48053006c015800b0052010c0b2804500920b4c23b86690c92173c01340499cb601347e8805103710116014800b0086006c0158045014a06bc0398081002639d2022d0bf0065010e014803b803600ac0058013003a00cc01d90bd0416017201dc00b0026006c0f58073010239d2014c52f003600ac0058193053a01341628029014e0284051803b05a20074173800304560514015826b001a02cc21c847d0be20a0c02280f501fa03e4016817302620c0c3b38569016e1adc363867f040a01542cd403b801600ac00d804d058a00c4014c049003600ac005804d0026049434f86a30d5234bc34e875d00521a840dc82d3007600fe095801b001601340158043000600fc846847d01ea085c12440298056002c14e8013024a1a8c34e869f1a5e006c02682d1003a0b9c0148f8f01663f6401f40298036002c026802b016e0324001800b005200b400680b2809300ac005801300360a7401ec0a503a6104a017c1a90016004c0398e74805b05cc8468144804304ac0c28141039d004e0098010802f) (ReplayFast.packedGroup 3 0x144400b855f0012008c02f801908fa0a42007c00b002611140128aaf17f2003c5cf4003800200ac00e800a80030084014803500020c640d240018042002c000801b009a00d4006802b058a11dc01482d30c9a17842ed85cf00260a7400183ff0516012c04f84a303da049410f813f1d5d000e01080330d6a002c000801b006a11dc01482d30c9a176c14e800307ae41ec09d809d030606ec863863f00fa020c06081c904f9000e01980210006002c000801b009a00d400680b300560b14009847700520b4c326829d002e375c145809f0416049434f8d2f005a0f2c62440358056006c005804d058a004c010829d0062)) (q (ReplayFast.packedGroup 2 0x6c24d801300060a740028061102d0016005802b1fa20012001c0010056126c01982e50016006c0028fd1005d0006010829d0002000c3b080c902f62cac0658f2701ba38940e68107020242b400f80390c7d000e0018001004200a400d802b0016009c01880b1009a004c00682c5024a1a7c697800f07aa) (ReplayFast.packedGroup 1 0xb000238440014001808e013400980110066003405982e50002000c3328c45000e316407f8fd103f9000e00a800180023844000800b0056))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28417 : (runProg 6 (evenMask 217) (s28417,get4 s28417 0) p28417).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H3_R1_H3_R1_H1_R1.H3 := by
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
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
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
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
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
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
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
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
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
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
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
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
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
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
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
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
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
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
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3938 := (m.poolC true [37] [16, 32] 0 1 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4133 := (m.poolC true [13, 22] [16] 0 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4137 := (m.poolC true [13, 25] [16] 0 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4185 := (m.poolC true [13, 62] [16] 0 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4279 := (m.poolC true [19, 37] [32] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4433 := (m.poolC true [25, 37] [16] 0 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4461 := (m.poolC true [25, 61] [16] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4480 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4601 := (m.poolC true [37, 47] [16] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4689 := (m.poolC true [42, 62] [16] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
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
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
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
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6053 := (m.poolC false [5, 23] [12] 0 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6187 := (m.poolC false [9, 23] [60] 0 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6403 := (m.poolC false [18, 23] [60] 0 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 27] [12] 0 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6489 := (m.poolC false [23, 63] [12] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 39] [12] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  intro h12 h24 h28 h60 h64 h72 h76 h79 h80 h88 h96 h102 h103 h106 h124
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u78 := (R u96 (R u80 (R u79 Z806 79) 80) 96)
  have u112 := (R u96 (R u80 (R u79 Z813 79) 80) 96)
  have u29 := Z1466
  have u93 := Z1467
  have u95 := (R u96 (R u93 (R u79 Z1582 79) 93) 96)
  have u39 := (R u103 Z1977 103)
  have u42 := (R u106 Z2136 106)
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u109 (R u103 (R u79 Z2423 79) 103) 109)
  have u49 := Z2488
  have u113 := Z2489
  have u77 := (R u109 (R u93 (R u79 Z660 79) 93) 109)
  have good : Claims4 f s28417 := ⟨⟨⟨⟨⟨⟨(R u1 Z18 1),Z4356,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1169 u24 24),(R Z5468 u112 112),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨(R u106 Z2181 106),(R (R (R Z6971 u24 24) u28 28) u88 88),(R u106 Z2181 106),(R u106 Z2181 106)⟩,Z3041⟩,⟨⟨(R (R Z188 u72 72) u76 76),(R (R Z4753 u72 72) u78 78),(R (R Z188 u72 72) u76 76),(R (R Z188 u72 72) u76 76)⟩,⟨Z1394,Z5648,Z1394,Z1394⟩,⟨(R Z2457 u16 16),(R (R Z7570 u24 24) u88 88),(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3337⟩,⟨⟨(R u79 Z550 79),(R Z4892 u72 72),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1735,Z6148,Z1735,Z1735⟩,⟨(R u60 Z2648 60),Z7746,(R u60 Z2648 60),(R u60 Z2648 60)⟩,Z3675⟩,⟨⟨Z970,(R Z5182 u78 78),Z970,Z970⟩,⟨Z1871,Z6632,Z1871,Z1871⟩,(R u103 Z2827 103),(R Z4028 u72 72)⟩⟩,⟨⟨⟨Z35,Z4461,Z35,Z35⟩,⟨(R u29 Z1255 29),Z5505,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2225,(R Z7000 u64 64),Z2225,Z2225⟩,(R (R u60 (R Z3075 u28 28) 60) u64 64)⟩,⟨⟨Z249,(R (R Z4790 u72 72) u102 102),Z249,Z249⟩,⟨(R (R Z1463 u76 76) u124 124),Z5703,(R (R Z1463 u76 76) u124 124),(R (R Z1463 u76 76) u124 124)⟩,⟨(R u113 Z2516 113),(R (R (R Z7639 u24 24) u28 28) u88 88),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3452⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R Z5084 u78 78),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u103 Z1809 103),Z6436,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u113 Z2708 113),(R Z7816 u64 64),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3764⟩,⟨⟨(R (R Z1015 u24 24) u28 28),(R Z5343 u102 102),(R (R Z1015 u24 24) u28 28),(R (R Z1015 u24 24) u28 28)⟩,⟨(R u103 Z2004 103),(R Z6730 u64 64),(R u103 Z2004 103),(R u103 Z2004 103)⟩,(R (R Z2866 u24 24) u64 64),(R Z4136 u78 78)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4588,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1330 u28 28),(R Z5555 u102 102),(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨(R u60 (R u12 Z2262 12) 60),(R (R Z7176 u24 24) u88 88),(R u60 (R u12 Z2262 12) 60),(R u60 (R u12 Z2262 12) 60)⟩,Z3195⟩,⟨⟨(R u103 (R u79 Z341 79) 103),(R Z4814 u72 72),(R u103 (R u79 Z341 79) 103),(R u103 (R u79 Z341 79) 103)⟩,⟨Z1500,(R (R Z5809 u102 102) u112 112),Z1500,Z1500⟩,⟨(R u113 Z2550 113),(R (R Z7667 u24 24) u88 88),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3531⟩,⟨⟨Z894,(R (R Z5106 u78 78) u102 102),Z894,Z894⟩,⟨Z1832,(R (R (R Z6489 u24 24) u64 64) u88 88),Z1832,Z1832⟩,Z2754,Z3856⟩,⟨⟨(R u29 Z1044 29),(R Z5384 u102 102),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z2041,(R (R Z6826 u24 24) u88 88),Z2041,Z2041⟩,(R u49 Z2895 49),(R Z4176 u78 78)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4692,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1355,(R Z5608 u102 102),Z1355,Z1355⟩,⟨(R u109 Z2322 109),(R Z7345 u28 28),(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R (R Z3263 u95 95) u111 111)⟩,⟨⟨(R u65 Z440 65),(R (R Z4844 u72 72) u112 112),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u96 (R u80 Z1644 80) 96),Z5992,(R u96 (R u80 Z1644 80) 96),(R u96 (R u80 Z1644 80) 96)⟩,⟨(R u113 Z2602 113),(R Z7699 u28 28),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3596⟩,⟨⟨Z929,(R (R Z5133 u78 78) u112 112),Z929,Z929⟩,⟨Z1855,Z6564,Z1855,Z1855⟩,Z2789,Z3881⟩,⟨⟨Z1127,Z5427,Z1127,Z1127⟩,⟨(R u109 (R u106 Z2116 106) 109),Z6850,(R u109 (R u106 Z2116 106) 109),(R u109 (R u106 Z2116 106) 109)⟩,(R u106 Z2989 106),(R Z4296 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4372,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1173 u24 24),(R (R Z5476 u102 102) u112 112),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R u106 Z2185 106),(R (R Z6977 u24 24) u88 88),(R u106 Z2185 106),(R u106 Z2185 106)⟩,Z3045⟩,⟨⟨(R (R Z192 u72 72) u76 76),(R (R Z4758 u72 72) u78 78),(R (R Z192 u72 72) u76 76),(R (R Z192 u72 72) u76 76)⟩,⟨Z1401,(R Z5674 u102 102),Z1401,Z1401⟩,⟨(R (R Z2461 u16 16) u64 64),(R (R Z7575 u24 24) u88 88),(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,Z3366⟩,⟨⟨(R u79 Z556 79),(R (R Z4897 u72 72) u112 112),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u106 Z1753 106),Z6200,(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨Z2664,(R Z7753 u64 64),Z2664,Z2664⟩,Z3719⟩,⟨⟨Z983,(R Z5188 u78 78),Z983,Z983⟩,⟨(R u109 (R u103 Z1911 103) 109),Z6660,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,Z2831,(R Z4035 u72 72)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4480 u102 102),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u93 Z1281 93),Z5515,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R Z2237 u111 111),(R Z7015 u64 64),(R Z2237 u111 111),(R Z2237 u111 111)⟩,(R u45 (R u29 Z3121 29) 45)⟩,⟨⟨Z263,(R Z4798 u72 72),Z263,Z263⟩,⟨(R u29 Z1473 29),(R Z5757 u102 102),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u113 Z2521 113),(R (R Z7643 u24 24) u88 88),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3458⟩,⟨⟨(R Z694 u16 16),(R Z5089 u78 78),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1820,(R (R (R Z6449 u24 24) u28 28) u88 88),Z1820,Z1820⟩,(R u113 Z2720 113),Z3774⟩,⟨⟨Z1024,Z5351,Z1024,Z1024⟩,⟨(R u103 Z2010 103),(R (R Z6767 u24 24) u88 88),(R u103 Z2010 103),(R u103 Z2010 103)⟩,Z2871,(R Z4143 u78 78)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4603 u102 102) u112 112),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1336,Z5575,Z1336,Z1336⟩,⟨(R u45 Z2298 45),(R (R Z7230 u24 24) u88 88),(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3207⟩,⟨⟨(R u103 (R u79 Z346 79) 103),(R Z4822 u72 72),(R u103 (R u79 Z346 79) 103),(R u103 (R u79 Z346 79) 103)⟩,⟨(R u29 Z1508 29),(R Z5816 u102 102),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u113 Z2555 113),(R (R Z7673 u24 24) u88 88),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3563⟩,⟨⟨Z905,(R Z5113 u78 78),Z905,Z905⟩,⟨Z1837,(R Z6504 u28 28),Z1837,Z1837⟩,Z2769,Z3861⟩,⟨⟨(R u93 Z1076 93),(R Z5389 u102 102),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z2045,(R Z6830 u28 28),Z2045,Z2045⟩,(R u113 Z2934 113),(R Z4187 u78 78)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4701 u112 112),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1359,(R Z5619 u102 102),Z1359,Z1359⟩,⟨Z2329,(R Z7376 u64 64),Z2329,Z2329⟩,(R u96 Z3305 96)⟩,⟨⟨(R u12 Z460 12),(R (R Z4859 u72 72) u102 102),(R u12 Z460 12),(R u12 Z460 12)⟩,⟨Z1659,Z6008,Z1659,Z1659⟩,⟨(R u113 Z2612 113),(R Z7712 u28 28),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3633⟩,⟨⟨Z933,(R (R Z5148 u78 78) u102 102),Z933,Z933⟩,⟨Z1859,Z6576,Z1859,Z1859⟩,Z2796,Z3885⟩,⟨⟨Z1140,Z5437,Z1140,Z1140⟩,⟨(R u106 Z2165 106),(R Z6862 u64 64),(R u106 Z2165 106),(R u106 Z2165 106)⟩,(R Z2994 u124 124),Z4312⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4433 u102 102),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1190,(R Z5494 u112 112),Z1190,Z1190⟩,⟨Z2189,(R Z6983 u28 28),Z2189,Z2189⟩,(R Z3049 u124 124)⟩,⟨⟨(R u65 Z221 65),(R (R Z4764 u72 72) u78 78),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1408 u95 95),(R Z5679 u102 102),(R Z1408 u95 95),(R Z1408 u95 95)⟩,⟨(R u113 Z2508 113),(R Z7611 u64 64),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3395⟩,⟨⟨(R u12 Z569 12),(R Z5073 u78 78),(R u12 Z569 12),(R u12 Z569 12)⟩,⟨Z1765,Z6272,Z1765,Z1765⟩,⟨Z2673,Z7770,Z2673,Z2673⟩,Z3737⟩,⟨⟨Z988,(R Z5318 u102 102),Z988,Z988⟩,⟨Z1937,Z6680,Z1937,Z1937⟩,Z2840,(R Z4047 u72 72)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4508,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u93 Z1293 93),Z5522,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2242,(R Z7036 u64 64),Z2242,Z2242⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨(R (R (R Z297 u72 72) u78 78) u102 102),(R Z4803 u72 72),(R (R (R Z297 u72 72) u78 78) u102 102),(R (R (R Z297 u72 72) u78 78) u102 102)⟩,⟨(R u29 Z1483 29),(R Z5779 u112 112),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u49 Z2525 49),(R (R (R Z7651 u24 24) u64 64) u88 88),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3498⟩,⟨⟨(R (R (R u79 (R Z776 u77 77) 79) u95 95) u111 111),(R Z5096 u78 78),(R (R (R u79 (R Z776 u77 77) 79) u95 95) u111 111),(R (R (R u79 (R Z776 u77 77) 79) u95 95) u111 111)⟩,⟨Z1824,(R (R Z6460 u24 24) u88 88),Z1824,Z1824⟩,Z2736,Z3810⟩,⟨⟨Z1031,Z5359,Z1031,Z1031⟩,⟨(R u103 Z2019 103),(R Z6817 u64 64),(R u103 Z2019 103),(R u103 Z2019 103)⟩,Z2878,(R (R Z4155 u78 78) u102 102)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4615 u102 102),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1344,(R Z5580 u112 112),Z1344,Z1344⟩,⟨(R u45 Z2303 45),(R Z7246 u28 28),(R u45 Z2303 45),(R u45 Z2303 45)⟩,(R Z3232 u64 64)⟩,⟨⟨Z366,(R Z4832 u72 72),Z366,Z366⟩,⟨(R u96 (R u93 Z1528 93) 96),Z5858,(R u96 (R u93 Z1528 93) 96),(R u96 (R u93 Z1528 93) 96)⟩,⟨Z2575,(R (R Z7680 u24 24) u88 88),Z2575,Z2575⟩,Z3574⟩,⟨⟨Z920,(R Z5121 u78 78),Z920,Z920⟩,⟨Z1845,(R Z6524 u28 28),Z1845,Z1845⟩,Z2778,Z3873⟩,⟨⟨Z1091,(R Z5408 u112 112),Z1091,Z1091⟩,⟨Z2049,(R (R Z6838 u28 28) u64 64),Z2049,Z2049⟩,(R u60 Z2947 60),Z4276⟩⟩,⟨⟨⟨(R u12 Z152 12),(R Z4707 u112 112),(R u12 Z152 12),(R u12 Z152 12)⟩,⟨(R Z1381 u28 28),(R Z5624 u102 102),(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨(R u45 Z2337 45),(R (R Z7504 u24 24) u88 88),(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3319⟩,⟨⟨(R u106 Z505 106),(R Z4867 u72 72),(R u106 Z505 106),(R u106 Z505 106)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6036,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2616 113),(R (R Z7731 u28 28) u64 64),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3642⟩,⟨⟨Z953,(R (R Z5159 u78 78) u102 102),Z953,Z953⟩,⟨Z1863,Z6596,Z1863,Z1863⟩,(R u103 Z2816 103),(R (R Z3980 u72 72) u78 78)⟩,⟨⟨(R Z1145 u88 88),Z5442,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u106 Z2173 106),(R (R Z6889 u24 24) u88 88),(R u106 Z2173 106),(R u106 Z2173 106)⟩,(R u60 Z3005 60),Z4332⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4450 u112 112),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z1198 u88 88) u95 95),(R Z5499 u112 112),(R (R Z1198 u88 88) u95 95),(R (R Z1198 u88 88) u95 95)⟩,⟨Z2212,(R Z6989 u28 28),Z2212,Z2212⟩,(R u60 Z3055 60)⟩,⟨⟨(R u65 Z233 65),(R Z4785 u72 72),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u96 Z1440 96),Z5697,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u113 Z2512 113),(R (R (R Z7635 u24 24) u28 28) u88 88),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3432⟩,⟨⟨(R (R (R u12 Z588 12) u16 16) u28 28),(R Z5078 u78 78),(R (R (R u12 Z588 12) u16 16) u28 28),(R (R (R u12 Z588 12) u16 16) u28 28)⟩,⟨(R u103 Z1797 103),Z6416,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R Z2678 u124 124),(R Z7786 u64 64),(R Z2678 u124 124),(R Z2678 u124 124)⟩,Z3760⟩,⟨⟨Z999,Z5326,Z999,Z999⟩,⟨Z1946,(R Z6712 u64 64),Z1946,Z1946⟩,Z2852,(R Z4130 u78 78)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4571 u112 112),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1316,Z5530,Z1316,Z1316⟩,⟨(R u60 (R u12 Z2252 12) 60),(R (R Z7110 u24 24) u88 88),(R u60 (R u12 Z2252 12) 60),(R u60 (R u12 Z2252 12) 60)⟩,(R Z3180 u64 64)⟩,⟨⟨Z303,(R Z4809 u72 72),Z303,Z303⟩,⟨(R u93 Z1493 93),(R Z5803 u102 102),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u49 Z2530 49),(R (R Z7661 u24 24) u88 88),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3506⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5101 u78 78),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1828,(R (R Z6476 u24 24) u88 88),Z1828,Z1828⟩,Z2746,Z3829⟩,⟨⟨(R Z1038 u88 88),(R Z5377 u112 112),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R (R u103 Z2027 103) u111 111),(R (R Z6821 u24 24) u88 88),(R (R u103 Z2027 103) u111 111),(R (R u103 Z2027 103) u111 111)⟩,(R Z2889 u88 88),(R (R Z4170 u78 78) u112 112)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4675 u112 112),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1349,Z5592,Z1349,Z1349⟩,⟨(R u45 Z2312 45),(R (R (R Z7332 u24 24) u28 28) u88 88),(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3242⟩,⟨⟨(R (R Z378 u16 16) u24 24),(R Z4837 u72 72),(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨(R u93 Z1535 93),(R Z5865 u112 112),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u49 Z2587 49),(R (R (R Z7687 u24 24) u64 64) u88 88),(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3589⟩,⟨⟨Z924,(R Z5126 u78 78),Z924,Z924⟩,⟨Z1851,Z6540,Z1851,Z1851⟩,(R Z2784 u102 102),Z3877⟩,⟨⟨(R Z1117 u24 24),Z5417,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨(R u45 Z2095 45),Z6842,(R u45 Z2095 45),(R u45 Z2095 45)⟩,(R u60 Z2961 60),Z4292⟩⟩,⟨⟨⟨(R u12 Z161 12),Z4720,(R u12 Z161 12),(R u12 Z161 12)⟩,⟨(R Z1385 u28 28),Z5642,(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R u45 Z2383 45),(R Z7518 u28 28),(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3328⟩,⟨⟨(R u12 Z516 12),(R (R Z4874 u72 72) u102 102),(R u12 Z516 12),(R u12 Z516 12)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z6056 u24 24) u88 88),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u60 Z2633 60),Z7735,(R u60 Z2633 60),(R u60 Z2633 60)⟩,Z3656⟩,⟨⟨Z962,(R (R Z5164 u78 78) u102 102),Z962,Z962⟩,⟨Z1867,Z6612,Z1867,Z1867⟩,Z2820,(R Z4004 u72 72)⟩,⟨⟨Z1160,Z5450,Z1160,Z1160⟩,⟨(R u106 Z2177 106),Z6910,(R u106 Z2177 106),(R u106 Z2177 106)⟩,Z3018,(R Z4349 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4362,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1170 u24 24),Z5471,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨(R u106 Z2182 106),(R (R Z6974 u24 24) u88 88),(R u106 Z2182 106),(R u106 Z2182 106)⟩,Z3042⟩,⟨⟨(R (R Z189 u72 72) u76 76),(R (R Z4754 u72 72) u78 78),(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨Z1395,Z5652,Z1395,Z1395⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R Z7571 u24 24) u88 88),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3341⟩,⟨⟨(R u79 Z551 79),(R Z4893 u72 72),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R Z1736 u42 42),(R (R Z6187 u24 24) u88 88),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2651,(R Z7747 u64 64),Z2651,Z2651⟩,Z3677⟩,⟨⟨Z971,(R (R Z5183 u78 78) u112 112),Z971,Z971⟩,⟨(R u45 Z1879 45),Z6644,(R u45 Z1879 45),(R u45 Z1879 45)⟩,Z2828,(R (R Z4030 u72 72) u112 112)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4464,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u29 Z1260 29),Z5508,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z2231,Z7001,Z2231,Z2231⟩,(R (R u60 (R Z3077 u28 28) 60) u64 64)⟩,⟨⟨Z258,(R (R Z4794 u72 72) u112 112),Z258,Z258⟩,⟨(R u29 Z1468 29),Z5707,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u113 Z2517 113),(R (R (R Z7640 u24 24) u28 28) u88 88),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3454⟩,⟨⟨(R u45 (R u29 Z638 29) 45),(R Z5086 u78 78),(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨Z1815,Z6440,Z1815,Z1815⟩,⟨(R u113 Z2713 113),(R Z7826 u64 64),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3765⟩,⟨⟨Z1017,Z5346,Z1017,Z1017⟩,⟨(R u103 Z2006 103),(R (R Z6736 u24 24) u88 88),(R u103 Z2006 103),(R u103 Z2006 103)⟩,Z2867,(R Z4137 u78 78)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4599 u102 102),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1332,(R Z5557 u102 102),Z1332,Z1332⟩,⟨(R u106 Z2270 106),(R (R Z7215 u24 24) u88 88),(R u106 Z2270 106),(R u106 Z2270 106)⟩,Z3196⟩,⟨⟨(R u103 Z342 103),(R (R Z4817 u72 72) u102 102),(R u103 Z342 103),(R u103 Z342 103)⟩,⟨(R u29 Z1505 29),(R (R Z5810 u102 102) u112 112),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2552 113),(R (R Z7668 u24 24) u88 88),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3533⟩,⟨⟨Z900,(R Z5109 u78 78),Z900,Z900⟩,⟨Z1833,(R (R (R Z6492 u24 24) u64 64) u88 88),Z1833,Z1833⟩,Z2757,Z3858⟩,⟨⟨(R u29 Z1056 29),(R (R Z5385 u102 102) u112 112),(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z2042,(R (R Z6827 u24 24) u88 88),Z2042,Z2042⟩,(R u113 Z2921 113),(R Z4183 u78 78)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4693 u112 112),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1356,(R Z5612 u112 112),Z1356,Z1356⟩,⟨(R u109 Z2323 109),(R Z7351 u28 28),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3292⟩,⟨⟨(R u65 Z446 65),(R Z4845 u72 72),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u96 (R u80 Z1648 80) 96),Z5996,(R u96 (R u80 Z1648 80) 96),(R u96 (R u80 Z1648 80) 96)⟩,⟨(R u113 Z2603 113),(R Z7708 u28 28),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3613⟩,⟨⟨Z930,(R Z5134 u78 78),Z930,Z930⟩,⟨Z1856,(R Z6568 u64 64),Z1856,Z1856⟩,Z2791,Z3882⟩,⟨⟨Z1128,Z5429,Z1128,Z1128⟩,⟨(R u109 Z2121 109),(R Z6855 u64 64),(R u109 Z2121 109),(R u109 Z2121 109)⟩,Z2990,Z4306⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4387 u102 102),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1174,(R Z5477 u102 102),Z1174,Z1174⟩,⟨(R u106 Z2186 106),(R (R Z6978 u24 24) u88 88),(R u106 Z2186 106),(R u106 Z2186 106)⟩,(R Z3046 u124 124)⟩,⟨⟨(R (R Z193 u72 72) u76 76),(R (R (R Z4759 u72 72) u78 78) u102 102),(R (R Z193 u72 72) u76 76),(R (R Z193 u72 72) u76 76)⟩,⟨Z1402,(R (R Z5675 u102 102) u112 112),Z1402,Z1402⟩,⟨(R u49 Z2505 49),(R (R (R Z7577 u24 24) u64 64) u88 88),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3385⟩,⟨⟨(R u79 Z557 79),(R Z4899 u72 72),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1754,Z6208,Z1754,Z1754⟩,⟨Z2666,(R Z7758 u64 64),Z2666,Z2666⟩,Z3722⟩,⟨⟨Z984,(R Z5189 u78 78),Z984,Z984⟩,⟨(R u109 (R u103 Z1912 103) 109),Z6664,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,(R u103 Z2832 103),(R Z4036 u72 72)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4492,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u93 Z1286 93),(R Z5516 u112 112),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R Z2238 u111 111),Z7017,(R Z2238 u111 111),(R Z2238 u111 111)⟩,(R u45 (R u29 Z3125 29) 45)⟩,⟨⟨Z267,(R Z4799 u72 72),Z267,Z267⟩,⟨(R u29 Z1474 29),(R Z5759 u102 102),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2522,(R (R Z7644 u24 24) u88 88),Z2522,Z2522⟩,Z3488⟩,⟨⟨(R Z695 u16 16),(R Z5090 u78 78),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1821,(R (R (R Z6451 u24 24) u28 28) u88 88),Z1821,Z1821⟩,(R u113 Z2726 113),Z3793⟩,⟨⟨Z1025,(R Z5354 u102 102),Z1025,Z1025⟩,⟨(R u103 Z2013 103),(R (R Z6794 u24 24) u88 88),(R u103 Z2013 103),(R u103 Z2013 103)⟩,Z2872,(R Z4144 u78 78)⟩⟩,⟨⟨⟨Z87,(R (R Z4604 u102 102) u112 112),Z87,Z87⟩,⟨Z1337,Z5576,Z1337,Z1337⟩,⟨(R u45 Z2299 45),(R (R (R Z7237 u24 24) u64 64) u88 88),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3208⟩,⟨⟨Z354,(R Z4824 u72 72),Z354,Z354⟩,⟨(R u29 Z1509 29),(R Z5853 u112 112),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u113 Z2557 113),(R (R Z7674 u24 24) u88 88),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3564⟩,⟨⟨Z906,(R Z5115 u78 78),Z906,Z906⟩,⟨Z1838,(R Z6508 u28 28),Z1838,Z1838⟩,Z2771,Z3864⟩,⟨⟨(R u93 Z1077 93),(R Z5403 u112 112),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z2046,(R Z6831 u28 28),Z2046,Z2046⟩,(R u113 Z2939 113),(R Z4188 u78 78)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4702 u112 112),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1360,(R (R Z5620 u102 102) u112 112),Z1360,Z1360⟩,⟨(R u45 Z2331 45),(R (R Z7489 u24 24) u88 88),(R u45 Z2331 45),(R u45 Z2331 45)⟩,(R (R Z3311 u112 112) u124 124)⟩,⟨⟨(R u12 Z470 12),(R (R Z4863 u72 72) u112 112),(R u12 Z470 12),(R u12 Z470 12)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6020,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2613 113),(R Z7713 u28 28),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3635⟩,⟨⟨Z934,(R (R Z5152 u78 78) u112 112),Z934,Z934⟩,⟨Z1860,Z6580,Z1860,Z1860⟩,Z2802,Z3886⟩,⟨⟨(R Z1142 u88 88),(R Z5438 u112 112),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u106 Z2166 106),Z6863,(R u106 Z2166 106),(R u106 Z2166 106)⟩,Z2999,Z4316⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4435 u102 102),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1193,Z5495,Z1193,Z1193⟩,⟨Z2209,(R Z6985 u28 28),Z2209,Z2209⟩,(R Z3050 u124 124)⟩,⟨⟨(R u65 Z226 65),(R (R Z4766 u72 72) u78 78),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1409 u95 95),(R Z5693 u112 112),(R Z1409 u95 95),(R Z1409 u95 95)⟩,⟨(R u113 Z2509 113),(R Z7622 u64 64),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3397⟩,⟨⟨(R u12 Z574 12),(R Z5074 u78 78),(R u12 Z574 12),(R u12 Z574 12)⟩,⟨(R Z1788 u39 39),(R (R Z6356 u24 24) u88 88),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R Z2675 u124 124),(R Z7775 u64 64),(R Z2675 u124 124),(R Z2675 u124 124)⟩,Z3756⟩,⟨⟨Z989,Z5321,Z989,Z989⟩,⟨Z1940,(R Z6688 u64 64),Z1940,Z1940⟩,Z2841,(R Z4048 u72 72)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4512,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u93 Z1299 93),(R Z5523 u102 102),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u60 Z2248 60),(R (R Z7083 u24 24) u88 88),(R u60 Z2248 60),(R u60 Z2248 60)⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨(R (R Z298 u78 78) u102 102),(R (R Z4804 u72 72) u102 102),(R (R Z298 u78 78) u102 102),(R (R Z298 u78 78) u102 102)⟩,⟨(R u93 Z1485 93),(R Z5781 u112 112),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u49 Z2527 49),(R (R Z7652 u24 24) u88 88),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3500⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z5097 u78 78) u112 112),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1825,(R (R Z6464 u24 24) u88 88),Z1825,Z1825⟩,Z2737,Z3813⟩,⟨⟨Z1035,Z5361,Z1035,Z1035⟩,⟨(R u103 Z2022 103),(R (R (R Z6818 u24 24) u28 28) u88 88),(R u103 Z2022 103),(R u103 Z2022 103)⟩,Z2880,(R (R Z4156 u78 78) u102 102)⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z4616 u102 102),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1345,Z5582,Z1345,Z1345⟩,⟨(R u45 Z2305 45),Z7254,(R u45 Z2305 45),(R u45 Z2305 45)⟩,(R Z3233 u64 64)⟩,⟨⟨(R (R Z374 u16 16) u24 24),(R (R Z4833 u72 72) u112 112),(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨(R u96 (R u93 Z1530 93) 96),Z5859,(R u96 (R u93 Z1530 93) 96),(R u96 (R u93 Z1530 93) 96)⟩,⟨(R u49 Z2576 49),(R (R (R Z7681 u24 24) u64 64) u88 88),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3575⟩,⟨⟨Z921,(R (R Z5122 u78 78) u112 112),Z921,Z921⟩,⟨Z1846,(R Z6528 u28 28),Z1846,Z1846⟩,(R Z2781 u102 102),Z3874⟩,⟨⟨Z1095,(R Z5410 u112 112),Z1095,Z1095⟩,⟨Z2050,Z6839,Z2050,Z2050⟩,(R u60 Z2950 60),(R Z4277 u102 102)⟩⟩,⟨⟨⟨(R u12 Z158 12),(R Z4708 u112 112),(R u12 Z158 12),(R u12 Z158 12)⟩,⟨(R Z1382 u28 28),(R Z5638 u112 112),(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨(R u45 Z2338 45),(R (R Z7506 u24 24) u88 88),(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3320⟩,⟨⟨(R (R Z506 u76 76) u78 78),(R (R Z4870 u72 72) u102 102),(R (R Z506 u76 76) u78 78),(R (R Z506 u76 76) u78 78)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6052,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2617 113),(R (R Z7732 u28 28) u64 64),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3644⟩,⟨⟨Z954,(R (R (R Z5160 u78 78) u102 102) u112 112),Z954,Z954⟩,⟨Z1864,(R Z6600 u64 64),Z1864,Z1864⟩,Z2817,(R Z3992 u72 72)⟩,⟨⟨Z1146,(R Z5445 u102 102),Z1146,Z1146⟩,⟨(R u106 Z2174 106),(R Z6890 u28 28),(R u106 Z2174 106),(R u106 Z2174 106)⟩,(R u60 Z3006 60),(R Z4333 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4451 u112 112),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z1199 u88 88) u95 95),(R Z5501 u112 112),(R (R Z1199 u88 88) u95 95),(R (R Z1199 u88 88) u95 95)⟩,⟨Z2214,(R Z6990 u28 28),Z2214,Z2214⟩,(R u60 Z3060 60)⟩,⟨⟨(R u65 Z239 65),(R Z4786 u72 72),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1441,(R Z5698 u112 112),Z1441,Z1441⟩,⟨(R u113 Z2513 113),(R (R (R Z7636 u24 24) u28 28) u88 88),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3433⟩,⟨⟨(R (R (R u12 Z590 12) u16 16) u28 28),(R (R Z5079 u78 78) u102 102),(R (R (R u12 Z590 12) u16 16) u28 28),(R (R (R u12 Z590 12) u16 16) u28 28)⟩,⟨(R u103 Z1798 103),Z6424,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R Z2679 u124 124),Z7798,(R Z2679 u124 124),(R Z2679 u124 124)⟩,Z3761⟩,⟨⟨Z1005,Z5328,Z1005,Z1005⟩,⟨Z1947,(R (R Z6719 u24 24) u88 88),Z1947,Z1947⟩,(R (R Z2862 u24 24) u64 64),(R Z4132 u78 78)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4572 u112 112),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1327,(R Z5546 u112 112),Z1327,Z1327⟩,⟨(R u60 Z2259 60),(R (R Z7111 u24 24) u88 88),(R u60 Z2259 60),(R u60 Z2259 60)⟩,(R Z3181 u64 64)⟩,⟨⟨Z306,(R Z4811 u72 72),Z306,Z306⟩,⟨(R u93 Z1495 93),(R Z5805 u102 102),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u49 Z2531 49),(R (R Z7662 u24 24) u88 88),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3512⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z5102 u78 78),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1829,(R (R Z6480 u24 24) u88 88),Z1829,Z1829⟩,Z2748,Z3830⟩,⟨⟨(R Z1040 u88 88),Z5378,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R (R u103 Z2028 103) u111 111),(R (R Z6822 u24 24) u88 88),(R (R u103 Z2028 103) u111 111),(R (R u103 Z2028 103) u111 111)⟩,(R Z2890 u88 88),(R (R Z4171 u78 78) u112 112)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4680,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1350,(R Z5593 u112 112),Z1350,Z1350⟩,⟨(R u109 Z2314 109),(R (R Z7333 u24 24) u88 88),(R u109 Z2314 109),(R u109 Z2314 109)⟩,(R Z3259 u95 95)⟩,⟨⟨(R (R Z379 u16 16) u24 24),(R Z4839 u72 72),(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨(R u29 Z1564 29),(R Z5868 u112 112),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2588 49),(R Z7688 u28 28),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3591⟩,⟨⟨Z926,(R Z5128 u78 78),Z926,Z926⟩,⟨Z1852,Z6544,Z1852,Z1852⟩,(R Z2785 u102 102),Z3878⟩,⟨⟨(R Z1118 u24 24),(R Z5422 u102 102),(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨(R Z2107 u42 42),(R Z6847 u64 64),(R Z2107 u42 42),(R Z2107 u42 42)⟩,(R u106 Z2978 106),(R Z4293 u112 112)⟩⟩,⟨⟨⟨Z164,Z4731,Z164,Z164⟩,⟨Z1388,(R Z5643 u112 112),Z1388,Z1388⟩,⟨(R u45 Z2385 45),(R Z7556 u64 64),(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3331⟩,⟨⟨(R u12 Z520 12),(R (R Z4875 u72 72) u102 102),(R u12 Z520 12),(R u12 Z520 12)⟩,⟨Z1712,(R Z6060 u28 28),Z1712,Z1712⟩,⟨(R u60 Z2639 60),(R Z7740 u64 64),(R u60 Z2639 60),(R u60 Z2639 60)⟩,Z3661⟩,⟨⟨Z967,(R (R Z5178 u78 78) u112 112),Z967,Z967⟩,⟨Z1868,Z6620,Z1868,Z1868⟩,(R u103 Z2821 103),(R Z4012 u72 72)⟩,⟨⟨Z1161,Z5452,Z1161,Z1161⟩,⟨(R u106 Z2178 106),(R (R Z6947 u24 24) u88 88),(R u106 Z2178 106),(R u106 Z2178 106)⟩,Z3025,(R Z4350 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z4364,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1171 u24 24),Z5472,(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨(R u106 Z2183 106),(R (R Z6975 u24 24) u88 88),(R u106 Z2183 106),(R u106 Z2183 106)⟩,Z3043⟩,⟨⟨(R Z190 u72 72),(R (R Z4755 u72 72) u78 78),(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1396,(R Z5663 u102 102),Z1396,Z1396⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R Z7572 u24 24) u88 88),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3351⟩,⟨⟨Z554,(R (R Z4894 u72 72) u112 112),Z554,Z554⟩,⟨(R Z1737 u42 42),(R (R Z6188 u24 24) u88 88),(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨Z2660,Z7748,Z2660,Z2660⟩,Z3697⟩,⟨⟨Z979,(R (R Z5185 u78 78) u112 112),Z979,Z979⟩,⟨(R u45 Z1880 45),Z6648,(R u45 Z1880 45),(R u45 Z1880 45)⟩,(R u103 Z2829 103),(R (R Z4031 u72 72) u112 112)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4468,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u29 Z1261 29),Z5509,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z2235,Z7009,Z2235,Z2235⟩,(R (R u60 (R Z3078 u28 28) 60) u64 64)⟩,⟨⟨Z261,(R Z4795 u72 72),Z261,Z261⟩,⟨(R u29 Z1469 29),(R Z5755 u102 102),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u113 Z2518 113),(R (R (R Z7641 u24 24) u28 28) u88 88),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3455⟩,⟨⟨(R Z692 u16 16),(R Z5087 u78 78),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨Z1818,Z6444,Z1818,Z1818⟩,(R u113 Z2714 113),Z3767⟩,⟨⟨Z1019,(R Z5347 u112 112),Z1019,Z1019⟩,⟨(R u103 Z2007 103),(R Z6753 u28 28),(R u103 Z2007 103),(R u103 Z2007 103)⟩,Z2868,(R Z4139 u78 78)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4600 u102 102),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1333 u28 28),(R Z5558 u102 102),(R Z1333 u28 28),(R Z1333 u28 28)⟩,⟨(R (R (R Z2293 u76 76) u112 112) u124 124),(R (R (R Z7227 u24 24) u28 28) u88 88),(R (R (R Z2293 u76 76) u112 112) u124 124),(R (R (R Z2293 u76 76) u112 112) u124 124)⟩,Z3198⟩,⟨⟨(R u79 Z343 79),(R Z4820 u72 72),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u29 Z1506 29),(R Z5812 u102 102),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u113 Z2553 113),(R (R Z7669 u24 24) u88 88),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3536⟩,⟨⟨Z901,(R (R Z5110 u78 78) u112 112),Z901,Z901⟩,⟨Z1834,(R Z6496 u28 28),Z1834,Z1834⟩,Z2762,Z3859⟩,⟨⟨(R u29 Z1057 29),(R Z5386 u102 102),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z2043,(R (R (R Z6828 u24 24) u64 64) u88 88),Z2043,Z2043⟩,(R u113 Z2928 113),(R Z4184 u78 78)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4695 u112 112),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1357,Z5615,Z1357,Z1357⟩,⟨(R u109 Z2325 109),Z7354,(R u109 Z2325 109),(R u109 Z2325 109)⟩,(R u96 Z3294 96)⟩,⟨⟨(R Z455 u77 77),(R Z4847 u72 72),(R Z455 u77 77),(R Z455 u77 77)⟩,⟨(R u96 (R u80 Z1651 80) 96),Z6000,(R u96 (R u80 Z1651 80) 96),(R u96 (R u80 Z1651 80) 96)⟩,⟨(R u113 Z2604 113),(R Z7710 u28 28),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3620⟩,⟨⟨Z931,(R Z5136 u78 78),Z931,Z931⟩,⟨Z1857,Z6569,Z1857,Z1857⟩,Z2792,Z3883⟩,⟨⟨Z1131,Z5430,Z1131,Z1131⟩,⟨(R u109 Z2122 109),Z6856,(R u109 Z2122 109),(R u109 Z2122 109)⟩,(R u106 Z2991 106),Z4308⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4388 u102 102),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1186,(R Z5479 u102 102),Z1186,Z1186⟩,⟨(R u106 Z2187 106),(R (R Z6980 u24 24) u88 88),(R u106 Z2187 106),(R u106 Z2187 106)⟩,(R Z3047 u124 124)⟩,⟨⟨(R u1 Z195 1),(R (R Z4762 u72 72) u78 78),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1406,(R Z5676 u102 102),Z1406,Z1406⟩,⟨(R u113 Z2506 113),Z7598,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3392⟩,⟨⟨(R Z562 u76 76),(R Z4900 u72 72),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u106 Z1758 106),Z6216,(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨Z2667,(R Z7762 u64 64),Z2667,Z2667⟩,Z3733⟩,⟨⟨Z985,(R Z5192 u78 78),Z985,Z985⟩,⟨Z1927,Z6668,Z1927,Z1927⟩,(R u103 Z2833 103),(R Z4043 u72 72)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4495 u112 112),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u93 Z1287 93),Z5517,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R Z2240 u111 111),(R Z7021 u64 64),(R Z2240 u111 111),(R Z2240 u111 111)⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨(R (R Z294 u72 72) u78 78),(R Z4800 u72 72),(R (R Z294 u72 72) u78 78),(R (R Z294 u72 72) u78 78)⟩,⟨(R u29 Z1475 29),(R Z5760 u102 102),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u49 Z2523 49),(R (R Z7645 u24 24) u88 88),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3495⟩,⟨⟨Z696,(R Z5092 u78 78),Z696,Z696⟩,⟨Z1822,(R (R (R Z6452 u24 24) u28 28) u88 88),Z1822,Z1822⟩,Z2731,Z3794⟩,⟨⟨Z1029,Z5357,Z1029,Z1029⟩,⟨(R u103 Z2015 103),(R Z6805 u64 64),(R u103 Z2015 103),(R u103 Z2015 103)⟩,Z2874,(R Z4151 u78 78)⟩⟩,⟨⟨⟨Z88,(R Z4607 u102 102),Z88,Z88⟩,⟨Z1341,(R Z5577 u112 112),Z1341,Z1341⟩,⟨(R u45 Z2300 45),(R Z7240 u28 28),(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3209⟩,⟨⟨Z357,(R Z4825 u72 72),Z357,Z357⟩,⟨(R u29 Z1510 29),(R Z5855 u112 112),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u113 Z2558 113),(R (R (R Z7677 u24 24) u64 64) u88 88),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3566⟩,⟨⟨Z907,(R Z5117 u78 78),Z907,Z907⟩,⟨Z1840,(R Z6512 u28 28),Z1840,Z1840⟩,Z2773,Z3866⟩,⟨⟨(R u93 Z1082 93),Z5406,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z2047,(R Z6832 u28 28),Z2047,Z2047⟩,Z2942,Z4254⟩⟩,⟨⟨⟨Z141,(R Z4703 u112 112),Z141,Z141⟩,⟨Z1374,(R Z5621 u102 102),Z1374,Z1374⟩,⟨(R u45 Z2332 45),(R Z7500 u64 64),(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3317⟩,⟨⟨(R u12 Z471 12),(R Z4864 u72 72),(R u12 Z471 12),(R u12 Z471 12)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6024,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2614 113),(R (R Z7717 u28 28) u64 64),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3639⟩,⟨⟨Z936,(R Z5155 u78 78),Z936,Z936⟩,⟨Z1861,Z6588,Z1861,Z1861⟩,Z2805,(R Z3938 u102 102)⟩,⟨⟨(R Z1143 u88 88),Z5439,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u106 Z2171 106),(R Z6868 u64 64),(R u106 Z2171 106),(R u106 Z2171 106)⟩,(R u60 Z3000 60),Z4318⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4436 u102 102),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z1195 u88 88) u95 95),Z5497,(R (R Z1195 u88 88) u95 95),(R (R Z1195 u88 88) u95 95)⟩,⟨Z2210,(R Z6987 u28 28),Z2210,Z2210⟩,Z3051⟩,⟨⟨(R u65 Z227 65),(R (R Z4767 u72 72) u78 78),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1411 u95 95),Z5694,(R Z1411 u95 95),(R Z1411 u95 95)⟩,⟨(R u113 Z2510 113),(R (R (R Z7633 u24 24) u28 28) u88 88),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3399⟩,⟨⟨(R u12 Z580 12),(R Z5075 u78 78),(R u12 Z580 12),(R u12 Z580 12)⟩,⟨Z1789,(R (R Z6403 u24 24) u88 88),Z1789,Z1789⟩,⟨(R Z2676 u124 124),Z7776,(R Z2676 u124 124),(R Z2676 u124 124)⟩,Z3758⟩,⟨⟨Z992,(R Z5322 u112 112),Z992,Z992⟩,⟨Z1943,Z6696,Z1943,Z1943⟩,Z2843,(R Z4126 u78 78)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4555 u102 102),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1304,Z5526,Z1304,Z1304⟩,⟨(R u12 Z2249 12),(R (R Z7095 u24 24) u88 88),(R u12 Z2249 12),(R u12 Z2249 12)⟩,Z3158⟩,⟨⟨(R (R (R Z299 u72 72) u78 78) u102 102),(R Z4807 u72 72),(R (R (R Z299 u72 72) u78 78) u102 102),(R (R (R Z299 u72 72) u78 78) u102 102)⟩,⟨(R u93 Z1486 93),(R Z5782 u112 112),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u49 Z2528 49),(R (R Z7654 u24 24) u88 88),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3501⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z5098 u78 78),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1826,(R (R Z6468 u24 24) u88 88),Z1826,Z1826⟩,Z2744,Z3826⟩,⟨⟨(R Z1036 u88 88),Z5362,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R (R u103 Z2024 103) u111 111),(R (R Z6819 u24 24) u88 88),(R (R u103 Z2024 103) u111 111),(R (R u103 Z2024 103) u111 111)⟩,Z2883,(R Z4167 u78 78)⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4619 u102 102),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1347,Z5586,Z1347,Z1347⟩,⟨(R u45 Z2307 45),(R Z7271 u64 64),(R u45 Z2307 45),(R u45 Z2307 45)⟩,(R Z3234 u64 64)⟩,⟨⟨(R Z375 u16 16),(R Z4834 u72 72),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R u93 Z1531 93),Z5862,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2578 49),(R (R (R Z7684 u24 24) u64 64) u88 88),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3577⟩,⟨⟨Z922,(R Z5123 u78 78),Z922,Z922⟩,⟨Z1847,Z6533,Z1847,Z1847⟩,Z2782,Z3875⟩,⟨⟨Z1114,(R Z5411 u112 112),Z1114,Z1114⟩,⟨(R u103 Z2062 103),Z6840,(R u103 Z2062 103),(R u103 Z2062 103)⟩,(R u60 Z2957 60),(R Z4279 u102 102)⟩⟩,⟨⟨⟨(R u12 Z159 12),Z4715,(R u12 Z159 12),(R u12 Z159 12)⟩,⟨(R Z1383 u28 28),Z5639,(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u45 Z2339 45),(R (R Z7509 u24 24) u88 88),(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3325⟩,⟨⟨Z512,(R (R (R Z4871 u72 72) u102 102) u112 112),Z512,Z512⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z6053 u24 24) u88 88),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2626,Z7733,Z2626,Z2626⟩,Z3649⟩,⟨⟨Z959,(R (R Z5161 u78 78) u102 102),Z959,Z959⟩,⟨Z1865,Z6604,Z1865,Z1865⟩,Z2818,(R Z3996 u72 72)⟩,⟨⟨(R Z1147 u88 88),Z5448,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u106 Z2175 106),(R (R Z6905 u24 24) u88 88),(R u106 Z2175 106),(R u106 Z2175 106)⟩,(R u60 Z3009 60),(R Z4335 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4452 u112 112),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1200 u95 95),(R Z5502 u112 112),(R Z1200 u95 95),(R Z1200 u95 95)⟩,⟨Z2223,(R (R Z6991 u28 28) u64 64),Z2223,Z2223⟩,(R u60 Z3066 60)⟩,⟨⟨(R Z244 u77 77),(R Z4787 u72 72),(R Z244 u77 77),(R Z244 u77 77)⟩,⟨(R u96 Z1444 96),(R Z5700 u112 112),(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u113 Z2514 113),(R (R (R Z7637 u24 24) u28 28) u88 88),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3434⟩,⟨⟨(R (R (R u12 Z591 12) u16 16) u28 28),(R Z5082 u78 78),(R (R (R u12 Z591 12) u16 16) u28 28),(R (R (R u12 Z591 12) u16 16) u28 28)⟩,⟨Z1799,Z6428,Z1799,Z1799⟩,⟨(R Z2680 u124 124),Z7801,(R Z2680 u124 124),(R Z2680 u124 124)⟩,Z3762⟩,⟨⟨(R (R Z1010 u24 24) u28 28),Z5330,(R (R Z1010 u24 24) u28 28),(R (R Z1010 u24 24) u28 28)⟩,⟨Z1948,Z6723,Z1948,Z1948⟩,(R (R Z2864 u24 24) u64 64),(R Z4133 u78 78)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4576,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1328 u28 28),(R Z5553 u102 102),(R Z1328 u28 28),(R Z1328 u28 28)⟩,⟨(R u12 Z2260 12),(R (R Z7114 u24 24) u88 88),(R u12 Z2260 12),(R u12 Z2260 12)⟩,(R Z3182 u64 64)⟩,⟨⟨(R Z323 u39 39),(R Z4812 u72 72),(R Z323 u39 39),(R Z323 u39 39)⟩,⟨(R u93 Z1497 93),(R Z5806 u102 102),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u49 Z2532 49),(R (R Z7663 u24 24) u88 88),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3527⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5103 u78 78),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1830,(R (R Z6484 u24 24) u88 88),Z1830,Z1830⟩,Z2749,Z3832⟩,⟨⟨(R Z1041 u88 88),Z5380,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R (R u103 Z2029 103) u111 111),(R (R Z6823 u24 24) u88 88),(R (R u103 Z2029 103) u111 111),(R (R u103 Z2029 103) u111 111)⟩,(R Z2891 u88 88),(R (R Z4172 u78 78) u112 112)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4688,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1353,Z5596,Z1353,Z1353⟩,⟨(R u109 Z2315 109),(R (R Z7336 u24 24) u88 88),(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R (R Z3260 u95 95) u111 111)⟩,⟨⟨Z429,(R (R Z4840 u72 72) u102 102),Z429,Z429⟩,⟨(R u29 Z1566 29),(R (R Z5984 u24 24) u88 88),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u49 Z2589 49),(R Z7689 u28 28),(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3593⟩,⟨⟨Z927,(R (R Z5129 u78 78) u102 102),Z927,Z927⟩,⟨Z1853,Z6548,Z1853,Z1853⟩,(R Z2786 u102 102),Z3879⟩,⟨⟨(R Z1119 u24 24),Z5425,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨(R u109 (R u106 Z2110 106) 109),Z6848,(R u109 (R u106 Z2110 106) 109),(R u109 (R u106 Z2110 106) 109)⟩,Z2979,(R Z4294 u112 112)⟩⟩,⟨⟨⟨Z177,Z4732,Z177,Z177⟩,⟨Z1389,(R Z5645 u112 112),Z1389,Z1389⟩,⟨(R u45 Z2394 45),(R (R (R Z7567 u24 24) u28 28) u88 88),(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3333⟩,⟨⟨(R u12 Z521 12),(R (R Z4889 u72 72) u112 112),(R u12 Z521 12),(R u12 Z521 12)⟩,⟨(R Z1733 u42 42),Z6080,(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨(R u60 Z2645 60),Z7741,(R u60 Z2645 60),(R u60 Z2645 60)⟩,Z3671⟩,⟨⟨Z968,(R Z5179 u78 78),Z968,Z968⟩,⟨Z1869,Z6624,Z1869,Z1869⟩,Z2822,(R (R Z4015 u72 72) u102 102)⟩,⟨⟨Z1165,Z5453,Z1165,Z1165⟩,⟨(R u106 Z2179 106),(R (R Z6959 u24 24) u88 88),(R u106 Z2179 106),(R u106 Z2179 106)⟩,Z3037,(R Z4351 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4368,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1172 u24 24),(R Z5475 u102 102),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R u106 Z2184 106),(R (R Z6976 u24 24) u88 88),(R u106 Z2184 106),(R u106 Z2184 106)⟩,Z3044⟩,⟨⟨(R Z191 u76 76),(R (R Z4756 u72 72) u78 78),(R Z191 u76 76),(R Z191 u76 76)⟩,⟨Z1400,(R Z5667 u112 112),Z1400,Z1400⟩,⟨(R (R Z2460 u16 16) u64 64),(R (R Z7573 u24 24) u88 88),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,Z3357⟩,⟨⟨(R u79 Z555 79),(R (R Z4896 u72 72) u112 112),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u106 Z1752 106),(R Z6192 u28 28),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨Z2661,Z7749,Z2661,Z2661⟩,Z3716⟩,⟨⟨Z980,(R (R Z5186 u78 78) u112 112),Z980,Z980⟩,⟨(R Z1894 u39 39),Z6656,(R Z1894 u39 39),(R Z1894 u39 39)⟩,(R u103 Z2830 103),(R (R Z4032 u72 72) u112 112)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4479 u102 102),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u29 Z1267 29),(R Z5512 u102 102),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R Z2236 u111 111),Z7010,(R Z2236 u111 111),(R Z2236 u111 111)⟩,(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨Z262,(R Z4797 u72 72),Z262,Z262⟩,⟨(R u29 Z1470 29),(R (R Z5756 u102 102) u112 112),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u113 Z2519 113),(R (R (R (R Z7642 u24 24) u28 28) u64 64) u88 88),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3456⟩,⟨⟨(R Z693 u16 16),(R Z5088 u78 78),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1819,(R Z6448 u64 64),Z1819,Z1819⟩,(R u113 Z2719 113),Z3773⟩,⟨⟨Z1023,Z5350,Z1023,Z1023⟩,⟨(R u103 Z2009 103),(R Z6763 u64 64),(R u103 Z2009 103),(R u103 Z2009 103)⟩,Z2869,(R Z4140 u78 78)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4601 u102 102) u112 112),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1335,(R Z5572 u112 112),Z1335,Z1335⟩,⟨(R u45 Z2297 45),(R (R Z7228 u24 24) u88 88),(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3206⟩,⟨⟨(R u103 (R u79 Z344 79) 103),(R (R Z4821 u72 72) u112 112),(R u103 (R u79 Z344 79) 103),(R u103 (R u79 Z344 79) 103)⟩,⟨(R u29 Z1507 29),(R Z5813 u102 102),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u113 Z2554 113),(R (R Z7671 u24 24) u88 88),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3540⟩,⟨⟨Z904,(R Z5111 u78 78),Z904,Z904⟩,⟨Z1836,(R Z6500 u28 28),Z1836,Z1836⟩,Z2764,Z3860⟩,⟨⟨(R u93 Z1070 93),(R Z5388 u102 102),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z2044,(R Z6829 u28 28),Z2044,Z2044⟩,(R u113 Z2933 113),(R Z4185 u78 78)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4696 u112 112),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1358,Z5616,Z1358,Z1358⟩,⟨(R (R u109 (R Z2328 u77 77) 109) u111 111),Z7370,(R (R u109 (R Z2328 u77 77) 109) u111 111),(R (R u109 (R Z2328 u77 77) 109) u111 111)⟩,(R u96 Z3299 96)⟩,⟨⟨Z459,(R Z4848 u72 72),Z459,Z459⟩,⟨(R u96 (R (R Z1654 u88 88) u95 95) 96),Z6004,(R u96 (R (R Z1654 u88 88) u95 95) 96),(R u96 (R (R Z1654 u88 88) u95 95) 96)⟩,⟨(R u113 Z2605 113),(R (R Z7711 u28 28) u64 64),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3632⟩,⟨⟨Z932,(R Z5137 u78 78),Z932,Z932⟩,⟨Z1858,Z6572,Z1858,Z1858⟩,Z2794,Z3884⟩,⟨⟨Z1139,(R Z5434 u102 102),Z1139,Z1139⟩,⟨(R u109 Z2128 109),Z6857,(R u109 Z2128 109),(R u109 Z2128 109)⟩,(R u106 Z2992 106),Z4310⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4416,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1187,(R Z5480 u102 102),Z1187,Z1187⟩,⟨(R u106 Z2188 106),(R (R (R Z6981 u24 24) u64 64) u88 88),(R u106 Z2188 106),(R u106 Z2188 106)⟩,(R Z3048 u124 124)⟩,⟨⟨Z218,(R (R (R Z4763 u72 72) u78 78) u112 112),Z218,Z218⟩,⟨(R Z1407 u95 95),(R Z5678 u102 102),(R Z1407 u95 95),(R Z1407 u95 95)⟩,⟨(R u113 Z2507 113),Z7605,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3393⟩,⟨⟨(R u12 Z567 12),(R Z4903 u72 72),(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R Z1761 u102 102),(R (R Z6248 u24 24) u88 88),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2670,Z7769,Z2670,Z2670⟩,Z3735⟩,⟨⟨Z986,Z5315,Z986,Z986⟩,⟨Z1936,(R Z6672 u64 64),Z1936,Z1936⟩,Z2835,(R Z4044 u72 72)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4496 u112 112),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u93 Z1292 93),Z5519,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R Z2241 u111 111),(R Z7030 u64 64),(R Z2241 u111 111),(R Z2241 u111 111)⟩,(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨(R (R (R Z295 u72 72) u78 78) u102 102),(R Z4801 u72 72),(R (R (R Z295 u72 72) u78 78) u102 102),(R (R (R Z295 u72 72) u78 78) u102 102)⟩,⟨(R u29 Z1477 29),(R Z5774 u112 112),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u49 Z2524 49),(R (R Z7646 u24 24) u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3496⟩,⟨⟨(R u80 (R u79 Z755 79) 80),(R (R Z5093 u78 78) u102 102),(R u80 (R u79 Z755 79) 80),(R u80 (R u79 Z755 79) 80)⟩,⟨Z1823,(R (R Z6456 u24 24) u88 88),Z1823,Z1823⟩,Z2734,Z3799⟩,⟨⟨Z1030,(R Z5358 u112 112),Z1030,Z1030⟩,⟨(R u103 Z2016 103),(R (R Z6806 u24 24) u88 88),(R u103 Z2016 103),(R u103 Z2016 103)⟩,Z2877,(R Z4152 u78 78)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4608 u102 102),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1343,(R Z5579 u112 112),Z1343,Z1343⟩,⟨(R u45 Z2301 45),(R Z7244 u28 28),(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3211⟩,⟨⟨Z360,(R (R Z4829 u72 72) u102 102),Z360,Z360⟩,⟨(R u96 (R u93 Z1527 93) 96),(R Z5856 u112 112),(R u96 (R u93 Z1527 93) 96),(R u96 (R u93 Z1527 93) 96)⟩,⟨Z2574,(R (R Z7678 u24 24) u88 88),Z2574,Z2574⟩,Z3572⟩,⟨⟨Z908,(R (R Z5118 u78 78) u102 102),Z908,Z908⟩,⟨Z1844,(R Z6516 u28 28),Z1844,Z1844⟩,Z2775,Z3868⟩,⟨⟨(R u93 Z1083 93),Z5407,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z2048,(R Z6833 u28 28),Z2048,Z2048⟩,Z2946,Z4266⟩⟩,⟨⟨⟨(R u12 Z146 12),(R Z4704 u112 112),(R u12 Z146 12),(R u12 Z146 12)⟩,⟨Z1380,(R Z5623 u102 102),Z1380,Z1380⟩,⟨(R u45 Z2333 45),(R (R (R Z7501 u24 24) u28 28) u88 88),(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3318⟩,⟨⟨(R u106 Z495 106),(R Z4866 u72 72),(R u106 Z495 106),(R u106 Z495 106)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6028 u64 64),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2615 113),(R (R Z7729 u28 28) u64 64),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3641⟩,⟨⟨Z941,(R Z5156 u78 78),Z941,Z941⟩,⟨Z1862,Z6592,Z1862,Z1862⟩,Z2815,(R (R Z3979 u72 72) u78 78)⟩,⟨⟨(R Z1144 u88 88),Z5441,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u106 Z2172 106),(R Z6873 u64 64),(R u106 Z2172 106),(R u106 Z2172 106)⟩,(R u60 Z3002 60),Z4320⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4449 u112 112),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R Z1196 u88 88) u95 95),Z5498,(R (R Z1196 u88 88) u95 95),(R (R Z1196 u88 88) u95 95)⟩,⟨Z2211,(R Z6988 u28 28),Z2211,Z2211⟩,(R u60 Z3054 60)⟩,⟨⟨(R u65 Z232 65),(R Z4784 u72 72),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1412 u95 95),Z5696,(R Z1412 u95 95),(R Z1412 u95 95)⟩,⟨(R u113 Z2511 113),(R (R (R Z7634 u24 24) u28 28) u88 88),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3401⟩,⟨⟨(R (R (R u12 Z586 12) u16 16) u28 28),(R Z5076 u78 78),(R (R (R u12 Z586 12) u16 16) u28 28),(R (R (R u12 Z586 12) u16 16) u28 28)⟩,⟨(R u103 Z1796 103),(R (R Z6404 u24 24) u88 88),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨Z2677,(R Z7781 u64 64),Z2677,Z2677⟩,Z3759⟩,⟨⟨Z993,Z5325,Z993,Z993⟩,⟨Z1945,Z6704,Z1945,Z1945⟩,Z2846,(R Z4128 u78 78)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4556 u102 102),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1307,(R Z5527 u112 112),Z1307,Z1307⟩,⟨(R u60 Z2250 60),(R (R (R Z7107 u24 24) u28 28) u88 88),(R u60 Z2250 60),(R u60 Z2250 60)⟩,(R Z3179 u64 64)⟩,⟨⟨Z300,(R (R Z4808 u72 72) u112 112),Z300,Z300⟩,⟨(R u93 Z1488 93),(R (R Z5802 u102 102) u112 112),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u49 Z2529 49),(R (R Z7660 u24 24) u88 88),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3505⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z5100 u78 78),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1827,(R (R Z6472 u24 24) u88 88),Z1827,Z1827⟩,Z2745,Z3827⟩,⟨⟨(R Z1037 u88 88),(R Z5373 u102 102),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R (R u103 Z2025 103) u111 111),(R (R Z6820 u24 24) u88 88),(R (R u103 Z2025 103) u111 111),(R (R u103 Z2025 103) u111 111)⟩,(R Z2888 u88 88),(R Z4168 u78 78)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4620 u102 102),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1348,(R Z5589 u102 102),Z1348,Z1348⟩,⟨(R u45 Z2310 45),(R (R Z7308 u24 24) u88 88),(R u45 Z2310 45),(R u45 Z2310 45)⟩,(R Z3235 u64 64)⟩,⟨⟨(R (R Z377 u16 16) u24 24),(R Z4836 u72 72),(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨(R u93 Z1533 93),(R Z5864 u112 112),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u49 Z2579 49),(R (R (R Z7686 u24 24) u64 64) u88 88),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3579⟩,⟨⟨Z923,(R Z5125 u78 78),Z923,Z923⟩,⟨Z1849,Z6536,Z1849,Z1849⟩,(R Z2783 u102 102),Z3876⟩,⟨⟨(R Z1116 u24 24),Z5413,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨(R (R (R Z2082 u72 72) u102 102) u112 112),Z6841,(R (R (R Z2082 u72 72) u102 102) u112 112),(R (R (R Z2082 u72 72) u102 102) u112 112)⟩,(R u60 Z2959 60),(R Z4280 u102 102)⟩⟩,⟨⟨⟨Z160,Z4716,Z160,Z160⟩,⟨(R Z1384 u28 28),Z5641,(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨(R u109 (R u106 Z2361 106) 109),(R (R (R Z7511 u24 24) u64 64) u88 88),(R u109 (R u106 Z2361 106) 109),(R u109 (R u106 Z2361 106) 109)⟩,Z3327⟩,⟨⟨(R u12 Z515 12),(R (R Z4872 u72 72) u102 102),(R u12 Z515 12),(R u12 Z515 12)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z6055 u24 24) u88 88),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2628,Z7734,Z2628,Z2628⟩,Z3651⟩,⟨⟨Z960,(R (R Z5163 u78 78) u102 102),Z960,Z960⟩,⟨Z1866,Z6608,Z1866,Z1866⟩,(R u103 Z2819 103),(R Z4000 u72 72)⟩,⟨⟨Z1148,(R Z5449 u112 112),Z1148,Z1148⟩,⟨(R u106 Z2176 106),(R Z6906 u28 28),(R u106 Z2176 106),(R u106 Z2176 106)⟩,Z3012,(R Z4336 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z4456,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1254,Z5504,Z1254,Z1254⟩,⟨Z2224,Z6994,Z2224,Z2224⟩,(R (R u60 Z3073 60) u64 64)⟩,⟨⟨Z247,(R Z4789 u72 72),Z247,Z247⟩,⟨(R u96 Z1450 96),(R Z5701 u112 112),(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u113 Z2515 113),(R (R (R Z7638 u24 24) u28 28) u88 88),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3451⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z5083 u78 78) u112 112),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u103 Z1808 103),Z6432,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u49 Z2682 49),(R Z7807 u64 64),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3763⟩,⟨⟨(R (R Z1014 u24 24) u28 28),(R Z5335 u112 112),(R (R Z1014 u24 24) u28 28),(R (R Z1014 u24 24) u28 28)⟩,⟨Z1950,Z6724,Z1950,Z1950⟩,(R (R Z2865 u24 24) u64 64),(R Z4135 u78 78)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4584,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1329 u28 28),(R (R Z5554 u102 102) u112 112),(R Z1329 u28 28),(R Z1329 u28 28)⟩,⟨(R u60 (R u12 Z2261 12) 60),(R (R (R Z7117 u24 24) u64 64) u88 88),(R u60 (R u12 Z2261 12) 60),(R u60 (R u12 Z2261 12) 60)⟩,Z3183⟩,⟨⟨(R u79 Z340 79),(R Z4813 u72 72),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R (R u93 (R Z1499 u77 77) 93) u95 95),(R (R Z5807 u102 102) u112 112),(R (R u93 (R Z1499 u77 77) 93) u95 95),(R (R u93 (R Z1499 u77 77) 93) u95 95)⟩,⟨(R u113 Z2549 113),(R (R (R Z7666 u24 24) u64 64) u88 88),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3528⟩,⟨⟨Z883,(R Z5105 u78 78),Z883,Z883⟩,⟨Z1831,(R (R Z6488 u24 24) u88 88),Z1831,Z1831⟩,Z2750,Z3854⟩,⟨⟨Z1042,Z5381,Z1042,Z1042⟩,⟨Z2030,(R (R Z6825 u24 24) u88 88),Z2030,Z2030⟩,(R Z2892 u88 88),(R Z4175 u78 78)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4689,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1354,Z5597,Z1354,Z1354⟩,⟨(R u109 Z2316 109),(R (R (R Z7342 u24 24) u64 64) u88 88),(R u109 Z2316 109),(R u109 Z2316 109)⟩,(R (R Z3261 u95 95) u111 111)⟩,⟨⟨(R u65 Z434 65),(R Z4843 u72 72),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u29 Z1568 29),(R Z5988 u28 28),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u49 Z2591 49),(R Z7691 u28 28),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3595⟩,⟨⟨Z928,(R Z5132 u78 78),Z928,Z928⟩,⟨Z1854,Z6560,Z1854,Z1854⟩,Z2787,Z3880⟩,⟨⟨(R Z1121 u24 24),(R Z5426 u112 112),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨(R u109 (R u106 Z2115 106) 109),Z6849,(R u109 (R u106 Z2115 106) 109),(R u109 (R u106 Z2115 106) 109)⟩,(R u106 Z2982 106),(R Z4295 u112 112)⟩⟩,⟨⟨⟨Z183,(R (R Z4752 u72 72) u78 78),Z183,Z183⟩,⟨Z1390,(R Z5646 u112 112),Z1390,Z1390⟩,⟨(R Z2456 u64 64),(R (R Z7568 u24 24) u88 88),(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3335⟩,⟨⟨(R u12 Z522 12),(R Z4890 u72 72),(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R Z1734 u42 42),(R (R Z6124 u24 24) u88 88),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u60 Z2646 60),Z7742,(R u60 Z2646 60),(R u60 Z2646 60)⟩,Z3672⟩,⟨⟨Z969,(R Z5181 u78 78),Z969,Z969⟩,⟨Z1870,(R Z6628 u64 64),Z1870,Z1870⟩,(R u103 Z2823 103),(R (R Z4016 u72 72) u102 102)⟩,⟨⟨Z1167,(R Z5464 u102 102),Z1167,Z1167⟩,⟨(R u106 Z2180 106),Z6966,(R u106 Z2180 106),(R u106 Z2180 106)⟩,Z3038,(R Z4352 u112 112)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28417 ok28417)
