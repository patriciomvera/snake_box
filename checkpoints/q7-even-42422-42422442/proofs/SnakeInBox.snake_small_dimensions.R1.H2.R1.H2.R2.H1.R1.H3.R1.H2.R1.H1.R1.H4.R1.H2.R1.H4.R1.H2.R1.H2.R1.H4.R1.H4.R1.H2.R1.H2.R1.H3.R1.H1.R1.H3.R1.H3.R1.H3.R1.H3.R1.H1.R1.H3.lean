import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1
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
private def s37672 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3227941) (lf 7305793448880598712356) (lf 57349)) (node (lf 127005338427527) (lf 8264961087021922041886) (lf 127005338427527) (lf 127005338427527)) (node (lf 1630403) (lf 116561923440716) (lf 1630403) (lf 1630403)) (node (lf 15101321433) (lf 1130537662861443182) (lf 15101321433) (lf 15101321433))) (node (node (lf 335881) (lf 3178857) (lf 1044943977549987910) (lf 335881)) (node (lf 131403519221927) (lf 954873077803057192) (lf 131403519221927) (lf 131403519221927)) (node (lf 128107668906181) (lf 1130484879725854732) (lf 128107668906181) (lf 128107668906181)) (node (lf 15503777959) (lf 8707836055084459556872) (lf 15503777959) (lf 15503777959))) (node (node (lf 1225005487863463944) (lf 107213927071788) (lf 1225005487863463944) (lf 1225005487863463944)) (node (lf 134702591025331) (lf 8855446056262632734764) (lf 134702591025331) (lf 134702591025331)) (node (lf 48933972254741) (lf 1130533258775068692) (lf 48933972254741) (lf 48933972254741)) (node (lf 131407344877742) (lf 828743704826249230) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 1286173) (lf 1008892084880736284) (lf 1286173) (lf 1286173)) (node (lf 2056383) (lf 109963377180726) (lf 2056383) (lf 2056383)) (node (lf 794713) (lf 972874286937866288) (lf 794713) (lf 794713)) (node (lf 7986913385) (lf 1062950677062189076) (lf 7986913385) (lf 7986913385)))) (node (node (node (lf 1089541) (lf 3391797) (lf 828759099599880230) (lf 1089541)) (node (lf 57727649128457) (lf 9298113863140357341214) (lf 57727649128457) (lf 57727649128457)) (node (lf 8412670172896167502018) (lf 8265105231896812109908) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1990891) (lf 8559928836122088685576) (lf 1990891) (lf 1990891))) (node (node (lf 7453250302387237781643) (lf 3375485) (lf 7969885260326791331908) (lf 7453250302387237781643)) (node (lf 1450033) (lf 639016) (lf 1450033) (lf 1450033)) (node (lf 1679437) (lf 972862741059141644) (lf 1679437) (lf 1679437)) (node (lf 16040960235) (lf 5534689831825006821388) (lf 16040960235) (lf 16040960235))) (node (node (lf 5704425477) (lf 12886237248) (lf 5704425477) (lf 5704425477)) (node (lf 9002857884217955877012) (lf 9298023799943902789678) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 134704738771093) (lf 1071941933532561430) (lf 134704738771093) (lf 134704738771093)) (node (lf 132507192074417) (lf 8707601871202370748430) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 10671546511) (lf 9298023790048298139676) (lf 10671546511) (lf 10671546511)) (node (lf 4094009373) (lf 8265042170506912530496) (lf 4094009373) (lf 4094009373)) (node (lf 778267) (lf 138003206307928) (lf 778267) (lf 778267)) (node (lf 14020088513050675216444) (lf 9076536757075279380502) (lf 14020088513050675216444) (lf 14020088513050675216444)))) (node (node (node (lf 11074117765) (lf 3178821) (lf 9076770953051996094502) (lf 11074117765)) (node (lf 59926672416805) (lf 963864884028997672) (lf 59926672416805) (lf 59926672416805)) (node (lf 1035945575462789314) (lf 698136016694919176) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 6778560549) (lf 8560027915313891016712) (lf 6778560549) (lf 6778560549))) (node (node (lf 774704907278172292) (lf 1008895937198424092) (lf 8781713147352444665944) (lf 774704907278172292)) (node (lf 62126769446953) (lf 7895990184446622285868) (lf 62126769446953) (lf 62126769446953)) (node (lf 8707854107422429315212) (lf 1130494775464869902) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 132507057873101) (lf 7305649320498383061004) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 3691241495) (lf 116553870327875) (lf 3691241495) (lf 3691241495)) (node (lf 135802102669479) (lf 1080959575597367342) (lf 135802102669479) (lf 135802102669479)) (node (lf 103367511432038939215151126) (lf 1130531060825522212) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2007157) (lf 1044936278150021134) (lf 2007157) (lf 2007157))) (node (node (lf 303139) (lf 8855446047466539712540) (lf 303139) (lf 303139)) (node (lf 4362592303) (lf 8855446067257749012544) (lf 4362592303) (lf 4362592303)) (node (lf 9224371956932425629850) (lf 1130533261996294212) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3162371) (lf 7969876227838769135638) (lf 3162371) (lf 3162371)))) (node (node (node (lf 4765048839) (lf 3539285) (lf 8560262124484747264048) (lf 4765048839)) (node (lf 6936768500368374268044) (lf 954862082686615592) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 5973286981) (lf 891797947497889800) (lf 5973286981) (lf 5973286981)) (node (lf 7047274535) (lf 9002803816279254106120) (lf 7047274535) (lf 7047274535))) (node (node (lf 783713206178758790) (lf 109964249595944) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 92487031301390908245950482) (lf 7527172396562072010796) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 794697) (lf 1071941932995690510) (lf 794697) (lf 794697)) (node (lf 9298240007368016167084) (lf 891813890684928012) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 963870386419851398) (lf 16107462768) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 12416630964) (lf 7527172400960118521908) (lf 12416630964) (lf 12416630964)) (node (lf 8191327264458147414166) (lf 1044926383417786406) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1135041812513849524) (lf 6125057704176870785044) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 810742502000967812) (lf 8264916051025648255006) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 175926223028272) (lf 13422411848) (lf 175926223028272) (lf 175926223028272)) (node (lf 16980353237) (lf 1130531064315183192) (lf 16980353237) (lf 16980353237)) (node (lf 3408153) (lf 7231916400593078714404) (lf 3408153) (lf 3408153))))) (node (node (node (node (lf 1204357) (lf 3211559) (lf 8560181053094384680996) (lf 1204357)) (node (lf 1035923583015338118) (lf 105563719991326) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 97926681115943860034904130) (lf 131955086458956) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1843417) (lf 5460866824533992112136) (lf 1843417) (lf 1843417))) (node (node (lf 109960357789828) (lf 3162479) (lf 1062968271664152664) (lf 109960357789828)) (node (lf 96218744414351) (lf 13422362664) (lf 96218744414351) (lf 96218744414351)) (node (lf 1044953874296258756) (lf 747682759690207244) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 7584161833) (lf 8707908112678497615880) (lf 7584161833) (lf 7584161833))) (node (node (lf 12013707411) (lf 1008913530592428078) (lf 12013707411) (lf 12013707411)) (node (lf 103916265447589) (lf 138550008840236) (lf 103916265447589) (lf 103916265447589)) (node (lf 102762974726248130400632900) (lf 747682760361295894) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 62129856946225) (lf 828744804337893390) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 10478164998020038606860) (lf 8855211860285916020764) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 1400987) (lf 963870381587415094) (lf 1400987) (lf 1400987)) (node (lf 123709622509769) (lf 1062946279485440048) (lf 123709622509769) (lf 123709622509769)) (node (lf 206716105818216) (lf 9002983966861419020308) (lf 206716105818216) (lf 206716105818216)))) (node (node (node (lf 4630585349) (lf 3424567) (lf 9002803832771928522790) (lf 4630585349)) (node (lf 10920940892388331913224) (lf 8855446048566051340318) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 8412670172895966150788) (lf 123159530176596) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1990819) (lf 8559955857719852957704) (lf 1990819) (lf 1990819))) (node (node (lf 1946263557) (lf 3473789) (lf 8707836088069808390212) (lf 1946263557)) (node (lf 62125695688749) (lf 14227767336) (lf 62125695688749) (lf 62125695688749)) (node (lf 59928551661581) (lf 1062934733606715404) (lf 59928551661581) (lf 59928551661581)) (node (lf 16040943787) (lf 7969660049559096819724) (lf 16040943787) (lf 16040943787))) (node (node (lf 117108525670547) (lf 918844288233209928) (lf 117108525670547) (lf 117108525670547)) (node (lf 65424633258007) (lf 7822320302841473335342) (lf 65424633258007) (lf 65424633258007)) (node (lf 9003002018649834406084) (lf 1130494776941264932) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 16175177905) (lf 6494001589552452780046) (lf 16175177905) (lf 16175177905))) (node (node (lf 14966579343) (lf 7822338307344378200092) (lf 14966579343) (lf 14966579343)) (node (lf 12953559213) (lf 9298077853035035983936) (lf 12953559213) (lf 12953559213)) (node (lf 1810635) (lf 138004548485228) (lf 1810635) (lf 1810635)) (node (lf 16980484317) (lf 7969786155846221561878) (lf 16980484317) (lf 16980484317)))) (node (node (node (lf 13221798021) (lf 3293509) (lf 882806693846089776) (lf 13221798021)) (node (lf 90673421238059478307651620) (lf 11543085096) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1035945575395639430) (lf 698140414741495816) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15638241445) (lf 828753600028393480) (lf 15638241445) (lf 15638241445))) (node (node (lf 7527046286980775231620) (lf 774708756708950046) (lf 9076870070726705397868) (lf 7527046286980775231620)) (node (lf 106114751783085) (lf 7527082324569524437036) (lf 106114751783085) (lf 106114751783085)) (node (lf 7449731087) (lf 101165472792590) (lf 7449731087) (lf 7449731087)) (node (lf 130307900154029) (lf 8781388846397831544844) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 47832447049751) (lf 131954482479182) (lf 47832447049751) (lf 47832447049751)) (node (lf 135801968418967) (lf 8265105211006091182126) (lf 135801968418967) (lf 135801968418967)) (node (lf 122610110881943) (lf 1130534359360454692) (lf 122610110881943) (lf 122610110881943)) (node (lf 8389566517) (lf 8707745986390446866446) (lf 8389566517) (lf 8389566517))) (node (node (lf 1351843) (lf 138548935098396) (lf 1351843) (lf 1351843)) (node (lf 4228243487) (lf 138551351017536) (lf 4228243487) (lf 4228243487)) (node (lf 8389402717) (lf 1130538759554515012) (lf 8389402717) (lf 8389402717)) (node (lf 3260675) (lf 8707908120375079010326) (lf 3260675) (lf 3260675)))) (node (node (node (lf 13355786375) (lf 3391835) (lf 9076770958549554233392) (lf 13355786375)) (node (lf 8707709974640019669132) (lf 100060793061416) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 48933166948361) (lf 1044920334828765192) (lf 48933166948361) (lf 48933166948361)) (node (lf 7986798663) (lf 1044936277747367944) (lf 7986798663) (lf 7986798663))) (node (node (lf 95668115988614) (lf 123158389325864) (lf 95668115988614) (lf 95668115988614)) (node (lf 12282388627) (lf 7822338316140471222316) (lf 12282388627) (lf 12282388627)) (node (lf 1728595) (lf 1130538755930636302) (lf 1728595) (lf 1728595)) (node (lf 9298240007367613317292) (lf 1071957875780075532) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 5972877321) (lf 711654505716105244) (lf 5972877321) (lf 5972877321)) (node (lf 516147) (lf 112162266251316) (lf 516147) (lf 516147)) (node (lf 9076798001593970114710) (lf 1071947981182058534) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2023543) (lf 7305649324896429572116) (lf 2023543) (lf 2023543))) (node (node (lf 8412526040113556504708) (lf 7822203200455068467230) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1581247) (lf 8265105225299742343240) (lf 1581247) (lf 1581247)) (node (lf 16980353181) (lf 1130538760896692312) (lf 16980353181) (lf 16980353181)) (node (lf 3391773) (lf 8707655926492527198244) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 1204359) (lf 3457321) (lf 8560262117887677497380) (lf 1204359)) (node (lf 22542605918217) (lf 7896125284738862252062) (lf 22542605918217) (lf 22542605918217)) (node (lf 97926681115943859833552900) (lf 1135023662652096590) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1925349) (lf 7969624018563054534664) (lf 1925349) (lf 1925349))) (node (node (lf 13422895236) (lf 3482023) (lf 1062977067757174888) (lf 13422895236)) (node (lf 131403384938639) (lf 1080976068271767592) (lf 131403384938639) (lf 131403384938639)) (node (lf 1044953874296258696) (lf 101164465217548) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 132506789388489) (lf 9003074032256896827400) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 14161436819) (lf 12080930868) (lf 14161436819) (lf 14161436819)) (node (lf 134702591025317) (lf 819750794927980590) (lf 134702591025317) (lf 134702591025317)) (node (lf 102762974726248130400518164) (lf 101165472858134) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 7584194665) (lf 9076473702282449567758) (lf 7584194665) (lf 7584194665))) (node (node (lf 12684861581) (lf 8855220867485170778140) (lf 12684861581) (lf 12684861581)) (node (lf 1548349) (lf 116560447045686) (lf 1548349) (lf 1548349)) (node (lf 123159866687688) (lf 1098975076504469552) (lf 123159866687688) (lf 123159866687688)) (node (lf 2056315) (lf 6493992586751244533782) (lf 2056315) (lf 2056315)))) (node (node (node (lf 2483200005) (lf 3350935) (lf 1062950678270148646) (lf 2483200005)) (node (lf 11611234443) (lf 138549069316126) (lf 11611234443) (lf 11611234443)) (node (lf 98530627489893313900199942) (lf 131955757547606) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7852597349) (lf 8559964864919107715080) (lf 7852597349) (lf 7852597349))) (node (node (lf 42334217805837) (lf 13086556195) (lf 8560262136579375169606) (lf 42334217805837)) (node (lf 7583703087) (lf 1080987063388209192) (lf 7583703087) (lf 7583703087)) (node (lf 130306960629957) (lf 1098963530625744908) (lf 130306960629957) (lf 130306960629957)) (node (lf 68726792478797) (lf 828744804203675660) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 117110136348821) (lf 13423370312) (lf 117110136348821) (lf 117110136348821)) (node (lf 11437512784544503578646) (lf 7822338317239982850094) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 9003002017000365523092) (lf 138001058660388) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 7986896947) (lf 8781397854696597929998) (lf 7986896947) (lf 7986896947))) (node (node (lf 15100797085) (lf 1008892084881047580) (lf 15100797085) (lf 15100797085)) (node (lf 12685058205) (lf 1135012667535769664) (lf 12685058205) (lf 12685058205)) (node (lf 1827019) (lf 138005219573878) (lf 1827019) (lf 1827019)) (node (lf 16980517057) (lf 891813891356016662) (lf 16980517057) (lf 16980517057)))) (node (node (node (lf 1543577607) (lf 3227975) (lf 1062950678941237296) (lf 1543577607)) (node (lf 95119232770189) (lf 954858784151683112) (lf 95119232770189) (lf 95119232770189)) (node (lf 57729259987013) (lf 747682759421771784) (lf 57729259987013) (lf 57729259987013)) (node (lf 16443547845) (lf 8707610875103090622472) (lf 16443547845) (lf 16443547845))) (node (node (lf 3154239499) (lf 954849988058832926) (lf 3154239499) (lf 3154239499)) (node (lf 105564995961004) (lf 100067101294636) (lf 105564995961004) (lf 105564995961004)) (node (lf 647241) (lf 1130511268139532302) (lf 647241) (lf 647241)) (node (lf 139104396091597) (lf 828753600296828940) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 100615985488007) (lf 639043) (lf 100615985488007) (lf 100615985488007)) (node (lf 9076653869361651925158) (lf 123156980039726) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 135804116164807) (lf 792724804284579878) (lf 135804116164807) (lf 135804116164807)) (node (lf 139104664576181) (lf 8560262105793049591822) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 1351717) (lf 918821190502776862) (lf 1351717) (lf 1351717)) (node (lf 12819292335) (lf 8855355999663247949896) (lf 12819292335) (lf 12819292335)) (node (lf 8389369933) (lf 1130531063107223622) (lf 8389369933) (lf 8389369933)) (node (lf 3416479) (lf 7231871364596804927524) (lf 3416479) (lf 3416479)))) (node (node (node (lf 11208417415) (lf 3375457) (lf 8781713125362212110384) (lf 11208417415)) (node (lf 61026184060967) (lf 105558351282216) (lf 61026184060967) (lf 61026184060967)) (node (lf 7047028745) (lf 1071941932593037320) (lf 7047028745) (lf 7047028745)) (node (lf 16577798375) (lf 1107986672530669576) (lf 16577798375) (lf 16577798375))) (node (node (lf 122893) (lf 1335336) (lf 122893) (lf 122893)) (node (lf 1482805) (lf 112161729380396) (lf 1482805) (lf 1482805)) (node (lf 14295916691) (lf 792718756500865044) (lf 14295916691) (lf 14295916691)) (node (lf 110620845065368920025317422) (lf 8560181039900245147660) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 153937533648904) (lf 9297870667660967264284) (lf 153937533648904) (lf 153937533648904)) (node (lf 1564861) (lf 116560312827956) (lf 1564861) (lf 1564861)) (node (lf 6510288983) (lf 101166881308699) (lf 6510288983) (lf 6510288983)) (node (lf 135805995245751) (lf 9076536755975767752724) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 30239321546759) (lf 95668115193886) (lf 30239321546759) (lf 30239321546759)) (node (lf 12953526449) (lf 131954818023496) (lf 12953526449) (lf 12953526449)) (node (lf 6376054863) (lf 1130537662458789992) (lf 6376054863) (lf 6376054863)) (node (lf 3522845) (lf 882806693040783396) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 1335435) (lf 3359023) (lf 9003056033251550101540) (lf 1335435)) (node (lf 57727112241161) (lf 1008893184392675358) (lf 57727112241161) (lf 57727112241161)) (node (lf 125908377215173) (lf 1080987063388209230) (lf 125908377215173) (lf 125908377215173)) (node (lf 1925351) (lf 6124958618387998687240) (lf 1925351) (lf 1925351))) (node (node (lf 13624254603) (lf 3449251) (lf 1071986466035187820) (lf 13624254603)) (node (lf 8781442908838841073806) (lf 117653516173352) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 15772262603) (lf 882790748511567884) (lf 15772262603) (lf 15772262603)) (node (lf 131957033582792) (lf 6493893502061884063756) (lf 131957033582792) (lf 131957033582792))) (node (node (lf 5704425491) (lf 954868679756505152) (lf 5704425491) (lf 5704425491)) (node (lf 6936804533563976614036) (lf 7527136368864564609070) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 117112149942421) (lf 972862741730230294) (lf 117112149942421) (lf 117112149942421)) (node (lf 132507192107241) (lf 7231862345302922264590) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 10551816850382935736334) (lf 100066027552796) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 8389140541) (lf 123157516910646) (lf 8389140541) (lf 8389140541)) (node (lf 1007709) (lf 138001864130628) (lf 1007709) (lf 1007709)) (node (lf 2056427) (lf 8560027923010472411158) (lf 2056427) (lf 2056427)))) (node (node (node (lf 10000343173) (lf 3473729) (lf 7969885243834116915238) (lf 10000343173)) (node (lf 15771984011) (lf 900814488306286632) (lf 15771984011) (lf 15771984011)) (node (lf 127008023060679) (lf 138554572243056) (lf 127008023060679) (lf 127008023060679)) (node (lf 7315693637) (lf 6493992579054663139336) (lf 7315693637) (lf 7315693637))) (node (node (lf 95118293049477) (lf 864780749122306076) (lf 9076861042636729712710) (lf 95118293049477)) (node (lf 4362477613) (lf 16912449576) (lf 4362477613) (lf 4362477613)) (node (lf 1062970472097464516) (lf 1130485979371716622) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 68726792233005) (lf 6125057699778824273932) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 954862087519248530) (lf 1008918479804039244) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 105015777091751) (lf 112161863598126) (lf 105015777091751) (lf 105015777091751)) (node (lf 48934106488855) (lf 1130512369127571492) (lf 48934106488855) (lf 48934106488855)) (node (lf 16577880275) (lf 8560081961807954444302) (lf 16577880275) (lf 16577880275))) (node (node (lf 15033680028) (lf 8265096193911231774748) (lf 15033680028) (lf 15033680028)) (node (lf 16980091037) (lf 9298113881832055013440) (lf 16980091037) (lf 16980091037)) (node (lf 2056403) (lf 1130522266879852612) (lf 2056403) (lf 2056403)) (node (lf 16913400000) (lf 1071957876451164182) (lf 16913400000) (lf 16913400000)))) (node (node (node (lf 2617368583) (lf 3211601) (lf 7969876242132420296752) (lf 2617368583)) (node (lf 130304007577765) (lf 11677319208) (lf 130304007577765) (lf 130304007577765)) (node (lf 4899528713) (lf 101165472743432) (lf 4899528713) (lf 4899528713)) (node (lf 1892455) (lf 7305703361494888349704) (lf 1892455) (lf 1892455))) (node (node (lf 5301985295) (lf 94568939094056) (lf 5301985295) (lf 5301985295)) (node (lf 131954281685164) (lf 8265006130714777223212) (lf 131954281685164) (lf 131954281685164)) (node (lf 630857) (lf 1044920335231418382) (lf 630857) (lf 630857)) (node (lf 139104127590573) (lf 7305703363693911605260) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 819742003734659206) (lf 14362632278) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 9076653868811560468630) (lf 864790089736650804) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 122609976533143) (lf 882796796832153638) (lf 122609976533143) (lf 122609976533143)) (node (lf 139104664330421) (lf 9076861011850404134926) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 88255274414894044026257412) (lf 1080950779504033822) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1441187619047702576) (lf 963880277192065096) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 15101305037) (lf 1130534361642156102) (lf 15101305037) (lf 15101305037)) (node (lf 3383707) (lf 8707610890496253411364) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1122313) (lf 3514795) (lf 1044942878038360132) (lf 1122313)) (node (lf 97318524510375) (lf 1135012667535654952) (lf 97318524510375) (lf 97318524510375)) (node (lf 110514274869385) (lf 1107970729612066824) (lf 110514274869385) (lf 110514274869385)) (node (lf 16040911047) (lf 8707745983091911983112) (lf 16040911047) (lf 16040911047))) (node (node (lf 3288440841) (lf 864785697394393132) (lf 3288440841) (lf 3288440841)) (node (lf 11363716799950764785684) (lf 11543363628) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 8929188018558074372242) (lf 1130511268542185492) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 1080995317913796782) (lf 8707908114877520871436) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 1286299) (lf 864776894657396764) (lf 1286299) (lf 1286299)) (node (lf 2056381) (lf 123157382692916) (lf 2056381) (lf 2056381)) (node (lf 729175) (lf 882802294390292528) (lf 729175) (lf 729175)) (node (lf 135805928128694) (lf 882806691967041556) (lf 135805928128694) (lf 135805928128694))) (node (node (lf 88859811120682653817520134) (lf 8264952079822667284510) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 581699) (lf 1080976068271784012) (lf 581699) (lf 581699)) (node (lf 15101321375) (lf 1108015258624950299) (lf 15101321375) (lf 15101321375)) (node (lf 3473695) (lf 1062950678135930916) (lf 3473695) (lf 3473695)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3309861) (lf 7969876235535350530084) (lf 77978150488493595035746308)) (node (lf 127005875298439) (lf 8855256897381701435422) (lf 127005875298439) (lf 127005875298439)) (node (lf 1663171) (lf 117661435084876) (lf 1663171) (lf 1663171)) (node (lf 1843423) (lf 1130538762373087342) (lf 1843423) (lf 1843423))) (node (node (lf 598025) (lf 3211625) (lf 1071965575314260038) (lf 598025)) (node (lf 105015240155279) (lf 1008916274136809512) (lf 105015240155279) (lf 105015240155279)) (node (lf 119310502109321) (lf 1130485979237498892) (lf 119310502109321) (lf 119310502109321)) (node (lf 9076870068535266164902) (lf 8781623031379431981064) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 1543675923) (lf 1080958479508570156) (lf 1543675923) (lf 1543675923)) (node (lf 99517816152213) (lf 9298167914032467279916) (lf 99517816152213) (lf 99517816152213)) (node (lf 64327403610133) (lf 1130534358286712852) (lf 64327403610133) (lf 64327403610133)) (node (lf 1974385) (lf 9002677718788222386190) (lf 1974385) (lf 1974385))) (node (node (lf 10478020865789331144716) (lf 1134992876326158364) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 1466539) (lf 7896125297933001785398) (lf 1466539) (lf 1466539)) (node (lf 729161) (lf 1130522265537675312) (lf 729161) (lf 729161)) (node (lf 7986913369) (lf 1071957876316946452) (lf 7986913369) (lf 7986913369)))) (node (node (node (lf 872488965) (lf 3424565) (lf 7305703377987562766374) (lf 872488965)) (node (lf 10920688686960707141640) (lf 116558836432926) (lf 10920688686960707141640) (lf 10920688686960707141640)) (node (lf 7822338331541218279556) (lf 8855401042256591503444) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1925315) (lf 8707502788712033533960) (lf 1925315) (lf 1925315))) (node (node (lf 1155085) (lf 3391869) (lf 8560181070686570725444) (lf 1155085)) (node (lf 26941189365801) (lf 1008922871206674472) (lf 26941189365801) (lf 26941189365801)) (node (lf 7315497029) (lf 1130522263121756172) (lf 7315497029) (lf 7315497029)) (node (lf 15906726091) (lf 6051198665889813790732) (lf 15906726091) (lf 15906726091))) (node (node (lf 5704687637) (lf 12885450816) (lf 5704687637) (lf 5704687637)) (node (lf 9002857885867424645268) (lf 105564793733166) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 134705007206597) (lf 1130534358420930582) (lf 134705007206597) (lf 134705007206597)) (node (lf 16175194289) (lf 8781388847497343172622) (lf 16175194289) (lf 16175194289))) (node (node (lf 12819095703) (lf 105563585773596) (lf 12819095703) (lf 12819095703)) (node (lf 8389107757) (lf 109964048269376) (lf 8389107757) (lf 8389107757)) (node (lf 104576584825608356753915930) (lf 127555698122856) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 14020088513050138345532) (lf 828753600967917590) (lf 14020088513050138345532) (lf 14020088513050138345532)))) (node (node (node (lf 13221601413) (lf 3195205) (lf 8707908129171172032550) (lf 13221601413)) (node (lf 59926672416781) (lf 1008900880973791272) (lf 59926672416781) (lf 59926672416781)) (node (lf 963880284776317062) (lf 1130481580922486792) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 15906709733) (lf 8707601867903835865096) (lf 15906709733) (lf 15906709733))) (node (node (lf 918820095354028164) (lf 1134996726765027356) (lf 9076861052532334362712) (lf 918820095354028164)) (node (lf 7583703081) (lf 8264925065921484406828) (lf 7583703081) (lf 7583703081)) (node (lf 1062970472097415308) (lf 792718756098211854) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 132507057873069) (lf 7969732107153134878732) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 5838725143) (lf 116561319460942) (lf 5838725143) (lf 5838725143)) (node (lf 135802102669463) (lf 11677581358) (lf 135802102669463) (lf 135802102669463)) (node (lf 119311441748167) (lf 1062939682415673380) (lf 119311441748167) (lf 119311441748167)) (node (lf 8389566579) (lf 1071957875914293262) (lf 8389566579) (lf 8389566579))) (node (node (lf 319523) (lf 9298167905236374257692) (lf 319523) (lf 319523)) (node (lf 4362592287) (lf 123158187999296) (lf 4362592287) (lf 4362592287)) (node (lf 1810525) (lf 1071964473856475204) (lf 1810525) (lf 1810525)) (node (lf 3187075) (lf 8707745990788493377558) (lf 3187075) (lf 3187075)))) (node (node (node (lf 9597689991) (lf 3359063) (lf 8707836077074692112432) (lf 9597689991)) (node (lf 8707709976289488486564) (lf 1008905279020367912) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 7047028805) (lf 1130512367248523272) (lf 7047028805) (lf 7047028805)) (node (lf 7986864231) (lf 882806691161735176) (lf 7986864231) (lf 7986864231))) (node (node (lf 86871016292486) (lf 112163272884264) (lf 86871016292486) (lf 86871016292486)) (node (lf 12282405043) (lf 900814488709169196) (lf 12282405043) (lf 12282405043)) (node (lf 925769) (lf 1130534357884059662) (lf 925769) (lf 925769)) (node (lf 8855504637150434525356) (lf 972878683977744396) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 7896026205551422750854) (lf 16107044931) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 12886417590) (lf 8265042163909842763828) (lf 12886417590) (lf 12886417590)) (node (lf 9076798002144061571222) (lf 1130531060959739942) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1103514964915290292) (lf 6493992585651732906004) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 1026919682631049378) (lf 94568603549726) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 175926223011888) (lf 8265096218100487585864) (lf 175926223011888) (lf 175926223011888)) (node (lf 14832803997) (lf 1130533263338471512) (lf 14832803997) (lf 14832803997)) (node (lf 3424537) (lf 7305703376888051138596) (lf 3424537) (lf 3424537))))) (node (node (node (node (lf 1335429) (lf 3227943) (lf 8707755005684329529380) (lf 1335429)) (node (lf 1035927981061849222) (lf 900806792127774750) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 97926090784102505085681668) (lf 138552156323916) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 876645) (lf 5534653800828964536328) (lf 876645) (lf 876645))) (node (node (lf 109960357789828) (lf 3244399) (lf 1071975470918910040) (lf 109960357789828)) (node (lf 131403384971431) (lf 112155421147176) (lf 131403384971431) (lf 131403384971431)) (node (lf 972888033719779464) (lf 1130494775330652172) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 7047028777) (lf 8781695088973470040072) (lf 7047028777) (lf 7047028777))) (node (node (lf 14161191059) (lf 11678277678) (lf 14161191059) (lf 14161191059)) (node (lf 103916265447573) (lf 7822230230848925761582) (lf 103916265447573) (lf 103916265447573)) (node (lf 102762089264516544363790356) (lf 792718756635082774) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 7584211049) (lf 7305586271203111387150) (lf 7584211049) (lf 7584211049))) (node (node (lf 10537312397) (lf 94568469331996) (lf 10537312397) (lf 10537312397)) (node (lf 2056363) (lf 1008906378532208694) (lf 2056363) (lf 2056363)) (node (lf 123709622493385) (lf 1130533260654116912) (lf 123709622493385) (lf 123709622493385)) (node (lf 206716105818200) (lf 8707908119275567382548) (lf 206716105818200) (lf 206716105818200)))) (node (node (node (lf 1409392645) (lf 3359035) (lf 891813892429758502) (lf 1409392645)) (node (lf 1400875) (lf 123155906297886) (lf 1400875) (lf 1400875)) (node (lf 1630279) (lf 131955623329876) (lf 1630279) (lf 1630279)) (node (lf 8929278100447367282850) (lf 6493929528659879837704) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 3020136461) (lf 3506557) (lf 9076770969544670511172) (lf 3020136461)) (node (lf 35737416622121) (lf 1008923970718318632) (lf 35737416622121) (lf 35737416622121)) (node (lf 130305886871749) (lf 1130533258238197772) (lf 130305886871749) (lf 130305886871749)) (node (lf 15772246187) (lf 6051207673089068548108) (lf 15772246187) (lf 15772246187))) (node (node (lf 117110136283283) (lf 109964249645128) (lf 117110136283283) (lf 117110136283283)) (node (lf 65425170161703) (lf 7896107279136445759534) (lf 65425170161703) (lf 65425170161703)) (node (lf 8117540287063797563540) (lf 792723704772952100) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 16175145137) (lf 828753600431046670) (lf 16175145137) (lf 16175145137))) (node (node (lf 105014031999119) (lf 8265060165114212745244) (lf 105014031999119) (lf 105014031999119)) (node (lf 12953559197) (lf 112163071557696) (lf 12953559197) (lf 12953559197)) (node (lf 2056413) (lf 138004682702958) (lf 2056413) (lf 2056413)) (node (lf 16980484285) (lf 8781442895090918227990) (lf 16980484285) (lf 16980484285)))) (node (node (node (lf 7231862348606289805445) (lf 3342661) (lf 891813893100847152) (lf 7231862348606289805445)) (node (lf 90673421238059478307651596) (lf 864786790262095912) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1646665) (lf 1130485978969063432) (lf 1646665) (lf 1646665)) (node (lf 16443613413) (lf 7231871349203642138632) (lf 16443613413) (lf 16443613413))) (node (node (lf 918828892453707908) (lf 878296495940796446) (lf 9076897092324469669996) (lf 918828892453707908)) (node (lf 132503030849709) (lf 7822230229749414133804) (lf 132503030849709) (lf 132503030849709)) (node (lf 61028197523471) (lf 101164600221710) (lf 61028197523471) (lf 61028197523471)) (node (lf 139104396091621) (lf 9002749775282748817420) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 100615985488019) (lf 138551552344142) (lf 100615985488019) (lf 100615985488019)) (node (lf 135802505322663) (lf 8855401021365870575662) (lf 135802505322663) (lf 135802505322663)) (node (lf 135804250415303) (lf 1098968479434702884) (lf 135804250415303) (lf 135804250415303)) (node (lf 7852433461) (lf 7969885230639977381902) (lf 7852433461) (lf 7852433461))) (node (node (lf 1368227) (lf 783713199668396062) (lf 1368227) (lf 1368227)) (node (lf 12953575607) (lf 918844280381472840) (lf 12953575607) (lf 12953575607)) (node (lf 6510321693) (lf 972886381565771846) (lf 6510321693) (lf 6510321693)) (node (lf 3293443) (lf 9076861016248450646038) (lf 3293443) (lf 3293443)))) (node (node (node (lf 10134610055) (lf 3440987) (lf 8707908134668730171440) (lf 10134610055)) (node (lf 8707709976289488437388) (lf 1008906378532012072) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 57729259970569) (lf 1130531058946473992) (lf 57729259970569) (lf 57729259970569)) (node (lf 7986798631) (lf 1062950676256882696) (lf 7986798631) (lf 7986798631))) (node (node (lf 783713206178758790) (lf 131954482479144) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 16308953267) (lf 7896125292435443646508) (lf 16308953267) (lf 16308953267)) (node (lf 5839167571) (lf 738675560972320788) (lf 5839167571) (lf 5839167571)) (node (lf 1957999) (lf 1098979473544347660) (lf 1957999) (lf 1957999))) (node (node (lf 5972860937) (lf 6641539521041959993372) (lf 5972860937) (lf 5972860937)) (node (lf 516139) (lf 1008905279020580916) (lf 516139) (lf 516139)) (node (lf 1777753) (lf 1130534359494672422) (lf 1777753) (lf 1777753)) (node (lf 7986798647) (lf 7969732111551181389844) (lf 7986798647) (lf 7986798647))) (node (node (lf 1368103) (lf 7895990176750040891422) (lf 1368103) (lf 1368103)) (node (lf 12953559217) (lf 117661166649416) (lf 12953559217) (lf 12953559217)) (node (lf 6510338135) (lf 1130533264412213352) (lf 6510338135) (lf 6510338135)) (node (lf 3440925) (lf 8781442902787499622436) (lf 3440925) (lf 3440925))))) (node (node (node (node (lf 1335431) (lf 3375405) (lf 8707836070477622345764) (lf 1335431)) (node (lf 57727112241189) (lf 112160789856286) (lf 57727112241189) (lf 57727112241189)) (node (lf 117111747322053) (lf 14227767374) (lf 117111747322053) (lf 117111747322053)) (node (lf 1990885) (lf 8559919828922833928200) (lf 1990885) (lf 1990885))) (node (node (lf 1006739467) (lf 3252619) (lf 1071984267011932264) (lf 1006739467)) (node (lf 131404458745999) (lf 1135019264605519912) (lf 131404458745999) (lf 131404458745999)) (node (lf 1044953874296242312) (lf 101165472776204) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 1080992019110461640) (lf 9076861008551869251592) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 7748434236364146507923) (lf 12080144436) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 134702591025301) (lf 7822239238048180518958) (lf 134702591025301) (lf 134702591025301)) (node (lf 119311307530437) (lf 101165137092630) (lf 119311307530437) (lf 119311307530437)) (node (lf 62129722695729) (lf 6125057700878335901710) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 121506572181645) (lf 95667980976156) (lf 121506572181645) (lf 121506572181645)) (node (lf 4362575925) (lf 8855401025763917086774) (lf 4362575925) (lf 4362575925)) (node (lf 123159866671304) (lf 1130537658700693552) (lf 123159866671304) (lf 123159866671304)) (node (lf 1024123) (lf 828752501456273430) (lf 1024123) (lf 1024123)))) (node (node (node (lf 4630683653) (lf 3375425) (lf 1071957877524906022) (lf 4630683653)) (node (lf 15772000427) (lf 783720896249823272) (lf 15772000427) (lf 15772000427)) (node (lf 98531217785703672605851654) (lf 138552827412566) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7047258181) (lf 8707538817509052563464) (lf 7047258181) (lf 7047258181))) (node (node (lf 95118293049483) (lf 89620666974236) (lf 8781623065464292442182) (lf 95118293049483)) (node (lf 35737416605737) (lf 1135030259721961512) (lf 35737416605737) (lf 35737416605737)) (node (lf 121509793800333) (lf 1130537656284774412) (lf 121509793800333) (lf 121509793800333)) (node (lf 68727060930637) (lf 7969669056758351577100) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 117110136283269) (lf 112155421147171) (lf 117110136283269) (lf 117110136283269)) (node (lf 101717107957927) (lf 7896125293534955274286) (lf 101717107957927) (lf 101717107957927)) (node (lf 9003002018649834291348) (lf 882795697320525860) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 16577896691) (lf 828759097989267470) (lf 16577896691) (lf 16577896691))) (node (node (lf 15101075615) (lf 1080949679992717340) (lf 15101075615) (lf 15101075615)) (node (lf 16980091061) (lf 12885540928) (lf 16980091061) (lf 16980091061)) (node (lf 2056415) (lf 891820488761327684) (lf 2056415) (lf 2056415)) (node (lf 16980385985) (lf 972878684648833046) (lf 16980385985) (lf 16980385985)))) (node (node (node (lf 2617319431) (lf 3293511) (lf 1071957878195994672) (lf 2617319431)) (node (lf 130303739125925) (lf 963865983540641832) (lf 130303739125925) (lf 130303739125925)) (node (lf 40136939708425) (lf 1130494775062216712) (lf 40136939708425) (lf 40136939708425)) (node (lf 16443547813) (lf 9002758780282980319240) (lf 16443547813) (lf 16443547813))) (node (node (lf 2080497671) (lf 1134996726899245086) (lf 2080497671) (lf 2080497671)) (node (lf 131953275027628) (lf 7527136367765052981292) (lf 131953275027628) (lf 131953275027628)) (node (lf 7584096335) (lf 891797947900542990) (lf 7584096335) (lf 7584096335)) (node (lf 139104396091565) (lf 7305658327697637818380) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 118208171532423) (lf 1597518) (lf 118208171532423) (lf 118208171532423)) (node (lf 9076653869361651925142) (lf 131953073193006) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 118211661586583) (lf 1130500274633703462) (lf 118211661586583) (lf 118211661586583)) (node (lf 134706483601589) (lf 8781623034677966864398) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 29140078370853) (lf 86866653413406) (lf 29140078370853) (lf 29140078370853)) (node (lf 12819292319) (lf 9298077857433082495048) (lf 12819292319) (lf 12819292319)) (node (lf 6241755165) (lf 1062958374113345606) (lf 6241755165) (lf 6241755165)) (node (lf 3449251) (lf 7305658340891777351716) (lf 3449251) (lf 3449251)))) (node (node (node (lf 13355901063) (lf 3408225) (lf 9076861030542101807152) (lf 13355901063)) (node (lf 61026184060943) (lf 954868679756480552) (lf 61026184060943) (lf 61026184060943)) (node (lf 57730333745161) (lf 1130534357481406472) (lf 57730333745161) (lf 57730333745161)) (node (lf 15638257863) (lf 7305793433487435923464) (lf 15638257863) (lf 15638257863))) (node (node (lf 3288457225) (lf 783720904101576748) (lf 3288457225) (lf 3288457225)) (node (lf 64324987297813) (lf 954857684640317484) (lf 64324987297813) (lf 64324987297813)) (node (lf 16309215443) (lf 1130500273425743892) (lf 16309215443) (lf 16309215443)) (node (lf 132507192090799) (lf 8707754992490189996044) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 153937533632520) (lf 86871887822876) (lf 153937533632520) (lf 153937533632520)) (node (lf 1548467) (lf 117659824472116) (lf 1548467) (lf 1548467)) (node (lf 6510288983) (lf 101166882185264) (lf 6510288983) (lf 6510288983)) (node (lf 135805189939383) (lf 828753600833699860) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 30239724199943) (lf 6715425577628246376478) (lf 30239724199943) (lf 30239724199943)) (node (lf 1581241) (lf 138551887888456) (lf 1581241) (lf 1581241)) (node (lf 6376054815) (lf 1130538761970434152) (lf 6376054815) (lf 6376054815)) (node (lf 3359007) (lf 891813892295540772) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 1335443) (lf 3244337) (lf 8781713118765142343716) (lf 1335443)) (node (lf 26940786647049) (lf 1080950779504345118) (lf 26940786647049) (lf 26940786647049)) (node (lf 117111478853765) (lf 15033172046) (lf 117111478853765) (lf 117111478853765)) (node (lf 1990887) (lf 6493893499862860808200) (lf 1990887) (lf 1990887))) (node (node (lf 11476787339) (lf 3539321) (lf 1108015263054217324) (lf 11476787339)) (node (lf 8781505959783715651726) (lf 123151745400872) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 13758980235) (lf 1130511268005314572) (lf 13758980235) (lf 13758980235)) (node (lf 131957033566408) (lf 828740406157099020) (lf 131957033566408) (lf 131957033566408))) (node (node (lf 1946329093) (lf 963875879145463872) (lf 1946329093) (lf 1946329093)) (node (lf 9002857885867424759972) (lf 7822284274044454305838) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 134705007239381) (lf 1044920335768289302) (lf 134705007239381) (lf 134705007239381)) (node (lf 16175194349) (lf 7305649321597894688782) (lf 16175194349) (lf 16175194349))) (node (node (lf 10551960965571011592206) (lf 864776895597117468) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 4094074925) (lf 9298239977124063477814) (lf 4094074925) (lf 4094074925)) (node (lf 761883) (lf 108864000450630) (lf 761883) (lf 761883)) (node (lf 2072701) (lf 8707601875600417259542) (lf 2072701) (lf 2072701)))) (node (node (node (lf 11074084997) (lf 3506497) (lf 8560262118987189125158) (lf 11074084997)) (node (lf 8633859947400709554314) (lf 918828887084204072) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 118210990497927) (lf 137997836312584) (lf 118210990497927) (lf 118210990497927)) (node (lf 7315693605) (lf 828752500516749320) (lf 7315693605) (lf 7315693605))) (node (node (lf 112710479093893) (lf 918841536836894748) (lf 8707908156658962727000) (lf 112710479093893)) (node (lf 62126769446957) (lf 7084333445201925619756) (lf 62126769446957) (lf 62126769446957)) (node (lf 990904631520952460) (lf 738675560569667598) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 110016824881924623630630988) (lf 6493992581253686394892) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 954862087049461892) (lf 1080976073842098252) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 105015777091735) (lf 954858784151945262) (lf 105015777091735) (lf 105015777091735)) (node (lf 65426915254295) (lf 972867689868099620) (lf 65426915254295) (lf 65426915254295)) (node (lf 16577880243) (lf 882806691564388366) (lf 16577880243) (lf 16577880243))) (node (node (lf 123158188507292) (lf 9298113862040845713436) (lf 123158188507292) (lf 123158188507292)) (node (lf 9298023808193998979228) (lf 116561118134336) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 1728667) (lf 1044942876092203076) (lf 1728667) (lf 1728667)) (node (lf 16913268928) (lf 1098979474215436310) (lf 16913268928) (lf 16913268928)))) (node (node (node (lf 4764852231) (lf 3244369) (lf 7969885249331675054128) (lf 4764852231)) (node (lf 103915728511117) (lf 864790088797028392) (lf 103915728511117) (lf 103915728511117)) (node (lf 57730333745223) (lf 138001058430984) (lf 57730333745223) (lf 57730333745223)) (node (lf 7449944167) (lf 7969786148149640167432) (lf 7449944167) (lf 7449944167))) (node (node (lf 43433863667727) (lf 98966985670696) (lf 43433863667727) (lf 43433863667727)) (node (lf 1466419) (lf 8855301941074556616748) (lf 1466419) (lf 1466419)) (node (lf 7584096333) (lf 1130531059349127182) (lf 7584096333) (lf 7584096333)) (node (lf 130307497500845) (lf 7969786150348663422988) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 963857191810515078) (lf 15033720928) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 106115288719541) (lf 7822284277342989189172) (lf 106115288719541) (lf 106115288719541)) (node (lf 135804653068439) (lf 1130511269750145062) (lf 135804653068439) (lf 135804653068439)) (node (lf 134705544077493) (lf 6051207677487115059220) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 99517413499013) (lf 1134993975837786142) (lf 99517413499013) (lf 99517413499013)) (node (lf 1441187619047702576) (lf 1008916274136858696) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 16980386013) (lf 1130537660177088582) (lf 16980386013) (lf 16980386013)) (node (lf 3408145) (lf 9002758795676143108132) (lf 3408145) (lf 3408145)))) (node (node (node (lf 2751537159) (lf 3539297) (lf 1062957276547874884) (lf 2751537159)) (node (lf 97318524510351) (lf 12885426216) (lf 97318524510351) (lf 97318524510351)) (node (lf 128107668906183) (lf 1130538755527983112) (lf 128107668906183) (lf 128107668906183)) (node (lf 16040911015) (lf 7969885227341442498568) (lf 16040911015) (lf 16040911015))) (node (node (lf 106505) (lf 918828892922937388) (lf 106505) (lf 106505)) (node (lf 11363716799950764670996) (lf 8265096202707324796972) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 1744981) (lf 1130512368053829652) (lf 1744981) (lf 1744981)) (node (lf 1080995317913796782) (lf 8781713105571002810380) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 1302683) (lf 918820090991149084) (lf 1302683) (lf 1302683)) (node (lf 1564851) (lf 131953475846196) (lf 1564851) (lf 1564851)) (node (lf 6510288981) (lf 1130511270421233712) (lf 6510288981) (lf 6510288981)) (node (lf 1112522164304265398) (lf 891813891221798932) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 88859811120685952352403462) (lf 9297969747952281223198) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 614467) (lf 1135019264605536332) (lf 614467) (lf 614467)) (node (lf 14967038111) (lf 1108015261108060268) (lf 14967038111) (lf 14967038111)) (node (lf 3490079) (lf 1071957877390688292) (lf 3490079) (lf 3490079)))))) (node (node (node (node (node (lf 1106053) (lf 3326245) (lf 8560172045895129923620) (lf 1106053)) (node (lf 819750800901554310) (lf 9297978755151535980574) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1728707) (lf 8855446073854818779212) (lf 1728707) (lf 1728707)) (node (lf 15101305049) (lf 1130538762775740532) (lf 15101305049) (lf 15101305049))) (node (node (lf 4899282953) (lf 3244397) (lf 1107994372333289542) (lf 4899282953)) (node (lf 131404458762415) (lf 1080973869248479272) (lf 131404458762415) (lf 131404458762415)) (node (lf 128106595131529) (lf 738675560435449868) (lf 128106595131529) (lf 128106595131529)) (node (lf 1908841) (lf 9002983960264349253640) (lf 1908841) (lf 1908841))) (node (node (lf 3422724115) (lf 1135001675037114412) (lf 3422724115) (lf 3422724115)) (node (lf 134702322573477) (lf 123156845821996) (lf 134702322573477) (lf 134702322573477)) (node (lf 51132995510293) (lf 1130537656821645332) (lf 51132995510293) (lf 51132995510293)) (node (lf 62129856946281) (lf 6051207674188580175886) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 10478164980977407000588) (lf 10469310492) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1466523) (lf 8265060179407863906358) (lf 1466523) (lf 1466523)) (node (lf 123709622509781) (lf 1044931880975925296) (lf 123709622509781) (lf 123709622509781)) (node (lf 7986815065) (lf 1098979474081218580) (lf 7986815065) (lf 7986815065)))) (node (node (node (lf 1409359877) (lf 3522869) (lf 7969786164642314584102) (lf 1409359877)) (node (lf 10920940888539839889416) (lf 8855401012569777553438) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 8412634141899923931268) (lf 117661971955796) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1925283) (lf 6493920521460625080328) (lf 1925283) (lf 1925283))) (node (node (lf 1946263563) (lf 3416479) (lf 9076689904751377694788) (lf 1946263563)) (node (lf 35737416622125) (lf 1080980466318344232) (lf 35737416622125) (lf 35737416622125)) (node (lf 5167947789) (lf 1044920335097200652) (lf 5167947789) (lf 5167947789)) (node (lf 15906726059) (lf 6493920523659648335884) (lf 15906726059) (lf 15906726059))) (node (node (lf 46732801187861) (lf 918844280247222307) (lf 46732801187861) (lf 46732801187861)) (node (lf 1499191) (lf 7527172397661583638574) (lf 1499191) (lf 1499191)) (node (lf 121510330671253) (lf 1107970730551590934) (lf 121510330671253) (lf 121510330671253)) (node (lf 16175177961) (lf 9002749776382260445198) (lf 16175177961) (lf 16175177961))) (node (node (lf 14966579351) (lf 7527172387765978988572) (lf 14966579351) (lf 14966579351)) (node (lf 8389107741) (lf 7822338327135587500096) (lf 8389107741) (lf 8389107741)) (node (lf 1827037) (lf 138004280049768) (lf 1827037) (lf 1827037)) (node (lf 114852565098911132447113276) (lf 7969741119849947774998) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 11074183301) (lf 3227973) (lf 9003056034351061729318) (lf 11074183301)) (node (lf 59926403915789) (lf 1080958476085461032) (lf 59926403915789) (lf 59926403915789)) (node (lf 1035937878814244998) (lf 698139315229851656) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 16443580645) (lf 9002749773083725561864) (lf 16443580645) (lf 16443580645))) (node (node (lf 918828891447050372) (lf 10940022812) (lf 8781713156148537688168) (lf 918828891447050372)) (node (lf 7583834161) (lf 95669054717996) (lf 7583834161) (lf 7583834161)) (node (lf 7449731143) (lf 1130500273023090702) (lf 7449731143) (lf 7449731143)) (node (lf 139104127639757) (lf 8560027917512914272268) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 5838659591) (lf 117653516173347) (lf 5838659591) (lf 5838659591)) (node (lf 100617327796375) (lf 8855392014166615818286) (lf 100617327796375) (lf 100617327796375)) (node (lf 119311441748119) (lf 1130533259848810532) (lf 119311441748119) (lf 119311441748119)) (node (lf 8389566565) (lf 1098979473678565390) (lf 8389566565) (lf 8389566565))) (node (node (lf 352291) (lf 123155772080156) (lf 352291) (lf 352291)) (node (lf 4228309039) (lf 9298239982621621616704) (lf 4228309039) (lf 4228309039)) (node (lf 6510321749) (lf 1130534361507938372) (lf 6510321749) (lf 6510321749)) (node (lf 3195139) (lf 9076680872263355498518) (lf 3195139) (lf 3195139)))) (node (node (node (lf 10134560903) (lf 3424599) (lf 8781623053369664536624) (lf 10134560903)) (node (lf 8707655931444491223180) (lf 1135006070465789992) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 4899512329) (lf 972862740790706184) (lf 4899512329) (lf 4899512329)) (node (lf 7449927751) (lf 891813890416492552) (lf 7449927751) (lf 7449927751))) (node (node (lf 95667109314694) (lf 13086867496) (lf 95667109314694) (lf 95667109314694)) (node (lf 12148170899) (lf 7822320301741961707564) (lf 12148170899) (lf 12148170899)) (node (lf 925793) (lf 1130537656418992142) (lf 925793) (lf 925793)) (node (lf 9298240007368015970476) (lf 1044936278015803404) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 1543675913) (lf 16912769148) (lf 1543675913) (lf 1543675913)) (node (lf 12886417588) (lf 109963242962996) (lf 12886417588) (lf 12886417588)) (node (lf 9076770979996205891734) (lf 1062940781927301158) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 9298262528114529304756) (lf 828752501322055700) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 1026915284114751620) (lf 7379481342685233922078) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 12953575609) (lf 9298113886230101524552) (lf 12953575609) (lf 12953575609)) (node (lf 16980353229) (lf 1130534362850115672) (lf 16980353229) (lf 16980353229)) (node (lf 3490073) (lf 7969786163542802956324) (lf 3490073) (lf 3490073))))) (node (node (node (node (lf 1597573) (lf 3309863) (lf 9002902910864219226148) (lf 1597573)) (node (lf 8486322024707295297670) (lf 7896107270340352737310) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 97926681079912863791333380) (lf 1008922871206674510) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 106994141370981130044981282) (lf 6493884492663606050824) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 109960357789828) (lf 3285391) (lf 1098997068683182168) (lf 109960357789828)) (node (lf 131403384971407) (lf 954875276826345512) (lf 131403384971407) (lf 131403384971407)) (node (lf 1044945627757707400) (lf 792718755963994124) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 108807456308923179341512744) (lf 9003056017858387312648) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 12013723795) (lf 864790095440904244) (lf 12013723795) (lf 12013723795)) (node (lf 134702859493557) (lf 8264952088618760306734) (lf 134702859493557) (lf 134702859493557)) (node (lf 102762974726248130400632852) (lf 1130500273559961622) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 62129856913457) (lf 7969669057857863204878) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 12684861589) (lf 7895990175650529263644) (lf 12684861589) (lf 12684861589)) (node (lf 2056347) (lf 1135007169977630774) (lf 2056347) (lf 2056347)) (node (lf 123159866687700) (lf 1071953478740197424) (lf 123159866687700) (lf 123159866687700)) (node (lf 206716105719896) (lf 9076861015148939018260) (lf 206716105719896) (lf 206716105719896)))) (node (node (node (lf 2483134469) (lf 3391803) (lf 972878685722574886) (lf 2483134469)) (node (lf 3154485291) (lf 9298239963929923944478) (lf 3154485291) (lf 3154485291)) (node (lf 47834058006599) (lf 138552693194836) (lf 47834058006599) (lf 47834058006599)) (node (lf 1876069) (lf 828744803935240200) (lf 1876069) (lf 1876069))) (node (node (lf 5167620109) (lf 3539325) (lf 8707908145663846449220) (lf 5167620109)) (node (lf 3288719401) (lf 1080981565829988392) (lf 3288719401) (lf 3288719401)) (node (lf 112713566560397) (lf 1071941932861472780) (lf 112713566560397) (lf 112713566560397)) (node (lf 9224444023324234301610) (lf 6124994649384040972300) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 99516339626117) (lf 13422362659) (lf 99516339626117) (lf 99516339626117)) (node (lf 65424633159703) (lf 109962840309806) (lf 65424633159703) (lf 65424633159703)) (node (lf 9003002018649834406036) (lf 1130500274499485732) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1085498367919587504) (lf 7969741115451901263886) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 8191210140077751713934) (lf 9298077833243826683932) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 16980123837) (lf 1008911876090347584) (lf 16980123837) (lf 16980123837)) (node (lf 1810587) (lf 138005085356148) (lf 1810587) (lf 1810587)) (node (lf 9335178535360133824700) (lf 9076590800270807924758) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 1105927) (lf 3162439) (lf 972878686393663536) (lf 1105927)) (node (lf 97318390292645) (lf 900815587817930792) (lf 97318390292645) (lf 97318390292645)) (node (lf 4899528773) (lf 738675560167014408) (lf 4899528773) (lf 4899528773)) (node (lf 15906676933) (lf 7969741112153366380552) (lf 15906676933) (lf 15906676933))) (node (node (lf 1171471) (lf 819744752982736926) (lf 1171471) (lf 1171471)) (node (lf 132504104607919) (lf 8264952087519248678956) (lf 132504104607919) (lf 132504104607919)) (node (lf 6510207053) (lf 138001058480142) (lf 6510207053) (lf 6510207053)) (node (lf 132507057823949) (lf 9076536751577721241612) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 118208171532435) (lf 639011) (lf 118208171532435) (lf 118208171532435)) (node (lf 135801968320663) (lf 117659421818926) (lf 135801968320663) (lf 135801968320663)) (node (lf 119311441649815) (lf 1130537657895387172) (lf 119311441649815) (lf 119311441649815)) (node (lf 68727329169461) (lf 8560181040999756775438) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1400995) (lf 819741997224230942) (lf 1400995) (lf 1400995)) (node (lf 12953575599) (lf 7822338331533634011208) (lf 12953575599) (lf 12953575599)) (node (lf 8389369941) (lf 1130522267014070342) (lf 8389369941) (lf 8389369941)) (node (lf 3326211) (lf 6494001601647080685604) (lf 3326211) (lf 3326211)))) (node (node (node (lf 11208351879) (lf 3539291) (lf 8781695110963702595632) (lf 11208351879)) (node (lf 1433647) (lf 12214255656) (lf 1433647) (lf 1433647)) (node (lf 7047159881) (lf 1062934733338279944) (lf 7047159881) (lf 7047159881)) (node (lf 6912794663) (lf 1071957875511640072) (lf 6912794663) (lf 6912794663))) (node (node (lf 1006739465) (lf 138549404860456) (lf 1006739465) (lf 1006739465)) (node (lf 16308920467) (lf 8855355984270085161004) (lf 16308920467) (lf 16308920467)) (node (lf 14430150867) (lf 1130493676355878932) (lf 14430150867) (lf 14430150867)) (node (lf 62129856700463) (lf 1107986672799105036) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 153933104447496) (lf 6715326497336932417564) (lf 153933104447496) (lf 153933104447496)) (node (lf 417835) (lf 12080234548) (lf 417835) (lf 417835)) (node (lf 53332287348821) (lf 1130537658029604902) (lf 53332287348821) (lf 53332287348821)) (node (lf 7986667575) (lf 8560027921910960783380) (lf 7986667575) (lf 7986667575))) (node (node (lf 30239724216359) (lf 8264925058224903012382) (lf 30239724216359) (lf 30239724216359)) (node (lf 1581245) (lf 9298167929425630068808) (lf 1581245) (lf 1581245)) (node (lf 6510338127) (lf 1071984265065775208) (lf 6510338127) (lf 6510338127)) (node (lf 3473693) (lf 9002803831672416895012) (lf 3473693) (lf 3473693))))) (node (node (node (node (lf 1597575) (lf 3391789) (lf 8781623046772594769956) (lf 1597575)) (node (lf 26940786663433) (lf 954849988058923038) (lf 26940786663433) (lf 26940786663433)) (node (lf 125907840344261) (lf 1080981565829988430) (lf 125907840344261) (lf 125907840344261)) (node (lf 1876163) (lf 8707493781512778776584) (lf 1876163) (lf 1876163))) (node (node (lf 9597722763) (lf 3277175) (lf 1099005864776204392) (lf 9597722763)) (node (lf 7010555477762724118670) (lf 13690830888) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 5302231115) (lf 101164466003980) (lf 5302231115) (lf 5302231115)) (node (lf 131957033582820) (lf 5534662810227242549260) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 1220629) (lf 12215148598) (lf 1220629) (lf 1220629)) (node (lf 103915996881045) (lf 8264961095818015064110) (lf 103915996881045) (lf 103915996881045)) (node (lf 134704738771155) (lf 891797948437413910) (lf 134704738771155) (lf 134704738771155)) (node (lf 7584194609) (lf 6493992582353198022670) (lf 7584194609) (lf 7584194609))) (node (node (lf 8117414155484147122316) (lf 7527082315773431414812) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 4362575917) (lf 117659958689846) (lf 4362575917) (lf 4362575917)) (node (lf 778333) (lf 1107982275759226928) (lf 778333) (lf 778333)) (node (lf 2072827) (lf 7231862349700968775702) (lf 2072827) (lf 2072827)))) (node (node (node (lf 4630814725) (lf 3408193) (lf 1098979475289178150) (lf 4630814725)) (node (lf 11745452171) (lf 810742494416699432) (lf 11745452171) (lf 11745452171)) (node (lf 98531217821732469624815622) (lf 131956428636256) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7047258149) (lf 9076473698983914684424) (lf 7047258149) (lf 7047258149))) (node (node (lf 112710479093899) (lf 878296495806578716) (lf 9076770970644182138950) (lf 112710479093899)) (node (lf 3288703017) (lf 15033172008) (lf 3288703017) (lf 3288703017)) (node (lf 130305886822541) (lf 1130538755796418572) (lf 130305886822541) (lf 130305886822541)) (node (lf 68727060930605) (lf 8559964867118130970636) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 810733704834072708) (lf 112163272900684) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 101717107957911) (lf 8265060175009817395246) (lf 101717107957911) (lf 101717107957911)) (node (lf 1761367) (lf 1130511269615927332) (lf 1761367) (lf 1761367)) (node (lf 16443662547) (lf 7305703364793423233038) (lf 16443662547) (lf 16443662547))) (node (node (lf 15101075613) (lf 1134992876326469660) (lf 15101075613) (lf 15101075613)) (node (lf 12684992669) (lf 8265096213702441074752) (lf 12684992669) (lf 12684992669)) (node (lf 1826971) (lf 1130512371275055172) (lf 1826971) (lf 1826971)) (node (lf 16175079617) (lf 1044936278686892054) (lf 16175079617) (lf 16175079617)))) (node (node (node (lf 4764803079) (lf 3342663) (lf 1098979475960266800) (lf 4764803079)) (node (lf 103915728511141) (lf 1008901980485435432) (lf 103915728511141) (lf 103915728511141)) (node (lf 5973286983) (lf 792718755695558664) (lf 5973286983) (lf 5973286983)) (node (lf 15369543845) (lf 828759097586614280) (lf 15369543845) (lf 15369543845))) (node (node (lf 3154370575) (lf 10940039198) (lf 3154370575) (lf 3154370575)) (node (lf 1080969475564880044) (lf 864785691690139692) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 794703) (lf 1130512367651176462) (lf 794703) (lf 794703)) (node (lf 132507057627309) (lf 7969741114352389636108) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 118209782210711) (lf 14228414548) (lf 118209782210711) (lf 118209782210711)) (node (lf 9076626847213796245654) (lf 138550143057966) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 135804116164759) (lf 101166211096614) (lf 135804116164759) (lf 135804116164759)) (node (lf 139104664461525) (lf 9076770939857856561166) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 88255274378863047984037892) (lf 963857187447570462) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12819226783) (lf 112163608428616) (lf 12819226783) (lf 12819226783)) (node (lf 8389369885) (lf 1130533262130511942) (lf 8389369885) (lf 8389369885)) (node (lf 3514795) (lf 7969741127546529169444) (lf 3514795) (lf 3514795)))) (node (node (node (lf 13356032135) (lf 3440993) (lf 891820490707484740) (lf 13356032135)) (node (lf 61026049777679) (lf 1008911876090232872) (lf 61026049777679) (lf 61026049777679)) (node (lf 119310502125765) (lf 1098963530357309448) (lf 119310502125765) (lf 119310502125765)) (node (lf 15638257831) (lf 7969876220142187741192) (lf 15638257831) (lf 15638257831))) (node (node (lf 122889) (lf 878297596391964716) (lf 122889) (lf 122889)) (node (lf 11363464594523139899412) (lf 1008900880974069804) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 14430134419) (lf 101165472841748) (lf 14430134419) (lf 14430134419)) (node (lf 132507192058031) (lf 8560262104693537964044) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 237595) (lf 774704900767809564) (lf 237595) (lf 237595)) (node (lf 1548459) (lf 8855446060660679245876) (lf 1548459) (lf 1548459)) (node (lf 5973401673) (lf 101166881923120) (lf 5973401673) (lf 5973401673)) (node (lf 135805928259798) (lf 828759098391920660) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 88859811120685952419553314) (lf 7527082316872943042590) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 1581233) (lf 963882476215320652) (lf 1581233) (lf 1581233)) (node (lf 6375989279) (lf 1130534364192292972) (lf 6375989279) (lf 6375989279)) (node (lf 3408159) (lf 972878685588357156) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 1597587) (lf 3162419) (lf 9076861023945032040484) (lf 1597587)) (node (lf 57727649128485) (lf 10603839518) (lf 57727649128485) (lf 57727649128485)) (node (lf 125908377247941) (lf 16107044942) (lf 125908377247941) (lf 125908377247941)) (node (lf 1892547) (lf 828740405888663560) (lf 1892547) (lf 1892547))) (node (node (lf 13624270987) (lf 3187075) (lf 1108016362565845102) (lf 13624270987)) (node (lf 8781505959783715618958) (lf 131948912164904) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 15772246155) (lf 891797947766325260) (lf 15772246155) (lf 15772246155)) (node (lf 7449976939) (lf 7305550241306580729868) (lf 7449976939) (lf 7449976939))) (node (node (lf 3557007381) (lf 1080969474624847936) (lf 3557007381) (lf 3557007381)) (node (lf 9002857885867424759956) (lf 8265006131814288850990) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 134704738771141) (lf 1130531059885998102) (lf 134704738771141) (lf 134704738771141)) (node (lf 132507192107185) (lf 7969732108252646506510) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 10551960982613777399830) (lf 7822284264148849655836) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 4094074909) (lf 131953610063926) (lf 4094074909) (lf 4094074909)) (node (lf 778323) (lf 138001998348358) (lf 778323) (lf 778323)) (node (lf 14020088513050675347548) (lf 8781388851895389683734) (lf 14020088513050675347548) (lf 14020088513050675347548)))) (node (node (node (lf 13221568645) (lf 3522881) (lf 8707836071577133973542) (lf 13221568645)) (node (lf 1417261) (lf 94563234840616) (lf 1417261) (lf 1417261)) (node (lf 127007083520135) (lf 698134917183275016) (lf 127007083520135) (lf 127007083520135)) (node (lf 7852564549) (lf 7231862342004387381256) (lf 7852564549) (lf 7852564549))) (node (node (lf 112711552835717) (lf 954852741669879836) (lf 8781695132953935151192) (lf 112711552835717)) (node (lf 7583703085) (lf 7527055302971760164908) (lf 7583703085) (lf 7583703085)) (node (lf 1062962225558880396) (lf 1130493675953225742) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 110016382146554406048989228) (lf 828752500785184780) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 954862087519248516) (lf 13691543628) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 135802505339063) (lf 963865983540903982) (lf 135802505339063) (lf 135802505339063)) (node (lf 65426780905495) (lf 1130522264732368932) (lf 65426780905495) (lf 65426780905495)) (node (lf 16309182643) (lf 891813890819145742) (lf 16309182643) (lf 16309182643))) (node (node (lf 15033958558) (lf 116558702215196) (lf 15033958558) (lf 15033958558)) (node (lf 1564735) (lf 8855401031261475225664) (lf 1564735) (lf 1564735)) (node (lf 2056395) (lf 1130531062973005892) (lf 2056395) (lf 2056395)) (node (lf 16107962560) (lf 1107986673470193686) (lf 16107962560) (lf 16107962560)))) (node (node (node (lf 2617434119) (lf 3391829) (lf 8560181059691454447664) (lf 2617434119)) (node (lf 130304007577741) (lf 900818886352863272) (lf 130304007577741) (lf 130304007577741)) (node (lf 48933166964745) (lf 882790748243132424) (lf 48933166964745) (lf 48933166964745)) (node (lf 7986815079) (lf 8560081958509419560968) (lf 7986815079) (lf 7986815079))) (node (node (lf 96217938911371) (lf 105564055535656) (lf 96217938911371) (lf 96217938911371)) (node (lf 3691421747) (lf 9298023798844391161900) (lf 3691421747) (lf 3691421747)) (node (lf 794701) (lf 1062934733740933134) (lf 794701) (lf 794701)) (node (lf 139104127393965) (lf 8781442889593360089100) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 963870386419851410) (lf 15033172035) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 105565532897460) (lf 8265006135112823734324) (lf 105565532897460) (lf 105565532897460)) (node (lf 135804116066455) (lf 1130512369261789222) (lf 135804116066455) (lf 135804116066455)) (node (lf 1135041812513980628) (lf 6493929535256949604372) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 125906229502117) (lf 10603528222) (lf 125906229502117) (lf 125906229502117)) (node (lf 175926223028284) (lf 1080973869248528456) (lf 175926223028284) (lf 175926223028284)) (node (lf 15101304989) (lf 1130538759688732742) (lf 15101304989) (lf 15101304989)) (node (lf 3457297) (lf 9076545771971115532324) (lf 3457297) (lf 3457297)))) (node (node (node (lf 73733) (lf 3162467) (lf 1107993272821661764) (lf 73733)) (node (lf 105015240155303) (lf 918844280247222312) (lf 105015240155303) (lf 105015240155303)) (node (lf 119310502125705) (lf 698136016963354636) (lf 119310502125705) (lf 119310502125705)) (node (lf 16577781959) (lf 8560181037701221892104) (lf 16577781959) (lf 16577781959))) (node (node (lf 401421) (lf 918841537910636588) (lf 401421) (lf 401421)) (node (lf 101716973740197) (lf 116559775957036) (lf 101716973740197) (lf 101716973740197)) (node (lf 46734814781461) (lf 1044920335634071572) (lf 46734814781461) (lf 46734814781461)) (node (lf 131957436268718) (lf 9076861010750892507148) (lf 131957436268718) (lf 131957436268718))) (node (node (lf 1269907) (lf 85767141785628) (lf 1269907) (lf 1269907)) (node (lf 1564843) (lf 105565330604086) (lf 1564843) (lf 1564843)) (node (lf 6510288981) (lf 891809493645049904) (lf 6510288981) (lf 6510288981)) (node (lf 135805122822326) (lf 972878684514615316) (lf 135805122822326) (lf 135805122822326))) (node (node (lf 100617059360903) (lf 7379517371482252951582) (lf 100617059360903) (lf 100617059360903)) (node (lf 680003) (lf 13690847308) (lf 680003) (lf 680003)) (node (lf 1843297) (lf 1108015258960576620) (lf 1843297) (lf 1843297)) (node (lf 3178789) (lf 1098979475154960420) (lf 3178789) (lf 3178789)))))) (node (node (node (node (node (lf 1138821) (lf 3162407) (lf 7969885242734605287460) (lf 1138821)) (node (lf 1035927981531652258) (lf 100066161770526) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 1613893) (lf 123158993305676) (lf 1613893) (lf 1613893)) (node (lf 1843421) (lf 5239505895649074839560) (lf 1843421) (lf 1843421))) (node (node (lf 9195012228) (lf 3342701) (lf 1044953873154637912) (lf 9195012228)) (node (lf 131403519221903) (lf 1135017065582231592) (lf 131403519221903) (lf 131403519221903)) (node (lf 128107668906121) (lf 1130493675819008012) (lf 128107668906121) (lf 128107668906121)) (node (lf 7584161865) (lf 9076770936559321677832) (lf 7584161865) (lf 7584161865))) (node (node (lf 10134659219) (lf 11544059948) (lf 10134659219) (lf 10134659219)) (node (lf 134702322573461) (lf 131952938975276) (lf 134702322573461) (lf 134702322573461)) (node (lf 64327135043605) (lf 1130538756333289492) (lf 64327135043605) (lf 64327135043605)) (node (lf 7584211053) (lf 6493929531958414721038) (lf 7584211053) (lf 7584211053))) (node (node (lf 10478164998020038606868) (lf 7527046286976412385308) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 2056371) (lf 112162400469046) (lf 2056371) (lf 2056371)) (node (lf 119311441764553) (lf 1130531061630828592) (lf 119311441764553) (lf 119311441764553)) (node (lf 7852597337) (lf 8707745989688981749780) (lf 7852597337) (lf 7852597337)))) (node (node (node (lf 2483101701) (lf 3359031) (lf 8560081975002093977638) (lf 2483101701)) (node (lf 10920940892388331929608) (lf 117658348077086) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 8412670170696942895236) (lf 9298167936022699835476) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1990851) (lf 828743704423596040) (lf 1990851) (lf 1990851))) (node (node (lf 24740957888523) (lf 3441021) (lf 8560262135479863541828) (lf 24740957888523)) (node (lf 3288719405) (lf 1135023662652096552) (lf 3288719405) (lf 3288719405)) (node (lf 7315496973) (lf 1130531059214909452) (lf 7315496973) (lf 7315496973)) (node (lf 16040943819) (lf 828743704692031500) (lf 16040943819) (lf 16040943819))) (node (node (lf 99516339626131) (lf 918844286085726280) (lf 99516339626131) (lf 99516339626131)) (node (lf 65424633258023) (lf 900815588220796974) (lf 65424633258023) (lf 65424633258023)) (node (lf 134704470204565) (lf 747687708499165220) (lf 134704470204565) (lf 134704470204565)) (node (lf 132507057856689) (lf 9076536752677232869390) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 12819095695) (lf 109961632350236) (lf 12819095695) (lf 12819095695)) (node (lf 12953559221) (lf 8265060184905422045248) (lf 12953559221) (lf 12953559221)) (node (lf 1810643) (lf 129754721378412) (lf 1810643) (lf 1810643)) (node (lf 16980549869) (lf 828759098526138390) (lf 16980549869) (lf 16980549869)))) (node (node (node (lf 13221666949) (lf 3260741) (lf 9076861025044543668262) (lf 13221666949)) (node (lf 90671650296583557193433100) (lf 1135001672419213352) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 8486466154191170060422) (lf 1130484879457419272) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15638241477) (lf 6494001586253917896712) (lf 15638241477) (lf 15638241477))) (node (node (lf 918828892453707914) (lf 10469531676) (lf 9076861061328427384936) (lf 918828892453707914)) (node (lf 91882494649641645491191848) (lf 7379508371979579588652) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 5302181903) (lf 101164599435278) (lf 5302181903) (lf 5302181903)) (node (lf 139104127639725) (lf 8707601870102859120652) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 5838921751) (lf 117653516173379) (lf 5838921751) (lf 5838921751)) (node (lf 135801968418983) (lf 116559910174766) (lf 135801968418983) (lf 135801968418983)) (node (lf 122610110881991) (lf 1071946881670430756) (lf 122610110881991) (lf 122610110881991)) (node (lf 8389566549) (lf 1107986672933322766) (lf 8389566549) (lf 8389566549))) (node (node (lf 417827) (lf 131951865233436) (lf 417827) (lf 417827)) (node (lf 4228309023) (lf 131954281152576) (lf 4228309023) (lf 4228309023)) (node (lf 6510321741) (lf 1130537660042870852) (lf 6510321741) (lf 6510321741)) (node (lf 3219847) (lf 8560181045397803286550) (lf 3219847) (lf 3219847)))) (node (node (node (lf 11208302727) (lf 3359067) (lf 9002983982254581809200) (lf 11208302727)) (node (lf 8707709976289488486540) (lf 12080021544) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 57730333745221) (lf 1130522262853320712) (lf 57730333745221) (lf 57730333745221)) (node (lf 7449927719) (lf 972878683709308936) (lf 7449927719) (lf 7449927719))) (node (node (lf 95668115988618) (lf 116561319460904) (lf 95668115988618) (lf 95668115988618)) (node (lf 16308936883) (lf 109962706092076) (lf 16308936883) (lf 16308936883)) (node (lf 12396716473472877428808) (lf 1107970730014720014) (lf 12396716473472877428808) (lf 12396716473472877428808)) (node (lf 9298226494919463764140) (lf 1062950676525318156) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 5972877333) (lf 16912449603) (lf 5972877333) (lf 5972877333)) (node (lf 516157) (lf 7822338320538517733428) (lf 516157) (lf 516157)) (node (lf 9076798002144061472918) (lf 1130533259983028262) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1135041811574325428) (lf 7231862348601457147924) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 1026919682161262724) (lf 783713201815928862) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 12953575609) (lf 116561655005256) (lf 12953575609) (lf 12953575609)) (node (lf 14832738461) (lf 1130537661385048152) (lf 14832738461) (lf 14832738461)) (node (lf 3375389) (lf 8560081973902582349860) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 1138823) (lf 3326247) (lf 9076689887159191650340) (lf 1138823)) (node (lf 26940786663461) (lf 109961766567966) (lf 26940786663461) (lf 26940786663461)) (node (lf 97926681115941660810297348) (lf 1080980466318344270) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1892581) (lf 828739306377019400) (lf 1892581) (lf 1892581))) (node (node (lf 13422895238) (lf 3309935) (lf 1108004267937939544) (lf 13422895238)) (node (lf 131404458746023) (lf 1008918473160097832) (lf 131404458746023) (lf 131404458746023)) (node (lf 8560262138234951729288) (lf 1130500272888872972) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 132506789404873) (lf 9076842994153359736840) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 14161207443) (lf 954862087988478004) (lf 14161207443) (lf 14161207443)) (node (lf 101716973625493) (lf 98967723868206) (lf 101716973625493) (lf 101716973625493)) (node (lf 102762974708232082422267924) (lf 101165136306198) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 7584210993) (lf 8559964868217642598414) (lf 7584210993) (lf 7584210993))) (node (node (lf 14832345237) (lf 8264925057125391384604) (lf 14832345237) (lf 14832345237)) (node (lf 9224227824150015983770) (lf 12214452278) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 119311374647496) (lf 1130534360165761072) (lf 119311374647496) (lf 119311374647496)) (node (lf 206715971502168) (lf 6125057705276382412822) (lf 206715971502168) (lf 206715971502168)))) (node (node (node (lf 4630618117) (lf 3440955) (lf 1044936279760633894) (lf 4630618117)) (node (lf 11745468587) (lf 131951999451166) (lf 11745468587) (lf 11745468587)) (node (lf 98531217821735768226848834) (lf 123159664394326) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 7315726437) (lf 7969669054559328321544) (lf 7315726437) (lf 7315726437))) (node (node (lf 5167751181) (lf 3383707) (lf 9076861041537218084932) (lf 5167751181)) (node (lf 4362477615) (lf 14362001448) (lf 4362477615) (lf 4362477615)) (node (lf 130305886871693) (lf 1130534357749841932) (lf 130305886871693) (lf 130305886871693)) (node (lf 1941613) (lf 6493929530858903093260) (lf 1941613) (lf 1941613))) (node (node (lf 117108525670533) (lf 13422362691) (lf 117108525670533) (lf 117108525670533)) (node (lf 11437260579116744491030) (lf 918829986730311726) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 9002984002601856041108) (lf 101166076878884) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 7986913395) (lf 8560036925811680657422) (lf 7986913395) (lf 7986913395))) (node (node (lf 12953313437) (lf 112160655638556) (lf 12953313437) (lf 12953313437)) (node (lf 12685058221) (lf 1080969471202017344) (lf 12685058221) (lf 12685058221)) (node (lf 1827027) (lf 135252279517302) (lf 1827027) (lf 1827027)) (node (lf 16980517089) (lf 882806692101259286) (lf 16980517089) (lf 16980517089)))) (node (node (node (lf 1006706695) (lf 3211591) (lf 1044936280431722544) (lf 1006706695)) (node (lf 97318390292621) (lf 95662746484776) (lf 97318390292621) (lf 97318390292621)) (node (lf 48933166964805) (lf 1130493675550572552) (lf 48933166964805) (lf 48933166964805)) (node (lf 15906676901) (lf 8560036922513145774088) (lf 15906676901) (lf 15906676901))) (node (node (lf 2080497675) (lf 918823944785068062) (lf 2080497675) (lf 2080497675)) (node (lf 132504104607917) (lf 98967589650476) (lf 132504104607917) (lf 132504104607917)) (node (lf 647245) (lf 882790748645785614) (lf 647245) (lf 647245)) (node (lf 132507057823917) (lf 6494001588452941152268) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 118209782145171) (lf 1335374) (lf 118209782145171) (lf 118209782145171)) (node (lf 7010591510958326464662) (lf 8855446057362144362542) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 135804250415255) (lf 1130538757407031332) (lf 135804250415255) (lf 135804250415255)) (node (lf 139104664576213) (lf 9076689875064563744782) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 1466531) (lf 900806791724859422) (lf 1466531) (lf 1466531)) (node (lf 12953575583) (lf 8265060189303468556360) (lf 12953575583) (lf 12953575583)) (node (lf 6241820701) (lf 1044943975603830854) (lf 6241820701) (lf 6241820701)) (node (lf 3350935) (lf 828753601907441700) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13355835527) (lf 3318163) (lf 9003056039848619868208) (lf 13355835527)) (node (lf 26941189316623) (lf 918839882200645672) (lf 26941189316623) (lf 26941189316623)) (node (lf 5973286921) (lf 1130533257969762312) (lf 5973286921) (lf 5973286921)) (node (lf 16040927463) (lf 1098979473275912200) (lf 16040927463) (lf 16040927463))) (node (node (lf 3288457229) (lf 138551552344104) (lf 3288457229) (lf 3288457229)) (node (lf 8929043885775664726162) (lf 9298077842039919706156) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 16309199059) (lf 1130494775867523092) (lf 16309199059) (lf 16309199059)) (node (lf 13503521126143666995246) (lf 7969876222341210996748) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 153937533648916) (lf 8855148809891132719132) (lf 153937533648916) (lf 153937533648916)) (node (lf 94905178124558540946620442) (lf 8265096207105371308084) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 5973401685) (lf 1130538757541249062) (lf 5973401685) (lf 5973401685)) (node (lf 13798700558169410289718) (lf 8781388850795878055956) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 25841275035655) (lf 8855220868584682405918) (lf 25841275035655) (lf 25841275035655)) (node (lf 12953526449) (lf 123158724870216) (lf 12953526449) (lf 12953526449)) (node (lf 6510338079) (lf 1130534363923857512) (lf 6510338079) (lf 6510338079)) (node (lf 3490077) (lf 9076590807967389319204) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 1204363) (lf 3457325) (lf 8707908128071660404772) (lf 1204363)) (node (lf 57727649128487) (lf 963857187447881758) (lf 57727649128487) (lf 57727649128487)) (node (lf 112713432342661) (lf 14362001486) (lf 112713432342661) (lf 112713432342661)) (node (lf 1876131) (lf 6051171642093026263048) (lf 1876131) (lf 1876131))) (node (node (lf 11476770955) (lf 3424633) (lf 1108013064030961768) (lf 11476770955)) (node (lf 8781505959783715651750) (lf 116553870327848) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 7181295691) (lf 138001058463756) (lf 7181295691) (lf 7181295691)) (node (lf 128108541542600) (lf 6051171644292049518604) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 1946329107) (lf 12214362166) (lf 1946329107) (lf 1946329107)) (node (lf 134702322458773) (lf 100067235512366) (lf 134702322458773) (lf 134702322458773)) (node (lf 134704470319301) (lf 1130512368188047382) (lf 134704470319301) (lf 134704470319301)) (node (lf 7584161841) (lf 828752500919402510) (lf 7584161841) (lf 7584161841))) (node (node (lf 1302559) (lf 8264952078723155656732) (lf 1302559) (lf 1302559)) (node (lf 4362575901) (lf 9298167919530025418806) (lf 4362575901) (lf 4362575901)) (node (lf 761939) (lf 1130538758212337712) (lf 761939) (lf 761939)) (node (lf 2056435) (lf 7305649325995941199894) (lf 2056435) (lf 2056435)))) (node (node (node (lf 9463472261) (lf 3440961) (lf 1107986674543935526) (lf 9463472261)) (node (lf 15772016811) (lf 864785690750451752) (lf 15772016811) (lf 15772016811)) (node (lf 98531217821735768159698950) (lf 138553498501216) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7852630117) (lf 6125057697579801018376) (lf 7852630117) (lf 7852630117))) (node (node (lf 112711552835723) (lf 810737553593761820) (lf 8781695123058330501190) (lf 112711552835723)) (node (lf 62125695672361) (lf 16107044904) (lf 62125695672361) (lf 62125695672361)) (node (lf 130306960629901) (lf 698140415144149006) (lf 130306960629901) (lf 130306960629901)) (node (lf 62129722466349) (lf 9076473701182937939980) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 954848892909928580) (lf 954875284275494988) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 135802102669491) (lf 8855355985369596788782) (lf 135802102669491) (lf 135802102669491)) (node (lf 65426915254343) (lf 891802896575283236) (lf 65426915254343) (lf 65426915254343)) (node (lf 16443662515) (lf 7969786151448175050766) (lf 16443662515) (lf 16443662515))) (node (node (lf 12886196380) (lf 10469621788) (lf 12886196380) (lf 12886196380)) (node (lf 16980091053) (lf 8855392024062220468288) (lf 16980091053) (lf 16980091053)) (node (lf 1728715) (lf 972885282054144068) (lf 1728715) (lf 1728715)) (node (lf 16913400032) (lf 1062950677196406806) (lf 16913400032) (lf 16913400032)))) (node (node (node (lf 1543626759) (lf 3178833) (lf 1107986675215024176) (lf 1543626759)) (node (lf 97318390243469) (lf 1080959575597105192) (lf 97318390243469) (lf 97318390243469)) (node (lf 7047028807) (lf 1130500272620437512) (lf 7047028807) (lf 7047028807)) (node (lf 9003074085041038983332) (lf 7231916385199915925512) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 5301854223) (lf 10603749406) (lf 5301854223) (lf 5301854223)) (node (lf 131954281685166) (lf 7822284272944942678060) (lf 131954281685166) (lf 131954281685166)) (node (lf 925775) (lf 1130522263255973902) (lf 925775) (lf 925775)) (node (lf 139104127590605) (lf 828759097855049740) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 118209782145159) (lf 14227767363) (lf 118209782145159) (lf 118209782145159)) (node (lf 9076653869361651826838) (lf 7527136372163099492404) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 135804653068487) (lf 138001058676774) (lf 135804653068487) (lf 135804653068487)) (node (lf 139104664461493) (lf 8707908115977032499214) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 88255274414891845003001860) (lf 1008893184392364062) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1581121) (lf 954873077803106376) (lf 1581121) (lf 1581121)) (node (lf 15101305045) (lf 1071965573368102982) (lf 15101305045) (lf 15101305045)) (node (lf 3547567) (lf 8560036937906308562980) (lf 3547567) (lf 3547567)))) (node (node (node (lf 7305658333200028598407) (lf 3490145) (lf 972885284000301124) (lf 7305658333200028598407)) (node (lf 91276186993368266130636814) (lf 1080969471201902632) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 128106595147973) (lf 1130537656016338952) (lf 128106595147973) (lf 128106595147973)) (node (lf 16577847527) (lf 8560172030501967134728) (lf 16577847527) (lf 16577847527))) (node (node (lf 401423) (lf 810742501865848876) (lf 401423) (lf 401423)) (node (lf 11363716799950764785700) (lf 1080958476085739564) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 16309182611) (lf 138001058529300) (lf 16309182611) (lf 16309182611)) (node (lf 131957436268774) (lf 8707836057283482812428) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 253979) (lf 810733698323644444) (lf 253979) (lf 253979)) (node (lf 1548443) (lf 9298167918430513791028) (lf 1548443) (lf 1548443)) (node (lf 5973401673) (lf 138001058758704) (lf 5973401673) (lf 5973401673)) (node (lf 135805928259766) (lf 7969786154746709934100) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 88859811084653856798556166) (lf 7822230222052832739358) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 565315) (lf 1008918473160114252) (lf 565315) (lf 565315)) (node (lf 15101321431) (lf 1130537662727225452) (lf 15101321431) (lf 15101321431)) (node (lf 3440927) (lf 1044936279626416164) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 7158066364012550996100) (lf 3277107) (lf 9003083054849314373668) (lf 7158066364012550996100)) (node (lf 57727112224777) (lf 7896161313535881281566) (lf 57727112224777) (lf 57727112224777)) (node (lf 117111747289221) (lf 16912449614) (lf 117111747289221) (lf 117111747289221)) (node (lf 1892515) (lf 7969633025762309292040) (lf 1892515) (lf 1892515))) (node (node (lf 13624500363) (lf 3219847) (lf 1108019661100728436) (lf 13624500363)) (node (lf 8781505959233624260750) (lf 138546787237928) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1053954476615417994) (lf 1130512367516958732) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 7449960491) (lf 7969633027961332547596) (lf 7449960491) (lf 7449960491))) (node (node (lf 5704491029) (lf 1135012670153392192) (lf 5704491029) (lf 5704491029)) (node (lf 9002839869819446395028) (lf 8855301942174068244526) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 119311307415701) (lf 1130533258909286422) (lf 119311307415701) (lf 119311307415701)) (node (lf 16175194345) (lf 8560027918612425900046) (lf 16175194345) (lf 16175194345))) (node (node (lf 10551960982613777399822) (lf 8855301932278463594524) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 8389107765) (lf 138550679928886) (lf 8389107765) (lf 8389107765)) (node (lf 1007711) (lf 118759605100632) (lf 1007711) (lf 1007711)) (node (lf 14020088513050675347516) (lf 9002749780780306956310) (lf 14020088513050675347516) (lf 14020088513050675347516)))) (node (node (node (lf 10000375941) (lf 3547567) (lf 8781623047872106397734) (lf 10000375941)) (node (lf 26941055082509) (lf 954857684640038952) (lf 26941055082509) (lf 26941055082509)) (node (lf 127008023044231) (lf 1130480481410842632) (lf 127008023044231) (lf 127008023044231)) (node (lf 7852564517) (lf 7969732104954111623176) (lf 7852564517) (lf 7852564517))) (node (node (lf 112711552966797) (lf 954848888547205148) (lf 9003056061838852423768) (lf 112711552966797)) (node (lf 4362477609) (lf 7822203208151649861676) (lf 4362477609) (lf 4362477609)) (node (lf 1062970472097464460) (lf 747682759824424974) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 139104396091627) (lf 7231862344203410636812) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 1237015) (lf 13690830915) (lf 1237015) (lf 1237015)) (node (lf 101717107859607) (lf 1008901980485697582) (lf 101717107859607) (lf 101717107859607)) (node (lf 103366625961301253300994070) (lf 1044925283906158628) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 9224480056519836713138) (lf 972878684111962126) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 15033958556) (lf 117658213859356) (lf 15033958556) (lf 15033958556)) (node (lf 4362592311) (lf 117660629778496) (lf 4362592311) (lf 4362592311)) (node (lf 1663131) (lf 1062957274601717828) (lf 1663131) (lf 1663131)) (node (lf 138554573062336) (lf 7305793441184017317910) (lf 138554573062336) (lf 138554573062336)))) (node (node (node (lf 4764917767) (lf 3424597) (lf 8707755012281399296048) (lf 4764917767)) (node (lf 130303739076749) (lf 918833285130780712) (lf 130303739076749) (lf 130303739076749)) (node (lf 57729259986953) (lf 1130511267736879112) (lf 57729259986953) (lf 57729259986953)) (node (lf 7047274567) (lf 8781442887394336833544) (lf 7047274567) (lf 7047274567))) (node (node (lf 96217938911367) (lf 109962102112296) (lf 96217938911367) (lf 96217938911367)) (node (lf 7717953587) (lf 105564659515436) (lf 7717953587) (lf 7717953587)) (node (lf 925773) (lf 1130533258372415502) (lf 925773) (lf 925773)) (node (lf 9298240007368016167116) (lf 882806691430170636) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 963870385950048390) (lf 15033983072) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 105565532897460) (lf 9298023803242437673012) (lf 105565532897460) (lf 105565532897460)) (node (lf 9076798002144061571270) (lf 1130522264866586662) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1135041812513980596) (lf 828744804740546580) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 125906229436549) (lf 7527046288075924013086) (lf 125906229436549) (lf 125906229436549)) (node (lf 1441187619047702576) (lf 1135017065582280776) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 14832804045) (lf 1044953871208480856) (lf 14832804045) (lf 14832804045)) (node (lf 3375385) (lf 828759099465662500) (lf 3375385) (lf 3375385)))) (node (node (node (lf 40134925950981) (lf 3309923) (lf 972886383511928902) (lf 40134925950981)) (node (lf 97318524477583) (lf 109956397858856) (lf 97318524477583) (lf 97318524477583)) (node (lf 128106595147913) (lf 698139315498287116) (lf 128106595147913) (lf 128106595147913)) (node (lf 16577781927) (lf 8560262102494514708488) (lf 16577781927) (lf 16577781927))) (node (node (lf 401417) (lf 94568939372588) (lf 401417) (lf 401417)) (node (lf 101716973740181) (lf 117659287601196) (lf 101716973740181) (lf 101716973740181)) (node (lf 64327403610181) (lf 1130531059751780372) (lf 64327403610181) (lf 64327403610181)) (node (lf 131957436235950) (lf 6051198666989325418510) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 1269899) (lf 954848888546983964) (lf 1269899) (lf 1269899)) (node (lf 1564827) (lf 7896107283534492270646) (lf 1564827) (lf 1564827)) (node (lf 729173) (lf 1130512369932877872) (lf 729173) (lf 729173)) (node (lf 1112522164304265398) (lf 1044936278552674324) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 127005875364007) (lf 7527091324072197799966) (lf 127005875364007) (lf 127005875364007)) (node (lf 1614019) (lf 8265096220299510841420) (lf 1614019) (lf 1614019)) (node (lf 1585320401457348696) (lf 1130538762238869612) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3195173) (lf 1107986674409717796) (lf 3195173) (lf 3195173)))))))
set_option maxRecDepth 524288 in
private def p37672 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x498600280150ca21474213525f87de49761a18362a4b70fcc92cc6090f75495e0c580050022147c09b52558c12163212dc25b049e0e3a929c6090b21494689d884ea49f0c4c09d524d87de0d8a925c86f101949262d884b8a3030f4c8c052478c421be22a4c5490a8a1702922c84d1101490e13881f6a4831b8491fc6210eb9471e1fb863d09fe103a2b3c40108f2471a2b2c5650b5e159a91ec07522ad48ee2768562a4731ccc328862aa46f140420752358ca214748e4480787fe201a919c03f031647e2918c32d244548be1f781b6a45b19a429e843486af19f4034844686ab0d541bd8356a45700dc8fe52298c8a1a5a911c1c32445489e004800502b14896002815aa447198402e81f8888310042205221890e023a191c06f08890c7e1918373063d44e603a9138a43f152c2204161806e021c00780c482bb0584008815ca43b072402081e08ecf035c06c89ca8ec3041c09a46e98ece184c3b046e58dd21844372521b8bb2130a90cc7930ba202bc8d286b9049622a645488179122205a90bc7490e962ee228cc5190b81485604a80c0a4271ccc3af52118e6619443af520f87a20d3a906c629003d482e083815aa4133b8c77287871dd53d1679f8f410f0e3d12903c4d709ca137c5fb41d5838200b412281d4a40b1ccc88a5203820e04ea900c131063947fe04a80e0a3fb0254062477d8f2a1eea3bcc7790c361df28cfc3cd233d20a644c8828a3f71ddc3ba834d0ac147e604a80c2a3ef05fc0bc80c2a3eb13bc39f51f3812a038a8cdd19b209d47c60e68231003d47be13686faa3db004c31551eb8cda47a61fc8432a13f427c3c3908ea3cf0a1c16b51e587f2018421a51e385c60e3a8f0c783210d477e0238136a3bb072c33d862aa3b719ec03382089037224c40d51d98d1a07dc8ebc6fd110147564268856a31b00448c651d388e2115c63151d1845e0a528e7c125239b1d1c68251cb8a12229c42fc89910bd47261ff8483238f00f421351c58c561e5c39c85c0a38719bc34a51c186de20cc457882a91470f041ed47d191461f4443985fe912f1e2c3e9c7d3112d46fe2e4879ca37b0fdc206442f87f210ba426c89d109946ee2d685bf097546e60e081d48f3f1e4c3cf51b780ca02228dac2950df546ce3378692a35f1e5c8d751b187ee18cc231840ca35f1cd42e040cb845e026c07040c7818e001c06551a3a34617fa8d6c5df082612ea8d5c177078e05040ce51a982ee0f2406d819ea3070f048c151a78eaa1d3c31551a587461ae43d151a387be468643b88791075467e11782c9053544ce2f981770286066c09ec54122661fda09cc139001204f2048c1c90076194c18881e6811f0244002808e8f8f011c21147c580061f1c3e2519d8d4e127a224c07308911f8e44c87e2889310042ae867d0891466e826878520ad46663238420a32f18d40ea452383960cfc10545178a2e148c2e05195839619d4104519381360a2407051918c8a1a528c7c1a102b6463600b80e2a3170bac1c751898bbe12fa8c3c2e306a14616023813aa3070e641ef51818c1206f28bfcf471e7e1e147a0517d87fe0724024801ea2f713b42e05179845e0982444c89d111133866718ce10b8145de3ff8882a2eb19540248424909321bc4245173834245c60ac801701c11ffe44f87fea2df0684073516d8e661dea8b5c67322c545a6084838ea2bf011418b813a900b06848af47cf8f9e2012050c17f0141459e13e8279071d459604e80e2888710042215163880211128b0c6790d020a5a8abc40122ad453e8938cc28fe7453c3f9479d8f261e728afc0e322bb005c0ac515b8d421bda8acc3f31f4d455e3408444a2ab19fc1055153821a05628a8c10702b1453e4578870a29b04bc094801ea29708bc14d51498bbe14aa8a3c67d228b1004224514388021a04224420d83961a0410651418dba2b9a89fc4ed0a6122164498884a27b1ccc3ae48258bb212ea3ebc7d7104944ee44f8842a2731a041054863915e218a89bc7e910e520564528814a26b436443951338fa62192898c84910de200a897c5e5098144b61d4910aa257208c44c87eaa253210c44f8882a24f05ec0bf80e2a24b1d241cf87a0a247208c44c88a6a24319dc37b511f845e0a5a34dc60f0eed1a6634c860f0d35447630d86210ded446e30786110ded44663ea88aaa22f028c357910aa22b19dc3bb51138266107c29946b587421ad2880c39d220144461ac910f87060a7a886c1cd039e0e3a885c22f04cd442624d85c0a20f1e541db86dd0f5921f63c9887ca20b001c071510380d6038a880c7930baa1d243d050ff877e437a87ed0e107b943ee41a87e9914a1fa287cd0e107b543de1d78260a1eb0be4879c8351043229441050f1880610142e050ef817a076c13450ed85fa4392875c2c507bd43a608a87410a591ad62ea86b50f45439e17190e5845e0ebc1c750e382ea17540c350e1a1b220d23ecc7d910c6150286fc2dd066121f62ea87a0900f194421346ff8ffa1bf644e880681d31bf430c86fe81cf039c00780e8907b1f5c41e47c38f8621f43064819915e206286ec107003d436e276852ca1b3229445150d780c6038a86ac83321a722bc3f947fb90f21fea3f7c0a304cd1f6e1d782628fab1f543f743e38fd222943ed43e187c60d9c1f050d1893212e2867c3bf07c1433635683890b81) (ReplayFast.packedGroup 6 0x19b4137922ca47344742825237898e1314791522d90aa203c0fb5219850247ee33d8208a3c31a0422351a5a1e24bfa8cbc67f23f545ce0319162a24b00fc99344fd8cc213f2292c6770a49444e332926aa19b199495948af87464862452c06b22e520160358804913b1e64866489980da022a44ac063010d224e38492de9123190c94a488d87fe48e243fc061254921e61fc922c90ef1e048f0486f8382465a436c793234921a62ef9112830f05d40c3419982ee06620cfc177033d1e963c987a483b307040ec41d78382075a0c4c1750311060e0ba8182830b05d40c2440987ee1022205c3f7081510461fb8410833b05dc0ce419b82ee066a0fdc1c303f510d61fc843483ef070c0fb41f5838607d235ac7930d69219e3c991248f431e4c3d0443187f210c221bc3f9086d1e8e3c987a2907f119c91b47f1907e1fc2418c87910ed1f9643c87e48f9b20c43e647cb90de1f2a429c86f10a5204644888108fbb22443ee48239132208a40fc8a5103d2076452881c905b22bc4164827915e209a3e4c88d0f91216e4468894905f224c42d42e1913a0b823e0c89d0f81183643f860c8b4721b42d1482d90ce168a40fc8690b450dbe417836e903b20b41b742e1903a0b823e4c81f05c1000e3e480028f831f0400147cb8f96000a3e6c7cd000549063d3864b24814cce3368061098e47a2965c679088149ce02d92caa3eb019495d51eb80c249ca191c401064546a63cb91f483ab18ec0ea519d80c247aa201c403233946662fa91a88f8f0ffc3e3519387fe4662291c0710a451cfe0369192822705f408946ad8f2e1cfa11dc1cd047508260e58208840f072c103449f8806127a0cac179032907a60e481e883cf07240f341e38392078a0f2c1c903c908160e5820488470ffc211442987fe10a227cc7990d59111e200844685df073c1774405880a13e20f0c1c903c106b60bd81ac8f5b1e543d6487d874a21f2212c3ff084910861ff8420869b01c41a652e58cfa4b92938c07124e14aa603692a8841b01d4106517587fe45d2883c5e5220d4cc602d80611e254cbe1c1837d06a14cb6276855e8c17182c378516d8aba19f41a1916ca49f13ec927426b80ce072c13f820884cb09941ba826aa65719f48b1532980d2458a91bc033246d4c9e0c58135002e030227ec21709f94c9633c916286af11f4200854b06ad4c8e35086dea64349448f4531f80ce021a98ec087007a1222950c64d25414c6e16b90e505b14c660328086a3b70b5c873c2d9051f0f44873420b80ce072c8ed867b05160a3c1055317807a021a98ac1a101c14c4e033927e901f20c4407531187e20d92987c3d503794c3624d84be8417082c985c333071d47661f981bc913f018c0444865810e210e00380e48a0b19dc3ba44fd838609c438691d8892b475c3464433807a120c8db440f82be0024043440d80660fe4404880f113e20c44218855081a103c21a84330a0a13f42f884950b4621942a0515584b605821a6c1cb069a45528c7c065231d44168828086a48b491434653098926458a983c34106c54c160e583410cfe081a93fc1cb24fd494e2a69252a43f19f490f530390e62176452885ca46f0fdc3199236a60343ec1ec524387f2490a97fd1af0b82043c27c524783160fd40df4525a48e1dd228cc5250a314bf61fb840ea5f70c943bc41f9838607e297cc3b3071d4bde19f8362a4d7070c965827524d549de3259276a5eb1ccc3bb5139839644e2921c539086921ae0e1924290cb219444c886aa5e70c4c978c3f306c944e619f9138a5df01bc8a252ed8c66196c386868ca5d70fcc92e52898e661944944527f8cfe49fa974c6a30b814b9e209858ca53b01d48a145578aae4a72972c40100e6157422352e38bbe14b2970c3d7036d222e449888aa5bf090c31c84a9256145c60e1927303ee0c941369170a4df191c93752dd8342056a96dc03d011149be28f926e905722bc415836ea5b30fbc16c52818ce64a0296bc32525ab0fcc1b152d38c321a52968c3af06414b3e05f8136a55b070c19292ad06b607ec13682d0a59b1ccc3ba52cb8cca132c8f452c980720222222c4010ce611fc22252c7839644e2299c5210b2514be29785a70a65109e1ff8426a58b00e404352c38c8a4b063388694a57f16dc2d8855ea57b0e0c14a52bb806e021a95cc37505294ade01b8088a56b121494752a187fe010c95052b389961bc2127c3ef049e062c0db836506c60f4c17fc30b05fe0e3a958c69d0d794abe0c580c2a55b0cdc19e825aa557062c0db52a984fe4652953c61d0c3e007a952c3f9065a48b4939924ba496214a951c1a123e54a8625a8424a53f12cc25685c0a503191c940529d8aa2170294dc26d01c94a660c5803f01854936192924ca52f1e9c3dc434b868e0d2c1c752958e4e1a5293cc64324f14a4e0e5820aa52319cc23b928f8c8e1a5a946c8530de221bc447528b8e561a62944c52706261d8a943c09501c9093e01f818b012e093c0605285831604da941c2710de14a0623b8692a4ff0d04105527d8d421bea937c3ff24dd49ee321867524f31c9434a52778e661e9c3ae5275846e0e3a335c1c30cd60cb40fc526f808e49ba939c1c30cda07e2938c6750a4549be2408426a4db09b4075526b90a6492c0fb526987f219a429b8434a4cf112c0475265864a0d8a931c483011d)) (q (ReplayFast.packedGroup 6 0xcec74b931b094a3ae4391923685a7023c7908f1b0cda32f465d844b1e2e3aac2428f1905a63c1429c8435109e44ec0b38eff0072093c0438e9700220faa755cf171e3e1e147558f27271e3c12790c47d08fe01a478e8f1f0f0a451c7934ecb87e21c8c9a4877921ce0d92763cf171d7318cc8ce88551f3e203c75c4ec58942128c0b0825d1e413ae6344924d03f13aae78b878524be3c9a69bc08f1d72121c9ce808f1d72121423f8487089634dc80390032666213c89d80f11d8600dc95d800f00224e0c7558f9b1ed53aae89d8033237a18e4809872704ba4b647fa4d37811e12142258d37098e4ccc428882f01e23b147558039010e003c0088ecb0e061c9c2c084e70942128c9578ec69d974ccc427913b1d96062c95780c1026e128412e84fb0bbe102425c86390b7e16f41278ff89d97321c6428f251d793aae395866d2666213c89d8855101e03c47658eab1eb6059c7b28ced19d63c961f78ecd86c6476c1b24eab81e24ccc427913b1d553b2e02c806523ea4c64004802102be471c1928ecb03f6191413a92ff1d913b1669a8d331d7e47d47ca8ff1049e3d9a69bc08f08fe3fcc69c8d3701e23b048fa824f27123e5a75cc08f08963b34263805b1d8a3f5c32f91e9109e44ec7928fd509063f4431980f11d721824923858d1ec213ec01992fc9e4b3f5c215856b0f0a1e1c7e784891fba3f6c1f7928924ba3d840b38f8e9d8b131c047844b2666213c428913b105e3c947b49011090640140788ec5006e4aec0078011275e405c12e8161018212840c58f6d0066102c27d858d0bfa06d4273870305b13da6225933310aa203c336805b08563da41f7836306ca0c9417181fb04da09d41688f6f09123dc49a48f9c9f3f2144417884f2276102427384fb0bfa16327cecd471a92460412d4f9987a606f27b8c3ef00b64ccc42a880f0cda0d8c192927c9edf0c940fd826d09064d2480a4f6988964ccc427913b00b6131c7fa848326423fc401b92bb0c6600447b491b1081200cc27d92851ec93da625084a3272e0582792c08f08964ccc42a880f10a2222c215856b091200f498c8f251a8234fc7cc8ff701e2059c762824f1ed93c96336805b0f0a1e1c79283ef06c60d9419282e303f609b413a82d1075e3da40b38f6f06264d2480f4f6f9ede0c8499a8f709ed33e747d04f258f0e131c9aa8f931ffa14e499a8ffb04ea1c2c8668c150d3a1ca47fc4ecd9d9a3f4c03493a49d9b023c766900d1e4a402423e90109e4b3c94807847d1a6e34e47cb8ff307de49947cf8f69049e4d1a7cfc66107ee01640e1810300663e7c76093a92362210437e87c101a207ea807d00700d24aec0788ec2a01b47d40788ec308fa3b02766cecd201201a495d93989d9b023c76687870f0a15ac92793391f2e1224806900ea6730fbc1b183250cc2016403484792576021c01c93952726210437e927d83f603c4136827526923b22766c78500ca47d498c800902be493c1a180f11d99493e9aa87871fe64ce47fe5001894646c2792cf2508fa4002792d00708f2400a1f5c02f094a471c205924f1e490b4e336806523ea4c6474b8009004200e4252815f1dfe0c94280840b10821bf442681fb233a09b491b866f0e421bec93e82d705a61aa41f58268a73b349c6948fd5273a3e3c0788eb902ce3f3c1278f60a73b47d49d14f9b831604dc06084fb04ba102431c90129eb73d6c019850108161284251816104ba3e6a755d39d1d554bfe39091c29d573aac97f8f5aa7630a3c1b153af894618e420491bd09f600cc9428f6ca75b17f40dc53ab87ea0b629d4c4a10946058412e900aa6930fc439182d69f3f0fdc02c81c326913e767ce93351f3d4e9e3268428a74b4aec9d1c0f11d714e8633c9144a73f220c89d932725763a5a9cec1671d454e4e41f9392a7370c4c294539981e23b129cbc25d1ff14e567ca8f6782ce3d9a9c9d3271d454e462eb852aa4d70164935538f8ad61e1c2448f252512059c77f50018906400297dc44b25f5403680692892713059c7b453398cfa4b3297dcfe3098e21fc99c92fb27114e361f981bea71703dc7e65255a5fa13ec92a538980b2403c9358feea3af4cfc38b91d6a70f062c09c53858bb212e29c1c4a10946031412e9012a693024c0179348a6433fdc75e93211fe14e060958112a64f00bc993487990f23c9a5bfc63d25f927f64fe8a0d02822dfa4fec147028627f29bfc14708694df628f8426a5bf3e5c26392dea6f73f940b38f62a6f309bc0fb537786e20d629bac03d26e7191c212537190a6050c21b536f80d2022296fcf8f00b23e5c7cc8f91042e4b7a9b6c2e502254dae033808aa6d319c4966536785d2044a9b2cff71f9e085c7ef5349a6924c9a9b1c02f0cbe4c9c9288434a6c3177c9afc52b0b6e12ea990c02f264e197c990535d80ce48629adc82f10894d662938806a6af01a422153559ffe1e147fb5353893602829a8cd371a721702888c3d122214d3e25291bca69b03dc7f1534b81ee03c475d53498f8221029a3c0f11d814d16894933ca3af475c99e5343a67a18cc019888322764bf29a0c65f23d14cfe02c826f0cc207da99ec6330d194cee33c8446a673467499bd24b23d54cd63998504a64f12948d852ff80561404252840aa5bf19b4137922da45a4672959c64d08494a9638f8698a52b0d34793526ba666) (q (ReplayFast.packedGroup 6 0x2541278fcb034201ac1b1836501c20cec19a90e4a4fb19cc23d8696a4cb05947e5525f8cea1a5a92ec02b01023a4a92ac02b1d26059484d830f1f19493e3408208a49b09341c7424f80563a4c6ff8dfb02ca093c7c652478e560b62922c1651f19490e38b84570d1948b6226926aa3f749148f45129a37a44a434651e780c6025477f51db805a08fc8dc51d78ca6079a8c0c60f22c5450e1d7910aa1cf00ec0338fdca03f19240f250158ffe220c3464ff190961f3c0eb402b9fe23d6401580f720e53fc67f88f9d1df9403e29c84550869403601d8088a01300ec1324ff1805603f48394fdd8cea192478ed2930412079c14781e480af19540f3402b80563d6478e8057208e3f4e03392ba9e4b19540f240579e4a430c93380571f1a00ac7ac8fdd218e3fc40328fd3215e00cc280808f08fe42e4999884f22764bf4205862d0c82129480e8efd0076401e12b81e49fe33fc47e5500580d211127f8c0571f1a3c940b390c29fbb3c9486180571f1a3f74109901d00764c640b38fca9fbb426c0158f5900ae3e349338f251fba407486180910f0e432a7eec66100b200c431a8fdd10de426c11e8ff111021bf40fb826d20070fbc1684ff18d1a1c0c96c4fdd8cc21ff43ff86fd110607dc346826d0e060b5c1f8909a9e4b499c0158f5900ae3e34047848308fa121c85790b9218e00cc999884f22761ffc8d8932709423bf40b0823d04ae4074109886e9e4700ec0f0483f80d245aa02bc83f217201a402b90c308fa4b2241fc039263e411c04780572186120c8578487218e00ac7ac805b0cbe112c26391e9109e44ec9938efd0072426c41f8213203a095c18781e0907f016c32f91e910aa203c0fb911304da4d2486440578072015c98c8fca80af00ac02b90b900d23c8a02bc039263e411c336909b011e112c42d8855101e0fbc0158f5900ae49940fd826d04ea0b5c39190c88057018c41f8063010e3c94823808f089600ac0318007004200ec01c901d1f1a190410990c7090e11fc86190b90a024bf4420884d233a1314072828721913c96031827f10c900ae031802b1e4a42bc01e848301153c960158895011e112c23e84872172431c32f8f248057018c8618fdd1f1a00ac86392a9208e3f4c85780330a022254003803b203a19040478063089611fc97e8fd121713f4e01e8485011500ae8618063213600ac41fd317215d00ae7ee8f8d1f3a3bf40158fd308ce1404319883f112a4d0c425803b0e061f3c80e91b907e208f416c4fdd80c64b127e9c6590cc209ac8234fd19dfe21027d0c01702753e7e01a86350d1a220c89d87ff237a46e4250823d24553e7601b88949f3741cc14392869f2f0fd48f34f25806e3bf474b870b0e2e432483982872692426a791cf59010e00dc78ec0f11df93c6e33091d69e3300ec04344c38cc208640fb44bd897a16a42614f058cda018413884c524593bfe33680610dfa4a6c0fb4ec58daa1cb275fc29123f53a8e00f814b01c13a5e9a293268c17197c4418881227621348d884cf23d1034606880670c163a5c8a18f1a9d2f182c0688067011e112c0438009004200f401b80391e323a5c77f84a501fa3c5490c8f23246e19947518f1f090e3c74280840b10822134217885b0a6e4a547824ea38cca4c9c420884d23d2017c7828ea302bd216e02f9242908f216c4234ea3867e3c5a305c0d100ce023c2258f25090e11fc33a8485041209b495d80f126964b140438ec11d7e3b0c7628ea30042131c33292730a02213c428913b1116102c97e84df0c153e5629c8f929e4b034403392bb2732034403392bb1e4a016c263842b011e112c32f91e9109e44ec0788087004200f42448ebf0c6649527c7c6a505a53dc608391849edf1c5c3858fea9edb0b8c18c4f6b89123da601e931e9ecf19fc1044f2581a2019c0478f2508fa4aec9a34f6183160c7a792c0d100ce023c79280869eb70bac8d44f27846e18aa792c03d22861222790c52708513b2e30c86de9d8b019c90c92bb1d913ae635482d3812e08ea068c08f08960b4c0688f131e2a3ae478d93310cda03f474b91f51e0a3b1478e848709063c7c78c82170e2e4cf444086fd109a4dfc9114ec581a20b4c78a80fd1d2e47d47828f13011e3ae478d866d2662112c29c843510aa203c78b8ec5055a4b5c0fd4ec583f20c940a0858106c627540d98aaa9d733c54225847f00d211e478f8f190cc2085c38b939f26790346169938b01ee023c0688485090e112c75c9333109e44ec1698ec51fca3f847c8934b02ce00dc95d8f631fbe003c008818b255e04d409b84a1062613ec7f6863d0811034607b808f08963ae49998855101e213c89d866d0386016c263842b07f20b4c7f38ec525be3f7c9a580372576003c7658fe525f6120c7f086330d123e7c25092af01863d8c019810325fa1f1427d80d10b1a07ec0da92649d973f9c215856b09121e143c38fef1fda4a249bd4ec78bfa06f2762d1f526953ae6169934d00d24aec9a54eaba236470a69bc66f10f3190c38c869487d7190c34a42d3811e112c69b8cbb197a3c4c7908f1b266219b41698f1d090e120c78f8f191e2e0fbc1b2836307d63c147558ec7246e3ae41278eff006646c442086fd109a4ab443c4eb99e0a32f465d8e9726c614f47658f269d5712947628e9687d70fbc1b1836505c619b465e8cbb23ea) (ReplayFast.packedGroup 6 0x20a64148836a7ff1e6435385c0a7fb07340e58294a7f7172c89153f9882e124a9fbc14d02a6007a9fac6d10bca13b42c3841327c214a486891a6a7e715942b484ed0b254fc627685870a550a7618b829ca7df08d414d53ed8ea21d5c31553eb8c36183c3b153e98926122c3399144a7cf172c9ea53e58b964f5489b85fea7c7065499084bca7c31a3c9efc43909114f763289321084e4f6e05d8194a7b316dc2d88562a7af067c3f9c7f30bfd4f561d080ab03114f4e1e787bca7a311342328e64a79f1a8c24f53cb872a0a949e54fd99c86405c10c8fd8a79b01bc2b4429d8ca607a214cc29d06fa0a629e5c22d04954f269978296a78f1d243a58be4a03b415480e8fdea78b172443353c389ea044a9ccc06d0409229e9cc88a6a78341443d39054a77f193c0f25223822a488a9dec5d10f454eee0fe8360a7731ce420253b7867e01c48a853b58c9e078a9d9c79317e54ebe16e82f6a753078c9d2c6530c9e1eb29d1c57b0a194e7e11682a904951e9635c85d10f4921b62e8886ca73b0da417c539990be14329cbc1fd241d4e5636786c30c554e4e45690aea71f0e7c3a687a0a71719d4349538985c60c729c1c5b1097d4dfe344904ea6f7193421350f9a1f21e82839c5cd0f1641cc3d053398b6e12fa86ec39f21ba1e8298ac8290fed4be63288424a04f084481352dd8fe22182942c83d11354996130864f03cd49761d285d50d5e1e8a92ac4ed0ac149163a5878aa4471d0418e51ef80da007a8edc07322a145c633e8440a24704740c350dda2460be2865d0d910cd431e1c18262a1870df413150b98b9a1d1c3d050af8e8e21f284dc3cd0535145628a85c0840f19d410350738fa6229a823cfcb02d9407632981e29fa3127c2e04fcb8fd21f82027c045009d3e6e325875f0c421b7a7c6c04503c13bf632481e29d2701cc2214dff8c82476a6fec6491bf700ec0f24df98c8a06aa354c06b21b9103633681f685271d8c3ae82e325f1093e03592dc809f042c09a402b8cc218d438b868c803b007499c806f009e00ac74980fb01fe3e6c77e401d80563a4c00e901d004e013c99c925d0526093c3fe91b9047a03fc83982872006426a127c24f2172013c99c8ebf208e2134336802b1d26014c92e86fd03ee09b48f5843522de051c7e54293803a407431a90c7009e18b40d5c66f0e3e1a520c9c06f26490076027802b1d264dfc00e844b264a116485c401da6fe013c99c8ebf208e497400e90b90cf24c948a281ab1f1a4d1c8658df9218e18c414984750a9a161c8578fcb0326210437e9223064a426c92a8360832700ac7498029009e37fc6fd9327237a3bf425084030a8e426c0c9830f02710a4e0d58f8d268e432c6fc937b218d06ae9bf801d2172013c33c914500563a4c0b590c30a9a499200ed37f009e4ce475f904700563a4c6ff8dfb081a431c3248dfd1f1a009484d801d05263f2c35482fd06220c248658fd103ca45c45bf90af07fe47c41c781ab067605628b8c02b1d2619b4029925d2672210437e884d23d610d41928535250a058a7e8c02b1d26009492e9339000e01247e890ae8d531034863864903ce01043544fd19fa22dfa354cefd005603ec749429380563a4c6fe9244803b426c0158e931bfa3e3420690c70c92013c337933926fe07246ff8dfb0012079c17e83110612499400e8017021e1ab431586a9071e0a4c0d580ea96ff141c5bf4dfd881a431c6fcc045262a426a206d09b009e4ce475f90470cda4dfc0158e9300a649749789255061e0c447e58f8d21964a140b5863123de45c40158e93009e4ce475f90470cda4dfc0298df91bfa1034857804903ca039c8f98287228547be318802b1d2619b4029925d009e37e46fe860f0c2219548578507081a4d0c0fb870323dd4dfe99c806b1f96426c92a92f09d7f01b475f537d9056204c125537b8f0e430a9b1c04103c94d6632491c2a4a349448ce4f598caa3d629aac04526294d3e39b82eea69b19540248f1ca69708241479292a68f0114329831703cd4d1623a937ca66b18d48ed52af8caa012421444038132100a951c6210c221d8a943c6350cb61c3480a91daa1930c440f34f598092109a027c02b1d26013c957424f849e431c01584711d25151e2a385430b81013e12790c700563a4c238804e80a309fc943404fa19200ac749804d00a2013c7e592a31eb1432612790c7268e407431a934b266a42e4864865b24ba00ac749870b01ea1a347ac8883110201bc3ff86fd10de075c11e82f1224a3e340b292851f96426c8ff913926894d1e0158e93268e03d47ac5347a68e3e3499a90b900de47cc942c02b1d260594942534780824d1a261c27509854d2e0158e930042009c012901d1f1a4d1e0158e9301ea03fc7ac90730316095c90a5335a66a010c85790c924ba093c863802b1d26015431991faa68b09b42619046a6733d6401580f51d254cd60158e9300aa432412790c724ba47ec316863501fe40748039072a3f7196c38584c523f5093e0158e93049e03fc839533180923f72990c04726b121ae333886aa637062c90a53158c924bfe18781e6a5f701cc8b552df8c8246f296bc641269d093e0158e93049e4abe07d8efca55b126427c529b85c60d4a94ac06b2629093e127909aa50b06847e5524783420cd603591f2849f0fbc0158e93248e37fc6fd80f51eb2)))) (q (q (ReplayFast.packedGroup 6 0x36c0dd8d81090e35e401d8d2b0c8200e46788377071209843218c8d02f246ec25280f303a649f46be844d134a047c32185ad0b762f345b085310eb248a440dc6190dcd06ee6bc803b1a56190401c8cf106ee0e241308c8d02f216b42dd856b0a0214ac8dd84a501e602ac4d440db991a03840428d7901b6360401c8cf10a0216ec2d6852b191a46ec2528a8c81b702146bc8c8d07120dfc06d866f0cea19cc14b8d7d0376315424391bb094a113453e40db991a036c01c80e081b7323406d803b01c303ec62a40db810a01ec321804b090e1a4c392807a810b01ec3218049007a011c6958c5519e2036c042848101c21c9434941e398aa03ec64640e199e231541c4837f02fe05ec32c866f0cea19cc6c68d51052e35f402981651a16038429a9227064a47ac4068853086e132c45d41bb82fe05ec07688ba81c305f40bd815a81b708446b98d5124e219d468580db02ce360206dc4810d2d01ee06d80e100f635e4024803d1a56315404281bb043e08446c28d510c8e120492f41bb86ee0e2413380db01c23624646807b1af2012469582451491029e0b28d0a810b00f462a8047014e33c203dc0e1191a362406d83770712099c2df85ad080e18e425484c1010a0914695803b008a3154678807b014f05ac6c0407b808a33c420381790b5a16ec03d81e30ca63644298850716ce04744d4407b807631540ef807b08d6114c6c2927d1af901ee0228cf1007631541fb802102f246f442081bb124a29f44d2807b014e2af20ddc04519e200ec62a817d02f205ec0b28d0b1ae6489c0ad835b0b1206ea042c5ad0b7e101c26080e1191a362425480db06ee0e241338085008a35cc40d8cf1062223f4564481b99e2101c2d685bb1b2214c444940858b5a16fc20384c101c232346c484a90c72036c01083770712099c69580f318aa012c6b9808502660c4c57487ad12023642042c4a902f6277c31c8179027213ec208884b0f9e0754042821115c235449db8d0b028605a457585871b0103ce6958179130e008401c8cf1023a05e40ec8803109203cc20840e181c232a4077912719b903ce08f898681c30ddc1c4826701b6038407980fd004216fc2d68c3d007a00ec01c84c1193223d46428acb194a19bc40d941318fe121c9144c7f98fe32642d685bb194214ac2808ae8903731fc6428c9906ee16b41c285bb19620c84298881a95970874437880310924002079c0f9224e03cc63e4abd822e1f02480c74715dd23fe22c846f1b9523f60bc811d130d224e2838ae89037141c1798aca81c30e241bf80e1224e0a6a405c853111d200619f9226858f17bc9eb40e190020b1c0bf817b01de202c0708c40901703e4400c2c706ee0e2413380db1016240447a8c85187a086c1bb838904ce05fc0bd88fd14650b1e1bb838904ce036c405890111ea224c64282c7043a083c652919519110b1e31d8709004205e40bd91b91002206c4648c7d04e64b8416348938b5a16fc06d803d09820ddc1c482671016240447a817f02f623fc55e81d51002221444980ef01c2333a55ec03d02fe05ec69984a9157a09cc0708cba91ff00f464e88ff1a65327601e821d041e2bc42548dbb232a3562480c8f50b7e16b46568d47193a31c401e84c11b8612a451d821d041e240264ec0f91959202e06d83770712099c2df817d0b5a05fc8be803b0982202c6e18cad18e212a41218a3b042a0884480cd69232a37b2405c5ad0b7e05fc0be917d0982036c01d83770712099c34e8709120230f44058c890412196433a8ca50442501a405c21510152406121941111ff12a4578480b82fe05ec138866700a607dc405888b0de203ac2648c7c91fb09cc0758c7c91eb23d4a078ca891eb08fc1218d4291e709c467048c982fe05ec07548bb81d6330a06dc3770712099c2df85ad01b6362464688bb097e34ac12284a7119122ee6468d8906ee0e2413385bf02fa05e42d6817f039245f400f84c11af212a447e80ab117522d60be817f1169036e47a85bf02fa16b40bf80db0482090c64281c922fa007c2608401193a504c49a84c7281922d60f281c90c2a007a06dc3770712099c45a88f526f216b42df84c1224e036a465c3c307b923260be817f11f623f400f40db871205f41bf817f02f60a5447988cb003e23fc46480db11f5232e0bd890111fa232c06dc0db199e12a463e537986ee0e2413385bf02fa16b40bf83ff003e23fc25f84cf11f549b66b284851ba7374c107821b18a1374e6938215189935966b2821d042e349a6b2cd3f041e358247ac3770712099c45a817d02fe32a46b288f5003e07246a1823f1b7f083c46c48f586ee0e2413388b51aca32a40bf817b07fe10046df8dd3005e19b4030926d1a8608fc320820f237223d43fe526d8c2a079247ac6fd26f207dc9368cdc916b16fc0be85ad02fe072c00f83ff0c2a130447a8ca9116a07946a148b582f208fc45a48f58b5a16fc1ff84c1282a23d280ac21d202a21baa0ac5ad0b7e0ffc260824111fa504e25384a31931504607c8c5c91eb18540bc88f5048622d647e80ad116923d60f28c8491e705f40bf88f511e6007aa07c2411909501e0bf817d22fa326401d8045187a31fc23593430a0e32c43299407192550368938c7ca817050c0cd54098d0201d49a654078622078aa02c0b10311500e36086cd0c555006326864b0a51) (ReplayFast.packedGroup 6 0x34640f3830f18fe01c40dd822111fa33f20ddcd1519e231fc6908cc900f601c40dd4d219a42361410f8d2a9a43088410d8d3e99e3345465680e118aa31a4664821d189906ee68a8d0b1b0a087c695864f199201ec00281bb02ca33c268ccda3044235ca68acd1501c233260208cc89a2b32b493d8dd31aa234ac1088c54987b0fc43dc4727809236da075c0eb18d91b8e68a8c5881d732b42df85ad1b7634643278db704b2010402484bb0dc634240758c3c8dc71c9c96986e29a13342462c4c3d9a3236dc0208cad187934666dd8cad18b232b46dd8d191122345268ccd1918b1344639492d899eb344467a8c689a3335541088d2e9a2b368c10f8d2e9a2334446b082111a7d344610c821f1a4d34266d182191aa933d6628821318993326327825f03c932b6656806502f205ec8fa8cc900f532b64ef8cad007234246568d111a2a4884047817902fa00e409b89df0b5a16ec242847f0a52364469b85b507120dfc14b85bb0ac205ec0738cf501a134460bc817b19930fd40db4cad995a48846644cf59ae6083c6aa4cc993be344467a81671b3d224633a8890995b277c68c8037192632b40788cc89a33277c684cda313be342468a8d73042e355268ac0671bfd34264ef8ded1a5e084c98f8d54959716d41c4837f053e16ec2b08d19196e342468a8d211a4a14dc13a8aca9bff4aec03d4ded807636da371c7270c861b8a6e5c1ff06b136ee0bc817b245d32362da813f0b7615a41bf8389052a330c6be8d511b1a365464682750a7a2cf237dc6770df536de12c93be9b4f00e409b4d9182fa05e418b81349b13194c86446ff8dfe46e26a3c38906ee05e40bf80c3018e01041314ca982fa05fc0e58075003d31b66368d4719520e241bb8d8102f205ec9178da69b03098c66ec5bf02f216b40bf80c70182010c25c4c6d9a8e32a42df817d0b5a05fc0208d811a8e32a46368cdd1b2203dc6c44d91808205e40bf8d9098db351c654804102f205fc6368d891b23095c0604c6d80c603fc6364d81a2fa12e48fb4d479a8e03ec63640eb84fe03aa6a3c0f1195a33726a1c6670e16118c1098e969a3743240f3830f0a59232603788c8916b011445a4cb18c5e086434640eb82fe05ec03680ea995b018c8934ca58baa0e943d14c9da1aa0f7264cccd908ae334a646c4c9098e375a644c075249d31f640b8838987b31f407880f5187931f662080fb18f932160bc817b036d31fe63f8d510442358263fc215043236125b0c7f1115a1e8a575c26f14652b2e2658b3c81c32b2c0708aeb01fe30f2575c0fd01c12b2e070807b00c603dc07e8c7c93bf05e40bd89de81c301ec64680e101e2330a070c06301c1269601a8641134a37fa55ecacb157a11442338dca959736cc6dd845b1b6d2af66e7844f1bbd277e1f981b6934b44c48de4937815a28ea03dc07b224e24dc07b8c7c91770e241bf88ba926f03f403d49298c861c648d949018cea1a5247ec1651a3523d613086e491bf03cc34948bb852e2322449c67127e5216e0bc817b03710a76022829c900319bc37b468798c2114462e462388e2118c62e44458e3619dc8ad41e3843a4cd2053c17d02f2011409b40858d42477203dcd7300f602146c2817d02f6029c0ac83430f0a3652053c07b1a16029c222856b03c605f40bc85ad0b7604dc9cd8134888b342c0428d8500f61e146ca816719e24a243c38d90814f01ec68580a70072078e0b38cf0814f342c0b48c5480f702146c28c8d02f601ec0f184451afa197c0538c55007a00ec6bc8d2b08a2084c6b98d5126264c9c4008d951082342c426805f0a7a10d2053c21f043234ac6b98d51008a33c40bd8801014d11160f1807b010a36143118c55043e1114695804519e1188e0f1807b1b0202146c2803b08fa34ac10991571aa1111610c8d731aa244e405341e3810a361403d8357004232342df81790b5a078c01e803b007235e46958cf109764c9c252884b0f9e075c08e897a86af18cc31a8d79009234aa0ddc21f1ae64bfc695407b80f636020b1c17d02fe189c906407b810a3614646807b071205f41bb817f02c6007c0e481cb0c2e18941308d2b1aa200b431a8661042606ec22283570d1a220c3ff81d70c46472407046238a3e147467882f31b210d5e30b844b08e2115c2138c551afa14741ab8d910f023652222c07b010a36140bf817d02c6007c30b862506ee0e240e48261039635443308d2b042606ec3438c8d01c236140e48d2b03963544109848311bd06ee64685bf0b5a35e425d84631d2e1c0c3714163810a361464685bf0b5a0ffc2008d790976118c2528929010e1232042cc8d00f616fc0be85ad02fe02140b1801f07fe10046bc8d7d0976129422689290376360424380e083770ffc6bc86230c8616b42dd856b0e4a1b7c3d38d910a5213fc49b416382c636041bb838903920984312808500f6190c64685bf0b5a06ec25d87250dc506ee0e48d2b06ee05e41c2926f090233c4213851d1b220c8417988b7015623da0b1c1bb18aa058c2228d7c82c711540dd8c55191a0724695802d010a058c420885b25ae35e242dc0f32569058e0e58d5100c219b40be817b109a216c93484351a16365429a8163068635ca0ddcc8d039234ac0e58d5106ee0e2413081790422236405588b281e705f40bf92a6810b02140f140db84ea2cba042c07b010a)) (q (ReplayFast.packedGroup 6 0x2b2e1df83d8957b12ac25885c093cf192c042492982124d3a46fc0471e41232670c820f1c2d22ee78a8f290422386a43cc5830b0215e45f4486b82fa05fc69f46fb8a961de2343c6790ded188e03091fa892b44ec67e440d800a458a1bfc41309250d5e24a81f6804b00941ab8c5506fe03dc620437f804a0d5c6c8806f18c20dfc632806b189201b4628866d009a31540758c6d08aa3c14807887f18e2215463c880f0cee33c420643578d0e01ec0bd91f30d0e01ec6978c6d1b46188c22591f7096a0d5c0bf8179018208f425080eb1a161bec65d46878c46112c697837f18da16d42dd806900ce018c032856101c247dc6d184b50d0e0342311c0e11a5e0dfc63681790b6a16ec0bf80c11b464a8411e862301e60134034806700c601942b080d10d0e2af4337867110d63234565468782fe05e4060823d23ee12846368da301d60d5c37d8cce8c4731b469792a10c461a1c04446fb8c823542343cd2f23ee31b40bf817901821b2411e8da3229e0dfc026806900ce018c55e8dd310d60d5a311cd2f23ee31b40bf817901821b6c37d437f86fe1a1c034847d11bd0dfe3438401004a03ac636817901c231541bf844b08f611d46348c5d0e2e18cc3118ca9004200fc0208c45189a279c63a864b10f2220c976868d18e2197435091dd0e6631e243cd13b0ffe46c447e84a1047a031a311c47518ba11ec6348c550e2e112c62886611e364cf4620888100de1bf4311867911924514136854d03ee0174624462380de22ea1bfc37f004a038463692a10d0e21e43118c6890f3038432186731a761bee8a7869286ff0094070868718da1bec6348d211a76310462a840107120dfc6548c51052a09bc4948c7109922c9a37dc02518da03849508c5d18aa1a1c0758717193218cc0028cb711064bb43468c710cba4cec2a58c788d0f2dfc01286fb10f231b407092a10d0e31743198c610cbe315407587172486220c64c8cb78ffe44ec3198021007e010497e8c451a4e313264cc0e101d631b48a78a8496ff1bec46f88790df6018c5bf8c9901ee334a64cc0eb0df621e45bf837f00ce0e2403182950b6a16fc0328c6d0b5a16ec64c8cbf196e115c782887f19ce338264cc6fb10f203dc5bfc37f00ce0e24031829502f635f46618457098e2c9c06a8a0a90f321e46e7802518d2361437d80eb11be018c6ac80f71931237e95b807a8df721e4075844b11be2dfc2418d2f0df636146e78d59224e03dc66c4d5980ce018c6b0926b19b134be002803700f51bee37d8c6d02f205fc69780e08df7038422580eb18da0e240bc85b506fe16ec0bf80c1018608f425086c906ae35a4026806700c6019443582950df615a406886351aa2333e6d98d5924d6333a6b4c17902fe030c25080c1047a35a43198d51224e32ea6b4d1271a15354601a8dfe86af34ac6bc803506ad34ce030911296ff21e463680e11a6612324f3cb7f05e63fc246fc8df10f20384636848d0086453a46fc0e118da00dc8a7487998da1c940128879090e120462a8c6d0c8603ac46f91c322ad237e6368643120121e6636864323664e2c636892901c2237c002817902fe21e411e80c090f331b446f800501d6009432191b310f201344f392a100c621ae0758d5118da05e40bf80c104be21aa6a8c5bf0b6a16b42dd8d691b86375c9168ce090d732ec68588fd0ffa1bf443580f7197d342e07b8cce997703dc65d49e7804a03ac63680e12542455a47ec0350c8246e246fc0eb004a31b432191b310f201ec95088df006e455a46fcc6d2366190c46f487987120dfc14b8c551afa354443c88fd00f600dc46f48fd9afa01846c6817b00c6019466188fd1a16132c13a880d26e2279a8d9c72518d9455e6308c7118ba31442268f04a29f05e40bf80c121931b540614d2180de34826e9c38906fe46d26d1c17902fe34ba6cac06d23e5009607f802499d700548f648798cca19b46b4435781d631b40bc817f01860304250823d04be34ac3208dfe804b33ac6d18d7d08b2009407583570ce236540794357804a0e241bf817b06ae03d4661806d10f2374a6ffd1bd226246e26cacd9501ea330c036806b1aa221fc6854dd3852e039a6d1c35700de03d46614d919a4201ea43cc87918d9355636f80bd0dc1352e39292409a7700148b5402580f231b4070802508964a843118d3a9a7f0724020801e804b009469dc0ff1b0934ce02184b523ed349602984fc9a4305ec8f94025804a33ae00280ff06af03d48a74025804a03841ab8c6d02f205fc07f80c11a4244c46924357a3ee0382012c35701c231b40bc817f004200a401380251a66193425a92a10852032423a825f1a7633ac29387871a9534ce6648d3286af038407f83569a5f097c0604d278246075a1abc3571af9349625084b5236235e2690c0eb18da08f412f886f1a550d5e02a8c6d02f205fc69080eb18da05e40bf83570186030425084b5047a097c6bc91b11a56212c3e7886e86af197c0758179008601041ab8d791a563494063823d10de1ff4401884d109247a426791bc9a4b010c6bc83570cbe03ac25091bd1082182c426933d09ae47a2690c0210052009c6bc8d2b096a097c0644d15800a449a673cce718ff19dc63f4cfd8c6646f2678c26d18ff1a8438d86f891fb199c43581f704ea330a075cc6d01d606ee68a8cf11a42193c664807b000a) (q (ReplayFast.packedGroup 6 0x18549ee4aab875e056c905945d063a077489e4a0185c60d3c0bd81a128be2ad415682e3075e39546bb90211e660844076838f1fbe094476b48a5a8e230dca5094a52512528c5558a01277a275c0a08f33114a3e9a555caab294b527c5a84aab95564a26a448a5495574a240d781a11556528e535948981023952555d3bd130239547d3816502d2020c0a39393209a2a0ca448aaaa94351c4a504a018ece03549de8a00a94352740318b51293e4a26799928901b24ef454d549f855a2ad2a4ec3af258a4aec04381db06320e0c1304ff18bc63fc2a4dc1dd0c8a0c6aa4cc38f0b7a0282a4bc115063152563388776a7270e9487187f12725524e20285c087c731141f18100a92307b45cc548f8c261a52a46c6ed1835411e1d2904721c5522e181838ea913161c551547187ea51c2a2fc3af00ca517c04347d58faa3112a2fc1db28bd51c6a388bc2a90f0ebc0ed812d063121960318864a90b07b4724548380ca06b2a40c03704c151fe147942f02fe0094070801f0d5e02f46a34d739ae63ccc39f838e819735cc799838f00d6032aa3ec1dd18a1103e032840ea8f707fc14b547585c639546bb9475069e0d4c0338f66a8eb0b8c0bd8151029651d2a3cc29b052a19eca3bc067252541966e186f30dea41946d15475a58a50e2832c79726f11c1683290610e0a418aa39c00f018551c61eb87baa8df489c98c546d87aa43926e1c6cf1b8551ae05c8260a8d3020c2c18172a367178c8d954678d16160ca32ce7f0e56396aa31c5d1094e1e8aa30c3bf07b9517e01c8318a8bb0b940838318a8b70e643d0545990660f826e9c1791ba60e3aa11d423048d515e33b877ea8771b5413253cba7960e5440a943aa6034c045bf545583a20c6aa29c7a7063d51461be8268a89f0e5c5bf544d87864782a25c43b0ac951262d385b70981511e3f482b9287551160e8831ea887073c9c55441859631145bf80a3180e1b548a1543f8f46446462253838b4a4e0aa1ec79904660e3a514ca29169d4d3e05f934ea87720d41ef5439875e0e3c18c81db23e150de0519188a86b221c35e54338792067aa18d0d90f4550be0be82e521c950b62ea83a52842061a9d1c0df274550ae3958298a0e71d1c2bf9072a85304b49ed54279e664e648105425a3ea06b2a11c1d10631508688c887ca83f205c3f6541d83b647e2a0dc7410f41506620993f0a7bb4f74315875d0bc643c26e9c3af04a2374aa0bc2690e520982a0ac75d0639504e093812d003d50462fa91aaa81f43540cc540d8786327462e540b882612f2900c3b12401501e86a819ea80b141c9a153e3875e0e0c1818260a7bb0ebc18d831d03ba063c878862a945303545144b85826206fa053c31d0636029c1c74b35970a2cd49de8a8ea7af051c0b752cf807e4b3a9dfc22b071d4ef60f69020a76f0e0c1ba83891e4d4e8e06e801ea7370b9c356538f86360c7402281e48fcb1f9441d538b85ca007a9bcc3af21ca4434173862aa6eb177c209900f0a514dc6066810098eb019c63a4b61874617545b08f20a69f179c0ca53458146065299fccc906414cee8fd8005007a45142485335857e0ae452152df852e49f414d52d98932126c11d52d7846a0a7a66ec5ad0b7e337425f52d38086124a793d10d1e4e0e3a95ac2af05722b0a953c04124294a265c580d916294a1e41a90d9189949f60369292a4f743ec1f0526b85ce0e3a92fc6130c1e1dea927c38f221a08cc31551bb875e46ea926d24d167e035c4f6524d81aa036450c5243993a46aa917d0f123e11d9e3b38a9aa45b0ebc17e924ca447010c214521f802e057a906c2bf055e295239cc7390c5547ee249848900d245128fbc067040943b611783af004a43b413051ef817e06fa8f6c413097147ae04d823aa3c3035c2fa819ea377098c8dac2fd071d46ce0988194a3630ebc2f380bf032a0c3c1325157855e460a6ebc57902e11ae635c8dd6a29f08cc9565137907a0f72891c3b5017e099a889c3d3071d427e09f8170a00f0104803508d829217cc0ce500f8b6e12e27f8c3af026202fc0ca46b38d664ef2792c2bf07c13c862ea93d49e3708bc3ed4f0d8d6a175488c93d49d2f0c0c1344dff84ca09a411782d69baf02bc1254dd383160c626e7c0a30201370e1d782cb03ba36ce11782629b471bcc37a862a9b23179c9f1460b889a182a311c4570c4532c63308cb09b1b17149d1402b843a00aa6c2c45723f535f632f92429af3118c74b4d6988c63c6a646c651191935862f9940a9ab30e748914d51843a4a1a69fc05f201d130e02984c285c3071c17047c9838e1f22661c3a1198531161d28c4480a301b40284d3b806a4b7a697c5cd271d1e961d187a49a4f011c9a24d218c92079a685c217267d33c6200921e8997132c384866504e61a743784ce7a13e1e043c2908c92530c1c49448df8ca2237a654c401195133660248f2499a712149ba4ccf80ea4782661c5d3280932fe2e5839d0b0217fc89b93fa997704bc0ca4cb7874a17543f490d9030e488c43e4ca18b9a047c1d2818699330e5415c83d8991b10842f393dc98f3173c9ea4b7f8ba62dfa63ac063053131c62f585cb0bfd31866518ca10b8104f609e819c98bb17cc0a1819c98ab0a5c14d809523dd31461d790c7063531361cc90b8988b17540c44c418a6e3c325f4c0470a324dea5bfc0ad0311) (ReplayFast.packedGroup 6 0x1d643a080cb05e22d44a3f8b05287202ac1d0822d054e1fb43f587dd102e217c080824b048e009c04080830c76075c4018849290e30a42e79480a90f128c69d5481823e15fc288547f81b2306aa39c5df09712e5e1718b969153047c9c947a5a8e6271235cc3a30f4a22a435c54758bf605540d65473a8421d049828c36a8d719f43bb41eb83d65272a2fc3c5173150e663c8c28a843032c58253b18cfe1dda987c2b1054e2c02982d4211e4146c6a0f8246a04f0f245154fcb960602ac4e14f998b7216ac295478981f63872292c525054e0ab4521452594aa0ad45614301a1f60f7209ec5f302790a4e7e5817284b7173c14941eda57600dca3940cb83da1494065879510b64ec40658525037e17a40de885b03da1e541d7878905ae1b4c3d6836306260c041e9825b03291e2606585250f12391e36987bc9403391c7f390271cb91e26292920d019628040df85e9037a216c0f68795075e1eb48d88f990e821d643ab8311060202e41b18263245e2ad41f088370fa620e440883d308521e24342868b28723224982930f28be12342c9545f891e2fbaa1cc68506b21da43c5856b27a6391e7238219043e3f329e9c08f25764dc603484888f131e243b4835903d60204113522f834a05440a5922ea61f4c6495d806706b14a26347872c9ba715fc3f18172940314945e149098b9e0e5c149c11f030d07b6500852503da0b2c3de422384020a7a0f6c0cb0f2a0ebc42d81ed221a14940df85e9037a280416b86d30f5a1d643a8875704460b8c1498909287a521c11881270406005430e90f104120694a4e4203a7da007c10181512939088e06583af0a4a06fc2f48a0105ae1b4c3d6875903da06f41508bc317322ad41f088370fa61f8c41c87dd0e8230a4040857f0f1605c40b9876d027e045461781950bf6028c9b881ac83db14940de83d317322ad40658525037e17a41d78a01037a0f5416b86d305420dec5e183e1106e1f8c41c88110f5a1d645a881ed185202042bf822302e60744a4b4b3580c6019c14a4a018a4a032c3ca8b35140214949874a01940214940658795166b216c0df85e9166a1e9c1d78f991ba641261c1830504c53e661d78265062e065259ac5e90f2a0ebc3d68b3507063e64a3a831e9f330ebc1819288966b0ebc1c78253063528062928f9906fa14940de93d30a4a032c0df85e9241a0ebc3698bc304c6448c3d681d103ba1d648288a0120922ad41f0883910222cd40f5808104452cd62518b34a6ff0864827520da41a29d41568b1ca513097c0ca452587e6149274cc3af05fa3a62723ce390426391a500c429255e010c130452581961e54292885b051e2ad429283cd0592032c3d8937f14024a22a13c3af03b651aa944c2c925112806117867514024b7a9bfc22f223e2804944d49b186928a61d781db290128061d791c31a6e07741314525956a0fd42924909875e0e3c12683188e7f4b1401c8011026d1496065873f079e1ec4a3f852514025222452c67b0df11496a3f88a512120b8c1a8949d034205547998525204209d4829490992124a22452d47f16a22e640f693bd284e47dc45247678bf6054c0d6473f81961e541d783e90f6206e4a3f81790ece0b8c1c7945f0e7e50e4799937f1451517e171949d28be52223b3d47f16a2524481091f70ecd50e633a9438a91f19c4a478776a93f02b40c2547f855a0b0c5a75441874a2dfa871c221042a40ba832c3a521c5032e3dd83e901961eea474c5b30359032e1f9944101960b24a4f81cb037228040bc906503fa07fc14787b71b8623a4a3f5065819651040dc82c9293e0ebc832867b0402467c8f9910b0f6e1b54a51cc1b099e301a832c179039608bc94992df002a41943db547fa8fe1e5c3cc862aa943346462c547583160982a20c0cb02f60ebc164949f039628043db8dc328820b8c0ff828f287a1e5c31588e991d2020462d544181960b24a4f87b7035e05ec1178c37288251d414d5441956a280493e867f0cea271404083a51ce239a4a2087812841527e1f980cb059208bc14a911f293e005400980630f6e1c7c8328d091569527e8939474a93b0b8c1a7549b85864dfaa3ac7b712be256c8325471810239c2a1fc0830b0605c29eec4ed0a55032e3dd83f301951f5605187d4a1930e942ea943e9d33094c1c7498fa1920982065c0cb0f7503be70d80fb1d31032e1d7898f28e2032c0dc817914021d9c17193dd14aa020462d8dd3071e1cfc72a8e1d01de383a9eec1b9075e28043b382e302f22ad41568d77071e1cfc9ee476783d60814038876714aa2c544f68081028238b23b3d49f29121d9aa1cc695075e526a9eed24d1e651d9e3b39426931f263c5a84b499c3603c4706498fa8e2032c4c782e316920d4c33f8209002a2ad41569289810251d25a4d47101960ebc4c782e302f601c40a582090c3618743078ab5055a35dca1c838f23e2076c0998aab8eba0c6a500c0672939263e0f591f716a2527ca1388a581b2522454d455b80ca0562065c3af28e230dc45282e306a20d3ca2f80cb14aa263c0dc80811caa316c6e9855b1c1e01ac0778e1c931f04fc17183af035e05544c78b49010232dc3f08dd681972294171834f28be0ebca388a0103722ad41568d771ba6395406580ed1dad156e1d782e302f250f4a43910d1ba60e3c8d98aab0ee21dcc0a7855b23e2))))) (q (q (q (ReplayFast.packedGroup 6 0x7c9878cd9046a4fbc04e938d014d0a2e3db809b0f4a05e41d883cd053a185414582e301961c7c9ad942105c60ec47b08653025a062c04d8ab5056a1ae40fe8291010e03ba35cd49d26322802145c2e30e660a2c687461581360f34313829d0f4a032c30a86b88c4f07340e582968c2b0b8c313861526b7344c3ae46b98f4a0a7417180cb1a261e940d7809b079a0a743a0942105c649d406593bf000e2e9c071935b05360ad411586b8a77f0ec40bc91b1024e063c0c5801f046a4fbc04e8d0f071e1d743258651271b13049ad82b51aed4d6e54d84cf151d49d60fe939700d60a62935c2e30c2a4e3a14ecc37053a1eda7e5d0511fbe091476b4d13876246cc09892b4853b1e940658b05053a49d438f8d1305ce445455a82b51f95344e0d783b101962c146898c07174e49aa93ac0cb160a026c1e6927507064d6a689c86d099e22845c58d1314314d6e14b8ab525be0ad433a867f1f9549d61d8831d025a49ae18d80cb160a4e3c55a901f0c26183c15a87771f97415482b8781209d0a763d281af0762257c0658b050746026c1e68741053a1bd43798b991f9646cc3ad87531b4633ac8f993fc9f9728ac68988a10f421734614429d8f4a0ec40658b0501360f3414e8383060e0c147e5926a9b2b0a6c6ca8296a4d70a6c14b806d156a4b7c15a86751dae3f7c82792bb23b3087c72a429d853a1e926b9c65109810a7606581af07622c1404d83cd02f22ad415a8d77071e08ac4578c07174e46c40c5829d1dae3f7c12290510e4a413c07882131ae640828d8c3191ec207927e5c0a3015e06542f38c069a27434ca088c1a998f018c8f949b18c9e1b823d2c1bf0f4a032c6898fca91831e6493a428b85160d423d2c7b7037205ec66382e32842026c1e683a71a26032c55a91b10dea1bcc38d88c1063633648ec87a51362133c72a89ab049212f28ecc0ab1aee4efa460c2e30136032c3a09305010223044d884cf1aee39544d5838f049212f4145888d06a146c666383a705c6032c8d8874106364e3c98786490e5946c6a108cc701360f341d381b902f60b8c68993051aee414c1c789b109923ccc0d091a58512483a7e5cfcb1dae46c41248e54998f30dca10809b079a344c06591d9198e46944e2524d89da161c2ef84130a5147663a09305138946960558ed6a2f705440a5801e9f1f324403882949d73339c84a4d13a8420ad455a4cc79996331a687c79724d5332e01f8041063d3246648829a998f4854060800f046a4fbc648c2950cf64a4a63ec5df22f52d269ad84e68f4b02044c04525810229d2124d2bb006e003c060409b98fa06f43d285250bd205e4065881707661e5464882e307a60b441c782490f5a3e3c35281950476003c04d92c501df2d2407a80ee849309246488c7d01961e94292879505c60ecc0bc81bd07a60e3c3de82d10bd2205c3a087590f4e0c4c0ca8eb917860f8441b87d30e5a1a14614857f0f1d30862bf8c20992309241b18c7d87e609225dac7430f852e9e2f383b128511e9629291a50f49206696292bb03291e968ec82488a4b4e3412442778e661a6c3ae4249a9361ef406588170a4a1e9492685e90f2a0ec40bc8b51284209dc17183d3294e0e3c40c87ad10261abc39486bf1f1e08ec04d94750b1a2e9c1e08395295231f41244ba7976a2e9c2bf80af1db520663d2924d16a2526c0658817284208b45e183c1072a52a441a82d127810c9e27a85c084ef2d443d283b1249a17a4a4d80cb102e508411687bd28be2f0c1ca94a9106a20dc3f182770f5a3244394872501464154827819501f61e1c08a817284ef032ca4d881716a2517c926852528422f0ca5488370fa620cc40c8835072a08b43a08759173230a42bf878b1a1e306c06c8cc7199609dc193881c9a1f03340d08277064e0cb46878d1310394f066ba8741102a17a41d88d712782207416d9423032a3b5c14e82451fbd09261718248a937526c29254a9872a0f7aa53c759240152963fb87e302dd32568d7875c9923205412381d119220c7c0c58c94927305e487885e71271526e0d787a4a56b3d849b18318a49b14943d291a5835e1eea292c1bd0a4a493407383f51e653d8618c865306392f6e26784d917b506960d291a484930f4c1244c91902a0ec495a8247192207447b0545580e6057aa11c3b10146062ca11511385c6444a95ac81528aa207240bd2b5102e2c7235ccc370d72301a124c31b071e07441158248a92f18bc311530f8636193c9c752d9874642e28d8c08115652c0e96c838e8f4b1e944e248138bca204a40bc2af054e2b623d2c7a5037d204e36887ac8f4b05d458183b30f4a032ca4b8b51261e50841d080ab045a204c8d882db05c6517c4158599186a4f543f68817273e1abc35b87ad0bca301a9dfd3bf2361525e3d88b02a83f507c1254b0396062712a48c155293951161eb81be96072c0c0df4b9780d60562581cb51074e05d43d280cb29222c0c7e583a1054e08b48d882db10262e5c581822d054e0f1441583f51ae9204e1d087e71026060ca228246a3630e8418d831d03a204548d8549196a20e9c0ba87a50f260e94a1080ab054e08b479087e70fda205c12381d106360b6c171945f105552060408172a8ab0b6ca2a8246a36346c40c15445822a5112292c0cb0a4951fe0219214a87317ec0d64803a1c221f23d2c9c50f4a) (ReplayFast.packedGroup 6 0x4dfc72a5459a1a65162a93c5fd037d5276035806d29392aeea938abaaa730ec40bc938ba21a4e2c1c74abb95760ab41538a3695772aec15a8a4aaa6f186c307875c955707240e78aaaa1f30e6487c4aab8c52185c55550fd989a0e6487e55359db609147f25533a05a421c10982191fea00ec733553187920b1aa97c4dd14f954b60ca801f0b4e044aa95c31d0e6650567b09414aa533ea472d81651eed549e15c82af057e28caa8cd04d1caa05ac7ba40ed9e7e399c0768ee2a43f003c90f50fb998643eca5453b599b24ed490e84bc912f1d2c44b55078e82541a613c6530ebd2ddea8c8c2716ed54663a49518a99f14e479a535b802e00249ad410d86920432414c3bf105144160319104a1e3001ca674f73800e00140714739a1e21ce42e04f659ee63dfc1098f649e2f3cac78b82131e81043608695258e760bba0a4c3c70291548e0e98a74a69f0ed49a75521966a021a65dc5e3076a02e465d551f80e2454a4dcc11d137154762fd923aaa372ac40e98b00aa331d1c5b75517a58a00e4008813a85f30e4c17c551587ae06f2a89c04504c154461c983951599543e1cc87a2aa1b010c8fe550b89e617028e2c67d238914fe431853e903b08b41cd881caa131b548915507822a0be27d0c0071f41541605c8194aa0749ec6ac5501876e0e3aa7fc6510ec553f632786de912f0e7444b9466a9f7027424f54f9802e004407254f78bbe17042568530984f1d2c61353d78af24f5aa7ac7370ebd1ace1d286b2a9e7059472a54f1807e04d239ec73d09ea0bbaa77c3b70dba149488354ed87a2447aa75c4f70d5953a630f86250ded539e00b80090185539600b80c2a9c70abc980c39726010bde16e82f69373048c4dc54e1a8ce446469754df86023562a68d4d116a153761f99052912f049444b54db85d20d4aa6cc3bf1731533686994cca9af035c6b054d587e63b5aa69c6730c555346a468c34a99f0014072547587a651d2411c73327d61dda1b7c82306dd53364198c98a9970ae41f054c9a95e529aa63c1fd052953161a28294a98708bc88594c184c652fe0208d20a65f09e499754bd843e413aa5cc6450d2a186c3af54af8fe222b488054aba24a3dd2414c82921fd4c5698a8f74a94f17546ac54a38cea49f2414c82907b1519e1ce85cf024a061aa2fc83528c1445e1d285d50fd2436488b46b3a8824464359508d878e42329e0c60f0ebd445e62291170f454d160248056a62b4b1401c8011026905260a485f306624c540ce42f787b243cc17b52758c8a1d7a895c0a309792e86115882a912f44ac17c47a580120044043452584ce098c14ec04123ad091e10e821b1cd1080e020803f0631063e5cc876d185d026ea2f809b0f79032e35080a78cf61bda04dc0cb28be49d4a5c8179014e0ecc3ca809b037a0f5488685e9031e0b8c10187ad0e521c6c1238195025a049ca57829901de07f4962424783164cfa101c09b28be06f41ea94b902f2029c1d98795031e0b8c1c78235118244342f48247032a0c4c096812712be080a123c0a70eb21d0404d945f037a0f54a5c817907661e540c782e3071e08ac0659275014652b414e88e90e4609eca3a8b050b1a2f0c55a8c2918360f841ca80810afe20d441c8837102a1f743e9824727821e3c109903e853b52e414e8ba70196029c1d9818f05c61d5c3a8945f24ea05e43ca809b037a0f5488685e912be2f0c55a8f271b460f8404081ff10720a643ee9344853b029c3ab87510eb21d0404d945f037a0f54a5c817907661e540c782e3071e08d446080cb24ea44342f480c5093e0584a55800d0012010c7938da303fe0a74a3a82990b1a1cac9f48be30886149434183e10ed2225c41b429d835206842e083590ee610120c7c0a70196517c04d81bd07aa52e42f483b306c6257c14e87ad29661ca438d94a707064b7c0c78194853b517c053895f297205e41d98795013606f41ea910d0bd21d443ab87a71b460a740ca8307025a049c79387a5295e063c100872b294612fc6c885b1087a06b434181530ef10a7605387a70eae1d44a2f80cb12be0d8ca5c817907661e5404d81bd07aa4434a5694a307060b945d380b5053a368c00f92ad053e080467545258a4a29d4a338ba0a9770e5412554b9a8be06faa5bd1f300de018c24654b5800a04daa59c3b3261e1eb2a58c31d008a0c6aa57c1a921e24e8aa53c18b19920c7aa2fd45f294e30d2a56c18b256952ae00780050189529e26b8c1aa9370ecc3ac85e10f59526601b936aa8bf1ec40535429883e04cc8a45423807a12f2a10d1b100760c629fec44b1a752f8e2c1857f17c5459e30d869491d305ec1e8833f11d1187630e867725ae007a474c27f11d2459a053c0a70f754f062648100a77f10e4248538d846a02d49a9535b818a0652053c3f5014e1eea9a2c3b1019a4e8c0808127268949d699a828d851a2b62053c3f3014d1dee31086190ef549ae2c384ed1273104c8a447a5803e4e8c11a94988d7305449cb429d83520a7230ac64b0dc10a761728387039e12845d3893927450a3615a8a7483bf077c18f428b80e20a62053c0a70f75063e313812d024e4e8c9f782990402007a053c7a5053a0a2c1d882e3063a062c0c78127025a480404d83cd02f2032c9359421014e2ad415a828d258a4c649cb428d81de35dc146838e814f0b8c18d81c924ea)) (q (ReplayFast.packedGroup 6 0x1e549a39622ac8709c452656418f0631eab11cf990eb9496e225926724b645d4b11963f88b2113462f5623a4ce112c92d91752c46318c2328db4a4b7112c92d8f592c7716f42d5963aa4b716f42d5925b2c7712ec66484b8a4b7496cb1d92672c4649bcb218c6308de373292dd63b08960de42d58795070e16e434c963f297e5904b22852d24b60c72b22d2672c460c4428e8d9d2c87116422a8c66ac8358ec22586992c7e33242de85ab097158fe2de85ab2c7e336425d563f8b7a16ac36a84beac7758ec93396232c7b31ac22c8dd0ac77588c93391d2ac7358b48ba563784e62d02b1acdd1089a36f2b19c46d08aa3742b14d62908c211346e656299b6a11546dc56238896588caa3962883c30e2c1bc81e103ce193c133563184e2295ab11d6232c42112c2388dbd22ea58b4b17d6212c1158b62de85ab0e4e574c25f56138f2e36e4b1596131b9158ae3c08d992c1e371ab14c1c92c46317c32a85b3080216ac3cc85bd071a471463d962118d6112c7ac846d18ce1474b13c78118ed588e2319622ac4b203c0fd5623ac421194635844b2a8d58860e4864929a550166d28d991b5a33dc3889404a00300a4800558b8f321e5c200958aac3f1c5c3858d8eac3b19fc3ba5619ac32357cb078d6d2c361e046b7561b8f2e584ab0cc4010f3216f41c685b30b5607243c28d6f238a194c3c38d6ca8d71e5ca355617ac1e31dab0ac46d18cd584e33e854b0ee958466e387871b71583e3cb87950622309ab06c3f30ef9582e33c8dd0ac1303fc6c349b181f2361a38ec71d1361581e3cb87750eee14d419291e4ac0b46341275337836605728f2d33723c9534e3cc87970802534a8fec04104ae47f2b01c7990b7a0e342d985ab1b9236d420091c4ac0318243be55ff81f6325aafecda90e5226c2afdc4a9237957e628e875c93631e643ca8259136157de3ca86090f6d114eafb8c671b9a114c6dc55f7abee317c22e8db4abef113c2348c62a92b1e5ca4a55f588da118c6dc55f38ac21de2af8c5210eb957be22b84631b6957b63cc86790e0157ae3c28da0abd3183c3ba55e78cee1c02af2c7990f2e07241ff86550c5536c63cc8d571b321984976933d1b561c0c3434d0b8f0a36c266bcd5f1b06342c66b55e38c6618c46e34b49a90e128c5a455e1842e01841ab55df848246e2aeec059042e09bc1ab55db84823b0a806c0672019576632890da8d7b1c1c34e82450d790d5e3308356a98b0e0ca62463f806218fc0ec55d786220a72aeac499097d574e12b8cd8a3cb19b48f255d1806a0762a8dc06725912dd6a8d8b74ab9f13fc73755cd83a63f7aae5c5b70b5214a2ae4c5f724a9571e2ef8528ab8b019c10454b5802252d2ae1c141078e1fcaae0c5dd0329436e2eb858521b54ba6a0086df0f324ba2adfd13710f556f61eb9526ab7719cc22055b98d8a4ab2adbc6d70eaa1eb2adac39307b956ce2f585710bfd229e697874d114d56c6036919497b713745ed549f8ba6527a6b4c2171ad14fee1ce93faa9d70bb4a7555af87120094357837704cd31563138c549d4701ac75155ad8762504ca218320ab37106c9c0801eaaab0e5cacd4e3f9c7e5552ad5c8a9144551f6322947caacf10040e59566ab5339d42318e7eab4f0c6c9908318ab4b0e8c3d055a3802e04daad0c3a10311567e1b88352ab3b0e64a18559b86020622abac6472ae9566628f9472ab2f1944214553181aa54c2acac0710d05564e1e18c5cab2301c490547ef996e31141c187eea8670354a19558f81ee03ba703c0ff01fa381aac6c00f000a0302ac5c6810c55488e25a9222847308e427c558981ee03fc70f44519cc61144732556fa0f2114c8405565aaca4132aafd56d1cea55bc73f4e4daabe39fc10b8e4cab0f16dc2d4852cab0b0ecc3d6558386f60dc418d5581802e0024062557f821604daab8c1c92ae150761d78263283a099aabec5e90f5932563288c94a36b28048da8d8718ae08646a9537fa6fe35da9ccc06d273155ee1c182e325bd55e600482e5025646c28d9c3b12365431e06181db218e080a6a8c4711aa14e062789380a3530b9c8d4511382f6444aabbc6d329354dfe62d82211b49438e871937eaaeb010c2135573872e0622ab6d56d214e114c8585571839a098aab7c4511cf555b622f846b214155ae32786e6aa5b0ec4a0994432a5955a63578024aacf1a04a015399a7323d9c94d457b89c213742bd8bccaa5f1384a9755659cce0884843523f8c9648fc37355638c8a192418d556181fa3842aafc215044240eaaaec647084d556e4d180ad1755556670780fd1ca941261d7904891bb236415c88dcaaaf0ecc9f687acaaab3f9481282111cb5438e8719555042e3922aaad0e31cd1554e2f284b89c7f554c726820f1c7d554e10d82151fa94e061729380aaa3193c6fd481b8c1e206aaa6d1752a99171e2e485cb0b8e26b28d4c7532351553e0998086aa9b14ac18b85288a37500437345158a361452927c3af249d26ee2e485cb0b8a26eaaa5c2ab1401488e3269222aa9300e4190554780d240323f9c5ef0fe60672a03c3c3280d46d618491b4aa8b06840895543aa865514109821f1c91551671d82191f9d550e7fb902f042239a2aa0c6330c4554fea9f95410426087c72655419c7e08647ea553fa02239fc108903aaa7b19443ae553b87060dd4190537fa042) (q (ReplayFast.packedGroup 6 0x1e5c2d587950b7207241358cc90c9e1b9c4459395125624d424684a5192e4bfc0488531188e32cc2838942911710c4664963b11ce23841fc888b094a323c1108217192e30fc64580910cfe223e65987811969222e21884c5199258ec47388e10c6610ac92d8bcb091a223c8de913b1115238665380fd1b0d223e3278cc9006600bc64092ff192d222e262866524b6213c8f4804d1e3109ae381963b086210ac35884c524b61e54396826b0c1e401c4458deb195612949938bcb108a1234417803b09ce07942fe82cf0f75222e26284312c76222a135c4c5086258ec135888b89462ff2135c4c5086258ec215925b1bd6222c3298df7111e32ac252932717962104246884d11ca467466f826b1acd223e12b888f200636a2447c2cd0f0e1df43048de291171e643cb81c9200e18ac65584a512691ac626287990f2e072432486b112a618aa358c649098a496c3cc87970f2a19d435886df10a6359c8ce884f0de244ec8038cab005e129420591bd09f618f43ae8df68de30e2c1c082970de1214e251870717f11bc66b38d8b0e1e09c45a046b18cea192492d879907161e5c1c081c90e061a3c26584a3094a1c946b38cab200e362c14b8271164d10c6b1d87990f2a23846de8649086259646e0443191c236f43cc84310e061c1c4008dc4886310c46e284c508623714332925b0d62223c42991e9009a0154378443188621abc4708dbd0c9258ec3cc838b0f2e0de40e4866f0c5600340f2888b1936099c25387211275222e4708dbd0c921e5c3cc866f1d7e356c67583f9200e35ec10a86f19e32317a358c8e11b7a1924b1d925b0f321e5c0e484cb094e326c8038d7b0d62196433786751b8a356c34e92828d631e643cb87950c5633ac4a589490d621c7c6e286650de209b413891951ab5132e5fc8bcb126a1a3c315443191c236f4324925b19a2131c2188851099603c46bd9007193510c602d879723d210c432c86690a6a1dd46e444cb8f32222c2658dc511c719bc38f86f691c30fe44708d7b2c5637246cc88e32c9e317c10c8d5a91cf1e643ca864f04b21b9a471c0912c220fc4b0048e18442085c6cc8c5f1ab6019c93f88b08e3b00ec44a43f9ac76496c38e83f919f24d1c4708dbd0cbe578c4718c9b19923704388868d11022134472923319a1239602d84c72681238e38e88e11b7a0fe467c80452c76238c6bd8db71b82129c3888a910e4634146e248e381461c741fc8cf9008a0a840f0830f1b31238638e963b24b61e643ca81c90c92239c4708dc111ca1b7a1fcc71d2c761e643ca83f91b82332432786e71936096407e8d7a87f3496c544871d11ce36f432f925b085612341fc860f0ca6238c6e488eb2c0e356a475c11526265012471c71d11ce59221fcc8e70e3a36f41fc88b1ac5637221fcc71d11ce36f431787990f2e07241fc862b0cfe19dc6ad86231b890fe621588e709121c746de862f0cbe496c388868d11021abcb1d83f90f2e1e5447788b111c623ac35887c3094e326c803872d0a0a161c3a1875d1b8d239e38e925b0392192447388e18f321e5c470862b0cde37142628a7e91cf072438e864911ca58ec54a84a71936401c6bd8715156d23963cc87970d1e18ac38f8dc5098a239238ed63b2cb61c74b118a5f022a1c747cc842b24b6239c3428489150214042838de691cf297c08a871d1f3258ec215925b2cc6597c2838a8111ce122c24496652cad1c7652f963b24b65974b30871d2cc6597c2838a8111ce59946f58cab2cae0104b2556658f321e5c3ca81c91992193c653862b0d1e1b7ab31c11506f216ac05184a5032a2a3408f897a8e3b58ecb2e966114be197cb3184a51af22a3438b870b0a0e364c700871d1bed598e52f963b2cba598432f925b2cbe141c54684df268559863cb87950ca61d72b2ed63b24b62a54544858b239b2ad42668aa095270fd43dc4a5fac76297c2528a9494bf297c9a385b90b562a4c294963b239a596e2518a94a39b4d1cb2d965d09f6496c8e692ff061e193c7c68cab1bd6095c6c58d7d1106220489d884d25fa102400084cf2681597e6fb8cc919655976319863d1be1596e022965b2c96496c2438a88acb7192492d87990f2e1e540e484a314fa238c2c5862b0d1e1edab26c6490f321e54b2c55fb84ae05827b0c02f2bf52a4e52f93472c761e643ca8a93094612947b086492c9a595cb2cc7250dbd595e324925b0f321e5c0e48df71956401c6c596570c5619d43378d671e0a37d2b2bc8e111ce121c27f8de2ac9b0114b25c6492c9633248038c6f01fe362ab25cc3f195636dc07f8c8e9ec312942518f61239b325c6648da89ec34d1c215925b0f2a4bfc187864f1bee3d84b264a9394be58ec215925b14fa2a3454993551ec3592c2464a93ac761e54549874714be4d1c6d64d05898a2a2a52fd63b188e341452f8a8d0f2a2a4cb0791cc9a0b16ac2dc85312c1e33da623c4a3094a34046648c8094bf58ec52f87970f2a1d741bc8387063a079c01d8041188e03ec6404a5f86f216ac3ca83870b72193c3298f611a02341429884a3151a2a4c3a68a5eacab31bc1108d8aaca714dc6b7565180ce3c62b11c6532c45593e3cb867f06821ddab26ca8715021d3452e564b80760c3c3d2813aac9358ac6de48a58f320a0445252ff808a4bfab23ccf3268e364ab22cdf71bc61e0c00e56238f2e) (ReplayFast.packedGroup 6 0x10c46ad821919622524440826d0dfa20042538c9b200e47f43078cd109861c046e248018de2588404680792c76496c53e84930ad6584a218c26b0e221bc4046925b200244ec4418cb12c32355a135c08d2c7620041358dc1094a32ac07f8d8b23fa03d466f426b90021bc4b108401011a58ec92d87970392332432788e7111610c49ca958b0cf209ac2528ca7195e323c64586331a4909ae0e486f10c9e588413588e31b79200642286f12c421004046963b100237ac47389b12cc9200604680790de2588442284932c762a54378963b1002239c6d4960f2c36250a442c781003921163789621011a58ec92d8a7d1002239c6f58219247a359a400c8010de2588404681c91b0e362c10c864f2b16354a400c6f12c421004046963b0f2e072411082151bd6358c44584310d024e52378c08d00f258ec135925b1b6a20046e8848d0de2375466488e7193e35fc252822114f91bc61358db510023744319808d00f212341fb963b24b61e643ca84a320022f4c4928a7d1082088410c8d7f1b3a3574b0786f11bb6376434e865b17692006046826b1b6a00a4b1d925b039219244778dd50c72128c8de8845110a200411e8a5f1bb224ec38191c294bf1c1c958480184d636d44778dd509460234014925b0c7246f4420864907ee1e643cb81c91dfa407c006862b14be376c1888d9c811b58ec135925b0f321e5c0e4808d0c9258846da8c63100223bc6ea84a312763764265871d01b524ee3cc87970cde18ac38f893a91df58ecb26480184d60234b1088011afe58ec381871511163752400c08d04d658846318dfd047a36d4324963b24b61e640e488e7200e375464f863909463d84422888511de1c0c383880091df1e643cb92b11bb219bc390893b0c550236135808d18c600ec4778c9f010e09ac03180f119a923be592826b1b6a374401d8d7f2ca235746b4856f912a335206dc4c919a90236b1d81c901b615bc0468c6f18be332432788e711162a4461f958b18ae1c0c32d88ef18a52c96b1d95fa95231004b1d87990f2e0724664864f11ce222cac5862b0e06196433c8caf1b1e35ac477c2171af1023604684012c761e5c0e4962311de1e1c3c28df71c0a222c218867d272923be20087990b7a0e342d985ab0392378c6f3864f0f0247146f4408d80d200ec046456f81b61004b1d925b0f320e2c3cb83810b5616e40e48deb1b7a31ac664864f11ce329cac5862b1b0e12946b186791bde0a5c1388b2508fa10e46f08b331b4a15bcb0785291661036e54080da811b11f404640db81b610043cc8797039231ac63986790c56194c375cc770d771e043c38c7b2c36319a06dc69d0e0e2a046358c5f0c5e196c25188ef18ae036c61f93271082211444286bb01e2310c3758c5304fe3222375cc5f07ee070c3e18c5b0e86585a06dcc5f09461bacb1d838b0702401c8fe860f0ca6310c63b84c90f0e319c548914500ea314c14f80da9523152c3c08c7a91df2a0462f84a318d61c1c37586af2c760e2c1c082a111de1cb459b8a9117f20a5c9bf806f24fe583cb138c7a97f32a4415086eb07160e0414d8c89166e09cc3584a8180d23c6252fc6590cde19c433a8dd91bba357434e872f03861f0a4f2d3191a2d252e3c08e02929308640298356926b1e1c6d6408b80761bac92d838b0b660e04806889f0116357466a829f00ca09d459381ad01ae2792477c26d04e23224629480190023762475c7831bc5238eb15960288631e643ca956a87f31c8c88d426b8f3209ac471843111de128c25283f91bd6332465343f984d610c447784a3094a23ac38d8935086223bc25183f91b16595410b8da91ace4c4c0488943803a1e046fb493584d610c447784a3094a1c8c475d63b111637ac65588eb2236401a477c26b086258ec215925b11de222c49a8deb128624ac6c3871517a21c742464943911637ac7cb88a51ac618e492d8cdb22364ccc803884f194e44ec7b049358856496c477963b12862f44246803b04d624d43ca80e92236079416487b8928723bc49a963b11161e543888c3d1b5124d6477826b11d723ac495c79907160e0437b80e90cf60a52477c26b07f21c8c4778d8701ee336c75f8d63042a1c7463548ef84d61c8c21883f92c76496c3ca863311d623bc26388e517f6213c89d8cfd081200cc07b87472c8d23be3588cc50442310c6669313012233a43c08ce491d70fe475f88eb1aa6088438e8c5291d70fe410c82170e3a315a429c18b0e7d1bc6140867b0e011ac666d8cc5042e3302135d63b04d61ac46fa8cc911ce32bc07e8d8e8d631bc4135843107f258ec92d84a30d6231cc429872b1b1e08546d58d6b26aa49c468181651a45214e215848d17a91ac621884a30c721abc378826b2c76496c2de85b30b5616e43588def0e5a1c7467088e5109e44ec7b095fb195d1ac6381925b0f321e5c0e486490996131c35846f184d610c4b1d888b1bea128c3788def10a6363c38a8c0890a719248038caf10a603ec63948538c92401c65785bd0b6616ac2dc871d01e23382378c43104d658ec4458df5094610ac92d86850e222fe45e884c7091a1ac638e8ce284d710c4b1d84c50d6209ac429888b1bd61c2c5fc963b086210ac35884c504d6496c429888b1bd61c2c5ee848d094a32acafd8fd30de1222e3cc879529f909aeb1d843108561ac4262925b0f32)))) (q (q (ReplayFast.packedGroup 6 0x1824b0641e1811a57940f0830f18ae1c5c3878c6b0cde31ca1c6c5fd0f6d078604695e524b60784187838b0702315c6298c6b0cde0a5c63984c504e22c9c3478b4083c3496c0f0830f18ae314c63982171e0907860f0830f811603fc6c58cc9040b03ec64741e1811a579433b934518f6316c188962681170234af2865503921abc0f082050a9e022c6358711071a0c3c631438d98ae31ac1c583812b1619e4629872d18e60a5c10b9630861f023466c86af07160de4102826724b60ffc32a95e503c2153c0458c6b0e2218bc187809518ae1964215843318a60e3410b95e10cee09b463d887f252a312a219c54f03c2022c6358711011a3364357838b06f2081413395e50caa0ffc3cc879723ba19fc3968c7318f6131454e937f2bae589a187cc5718d61e641c587970702310caee8c530d024774631872d18e60a6c26196368117153c04682052bca496c540808b0cf61c744958703061e33546e88d7f1aba18bcaee430f81160234102871d12561c0caf286770cf6153c32c925b061e131c6608ce919b61ac4030862f0d1a21fc4408cb90dfa2134219926919ad0c3e04695e5011619dc33d82051502012492d871d26320e041c582950b660e1c2dc856906b22f84241830f0de203dc6608cb9065a33a2378cb11055a29a2187c381070e0d646c18d531b2e343429b832d1711022e0468cd90d5e0e2c1bc820504ce153c2d98381061e1cb4045871d0536130c5a08a9d055a331406a94251435022e5408dd9040a153c357872d061e023432a85ab0b72022c23c84831b9a15bc6ce809125fe376c67d852d0ccf140c607456f811a022c23c8049099215ba045d5470115153e046820503c2579432c925b0d0a588433786750a9e0e34265c485011d130e26384c519c50e366318c5718e6314c34e84c504e24a348ce420583c20234af2865524b61e643cb81c92c72574cb168205090a58843378c63187e31cc2538707098a132a102c4fd011a4d14ae9962d255e46ccb1c8cd9059e08142c581be840b023410296390092124498f808d2c720814248962d255e0fe4024838d086316cc1c083870b724c641a795f2871b023410295e50e461a0a102c08d2c5a4abcb1c81e10caa0ffc3cc85bd071a16cc2d581c9238a11d423c8c6707f2342c63541e18d5e02340f08431040a574cb1692af07f257fa102c08d2bca0814b1086790e59081604695e524b6081433786750d1e2f8454484c3098a35fc10a8d5c8987363c10a8d6a840b023403c95e5268a496c248872d0cf658241028a888863078403c86af011a579426184fd2c5e153c33384910861199e2d985b90cde19c433a855f0cce03fc6c18d7f1b2e131429b8c148ccf16cc2dc855f1b1e37647018de51ad6085429b8aac8a9f1c543838d870cde363a27ec7951525130e0f080790d5e02349a286550f2a0724342871108621244ac58a930d0a081455b4431811a195492d85bd0b5616e48ba8f592c722a1425f937f2bae4bfc97143f9811a195402485ab0b72346a102c07907160e341c0937f044246d20f0c609011a08140f092e7011a4d141bc8387255e147428f960d06390c3e38887071bdd09ae3ca87b6840b18242c881e18d5e0234af28cd900920ffc2de85b30b5607240f084bf016e02fc1028f592b32147486d826b07f219dc18743f9811a078466c85bd0b561abc25f80b7040a3d6413583790a3a4d141c39599063a436c05f962d00f257941c5838d070210c4338964f07f110c6046804907fe16cc0e4830f861e4fca135c08d2bca4d1421f854d270245f2102c08d19b207842de85ab0d5e12fc05f80b72c5a57949a2865500920ffc3cb85b30f2a16e40e4848108ea104c3ae820504d610c433f806d0ad24fdc071443180f20e2c1c6837907020e1c14b80e5002204dc18e83f981fe361c6bf8d531b1e46d4a4b426b8cee15a49fb8334840b02340f0858908ea120466c85bd0b561abc25f80bf016e58b4af2804907fe16cc2dc81c9040a09ac33b8569061f4fdc0dc426b8b660e04341854f035a06e2102c08d2bca19541ff879907161e5c2d983810b72477433f829b0ad201c48be814f040907868ba8587255d023692d81c92c76023403c86f12c4209ac1fc8c890d0201d4ac5862d0ca6078490c827f247a4514249854b0ad60c3cb0984a30862130c70084c919c9130e26184c91295130e3c08ce888630204545430f9b7a37c46f78cdb1be60fdc01484a3237a1a7433184c90e5e2124499860c83c31bc41fc92c700ea1a04b10808d00f20e041c38431247a4514249854d0a96161c68e835302ca33fc022830f270e0782218c1c90de20fe4ac58653258e09acb10808d00f258ec92d8431094603fc6c984c326fe0d043c08d96898729f43c084932c36365a218cd990de20fe4963834111610fe613586f12c42023492d83f92c121c4431784311af6356c029894909fa09b4af68dc4886309ac92d808d0de258841fc96090e22400489d88831962354c11096191b610fe613586f12c42023403c963b24b607242188dbd1ac600a431c84a3038646f44208da52c1e37c41fc8def0e02199c26143f988021e643cb867907f218aa380ccdb1ac60e2c1c08def053e09d42648b2e898736f431c83f700de130c6f7869d0f861cbc6f9867d2c364c22261c2872bd910c6135808d2c76496c3cc87110c5e) (q (ReplayFast.packedGroup 6 0x354c6c58d8f0a9e35ea68bc20f0436314a683c08b1aa634b41088c569657341c1518d168ddb305c5a686ed18610a8e2dc85b30abe022c1c5837907021a6438f87250e560a5c1318a3d0546357c6b78d6b08aa131429b8bd8947b16e42d9855f1b060c446c78455098a2f62151ca3d054629041388a4d149e10b45294a41811635241208df48547022c10782a31a7a353c29b8455165528f60458a3d041e34f46a48d4f0a6e09c45604a3d947a28e42168a409a2f022c1c58379070234e46ae86990e3e1c9439582971bb2098c6ea8d7f04e209041078a329a1b0fcc3dc4d078b6616e4a4a8d07068610cc2b04d0b889a35ea683c7970ce21dd23a6c03522761ffc0f0874d03ad341603492b69713022c3cb83790f2a0e1c3228b8924e9340e27685850a5134060ca852b0a5a010c32884ad0849061608f818499f700341e8822f05c60a3ca17817f2b5e080c00f949d298d33e61c183750631015e0248cd92286015a372c6e50c9a12ea33dce6508ae39a2333c67b0ccd33be91194ff0f5933a6006864f01093386006886b00f5335e0049224999b333425384a31ddd333677b84a5215132e61cb9460996b17f43dd4cb18bfa1ef264bcd8f043631ca61ec3cb187932061ad9186988f0f34164911e987b0d6c94d4bb587ea0fcc827495fa6ca254e5da821d041e40ba006c00d12be13544a94c23811634f469a84ff1a992cc61c58b30982b115c2388e7297f738c422c8fc681b7036c6ec4bf98436083c10e8e4e97bb022c1304bd39f9e3f7c10a8e3a976b4084109904e801b18240064b89abe20c6259bc2b503a63aea599c633006a08748944b318116098a592d62510a92c4608f949e95270b242344a91a1aa232a534c5fd2a29297e12d811f05251fce2b981430fe5279686588729363022c78e49a58e521eb24bbd46725ba14324a5c1730fc620dc1ee445188a255bc7344949ab26050ca52436f8e920e6443390dd115a0da489b42f586de0bd24a1c6d31b6524ee942878e926b0ee40ca446b8732503222fc3a712491146228845f08d641d2499c74721f105263b6814892633fb47ed82151c892496171835b063923be1cc94608f870b8c1ad83cb069d00363e1800c91cf0e54a0648e3898a131c79848e1859244b2458c5f70abd0036006893091170874107903a8d631ac482d487f8bee1582422d05f1fc6091476c4469879a47421ffc63b2bbd003600683fe88bb08fc77b445baada11742398469214510de227845b1ced0ffe42283fe8803492c21b43ff88020ffc43f8e75089a39ea43fc40107fe116423290a0908b11bc20083ff1089217e1928776908b118422a8e728e3b1c74832400d8896003200ac2c507c1003600a800d0111200616591428f87100400a800d07fe021c245450b8fd6217c285471da2323292380c741022a50b2378c0a32191153e262854e8823141c20846bb806e4b4a358d0690a7a3ea219cc339261519ee091811d12fd199e530811f12ed18c631a868c8adf12944d245678a564be4296454f889a4944a4345038e0e1a7486644318c6a08746be41e1806a4bf2048c67d11190236024808b19525022045c08d03c2498c045808d2bca024433f867d03c2012421843f98872157a187d5eb1a1637a2048c30f0116342c6d0808b87f216cc046865503c2159c8e485b92bca022c33f855f19b20c3c34292af2c5a1e641ff879723ba3b14b0f80490a9e18c4611856f1bca36ac04892ff1c02140c681456f83c2153c262856e8c6318c42628dcd1bba14ec4f246319bb2380c29b8de48a9f0c3c0468655255e58b4045879907fe1e5c8ee961f19b21a147628c1c862335fc6cb85371b05022e04692af2c5a19540f091c90ace0c3c3428cd90116587c7628ab7062235fc6c78d83098a35dc607809125fe364c2818cf28623023466c830f0d0a4abcb16808b1d8a587c32a81e10ace472410b867b1aba357c6b5809125fe13146b6866719dd022e04692af2c5a19540f091c9061e022c66c83111bc6360c6af86d50e2e085c55b43118b66023432a81e10ace47242dc95e50cee157c957962d061e022c66c83110c62153c9a392ff12690c462d9808d0caa07842b391c90b72579433b855f255e58b4187808b19b21e5c3ca875d062118c62d9808d0caa07842b391c90b72157c957962d061e022c66c85030c6202446bb86b10daa36a2358c717156e19ee10b8d568a9f33ec6798d011a0e153c67746319bb637dc6c98e051ada153e36a87170a6e085c55643118f0e37dc6c986d50e2e2a9461182172ca63572187c1e10116023418784851bd6332439388e0861f023c0f0c311011a0784045854f1baa1c9c187454f8a9e023431896392c5a11d41fc92ae8c630c3c188c08d268a153c18881e118c631dcb1086bb18d5153e62d854f011636a46648c9701f235da2a7c08b2bf90786045808d03c21c9c6378da901160234393962d255e58e4af280491b120fe46fb84811bd6153c6fa86771109153e0468727011658e4b1692af07f212046f5865525fe34040248d890a9e08640b28d671a3e0fbc97b41e1861e07822a7c055011603ec6c286312cbd07862158799011a0ffc3cb865503c24774af2867501164d1466c925b06f21e541c38c6f18d631ccb0f84c50a9e1b548ba92af0922162c28e851f0f760fcc18e454f953a2f749bf84910867) (ReplayFast.packedGroup 6 0xf415080a70b7216f404585b30b5635040f0936f26a1078604581e1042e4dac69441e18116115c6a2862f1afa220442688e5197a018c0f08411012a4dac77f8d2883c3018c0458d450b7a16ac95b84bf190e129c57040f9854200d405381c10116078407c84091a8213fc62744098812474c10e8a3881f3022c30692a101f1078601a81c103c21404306c0ff0116313c1208c6e8adf10cc2b145018812022c15080a703c213fc627821d0e2e14040c9872d14891406204808b0542029c27f8c4f043a48f462182a107160e0414a8aeb18a513fe23882211471104604584110c1a3512208c241047e32aa0f0c2a1014e1e643cb87950c9a4a8437086e70e36559c20482a107160e0414b8411042e0782208c08b18a634a46b58d511915078604581e101f3104462780f9190d104611f80ff187d078651c8a3308e209c463940a781160e2c1bc826125422cc201ac1c1014e36f40f08035081303fc635403587160a841bc808b04c208f46a08641006a52646b1820f23721ff42048d051ba11026426844d2666479c66d41e18382029c6de86390382029c0f084330116350410d8c6b041e358ca8d8cff00ce36f42d585b91bc214ac2808ae5047e4adc65341e18382029c6de808b1a82190401a84090f321e5c2d587950b7210cc6f081e10dce128469d884b0f9e075c178875f1be214a427f82f10f2e1e543b28be50e9237c20f0c1c11bc2022c6a08641006a16ac3ca85b90c9650046f891c710961f3c9e381d6814f1024150808b071616f41bc85ab0f2a104405381e10e3615bc25d88f48adf4adc031892a83c3118c04581e11a920874331803726d602246b580631ad2338a0f0c08b03c215bc10b8d292626353c3c284331a7915be32d84630e2e022c2b78d4d08661e1c69e456f81161e5c3ca864b0eba1d7c27d8313268633b20f0c65b08c618cc38b87990f2a08742b78b330c62128444187ff11fa08f4373864b03c23e7c39780f719c91cbe3ca874d17e5078631980350ffe075c89d81e10e9632ca331c08b1a9215bc65740a78812104423187170f32198c07f872f18e61c6c053472f8116313c10e80350c661e643ca865b25da2ccc44184a122761ffc0f088fd03ae08f4373864b0e9631da331c66301fe314a331c4630e2e0a841c58381042e2a1438d8297149a09c407f8c7288231c5c0458d35082208fc64d86631a36356c0458d350c6a00dc39795dd113e3342397c03726de57ba331c08b1a6a104411f8c9b01fe526462f44119a360e2c1508379011610441308d350c6a087438b80370cc63714a4c8d5b0c464dbc6da466387160a841bc808b04c200dc38d80e926d6356c0458d350c6a0a841c5838104da0a540c98db52bde5782208c08b1a6a08742088a3888130a840e0808b07160de413184091a6a36f46e08241043a28e46de8411886657d2204c5ab0b7a12e40e0808b0822102432b872f001a20fc38982a101161e643cb84a308c62f4433189270e5a353431586770f02353a41fc00d01160e2c150837904c61e643cb8d410482128c38a8ae115da23ec226872d2c1618aa397c00d0b5616f425c808b07160a841bc82630f321e5c32c862b0e5e350412084a311f51cbe23184a3124d10260e084110b5616f425c808b07160a841bc82630e5e102432e866108c6128c57082411a9e593c694472f81160e2c150837904c607046a0824109462b8431cc46108663782204c5ab0b7a12e4045838b05420de413184630e2618e433184a315c20ad404587950d1a44a44418033227633b4204831309f61ba2331c7130c7200d412090148823022c3ca8d451bd61c5c01a8641043a118c2088663267a220c89d87ff03c2075c27d82f10dd1198e32e8661003a593c6b34411801a37ac04587990f2e195c6fb84110cb2198431581cb1acd10460458d450c8200d499e888322761ffc0f0874b03ad0706006808b0f320e2c2de879706f216ac41f81cb0cea593c315869924f248a431686470e3e1cac13184b91652070420886630e5e37dc00e843311d51cbe045872f1a9a353c21987831a791cbe12084a315c1198e6e48dc708661e0c6dc441180da16ac2de84b90cc63704397922b0822129c64d472fac7e48f46da46638b5616f425c844d08ca11843318c6f22e63752331c06d094610442198c668823022c1bc85ab0b724b249158531032a1044120860d8486321a208c08b070e0de41908795130e2ba457791cf159107060458d2d1b1e362c6bd8d931b2e070401a869d09460fdc331872f0c1a2124a43841108ca33cca8d8c569653003441f867524f21a642d585bd0f2e1e640e5862b0c8e12e4395871f247a2ca46c78d7f1a16362c6bd84c509462f2a594c00d107e19d434c872b07161c7c1c0829b232a019c91e87970f32072c31586472452593c21996292b122a24594821b2c8231da594d6290b7216ac294808b0b7a16cc9a88c23246e2f5a41fcb2b254a19cc2de85ab0b7210cc948869924f248a429484b90e5620fc6c18d8b1af6364c251846109fe2f3241fd291107e29061c58381052e022c1bc82631a362904594846108ca319a594cc971652090468b96431acd2ca62dc85ab0a52022c6948c2304e22ca264bc5b90b5614a451c8ae51a2e308a520c08b07160de41318d49192e31cc6f28a4108de28e268dc0ff18bd2cae2198b2a8a9f))) (q (ReplayFast.packedGroup 6 0x1e1c09f8141044a07ac5ce419b8fce434c3d98c39036a271c2ea83a50fe222b43d08741124a04ac0998ca50d5e06cc51783f312c228e424d8c1d003e4664a08819b16a62e7409f82e3272d28e60da89c70baa0e942eb84bf28e6028c209818917e21f9c3f587f10b06434c3f188ad0f421d04492811529022ada492c1b3145e0e9c49290db147128d60518a34947330c48468b9c946b04545198bf109a23072519c5d7082620942c585b70a55279e2e980ad2aa925de3c985cd103d066e2fa80d7033524ae11b95b8924f43548cc48a3854a228a47ec5eb107d23d627a814d0ac523ce2b98c7091d746842ff48e58bde50ca453c3970156511cad048a5877217a409793da913f4c0c2864899845e0a548858ce904c11bfea52819c86031fa486c906521d21e820fcc3970602096a092c5cf024a25da013c0270422014c37f81f8911f19c439d84329113126c072488188ae139c8ea934090df025401f800c90d73364aa884bc90bf0ae493d93d49097047493d8182909301bc22148438d4219e4219483f8b8a17fa3c8c417017612ea3b2c5f726591d360219223085219443d646a98d46026424f400d801a1aa2397c00d2b351bf600695ac8df3003492746ef801a555a375c00d28851b9e006952c8dcb00349c546e1801a54e234fc00d28251a76006917a8cc700349d1465b801a4de231cc00d1e4d18c600693b68c5f003462a462b801a21aa042c00d0109188e00689e68c1b00349ca45b3801a368a2b7c00d27ed153e00693f489ff0034a0144fd801a4fb2261c00d229911ce00691f088a700348ee4447801a469a219c00d0c55007e006801e8823458c30c849e881310247a984c72165102626284c91e950e6e0228fdc86af00ec0f342d58a3e3dc2053c51f230900ae16a802b014e023c2388c5a865700fc98d42d58056029c16a832b0d0a023c9bf8a88865718241fa877c86231734453430f807a108a16ac2d5014e00ac18887970b6616e48cb830e862348f416ac0a70056023c16a8da108e6316a16ac0a700562a240f1c08b1a62084c6ab40a7814e078c39584fc83c7029c015808b071616f43cb83790b561e54047831124ea078cafb872504c635dc1518c5b05aa09cc93784b906560d5c2328d9886af1e545438a390e9209046fb432b811634d46a28465094629f216ac08b07160de41318a5d146a119422c82d5048234d49488d3885ab37049488dd48547316c045821b1a61078e01587950f2e0c4493a82a30c8e190c34c871f1aee078c91e8a4083c7022c1c5837904c61e5c2d985b908a6078c8cb82d50b7216ac294808b2c8a34c43ca8241158e4f1c6d641e3811629040f18d2c854700343cc879705450c46006808b0f321e5c1bc83870636558c5c482a38622534c31586750ce20a8c6ce43118c3e1a5a16aca3d1afd09ce0458d311b5a0bcc67b426f8c86036a0fac08b082234b464782451b1507ce5f989a711522f9a0f1c54f1afd075633a94768383083c6ab40db8e4a1b82053c02b1b4900d6045821d042e34a2015c035014e036c0158a8901f3022c10c821f1a5100ae006808f01b6029c0e0802b006a03e4045879118ae314c6398c4f18760fc4330870b0c6a084c318862311062204631913b0ffe1bf444481e1188601bc0ea80a3012a078c000805d03ae21bc625823d25ca31ec0f981f5170209b48ff82d502aa1ca42238c6f0c3e521c751804318bd07ce1cd81f306560b74377869f0d3a4df20f1c08b189e084c330863111061ffc0ea806f11021bf431a835703f209b4192946b23fe31ec91881a1189507560458c4f0f3216f42d58795187e00b40ea886f18de08f439486e50dc1078613a805906ad036e0e080db011e31aa06dc1c1006a022c6a08d6304222a24053c1c1014e10cc6f080db2c65029e053808f03c60784238846318bd078e8e984710dd5029e04780a683c31e5c3ca86512bf103e607c8d8703c211b40f141e181f2361c0458d2d1aa6084c3cb81e11afe09bc8f285350a0a10cc188426f81f2361c3cb8325222a365c3c281e38866360a0f0c08b1a5a354c10986610f320e2c3cb8381032619e414a8cc50df2016438184330c62360c44087850dfa365c42f81f881f31e541f887230f71036e06d8de108c211bc6de805118d5036eafa8051014f11c4b0a405180d24c5a01ac02b038200d40288723114901466c384331b061e14b278d96806b070401a923d00a237bc6e884c517c101460e0802b014e48f401a80db01f2078402884c317c107865f084c518e603ec65740f9811616f42d985ab0b72318c9a8821f1511036e5f080f90986036a07cc067113209fc42140a7806a022c6c38d2d1b1e029c6bf84c514fe087c62b9313086628f2053c075199e16cc2dc913924fe15ba01ac035247a57bcb1a4035a47a3da48e9963c8057070401a80f903c24a8401585bd0b6616ac2dc80fd194e029c2368c612c3648d444740a7994e115c64f402b83c21e641508035014e1e5432686e10e364a8407c803d03820e2c1c0936b052e00ac27f8063165a09cc1378cc08057022c6f78d49195e35ac0f191770055078601a80f925b610240e0803501f2078415080a700c603dc66f824115cd140610e820f1ac510260e080f909fe01a403180f70812336a27fc03525b603e2204c45719a909be2de85b30b5616e413788f283c3) (q (ReplayFast.packedGroup 6 0x6ac0a4825f063e1e9c1c6819a860b097c18f864b0f4e4434a1786a10e36355436f8663017e06e2042c29b010a0a520cdc1490356066c182825f28a50c161e683a70336052430a828f21ca08bc3ed90490f5a010488385e908a5066e182822f0af61f6c0ee85ad0af6066c04d8149045e1f6c02083cd0c2a0a3c1d381b50c12114c05b86e5166a1fb42484453a3f20c0e1128c90833708bc2bd87db029218541e6804121ca0e9c8248305051e06ac181917509663d6405f80b70dca2cd404d81b30c12436c29684e9033628c460f8b9f01ae116a0cdc615051e0f3411783a71a1e0524a1787db008218bc88a90e5209206ac86d86090146066c2298c450fe222b465287152335114e4c289a7137e15d4ab24303879a0e9c1178d0f0c2a0a3c87282db029215ec3ed81dd285e0104317809b045e0f340da81b30c0e182488a8303052a324422990d104490c0e047829103262014181457b82920f3411783a71a1e18540d5942f04be0c7c325857b016e02f425a86c90dca18bc32d8b350fda0214337848d12be026c5448609086d15ee0d5814904be0c7c3258305079a185487286df0c321a84abd445b986615e43b69132860b1ed404d41498c2a0a3c1e6822f074e44340d5942f2286098435781db02923244066866308b60c142b586090af61ec436a809b0c4617bc2e382c70bfe0d9c1e3887328622e7a2e3c5c3032a171a311c4d5143915ee30a828f045e0f340a48c910af649f430c9143074e0984327910d08b60c1430481db285e198c0d5862303711ea636e87b68c474d3c0ca85e90dbd15ee1e683a7045e09840a481db0c2a0a3c648910d2286116c182942f0cc6311c350871b130d116e0ed864f079a3f7462386a10cde196a182c3a7045e09840a48f190c2a0f341d3910d045e09840ed942f051e0524648866321ca1bac04e83052286193c68781ab08b6021493e92c70c3219fc24886232aca1ea43da86d5084a14bc2bd809a8f53193c1d388d90dbe1ea43d9898891b3124436e87b70bb212ec7ac919b0586066a311ca890c46109421b46238daa2a2440285650c46339c8cd870f17f627640a18aac8c47188c2368455216d188e85e84711d05116e30a83cd074e4434117826103b650bc14781491922198c87291430c9e0b6c6878c4721c6210c222849102b2188a0a4c3a7045e09840ed83cd0c2a43948a1864f05b60a3c687910d285e2cd43f688ff11321a8438d8ce90cc601ac32d84450cde438c4c3856508b612440a488d9086e273a4c3c3a70356450c11782610c9e18244c386df0f5226260ca81b8930f18249a781b891ff467c0368c4688b7450c1d3822f04c2193c30a83cd0d92116c32d867f0cee311a46cc3cd045e1fb459a9143074e0984327917509221c942d6c9012386311a22dc3cd045e1fb459a83a704c2076c30a90e52286193c16d828f221a50bc364865b040211a4623866300d619bc2488303a1c6188a0d5c22f0c2a0e9c1e681ab27c656bc1c741ab8c2a0f34a17822f007e18bc22d87db03ba06ac1e6822f08b61f6c1d3861506060e3c31585ad0fdb01bc03a82948b5b08bc22d87db074e0f3430a8303071e18ac2d687ed0b7e12e492b8b352ae233ec0ee803f0922109c46c88ff18ca11b463448d9879a08bc59a85b502f62a248718d1900e2312492a89fc8fdb0f34117845b0fb60e9c30a8303071e05fc0c590c688b700fc30a83cd285e08bc31783a70d5e1a840128d0f0fda12d43269233147110de22d955f08c210dc73947ed8fda0f34117803f0c2a50bc317871b2235091e1238bb523b23f7a123c2471fee088471d47ed879a1854357802521ca0b6c147822f074e343c886803f285e18bc12f86a10316196c22988430cee19bc234895f0cc621bca5b86230c1206e2311c5650292273c26889d2829329b40a48aae8c2b0e9c1c387950f2e022c18d86151662192c3ae83a7070e022c18c83cd07161854130818b04060c6c598864b022a1d0401587990f2e1e542908527025618bc31188c5285a2592311c433108619bc2444615874e0e1c0458319022a0c6c3a08799071616f43cb8795079a188c0da87b50c2a1fb43ae81330a4e04aca398a3d03ea23644c484df130d2366a168b088fdb0e1c1d3808b0636188c3da81b506321944ab1875b0fd9188e1d3838701160c6418d8799071616f43cb85ab079a23640c5832b018e0a6c14a84530c46194425c48d98f2a1edc1d3838701160c6408a831b0f2e1e5446c812d007204cc3ae95630c964dfc52648d9874e0e1c0458319022a0c6c3cb879511b20044093812b0eba558c32581f50f2a021c9bf8a4091b30f341d3838701160c6c1c587970f2a29743ae91b30372189c38d81f511b1189e14d86270cc529761e683a7070e022c18d838b2ac6192c0fa952126fe2922526c1f51483291c51f939312e9236604587990f2e114c2d9871f12be236251ec32b0c5e28e62298294946b022c1c58b3104c21c6c317492596122bf4436c8a913151fb601595f70e7e124a112c00f000a030a0f5cc9d0339066e3d981b51872271c0cd811503d651046228a35181107ae0da89c70baa0e943f387f121a622b4a0d8924833706d44e387b3187217541d281b3145e0fa41fa83f3030e1fb43f587f110221f8c4568ca50f421abc3a0819b181221b45838c5103a22adc0409481208e) (ReplayFast.packedGroup 6 0xccc474491f81163a62486c08b245923beaf2934c91bb190ca3e4631871618c246ac2eb0d59234e1dc91070dba02fc9a793471bfd233e26a84e5153923361e18c98918b172455c46df89e214aa312c22f2a11185eadf85fe8187030c48582ad11e118563ca950088d302b486440c38c2a23740e681c9054211a40c080c30c2e247c31287f1115a329435787db29922432312c5d5039a07246228d59014643dc48646178396311c46a94e881871e5449280c288d3241c46e86250c3e072c0e6801303920a8430b8c47075211a413086f723e606bc46a46178c2a237431286170396073400981c900320a8445c83b52ae2098405f86df0e360a6414b83d501c5185630a88dc81870724061461587ae07244628181119a030e1db861501852336462818107ae006c0df48c58c4a185c0e581cd03920a8448388c5076a55c413080bf0dbe233438d8296919b0a8448388c5076a55c40e681c904c202fc35783d107aa233449e839912c9233646988cf119a23bc2e8959d106924f64658835127a259486c85d12a1d237615080c911b9256630f86170d2925560e581c9129f2f4c107821b1c91240e48180c892930b7417c4935876e1852492c3cd0592240a483c907122b256c26a894e91ff0ee42f489a491bb237415f82b511f1196e41990d30cb518a615784da83830ecc88940c3801600641508629038223fc061491187a20d62483c7af12c2135c4a748eda4f6513a425c397109518a60e681c9054218a40e083b704c118a60e681c9075a098406443bd81aa136a0c3c3970ba6061a186c7e910e623ca00dc609118a259400d8943120d00d61e99490803725941de88c50c2e002c00d8629061a259401a89111189236e0aa951c806b25941de88c50c2e002c00d8629061a23141de896511b600d42fb88ed09da158c1df889902aa2452476c8c50c2e002c00d8629026e1d7449a89431249236e1cb83dd100620d43a087e920ca045486d839711da0f722d5c74111b500d601a82b2861b1d7c09a90db0b550ace1eb87b8806b23141cb861f0016073400d86290eee0cf41a18949006a1d04186896510060f0444c89431216444c48382cb146900d64a483bd0bee231415985d71a06436c92a8115252225941cb81cb039e072483288f10fd2250c41a890707ba0f841e088991aca00d4a36890a85672524462800b003604dc49a82b311db20d43f488ec92930ef446286170016006c314875f026a436c2d5896485670f8449282b311e124461d789108b5727f42d5942c926b073c0e492d0923b02ac514412589d60492488c1cf03920c6c3808318877b231449a86290c3e1dd44b289590baa07340e48943120e0ef43f490d9188a329443380a30d5e247448843bd872e072c0e787e1106a0f741de8359027e15e40b8808111e1250e2ea885e926b23141cb81cf0392259448a83bf1972200c41a87410e921fa44889065022a0c841d78f21120d24761d78268921f084c6294905a26a56ca401c80307b923ee2bc876d0f1523b6484895491d717bc2c085c90bfd236e08a90da918715e44a448bd8b9618aa45bc0ab030520fe2be883e91671e2c94283e08fdb0ec4ae045ad8b9243e22d5c7ed117a243a139c5e912690706475891d057a23e2064c3e90191036e289929e8193070448280c901b6185c31487950ebe002c00c8273018207d43578b61116e230c6c980fd196509ce0e080c904e61d24488427381b6032430b8629120a1e543af81cb039235346b68d93047e083c1f98cb3031609cc46d41c1920a1e544b240db8392032430b8629120a1e543af85ad1a9a364c0e58dbf1ad9032647689050b7a0de42d587950c4a185c0e5801b039e072400c83f306360c6455580db0a4e04c44598943019212e40e081f5190e23ec6a284a91a69250e0e589431a0d23b6482850111e122ce47681cf03920c6c18c8aab0e820454098942d116514060e581c9006a361c69682131aa500d60e581c9006a14046a0490587da2412514c1cb03923b3c70682111d7524160e681cf120a0e3a4fec7490e8e243a498c2171c8123de49888f72052084473049d99faa085c80848c38e92230a4e7c4632251263e7fc9051047e3b9a4c4cbd3130f395410890209287002c0098086920b002c009801902f2030403d4903839a073c1d495712ad20e3a47fc6dd076e55c247bc21b041e394a46ac3a9001607340e48019059e263cab848bd823a22f232dc65b11a923ae15c82c5120523660cb81b691330f0c46a47ed823e048c45b46a1a99a478232dd1e1129d18ae1ce94de8c2b0b2c4a145c791d60f822d6c8f70e9224122bdc5ef0bea306a26dd40707c113361b8834e88b70f44117829b02f20ed41c782e905d6226405980b9003d0e1633992ee81df03bcac78e068357139426a8af6833702bc056898a819300fc06481370972149c66c831a82930524ad78615079a50bc11783a7070a080c31781ab063a0c646fc862b166a1fb40e48cfb240a36bca50819b04bf29b43b68aae833716d42dd855f0c12216a0a4c615079a50bc11783a7221a343c0a4819b04be1f6c0ee80410c5e16cc229c4e509aa3072182c30509a6136c5fe4305983a1334604425f833617f40a483cd0c2a08bc1d38d0f221a06aca17825f063e192c0428305188e18bc05e8a290086114c392860d048e1a04246952e88a7)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xb1e06a83c90b020b1a4f2c5c913ca23aa621c5810b921f425f2cc3d2b222a125e8c4c311f12d8e1b283548fa31f444334b25a17244d441f49778e6e111c14d4967882e4fa24b1c35b029125761e094e292af0f0c87e46a187861a824a8c53b2149251e2fd8433035925068798948927f19c448bc9230d29244e1dc8917191a244c139492f816a02ec00d49238c8a190c595491bab9612ea48cc7b10379245e023932126f62caa482c4ed0bc624143ac949b026246cc95085309227488c59549058bd213b43ac81310b0e14b2468c4f5029a049c9b6419d91a2067246bc5c9120a219a468c4d512a11d361dc85e90e9a09cc02388df08521934595419d833a2572287c1230a1d232e24c801e8a1f1d2c28745aba1b21fa483285ab10f90676465819d125d232e2688950918f17dc5e848bf8eb2441a450c043100d20ee01585c090631104221860f000a1092416c42514f920a633e8322903f108c210800523011f961f087e5287d1f5e16293008fab051c41443fd8826506492681150f4e44ac0c1419d833a259c3d7896309ae25421fbc83d0fae4e741ec419d8faa15ac2c583f7103e2c940ce83fc87ef162c2b583f712ad1f563ea882d0362231a3eac7d51152255a3eac6f1127e133c4a846f188261f543a093752b961abc37891ac87fb22fc0d888d087ef17541fb83fd215e1d1c8e5482d833a235a40fc19d124606cc46b419d92a2067426b87af12c51e7e868801e8b9b065c1fdc181036d06764b38b63033907ae09890da833b06742e688d912460f0c1cc81eb02ee1e4c40f88310ba20fec1fe897721b20f0c0a1825b1066434c8f08941073224fc3cf8946903f20d412d479f882629f43a0818b0f3e1abc90d45cd9246065c40f85cd036d207e3c9817707fa0fec41687fb9066096a2e6c5cd12ae17442ee83c3103e1fec62e893f283247844a3481f9076096a3f3c3c303d506760ce81b5118d096e1cc88ca833b1e4c0bb83fd07f617541d2882d103e1f9c41988a10fea419412d8d590f4246ac08a8741122606740a188cb1232436c48d419d833a0f0c4914913822a244c22f891696c717d44a84b2587ee0ff43a385cd2396313250dc5fb24a914461d391e28a1f143c2cb851093df27bc06c80d5143527be5a080d713dd27660c595130275222e44589d892b31d04ad249558cea007a48ec4fd035924568d981310762344c1288318921746cc1d882e30262242c0d781b10f75242ea4d8759267d240e171936306410b0616083e091f308bc1b982e904c62cc4020801a91e30cfc1a093d8915708bc1d782cb04c2022ca1381791b8650bc8728d0f27c6111cae08627037920c61fd83fd103d1f562ef942d10fa045445587d526bd1b16362801e862315f4697831111561674418883e9173176c3d6488d88ea15a2437cb29236d210e29d85371f611f6e04d8b628e73399c1088ff48e5f011469046fd845e0a7a377c37b221d1b9e0308b2523391a7e7d88fbd0a6e3eca34ec64b0d46007a335c21d03ad002e005886e8cc7002c421445b8016116a048c00b01210036005800c8cb7002ca69461f80161cba30ec00b0df9183600586ee8b67002c373456f80161ce22a7c00b0d3d1406005869c89ff002c30e44fd8016198a261c00b0c19111e00585b28867002c2b743e78016153a0e6c00b09fd072e00584fc8393002c26140c980162232061c00b088d007e00584328037002c00f401980ba19aa009c0491b11002e47881c90186072c32d800b0026021c5008959122a1ebc48a80190c3e23c428081c90186072c32d800b0026021c5009279039a03241b287db00360f9a00cc00b002623c404389150a02030c0e5865b039a03241b28d07117200640d886e107a2242a45cc50101920d8a280c00b002623c432d808712a90f9e0058019018223c432d88f911720ad448e40c991e2196c30f80c907520f9cab892790a010f9e32d83e712052326464821504363c4a5ebc1671f4d25960b3816b1c55249e2fb9144920f3f64483904304223a22483c21f0426394244cc9272305163e8d590d5219d144e289858e8cb72f94483865b17ae245232dc96517ca0e6415088990cb60f7a61dc723053d259648389649847035c2fa84da97f7433c0a0940e92430ed40df490b9216259449088990cb6455a5f2c3f512412f5e0d8801a97a70e6494383de97a313b42c28562930f0f5430a4955839607245e98955130d2f366058b7f13912f2e2f287ac976b076c3754b8980ce00ec32989b096c30ba49e14b338caa4bfa598c2cb22152cae1dc957c96530024002815e86670cfc1998112861b0c349fd4aed84ca4d1425e4aeb9efa05947334a6987a20e0c1758084924b065c53442f787260bda152c2a512492556150895495cb177c8f647918bce1e420c2c5cf03090e6e045839a95c305eca364ac986f65312563c0cd2b1d2aae1518d76911f022c99841cf839e223a543c03926311d962c2876491eb17ec47a4a858796320253ec5d71a0529762f295b68c831904ae8463f8c8a484a179c2f30c7d18c61be8630949b022c87346a9895e1aa21abc64906ad29061bc8b30947b072cac54a398d92453a514c08b1a5127f60458c4e934b022c6a04961811634b2185c30b031a04e230ec67f0c39256e1c4922e85ef0efc17b493d876252b2492c3c1279520a61c9882891d3) (ReplayFast.packedGroup 6 0x89468f4d298aca13cc88a4ca791c2329c131488b91163f94812821320c1339669480d519c934a650e80d913e1349600b800929f2251a691d4c104cd1cf61c7873d2a4a158a68fd4e502b1141e28390669a371e5c3648a409a33122468c84908e731ce48164d19807a565a685c2c9045e0ea493288e09a0b183c7654d038b761cf267fc1a1037133ee0be916899e706e41f48946926302044984a1581b22852498ca0117f224c471b4ced87ea04b2675c26125fe33a6133864f04c11cf62dc873d071d339606b8b4299c750f400f4cdf873e0e744d04cdb8e820be266ac489007a1242668c3af21dd333e2d3900e998b055c0a78888998319f4338849097f71d6c5fd4cbd89da157c039923a94af0b1415782bf14ad32e61e08b42996b0abc5a14cb38bca1832380d24d0e0249aa657cc1f29c2304a655c41f017a12f2283cf770a0e41624c3c22f130d329e02091f8993f0e641cb89c895db02f4576432782fa0c9a096c12d2a4d222644480b700353276248848b0c8e10a264dc0bf0dba12f264bc06b22a12cee06a80d71675323e17693c2991b1a9ca7d423182ae053c00d41dd84ce099411881dd03b6007c2198473128e13cc9e64c8ba42e2d7c3a38b5a85df0bbc30d9292990f0e0c74b488d85c60d62364c6db0d92007a444c88900350c4e3b9877119d50b966909345091d04b61da85fd037a17ec17288d114a602fc9a78ff1174e223409681ad06fa1eec0d3c6dd220e457c134412d8bfa06f417288d114a6069c05f8313025a1eea189c5fd037a0b944688a531fe24d3c031806d196a441c3de915f06263144395954318f713545504c77890212f25f4c4bb17d212fa639d4152a5613cc2b44c67857e0ab45914c63857e0abc52c4c5f8bda307a619c7470a1930c6045948a825b05e40968272953311cc30a412d825a2a6423983070c290b962fe82e514a5309627084d517c124761ea891c8623048c1884529a68a475c2944c2188221702172c2e50f75305e9ff8a3897f71074ae3488d82a60684219888988e64d4a172d34f017e179c0de85fb0dba441c5fd89eb182e1ef417288891842164c25f85b7111a12f2444d3eb2546208c0649475111244ba610c5fb11ea158c8c29448982f4d3c0de8bfb0dba02fc0a68c03a30a12f25fdd1070f2a4d3c2f385fb02f213b465d85210b82126c24c84330392030c21f8a1a97eb48f40c9911e97b31e9c2924b95807209ca5b9c2e9069d2d3600b84f51fa12cf631288d285f702cc17d4ac18da62cc2557c2e90c29186624f86210c321dda54cce4716552a4611782cb04c1294e26a84dd17f9287e037801a942f0fd4a6a4a0d888e0a624f5c011000a04ea4eac5811841242602e8c2f0f5e2422488c1ff1221242661884d7182d211e93d89088edf104c2c5848a8a1f0ee488380bf0dba3642172d107126a0edc3688b310082189c8eb429d85ca0a721dec2af07790bee05c801a85bf15fc476874b0246491428782df05ba0bec3c794690cba34ec423876e931b1d2c0918d8c92c702040b846c78db21b1c00f48ed8e96048c17c436f822a0dba3f7c6bb23f11bb63f487ee8c6f093412a838e8c570f0c5fd405d80ba30ca0cec08f2a85017602e86ed033a23b457f82b912c652a2159c58b26e90676617805d0dda2bfc0d894cb106a1fa479089be80bb30bc376805d0c6e06741eb82b3036e06744df862b058a30c431394c916e518ae0bd85d52a0622a46128c6700560a3c5b942b3985e1bb402e8637033a0f5c0db8c2f00ba18dc376898d033a0acc31389bf0baa18ac5b9498d877e2e52159c2b30dd90f7e3cb918a833b06c447683990c4a06741ef4945808a079a31bc6ed0c6e23b44c682bf13aa25143fd498d91da0e641efc3df12c720cc5138945a1a6478460b48ed8786289a31bc6ed185e06c455789bf11da300a0cec2c5186101763768c2f00ba067456089630362250c4c6419d8c6e455c41a87e915fe3c84506405d833a1bb4617805d12c6017431bcc17055e2264513405d969a0abc1e081b122ae20d441c87e921b220444df85d50c5655cc484906510fa329405280a9022e18dc6128c6700ba13445f5405d847a25145ec87e501062a643458229044e076402e87c10ff9067637689eb185d000e0ce80028f9b06743e647c1833a1f023e5c19d0f951f160ce87c493d727ac601944f0fd220d44ae8f2514a527ae5068963055e285c508889917e9258e4b1839913d62cf454891e0942f455c41990d318f6285a506c1b1137d258e1e183c113d51bb66178c63177e1ed461789bf0dda30c40d98a0d07520b2488b87f5144e31dca64896316e528367868afe8ddb31cc4df8c2f0366039c07486ed141a319c62f8a1e941b1bb40748a0d18bf317c640c3f31e85283651284e31419287e4548a1e98f72d348cc8c1698e730bc3da8c7298ef2e54a088c16942f133c50b4c73937e30c43598c0290030f540d6462787aa05ec36a83af045e0b2c6e188011a1e290405e8447285e189a633c58b0de1318e61781b5177d317e06a80d71679312636a80bf270530be6248c2e98bb1b5405f940a8c4b0b2c3124aaf857e2aba62ac2e909f9314e1e290de85cb0b2c11783b507aa05ec6e18d0f284e111c14d8627024e50bc17285b92a89314605f943a989f52bc6ac4c4d856a5732625c4130b22561a624c4d5182d)) (q (ReplayFast.packedGroup 6 0x1d0426a8b851266304a5c2c4ed170a46cc935802b29ed3a5e26a8c1e9d0713544db4e6193924f9c5844e53822a4d3a608cc11121626d2727c1cd11950f1641093ae85eb0b741e282f4843308647894e458d5e50da465c4bd231210744654e2b9c56391480c82191fb5391e71295a89c6f0dcc9bb4e2b9c56084c10f8e529c5741141088e8c9c4b1184236846f1ced381e8488e6b043240c2702c0470849379e039815a93f339bc7c281651f7527864f08de713f1350e6a18fae9c07422c7c1816b1cd92596a9489651eba05a47124e01800a04d24eac57913a924ee36c8755165514962f08524858324ec1604df98186204a266c373099929ae53182dd14d537de1ad82e32ac61a544808671150937d649191c29be752345a84df1891a16426f7c3f31ee937a611b91208983145c2604de783a6275a6f2c6d71965378e87a8db09bbb1aa476b4ddba57a0d620f4c3b90bd24e940f44dd987060b9c04247cb8f4e4c3a0e3c7cb0d3107160e281c7105530ce2758c329bab161492a43db87820aac1ed4301874a0c026e1cdc30881373617183208a4b0edc3d6949b0a49372682485249b8f0edc36c86450f5937161b28d5706c5370e4248dc2955f08bc1e88aae9b8719e46dfd23d053124ee344893a9b6b124c339848a8fb31db40a385730bd6433c2e388330b2e1f625b3cdb50b2e570a4ffc147028627fa4cacb67132a048c4d44b67823a047c5b345c78b02171a6dec759296536e61fa91589b6b0f1c3b6813c86af0d5c13247d18b021f426d9c235003536c61c983d89b57153c0ca41cf85960f4c1da817b045e073a6d2c5011239368e43d883d2995294615f8a509b3b0ebc8894d99878256d26cbc007000a02e46754c53828e1db46294d9386b63db26c7c3f30291363656783e128c20ae45684d8b846a355a6c1c5730c2d2b3e1ca8393159d2f761d7822f17ba2b820e7c1cf07be1b3c261844728f523e667d813a839f0b2c11783d3076a05e45988263148202cc0e7838f052a037c47c4d7f828e258a6bec76d140d35ee0a38143140d35de1e487f28d6f0f0c50942bb8786490a058c6b7057602c26b7c3d7196135b615f8a489ad7144414487c29a9b32346a6849e86d717b45d940b1872a43ec1b580b09aaf0f448f14d55a58a50826a9c2e31a25354610082989a9b08dc14b49038116073a365c79502f20ee41e882e3071e08d446085e903fe07f430681cb19d6153c36589029a930c9c00d4cc38bda2be2058ccc30162507a618c3a316492f462f68a1c8d571aac24f41df8eb604cc0ef46ab8d560e3a464c3b517a1091e1f982468b5316dc2d448bb919222ea18ac3151861321e1d78c8691fb15b447e46e78cda1b9a335c6350cd524561c189148a230f2c28846bd894e1af26a3c3452a3d337e1c98cde95830edc5604d01825a24220a4c2c9029128d61c08a34939f18cc4e74803872e200a123c3f5048d16a62d48d0092b70e2c4ad4d3d948246ea35ec63b0d7934d61db86d30f59228e1e083c313e115f62be85c511452ce61e08b3891470e4c30b449d872a228a11cc49d047133ce5ca936e99d7153c13941e983d201140208272972b00dc5ca41cf845e073a671c58724751bb686c86ec995f00f42144ca79a7234f404346eda4ba1bb263dd2030ad131ce17d818b27851a4e491869297a34d3c05f8cea964f08bc0ff8d1b06712aae79b80f51cb52a7e20b848c952f48449f84a8b898629020eec7710ee607724e9cd490ac91f2e5978694863b3c5479c82131e51033e06980cf0f95073e0fe831d19c20e3a096ca53025a073c2fe83cf11c202f4164822f0752098c1f98cf30292274c54582911a423b12545ca53025a073c164822f0bfa0f3c89183a904c623841f98cf3029206e406f89d3188e1c7c78c90e318f5274e11794ef0f6d116e1648a9303fa116a4bec1ff1a991ea6164822f0752329a1e7c6d50f510cde01280e10d5e351a18ec2eb03fe2f42182c1fd1525099e3a58a20846703644e941dd866e338a0e7c305025a039c43283cf0bf643c4a7c8b2707520fd41f9916f035e25f454590e31556135454b87b10e3e1a44347872503ba02548fc80e5147201bc00f84f30ac215a42c381cf259e31cc65741dd8bf605ec1338265070608cc69a847303ce1be40ee92f500de13cc18e85610b0e04da54bc4e509aa354c5a04a8b87e63224ad893991aa925f618280e7025a06bc59384d509ba233c4be8a8b0f622a7c4548701152d2cbe21c86710ac916962d29248860b04b418283f5164e0ea42fe8b2f14a61b546798d57097a120c23c84851aa21592597c4dd09aa31ec09683f307ea17f40778cf31aa62cba6b4c11529010c16467812d07e60fd42fe84d509ca0c145a08cf3055a359e79980f11dad359636e9107268e09926afd2c51e320c7a6aec4910916191c8e14d5b871609826abd1f520124c626aac3f307ea12349a2824699db13cc55e4b27825a023c67683f309aa138453f8b271aa70ab4a44469b8c261a6a6a8c2670e5a08ccaf34d4f8fc6520253fc4d509c229fa6a6c77306a9352627987769a8b13b469e8d390111350633e92f49a7b00f401c852a9a73019403492549a6b0e0c11983531a631dc400f48d589e62352679c0bd19e534be17d8d2d83162d860a78b6099e702dc05f8cf291ab1dc446a4caf96da32bc4db4d1fa44e) (q (ReplayFast.packedGroup 6 0xe9c38f909b05320e0c11b86752ac6007a1c6d56514fd0b3e2ef841303964a74111848d0e4a1a44163c68f0f3d088e0338f1919224b1467c41cb85320a5438d8447046a0b3ca05415f88a60bc409e83d50bfa057c06e80df03960b3413d877d0b8606fa0e5c2f1027a057c06f80dd025a14d42fe845307aa05ec0d0838d07622e9c0d786eb0efa230437085cb0512072c44687bb0da2204c9b4872c83970bc409e815f01be03741c68ba7035e114c1d886eb0a9e189c163415f871a04b42c082f1027a114c2fe86ed0e521c8c39582cd271a2e9c1d885350b1a189c1ea826d02be06b43dd93830b4a204c495891319b2072c225822306c623a419291110122330406884091542140c37382132161140e81c8f2d207a40fc939880b0a05088e0c5893d19f2088c375415f8e461cac16686270a020d8c3dd8779102624ac3ab81cb03ca51740af94552b291bb6178813d0bfa114c365d38d174e0ec431383d5035e1eec40987570ea2111c14d8299070618c4365820106c6153c8d845cb8dea1c6c65987ba871b114c178813d0c4e04b42f585fd037e1ec42c089bb0bfe13541c645c3974e1b82284d23905310c6694e8319053106960bd81a489ff1c1427f87090e1a42ea27fd0c10e2642f2183d0ab0a7a3f02153c7e90a1104b6153845312b2294c27f82f1027a04b406e80df02563092096ca5309fe177c153845305e204f409683a70bf60b341ea817b07e60c1c0158c7d0936251c099841f227e1d6c3a9844721360e0c04792b501dd14269f38cb7148d13fe153812d035e114c52984d50b021ec44dd838d0bfe142417044e587e6438c12392c719b21232095c58724d60aa409543f987ea438a183c4ed07aa50e40a681530bf605ec2c38307249a0aa45fd88c10ea6007c27f83f8825704ac00d44d393a615821c6c8730fd20e3218cc295223a446c33c8630858f0d8c8d842a785e204f42fe890914a60a9c0df42a989da50a2153c3d511a22e9c27e938d128d04f616386ed0b8e04145298573074e14d415383c9028635dc2cb85c90b9604f43b482a907960b8c1ad86ff187a2a149c4831919ae01c4045815b002e05f437284d30eb227247f88a0a89a70d6c17183a709ca1ec426944e58b8626ec9a7897085530a9c6bb85c905521ec43c78b9e855335dc2e48a53055213943ec88bf0e611f666bb85cb0f1e2662272c78f09ca2e6a154cd770b8a1e3c5c842a794a617f43ec885d054e0d6c17182a90f621f641d38a0b105656cc5188873196e25ca153ca530fb217f442e853502ba281c15389e285531f6452985fd10ba0aa43ec8a530bfa27c43db4a0b86b6354a4f8c35b05c6177c6de42a98bfa28bc3db87d90a6a057452988bf140e278c15489328e632e9c09883a70eb229743984933828e36e2153c147054e36e242ecff103711f66529857312661ec43ec95b310e6217451885eb1416288c5928c33074604549a789e292e30654a0a862105a51bfe08a83c90bd6050c37f49598f620172163c2c7121123ce8328a46858f0b1c4f8438d982626dc63c8af8858f1bb42e38105071a04142e382c714a61ec409685ef28661fd43f488f30b9213845f98e61026249aa479c5ef28661fd486c8a530f6204b42fe953109aa13842b5897109da49ac9718bdf12b22b8a163c5c70f6223cc163438d871a17f40dc890509a70b1c2e28c2b09a6304a183d26b060e49324f8c6ed020a27c44994a0bab5625ca4f8c10514a61ec4518812d13c60e8c2e48bd10b0217fc43990d92b4a2c943a08a23249a27c42708a0a93e313445074971826206e2499ca1d09a628ba479c5c90b8a30b2459c095003520ae2e485cb12e11f662e485c51441171e58781050dda17f40dc85c713e21f64475887121a620ac6808ce51ac120ae3ec88eb10e643642f7882b05c60d6c2e48ac507465694592874124022d1a415c7d90b021724ae18b168fb31ec45aa478f828616045b3473187e61be60f2831e8ddb0414763465d84a6094425e45c789ca2d4a2d6c61b2781041608281268b43257c79190e28b3f1abc668450d8b6e14322a0c1470eda1502298c1331ed914362ef8c4b0a610b3e3ad8ccb0181041616781050a1a15c626a8bb28a1b13540d789b6893b16f458142cf89aa294c082849d17661ec460f85090ae60b3a284c7b1183e17f461784e117c21c044548c12859f0e9c2f588f327ca21cc43a8af90fc60b3c376835b171e35fc550449d89ca3072116c3b304590ca657f876d15a10b862f689b6854b052c9c0422d8eb2204c3de4105820a069e26a8b42820b0414093c4d516d90416082857107ae17f43de95bd025a17f4abb858d14a617a469a87570ea255dc3698d9707661e540bd80bf269e049c6b28c87034e1cac1be84731892364437c843d09222194a4141ab806e4852082ca531ade15c4ade81ab09420ecc38188130e8204142e2812189aa304a082c2af020a330c2e34105855e0f041ca822d093a20cc41a883710ba1f8c3e984d50b02468c609859d0b3e1684270850d0a1220ac459878f020a0484398865d139e33f44b1884106520b820d5c3b30eb2526c8d988130d5e028c15281aa8ae356f415783c10bfa16b461785eb0fb217241cc857123451f660c082af0bd6171c3ec84d50b8a30423ecc7d909aa2e322d6c2af07820f5c0bd85fd14a617ec74b85c90b5a) (ReplayFast.packedGroup 6 0x2a4467489b0861b08bc1e883df088e069e165822f07a20f7c3ab81ff1206130c1314105820a069a16fd16b0e5904161b3810514a60b7c3cd8311061a235c02e81211d061c04612430d86ce06bc1b3810505be0c342b8436b86220482186c3c10e250b7e16f831908a50b7e1b3810505be32c41fb830d06d613741e088bd13910c361fb8367020a0c3474143f799620b7c1fb8e9709bb294c484849d87ce30921fbccb105be3a5c5298367020a0ee43688571078236642e38833106a16642cd882709aa309462e8ae518a62be424e8b8e85bf17f40df8367020a114c16f8c5f0af90b7e26e8a5306ce04141dc88130e820484091856d1a022aec2b883931b320fdc41a88371136218441087e305bd15b6091856c86d70d9c08289a306d632fa24ec81d07a612722becbc9185a0f042be45c7872617aa1b3c62306ce1fcc2e389e516a91fce1b388e521a621c44758e9686cf0d9c22945c587ea53722b6c5c511fa13ac2b6889e8b3b0fdc2ce88611319127616d849c8c2f17141c9883f0c2e21cc1b4882105f11f661748da48f97335c98c47a3839a12fa3d0c0ab166d14fe29f87de8e431c844df479fa43a3e340ca479d9a9e1faa3c7ca1513d11df60a18f068eb701940ad47578596447a3a9cc8d0b811ce61b9959e8e631db45be47218eda26622f5c3c10bd51c4eada90e127891c36369852487b70e4c1ed45418af21502384c3d127911c161d38df68dff0e0c6e445ff859617fa31bc08b0c6d1be62c08be287930f0c1e446ed82fa2aba373c17b130d1b862e38b0c87fb17841fe46cb93b204e20eec33d03b91ae60be8b4c8bff0de451a445d88ba54d412195da88bb404c22e90628bdf250456545eb8bd6360a1e4c3c91645172e8d684bd0f4e572a2e1c67d25dd16ce1e089928a6b18c427c449d8b7e1272286c92f0329142696392930cea1242145c06b0515140e2f78bd0827b05fc6c540b58e420a7a025c04b0bfa06f405a82f11b1e04f205ac0b514a50d9e2fe8918862f0f440fe888c826307fc44640b5862e160429a85030a1202d4171835b1a2617242f785ff10ea1f8c43990d90262135457c413186b60b8c5d383a7074642e48d88d69155102d628185c90a1217bc2ff887321b221c486985350bce02d4178813d059a012c2fe85cb236604c42e1890902ba1fcc6b0938106ce033449787a30f421abc3a0850d15ca1644296852f09de107422385b28b971724ae185ef172230c456845098a6a172c171835b1a2614222e5c5090a6a012c50389e30b9624240ae8933056a27722e5c1310b8749ac61245098a06012c4f183a314462f445924503816a0c663d88e96862f17f402581bc816b02d4529426ba58e51dc33f85648447183c3088de48403434437b40b5816a17f402581b9037a0e9c1f987b7174e04c43ac8a5d0df102d602585fd037a0fd4178813d044617f4135885b0a2208d417183cd074e230402581b9174e1edc2f2835b016a46c410083170a122f92111c3f507e617f405a89090ef2012c0ae85810b1a0bc409e83cd03722e9c18b83190d62140c11195888a070bc409e82991d56446c0f2888b119d02d61fa80b50a6a0c5e178813d0bfa09ac0bc8ba7009646342818581062d140e1e683a706b652746d98d56862f2e9c44a831724fa183c33a81e50a050c5e5d388950bfa1edc2f282f1027a0f341d383f30b860a5c1c187cb296646c449e8317119e550c39c8c770d31170e75590e3119d08063e591b10c1a08042a7453580964eb205ac5fd0f6e0bc409e83cd074e02d45e586d71bb20fcc98740b58bfa1edc13582f1027a0f341d3804b0eae1d4405a82e306b606e442d938d127a18e4675815712f902d61f985fd0f6e1d443ab87a705e204f41e6804b03722e9c0f28535016a16cc88a91c30a06023c03494790aca0e0c241893d097916ce84d8299040218c229ac5fd0f6e1d5c02582f1027a0f340dc8ba703ca1d441d38f8f28de517431881cb0402077c281c247119d13961718d5701160c6a25cc45921610e367438e2f0a7a39ea167d58915550b1e2d39338854f3e74a11422d85722912101c03b2a91077e14c82950cde18c20e5cdb31921012e0258a5282bf08dc14d412d8dea354205acc91070608d449e85b2809717f40af845305e204f402582cd0459012e0af80b5121617f40df815f016a0a9448582e308a60bc409e8627025a14d41ea817b0bfa0e9c1f988c10d7235540ef85910396104c0d084fd1ad604cc101808b0095077e1d382e305e204f4153802b0a2208d400d8133083e080c9b041cb85c616440e591b10036126c9f7871b2b31072e17181df29621d4c00f81ff039508b611687ba854f104c9f482492a9e4d8205ac15f08a60bc409e83d50bfa0a9c0d791b30d961df41b180b501be24542e142a78bfa06fc0af85df08a60bc409e8627025a14d41ea83a707e61de4abc91a9059e037c27e8133083e077c1539361229200dc2db93e909721604392838c854f14d42fe8591054e1c9416342a78a6a17f42c8856b05e204f422383f30f6217ac39686af039a0a9c94e848d1abe1d042728c710bfe172426a89b489cb21cc3f490d9237e3982153c56b0a6a1de41f983a70bd61a0c14b847d070613949c788c50e8217fc43990d90f3a0a9c4e442cf8ef246a41f982f1027a17f41678591011e140c2c0838c8a07)))) (q (q (ReplayFast.packedGroup 6 0x28a65148961042a27f2565d06b0e0e41b245ac36f0f6a30e2272c5e71f950c6e0fe82e3063622d42724ac587a2376a485ca550359073e0e781be815f02bc055890a95873b8c75881691c1d2ac6558816b02ce382a558cea102d23822416cab110592ad68268bd71ee92ace76d8ea502ce3aba558ca7d008e436a557ce3102ce38a2555cff51f2605a471d49b1a0fe3ec40b48e64931b3b847688edf1dd25504772410d8b0a1d940869254930f21741e085ea878b0ed4a824393855e0e4cada89b1078a20d204bc09700351b8637082af130d1b5e08f898c8d8b1b5c3624aa7954e41dc2369078954f1184231908691d723ac05688e895474ba41344a8d8d2a36d434c46db8db6426438890928db71c1c3859090843f1b6c54642198432388479782111e3d086610c8e190426385a10cc21f04312a6e54d8e1f08e23d4254dc46f08da3882547ca8308ae39fa546c41524352a0e25c846d08aa39f225cc47108de12e253fd093042640ca53ac88d16c529b61d78dcc94d70c84171836294cb40e4820853d1f49210e421908494c740d4109909494ab0dc4a284a538bb6371a51aca3508c630524fbca6f12f6211c5464531a55e0c8432689f683b70ebc0ed8530948f1db45364a45a0f612947734a1193fe05045084a43a52201cc9f448b98ca222e251aca3508ca113473e4a359cee116485140c38186007a515c5ab106928861cb940c943313b427a813a942b1404a6d801a8c331cc45df45558aaa18642e0479d823a1e7483248db8b0a236a505c3bf21d524de47581af126d281e2fe85c094073edc7c081651cd5277e7168fb302d63d7a100d15b040116d653c8a5b14e653844bc407b879a0e241fa817f02fa345400d806d052e01bc035817902f606e44ef807a86ef050c0a38a0280f71ecc2da85bb0c121ed42b0805d2472281a012c07b19c20e241bb80250d5e3602503cd9b1b3e14dc6d749c39282270c62686e093f72e5498f48d19282036445b4877a40e2344267887693ef011c21447158e2a1c3c38b90c493e33f5c10a8e409373121401e842680ab199402a91e882630f443b981308097012c4dc49ed809653424f4c04b1be527960258a6a93c7012c5bb47db80961f6a440c04b110127860258b4893b3012c5ba49d7809653624e9c04b2419271602590269387012c56149c1809627b24dfc04b138526ee0258bf69363012c58a49ab80962ffa4ccc04b1851265e0258bc0931f012c566498d80962dba4c3c04b16b926060258b7892eb012c57a497380962c024b8c04b15f525660258a629283012c52a493d8096290a49bc04b13ad24ce0258a74924b012c559491580962712485c04b1355240e025899691fb012c55148eb80962602474c04b151d23960258ab091af012c54144e78096139a468c04b1831233e0258c0c918b012c5c548bd80962eb245bc04b1535227e0258b4e9137012c59f487b80962c7243bc04b180921d602589c090e7012c50c487180962daa430c04b17d921760258bc2907f012c61a482b8096301a40ec04b1609205e0258bee8f33012c5e743a1874222da3a5c74b0f161e641098fb50a724202405cd1d1bc214e46e847f38b1614ba3e8d1fb087612223ccd02b0a723e8a3c5d087042640b23a5cff51f2a3fca389c7b9036a1eda186c6af0d9e009418647018bae4f72318c5612656158a311c4470c2f18c414d45fd8f2e1e6400f45ed8bda25d4057897a8bdb02ac49b45eb80962d422f3c2a1131e09041218ebc84cf099c4fb874713f5099e3a482668b933ae43a0887719ce425a2e3c517013203122d2c5a508de11b474645a59d0a11c485f459d80964cd22cdce471c4a11c423290a68b03395407d8ed68afb03d4799457380962b64a918b5c8adb012c40b450d80962782281c3231b7d13860259510851b012c14644dd81ee03fc70e44d589aa2a9c3a48a6089ab1d1c3a58a64893b012c55a44538e32348a1b7c04b186d0dae1c985ee86d3012c515409b8096026a18cc04b1731063e025818e85c3012c60d412780961ebc5e141058bd234d40e789290dcd012e0258104824308bc1d78bdd176a0982082c105024d030e0618f5a820b048408294c91d2d041608289c9020a0b84621412186320482182c7950dba06e40bd83d1045e0ea4470838f017a02dc17484fd060a006a18cc7b108a50486a938105820a012c0934105820a0c6409088d71212172452984e109aa2f841b7926a8243048474b410588a6294c08283190c4a04841b58c1f0bda30b45848da3107d0be61ea850103fe444462a83588243294c2298121093a041452984530772204c3a086250a1a0c641c985810a060be426a8af918260ae4091859d107d0be6529845302420ee44098741020a189418c83930bce21cc43d8821107a0f742be836928ea0be406f811509b9140e51185030246185a090c3b914a6114c4098741020a1b4418c83d70bfa24242b98121114a29743a78447125615c40de83d50b3615b41f088370fa6135461284130f1623ec2d28769171e1f642808dca8adb0a8415f872d0d1e29fa090c56d0241166e06e938c8b330b1455b457d809636322b8c3b91bf11436492831889bb2d8428643f7a4d6541c9264319863215c40d785c90a061f4218cc453063215c21b3c96315410c4605f8b3d0dba23820d3c757034e36540fe81ff000e) (ReplayFast.packedGroup 6 0x137c5ea400397d62fcc40b846b141e06c41eb80030ef21384047836328e1000e5f989a70baa2fac2358a0f02f600aca648b6500060f04596828f10be2b9a001cbf317d611ac50789a7299215e42ea839927660f744019555106620d441b87430fd21f8c83281170236258c5b2832502ea24b40158145114e029457380031b3a1f245d046bf833626a40558ae88d732ac475445ef9d3a3a5429c8e9e8097012c36b89028ae70cfc03885732525057e24f86a702bd168621295d9084516762fa8be08ae716742b99271067e01c49df86810cfe12e42d085fb0abe13b41f98817036217965d189a70b5207e45f345a9877e2e022d0c159021e157c2fb88168b3b023c89c92711ed5164e01f80ee8ae74a7493885730b26124440b833f266e4bda2c9c33f081d15ce938833f089621bc25c44e197d61db45c04451810e4dc404743f7900e19440648517093210921ecc5df0bfa007c0e6851721a10e4e16483a9298634dc3218a8286d7245417b94c900b2135c17041e18bf6161c671924d1a82286a0cec3a71b2502be0579474824f22dc43881d312e9041603793a0813317944e080d910e501661b785a1107e0164082819d0bd2078469a8741024e0f8441c87dd05ee026408a82730146040416ec08109390a7679981a11f4d078642e82f7037a026c270883f13ae36c441a882106be0c6416e829d03c223b41b589ab099e233a1b5c5fb05ba36c441c87dd106a20842f481790f2a13b41b585c107261d044a4811504e6028c080808317b61e621b5c5e902f21e542fd84ed0b0e17041b580a304e604546f1874107272cac47f86bf29f63cca1b5cdb110721f74080836b1bc61d0459588ff1bb90dae03c811502d605941398f3f248e277a14ec2dd13ae36c441c87dd106a208441988270772204c3a0836b022a048c13980a30202020c0b290ff031e26641fb8816833b16840df410586de168441f81bf051a17a469a81bd020a067449a829d1581067604d86e0820b0bc42f48d35020a0f140ce91d7126906762288126820b17a469a87410da60a84082818b130e09940e88393024d01661b785a1107e01640df819d037a0a843698b2b019a0f642b98451855e17aa1ecc935045e0f54373865312ed06760ce82f7813626020cec1bf0da62cac3a0812706320bdc0e8893503390786484818f0fa9067617080d90bd502661b5831880b30dbc2d081bf07b206f441f8723013607a4395835f0132063c3bc8fff212e18d407a8e71172a4c7c81b8059042642740f08d85089633cc8424099907e23fc04d835f0e5605e43ca85fb033a09cc2ce85a90b26145428e80990bde00145ca80bb0822114440b45ef84e6026406687a9128d16a647f85870542026c3a083191332260442e8acf024617ba2cec2730bf620fc47f872b077217a40bc859d0d7616a49f085c789261f4495d45a98f2a16a4acb8cef09e64a7a2d4c79507ce171a2cec3b902f21e542ce89130b52145a2cecaa7102d067604d835f03d223fc39583b90bd21e5489289290b3a15ac35c86f926421d3c3b0911525ea4ec433e80f1033a263235cc9290bf60ee42f487950d722e5450c878b27c24bd43b092030ac51e2e50c852700a2480c2b046b9a77e124c97a852711ea46122cec8ff1252026c89285fb06be07a439583b90bd203343ca859d0ed21d84951878b0a661e8435c80470f5250e42a6848c8f530f5416846b98f2a2864901813b0ad21ae423a86d109791e865ca847d143231ea3c5c0ed11ea2e5409d47618bf605e42768521197a17042b181c90346027e04f838e8b3b03342ce874f0a42423c7fa80ed222a4bd49d8867d1a724b24845878b205a41fc2258d328b3b208c0788eec8ae722f406c887a8adb15e484743d9837a0f6407b809b031e1de41af905687b303340df85e9077215b41ea943902a63e3c40c822b013607a41ec828d8b3a0a321ecc09b06ba35d46b88fdf1caa15cc04089d709c20f644f291c08adb06fc2b688d10102026c0f4835d1386395406c89fb277a23122f2c0d501ae226a2d0c83f0f620dba151c2a3035e1ef2151c2a311c90c162808b7300350a8e43a809b16f6047404081b9060a026c5bd8875288a265c1fa83ed054600142f292c525763c647ba87a1055a16822f2ce551c4e0ab415a8045007e168644f917912e50a8e1e9817b060a16843b08135002e004417487a5142a0d3c72a82a31ece0d2c15a822f12e516861e983051c4e3dd498f889526320ab41aa8acd113d0c161f987bc815f0eb43d8807b07ea0f4467f83f312560f7c05783050f521b1c4be81ff15ea0a5a057c3d10f2a0eb403d8cff07e624ac1c782db1aae1ec44b887b119fe0fcc0dc83ad00f61e544958d570bca065c1fa80af05220d542d08445126e2564472893d09ca047415e94aa92570e0c8d240af875a1e541fa83d11aae0f7c1c7829705b607fc05745e5875a4ea42f28876815f1ec41f9881d0372065c1d683f5015e24ac362801f09ca29741248247112f24dc4ac889711f902be063881d015e3af47748ee50e1627624b8c3f507a23aac77e829703fe24048c8864317961eb406385e109ca262c4c7889712e12bd61488ae3a4720d52547c2cb22952a0e4808c4689732a0c25c8a8f1cf528468b0916293ff28444ff8b8295b3184caf44ad18b5a4b32566c2951bd20a6231cc5fd0c71)) (q (ReplayFast.packedGroup 6 0x387473385910bf206c40d6921f1652030428840ed87aa112c1c6808f059a0d8c15085fb287205340a9817b0a2a0dac076852106c604fc26880f50a4e316c225868b0b0639a473392fb0a8a4a7c27045278fca29c2290c0831c39144607a851081db182439580ed153611bc28845158896023c49780831c3a14460788e0e8a1f06c40d780c381861eea270d3d11cc6116483a44c18e360a6a25cc0f701fa3a6a248c4dd078d12360d9843688e71c7c14c438d871a0d8c1b081b3013510de0d7836a87db1c9425e43e799b2569a1e3ce5508b2412a1c6c44b011e020c26e8e5486b7124425c800285b701cc9d04273948a128c76f41118af21ac2064c82b099e0b82061c79b0e0601641e983b90bd205ec04d881301864fac951811113d60544139934f05b60d6c67780c90e6e0f7c1a9835927760b4a1adc6d12aa50b6e0a8800500224a8c1e983b902f616c4256891d035a47ac037806307be1d8c49181a5891a28d4001411181360ee440980c327d61e6c381805907a61e5408885b70b62126c16d92cd06b609cc0d28cfb020e0ba40d68359051203921adc0bb125e14041ad42db8186044424d879b0e0601641e9809b28ea055407282db1a5a24ba16dc3b90f361c0c02c879504e6069467d83651255069613986d11805044636883b9102617a40bd809b0f2a04442fd8327235e24bc6b987628223026c1dc881325464fac3cd870300b24b341dc881307a617a40bd8795034a0b6c0d685c1235e1014085811104e64d3c1c7835905120b4a16dc5af05b624bc1adc18b26cd0b6e368938281871b443cd870300b217a445280c302a2052c280892f2619030e16d88a50772204c3a786d10f361c0c02c817b0f2a030c3ba93690cfa0d6c1c68063078e2b940018591086e06a428b43c785b61b441dc8813078e062c293852128160f6621b8002878f16dc2f48273095a37c4295438d82f606a41e385b7013a03940e4801b0fb2044a1adc3b910261d3c16d87750cfa4da445286d10f361c0c02c83d3035a16c457280030b220d6c04484b886b719f433f808f00ed030e16d89090da21e6c381805907a6026c06181ad0b622b9400188790b22020c1ad935706ca399a1adc08f0719030e1dc88130eaa22943a786d10bd205ec3ca835b0352030c1ec809d012a13021ecc0e5088e0be21e3cae50a2a145c0018443011210da061c7550e9e030c24c83d886b701b45b142db8772204c3cd870300b205ec3ca947502aa17ec2768c7d07ce038424c85330ae209cc5b08773279a24ba154c09d143d07e61d88daa83e70fa41f6838e833311c422c9080831326c422a84591ccd02c62ef85d5074a1fa486c8301031232942db8e44800702c40018ba281c30554a3a8a1b10525472001c1f9036607e43d981f305b6269c00194a717e5000e5b281f90f66000c16d89a703e62fcc6508be6800706641ad83cb03f2175c0f982db134e00ac1e39065188a04540518003033a2d842fb858509da553415483f51a8a038479080ef0a222b9ca4e8472878f0f1c0fc419983e607e416d89a70332045483283c78f662fca0ccc003141e2e041e381f90bae07cc16d89a721b61614276875917e61754622830101461fd40a0819903f216142eb85f71a8a0fd456341f383f21ecc27087f1115a07e416d89a70f6a2fcc0f985d700062d945f885f70b0a1ad457383f307ea05246a28b2d15120ac4a4441f385b607ca270c7f1115a07e416d89a70f6644045f943d7a9ce53c20fcc1f905b6269c3d8886129921f6a0fcc83f03f20fd41eb41f987e607e21ebc8d7011e0b0ca4442db902e06d40fcc0b11745061e09e8fa0816302c426b8be08163205c5f881f9134e1ebc0588b2d055e000c40b8bf3030e28ac8ab41f9902e2fc40588b2d055e1ebc5f98be103622264507418781622cb45f98be707822f4a058c0b103f21a845f040b1902e283c0c380b117e6250c0fc40b1902e02c43d78bf0816307e440b8a0f0362269c05582b902f61e5440b80030bee02c44258bd516ca211c5f38759293629f42558c7c83f32b9c0fc8a0f07ae2d941e182db2b690f5e0fc8a0f045e00ac1d783d7134e05e46ab8b8109c22fcc1cc859d0575138640b850f0f5e138216dc83321a60b6a1ebc18103f24b8216dd44d17c107e63698ae7134e05ec3708bf1058a07e45f986e705b60f5c5b29503023a174c1f08bd5106a441c4108cda87af269c0fc8bf300560f5c14785e50b5222fc3eb8bd483f30b14001802b072e205c2ea950316ca0a3c5c085a9141607e441a85ab17cd1b8640b89a70f5e2fcc370862729922d92370cbd5289e1fa441a8f2515111b5e86987fa883f107c21946d38362205a0c3c1b1134d000e36b8ba3030e000c5444187902e2fac36989a70dae2e8c2bc86e1030e2d943d78bf1058a0f8442588370fc603ec0b941878dc20e5c40b87af17e20b1442383e117ce20d4a4d87e9030e060c5ea80ab22811b863ca8a21141e0e5c40b811d023e2d945f383b329361ebc3578bf1058a0f84419883510c61fa440a944f17aa1b7457380ab27aa092c2ca8597045615048898b808daf205c36b81b3141d1b5e5f5857902862a244b187df21a6535c5f046d3902e1b4c0da8ba28da72fac3698bf3102e11ac0d88a0e8da72fac40b81b1141e0f0c4619593022a434c4198c9915ce1ebc9a784e197e2) (q (ReplayFast.packedGroup 6 0x10be225842e88cf112c273400388ce000a03fc07f0005136626c800289a3134400145838b06000a271c4e300051196232800288c7118c001446f88de000a2bac5750005116622c800288af115c001445588aa000a227c44f00051136226800288e311c4001446d88da000a24ac68b00050c560bc831486570cac24a42cda2c20b32182c3d3060916b61e98a14861b0b2c18642df85be52ca200c66d080104362fb810c86e70dcc37f45a985be18322d2c6471371167616f958486031754180459b813a35322b7c5fd0add1006030840103f514ae0088e00809f0114027852887ef175c2fb88c709da436c33e852b22c600141fb45919e6e533c783446188c2000a2c3c35b034a16242c284208b0301ac9e6417d82fa17642e085f9231908ce35585c081ab035411989ca81ab035406b8a4e8107020c001457d829e4e022bbc8d50ee246bc9ec849b046115c606181b68ab33ed484381691cd1151638a8545159515261639383097e158c24c8d308a8f154c2ac8abc862b0ec418a81948a8b1c2c38890708a671a0403a892689bb13742be8e548a2b14542c04527aa32145607f95588a2314443c48e9a8a1335ec71644af857e12ba270c4e114760ae453744e1856a0afc56944b780060d9404784e089673c040b38f08896329fc7fd44af85860ab458f43598b7616dc2ab855306b11256849870f209d124e9f5916289232cbc9ef448d93be2bac0b381691c4d10b654683c687cf1a0433a81a4878f166c249800286571c5c19543618f4e29f2195c70b20a50ca695988b908490b7e2ed809a859b4a74977829480ab10b40014029857a0b0c49e40019dbe10ac22684c50002383c0d2802900aa213c89d8d3b237a102c75e863d09f603fc7758ed704b2352a000c4c5089a0004385870f1dca3b5c6f68ebd1a7621044269273233a3a6c9548ed08003113464984e70002216442b8ee52276213469d919d1d7a2934768400189ce220442c800109290a763d882f729921c0c45a4085845e1b3c18680dd010907861ea91611422370c191876683970f0c4a541ab8e8e1d245b8418fa64a0b7a082c40f112a06b2076c6e90cce13547c240c38e06123406185f90a29030e08280c3096a1b54076800307aa063c14e81b12b1a0f1c9f481ab0359063e24680c30da24962082c48d018612d425784b70da203b4001817b0bf604149f085890f75041636683e70399030e0768003016a063c94e8105035e0b34061806f15265632082c0b5031e4a74076800307aa14842fc81cb03c206b406f81050eae485430481ab12cd07861ea83c700e620149d08a8e839706c4290418f81da000c05a843b2576063c0e581e1053b10dc29041e1887217ec0bd85d90b1223d435d8493123a10542568553140d072e0c780ed000602d496385fb08f611dc66785630e562014239418f81da000c05a843b25764b1c21c85fb07aa065c0bd946b0aa21bec2ae92f5253e50e40f084930e56063c0d981b10f5e0d8c38f911f052e0cac953953b0396135464582bf1311072e82a80ff1cdd063e381805901361e6c4f194bf0f7623dc4f2889681874e849449144816b063c16680b5039603b4381829d0362030a14ec77906c624241ea8249078e06fc2fc81ad065651fc9538287053a280c1b0853d06523e4c4f08fae86c339947d881651ef50ca629e84c51f710a7600e90851ffe427483e84c513c1063e05a81cb07aa063c2fc81b303620d8c12483c7035a0334195829d03531de40d4861905720ca214ec29d29e63dd20c7c0b503961c0c04d836100b21e6c3bc87bb031e06bc82b82490351072e312836b059608bc0a680ed00060f542fc81ad01be3e74165860906b6142438f911e829b0f544028f8e816b12c4076800309221c0c05a8417017600fc245926b0b12016404d879b06c21ba44f1804b1f0902d6001868f0e060f54259880502a605342199293039608d405a44b3800612442fd891d09ea15842c4858700b2026c3cd8361270e1ba44f189f8896303b400184910bf61c0c0bd835b034a2a7c2c48587095a12cc02c879b01360d8437489e31b5a1524193891c892317ec1ea803726323e740d643e78bfa542a1e3d21f165203021c6c845071a3b041208ef2871b08fc121900a85c333b40e640ed85c203b40d9836285c303b421b819981360d7a076d26701d9062607e8eec81db0b8407680df034206641c683c70c1206221e3c1a101be112c1ea916b247a2fd46e183231422438c30d860f0cfa0e0c1ba87af0c120f9c3af88c709aa16921c6c44b09c245ac3048aa683330b8422580ed01361c0c02c879b01be0e3424883c703321de40c781a981fe39c20ccc0ed01be0b840d4838d0896026c38180590f3612440cc81a10c8e224c34b449181be0f540bd819322d6370c1918a110e5a19f42d6838b095612c42a385c8871b112c270916b247a438c24e42e185c2112c07683230cfa0e3406f916b059a0d8c38187290a2a17ec30488f5154e13f40d08043058e158a170c2cd06c6112c04782e0871b0b34225808f01da037c221836305c31cac0ccc1990cf503b6076844b071a06cc3d882cd00ba370c0c7877905c2112c2c8842d10f242d21c6c0ed08960e346e184908a431c0c28ac0590f361eea248c44b011e0d8c248405780ae09921c6c0ed1212112c1ea82cb011e0d8c22585770106) (ReplayFast.packedGroup 6 0x291c15f8730801700c400580330a4221da005c74f0062025401080b50b16002c0be818f00de038c0d082ae831f162c04a848b083647e40d891f300d60aba0bec58b0826122c0378095031e0392005c74f016a00842c585d700620254150822d042e104c05e848b1b6a0f1c0378d1b00361b7c278800b2b8e05f49f492c327b1085e05a80210b161d3c10b8030855f4a64246404d83161232010c02100630a8428a4021806200cc026802083532b840db402181fe00c405a8e67055e008473183c71b6a0cdc3a781a908164644ae742af8afe0aba010c4ad016a03fc0108e6718b61d3c04a8337003605f427b810f09ea38b4484853b1ce233043bf433781fe399c3a780b500d601bc716835b1cca14e448485f7165e134a026c0310c1200ce8f7828c804302f405d8abb0ae208b2000c031094203f405a82a1009a121c241847d00663b9476f84bd1dc212e438b865f000222540318f191dd2008475e88650522254c4e7404d81ee0cdc7ce804d1e7d0cde07e804d1dc500c615080310ad601343a78515042f48cc06d404d81ee03f402684b9112a00e475381671d620684a37404d9f3a4aec0328737096500c607b80fd016a00c40268f3f1f3a3b8a026c0fd090e120c23e803309723b7c7708ee5112a018c78c8633004200e475e8ea70862220c89d87ff0b5e048c335403388fa120c24380f71f3a00dc95d8f3b1e7a3d0498f804d0e6e197c38b86331e563c0410b80330c16112a018c0ff016a0a843a785151cce48cc7138337090211d495792231cd2399471d8e6b00620874218917707fd0cde07f874f054214549198e27016a398c01983371cd2069438b8633258e392487186610896273c44184a322761ffc73585af1992048c0eb8e3a866f03fc15085150e9e0cdc05a94a309b2274c146809b037a06fc1ea822f297e064488f82630e3221da26cc47b1cca02542c486010c0a24244028e2d0a7a39c4338925f0ef6127c2b740b58a2602d426c84d11375144e047874f016a0a841b18515012a4a64304836301b7201424640b5811e0a8405a89d3051a08bc06d81be816b023c15085d9016a08b421a822f0d3200ac1b1874f01b6145405e81b702f617e40f084fd06b60694256929f064e144a200c0bf036d048628a812106b9036e46480bf0a2902d6047874f01b601bc15080b515760d8c28a81a9812a063e06180e281b702d404782a101b61b0436883630a2a4a8413781a481b70d8c05a8abb011e1d3c1508515012a06a406185f7036e02ec06d818f04e1064e539874714f1063eaae8ccf01c61604338869b0d2d036e2c288052b9102d6150808f016a0d7428a80bf0daa2bb4520874f031e06dc2fc808301b639920c7c06f031d036e62c845508ae11347338e691cc6036caae40b58542023c3a780b51d8a064c138c60906b502d6150808f06c6145405f874f012a1b5438f94a311ba1a5c3398671036e02d4072806b010639247328e6d1ce238b42688271065a14f4200475f87aa17e4a12474f85421d3a0a6c2a107aa05340d694790bf2026c1ae84dc8607031c11783028e9f0d8c26e47439c2211b4709471194e20b0c5d746698f5e102a2f2c3b717b116c611a822f0181129639d8774855f16c41578a508553175c27692550552170221aca570bc908b611682bf05860ad456d422d845a0af41628a36845b08b453b442f96b60afc530440b88160b1415f8aa488172edc1618a72868705a4757420b88de118472b402f805e38e43a18fe502d63d8c7ef820b1fde1e0c9798fec84171d0c7f2802f1c7205a47c892eb1fbd00be105840b1fbe1d8401784851fce1d0c7f287870f0a3fb47f788df06863d8c0b38f908417102c7ef8761005e12147f387431fca082c1a187851fdd082e3b0802f0826128420583251fbe11e47f184851fce197c01e87431fca25846958f9100be34fc0b3874f10aa3d8c407830b04163f340fd826d085e220426388951e2910be3a18761005e12147f384790ebe1c447f48c7f0aca2422205d2d51fbd00be3a18fe50ec200bc23f8fe70f0e3fb43c28fef1fbe45b47c8816725e63d8a017cfe3005e19a43368fef1f9a4c4c7ef402f8e861d847f18fe11fca1e2475d802f094a10bc7c8840b1a7d10be7f08ebb094a00bc3b087431fca10bc205c84f227615fc205442f8ebe1d842178435098e13140308f151fd63f34148916e8f1300dc3c493191f211e263a18fe502ce3d8c0c592bb10a63e7429580d1013617dc69c476d80d24aea3b0c7431fca1d8422a8fe28ecf17dc63e4761a65201a43a18fe50ce63f9c00192db1fc11d7e3a185791fc91d560d980e68e9f3dbc7f58749898a22023a1c60901364bc47ef4737831652d238ac005084d0cee19d82fe8d3f1a7c38a907f0a7a423a38ac53910851bfe88294788df30f1c023848c88a311441e346e1891a237c1e346d38af2258a35ace6908da118c733851f1cc51aae2308e66892b160c24a94648d1b12543c6468b91aa1b1233dcc89040e47dc0d243a586b614740d243a3874a0e8c4c5463d876e1b1c6ff46199d6a3bc429c8ef48acf175c2b3460da0e2091476e45e99db63abc29c8ed887ef17dc1fb9254860f0c1c85045e58bca12bc1588a4a8bcb12bc53b45b196360ab453942ab85562f4a225c44b0d1916be22592fc8817112c2054435889610d2273c44b23d1))))) (q (q (q (ReplayFast.packedGroup 6 0x143c025890913aa04944cc404b87b606bc09c804b015e0a32287c3db0136278c0d78139009602bc4ea858d07e63df2057c1af015e27b407483f31f050f6e28783db122a026c025879b13c650b2287c1bf0f6206fc0d7817c837f06fc27b81bc89f713dc0df423394c63ff204fc09f046513de0d883db813613dc1ed93b5035e06c4005850f05b213ea287c50f09ed08161028c5689fb0d9428a43db836213dc0d780bf07b612f464d86d50f7d0f6e27b83db269e02fc9a284170826480c8c284fd0c4a1b5462494f9121513f627b81b1035e13f21edc1b1035e13dc289934f022a020c27184d1107e22f443888b70c4a226c1ed88370fc6160c0b9451389ee020c04781af276a144c1b28e3a8a2706c4268812689fb234c3df44fb83a600ba27bc1b10191074e40e849d03a6260215bc2b7122913c62ec930c89c3492c27344a9895213661228af089470dc4861448186ca0d8c2be801b0472007c3b891a888c7381428c83578c1e0d5c0079162885f0f1c21784bc889729ac1b2443588e2377a218c43108ca118c73444319cc611c483c442f904a1a8c137441d8c120f1a205d4592b250ffe224929d06a10dce8b892cb1d26444204fc09f0b810dbe232846f215109ce52284a704e50d5e308841d093d0cde08f812312d5082e105905908ca396a15bc11d05ed0abe0418170854b160c34642a3923206f4151814d81360fd44c0883f103a026c0f4814d09390a8e0de85eb07ea08bc595809b0bc90a361f986e9009604e44f18f84842f28a468b8d0683c3126413741db845e0f4414788f8839f1e9c66741a786e24ae20a6c2b70299067e26284c71e85063e2ef891a83134734474417d853a26fa0b6c3f31e6505360e9802e826717ac04c8369138a0dbc2bd819f0fea43644c088670ba220aa096c3d1076a08bc0d341218a2e54f2086c10f0ab502161e8822f166900860108085056a2b7a042ca7b00430ae46b6400b8016021408682bf056a0084116812d036221b2010c10d057e02140d889a3021a020416182bf010a002c019817b00020a84090813314820a3c0108bc50bb61b9c1db814c80431ebc5af839d004104ce0908085021a0afc09987af042e2ec2099c121021a0b0c15f8bc50dba30242678710824322a4005410d810a002c27d803300020a840868133036225e40908a7919421fc4456816d02fa0ebc2da417d845e0f4c0bd838f24ba29020b6c2e329c2296a0a6c3730f590486117817b0f2a0a3ca77812082670434042822d029a1ebc53c412194de133c538410d85722924019817b00020a84086828f02421662086c085001616640d8898514ce1ebca708ab8810b0a3401980850001002e019800100160a34042c1cf0f79002e0c782bf006600040bd82a1021a05b40d8800b0816267409085d5051e313c217404f899e2e92005c03302da08bc08685f9031e0004150800b03c2013c0aa8dd4809f0004019804f03620afc484857509a2266c3ce8b58809f05ec015828e8017063c04085d7006606c4086879b00020a842c5800b28ea0554463813301be05f41b292c5009e06245558a7d043a18fc734400b85420004019810d02da162c0c7822f05860afc1e982cd0546021400586f1099e3022042c58b036208bc1e9808503b60a94157841b1956335424581ed06ad0abea90876f0a2a47e426e42a58e4a1c6c1ad8cd5263e1d5a090c3d306f21e5c09041db82f60a9414781db0bfd021611783d302f60d9469e83af1a1e0212151c2bf176505b6086818f056a0afc56b81b1131605b42c586f109c2133c56a416d89a22b52086c18f056a0afc086822d025b1ebc56e410d831e0b0c15f803300020f4c0bd82a1045e04345dc8bc5025a2ec404081b113422d7c66f811d042e05b45bf81831752028c0ccc057097905b60d889a117622d7c10b811d0bf20f4c3f587e302e605b42b5813f035a037c06e819919560d942d683050b063afc9ba863f1d89085e36a8199899e2ea2086c033045e00041e9817b05421e5433487af0dce0edc292828f05d6371436c86c714d207fc8b081a1223e0434571418f94f605340c785990f5e2ae20c7c14d00660004150828d11fa24cc492822f058a1c3415141898836104c8fc851482fb175c54b90da81db04e4076413382aa04c4a3a80dd01be17ec2eb858524aa15f4191861f09fa04cc9f8414d94f600cc00082c5029a0a340e782a2829b0ae4162803300020a8455b83d302f6292411781b1130a5324533812d851e0ebc6878121810a2902019cc6318ce29ea010c57f14bd002e0d889790586267a000c00113a60a34117800b029a06f2005c001033200847ce800a8043000414689d30542008444a81990a2900861178007000a3dcc0908f1912420982000c17d0002008495d803280430d8c01040b581ee00c601880b50a7614f47a540b598823c2a010c17d00c600040108908800305f405a85890bee0d8c00088650972063c95d4001831217dc05a858902fa0a840968087258a00f43808000825b018c032812d00d2134a0c4c5f7016a16240be82a1045a10d41178189031e021c95d8f1919aa09840ea8eab06e20a5a0c7cd390001062611792c7087610e495d8f1904c209941b8915b223d05f61b1800a80431de401080f71e8d00ce1b189090ef200840c4400186c6000400540319e9e3d5429c8f108043) (ReplayFast.packedGroup 6 0x1ae01485f70f2a17740bc81e90e9a1d94ae48555001e4572013c029001a06d41af8311076a1ebc3ca81b1047a17740bc806b037e1d34940847508324d14aa180270bee10ec27685c122ca079c8a895c10d52100c36d8c09099e2a720f3c04d0a21009e1af890902ba1de412f80270ab2198481b41bf805201ac00681b506be06c411e81bf0cb2183c339867d087224240ae8609004f12344a285592a862aac52386351f7a39c481b8147004d06fe01487af122e02ce20e802880d700a400681b506be0c443d7806b01661a4c21840b380d60d7c339843080d700a41da874d19760ca2006c029001a1bb41e88179045e185418887af076a177405981e72b820f1417d931900e601ac564829f04ba37d459583a5037d079e01483d102f208bc006861501660d2437683110f5e177454381e7122e371c6fa8673053e093c30482638eca1d3421641e7805202cc543800d062206d41b286ed02f208bc1e883b507be06c40df8cbb1276079c0148a870f5e4aac31e826305aa162c218426380520f1c1ad8329277e379a0dfc0290e9a1072059c029036a0d9400687af06aa24fc0598b950c121be2059c029001a1ebc0da836506aa24fc1da879502f208bc1e883df064a06c411e80b303b624ec0f381bf0c7a196433b897d053e242444a954313ba050c7d18fb51c5a3e4c31a8026837f00a40df80b3805200343d781b506ca0d5449f83110dda05e411783d1076a0f7cae082fb0166023c44a808500d20a7c12e8b2b0c0618242828d391a3102ce01483b52b821824026400d80520f441da822f03620034ae080b30e261d5c165830d08a60a541318f9d01c64d1403781a484d3182401441e9891e0f620dfc1b503624aaa05cc9fd121e31aa006c179045e0f441da83df036a003405c81e90f7100360da836507a20ed40bc800d03b6480c1c3834e801b00a40da8365037e05e41da8625017e00340e9828704d206c409482a306aa2a1c6f382070d3209c61388028854705e411783d1076a0f7c2824269805218942ee81790bee28649ff8cc512fa1bda0e9c22f24ca442a006c02906ca0f44117829f112a074c0839203001a093c24d8767235a00aa0e9c02907a20d541a7838705d2076c0e985c3040e1a6413842078ede00a20e9c0290bee161415441bf805206d41b28179045e0f441da83df03624aac0f481bf06aa0d3c1c381db040e0a7c134858503a509a644a92ab06ca08bc48485c304d200a43048ac301f6399a134c56b0aea0b941348d0507d60d6a103c029036a0ed41518dff268a309c10342a380523e6c991864d040f29f428241e98eae111c3678b30837f480c54381b506ca06fc34c81e90a3e10c20f4c0292406041c54381b503624aac11781d31bce0d6a0dfc0292406041c54381b503624aac1e8822f0b16074c12781bf053d074e01483b50bba05e42fb8a190a522a8a0dfc0290362379c6ae41b5836a00a20dec94f131106e67da846d1f6504ce09c8b60825b0f1c66c8a00824f4d1439783c68137131426390531d7e3cca04cc00526e50166103820d23ee0d6a014c029103a06fc16e809900b2026c1fa849d03a60ad40934099854606fa02cc1bf019606e2014c059005206f40df83f510b606e418c812d0132026c2f581e9093a0ab470d8133011e4d3c62e9516826706f40df8059013600a40dc80cb07ea216c18c8133025b0f2c1d4812d045e116c37a83df15150c660df8059005206e41e5885b0752026c0de83f501ce3dcc096822f1a161bd41ef889523e6130c223806f2986098c32a81a485eb12e46b340c99f3a098202cc059019105de71a80f701fa3c446638eb680b306f43818059037e026c1a18981073e06e43c983f5269e31443129509022a07442f5822b06320bd40bb8368868710dc0df42dd837200a41b541bd837a1ef4151c029086d06f60dc81bd01961eda0f4c1b505b906be037916482db03ec07f83431db50536ac08158824f0eac01783f30f3e40742f189e2819706bc3d987b1019609b415181270dba21da093c7b30f620532065c1af01ce1ecc3d8883f013606bc1ce826d07ea0a8c06581e9103a0af401781af0a1a207415e83f5024e035c0b640cba33e032c549439d8f661ec40d780e9107e27a404c8c8085ef193465742b789da073426194010a3617f4351855684731a44392871f047215ba158d0a71dea12a485d429d9cba11bc830428d88de118471e820f1c95062622e8ccd15e1060e920868a82fb11bc22a84611ce50496092846f08da31a2092c43518c9024625f82c7097a4f6424c809110fd02be0b28eb28097037496b4029813613ec025817d107e1edc1d685e1015e00a49d481d307ea00ba057c17d09f6060c04d84fb02fa20fc3db80af035e012c1fa8525045e0fcc0924183907e09b415889ed01d217120bec4fb035e0a7448a40af89f606bc48a86af015e1ec40be82b70e3902be0c4883f0052026c27d81af122a012c0c180ab127a02041f982b7015d060e3db83ad107e00a450b8249018e12d452e842d0ad60bdc15b839d03061fac3f194810939062604d84fb035e245415b829d107e0f3c14683db0312285c1eb8dee83130b0c0c443db8542097450b428d907e13ec0d782b7013623ac04082c307e602be1fa80ae824b0adc4a082c3010202be98a8e548097012c1ed87bc809706bc48a809b05ee)) (q (ReplayFast.packedGroup 6 0x238435783cd21da05220b2d3fd22621902081c13901aa199c26a8f02819f0b6437e82d6812736740db407f85e20d92029c27315e1008e25384d8803b105425e4019819e2032009c33b08c21094206923d06860dac82181c300a6006410a807f120e381c8358f5900262cccae982eb1f163be42208e9310924b2c8b886591f923d5c13a801d065a040c049841c803348f48218c6d06de494c6788fc9003a006440487ff08220ad42a182a302ca4a7c7ac8f8b1df2405c69380230c5a183c0eb916305e227aa208c36f24a63f2422c851f02ca3e2a1b7c46f21750dae1a1833b08c2109463686732b7645ac19180052aba0dac25692810e5603ba1a1c461081a42b497d8fc3068605947c3434388c242b48b595bb0676103425e836f05461cda19dc461084a1034636833b215a19cc19180f51e910cee41882b508b60d0c003800522c6104430784210a2e0cea212cdeb1b82191c32d440d88c239e474486470ce6109c2068424884f19cc3238c6f18da56ec8b58323000a388c213836b095a03c470a4461810639e4230846d1d01118623082a3103e11841518f591c8618d42a68e330a9600742a182b518de1a14636929f1c2a48f40168e51120e006440487ff03ae0bc43c08e9124c2124a230c4590a3a3a44678888488b7118c3e3445988861104307871488ab11b42378e8e88a70f44566444d86ca22341b1443789da55fa211caad177a552c5a5438f88da11bc557435788aa26c218cc82906310c1e3e19344824b0c1c09285370a723f12092c9511f7d0266092809922d504962118831005613b415a8201024a17041ab84251c0a00141c74423a326108418784230c1e10341ad4435856a08046a244318aea24220bec17d086239d42268e7a8863116423290a0885f3b8c3c28eec84eb410c7ab8275218910a600f84470a6910763e2880903f5100e15a85b70d4e1a1c2b0418984ca0622158cadb0156267a146c2b12021082e105828d1c7d0e3e100838f024a001c61043f789ae30220bfc10702fe44221f3c64b22790f6e1ed84650d550f6e731846f20ed0f6655d812c87af2cbc9df40a788aa029a1e7c67d2a6e1722014c8db00510246048802885670acc01443c589e200a21d6ca5300510eae2178028874b1d7c014439fab9200a21cec87f00510e3e2b3802887034e44014436b8ece00a2154c2a900510da63aa802886c30d84014435f8a6600a21aac3f700510d269c2802886871684014433b905a00a20f5c1eb0051087e10f802886671fcc01443298b5600a218cc8c700510c363f6802885f728cc01442ef8eca00a2175d0db00510b76ae0802885ab209401442b58bee00a2151c5850051098e2c5802884bb162401442018bae00a20ffc7af0051076e2fc802883a71ed401441b38f6600a20d8c1b3005105ae30380288277180c01441278bba00a2084c5db0051041e2ec8028814f118483a4097a5de4a7414c40718ce6140a026c0290bb219bc1004045916200a2006c107067600fc04b4009805217740bc81b1045e0ed40da800d0012011440c80712b824d3c1e282fb009a0f44174838f0b720ccc0148cf718b605ac3048da0809b00a4949835d02ba183c02683e7084a162c21440718052002400681b503620d941348071258e06fa038c029076a08bc038804502f200341a58269036a0d940d880092416242494e869e80e300a40da81b1076a05e41c3838125560422022c029008a27ac0da800d03fa0d7403a8011001206c40df80a70b1612da022c029001a019c03881b503fa0d741da81b12b8218240134009805200340da83b50362177400495c1269e0f1498f8045024e07f4038835d004e16242d084b6824f00a40228d2f2526183c33a8586808b4b1c03a8d2e801300a40068009000a01d403889eb1432161443f40098052002400681b5076a06c40bc82fb03a60b2c13e8029024e042417782eb1a8e07fc463813b008a18f43dc41d3876a08bc0e9812f0d950426117861502120e3a093c22f0cfe4a4c1e8834b068e1854084c08b04b9002600681b5076a05e4004801109ea04240948107024e4a4c0ed86ed011631cc12eca910f71049e01485f70cfe1a042b4412385962902035c0290bee45440914027a5561232006c029001a06d41af826900d60ed411781b1004e0b2c093922703a60974000951884bb00a40d8800d02ba489c165862500d6325c8a8810723b628642ff825c824f0ed424681272556505a013c1b5004e1ee212fc0290bee17740bc887f035e170212ec029036217740bc80770532057420185f70b81048e50c856280d709a401481b500d600341da81b10bba0d7440c8069037d01ae014800d00d60ed42ee85f7024600e450c856103d301a440c41e7a2ca0a62091c0290bee003403581b5076a08bc0d895c1198e079c1658257257609740348d3910fe15946818285291e0d740f48b7b156e3c5c7b284b10992048c60741e986ba1b6a0f3c029076a57040d885dd198e4d3c2fb800d00d608bc0bc8299052a100c1bd838118e617040348d2880d700a40d8946e804f00a400681b10622009c03580290bee2e54047946f010e162403484d31a722cbc3a6845080d700a45ca81b506be06c404380690c1206fa013c2690052009c00681b506be0c440d8806b037f24240ae87790d3d01ae01487af0bba01ac6e3948f04c5) (q (ReplayFast.packedGroup 6 0x12415a843b1a9101260eb8cd903b2094400981a900924d141848b33082e1054046808b048a00b4977824d269e024a126c1d3152603a2122c0b7269e10f407986e507ca024e049836283b3075c66c8013082a086421c843d03b10866083801f0d9257520ecc1d7002606a4024841708ea01448a280f3166633649a7934505fa105c08381d9058e4c3400d83f3022606dc0d181a10c6e03ba0ecccd916664d1417e84170826022c39384ab123e094c36a81d9002e1014105c13b02fd07669a7801b03b20f2c04941d9820e0764087815d03b617020ecd34f07ca06dc57084af12c9075e00981a903ae10f41348f19078d075e00981a901ea007c32784bd04d2171a07ac10701e906a6083867308ee192400f80f58932434466482d480932a0413480490116004c08383c7011a105420b934519b2342487190071b6e0b1c9869383182e007c21e81f90dd603d40d482d681eb0b2c0728510809309a4024407f84b2095c25e404995020f1c04683f8805b007c51c81e4802709a40168013011e0f1a016c6730d2e1924009928b200a48f4134820a80274a4415780130cf20a740168049020e12fc992807325961c8c13484028093014491e9543264a01cc002801125960ad41f793490e460b6448e8400805b19547ac90071195004e1578051020e086401580130caa01249a281e51eb2401c12691b304d2232c25f867d07ea00b442483f5036e36741b18510805b075c47a81b6802748f402882192a860fc41348051247a00aca9f846d08de3a2c15d8051080e004c91e953f08de11b4720954319ea0ad4016807f0aa219f494f832301e901fea9f82b508aa48ec2b182c711421e0c715402d856a18ec237846d00a2154c94f8e13048a00b435e88870f9e01fc0ec421984d2014491e87272a861abc07592a12a7e086442480f4843311bc028846d18d60bac95084ab020e155c68886dd04310bae2a38e92843311bc2368c6b020e086402e82b517d20e3a157c051247a24c491e805121c601247ac8d89166609a417582af057745c4749821912110a76326866281c3038414e42af9c9a0384830425b94022fe438b89f083c7078c40542218bfa1054015421d843a38ec01782211fed087612d8e69043a395212dc21b297907ce27b81f30d6e56d441990d31426513402f420d8b060aba0f9c1d3175507ae2a6815c82fb122c0be41b992ca03f4057412389a2017a086c9650ae65462070c46d08e2396a058c1070bfa451400f80110932524a053c40502fd0226309916680bf074c5d9805f03a607fc04484f702f6307c4db94c90baa2db442f8af9014e2ff44f38469077e32e43578b8f02460a3a053c1ff04d2074c02f808909ee26dc60f85d510be2be4a648b6d1152304c0588627106a116c1f0408992122ecc60f846b1439017e13481ff03a6022405380e100be06dc0bc8583010605640868399183d05661e18a1c821b00ac1ee894b106e04543f1909f06a9017e02f808881c3022402f826909ee05ac05384ed011207fc0708c1f193e26dc5c7830128bd029e0ff80a709ee307c60988a9136d029e0ff8c1f0112304c4ab8a1c8113074c5d9405f83fe307c09d826903a60e6402f8a1d0786096c87e8835182643642768329136e02242ca85d10fce0aec5fe813f171e24e491d87710ee6062c727408990ce516c0f58b6c80bf13dc4db88a918260ca441a800b07c1011e7d9908720fe422c02f870b0e91000e0018047091a0f6c1ab846f0d6a19cc9474047800612341ed846f08da011caae8e688007000c0288431073a16dc2d3803d086a4dec1878575014e02240dc84bf02ce1cdc7bd84571efd029e2d284351211000e0868003089e029c0b38411200a3ec2053c10d0006029c03492c9200a3dfa086cfaf02ce3de49648069014d040e15a825d020611fc2af856503620432081c25d056a040c2af856509ea06c45cb84dc82070da412e82b50206158c0da848d0b2610da081c1b1087611dc081820122a24fc2081c1b1087600940e9820d0ce611dc0d98465036a4544913815922a6005c1f580c11a3607cc32e8cf9037a52e408143eb87d612f2232c1b1036a347c077419b88ca066c05589ac88cb066c577446389e610a2230ca8f05364fbc1ba80c505b9116e65a8bb2861f0c3c21ac2a3086902661e3809906b5042608481b31b8e0b6222cc26509ca014a220c4c91e7903560a480d50afe222a21fc25d25390bfe17f8138883b03c47a6841d1e1d109e30c82131daa3b4c29c8eac81ef03bc213847901fa03dc2f7442781de11e42f480f10b2110960ed81b68843073421440af956202ba20ec05f0a7210244408f508823421c0b38fb4815f1ae40578e10843311bc22a846d0a7638c207ac0f50431103615a863081eb03c407a874287ef228c87e43cd856a137428a91f3248e10ec26943a98bfa05fa1bbc65103fe44f21b7d4fb235d0dae3bc86770eea1cec1a7422587aa08bc1659143283a0894a3a8c9083d71d040f5432d865a307426f832d17f90d0e0c08197067706cc0db432d899e0fda13ac1db03590986275811f030a173c285421586ee2e4c0a08a2483af126424d801f087e006a0a4cb3b0f1d01ee07381d707520f3403d82c9045e36540a48d372985052611782c9079a052469b8d3c83af0ea407382c9045e3dcc1308d2107520b2411782610116) (ReplayFast.packedGroup 6 0x484119831f04ce035c78b40cf8e4e1ca4222927705b2033cac1800881e3132c07982d4806f00e420b803719aa1e445ca934f03c212f2064c08f07ea097415a80c9112a06841538cd50e52190c02440c987aa0e940d69319082e03d466a40b1809a023c00680c903b60f5407881b1074a06b498c8417016203d625e83ed1a6e224406740f1809a023c7ce8895082e0a9c07883ed044503c60478895082e003405840c984d2013406484cb01e203cc1f681d9097903ce395840105b103c61fa804c819301343d2875b0166023c006848919aa4c7c07882c9019103c6006804d01661e943ad808f0912335498f80f1082a041c48482d90e9608bc9a29007036e0c5414284a10af2011a078c2cb019333643a58908816701343d2808f001a09a41f780b305b21cac0ff8723091233541b183650826105466c931f112a021c98c83d122221d7414f82372a760c4c6d3890901a213dc955800d00be1c0c25080b5884e1074109857911c640e2059c04d04d20fbc047800d059602cc0ed83d5019203c40d683a5263215cc05a40f1811e22547ce81a119aa087c0e340c987aa0b2c1f787a5011e032444a8f9d049e09fc66a821f25821132064c3d503b60b2c1f7808f035a0e942079319067e02d610f8cd5082e032406740b3809a0fbc88280b3011e06dc004934f017e2a1c10f821902620d8a059c04d0f4a1d6c13483ef001a02cc142935d0a0a1132059c3ef12120b2c11e808f094228e405984cb00fe0d8c1b280d107a20bc40b280cf26260492059c3ef011e122466a8415263e007c067868307a21de2026c04d007a0034047931f010e225424184150532019422380f1121202d4059811081e30a6420a8447001a159456683d1222902d614c8909016a02ce2299456809b023c006804d016309a4244404d899602c402680c901660a640ea867507a2185a059cf9d097a0b542db8499003e19c404784870d1e01141378909231e06cc059404d8c8612f47ce92bb00ce0a640478691009902ce1168110816302c411780b30c863c6c57684a32a4102ce05880c91472255405940c9888e0132059c22f223e0a641b880c8816300ec32480f5003e19bc33a88950531024e257811080934b042b2401385320f4414b8383046a440c488400d802603c420a800d012602c402481070166007c10c8499097e1a94028841308ea091c16c821d020e12fc35780eb082a17f407992c70672148c18581b881e7014412240b3802603c4028800d012602c402486812a86084400980f1001a024c058805100921a04aa180b9087a105c07984390cfa19e4085824d0276104c55e87a701661012126c107261a093400d82452a8602e41328a5505ae06dc17c942f06b9093612283b51bfd042e04987b881e3004c00680930162012425e80f10d0210f4134810b12be088e1fa81d9a756059e36e87b8821f10440b384b11f463e4c6a18eb082170f1c1f984bd0f721eac3d392c5089503c6009800d05aa12f404980b100921b14364869d01e24eac686895e81e34a7496382d504ba23c41e3849b0f7206c486b920901e23d12058c67308ee0faa049c00d0026024c23b83ec812700340098093082a03e421c8681016103e6083801f09321e8a058c01303a6024c02880492a860d941b18cf50826105400681ff0eba105c08380f927064c34058867d087a18740db83d30a02113207cc01303a6024c02880492a860d8c1b282e3017233d42098415001a07fc3ae84170956073433e843d01f2005c2028abd03b6379c226891106fa039c05040f9aa860d9405c8cf5003618740598425157902ce1b1810f021638dc22540938026074c0068049097a1b3433181cd2ace02cc21e84390cfa12f436886d505aa126c02f810708fa1ca44af836306ca0b8c0fc92c508a206dc9b083d32a6e1134101918f034e2aec18e84c901e23b72006c76d0026088c0ec80f90126012412682d104d20f1c2098415095a12d4223842119ba19f4340843d03fe550c05c875d06c60d941e8844d001a112ca9d83b128fe0a7a126c2690446076407c809300260f1c20a84b50e5a111c64483d88447004c024809301f2076411182d9049a097494e8930849b004c07c80490126076411183c7095a105435d82d9043a041c122835f253a01d43408c89147a148c0458327123a47cc9c681b6848b0b640108a00844711e423e93d283b31db40ec421187de24c20ecc0f90092091a07cc013200a19cc23b80f9021a190c1a481b107e60fd40d784dc821b041c08640f9802611dc33980930092041c07c810d803e4344360869481f311ec23b90050c8a190c34882b3069203e416c81bd021a4fa40d4d58d03160644225410d88f619143218691056611dc1a480f9200a0b640de849b087604341b1801b16c21ee40c582230271043601f80bb045a0b640de8965036e05541b140f98936401494e8075258e23c407c803f045a0b6408640f980362d8417487b903160b7c09c40938092004c083809301f219cc364834921a216fc2de801f0d220eb40d4807519124d2c1c987b8835340140d481d787e60fd40de41a9875a1a443dc40f98eda024c05940b9817203e44d282111ac5024e0838013017a02dc0288475082a11dc256808b00924a74a9f85791211022e15a93bf087617f46a440498026041c04581d7082e33640ec84ad016e)))) (q (q (ReplayFast.packedGroup 6 0x28c16e811529022a8200cc79502f20ee4196857f183a00643578bcb0e820b04550401982b2287415c83e1106e1f8c41a8821102a20cc413857f129a0e549cf824b168608ac1b688ed16da355c5c781410c560cc4197896302e205bc069876b03ee01f408c8018814f288c3508c128137098c1bf408d820e4c3425f82310a921dcc9ec408987a245148a382cd0706244203fc9c9130a264c15589bc80db37f466c817c80b70de46ad4055a53a0d7c2b1404d80be067c22090828093017c5d7403f807e568c06040478aae451a018cc2d05f6302a016c6750bfa0f4414d93ef28ea188c1c184f30ee20d4c118829b07120dd41c1872503a605ac04f84bd017606da00ec21d0e3e017c00e8ff31cca086c825401d837a026c2628ffb043639b2009c00d002609a41ad93f90039004e5008013036e3144010401d820e0d7c94e92c7195215da009c00d0112184c009802d003a00c4046841719b24d14078800d05ce0ebc30d80492942011c03684dc80930d8c6c49307164e16ec3564031834a10fc216401d805a004c0068089043a0d941b18341003a00c43dc81fd23521e5c310861b0ea216a40c183b329d64a7409e8a9f003500c600e800d011208743cb86210c36082400787b9047616a41d981bb0671007600e800c805b004c006808905ae0b6413e8279005a01341d78d0f01d6167c0b186e303fa0d8a016c613020e01fc803872704aa4d1425f85bf1a1d004e00680890f2e188430d801305ae0b64016807f0e4e4d142d487b8805b08bc67a9543036e0ed46e2401384d2003404490e306c6184c1ad842d005a04b466c80131c9a096c3b8833d0af2170c5668422805b003404490e306ca0076310861b0f721b742d44013801a184c216841701120d6c87183630c3604b466c8e4d24da096c2bc801325de451421180731589004e08382b50aed0036006801d04d2012401680d5040e05f41ad8647082e357434a89010062016c6608055042e0d8c0798cd91c7e029c00980e7117615fc0a440a786c6076c1e9844d0a02052c0aa80a681e70d8c08394ed01e20f4c6ce895b089903c6073840101dd035600e8269001a0d6c016869880ab0d9469081bc805b0034134801d02fa0d6c01680610ce21c9402a80cf85de0114aba82c680ab09a4016800d003a017c4848055019e15d473d40cf805a020a030c35b251e05f2016c01d04d200341ad868f02fa191c07c84ad0842105c103804903fe1c7c395953d005a01841b281bd2b62137203dc363037d018600f81cd020e1c7c09d84f9005a2274a9d818b2afd01260d881d30092033c00e8269001a05f420b806102fa191c960807b07e602c203dc17d0c8e24040ae870505ca075a024c0cf003a09a4006817d082e0184323804903620fcc1fa92c11aba24040de8cd900f6467c6628102819f01840e9869880c30074006827080b700c41b18365190a0b5c16c822f07a20b8c30a87b8809b00240db4047834a23bc10e4031810200c4192801d001a39940238e6d009a131472a870f057e2eba023ce65008e016c75f84dc80b7438c9ac81bc808f0b5c143828104da011c70e8e49098e19b427081fa80630074006803104d23572018c01d001a00c40408e64806300c400e8081009b0b6416b84a11cda1314332804709ce214441784670e0e059c735404780c2016c724827f1c3900c60009489003b09a4026801d10ca076c01881ad07a647dc1b8837b03621e9404784f7001a011c02f81ff01920d8c244841323be50549a2895f1e2e1c8c26484b0808f00740ed808f009a219401881ad07a60dc43d281b109ee003416b84af008e122420991df01270d8c55a4047808e19143218bcb0f71011e02492c1012500c6047801d009a219498c841723ea12f454380651e32068c0d8800d04d2122405980f5095e1ee494b87ab0896359a00ec269008e24243d2875b009a2194006801d0a0a3394018401d803a011c006804d10ca017c48485790811032626580b2803b011c047804d001a0074134848919aa104c06487a5263e1d6c20280cf036e03a409d890907ea0fcc2a281e3195a2af2067c179036a0b5c25780e90a8a04ec55e961f1b0d032602387a50eb601344f7801d011e00341348cd5263e21942448413080e033c06482d707de06cc02e80310e960c1c3bc40cf895e0ab45a58b4501fa15e40da82611321032679b8f071e6a14e4484401d811e0134023801d090e1f2c960800d01920fcc049c2d701262422064c047003a121c3e592c1001a02c634f8908803b121c02680470c1e190c324801d2b8a3e7495d80d100ca24243ba800d0af2299434f820f07e603cc3584047801a011c26580b1011e02cc0648643003a333c8fa839c8193012496091f5257e0b52059c68f0d220432058d221008f011c12e808e808f013400684a1011e122466a80b108260fcc0e981b507ea03a439f886526320cac02389ef096502c6026800d19aa02cc05882d705a24c6436a82c7073902c6059800d19aa06dc98c839d058e02c436a88d30f7102c60068cd5263e013443284890826336405840b3801a12242098cd5009a3e7495581b7263e4d3c66c82d101632aec06a831c809b0034083804d011e02cc05882b504ba0fd406481b702f2441401b931f010e4c6469c8565073a16dc2dc80f10912033c25f95d3255602fc16c805f03fe) (q (ReplayFast.packedGroup 6 0x4abc17b931f010e4c64307839d09a616e41e8802d0e5a1bbc547829f0542455411580f1022a00dc61183e11446374c41b403797562f244578ade805b00a427b9105000a017c391808500420134009c4cf021629ba002c4f700520014009802d011e4414040825d0192018401b8489263e10545064061811e014403484392576073425e402d8052001400982b509ee049c0bc806104ba00b49df835b078e088420a82e10116170494f81af01dd00b600984f700c2097415a8029000a049c0bc868f0d221c9438f85fd01161704016817d082e01c2045c5b708c501c600982b509ee05e40bf929f0ac2440c046801080c309a40148625000a004c04587250e3e01c4030817d0ce2033a045c02101c100b612e82b5005206bc23b8299258e23c401640818026001427b812700521e94882808100a201a44978819097a0dc41ba84c08103023c12e8797056a13cc0bf84f70ac200dc118946e802700a4312800503fe13dc484809d001a186c009871f012e02043d284cb18ea24bc1f64081813a017c01080810065004e014862509ee07fc0028909013a003430980a50116004c1348dc306b502969da8ba703c9027607a89dc811724240148625000a13dc3d291050eb6022c010805f13ba035c3be408b80521894002800d0c26186c6fd802109ee4414047805f04d247ec99d8479263e0136017831d098e408c109905c800b04ec134800480230d8c0264005805202749c681270e521c8c00884bd000a07e41b2804d00a21442002c011000a1ca425e872b00be022c484843b09a1022e014807500a2189466c82a109ee022c2bc953e800b00a43128729002212f466c82c70e461cac04e835b00ca158448480d1013a00141ad931f00ca0a8425084f700be1c0c05a808b80be29ec61189dc80231c8c3958127013a07fc014862502f202ec2288cd9095a022c008835b011e104c64a81a900990046045872b0176114425680290e460274093817900e601d43778011107600ac00183d106b20dca008c08b0e5602ec2288011095a00a43128cd9024e05e4209843b082a10f41108421253e46bc9dc81a90b91022e27b872b0176114425680290c4a33640938191255602749c681ff00364aec1ad80a5082610540459145228e54dc22585c8814b049c0bc883b09ea110a04ec4f7024e441439482690e560d6c0d7806f23e612fa03fc47d011d01667fa8ee300464222019ce59098a397a018c36307a61132014c0e7036200cc13481ff00b200a40918a7b1572296442383c126022aa43788a94805309a401980810052023c24a402981020164019807f108e3c9441a88390fd2436440880310af2242401494c9188a4194790887d065202940548115022e1d043c382270452070c0e882f30ffa1f040f881ef16262afc5368b0a805300c42bc890900fe3c9441a87e900b20e5c0738033108e02040ed826903fe13dc5aa8bcd185a104c01481110cf60d8ca428b9e806301fc02c8f25106a1fa4a2788370fc620e43ee8033108e02040ff9481022a027402f8b55006203646e7409d80b201fc79288370fc6520408d8117022a258c09f88350fd2513c86c883d1066039c0198847010209a427b817b188a3c8443e8ca5014602943a087450d5e017c04e8c01020e003425e82c7261a03540d583af05ce4e6c65b832102260d8c19e890d22fa09d40318e5a813b436443e8741194a17543c9839702ea1c0c10083290de214b44848b3909d217c40a281c50b461f3424b943480ff016408c808100b2039c13481ff006613dc02f807f01b22f245dd83e30de2556a03fcb2116361bc42678b1880b3039c13481ff006613dc09083e1106a20e441b90d90fba1f8c02c83d300fe00a448485791392327c4c280810da6520409f811504ea033408080a328c626bc17d8865092900a607381db04020f4c0bd84ed02220554a3a8029073a1dcc18c806f1a4a43c407282a9013a17f411c8419078d01fe073812109ee16cc0ff807e80b3048407384f70b6607fc03f80e709ee09a40908363024a016401983e1106e1f4c3f181db022204ac3b4812d010252241528e670e56330473492f50f0e39ba096c0e709ee2612095c0e703b6044427b951d11ea32f409f81a1041a137428882d10e56095c35d805f1112550c267897a824b24243bc87210ad9048607384f71345046645481ff1791044610084ed194d000e04783630ab2000c2388e66821b076c0bf841e82071c7c948804c81cf33940e981b7020607fc091805f021a2c8c5048a7b17920ab41e491e101021fd43fc87f721b21f743f181010146039ca058bbb0afe4b64a408e5315bd039e0e9810d14f6017c0818b23055a33940408a09079247843fc87dd0202028c006861b0c26039c36a82d101de1c946fd95c50639043602f81d3021a17d461183bd18ce2962086c1d3036e040c0ff8123146227741fb800d144609a4277841312724aac09783ed08a1040e0e9805f020629ec4ee8a590bea0ef2085c4cf13a21a84578410383a6017c63384cf1426308c5d540fd86c60574040850881eb2ae42358a7a81e746cc27e40f185ba0c341b284cc81d7010c4594093a8ea06c412e809281ab2b7c57e88471315034e063958d04ba0ad401f912509da081c0958bfb08720ea2060c4d7182501f626b89b6803307fc1dc82b907c220dc3f1857f0032) (ReplayFast.packedGroup 6 0xf540ed817b00061a443478107255a068400f83df0e7215bc00e81991f3a12b40be401d80061a4434787250e3e00a4008801705124ab400f94a3034205ec1ea83df0e721dc4484873326ea1cac0ff800100be01b41dd831f0e7e00fc00e8a4908ba0e340058539098a3eaa00bc71f0e56004401483d503b6000c3478297034224ac26987790161004e00080c70e4a1cac28a84cb08b10046134802907aa09d400891f5099601941f68f190e5600a41ea82750e3e1c9414c927108b1004601483d504ea05f400892710205004638f942b0051000e0008029011e09a40db83d5000600440be8647251e186c33a872b03be00a41348003000206dc1ea8011011e05f40d080df00262424338867500621a7a009c6470e4a10342b286710115004697d916b00de09d2001c269000206dc01483d5011e0d6c91e80110646068433e8a750005004600081b700520f54047826906b6004404c802b078e07fc13a947502a6154c0868363079e458a008ce93109209d2007c1b70003017c00084d0800b1cac2394001800a13dc093802900220004165801706c60d941d882e3001e004c12e8022801f004400b8365076200a41b183d102f20b8c4608005001d004e00b836306ca0b8c1d8802900020b2c008800509ee049c0098023a28a451c488802d1bcd004e008801706ca0ec4011802900020b2c00284f708721cac3948723078e336400992ab0d76112cacb86510901004e01480010596004400b83650762008c27b800506c6049c02f82dd236607e40c382350b7a028413f80b90025008e09381e8802f00a400082cb0022001427b812700be005c01b843b0e52008c40c816100a20ec413981f315e227d43508b568047000427b8011002e00dc391825d00520f44020802314ea483c2a8838704be1bba011c4f70022005c01b800504ba0104246818d00520004165872b078e336455586e10df2009c39482b502f209e418d8a191586158c0118da90695010627b8011002e00dc12e80010e560f1c391843908760ad401483d1024e05e42a9855d265e01041a2804307be18e432885c8808700040148179024e13dc00b8011006e0ad421d87230aa61574997804104fe1cac12e805f031a380c264917e80830f441a8829f070e45942e0403780520f4494e80372c0a0b6c37783fe806f4a7401483d114ea483c33e84a4802f004400284f700be005c03f825d0df607ac48480fd148e3ef426789fe802f004496380290002001427b8179006e010400b8f73231a09ec03791f3172e12345618043008a10e4026872b1a1e1b843bb85c8809b0ad439e946b00d5011648480fb0a11010e0c6848c808313dc0938029220a01a440c8375187500de0008011024e00a41b8828303d2005e27b801702ba009c2884017802200a400082cb000a13dc21d8511029a009a000c01109ee049c00b80370082000412e843900860dc40224043824e01040008011087209749638037002e13dc021804590320f32021c4f700520dd40d3818d0dfe036a020c029024e004401b8017000a13dc0bc83d100820ad4026855300860de40c885c1035e057c003808701dd010e021804d068a00a40088017006e01042a98045024e10e412e82b507a207fc00281791032027c3cb85fd0d220f1c20c953d0b91013602280290022005c01b804104ba049c27b87391032009c28a4045808600440148017006e010421c812704ba0ad41e8800502f211242a88347008a013404f8047031a057c2468007263d013627b812706f2206401380ee808b097415a84f7024e05e40148f7301c6459412f8291047217f4396864d08a1010e0148011002e00dc020825d07a213dc02184490aa2483c1c1838704be0a52021c0290022005c01b8041056a0f44002812702f20d4453a8709070e154c3a98ac880834a748a393a10e1100de00b8011005201cc21e80750876025c00083d106d629d200bc011000a05e4014836306ca0f441d882e31182005c007c00f00e610f421d8317093e011200bc36306ca0ec401483d1024e206400b81f9115604f40108204802f00a427b800500220d8c1b283b1002e09741e891f3006e08d409e82950b720cfc1a08054806f13dc8f98011005200141b183650762005c21c812707a205e417188c10a9e127c134813b1a5e031402086bb006e112a00bc3d1002e022201bc691235e188a00bc1272c0a335c0ad920b067e0a5400b8195045e0312016d20b26b5000648484f706c605740008d7b1f4d00460168909000a13dc014801104d201ec0be835b07a21cac38f804d0086327401b81fd00ee53b4a8680f280873dcc02180f6806f00a427b8005005a09a403d83d100220d6c395871f009a05f464e807108c212348c680eb006d01c601481c9025208d431780f2809b581466b828b24161182008c26909ee44140168127005201ec1e880110e561c7c14d8c7506ea2062008c4f7005a01ec3d2875b220a00140148cd509124c7c043800f00221bcc37a8723093e2b14022c13b024e05e456c856e802313dc3d2875b220a00140148c750022444437782cb07a22b641a78161195e00de8d98364805b097401b835b005a122201bc25d056a13dc093817900521cac34786910e4a1c7c2fe808b0b821584022828b069a079a016c4f704ba07fc15a800502f2017c0148079220a334c088803d195e))) (q (ReplayFast.packedGroup 6 0x25e000911a812b00045ce409180022f1a045c001187102260008b52810b0004615408180022eda03fc001145901ee0008a2e80ef00045bd407580022c1a039c001138d01c6000896e80db0004074406b80023022032c0011789018e00087b880c305e4147800880bf49ac0c580d280b7183c32291fa80b302f405b801b0866512a02bc01b111202541e2405584ba055ca25405384c61bc2028c7950381013e09d8800809b018c03282748097558472d404783fe060a022c1070121010e151835480830004216403b84ba0f5a01bc001291d00d612e8490806700049d54031836622d2017c263127100b60008ab68057041c868402980021a52013c00114ed008e02f8af6803f017c5a0401d80be26ca00bc2a3073d004e00082d68023017c60e400f8dba2b92003c3c32b26434c4198c99002a2c1a002cdbb1d99000e4848779000606cc0da8147028625b450288a92992288c4f991a9000a074c10a40058d6627fc00689cc80070fd43bc815d1f5a03fc0bb400183a600040db81db02f60014001802904d2003c16580071d8a1b540cc862715da1bd452080c3016e11442808415253e022c00e40078052003c11782cb02d609a41ea81ff000a000c000800706b60f1c166916108760044112805706ca1fbc0098302802300a411782cb07aa076c0bd871b09861b0c14d92df06de2352003c029045e0b2c1ea81db02f600040f68b3500463c6404382cd22c2099402d8007279e542c261400f84d200a41ea81db03fe00140018001001e242400b80c7003e0d8c008810500764cec40d857900b1007e00b805f001e24242f8816b04d200a41ea8003003a04fc0d081510296008c2158449253a4e848a2804b003e186c17c84e9080a106c6da80790af214fc0b8401d80520f540134017801e09a401483d503fe005c00e802784ea037c011929d228e29d200ec269000a000c01481a102a2008c94e801c80470014001931d06b500760a883d508924e848a2829900960be439486bb28464fe200bc02906c6030c00b81a1081e144200bc0290006030c3bc836312120f54002870304ea1a7c97786590c36003452390971dda35e483e8413079d003e134802907aa076c0ff80050006000400787a5049204446d3801706c60074435802304ea24741358cd5054e10e438d872925be257c67c80ec804709a400280030052068498c8cd5007a4b1c25e871b0e520a6200ec003002e0d8c000800f049205ac1348005005200740d0815326323c6466a803d258e154c00f871b0e46116200fc3d503b605ec14f86ef06ea0e2c04f401d86c600043d281db0222369c124802907aa001413a891d04d600f401d801f00a609cc22c85e7050e27dc7b2810f2a65005e00780010f4a076c13481111b4e09240b5817b03fe0014001802928ea055406f88951e32335401e8439003a005c495801f00461ba401a827f05221cb2011c005000200a446a8657063e17f421483bb27b203b4139834b132a3d9200fc72900162ad200ec895007a12ec153806127b20f9c46a4017801e00a4a3a80df1e3222540aa80010f4a076c13481111b4e09240ff8017003a002c35f8ab2803b00f400087a51b4e09242bf8189247e002c2834017801e51d444a803d0052037c78c80cd02aa00040ed82690222092403c81ff000a017c150827f0e5200c43b48023002e15fc666828d1d863b5410989f6802f04043ee883907c2013a007c16b04d200a41ea817b03fe00140018001277e0d6c1e3843b001e031c008947502aa037400983650c3e005c01887690aa2007413d801f0047066c1d190730d7d007e05782ff187e320c0b48ca2803b00141e3837700220b8c00080c706b600a41ea81db02f6166c0238379017214c42f681f518c215fc51f4017800600141ad843b078e0554014947501ba0d9430f800104fe0d0447a91df00422592009d47501ba05541e3835b02f61b8437c88d50b5a0c1413f82910e5a0adc9d340118002031c00283c719b20d6c1b192c72a8617b47728ac3089210ba007c00504d20f1c66c800306b610ec9df816b03b605ec0ff800100521054110841708260b84045817f253e10cc00d808d012203e41768c8f06c64b1c08a81392a864e3c1c885150542003c41a83e112f2064c53c9305146d003e3f490d9001e260c85c897e801f0e844794005800600a434786910bfa004423d847708fe00140378385224e0ad40ff872b0e3e1c94045800f07aa004c96392df223e0e0c1ba816b013e030c1d5401380520f440088005070a000c348868f0e4a022c39582b500de449c23f847708f617f40aa816b0ac617043b880b30b3623c4246801f07361162002c003002211fc23d8029001e0f5413a8a4328ea4b1c0024011800206dc00186910d1e17f4000805f005205ec008872b0e3e1c94009836306ca0a3c134806d002e007444a82a7099e2bc4011838c803b000c395871f00260d94014817b0d221a3c2fe8363051e09a40008011002e0072011c4c50046009c77d82411d91009e121823f2035008e306802e803b017c0058033034205b200bcf9d28fe05f2009c2690e4a1cac014801101be000400e8023002e3c6400940178002004401480df003a008c00b87250e5605ec0be888f0027099400940239f3a539c075817c803f3e74919848c803b00a400880170512528c392871f0e56) (q (ReplayFast.packedGroup 6 0x1a41ce80a909e619dc009800d12d222a44ed401380020024511857f000a06cc0da800b014a0fd427f40118f4a0044002400f811e001400a825d0f4a02d40078011807206d409b400f802a023c12e80b500260044002800f227a194c0ce827680230054047825d000a02d40084015802600540078ad0802b001400987790e660024b0e87cb0f85004e00480130f96005400280090026000c61e8010802b001400480130006005461e808f04c60f2c1f981b306a653d420c805a802b00243e54013811e097405a8009000a004c065833a802700040098009144615fc047825d000a00542b2809908fe1cd43ae81b507ea025c32584ff00150056004946e8027023c0028055001e1ba4a9b8c3d150a053c00981b51b4e00945c4819c80270fd4002401183661ba2007c1b30009000e00180011afa289a005c001001201c4454807e801306c4002c007000a01f40394007800213dc03d84d714390016003801d0032018c0098005001624242bc800900f2005441b87e302e604540608263082600bc0e7852e800b001c26f8bab001e00440c080c70026002c484857900c61e5400382c50032137c60082631dc6001476d400f800e003c00d801909be300200dc00f001201e400589090af22eec08f8bab05262c42007c01b000e137c007401b800e137c5d5400f801201e400589090af2001c00a88370fc605cc6eb811d027e051c03183b700120fec5b48b8702f61d649c083d305c601341018a98801302bc003801d002a20d440a883310c600640058909058a0fec00480130af2018c0c0809b00420354055800f10be2dc42ca85970a822e44028822b29761abc00d859c8043026c00c8579220e006e3a082c115510026009800b121215e403180af0036098c1038673070a0024167401b800e006c00ec00709ae2eca00dc0c100330b14423400b801602ba008c0ad01562bc2005c0110066018c009800b0036060412e801100320074010873f112a2ad420b82a706c600d4023401d8032018c009800b0036060419d8011009e2aec39f80928033018c00581810676054c0d081552576006200dc25d016900661b182f48017004c03181810676097400880070016135c00e80190342006c1674019800e135c0118181003200fc4b24023858a0af456a4019800e135c0b6804b0afe006457980ab1c1900760088032803715fc6094019858a0af456b400b80be002a009c4e3000d004600384e300c61b7488383b70f2a001c0c0825d067632140088019002612f4667802b069202dc05e843327b20e7401a8733087616a43bb813300ad004e642825d082e121400e80b7013a10cc27a80a100da004c2a24019876e004419d825d0dba441c3ca8019082e007404e957f0035007602283c50865006e20a841704ba02dc04e843309ea13cc01d848d00b207743bb40198676097436e91070f2a12f4015817d1b6a0f1c05b80bd087602e42d483ad003604e464787628023097400e400780460044003808111520192008c0070022008c04085cf00321f843f48b111ab201ac03b91070ea2009a00cc023000e020408f857f0031008e0038085108e0afc0164011800e00440428021108d00460038181010202c42bf811f030a1fac3f18018800f001c031400f81560ae44254007805201dc0088091000e003c03585d310be133c011400f8016028c010884a8017104c13185ca800f00a40c081b7000e0f4c0088263001601ac20986dd1956003c667849b0702140409a82750dda53e2005c181036e00a403b80910ba6002ca814029800e06040db80110122018c028802900d6174c4ae885f011208bc03a40298eb216743528263082622fc434818f0b620b4a003c095012200a4003806a80530044048839708260254a308835106e1fa43f187d3005224241fe806280534f5c47d81150e820cca008c4d10021009e0068026803352040134001832e00640c08001036d007e28a91f309b9000600f84d10001007e00f8001099e01ac00f80190062014c454808480330064039801f89ae000200cc1b50002135c057801f0002035c2fa80910032136c1888c62803f000426b80910d4201d200ec41314ba02d402040198002022c04886d7289900260598028800303340da80010f36018a000c0c9003206cc000800912122ecc162840a8003000400489090be6065c00f40018022000405d8009121217cc3ca89b717660184162858f171d0006004890900022b52004c8d9003a2be43ca8061001224140088bb3171e304c00a81410afe20dc3f18366803f012404f8629003d007646c801115f2065c5d98ce508b618ac5c78269015e326c05f84e30dba105420b808c8033031406480cf014e02ec00c84e30039006606780a70106160c3ca819702f203441ca88cd106e072c3f1811502e204fc021801881a3033c05384e30091033e48488e71765029e0538bb2819b02ec4db40a7819a065c19d81970033006405340cd832e02bc209926b06c24aac25e40c980c6031605d81b3036a26d2061c3f30b9102ee1a180bb183e00443598bfc8177173400881b309c6307c4548c1f00a6304a05cc553041610ca003c3bf13cd00060008006800b000400240b582760442059c001021102c600082b0815f000419640a98276134a052c0011a09028609d891c813f00044f7409d82764a7a04cc13b0ac5) (ReplayFast.packedGroup 4 0x283f30006000400283f504d2123429384dd03620cd2001c007000652d40064003800a0fd41f980090002002c001800d09ba325c0378016801b00141fa83f300120032005c00507ea0fcc00481b30022002c2bc805d001a055c21d8016801700141f483f507e609a4007800900020b3ca4e91f30016012a008c00507d20fd41f98269001e0024000858301060b3c025949d23e5003e0048005036a0fcc1fa852b001b000400f400b80020b3c8f980fb01fe3b6a000c005001e023c00487a50002098c05a87cb0016003401c81b502690036004808f0002098c05a87cb001e242400281b50666104c20d81ed112a0fd407b400b800600543e180672a9d00063d28005001e023c00480110002002c22f80030ab609742b2847f0185002e00882690025000600080091446001400781b3002206d4005800d0032488400d8267003a1a241619095262241ba00ec0010012277200dc011001a003c002845f0ef1006600780050012004c00ac45f0005004e0008005036a0024511857f001e06cc009400d8002001400881b50012288c2bf800f0366023c12e800d0027099c19b8f88801b1e9400480050022003c22f855b074e023c006803d04060b9c01a8776801b000401b8009000a06cc3d2855b011e09740da8a23010e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37672 : (runProg 6 (evenMask 217) (s37672,get4 s37672 0) p37672).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1.H3 := by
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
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
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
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
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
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
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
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
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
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
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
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
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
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
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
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
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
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
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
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
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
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
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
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
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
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
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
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
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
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
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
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
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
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
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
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
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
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
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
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
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3910 := (m.poolC true [19] [16, 32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [35, 62] [16] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4589 := (m.poolC true [37, 38] [16] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4625 := (m.poolC true [38, 42] [16] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4645 := (m.poolC true [38, 62] [16] 0 0 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [12, 60] 0 1 (by decide))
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
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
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
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6057 := (m.poolC false [5, 27] [12] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 27] [60] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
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
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6125 := (m.poolC false [6, 27] [12] 0 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6127 := (m.poolC false [6, 27] [60] 0 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6249 := (m.poolC false [10, 27] [12] 0 0 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6251 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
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
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 27] [12] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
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
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h8 h12 h28 h40 h60 h63 h64 h72 h76 h80 h84 h103 h124 h127 h128
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u104 := (R u40 Z2030 40)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s37672 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3491,Z7522,(R u1 Z3 1)⟩,⟨Z981,Z5253,Z981,Z981⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5801 u63 63) u127 127),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u80 Z2468 80),Z6692,(R u80 Z2468 80),(R u80 Z2468 80)⟩⟩,⟨⟨(R u12 (R u8 Z158 8) 12),Z3793,(R Z7699 u28 28),(R u12 (R u8 Z158 8) 12)⟩,⟨Z1181,(R Z5375 u84 84),Z1181,Z1181⟩,⟨Z1858,Z6036,Z1858,Z1858⟩,⟨(R u113 Z2617 113),Z6864,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R (R u8 Z374 8) u16 16),(R Z4340 u103 103),(R (R u8 Z374 8) u16 16),(R (R u8 Z374 8) u16 16)⟩,⟨Z1337,Z5499,Z1337,Z1337⟩,⟨Z2151,Z6216,Z2151,Z2151⟩,⟨(R (R Z2839 u103 103) u127 127),(R Z7042 u28 28),(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨Z671,(R Z5083 u84 84),Z671,Z671⟩,⟨(R u93 Z1492 93),(R (R Z5671 u63 63) u127 127),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u60 (R u12 Z2261 12) 60),Z6466,(R u60 (R u12 Z2261 12) 60),(R u60 (R u12 Z2261 12) 60)⟩,⟨(R u60 Z3054 60),(R Z7243 u28 28),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩⟩,⟨⟨⟨Z35,Z3564,(R Z7567 u28 28),Z35⟩,⟨Z1008,Z5296,Z1008,Z1008⟩,⟨Z1759,Z5838,Z1759,Z1759⟩,⟨(R u113 Z2515 113),Z6742,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z244,Z3873,Z7734,Z244⟩,⟨Z1201,(R (R (R (R Z5396 u63 63) u84 84) u103 103) u127 127),Z1201,Z1201⟩,⟨Z1924,Z6074,Z1924,Z1924⟩,⟨(R u113 Z2708 113),Z6901,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u12 Z474 12),(R (R Z4550 u63 63) u127 127),(R u12 Z474 12),(R u12 Z474 12)⟩,⟨Z1358,Z5540,Z1358,Z1358⟩,⟨Z2178,Z6278,Z2178,Z2178⟩,⟨Z2873,Z7090,Z2873,Z2873⟩⟩,⟨⟨(R u80 Z755 80),Z5146,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u29 Z1508 29),Z5712,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 Z2305 45),(R Z6508 u28 28),(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨(R Z3181 u64 64),Z7318,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3632,Z7616,(R u65 Z67 65)⟩,⟨Z1108,(R Z5321 u84 84),Z1108,Z1108⟩,⟨(R Z1812 u103 103),Z5958,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u49 Z2532 49),Z6800,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R Z294 u72 72),Z4170,Z7823,(R Z294 u72 72)⟩,⟨Z1219,Z5425,Z1219,Z1219⟩,⟨Z1975,Z6120,Z1975,Z1975⟩,⟨Z2763,Z6950,Z2763,Z2763⟩⟩,⟨⟨(R u12 Z518 12),(R Z4623 u103 103),(R u12 Z518 12),(R u12 Z518 12)⟩,⟨Z1395,(R Z5562 u103 103),Z1395,Z1395⟩,⟨Z2212,Z6380,Z2212,Z2212⟩,⟨Z2946,(R Z7122 u28 28),Z2946,Z2946⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5183,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1555 29),Z5743,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2328 109),Z6552,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3317,Z7355,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3715,Z7667,(R u1 Z104 1)⟩,⟨Z1142,(R Z5345 u84 84),Z1142,Z1142⟩,⟨(R u40 Z1829 40),Z5994,(R u40 Z1829 40),(R u40 Z1829 40)⟩,⟨(R u49 Z2579 49),Z6826,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R Z347 u72 72),(R Z4276 u84 84),(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1278,Z5464,Z1278,Z1278⟩,⟨(R u40 (R u8 Z2048 8) 40),Z6154,(R u40 (R u8 Z2048 8) 40),(R u40 (R u8 Z2048 8) 40)⟩,⟨Z2782,(R Z6983 u28 28),Z2782,Z2782⟩⟩,⟨⟨(R Z563 u76 76),(R (R Z4718 u63 63) u127 127),(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R (R (R Z1463 u76 76) u84 84) u124 124),Z5608,(R (R (R Z1463 u76 76) u84 84) u124 124),(R (R (R Z1463 u76 76) u84 84) u124 124)⟩,⟨Z2237,Z6426,Z2237,Z2237⟩,⟨(R Z2995 u124 124),Z7202,(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨(R Z930 u84 84),Z5217,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R (R Z5767 u63 63) u103 103) u127 127),(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R (R Z1631 u16 16) u28 28) u64 64)⟩,⟨(R u109 Z2361 109),Z6632,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3433,Z7502,Z3433,Z3433⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3500,Z7533,(R u65 Z21 65)⟩,⟨(R Z985 u84 84),(R (R Z5267 u63 63) u127 127),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1733,(R (R Z5813 u63 63) u127 127),Z1733,Z1733⟩,⟨(R u128 (R u80 Z2480 80) 128),Z6714,(R u128 (R u80 Z2480 80) 128),(R u128 (R u80 Z2480 80) 128)⟩⟩,⟨⟨(R (R Z189 u72 72) u76 76),Z3818,(R Z7713 u28 28),(R (R Z189 u72 72) u76 76)⟩,⟨Z1186,(R (R (R Z5381 u63 63) u84 84) u127 127),Z1186,Z1186⟩,⟨(R Z1865 u104 104),Z6050,(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R u60 Z2646 60),Z6869,(R u60 Z2646 60),(R u60 Z2646 60)⟩⟩,⟨⟨(R u65 Z440 65),Z4404,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1344,(R (R Z5508 u63 63) u127 127),Z1344,Z1344⟩,⟨Z2157,Z6242,Z2157,Z2157⟩,⟨Z2844,(R Z7057 u28 28),Z2844,Z2844⟩⟩,⟨⟨(R Z695 u16 16),Z5098,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u93 Z1496 93),(R Z5681 u103 103),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨Z2273,Z6474,Z2273,Z2273⟩,⟨(R (R u60 (R Z3074 u28 28) 60) u64 64),Z7275,(R (R u60 (R Z3074 u28 28) 60) u64 64),(R (R u60 (R Z3074 u28 28) 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3575,Z7575,(R u1 Z39 1)⟩,⟨(R Z1015 u28 28),Z5303,(R Z1015 u28 28),(R Z1015 u28 28)⟩,⟨Z1763,(R (R Z5846 u63 63) u127 127),Z1763,Z1763⟩,⟨(R u113 Z2519 113),Z6758,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u8 Z258 8),Z3877,Z7749,(R u8 Z258 8)⟩,⟨Z1205,(R (R (R Z5402 u63 63) u84 84) u127 127),Z1205,Z1205⟩,⟨Z1943,Z6082,Z1943,Z1943⟩,⟨(R u113 Z2720 113),Z6910,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z492,Z4556,Z492,Z492⟩,⟨Z1376,Z5544,Z1376,Z1376⟩,⟨Z2183,Z6352,Z2183,Z2183⟩,⟨(R u128 Z2881 128),Z7095,(R u128 Z2881 128),(R u128 Z2881 128)⟩⟩,⟨⟨(R u80 Z759 80),Z5158,(R u80 Z759 80),(R u80 Z759 80)⟩,⟨(R u93 Z1528 93),Z5723,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2315 109),(R Z6516 u28 28),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u128 Z3198 128),Z7336,(R u128 Z3198 128),(R u128 Z3198 128)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3639,(R Z7633 u28 28),(R u65 Z71 65)⟩,⟨Z1117,(R (R (R Z5326 u63 63) u84 84) u127 127),Z1117,Z1117⟩,⟨(R Z1817 u103 103),Z5966,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2552 113),(R Z6807 u28 28),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z298,Z4194,Z7844,Z298⟩,⟨Z1229,Z5434,Z1229,Z1229⟩,⟨(R u40 Z1987 40),(R Z6126 u28 28),(R u40 Z1987 40),(R u40 Z1987 40)⟩,⟨Z2770,Z6955,Z2770,Z2770⟩⟩,⟨⟨Z531,(R Z4636 u103 103),Z531,Z531⟩,⟨Z1402,Z5572,Z1402,Z1402⟩,⟨Z2222,Z6388,Z2222,Z2222⟩,⟨(R u60 Z2959 60),Z7132,(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z5192 u63 63) u127 127),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1567 29),(R (R Z5752 u63 63) u127 127),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u45 Z2332 45),Z6564,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3323,Z7383,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3735,Z7671,(R u65 Z118 65)⟩,⟨Z1146,(R (R Z5355 u84 84) u103 103),Z1146,Z1146⟩,⟨Z1833,Z6006,Z1833,Z1833⟩,⟨(R u49 Z2589 49),(R Z6833 u28 28),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),(R Z4296 u84 84),(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,⟨(R u93 Z1292 93),Z5474,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2083,Z6164,Z2083,Z2083⟩,⟨Z2786,(R Z6988 u28 28),Z2786,Z2786⟩⟩,⟨⟨(R u12 Z574 12),(R Z5057 u84 84),(R u12 Z574 12),(R u12 Z574 12)⟩,⟨(R u29 Z1473 29),(R (R Z5624 u63 63) u127 127),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2241,Z6434,Z2241,Z2241⟩,⟨Z2999,Z7206,Z2999,Z2999⟩⟩,⟨⟨Z934,Z5228,Z934,Z934⟩,⟨(R u128 (R u80 Z1642 80) 128),Z5774,(R u128 (R u80 Z1642 80) 128),(R u128 (R u80 Z1642 80) 128)⟩,⟨(R u109 Z2365 109),Z6648,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3452,Z7507,Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3512,Z7546,(R u65 Z25 65)⟩,⟨Z992,Z5279,Z992,Z992⟩,⟨Z1737,(R Z5821 u103 103),Z1737,Z1737⟩,⟨(R u113 Z2507 113),Z6724,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R (R (R Z193 u72 72) u76 76) u84 84),Z3830,(R Z7718 u28 28),(R (R (R Z193 u72 72) u76 76) u84 84)⟩,⟨Z1193,(R Z5386 u84 84),Z1193,Z1193⟩,⟨(R Z1869 u104 104),(R Z6057 u28 28),(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨Z2666,Z6875,Z2666,Z2666⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4466 u63 63) u127 127),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1348,(R Z5524 u103 103),Z1348,Z1348⟩,⟨Z2162,(R Z6250 u28 28),Z2162,Z2162⟩,⟨(R u40 Z2852 40),Z7066,(R u40 Z2852 40),(R u40 Z2852 40)⟩⟩,⟨⟨(R u80 Z711 80),Z5111,(R u80 Z711 80),(R u80 Z711 80)⟩,⟨Z1500,(R (R Z5692 u63 63) u127 127),Z1500,Z1500⟩,⟨(R (R Z2293 u76 76) u124 124),Z6482,(R (R Z2293 u76 76) u124 124),(R (R Z2293 u76 76) u124 124)⟩,⟨Z3105,Z7308,Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3613,(R Z7583 u28 28),(R u1 Z43 1)⟩,⟨(R u93 Z1076 93),(R (R Z5312 u63 63) u127 127),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1787,(R (R Z5859 u63 63) u127 127),Z1787,Z1787⟩,⟨(R u49 Z2524 49),Z6773,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z267,(R Z3910 u84 84),Z7776,Z267⟩,⟨(R u8 Z1211 8),(R Z5408 u84 84),(R u8 Z1211 8),(R u8 Z1211 8)⟩,⟨Z1967,Z6090,Z1967,Z1967⟩,⟨Z2742,(R Z6921 u28 28),Z2742,Z2742⟩⟩,⟨⟨Z504,(R (R Z4588 u63 63) u127 127),Z504,Z504⟩,⟨(R Z1383 u28 28),Z5552,(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨Z2187,(R Z6360 u28 28),Z2187,Z2187⟩,⟨(R u49 Z2908 49),Z7103,(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨(R u80 Z807 80),(R Z5167 u103 103),(R u80 Z807 80),(R u80 Z807 80)⟩,⟨(R u93 Z1532 93),(R Z5730 u103 103),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2319 109),(R Z6528 u28 28),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u128 Z3305 128),(R Z7344 u28 28),(R u128 Z3305 128),(R u128 Z3305 128)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3645,(R Z7638 u28 28),(R u1 Z90 1)⟩,⟨Z1127,(R Z5333 u84 84),Z1127,Z1127⟩,⟨Z1821,Z5978,Z1821,Z1821⟩,⟨(R u113 Z2556 113),Z6813,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u8 Z303 8),Z4227,(R u8 Z303 8),(R u8 Z303 8)⟩,⟨(R (R Z1248 u72 72) u84 84),(R (R Z5453 u63 63) u127 127),(R (R Z1248 u72 72) u84 84),(R (R Z1248 u72 72) u84 84)⟩,⟨(R u40 (R u8 Z2037 8) 40),Z6132,(R u40 (R u8 Z2037 8) 40),(R u40 (R u8 Z2037 8) 40)⟩,⟨Z2774,(R Z6960 u28 28),Z2774,Z2774⟩⟩,⟨⟨Z555,(R (R (R Z4647 u63 63) u103 103) u127 127),Z555,Z555⟩,⟨Z1408,(R (R Z5580 u63 63) u127 127),Z1408,Z1408⟩,⟨Z2229,Z6402,Z2229,Z2229⟩,⟨Z2979,Z7152,Z2979,Z2979⟩⟩,⟨⟨Z883,(R Z5199 u84 84),Z883,Z883⟩,⟨(R u93 Z1590 93),Z5757,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u45 Z2337 45),Z6580,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3331,Z7491,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3758,Z7678,(R u65 Z128 65)⟩,⟨Z1155,(R (R Z5365 u84 84) u103 103),Z1155,Z1155⟩,⟨(R u40 Z1837 40),Z6014,(R u40 Z1837 40),(R u40 Z1837 40)⟩,⟨(R u113 Z2603 113),(R Z6837 u28 28),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u40 (R u8 Z357 8) 40),(R (R (R Z4310 u63 63) u84 84) u127 127),(R u40 (R u8 Z357 8) 40),(R u40 (R u8 Z357 8) 40)⟩,⟨Z1307,(R (R Z5480 u63 63) u127 127),Z1307,Z1307⟩,⟨(R u109 Z2116 109),Z6186,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2810,Z7003,Z2810,Z2810⟩⟩,⟨⟨(R (R (R u12 Z590 12) u16 16) u28 28),Z5071,(R (R (R u12 Z590 12) u16 16) u28 28),(R (R (R u12 Z590 12) u16 16) u28 28)⟩,⟨(R u93 Z1484 93),(R (R Z5637 u63 63) u127 127),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u60 Z2248 60),(R Z6449 u28 28),(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨Z3041,Z7213,Z3041,Z3041⟩⟩,⟨⟨Z944,(R (R Z5234 u63 63) u127 127),Z944,Z944⟩,⟨(R u128 Z1650 128),(R (R Z5785 u63 63) u127 127),(R u128 Z1650 128),(R u128 Z1650 128)⟩,⟨(R u45 Z2393 45),Z6664,(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3458,(R Z7512 u28 28),Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3536,Z7554,(R u65 Z29 65)⟩,⟨Z999,(R Z5287 u103 103),Z999,Z999⟩,⟨Z1752,(R Z5828 u103 103),Z1752,Z1752⟩,⟨(R u113 Z2511 113),Z6735,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3861,(R Z7723 u28 28),(R u65 Z227 65)⟩,⟨Z1197,(R (R Z5391 u84 84) u103 103),Z1197,Z1197⟩,⟨(R u109 Z1905 109),Z6062,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R (R Z2679 u84 84) u124 124),Z6889,(R (R Z2679 u84 84) u124 124),(R (R Z2679 u84 84) u124 124)⟩⟩,⟨⟨(R u12 Z463 12),Z4527,(R u12 Z463 12),(R u12 Z463 12)⟩,⟨Z1354,Z5533,Z1354,Z1354⟩,⟨Z2171,Z6266,Z2171,Z2171⟩,⟨Z2867,Z7085,Z2867,Z2867⟩⟩,⟨⟨(R Z745 u16 16),(R (R Z5137 u63 63) u127 127),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u29 Z1504 29),(R (R Z5701 u63 63) u127 127),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u45 Z2300 45),(R Z6496 u28 28),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7314,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3617,Z7598,(R u65 Z63 65)⟩,⟨(R u93 Z1088 93),(R Z5317 u84 84),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1799,(R (R Z5871 u63 63) u127 127),Z1799,Z1799⟩,⟨(R u49 Z2528 49),Z6794,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z290,Z4146,Z7789,Z290⟩,⟨(R u8 Z1215 8),(R (R (R Z5417 u63 63) u84 84) u127 127),(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨(R Z1971 u104 104),Z6108,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2754,Z6946,Z2754,Z2754⟩⟩,⟨⟨(R Z508 u76 76),Z4604,(R Z508 u76 76),(R Z508 u76 76)⟩,⟨Z1391,(R (R Z5558 u63 63) u127 127),Z1391,Z1391⟩,⟨Z2198,Z6368,Z2198,Z2198⟩,⟨(R u113 Z2933 113),Z7112,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u80 (R (R Z825 u72 72) u76 76) 80),Z5173,(R u80 (R (R Z825 u72 72) u76 76) 80),(R u80 (R (R Z825 u72 72) u76 76) 80)⟩,⟨(R u93 Z1536 93),Z5736,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u109 Z2323 109),Z6544,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u128 (R (R Z3312 u124 124) u127 127) 128),(R Z7349 u28 28),(R u128 (R (R Z3312 u124 124) u127 127) 128),(R u128 (R (R Z3312 u124 124) u127 127) 128)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3690,Z7645,(R u1 Z100 1)⟩,⟨Z1134,(R (R (R Z5339 u63 63) u84 84) u127 127),Z1134,Z1134⟩,⟨(R u40 Z1825 40),(R Z5986 u28 28),(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨Z2575,Z6820,Z2575,Z2575⟩⟩,⟨⟨(R u8 Z310 8),(R Z4254 u84 84),(R u8 Z310 8),(R u8 Z310 8)⟩,⟨(R (R Z1253 u72 72) u84 84),Z5459,(R (R Z1253 u72 72) u84 84),(R (R Z1253 u72 72) u84 84)⟩,⟨(R u40 (R u8 Z2043 8) 40),Z6146,(R u40 (R u8 Z2043 8) 40),(R u40 (R u8 Z2043 8) 40)⟩,⟨Z2778,Z6973,Z2778,Z2778⟩⟩,⟨⟨(R Z559 u76 76),(R (R Z4690 u63 63) u127 127),(R Z559 u76 76),(R Z559 u76 76)⟩,⟨Z1412,(R Z5600 u103 103),Z1412,Z1412⟩,⟨Z2233,Z6410,Z2233,Z2233⟩,⟨Z2991,Z7165,Z2991,Z2991⟩⟩,⟨⟨Z908,(R Z5204 u84 84),Z908,Z908⟩,⟨(R (R Z1627 u16 16) u28 28),(R Z5762 u103 103),(R (R Z1627 u16 16) u28 28),(R (R Z1627 u16 16) u28 28)⟩,⟨(R u109 Z2357 109),Z6588,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3341,Z7496,Z3341,Z3341⟩⟩⟩,⟨⟨⟨Z141,Z3763,(R Z7691 u28 28),Z141⟩,⟨Z1175,(R Z5371 u84 84),Z1175,Z1175⟩,⟨Z1848,Z6022,Z1848,Z1848⟩,⟨(R u113 Z2613 113),Z6843,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u8 Z365 8),Z4326,(R u8 Z365 8),(R u8 Z365 8)⟩,⟨(R Z1330 u28 28),(R (R (R Z5487 u63 63) u103 103) u127 127),(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨Z2133,Z6196,Z2133,Z2133⟩,⟨(R Z2835 u127 127),Z7022,(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z5077 u84 84),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1488 93),(R (R Z5646 u63 63) u127 127),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u60 (R u12 Z2252 12) 60),Z6454,(R u60 (R u12 Z2252 12) 60),(R u60 (R u12 Z2252 12) 60)⟩,⟨(R (R Z3048 u124 124) u127 127),(R Z7238 u28 28),(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩,⟨⟨Z960,Z5242,Z960,Z960⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5792 u103 103),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u109 Z2412 109),Z6681,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3464,(R Z7517 u28 28),Z3464,Z3464⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3495,Z7524,(R u1 Z18 1)⟩,⟨Z982,Z5254,Z982,Z982⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5806 u63 63) u127 127),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u128 (R u80 Z2471 80) 128),Z6696,(R u128 (R u80 Z2471 80) 128),(R u128 (R u80 Z2471 80) 128)⟩⟩,⟨⟨(R u12 (R u8 Z159 8) 12),Z3794,(R Z7701 u28 28),(R u12 (R u8 Z159 8) 12)⟩,⟨Z1182,(R Z5377 u84 84),Z1182,Z1182⟩,⟨Z1859,Z6040,Z1859,Z1859⟩,⟨Z2626,Z6865,Z2626,Z2626⟩⟩,⟨⟨(R u1 Z408 1),Z4354,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1341,Z5501,Z1341,Z1341⟩,⟨Z2152,Z6220,Z2152,Z2152⟩,⟨Z2840,Z7050,Z2840,Z2840⟩⟩,⟨⟨(R Z692 u16 16),(R Z5086 u84 84),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u93 Z1493 93),Z5674,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u60 (R u12 Z2262 12) 60),Z6468,(R u60 (R u12 Z2262 12) 60),(R u60 (R u12 Z2262 12) 60)⟩,⟨(R u60 Z3055 60),(R Z7244 u28 28),(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3566,Z7569,(R u1 Z36 1)⟩,⟨(R Z1010 u28 28),(R (R Z5297 u63 63) u127 127),(R Z1010 u28 28),(R Z1010 u28 28)⟩,⟨Z1760,Z5839,Z1760,Z1760⟩,⟨(R u113 Z2516 113),Z6743,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z247,Z3874,Z7735,Z247⟩,⟨Z1202,(R Z5398 u84 84),Z1202,Z1202⟩,⟨(R u40 Z1936 40),Z6076,(R u40 Z1936 40),(R u40 Z1936 40)⟩,⟨(R u113 Z2713 113),Z6903,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u12 Z475 12),(R (R Z4551 u63 63) u127 127),(R u12 Z475 12),(R u12 Z475 12)⟩,⟨Z1359,(R (R Z5541 u63 63) u127 127),Z1359,Z1359⟩,⟨Z2179,Z6280,Z2179,Z2179⟩,⟨(R u128 Z2875 128),Z7091,(R u128 Z2875 128),(R u128 Z2875 128)⟩⟩,⟨⟨(R u80 Z756 80),(R (R Z5147 u63 63) u127 127),(R u80 Z756 80),(R u80 Z756 80)⟩,⟨(R u29 Z1509 29),(R (R Z5716 u63 63) u127 127),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 Z2312 45),(R Z6510 u28 28),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R Z3182 u64 64),(R Z7321 u28 28),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3633,Z7618,(R u65 Z68 65)⟩,⟨Z1111,(R Z5322 u84 84),Z1111,Z1111⟩,⟨(R Z1813 u103 103),Z5960,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2549 113),Z6801,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R Z295 u72 72),Z4182,Z7825,(R Z295 u72 72)⟩,⟨(R u8 Z1220 8),Z5426,(R u8 Z1220 8),(R u8 Z1220 8)⟩,⟨(R Z1976 u104 104),Z6122,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨Z2764,Z6952,Z2764,Z2764⟩⟩,⟨⟨(R u12 Z519 12),(R Z4624 u103 103),(R u12 Z519 12),(R u12 Z519 12)⟩,⟨Z1396,(R (R (R Z5565 u63 63) u103 103) u127 127),Z1396,Z1396⟩,⟨Z2217,Z6382,Z2217,Z2217⟩,⟨(R u60 Z2947 60),(R Z7124 u28 28),(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5185,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1556 29),(R (R Z5746 u63 63) u127 127),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨Z2329,Z6554,Z2329,Z2329⟩,⟨Z3318,Z7357,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3716,Z7668,(R u65 Z115 65)⟩,⟨Z1143,(R Z5347 u84 84),Z1143,Z1143⟩,⟨(R u40 Z1830 40),Z5996,(R u40 Z1830 40),(R u40 Z1830 40)⟩,⟨(R u49 Z2586 49),(R Z6829 u28 28),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),(R Z4280 u84 84),(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨(R u93 Z1281 93),(R Z5465 u103 103),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u40 (R u8 Z2049 8) 40),Z6156,(R u40 (R u8 Z2049 8) 40),(R u40 (R u8 Z2049 8) 40)⟩,⟨Z2783,(R Z6985 u28 28),Z2783,Z2783⟩⟩,⟨⟨Z564,(R (R Z4719 u63 63) u127 127),Z564,Z564⟩,⟨(R (R (R Z1464 u76 76) u84 84) u124 124),Z5612,(R (R (R Z1464 u76 76) u84 84) u124 124),(R (R (R Z1464 u76 76) u84 84) u124 124)⟩,⟨Z2238,Z6428,Z2238,Z2238⟩,⟨(R Z2996 u124 124),Z7203,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R Z931 u84 84),(R (R Z5221 u63 63) u127 127),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R (R (R Z1632 u16 16) u28 28) u64 64),Z5769,(R (R (R Z1632 u16 16) u28 28) u64 64),(R (R (R Z1632 u16 16) u28 28) u64 64)⟩,⟨(R u109 Z2362 109),Z6636,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3434,Z7503,Z3434,Z3434⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3501,Z7534,(R u65 Z22 65)⟩,⟨(R Z986 u84 84),(R Z5269 u103 103),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1734,(R (R Z5816 u63 63) u127 127),Z1734,Z1734⟩,⟨(R u49 Z2491 49),Z6715,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨(R (R Z190 u72 72) u84 84),Z3821,(R Z7714 u28 28),(R (R Z190 u72 72) u84 84)⟩,⟨Z1187,(R (R Z5382 u84 84) u103 103),Z1187,Z1187⟩,⟨(R Z1866 u104 104),Z6052,(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R u60 Z2648 60),Z6870,(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4418 u63 63) u127 127),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1345,Z5514,Z1345,Z1345⟩,⟨Z2158,Z6246,Z2158,Z2158⟩,⟨(R u40 Z2846 40),Z7059,(R u40 Z2846 40),(R u40 Z2846 40)⟩⟩,⟨⟨(R u80 Z708 80),(R (R Z5101 u63 63) u127 127),(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u93 Z1497 93),(R Z5682 u103 103),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨Z2279,Z6476,Z2279,Z2279⟩,⟨(R (R u60 (R Z3075 u28 28) 60) u64 64),Z7278,(R (R u60 (R Z3075 u28 28) 60) u64 64),(R (R u60 (R Z3075 u28 28) 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3589,(R Z7579 u28 28),(R u1 Z40 1)⟩,⟨Z1042,(R (R Z5306 u63 63) u127 127),Z1042,Z1042⟩,⟨Z1765,(R (R Z5849 u63 63) u127 127),Z1765,Z1765⟩,⟨(R u113 Z2521 113),Z6767,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u8 Z261 8),Z3878,Z7752,(R u8 Z261 8)⟩,⟨Z1206,(R Z5403 u84 84),Z1206,Z1206⟩,⟨Z1956,Z6084,Z1956,Z1956⟩,⟨(R u113 Z2726 113),Z6918,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z495,(R Z4560 u103 103),Z495,Z495⟩,⟨Z1378,Z5545,Z1378,Z1378⟩,⟨Z2184,Z6354,Z2184,Z2184⟩,⟨(R u128 Z2884 128),(R Z7096 u28 28),(R u128 Z2884 128),(R u128 Z2884 128)⟩⟩,⟨⟨Z767,Z5160,Z767,Z767⟩,⟨(R u93 Z1529 93),(R (R Z5724 u63 63) u127 127),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u109 Z2316 109),(R Z6520 u28 28),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u128 Z3199 128),Z7339,(R u128 Z3199 128),(R u128 Z3199 128)⟩⟩⟩,⟨⟨⟨Z87,Z3641,(R Z7634 u28 28),Z87⟩,⟨Z1119,(R Z5329 u84 84),Z1119,Z1119⟩,⟨Z1818,Z5968,Z1818,Z1818⟩,⟨(R u113 Z2553 113),Z6808,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R Z299 u72 72),Z4196,Z7846,(R Z299 u72 72)⟩,⟨Z1231,Z5436,Z1231,Z1231⟩,⟨Z1996,(R Z6127 u28 28),Z1996,Z1996⟩,⟨Z2771,Z6956,Z2771,Z2771⟩⟩,⟨⟨Z550,(R Z4644 u103 103),Z550,Z550⟩,⟨Z1404,Z5573,Z1404,Z1404⟩,⟨Z2223,Z6390,Z2223,Z2223⟩,⟨(R u60 Z2962 60),Z7138,(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5194 u84 84),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1580 93),(R Z5753 u103 103),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u45 Z2333 45),Z6574,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3325,Z7390,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3737,Z7673,(R u65 Z125 65)⟩,⟨Z1147,(R Z5358 u84 84),Z1147,Z1147⟩,⟨Z1834,Z6008,Z1834,Z1834⟩,⟨(R u49 Z2590 49),(R Z6834 u28 28),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R Z352 u103 103),(R Z4300 u84 84),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R u93 Z1293 93),Z5475,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u45 Z2084 45),Z6178,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2787,(R Z6989 u28 28),Z2787,Z2787⟩⟩,⟨⟨(R u12 Z580 12),Z5060,(R u12 Z580 12),(R u12 Z580 12)⟩,⟨(R u29 Z1474 29),(R Z5627 u103 103),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2242,Z6436,Z2242,Z2242⟩,⟨(R u60 Z3008 60),Z7208,(R u60 Z3008 60),(R u60 Z3008 60)⟩⟩,⟨⟨Z936,Z5229,Z936,Z936⟩,⟨(R u80 Z1646 80),(R (R Z5778 u63 63) u127 127),(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R u45 Z2383 45),Z6656,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3454,Z7508,Z3454,Z3454⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3527,Z7547,(R u65 Z26 65)⟩,⟨Z993,(R (R Z5284 u63 63) u127 127),Z993,Z993⟩,⟨Z1749,(R (R (R Z5822 u63 63) u103 103) u127 127),Z1749,Z1749⟩,⟨(R u113 Z2508 113),Z6725,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3854,(R Z7719 u28 28),(R u1 Z195 1)⟩,⟨Z1194,(R Z5388 u84 84),Z1194,Z1194⟩,⟨(R Z1870 u104 104),(R Z6058 u28 28),(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨(R Z2675 u124 124),Z6876,(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨Z455,(R (R Z4467 u63 63) u127 127),Z455,Z455⟩,⟨Z1349,Z5525,Z1349,Z1349⟩,⟨Z2164,(R Z6251 u28 28),Z2164,Z2164⟩,⟨Z2853,Z7082,Z2853,Z2853⟩⟩,⟨⟨Z715,(R (R Z5114 u63 63) u127 127),Z715,Z715⟩,⟨(R u29 Z1501 29),Z5694,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R (R Z2294 u76 76) u124 124),Z6484,(R (R Z2294 u76 76) u124 124),(R (R Z2294 u76 76) u124 124)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z7309 u28 28),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3614,(R Z7584 u28 28),(R u1 Z44 1)⟩,⟨(R u93 Z1077 93),(R Z5313 u84 84),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1788,(R (R Z5862 u63 63) u127 127),Z1788,Z1788⟩,⟨(R u49 Z2525 49),Z6774,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z281,(R Z4126 u84 84),Z7778,Z281⟩,⟨Z1212,(R Z5410 u84 84),Z1212,Z1212⟩,⟨Z1968,Z6092,Z1968,Z1968⟩,⟨Z2748,Z6925,Z2748,Z2748⟩⟩,⟨⟨Z505,(R Z4589 u103 103),Z505,Z505⟩,⟨Z1388,Z5553,Z1388,Z1388⟩,⟨Z2188,Z6362,Z2188,Z2188⟩,⟨(R u113 Z2921 113),(R Z7107 u28 28),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u80 Z813 80),(R Z5168 u103 103),(R u80 Z813 80),(R u80 Z813 80)⟩,⟨(R u93 Z1533 93),(R (R (R Z5731 u63 63) u103 103) u127 127),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 Z2320 109),Z6534,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u128 Z3306 128),(R Z7346 u28 28),(R u128 Z3306 128),(R u128 Z3306 128)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3649,(R Z7639 u28 28),(R u1 Z91 1)⟩,⟨Z1128,(R Z5334 u84 84),Z1128,Z1128⟩,⟨Z1822,Z5980,Z1822,Z1822⟩,⟨(R u113 Z2557 113),Z6815,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u8 Z305 8),Z4246,(R u8 Z305 8),(R u8 Z305 8)⟩,⟨(R (R Z1250 u72 72) u84 84),Z5455,(R (R Z1250 u72 72) u84 84),(R (R Z1250 u72 72) u84 84)⟩,⟨(R u40 Z2038 40),Z6134,(R u40 Z2038 40),(R u40 Z2038 40)⟩,⟨Z2775,Z6962,Z2775,Z2775⟩⟩,⟨⟨Z556,(R (R (R Z4648 u63 63) u103 103) u127 127),Z556,Z556⟩,⟨Z1409,(R (R Z5583 u63 63) u127 127),Z1409,Z1409⟩,⟨Z2230,Z6404,Z2230,Z2230⟩,⟨Z2982,Z7154,Z2982,Z2982⟩⟩,⟨⟨Z894,(R (R Z5200 u84 84) u103 103),Z894,Z894⟩,⟨(R u93 Z1591 93),Z5759,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u45 Z2338 45),Z6582,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3333,Z7492,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3759,Z7680,(R u65 Z129 65)⟩,⟨Z1158,(R Z5366 u84 84),Z1158,Z1158⟩,⟨Z1838,Z6016,Z1838,Z1838⟩,⟨(R u113 Z2604 113),Z6839,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u8 Z359 8),Z4314,(R u8 Z359 8),(R u8 Z359 8)⟩,⟨Z1327,(R Z5481 u103 103),Z1327,Z1327⟩,⟨(R u109 Z2121 109),Z6188,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2817,Z7004,Z2817,Z2817⟩⟩,⟨⟨(R (R (R u12 Z591 12) u16 16) u28 28),(R (R Z5072 u63 63) u127 127),(R (R (R u12 Z591 12) u16 16) u28 28),(R (R (R u12 Z591 12) u16 16) u28 28)⟩,⟨(R u93 Z1485 93),(R (R Z5642 u63 63) u127 127),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u12 Z2249 12),(R Z6450 u28 28),(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z3045,(R Z7216 u28 28),Z3045,Z3045⟩⟩,⟨⟨Z953,Z5235,Z953,Z953⟩,⟨(R u128 (R u80 Z1651 80) 128),(R (R Z5788 u63 63) u127 127),(R u128 (R u80 Z1651 80) 128),(R u128 (R u80 Z1651 80) 128)⟩,⟨(R u45 Z2395 45),Z6668,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3460,(R Z7513 u28 28),Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3547,Z7557,(R u65 Z31 65)⟩,⟨Z1001,(R Z5288 u103 103),Z1001,Z1001⟩,⟨Z1753,(R (R (R Z5831 u63 63) u103 103) u127 127),Z1753,Z1753⟩,⟨(R u113 Z2512 113),Z6736,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3864,(R Z7725 u28 28),(R u65 Z232 65)⟩,⟨Z1198,(R (R Z5392 u84 84) u103 103),Z1198,Z1198⟩,⟨(R u109 Z1906 109),Z6064,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R (R Z2680 u84 84) u124 124),(R Z6890 u28 28),(R (R Z2680 u84 84) u124 124),(R (R Z2680 u84 84) u124 124)⟩⟩,⟨⟨(R u12 Z470 12),Z4531,(R u12 Z470 12),(R u12 Z470 12)⟩,⟨Z1355,Z5535,Z1355,Z1355⟩,⟨Z2174,Z6270,Z2174,Z2174⟩,⟨(R u128 Z2868 128),Z7086,(R u128 Z2868 128),(R u128 Z2868 128)⟩⟩,⟨⟨(R Z746 u16 16),(R Z5140 u103 103),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u29 Z1505 29),Z5703,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2301 45),(R Z6498 u28 28),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3158,Z7315,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3618,Z7612,(R u65 Z64 65)⟩,⟨Z1091,(R Z5318 u84 84),Z1091,Z1091⟩,⟨Z1800,Z5874,Z1800,Z1800⟩,⟨(R u49 Z2529 49),(R Z6795 u28 28),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z291,Z4156,Z7818,Z291⟩,⟨Z1216,Z5420,Z1216,Z1216⟩,⟨(R Z1972 u104 104),Z6114,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z2755,Z6947,Z2755,Z2755⟩⟩,⟨⟨(R Z509 u76 76),Z4608,(R Z509 u76 76),(R Z509 u76 76)⟩,⟨Z1392,(R Z5559 u103 103),Z1392,Z1392⟩,⟨Z2199,Z6374,Z2199,Z2199⟩,⟨(R u113 Z2934 113),(R Z7118 u28 28),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u80 (R Z826 u76 76) 80),Z5176,(R u80 (R Z826 u76 76) 80),(R u80 (R Z826 u76 76) 80)⟩,⟨Z1552,(R (R Z5737 u63 63) u127 127),Z1552,Z1552⟩,⟨(R u109 Z2324 109),Z6546,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u128 (R (R Z3313 u124 124) u127 127) 128),(R Z7350 u28 28),(R u128 (R (R Z3313 u124 124) u127 127) 128),(R u128 (R (R Z3313 u124 124) u127 127) 128)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3691,Z7653,(R u1 Z101 1)⟩,⟨Z1135,(R Z5341 u84 84),Z1135,Z1135⟩,⟨Z1826,(R Z5988 u28 28),Z1826,Z1826⟩,⟨(R u49 Z2576 49),Z6822,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z320,(R Z4262 u84 84),Z320,Z320⟩,⟨Z1254,Z5460,Z1254,Z1254⟩,⟨(R u40 Z2044 40),Z6148,(R u40 Z2044 40),(R u40 Z2044 40)⟩,⟨Z2779,Z6975,Z2779,Z2779⟩⟩,⟨⟨(R Z560 u76 76),(R (R Z4706 u63 63) u127 127),(R Z560 u76 76),(R Z560 u76 76)⟩,⟨Z1440,Z5601,Z1440,Z1440⟩,⟨Z2234,Z6412,Z2234,Z2234⟩,⟨Z2992,Z7174,Z2992,Z2992⟩⟩,⟨⟨Z926,(R Z5206 u84 84),Z926,Z926⟩,⟨(R (R Z1628 u28 28) u64 64),(R Z5763 u103 103),(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨(R u109 Z2358 109),Z6592,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3393,Z7498,Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u12 Z149 12),Z3764,(R Z7692 u28 28),(R u12 Z149 12)⟩,⟨Z1177,(R (R (R Z5372 u63 63) u84 84) u127 127),Z1177,Z1177⟩,⟨Z1852,Z6024,Z1852,Z1852⟩,⟨(R u113 Z2614 113),Z6849,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u40 (R u8 Z366 8) 40),Z4334,(R u40 (R u8 Z366 8) 40),(R u40 (R u8 Z366 8) 40)⟩,⟨(R Z1333 u28 28),Z5489,(R Z1333 u28 28),(R Z1333 u28 28)⟩,⟨Z2136,Z6200,Z2136,Z2136⟩,⟨(R Z2836 u103 103),Z7027,(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z5079 u84 84),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1489 93),(R (R Z5649 u63 63) u127 127),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u60 Z2254 60),Z6456,(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨(R Z3049 u124 124),(R Z7239 u28 28),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨Z962,Z5245,Z962,Z962⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5794 u103 103),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u109 Z2421 109),Z6682,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3465,(R Z7518 u28 28),Z3465,Z3465⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3496,Z7525,(R u65 Z19 65)⟩,⟨(R Z983 u84 84),Z5256,(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5807,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u80 Z2474 80),Z6704,(R u80 Z2474 80),(R u80 Z2474 80)⟩⟩,⟨⟨(R u12 Z161 12),Z3813,(R Z7703 u28 28),(R u12 Z161 12)⟩,⟨Z1183,(R Z5378 u84 84),Z1183,Z1183⟩,⟨Z1860,Z6046,Z1860,Z1860⟩,⟨Z2628,Z6866,Z2628,Z2628⟩⟩,⟨⟨(R u1 Z414 1),Z4362,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1342,(R (R Z5502 u63 63) u127 127),Z1342,Z1342⟩,⟨Z2154,Z6224,Z2154,Z2154⟩,⟨Z2841,Z7054,Z2841,Z2841⟩⟩,⟨⟨(R Z693 u16 16),(R (R (R Z5087 u63 63) u84 84) u127 127),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u93 Z1494 93),Z5675,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨Z2269,Z6470,Z2269,Z2269⟩,⟨(R u60 Z3060 60),(R Z7245 u28 28),(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3570,Z7571,(R u1 Z37 1)⟩,⟨(R Z1013 u28 28),Z5299,(R Z1013 u28 28),(R Z1013 u28 28)⟩,⟨Z1761,(R (R Z5842 u63 63) u127 127),Z1761,Z1761⟩,⟨(R u113 Z2517 113),Z6752,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u8 Z249 8),Z3875,Z7739,(R u8 Z249 8)⟩,⟨Z1203,(R Z5399 u84 84),Z1203,Z1203⟩,⟨(R u40 Z1937 40),Z6078,(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨(R u113 Z2714 113),Z6905,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z478,Z4553,Z478,Z478⟩,⟨Z1360,Z5542,Z1360,Z1360⟩,⟨Z2180,Z6286,Z2180,Z2180⟩,⟨(R u128 Z2877 128),Z7092,(R u128 Z2877 128),(R u128 Z2877 128)⟩⟩,⟨⟨(R u80 Z757 80),Z5148,(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u29 Z1510 29),Z5718,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u109 Z2313 109),(R Z6512 u28 28),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3183,Z7325,Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3635,Z7620,(R u65 Z69 65)⟩,⟨Z1114,(R Z5323 u84 84),Z1114,Z1114⟩,⟨(R Z1814 u103 103),Z5962,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2550 113),Z6803,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R Z296 u72 72),(R (R Z4186 u63 63) u127 127),Z7833,(R Z296 u72 72)⟩,⟨(R u8 Z1221 8),(R (R Z5430 u63 63) u127 127),(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨(R u40 Z1983 40),Z6124,(R u40 Z1983 40),(R u40 Z1983 40)⟩,⟨Z2768,Z6953,Z2768,Z2768⟩⟩,⟨⟨(R u12 Z521 12),(R Z4625 u103 103),(R u12 Z521 12),(R u12 Z521 12)⟩,⟨Z1400,Z5568,Z1400,Z1400⟩,⟨Z2219,Z6384,Z2219,Z2219⟩,⟨(R u60 Z2957 60),(R Z7125 u28 28),(R u60 Z2957 60),(R u60 Z2957 60)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z5186 u63 63) u127 127),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u29 Z1564 29),Z5748,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u45 Z2330 45),Z6556,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3319,Z7360,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3719,Z7669,(R u65 Z116 65)⟩,⟨Z1144,(R Z5350 u84 84),Z1144,Z1144⟩,⟨(R u40 Z1831 40),Z6002,(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨(R u49 Z2587 49),(R Z6830 u28 28),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R (R Z4284 u84 84) u103 103),(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨(R u93 Z1286 93),Z5466,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u40 (R u8 Z2050 8) 40),Z6160,(R u40 (R u8 Z2050 8) 40),(R u40 (R u8 Z2050 8) 40)⟩,⟨Z2784,(R Z6986 u28 28),Z2784,Z2784⟩⟩,⟨⟨(R u12 Z567 12),(R (R Z4730 u63 63) u127 127),(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R (R (R Z1465 u76 76) u84 84) u124 124),(R (R Z5616 u63 63) u127 127),(R (R (R Z1465 u76 76) u84 84) u124 124),(R (R (R Z1465 u76 76) u84 84) u124 124)⟩,⟨Z2239,Z6430,Z2239,Z2239⟩,⟨Z2997,(R Z7204 u28 28),Z2997,Z2997⟩⟩,⟨⟨(R Z932 u84 84),Z5225,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u80 Z1638 80),Z5772,(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u109 Z2363 109),Z6640,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3437,Z7505,Z3437,Z3437⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3505,Z7536,(R u65 Z23 65)⟩,⟨Z988,Z5271,Z988,Z988⟩,⟨Z1735,(R Z5818 u103 103),Z1735,Z1735⟩,⟨(R u49 Z2505 49),Z6719,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),Z3823,(R Z7715 u28 28),(R (R Z191 u76 76) u84 84)⟩,⟨Z1190,(R Z5383 u84 84),Z1190,Z1190⟩,⟨(R Z1867 u104 104),Z6054,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨Z2651,Z6871,Z2651,Z2651⟩⟩,⟨⟨(R u65 Z446 65),Z4426,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1346,Z5516,Z1346,Z1346⟩,⟨Z2159,Z6248,Z2159,Z2159⟩,⟨Z2847,Z7061,Z2847,Z2847⟩⟩,⟨⟨(R u80 Z709 80),Z5109,(R u80 Z709 80),(R u80 Z709 80)⟩,⟨(R u93 Z1498 93),(R Z5685 u103 103),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R (R Z2291 u76 76) u124 124),Z6478,(R (R Z2291 u76 76) u124 124),(R (R Z2291 u76 76) u124 124)⟩,⟨(R (R u60 (R Z3077 u28 28) 60) u64 64),Z7285,(R (R u60 (R Z3077 u28 28) 60) u64 64),(R (R u60 (R Z3077 u28 28) 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3591,(R Z7581 u28 28),(R u1 Z41 1)⟩,⟨(R u29 Z1044 29),Z5308,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1770,(R (R Z5852 u63 63) u127 127),Z1770,Z1770⟩,⟨Z2522,(R Z6768 u28 28),Z2522,Z2522⟩⟩,⟨⟨(R u8 Z262 8),Z3879,Z7754,(R u8 Z262 8)⟩,⟨(R u8 Z1207 8),(R Z5404 u84 84),(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨Z1957,Z6086,Z1957,Z1957⟩,⟨Z2731,Z6919,Z2731,Z2731⟩⟩,⟨⟨Z502,(R (R Z4585 u63 63) u127 127),Z502,Z502⟩,⟨Z1380,(R (R Z5550 u63 63) u127 127),Z1380,Z1380⟩,⟨Z2185,Z6356,Z2185,Z2185⟩,⟨(R Z2889 u104 104),Z7100,(R Z2889 u104 104),(R Z2889 u104 104)⟩⟩,⟨⟨Z776,Z5163,Z776,Z776⟩,⟨(R u93 Z1530 93),(R Z5727 u103 103),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u109 Z2317 109),(R Z6524 u28 28),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3209,Z7341,Z3209,Z3209⟩⟩⟩,⟨⟨⟨Z88,Z3642,(R Z7636 u28 28),Z88⟩,⟨Z1122,(R Z5330 u84 84),Z1122,Z1122⟩,⟨(R u40 Z1819 40),Z5974,(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨(R u113 Z2554 113),Z6811,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z300,Z4206,Z300,Z300⟩,⟨Z1236,Z5438,Z1236,Z1236⟩,⟨(R u40 Z2032 40),(R Z6128 u28 28),(R u40 Z2032 40),(R u40 Z2032 40)⟩,⟨Z2772,Z6957,Z2772,Z2772⟩⟩,⟨⟨Z551,(R (R (R Z4645 u63 63) u103 103) u127 127),Z551,Z551⟩,⟨Z1406,(R (R Z5576 u63 63) u127 127),Z1406,Z1406⟩,⟨Z2224,Z6392,Z2224,Z2224⟩,⟨Z2965,Z7139,Z2965,Z2965⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z5196 u84 84),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1581 93),Z5754,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u45 Z2335 45),Z6576,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3327,Z7489,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3741,Z7674,(R u65 Z126 65)⟩,⟨Z1148,(R (R (R Z5362 u63 63) u84 84) u127 127),Z1148,Z1148⟩,⟨(R u40 Z1835 40),Z6010,(R u40 Z1835 40),(R u40 Z1835 40)⟩,⟨(R u49 Z2591 49),(R Z6835 u28 28),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u8 Z354 8),(R Z4306 u84 84),(R u8 Z354 8),(R u8 Z354 8)⟩,⟨(R u93 Z1299 93),Z5477,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u109 Z2110 109),Z6180,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2797,(R Z6990 u28 28),Z2797,Z2797⟩⟩,⟨⟨(R (R (R u12 Z586 12) u16 16) u28 28),Z5061,(R (R (R u12 Z586 12) u16 16) u28 28),(R (R (R u12 Z586 12) u16 16) u28 28)⟩,⟨(R u29 Z1477 29),(R (R (R Z5631 u63 63) u103 103) u127 127),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2243,Z6440,Z2243,Z2243⟩,⟨(R u60 Z3009 60),Z7209,(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨Z941,Z5230,Z941,Z941⟩,⟨(R u128 (R u80 Z1648 80) 128),Z5781,(R u128 (R u80 Z1648 80) 128),(R u128 (R u80 Z1648 80) 128)⟩,⟨(R u45 Z2384 45),Z6658,(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3455,Z7509,Z3455,Z3455⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3528,Z7548,(R u65 Z27 65)⟩,⟨Z995,(R Z5285 u103 103),Z995,Z995⟩,⟨Z1750,(R Z5824 u103 103),Z1750,Z1750⟩,⟨(R u113 Z2509 113),Z6726,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3855,(R Z7720 u28 28),(R u65 Z221 65)⟩,⟨Z1195,(R (R (R Z5389 u63 63) u84 84) u127 127),Z1195,Z1195⟩,⟨(R u45 Z1873 45),(R Z6059 u28 28),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R (R Z2676 u84 84) u124 124),Z6885,(R (R Z2676 u84 84) u124 124),(R (R Z2676 u84 84) u124 124)⟩⟩,⟨⟨Z459,(R (R Z4510 u63 63) u127 127),Z459,Z459⟩,⟨Z1350,Z5527,Z1350,Z1350⟩,⟨Z2165,Z6258,Z2165,Z2165⟩,⟨(R u40 Z2856 40),Z7083,(R u40 Z2856 40),(R u40 Z2856 40)⟩⟩,⟨⟨Z722,Z5118,Z722,Z722⟩,⟨(R u29 Z1502 29),(R (R Z5697 u63 63) u127 127),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2297 45),Z6486,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7310,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3615,(R Z7585 u28 28),(R u1 Z45 1)⟩,⟨(R u93 Z1082 93),(R Z5314 u84 84),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1789,(R (R Z5865 u63 63) u127 127),Z1789,Z1789⟩,⟨(R u49 Z2526 49),Z6777,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z282,Z4132,Z7780,Z282⟩,⟨(R u8 Z1213 8),(R (R (R Z5411 u63 63) u84 84) u127 127),(R u8 Z1213 8),(R u8 Z1213 8)⟩,⟨Z1969,Z6096,Z1969,Z1969⟩,⟨Z2749,Z6926,Z2749,Z2749⟩⟩,⟨⟨(R Z506 u76 76),(R Z4592 u103 103),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨Z1389,Z5554,Z1389,Z1389⟩,⟨Z2189,Z6364,Z2189,Z2189⟩,⟨(R u113 Z2927 113),Z7109,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u80 Z819 80),(R Z5170 u103 103),(R u80 Z819 80),(R u80 Z819 80)⟩,⟨(R u93 Z1534 93),Z5733,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 Z2321 109),Z6536,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u128 Z3310 128),(R Z7347 u28 28),(R u128 Z3310 128),(R u128 Z3310 128)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3651,(R Z7640 u28 28),(R u1 Z92 1)⟩,⟨Z1132,(R Z5335 u84 84),Z1132,Z1132⟩,⟨(R u40 Z1823 40),Z5982,(R u40 Z1823 40),(R u40 Z1823 40)⟩,⟨(R u113 Z2558 113),(R Z6818 u28 28),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u8 Z308 8),(R (R Z4250 u63 63) u127 127),(R u8 Z308 8),(R u8 Z308 8)⟩,⟨(R Z1251 u72 72),(R Z5456 u103 103),(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨(R u40 (R u8 Z2039 8) 40),Z6136,(R u40 (R u8 Z2039 8) 40),(R u40 (R u8 Z2039 8) 40)⟩,⟨Z2776,Z6964,Z2776,Z2776⟩⟩,⟨⟨Z557,(R (R Z4670 u63 63) u127 127),Z557,Z557⟩,⟨Z1410,(R (R Z5586 u63 63) u127 127),Z1410,Z1410⟩,⟨Z2231,(R Z6406 u28 28),Z2231,Z2231⟩,⟨Z2989,Z7156,Z2989,Z2989⟩⟩,⟨⟨Z906,(R Z5202 u84 84),Z906,Z906⟩,⟨(R u93 Z1593 93),(R (R Z5760 u63 63) u127 127),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u45 Z2339 45),Z6584,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3337,Z7494,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3760,(R Z7688 u28 28),(R u65 Z130 65)⟩,⟨Z1167,(R Z5368 u84 84),Z1167,Z1167⟩,⟨Z1846,Z6018,Z1846,Z1846⟩,⟨(R u113 Z2605 113),Z6841,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u40 (R u8 Z360 8) 40),Z4316,(R u40 (R u8 Z360 8) 40),(R u40 (R u8 Z360 8) 40)⟩,⟨(R Z1328 u28 28),(R Z5483 u103 103),(R Z1328 u28 28),(R Z1328 u28 28)⟩,⟨(R u109 Z2122 109),(R Z6190 u28 28),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2820,Z7016,Z2820,Z2820⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z5073 u84 84),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1486 93),Z5643,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u60 Z2250 60),(R Z6451 u28 28),(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨(R (R Z3046 u124 124) u127 127),(R Z7227 u28 28),(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨Z958,Z5238,Z958,Z958⟩,⟨(R u128 (R u80 Z1652 80) 128),(R Z5790 u103 103),(R u128 (R u80 Z1652 80) 128),(R u128 (R u80 Z1652 80) 128)⟩,⟨(R u45 Z2397 45),Z6676,(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3462,(R Z7515 u28 28),Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3553,Z7559,(R u65 Z32 65)⟩,⟨Z1002,(R (R (R Z5291 u63 63) u103 103) u127 127),Z1002,Z1002⟩,⟨Z1755,(R (R (R Z5834 u63 63) u103 103) u127 127),Z1755,Z1755⟩,⟨(R u113 Z2513 113),(R Z6737 u28 28),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3866,(R Z7728 u28 28),(R u65 Z233 65)⟩,⟨Z1199,(R (R Z5393 u84 84) u103 103),Z1199,Z1199⟩,⟨(R u109 Z1917 109),Z6066,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u49 Z2682 49),Z6892,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u12 Z471 12),Z4538,(R u12 Z471 12),(R u12 Z471 12)⟩,⟨Z1356,Z5537,Z1356,Z1356⟩,⟨Z2176,Z6272,Z2176,Z2176⟩,⟨Z2870,Z7088,Z2870,Z2870⟩⟩,⟨⟨(R Z747 u16 16),Z5141,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u29 Z1506 29),(R (R Z5704 u63 63) u127 127),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 Z2302 45),(R Z6500 u28 28),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R Z3179 u64 64),Z7316,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3619,Z7613,(R u65 Z65 65)⟩,⟨Z1095,(R (R Z5319 u84 84) u103 103),Z1095,Z1095⟩,⟨Z1801,Z5954,Z1801,Z1801⟩,⟨(R u49 Z2530 49),Z6796,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z292,Z4162,Z7819,Z292⟩,⟨(R u8 Z1217 8),Z5422,(R u8 Z1217 8),(R u8 Z1217 8)⟩,⟨(R Z1973 u104 104),Z6116,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨Z2757,(R Z6948 u28 28),Z2757,Z2757⟩⟩,⟨⟨(R Z511 u76 76),(R (R Z4618 u63 63) u127 127),(R Z511 u76 76),(R Z511 u76 76)⟩,⟨Z1393,(R Z5560 u103 103),Z1393,Z1393⟩,⟨Z2209,Z6376,Z2209,Z2209⟩,⟨(R u113 Z2939 113),(R Z7119 u28 28),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u80 (R (R Z828 u72 72) u76 76) 80),(R (R Z5177 u63 63) u127 127),(R u80 (R (R Z828 u72 72) u76 76) 80),(R u80 (R (R Z828 u72 72) u76 76) 80)⟩,⟨Z1553,Z5739,Z1553,Z1553⟩,⟨(R u109 Z2325 109),Z6548,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u128 (R (R Z3315 u124 124) u127 127) 128),(R Z7351 u28 28),(R u128 (R (R Z3315 u124 124) u127 127) 128),(R u128 (R (R Z3315 u124 124) u127 127) 128)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3708,Z7654,(R u1 Z102 1)⟩,⟨Z1137,(R Z5342 u84 84),Z1137,Z1137⟩,⟨Z1827,Z5990,Z1827,Z1827⟩,⟨(R u49 Z2577 49),Z6823,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z340,(R Z4270 u84 84),Z340,Z340⟩,⟨(R u29 Z1255 29),Z5462,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u40 (R u8 Z2045 8) 40),Z6150,(R u40 (R u8 Z2045 8) 40),(R u40 (R u8 Z2045 8) 40)⟩,⟨Z2780,Z6978,Z2780,Z2780⟩⟩,⟨⟨(R Z561 u76 76),(R (R Z4707 u63 63) u127 127),(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R (R Z1460 u76 76) u84 84),Z5603,(R (R Z1460 u76 76) u84 84),(R (R Z1460 u76 76) u84 84)⟩,⟨Z2235,Z6416,Z2235,Z2235⟩,⟨(R Z2993 u124 124),Z7176,(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨Z927,(R (R (R Z5207 u63 63) u84 84) u127 127),Z927,Z927⟩,⟨(R (R (R Z1629 u16 16) u28 28) u64 64),(R Z5764 u103 103),(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R (R Z1629 u16 16) u28 28) u64 64)⟩,⟨(R u109 Z2359 109),Z6596,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3395,Z7499,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u12 (R u8 Z152 8) 12),Z3765,(R Z7695 u28 28),(R u12 (R u8 Z152 8) 12)⟩,⟨Z1179,(R Z5373 u84 84),Z1179,Z1179⟩,⟨Z1853,Z6030,Z1853,Z1853⟩,⟨(R u113 Z2615 113),Z6850,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u40 (R u8 Z369 8) 40),Z4336,(R u40 (R u8 Z369 8) 40),(R u40 (R u8 Z369 8) 40)⟩,⟨Z1335,(R (R Z5493 u63 63) u127 127),Z1335,Z1335⟩,⟨Z2145,Z6210,Z2145,Z2145⟩,⟨(R (R Z2837 u103 103) u127 127),Z7029,(R (R Z2837 u103 103) u127 127),(R (R Z2837 u103 103) u127 127)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z5080 u84 84) u103 103),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1490 93),(R (R Z5662 u63 63) u127 127),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u12 Z2255 12),Z6458,(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨(R (R Z3050 u124 124) u127 127),(R Z7241 u28 28),(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩,⟨⟨Z979,Z5248,Z979,Z979⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R (R Z5795 u63 63) u103 103) u127 127),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2435,Z6683,Z2435,Z2435⟩,⟨Z3488,(R Z7519 u28 28),Z3488,Z3488⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3498,Z7532,(R u65 Z20 65)⟩,⟨(R Z984 u84 84),(R (R Z5257 u63 63) u127 127),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1712,(R (R Z5810 u63 63) u127 127),Z1712,Z1712⟩,⟨(R u128 (R u80 Z2477 80) 128),Z6713,(R u128 (R u80 Z2477 80) 128),(R u128 (R u80 Z2477 80) 128)⟩⟩,⟨⟨(R (R (R Z188 u72 72) u76 76) u84 84),Z3817,(R Z7712 u28 28),(R (R (R Z188 u72 72) u76 76) u84 84)⟩,⟨Z1184,(R Z5380 u84 84),Z1184,Z1184⟩,⟨Z1864,Z6048,Z1864,Z1864⟩,⟨(R u60 Z2645 60),Z6867,(R u60 Z2645 60),(R u60 Z2645 60)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4366 u63 63) u127 127),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1343,(R (R Z5505 u63 63) u127 127),Z1343,Z1343⟩,⟨Z2156,Z6228,Z2156,Z2156⟩,⟨(R u40 Z2843 40),Z7056,(R u40 Z2843 40),(R u40 Z2843 40)⟩⟩,⟨⟨(R Z694 u16 16),Z5093,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u93 Z1495 93),(R (R Z5679 u63 63) u127 127),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨Z2270,Z6472,Z2270,Z2270⟩,⟨(R u60 Z3066 60),Z7252,(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3572,Z7572,(R u1 Z38 1)⟩,⟨(R Z1014 u28 28),(R (R Z5302 u63 63) u127 127),(R Z1014 u28 28),(R Z1014 u28 28)⟩,⟨Z1762,Z5845,Z1762,Z1762⟩,⟨(R u113 Z2518 113),(R Z6753 u28 28),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z255,Z3876,Z7748,Z255⟩,⟨(R u8 Z1204 8),(R Z5401 u84 84),(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨(R u40 Z1940 40),Z6080,(R u40 Z1940 40),(R u40 Z1940 40)⟩,⟨(R u113 Z2719 113),(R Z6906 u28 28),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z491,Z4554,Z491,Z491⟩,⟨Z1375,(R Z5543 u103 103),Z1375,Z1375⟩,⟨Z2182,Z6350,Z2182,Z2182⟩,⟨Z2879,Z7093,Z2879,Z2879⟩⟩,⟨⟨(R u80 Z758 80),(R (R Z5156 u63 63) u127 127),(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u93 Z1527 93),Z5720,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2314 109),(R Z6514 u28 28),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u128 Z3195 128),(R Z7332 u28 28),(R u128 Z3195 128),(R u128 Z3195 128)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3637,Z7625,(R u65 Z70 65)⟩,⟨Z1116,(R Z5325 u84 84),Z1116,Z1116⟩,⟨Z1815,Z5964,Z1815,Z1815⟩,⟨(R u113 Z2551 113),Z6806,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R Z297 u72 72),(R (R Z4187 u63 63) u127 127),Z7835,(R Z297 u72 72)⟩,⟨Z1223,Z5433,Z1223,Z1223⟩,⟨(R u40 Z1984 40),(R Z6125 u28 28),(R u40 Z1984 40),(R u40 Z1984 40)⟩,⟨Z2769,Z6954,Z2769,Z2769⟩⟩,⟨⟨(R u12 Z522 12),(R Z4627 u103 103),(R u12 Z522 12),(R u12 Z522 12)⟩,⟨Z1401,(R (R Z5571 u63 63) u127 127),Z1401,Z1401⟩,⟨Z2220,Z6386,Z2220,Z2220⟩,⟨(R u60 Z2958 60),(R Z7126 u28 28),(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z5189 u63 63) u127 127),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u29 Z1565 29),(R (R Z5749 u63 63) u127 127),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u45 Z2331 45),Z6560,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3320,Z7364,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3733,Z7670,(R u65 Z117 65)⟩,⟨Z1145,(R (R (R Z5351 u63 63) u84 84) u127 127),Z1145,Z1145⟩,⟨Z1832,Z6004,Z1832,Z1832⟩,⟨(R u49 Z2588 49),(R Z6832 u28 28),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),(R Z4288 u84 84),(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨(R u93 Z1287 93),(R (R Z5472 u63 63) u127 127),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u40 Z2051 40),Z6162,(R u40 Z2051 40),(R u40 Z2051 40)⟩,⟨Z2785,(R Z6987 u28 28),Z2785,Z2785⟩⟩,⟨⟨(R u12 Z569 12),(R (R Z4731 u63 63) u127 127),(R u12 Z569 12),(R u12 Z569 12)⟩,⟨(R u29 Z1468 29),Z5618,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2240,Z6432,Z2240,Z2240⟩,⟨(R Z2998 u124 124),Z7205,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨(R Z933 u84 84),(R Z5227 u103 103),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u128 Z1639 128),(R (R Z5773 u63 63) u127 127),(R u128 Z1639 128),(R u128 Z1639 128)⟩,⟨(R u109 Z2364 109),Z6644,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3451,Z7506,Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3506,Z7537,(R u65 Z24 65)⟩,⟨Z990,(R (R Z5276 u63 63) u127 127),Z990,Z990⟩,⟨Z1736,(R Z5819 u103 103),Z1736,Z1736⟩,⟨(R u113 Z2506 113),(R Z6720 u28 28),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R (R (R Z192 u72 72) u76 76) u84 84),Z3824,(R Z7716 u28 28),(R (R (R Z192 u72 72) u76 76) u84 84)⟩,⟨Z1192,(R Z5385 u84 84),Z1192,Z1192⟩,⟨Z1868,Z6056,Z1868,Z1868⟩,⟨Z2660,Z6872,Z2660,Z2660⟩⟩,⟨⟨(R u65 Z447 65),Z4442,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1347,(R (R Z5520 u63 63) u127 127),Z1347,Z1347⟩,⟨Z2160,(R Z6249 u28 28),Z2160,Z2160⟩,⟨(R u40 Z2850 40),Z7062,(R u40 Z2850 40),(R u40 Z2850 40)⟩⟩,⟨⟨(R u80 Z710 80),Z5110,(R u80 Z710 80),(R u80 Z710 80)⟩,⟨(R u93 Z1499 93),(R (R (R Z5686 u63 63) u103 103) u127 127),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R (R Z2292 u76 76) u124 124),Z6480,(R (R Z2292 u76 76) u124 124),(R (R Z2292 u76 76) u124 124)⟩,⟨(R (R u60 (R Z3078 u28 28) 60) u64 64),Z7307,(R (R u60 (R Z3078 u28 28) 60) u64 64),(R (R u60 (R Z3078 u28 28) 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3593,(R Z7582 u28 28),(R u1 Z42 1)⟩,⟨(R u93 Z1070 93),(R (R Z5309 u63 63) u127 127),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1786,(R (R Z5856 u63 63) u127 127),Z1786,Z1786⟩,⟨(R u49 Z2523 49),Z6772,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u8 Z263 8),Z3881,Z7761,(R u8 Z263 8)⟩,⟨(R u8 Z1209 8),(R (R (R Z5407 u63 63) u84 84) u127 127),(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨Z1960,Z6088,Z1960,Z1960⟩,⟨Z2734,Z6920,Z2734,Z2734⟩⟩,⟨⟨Z503,(R (R Z4587 u63 63) u127 127),Z503,Z503⟩,⟨(R Z1381 u28 28),(R Z5551 u103 103),(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨Z2186,(R Z6358 u28 28),Z2186,Z2186⟩,⟨(R u49 Z2895 49),Z7101,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u80 Z806 80),(R (R Z5164 u63 63) u127 127),(R u80 Z806 80),(R u80 Z806 80)⟩,⟨(R u93 Z1531 93),(R Z5728 u103 103),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2318 109),(R Z6526 u28 28),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u128 Z3304 128),(R Z7343 u28 28),(R u128 Z3304 128),(R u128 Z3304 128)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3644,(R Z7637 u28 28),(R u1 Z89 1)⟩,⟨Z1124,(R (R Z5332 u84 84) u103 103),Z1124,Z1124⟩,⟨Z1820,Z5976,Z1820,Z1820⟩,⟨(R u113 Z2555 113),Z6812,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u8 Z302 8),Z4218,(R u8 Z302 8),(R u8 Z302 8)⟩,⟨Z1242,(R (R Z5442 u63 63) u127 127),Z1242,Z1242⟩,⟨(R u40 (R u8 Z2034 8) 40),Z6130,(R u40 (R u8 Z2034 8) 40),(R u40 (R u8 Z2034 8) 40)⟩,⟨Z2773,Z6959,Z2773,Z2773⟩⟩,⟨⟨Z554,(R (R (R Z4646 u63 63) u103 103) u127 127),Z554,Z554⟩,⟨Z1407,Z5577,Z1407,Z1407⟩,⟨Z2225,Z6396,Z2225,Z2225⟩,⟨Z2978,Z7143,Z2978,Z2978⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5198 u84 84),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1582 93),Z5756,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u45 Z2336 45),Z6578,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3328,(R Z7490 u28 28),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3756,Z7675,(R u65 Z127 65)⟩,⟨Z1154,(R Z5364 u84 84),Z1154,Z1154⟩,⟨(R u40 Z1836 40),Z6012,(R u40 Z1836 40),(R u40 Z1836 40)⟩,⟨(R u113 Z2602 113),(R Z6836 u28 28),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u8 Z356 8),(R Z4308 u84 84),(R u8 Z356 8),(R u8 Z356 8)⟩,⟨Z1304,Z5479,Z1304,Z1304⟩,⟨(R u109 Z2115 109),Z6184,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R Z2809 u63 63),Z6994,(R Z2809 u63 63),(R Z2809 u63 63)⟩⟩,⟨⟨(R (R (R u12 Z588 12) u16 16) u28 28),Z5069,(R (R (R u12 Z588 12) u16 16) u28 28),(R (R (R u12 Z588 12) u16 16) u28 28)⟩,⟨(R u29 Z1483 29),Z5633,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u12 Z2246 12),Z6444,(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨(R Z3025 u63 63),Z7211,(R Z3025 u63 63),(R Z3025 u63 63)⟩⟩,⟨⟨Z942,Z5231,Z942,Z942⟩,⟨(R u80 Z1649 80),(R (R Z5782 u63 63) u127 127),(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u45 Z2386 45),Z6660,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3456,Z7510,Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3531,Z7552,(R u65 Z28 65)⟩,⟨Z996,(R Z5286 u103 103),Z996,Z996⟩,⟨Z1751,(R (R (R Z5827 u63 63) u103 103) u127 127),Z1751,Z1751⟩,⟨(R u113 Z2510 113),Z6734,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3860,(R Z7721 u28 28),(R u65 Z226 65)⟩,⟨Z1196,(R (R Z5390 u84 84) u103 103),Z1196,Z1196⟩,⟨(R u45 Z1885 45),(R Z6060 u28 28),(R u45 Z1885 45),(R u45 Z1885 45)⟩,⟨(R (R Z2678 u84 84) u124 124),Z6887,(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩⟩,⟨⟨(R u12 Z460 12),(R (R Z4511 u63 63) u127 127),(R u12 Z460 12),(R u12 Z460 12)⟩,⟨Z1353,(R (R Z5531 u63 63) u127 127),Z1353,Z1353⟩,⟨Z2170,Z6260,Z2170,Z2170⟩,⟨(R u40 Z2859 40),(R Z7084 u28 28),(R u40 Z2859 40),(R u40 Z2859 40)⟩⟩,⟨⟨Z724,Z5122,Z724,Z724⟩,⟨(R u29 Z1503 29),Z5700,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u45 Z2298 45),Z6488,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7311,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3616,(R Z7586 u28 28),(R u65 Z62 65)⟩,⟨(R u93 Z1083 93),(R Z5316 u84 84),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1791,(R (R Z5868 u63 63) u127 127),Z1791,Z1791⟩,⟨(R u49 Z2527 49),Z6793,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z283,Z4138,Z7783,Z283⟩,⟨Z1214,(R (R (R Z5414 u63 63) u84 84) u127 127),Z1214,Z1214⟩,⟨Z1970,Z6106,Z1970,Z1970⟩,⟨Z2750,Z6930,Z2750,Z2750⟩⟩,⟨⟨(R Z507 u76 76),Z4596,(R Z507 u76 76),(R Z507 u76 76)⟩,⟨Z1390,Z5555,Z1390,Z1390⟩,⟨Z2197,Z6366,Z2197,Z2197⟩,⟨(R u113 Z2928 113),Z7111,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u80 (R (R Z824 u72 72) u76 76) 80),(R (R (R Z5171 u63 63) u103 103) u127 127),(R u80 (R (R Z824 u72 72) u76 76) 80),(R u80 (R (R Z824 u72 72) u76 76) 80)⟩,⟨(R u93 Z1535 93),Z5734,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 Z2322 109),Z6542,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u128 (R (R Z3311 u124 124) u127 127) 128),(R Z7348 u28 28),(R u128 (R (R Z3311 u124 124) u127 127) 128),(R u128 (R (R Z3311 u124 124) u127 127) 128)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3689,(R Z7641 u28 28),(R u1 Z99 1)⟩,⟨Z1133,(R Z5336 u84 84),Z1133,Z1133⟩,⟨(R u40 Z1824 40),Z5984,(R u40 Z1824 40),(R u40 Z1824 40)⟩,⟨Z2574,Z6819,Z2574,Z2574⟩⟩,⟨⟨(R u8 Z309 8),(R (R Z4251 u63 63) u127 127),(R u8 Z309 8),(R u8 Z309 8)⟩,⟨(R (R Z1252 u72 72) u84 84),Z5457,(R (R Z1252 u72 72) u84 84),(R (R Z1252 u72 72) u84 84)⟩,⟨(R u40 (R u8 Z2040 8) 40),Z6144,(R u40 (R u8 Z2040 8) 40),(R u40 (R u8 Z2040 8) 40)⟩,⟨Z2777,(R Z6971 u28 28),Z2777,Z2777⟩⟩,⟨⟨Z558,(R (R Z4671 u63 63) u127 127),Z558,Z558⟩,⟨Z1411,Z5599,Z1411,Z1411⟩,⟨Z2232,(R Z6408 u28 28),Z2232,Z2232⟩,⟨Z2990,Z7158,Z2990,Z2990⟩⟩,⟨⟨Z907,(R Z5203 u84 84),Z907,Z907⟩,⟨Z1606,(R Z5761 u103 103),Z1606,Z1606⟩,⟨(R u109 Z2356 109),Z6586,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3339,Z7495,Z3339,Z3339⟩⟩⟩,⟨⟨⟨Z139,Z3762,(R Z7690 u28 28),Z139⟩,⟨Z1169,(R Z5369 u84 84),Z1169,Z1169⟩,⟨Z1847,Z6020,Z1847,Z1847⟩,⟨(R u113 Z2612 113),Z6842,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u40 (R u8 Z363 8) 40),Z4318,(R u40 (R u8 Z363 8) 40),(R u40 (R u8 Z363 8) 40)⟩,⟨(R Z1329 u28 28),(R Z5484 u103 103),(R Z1329 u28 28),(R Z1329 u28 28)⟩,⟨(R u109 Z2128 109),(R Z6192 u28 28),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R (R Z2834 u103 103) u127 127),Z7017,(R (R Z2834 u103 103) u127 127),(R (R Z2834 u103 103) u127 127)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z5075 u84 84),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1487 93),Z5645,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u12 Z2251 12),(R Z6452 u28 28),(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨(R (R Z3047 u124 124) u127 127),Z7231,(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨Z959,Z5240,Z959,Z959⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5791 u103 103),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u109 Z2409 109),Z6680,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3463,(R Z7516 u28 28),Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z3559,Z7561,(R u65 Z34 65)⟩,⟨Z1005,Z5292,Z1005,Z1005⟩,⟨Z1756,(R (R (R Z5837 u63 63) u103 103) u127 127),Z1756,Z1756⟩,⟨(R u113 Z2514 113),Z6741,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3868,(R Z7730 u28 28),(R u65 Z239 65)⟩,⟨Z1200,(R (R Z5395 u84 84) u103 103),Z1200,Z1200⟩,⟨(R Z1920 u103 103),Z6068,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u49 Z2694 49),Z6894,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u12 Z472 12),Z4546,(R u12 Z472 12),(R u12 Z472 12)⟩,⟨Z1357,Z5538,Z1357,Z1357⟩,⟨Z2177,Z6276,Z2177,Z2177⟩,⟨(R u128 Z2871 128),Z7089,(R u128 Z2871 128),(R u128 Z2871 128)⟩⟩,⟨⟨(R Z748 u16 16),Z5144,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u29 Z1507 29),(R (R Z5707 u63 63) u127 127),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 Z2304 45),(R Z6506 u28 28),(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨(R Z3180 u64 64),Z7317,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3620,Z7614,(R u65 Z66 65)⟩,⟨Z1107,(R Z5320 u84 84),Z1107,Z1107⟩,⟨Z1811,Z5956,Z1811,Z1811⟩,⟨(R u49 Z2531 49),Z6799,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z293,Z4163,Z7820,Z293⟩,⟨(R u8 Z1218 8),Z5424,(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨(R Z1974 u104 104),Z6118,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2762,Z6949,Z2762,Z2762⟩⟩,⟨⟨Z512,(R (R Z4619 u63 63) u127 127),Z512,Z512⟩,⟨Z1394,(R Z5561 u103 103),Z1394,Z1394⟩,⟨Z2211,Z6378,Z2211,Z2211⟩,⟨Z2942,(R Z7121 u28 28),Z2942,Z2942⟩⟩,⟨⟨(R u80 (R (R Z829 u72 72) u76 76) 80),(R (R Z5182 u63 63) u127 127),(R u80 (R (R Z829 u72 72) u76 76) 80),(R u80 (R (R Z829 u72 72) u76 76) 80)⟩,⟨(R u29 Z1554 29),(R (R Z5742 u63 63) u127 127),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2326 109),Z6550,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u128 (R Z3316 u124 124) 128),Z7353,(R u128 (R Z3316 u124 124) 128),(R u128 (R Z3316 u124 124) 128)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3710,Z7655,(R u1 Z103 1)⟩,⟨Z1140,(R Z5343 u84 84),Z1140,Z1140⟩,⟨Z1828,Z5992,Z1828,Z1828⟩,⟨(R u49 Z2578 49),Z6825,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z343,(R Z4274 u84 84),Z343,Z343⟩,⟨(R u29 Z1261 29),(R (R Z5463 u63 63) u127 127),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R u40 (R u8 Z2046 8) 40),Z6152,(R u40 (R u8 Z2046 8) 40),(R u40 (R u8 Z2046 8) 40)⟩,⟨Z2781,(R Z6982 u28 28),Z2781,Z2781⟩⟩,⟨⟨(R Z562 u76 76),(R (R Z4708 u63 63) u127 127),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R (R Z1462 u76 76) u124 124),Z5606,(R (R Z1462 u76 76) u124 124),(R (R Z1462 u76 76) u124 124)⟩,⟨Z2236,Z6424,Z2236,Z2236⟩,⟨(R Z2994 u124 124),(R Z7177 u28 28),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨Z929,Z5213,Z929,Z929⟩,⟨(R (R Z1630 u16 16) u64 64),(R Z5766 u103 103),(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R u109 Z2360 109),Z6630,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3432,(R Z7501 u28 28),Z3432,Z3432⟩⟩⟩,⟨⟨⟨Z157,Z3773,(R Z7698 u28 28),Z157⟩,⟨Z1180,(R (R Z5374 u84 84) u103 103),Z1180,Z1180⟩,⟨Z1854,Z6034,Z1854,Z1854⟩,⟨(R u113 Z2616 113),Z6863,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u40 (R u8 Z372 8) 40),(R Z4338 u103 103),(R u40 (R u8 Z372 8) 40),(R u40 (R u8 Z372 8) 40)⟩,⟨Z1336,(R (R Z5498 u63 63) u127 127),Z1336,Z1336⟩,⟨Z2150,Z6212,Z2150,Z2150⟩,⟨(R (R Z2838 u103 103) u127 127),Z7039,(R (R Z2838 u103 103) u127 127),(R (R Z2838 u103 103) u127 127)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z5081 u84 84),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1491 93),Z5666,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u60 (R u12 Z2258 12) 60),Z6460,(R u60 (R u12 Z2258 12) 60),(R u60 (R u12 Z2258 12) 60)⟩,⟨(R Z3051 u127 127),(R Z7242 u28 28),(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨Z980,Z5249,Z980,Z980⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5797,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R (R Z2458 u16 16) u64 64),Z6684,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3489,(R Z7520 u28 28),Z3489,Z3489⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37672 ok37672)
