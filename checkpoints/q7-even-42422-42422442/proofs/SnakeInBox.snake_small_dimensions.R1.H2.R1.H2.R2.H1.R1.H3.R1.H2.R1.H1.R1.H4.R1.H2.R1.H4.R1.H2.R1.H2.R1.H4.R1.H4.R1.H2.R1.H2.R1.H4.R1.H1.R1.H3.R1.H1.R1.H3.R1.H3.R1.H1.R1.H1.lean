import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1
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
private def s27181 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3514795) (lf 57349) (lf 57349)) (node (lf 101716168335497) (lf 8855337967672552390696) (lf 101716168335497) (lf 101716168335497)) (node (lf 119311039013061) (lf 1044949473161969744) (lf 119311039013061) (lf 119311039013061)) (lf 7584161893)) (node (node (lf 4899086345) (lf 11275624488) (lf 4899086345) (lf 4899086345)) (node (lf 1482805) (lf 9298023803242437673012) (lf 1482805) (lf 1482805)) (node (lf 1071978771065159822) (lf 972868788372684812) (lf 1071978771065159822) (lf 1071978771065159822)) (lf 16175194287)) (node (node (lf 12013707411) (lf 95663149137936) (lf 12013707411) (lf 12013707411)) (node (lf 105565532897460) (lf 15033172052) (lf 105565532897460) (lf 105565532897460)) (node (lf 9076770979996205891734) (lf 972878684648570902) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 206716105818168)) (node (node (lf 105014031999119) (lf 123151745450012) (lf 105014031999119) (lf 105014031999119)) (node (lf 12953575609) (lf 1130537656955863062) (lf 12953575609) (lf 12953575609)) (node (lf 15101272273) (lf 1062968271664152632) (lf 15101272273) (lf 15101272273)) (lf 3440927))) (node (node (node (lf 1597587) (lf 3252619) (lf 1597587) (lf 1597587)) (node (lf 11611234443) (lf 131952670539816) (lf 11611234443) (lf 11611234443)) (node (lf 1663051) (lf 1130538762373087342) (lf 1663051) (lf 1663051)) (lf 1080992019110232232)) (node (node (lf 11476787339) (lf 900819991971561526) (lf 11476787339) (lf 11476787339)) (node (lf 6936804533563976614036) (lf 123157382692916) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 12396716465226405969936) (lf 1098997065730392076) (lf 12396716465226405969936) (lf 12396716465226405969936)) (lf 132507192074449)) (node (node (lf 12080816274) (lf 112155823800336) (lf 12080816274) (lf 12080816274)) (node (lf 1564851) (lf 1130494775062216712) (lf 1564851) (lf 1564851)) (node (lf 1810643) (lf 135250937036836) (lf 1810643) (lf 1810643)) (lf 16980484285)) (node (node (lf 88253503491431971867082756) (lf 94568603549726) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 97926681115941660810297348) (lf 12349300792) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1925315) (lf 972891882009526342) (lf 1925315) (lf 1925315)) (lf 3457325))) (node (node (node (lf 11074117765) (lf 92369915805712) (lf 11074117765) (lf 11074117765)) (node (lf 130303739076749) (lf 112161729380396) (lf 130303739076749) (lf 130303739076749)) (node (lf 100344827939109294114897932) (lf 972868788104249352) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 110016382146554406048989228)) (node (node (lf 112159649513604) (lf 138549404860500) (lf 112159649513604) (lf 112159649513604)) (node (lf 135802102669463) (lf 9298077853035035983936) (lf 135802102669463) (lf 135802102669463)) (node (lf 7718215763) (lf 7674521155976508391444) (lf 7718215763) (lf 7718215763)) (lf 7852679253)) (node (node (lf 118209782145159) (lf 918826688060915740) (lf 118209782145159) (lf 118209782145159)) (node (lf 4094074925) (lf 1130494775330652172) (lf 4094074925) (lf 4094074925)) (node (lf 8389402717) (lf 129754720993336) (lf 8389402717) (lf 8389402717)) (lf 3326211)) (node (node (lf 8412526040113556504708) (lf 9298167906335885885470) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 15503794375) (lf 16846274670) (lf 15503794375) (lf 15503794375)) (lf 15638241477) (lf 3195205))) (node (node (node (lf 4765048839) (lf 112163272884252) (lf 4765048839) (lf 4765048839)) (node (lf 131403384938639) (lf 9298077843139431333934) (lf 131403384938639) (lf 131403384938639)) (node (lf 8707854109071898083468) (lf 7674737322161552801800) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 139104127393965)) (node (node (lf 10671480967) (lf 105557411463184) (lf 10671480967) (lf 10671480967)) (node (lf 3825655861) (lf 9298167929425630068808) (lf 3825655861) (lf 3825655861)) (node (lf 12618104422856248672278) (lf 9076680871163843870740) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 2023543)) (node (node (lf 253979) (lf 1135006070465789980) (lf 253979) (lf 253979)) (node (lf 4228309039) (lf 138003206012948) (lf 4228309039) (lf 4228309039)) (node (lf 15101321375) (lf 129757942218856) (lf 15101321375) (lf 15101321375)) (lf 3408145)) (node (node (lf 8486322024707295297670) (lf 95668786282536) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 44535120437257) (lf 118760410406980) (lf 44535120437257) (lf 44535120437257)) (lf 7986798663) (lf 3178833)))) (node (node (node (node (lf 1138821) (lf 3309923) (lf 1138821) (lf 1138821)) (node (lf 128105521160357) (lf 8265060171711282511912) (lf 128105521160357) (lf 128105521160357)) (node (lf 119310502109321) (lf 1130538760359821392) (lf 119310502109321) (lf 119310502109321)) (lf 108807456308923179341512744)) (node (node (lf 110512261111943) (lf 864785690951942188) (lf 110512261111943) (lf 110512261111943)) (node (lf 64324987297813) (lf 9298059832039456702516) (lf 64324987297813) (lf 64324987297813)) (node (lf 53331750395977) (lf 127552744914956) (lf 53331750395977) (lf 53331750395977)) (lf 1974385)) (node (node (lf 14161436819) (lf 98961684070416) (lf 14161436819) (lf 14161436819)) (node (lf 516157) (lf 8855446079352376918102) (lf 516157) (lf 516157)) (node (lf 15034163414) (lf 8707908120375079010326) (lf 15034163414) (lf 15034163414)) (lf 2072827)) (node (node (lf 1835166) (lf 14362001436) (lf 1835166) (lf 1835166)) (node (lf 565315) (lf 882795697320525860) (lf 565315) (lf 565315)) (node (lf 843877) (lf 8781695115361749106744) (lf 843877) (lf 843877)) (lf 3227941))) (node (node (node (lf 1409359877) (lf 3539321) (lf 1409359877) (lf 1409359877)) (node (lf 8633859947400709554314) (lf 7084360466799689891884) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1679563) (lf 78074452492296) (lf 1679563) (lf 1679563)) (lf 15906726091)) (node (node (lf 15944059559947) (lf 1080969474624847936) (lf 15944059559947) (lf 15944059559947)) (node (lf 9002857884217955877012) (lf 105565330604086) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 15101206733) (lf 972859992413749262) (lf 15101206733) (lf 15101206733)) (lf 16175177937)) (node (node (lf 1237015) (lf 138546787287056) (lf 1237015) (lf 1237015)) (node (lf 1466539) (lf 1130511267736879112) (lf 1466539) (lf 1466539)) (node (lf 1827027) (lf 101166210285606) (lf 1827027) (lf 1827027)) (lf 16980385985)) (node (node (lf 99517413531813) (lf 810734799982854174) (lf 99517413531813) (lf 99517413531813)) (node (lf 125907571875973) (lf 16845930564) (lf 125907571875973) (lf 125907571875973)) (node (lf 8929278100447367282850) (lf 1062968272603676742) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3359031))) (node (node (node (lf 13221798021) (lf 109964249595920) (lf 13221798021) (lf 13221798021)) (node (lf 1062952877763674252) (lf 117659287601196) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 121510062301381) (lf 127552476479496) (lf 121510062301381) (lf 121510062301381)) (lf 139104127639757)) (node (node (lf 112161729912964) (lf 14362001475) (lf 112161729912964) (lf 112161729912964)) (node (lf 105015642742935) (lf 117660629778496) (lf 105015642742935) (lf 105015642742935)) (node (lf 16309182611) (lf 7674593213570546450452) (lf 16309182611) (lf 16309182611)) (lf 7852564565)) (node (node (lf 963870385950048390) (lf 900814488306286620) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 8389107757) (lf 1130531059214909452) (lf 8389107757) (lf 8389107757)) (node (lf 8389369933) (lf 14497120324) (lf 8389369933) (lf 8389369933)) (lf 3514795)) (node (node (lf 88859811120682653817520134) (lf 138549069316126) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 15503909063) (lf 16846340214) (lf 15503909063) (lf 15503909063)) (lf 15906676901) (lf 3342661))) (node (node (node (lf 13355786375) (lf 286748) (lf 13355786375) (lf 13355786375)) (node (lf 1071961176664260750) (lf 1135002771931168814) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 16040730823) (lf 8560226073697495678984) (lf 16040730823) (lf 16040730823)) (lf 9298240007368015970476)) (node (node (lf 9346855575561) (lf 10603446288) (lf 9346855575561) (lf 9346855575561)) (node (lf 4362543157) (lf 1135019264605585484) (lf 4362543157) (lf 4362543157)) (node (lf 122610110881991) (lf 9002947938064399990804) (lf 122610110881991) (lf 122610110881991)) (lf 135805995245751)) (node (node (lf 10478020865789331144716) (lf 105558753935388) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 12953575599) (lf 1130534358286712852) (lf 12953575599) (lf 12953575599)) (node (lf 1843297) (lf 135255768875116) (lf 1843297) (lf 1843297)) (lf 3375385)) (node (node (lf 57727112241189) (lf 810740297540993064) (lf 57727112241189) (lf 57727112241189)) (node (lf 12101532530700077023240) (lf 1130533261996294212) (lf 12101532530700077023240) (lf 12101532530700077023240)) (lf 16577798375) (lf 3391829)))) (node (node (node (node (lf 1138823) (lf 3309929) (lf 1138823) (lf 1138823)) (node (lf 1044936279962468516) (lf 1008898681950863400) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 128107132035209) (lf 138005085618292) (lf 128107132035209) (lf 128107132035209)) (lf 132506789388489)) (node (node (lf 900812293645844612) (lf 11543085091) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 99517816152213) (lf 9298077846437966217268) (lf 99517816152213) (lf 99517816152213)) (node (lf 53331750395921) (lf 972885281047347212) (lf 53331750395921) (lf 53331750395921)) (lf 62129722695761)) (node (node (lf 1946329093) (lf 105558753935376) (lf 1946329093) (lf 1946329093)) (node (lf 516147) (lf 138552827412566) (lf 516147) (lf 516147)) (node (lf 778333) (lf 107763145932836) (lf 778333) (lf 778333)) (lf 14020088513050675347548)) (node (node (lf 1835200) (lf 1135039055815114780) (lf 1835200) (lf 1835200)) (node (lf 1614019) (lf 1130511269750145062) (lf 1614019) (lf 1614019)) (node (lf 1990885) (lf 8560181070686570725444) (lf 1990885) (lf 1990885)) (lf 3162407))) (node (node (node (lf 4630618117) (lf 3391869) (lf 4630618117) (lf 4630618117)) (node (lf 11068532865973856059428) (lf 98967589650476) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 1663115) (lf 6124994647185017716744) (lf 1663115) (lf 1663115)) (lf 15772246187)) (node (node (lf 24740957921293) (lf 12885450816) (lf 24740957921293) (lf 24740957921293)) (node (lf 65424767508519) (lf 12214501430) (lf 65424767508519) (lf 65424767508519)) (node (lf 16175079633) (lf 101164599672846) (lf 16175079633) (lf 16175079633)) (lf 16577896691)) (node (node (lf 5838921751) (lf 15033171984) (lf 5838921751) (lf 5838921751)) (node (lf 2056363) (lf 138003205914632) (lf 2056363) (lf 2056363)) (node (lf 1728715) (lf 134151559610406) (lf 1728715) (lf 1728715)) (lf 16913268928)) (node (node (lf 125906229469349) (lf 8855256897381701435422) (lf 125906229469349) (lf 125906229469349)) (node (lf 1026930679425286276) (lf 16846028880) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7047258181) (lf 1098997070293794896) (lf 7047258181) (lf 7047258181)) (lf 3375425))) (node (node (node (lf 1543577607) (lf 548880) (lf 1543577607) (lf 1543577607)) (node (lf 61026049777679) (lf 138550008840236) (lf 61026049777679) (lf 61026049777679)) (node (lf 130306960629957) (lf 7674674271766769500168) (lf 130306960629957) (lf 130306960629957)) (lf 132507057823949)) (node (node (lf 25840603766799) (lf 16912449571) (lf 25840603766799) (lf 25840603766799)) (node (lf 9076653869361651925158) (lf 138551351017536) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 12544200348022960848916) (lf 134150351650836) (lf 12544200348022960848916) (lf 12544200348022960848916)) (lf 139104664576181)) (node (node (lf 3825393685) (lf 918829986595848220) (lf 3825393685) (lf 3825393685)) (node (lf 16980123837) (lf 10403037198) (lf 16980123837) (lf 16980123837)) (node (lf 16980386013) (lf 127557308317776) (lf 16980386013) (lf 16980386013)) (lf 3211529)) (node (node (lf 127005338443943) (lf 8264916056523206393896) (lf 127005338443943) (lf 127005338443943)) (node (lf 1646665) (lf 1130531062167699512) (lf 1646665) (lf 1646665)) (lf 1892455) (lf 3293511))) (node (node (node (lf 11208417415) (lf 774708756708950046) (lf 11208417415) (lf 11208417415)) (node (lf 3691421747) (lf 9298167915131978907694) (lf 3691421747) (lf 3691421747)) (node (lf 13624729743) (lf 1071975467697684488) (lf 13624729743) (lf 13624729743)) (lf 62129856929839)) (node (node (lf 1224988445433233416) (lf 918826688060915728) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 4362543145) (lf 117661435084876) (lf 4362543145) (lf 4362543145)) (node (lf 135804250415255) (lf 9003056024455457079316) (lf 135804250415255) (lf 135804250415255)) (lf 135805928128694)) (node (node (lf 85837127663780156267462668) (lf 918844280247222300) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 12819226783) (lf 10403102742) (lf 12819226783) (lf 12819226783)) (node (lf 1585320401457348688) (lf 972886383511781432) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3522841)) (node (node (lf 31338833158153) (lf 7379517376979811090472) (lf 31338833158153) (lf 31338833158153)) (node (lf 128106595147973) (lf 1130517868967493702) (lf 128106595147973) (lf 128106595147973)) (lf 16040911047) (lf 3424599)))) (node (node (node (node (lf 1204363) (lf 3342703) (lf 1204363) (lf 1204363)) (node (lf 1044936279962452104) (lf 117659019165736) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 8560226109437932765320) (lf 1130537662458789992) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 1080992019110461640)) (node (node (lf 1006739467) (lf 98966985932852) (lf 1006739467) (lf 1006739467)) (node (lf 134702591025317) (lf 12080283700) (lf 134702591025317) (lf 134702591025317)) (node (lf 62127843385361) (lf 9002947933666353479692) (lf 62127843385361) (lf 62127843385361)) (lf 1657386792527921232)) (node (node (lf 46732801187861) (lf 109956800512016) (lf 46732801187861) (lf 46732801187861)) (node (lf 1548467) (lf 138554572243056) (lf 1548467) (lf 1548467)) (node (lf 778323) (lf 127554355527716) (lf 778323) (lf 778323)) (lf 114852565098911132447113276)) (node (node (lf 1368227) (lf 8264898036627138740254) (lf 1368227) (lf 1368227)) (node (lf 1613893) (lf 1130531060959739942) (lf 1613893) (lf 1613893)) (node (lf 1990887) (lf 9002947964452679057476) (lf 1990887) (lf 1990887)) (lf 3326247))) (node (node (node (lf 10000343173) (lf 3506557) (lf 10000343173) (lf 10000343173)) (node (lf 95119232770189) (lf 109962706092076) (lf 95119232770189) (lf 95119232770189)) (node (lf 59928820162573) (lf 90169080578056) (lf 59928820162573) (lf 59928820162573)) (lf 68727060930637)) (node (node (lf 81000834017446539126980612) (lf 13422362691) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 93696104703966975552176150) (lf 123157516910646) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 132506252353737) (lf 972878684111699982) (lf 132506252353737) (lf 132506252353737)) (lf 16577880243)) (node (node (lf 118209782145171) (lf 963857187447488540) (lf 118209782145171) (lf 118209782145171)) (node (lf 4362575925) (lf 1130537656016338952) (lf 4362575925) (lf 4362575925)) (node (lf 1663131) (lf 108863999754296) (lf 1663131) (lf 1663131)) (lf 3187075)) (node (node (lf 125906229436549) (lf 112160789856286) (lf 125906229436549) (lf 125906229436549)) (node (lf 12027736542807803314182) (lf 16846225512) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 7852564549) (lf 1099005866923688040) (lf 7852564549) (lf 7852564549)) (lf 3506497))) (node (node (node (lf 2617368583) (lf 98966985670684) (lf 2617368583) (lf 2617368583)) (node (lf 96218744414351) (lf 100067235512366) (lf 96218744414351) (lf 96218744414351)) (node (lf 8117504253868195217548) (lf 7674728314962298044424) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 132507057627309)) (node (node (lf 96217938911371) (lf 92361661317136) (lf 96217938911371) (lf 96217938911371)) (node (lf 9076653868811560468630) (lf 112163608428616) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 12544308438262509764628) (lf 9002839851673342902292) (lf 12544308438262509764628) (lf 12544308438262509764628)) (lf 138554908754100)) (node (node (lf 153935386165268) (lf 11677319196) (lf 153935386165268) (lf 153935386165268)) (node (lf 1564735) (lf 10403086356) (lf 1564735) (lf 1564735)) (node (lf 6510338079) (lf 15571026024) (lf 6510338079) (lf 6510338079)) (lf 3211535)) (node (node (lf 6715398561535624495238) (lf 6715398561528040243240) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 57729796874311) (lf 891820488761327684) (lf 57729796874311) (lf 57729796874311)) (lf 7047274535) (lf 3457353))) (node (node (node (lf 1140924423) (lf 774711505823563816) (lf 1140924423) (lf 1140924423)) (node (lf 12282388627) (lf 7084369478396991160372) (lf 12282388627) (lf 12282388627)) (node (lf 16040845455) (lf 81373255860236) (lf 16040845455) (lf 16040845455)) (lf 16175194347)) (node (node (lf 1225023080250834952) (lf 783720896249823248) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 106115288719541) (lf 138552156323916) (lf 106115288719541) (lf 106115288719541)) (node (lf 135804116066455) (lf 14496743446) (lf 135804116066455) (lf 135804116066455)) (lf 7986913385)) (node (node (lf 10551960982613777399822) (lf 1080976068271767580) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1441187619047702584) (lf 138003206029334) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1843423) (lf 8707800052675719594040) (lf 1843423) (lf 1843423)) (lf 3473693)) (node (node (lf 10920940896786378424328) (lf 105564391079976) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 114912455614601) (lf 1130534361642156102) (lf 114912455614601) (lf 114912455614601)) (lf 15503777959) (lf 3408225))))) (node (node (node (node (node (lf 90119) (lf 3539297) (lf 90119) (lf 90119)) (node (lf 128105521160359) (lf 9298059825442386935848) (lf 128105521160359) (lf 128105521160359)) (node (lf 128107132035269) (lf 1130531063778312272) (lf 128107132035269) (lf 128107132035269)) (lf 7584161865)) (node (node (lf 40134926016521) (lf 783720904101576748) (lf 40134926016521) (lf 40134926016521)) (node (lf 31339638464533) (lf 105565196386356) (lf 31339638464533) (lf 31339638464533)) (node (lf 1071978771065127054) (lf 101164465455116) (lf 1071978771065127054) (lf 1071978771065127054)) (lf 16040943791)) (node (node (lf 14161191059) (lf 1135002771930857488) (lf 14161191059) (lf 14161191059)) (node (lf 101717040857256) (lf 1135039055815114836) (lf 101717040857256) (lf 101717040857256)) (node (lf 9076798002144061472918) (lf 972885281718435862) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 206716105719864)) (node (node (lf 8191210140077751713934) (lf 138546787287068) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1581247) (lf 747687708499165220) (lf 1581247) (lf 1581247)) (node (lf 15101272273) (lf 1098997068683182136) (lf 15101272273) (lf 15101272273)) (lf 3473695))) (node (node (node (lf 7158066364012550996100) (lf 3277175) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 15772000427) (lf 138549740404776) (lf 15772000427) (lf 15772000427)) (node (lf 7181279307) (lf 1130538762775740532) (lf 7181279307) (lf 7181279307)) (lf 1080992018976014504)) (node (node (lf 13624270987) (lf 13087719478) (lf 13624270987) (lf 13624270987)) (node (lf 9002857885867424759972) (lf 131953475846196) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 12396716473473078722576) (lf 1108004264985149452) (lf 12396716473473078722576) (lf 12396716473473078722576)) (lf 16175194321)) (node (node (lf 98966046916740) (lf 1080976068271767568) (lf 98966046916740) (lf 98966046916740)) (node (lf 1564843) (lf 10402988040) (lf 1564843) (lf 1564843)) (node (lf 1810635) (lf 972878685588095012) (lf 1810635) (lf 1810635)) (lf 9335178535360133824700)) (node (node (lf 88255274378863047984037892) (lf 8264925058224903012382) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 97926681115943859833552900) (lf 12349038648) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1925283) (lf 8560226107782356140102) (lf 1925283) (lf 1925283)) (lf 3359023))) (node (node (node (lf 13221601413) (lf 94568939094032) (lf 13221601413) (lf 13221601413)) (node (lf 846771849111306380) (lf 1008900880974118956) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 114912724082885) (lf 101164197019656) (lf 114912724082885) (lf 114912724082885)) (lf 139104396091627)) (node (node (lf 918828891447050372) (lf 1335380) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 100617327796375) (lf 112163071557696) (lf 100617327796375) (lf 100617327796375)) (node (lf 5704933395) (lf 972859992816402452) (lf 5704933395) (lf 5704933395)) (lf 7852679221)) (node (node (lf 819742003734659206) (lf 92364614205468) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 4094074909) (lf 10403020812) (lf 4094074909) (lf 4094074909)) (node (lf 6510321693) (lf 130854232637496) (lf 6510321693) (lf 6510321693)) (lf 3350935)) (node (node (lf 1368103) (lf 123155906297886) (lf 1368103) (lf 1368103)) (node (lf 13490512007) (lf 16375832692) (lf 13490512007) (lf 13490512007)) (lf 15638241445) (lf 3227973))) (node (node (node (lf 9597689991) (lf 10939432988) (lf 9597689991) (lf 9597689991)) (node (lf 855780147877691534) (lf 112161863598126) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 14027415751) (lf 972886380290555912) (lf 14027415751) (lf 14027415751)) (lf 9298240007368016167116)) (node (node (lf 11745222791) (lf 5637373968) (lf 11745222791) (lf 11745222791)) (node (lf 4362543159) (lf 131954818023496) (lf 4362543159) (lf 4362543159)) (node (lf 12618104422856248573974) (lf 7674737328758622568468) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 7986896983)) (node (node (lf 1302683) (lf 12080021532) (lf 1302683) (lf 1302683)) (node (lf 4228309023) (lf 1044920335634071572) (lf 4228309023) (lf 4228309023)) (node (lf 1827031) (lf 130857453863016) (lf 1827031) (lf 1827031)) (lf 3457297)) (node (node (lf 1384489) (lf 6715425583125804515368) (lf 1384489) (lf 1384489)) (node (lf 57729259970569) (lf 138003206406212) (lf 57729259970569) (lf 57729259970569)) (lf 7986798631) (lf 3211601)))) (node (node (node (node (lf 1204357) (lf 3342691) (lf 1204357) (lf 1204357)) (node (lf 128104447385737) (lf 8855355982071061905448) (lf 128104447385737) (lf 128104447385737)) (node (lf 128106595131529) (lf 127557845606504) (lf 128106595131529) (lf 128106595131529)) (lf 132506789404873)) (node (node (lf 110512261111941) (lf 900827139401121836) (lf 110512261111941) (lf 110512261111941)) (node (lf 93091568025198314593337364) (lf 109963242962996) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 62127843418185) (lf 129751768203276) (lf 62127843418185) (lf 62127843418185)) (lf 62129856946281)) (node (node (lf 7748434236364146507923) (lf 1135006070465789968) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 499763) (lf 9298167937122211463254) (lf 499763) (lf 499763)) (node (lf 14564376776) (lf 91270471270436) (lf 14564376776) (lf 14564376776)) (lf 2056435)) (node (node (lf 15033958558) (lf 1080987063388209180) (lf 15033958558) (lf 15033958558)) (node (lf 581699) (lf 1044925283906158628) (lf 581699) (lf 581699)) (node (lf 106994141370981130044981282) (lf 8781713129760258621496) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3260709))) (node (node (node (lf 2483101701) (lf 3187075) (lf 2483101701) (lf 2483101701)) (node (lf 1417261) (lf 7527082324569524437036) (lf 1417261) (lf 1417261)) (node (lf 15772262603) (lf 972855593964519432) (lf 15772262603) (lf 15772262603)) (lf 15906726059)) (node (node (lf 42332338626571) (lf 1135012670153392192) (lf 42332338626571) (lf 42332338626571)) (node (lf 9002857885867424645268) (lf 109963377180726) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 16174948557) (lf 90169483231246) (lf 16174948557) (lf 16174948557)) (lf 16175145169)) (node (node (lf 5838659603) (lf 688144) (lf 5838659603) (lf 5838659603)) (node (lf 1466523) (lf 1130512367248523272) (lf 1466523) (lf 1466523)) (node (lf 1827019) (lf 114360350015526) (lf 1827019) (lf 1827019)) (lf 16175079617)) (node (node (lf 95119098552453) (lf 9297969747952281223198) (lf 95119098552453) (lf 95119098552453)) (node (lf 1026932878649893058) (lf 13288824902) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 1876069) (lf 1044953874765250640) (lf 1876069) (lf 1876069)) (lf 3424567))) (node (node (node (lf 7231862348606289805445) (lf 112155286593552) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 8707709974640019669132) (lf 9298167914032467279916) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 130306155323589) (lf 134149546344456) (lf 130306155323589) (lf 130306155323589)) (lf 139104127639725)) (node (node (lf 1171471) (lf 15033172035) (lf 1171471) (lf 1171471)) (node (lf 135802505322663) (lf 9298167925027583557696) (lf 135802505322663) (lf 135802505322663)) (node (lf 1089988771729391762) (lf 101165002326036) (lf 1089988771729391762) (lf 1089988771729391762)) (lf 7852564533)) (node (node (lf 963870386419851398) (lf 918828887084204060) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 8389107741) (lf 1130533258238197772) (lf 8389107741) (lf 8389107741)) (node (lf 6241755165) (lf 114362497499206) (lf 6241755165) (lf 6241755165)) (lf 3547567)) (node (node (lf 88859811120685952352403462) (lf 7379472340983537303592) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 14430036103) (lf 1130511270958104632) (lf 14430036103) (lf 14430036103)) (lf 16443547845) (lf 3162439))) (node (node (node (lf 10134610055) (lf 1335324) (lf 10134610055) (lf 10134610055)) (node (lf 1071961176664227982) (lf 11677630510) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 14027382927) (lf 8707800026287440527368) (lf 14027382927) (lf 14027382927)) (lf 9298226494919463764140)) (node (node (lf 44531361898509) (lf 774711497837576208) (lf 44531361898509) (lf 44531361898509)) (node (lf 4362543157) (lf 13690896460) (lf 4362543157) (lf 4362543157)) (node (lf 122610110881943) (lf 1044953870738718740) (lf 122610110881943) (lf 122610110881943)) (lf 135805189939383)) (node (node (lf 10478164980977407000588) (lf 1080969471201902620) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 12953575583) (lf 1130537656821645332) (lf 12953575583) (lf 12953575583)) (node (lf 1585320401457348688) (lf 7305793459875714990136) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3408153)) (node (node (lf 31338833174537) (lf 8264952085320225423400) (lf 31338833174537) (lf 31338833174537)) (node (lf 12101532530700077006856) (lf 1130534361507938372) (lf 12101532530700077006856) (lf 12101532530700077006856)) (lf 15638257863) (lf 3424597)))) (node (node (node (node (lf 1204359) (lf 3244397) (lf 1204359) (lf 1204359)) (node (lf 1044928033423917192) (lf 1080956277062533160) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 128107668906121) (lf 138005219836022) (lf 128107668906121) (lf 128107668906121)) (lf 132506789388457)) (node (node (lf 900812293645844612) (lf 11544059948) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 134702322573477) (lf 112162266251316) (lf 134702322573477) (lf 134702322573477)) (node (lf 62127843418129) (lf 972891878117212172) (lf 62127843418129) (lf 62127843418129)) (lf 13577312605488510992464)) (node (node (lf 3557007381) (lf 1135012667535654928) (lf 3557007381) (lf 3557007381)) (node (lf 516139) (lf 9298240000213807661152) (lf 516139) (lf 516139)) (node (lf 761939) (lf 108862657576996) (lf 761939) (lf 761939)) (lf 14020088513050675347516)) (node (node (lf 303139) (lf 16107044892) (lf 303139) (lf 303139)) (node (lf 1630403) (lf 1130512369261789222) (lf 1630403) (lf 1630403)) (node (lf 1876163) (lf 972891881875308612) (lf 1876163) (lf 1876163)) (lf 3211559))) (node (node (node (lf 4630683653) (lf 3416479) (lf 4630683653) (lf 4630683653)) (node (lf 11068532857727317475340) (lf 8264961094718503436332) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 1679437) (lf 7305586267904576503816) (lf 1679437) (lf 1679437)) (lf 9224444023324234301610)) (node (node (lf 42333143965709) (lf 918844280247222307) (lf 42333143965709) (lf 42333143965709)) (node (lf 65424767508503) (lf 117659958689846) (lf 65424767508503) (lf 65424767508503)) (node (lf 123709085556937) (lf 114358739402766) (lf 123709085556937) (lf 123709085556937)) (lf 16443662547)) (node (node (lf 47832447049751) (lf 16107044880) (lf 47832447049751) (lf 47832447049751)) (node (lf 2056347) (lf 1044920334828765192) (lf 2056347) (lf 2056347)) (node (lf 2056403) (lf 972878685722312742) (lf 2056403) (lf 2056403)) (lf 16107962560)) (node (node (lf 99517413499013) (lf 100066161770526) (lf 99517413499013) (lf 99517413499013)) (node (lf 1026932878448541828) (lf 1769627) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 7047258149) (lf 1108004269548552272) (lf 7047258149) (lf 7047258149)) (lf 3408193))) (node (node (node (lf 2617319431) (lf 1597456) (lf 2617319431) (lf 2617319431)) (node (lf 11142112669538808283150) (lf 98967723868206) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 121509793800333) (lf 972878683709046792) (lf 121509793800333) (lf 121509793800333)) (lf 132507057823917)) (node (node (lf 9961448974183116652550) (lf 16912769148) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 9076653869361651925142) (lf 918844280784126024) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 12544308438262509879316) (lf 7231952420594004721684) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 139104664461493)) (node (node (lf 3825393673) (lf 963865983540641820) (lf 3825393673) (lf 3825393673)) (node (lf 12685058221) (lf 16845488142) (lf 12685058221) (lf 12685058221)) (node (lf 16980353229) (lf 129756331606096) (lf 16980353229) (lf 16980353229)) (lf 3293449)) (node (node (lf 127005875314855) (lf 9297933724652820332584) (lf 127005875314855) (lf 127005875314855)) (node (lf 44535120453701) (lf 1130533261190987832) (lf 44535120453701) (lf 44535120453701)) (lf 7449944167) (lf 3342663))) (node (node (node (lf 13355901063) (lf 86867056287774) (lf 13355901063) (lf 13355901063)) (node (lf 12282405043) (lf 123156980039726) (lf 12282405043) (lf 12282405043)) (node (lf 16040681615) (lf 8707908112678497615880) (lf 16040681615) (lf 16040681615)) (lf 62129856897071)) (node (node (lf 10035389073414974177288) (lf 92364614205456) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 4362543145) (lf 9298167931624653324364) (lf 4362543145) (lf 4362543145)) (node (lf 135804116164807) (lf 90170020102166) (lf 135804116164807) (lf 135804116164807)) (lf 1112522164304265398)) (node (node (lf 1302559) (lf 13422362652) (lf 1302559) (lf 1302559)) (node (lf 1581121) (lf 16845553686) (lf 1581121) (lf 1581121)) (node (lf 193520556818512) (lf 8560181064089500958776) (lf 193520556818512) (lf 193520556818512)) (lf 3375389)) (node (node (lf 57728185999397) (lf 7527091329569755938856) (lf 57728185999397) (lf 57728185999397)) (node (lf 110514274869385) (lf 138003206422598) (lf 110514274869385) (lf 110514274869385)) (lf 16040911015) (lf 3391835)))) (node (node (node (node (lf 1335435) (lf 3441009) (lf 1335435) (lf 1335435)) (node (lf 1400875) (lf 8855446054063609479208) (lf 1400875) (lf 1400875)) (node (lf 8560262138234951729288) (lf 1130538761970434152) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 1080992019110461608)) (node (node (lf 9597722763) (lf 1135006073083625524) (lf 9597722763) (lf 9597722763)) (node (lf 134702591025301) (lf 8265105214304626065460) (lf 134702591025301) (lf 134702591025301)) (node (lf 62128917192721) (lf 1044953870201847820) (lf 62128917192721) (lf 62128917192721)) (lf 132507192107241)) (node (node (lf 83418980840616371454885892) (lf 1008916274136809488) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 1548459) (lf 1130484879457419272) (lf 1548459) (lf 1548459)) (node (lf 778315) (lf 129753378816036) (lf 778315) (lf 778315)) (lf 16980549869)) (node (node (lf 1400995) (lf 9297915704756752678942) (lf 1400995) (lf 1400995)) (node (lf 46734412161093) (lf 1130533259983028262) (lf 46734412161093) (lf 46734412161093)) (node (lf 1892547) (lf 1044953873959944260) (lf 1892547) (lf 1892547)) (lf 3457321))) (node (node (node (lf 11074084997) (lf 3539325) (lf 11074084997) (lf 11074084997)) (node (lf 130303739125925) (lf 918828887621337132) (lf 130303739125925) (lf 130303739125925)) (node (lf 59928551661581) (lf 972867688592605192) (lf 59928551661581) (lf 59928551661581)) (lf 68727060930605)) (node (node (lf 112711552835723) (lf 13423370312) (lf 112711552835723) (lf 112711552835723)) (node (lf 93696104730989123407757334) (lf 131953610063926) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1080987069898653896) (lf 972891878251429902) (lf 1080987069898653896) (lf 1080987069898653896)) (lf 16309182643)) (node (node (lf 100615985488007) (lf 1080950779503951900) (lf 100615985488007) (lf 100615985488007)) (node (lf 4362575917) (lf 1130538755527983112) (lf 4362575917) (lf 4362575917)) (node (lf 9224371956932425629850) (lf 114361557975096) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3195139)) (node (node (lf 8412526040113757855906) (lf 1134993975838146590) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 98531217821732469624815622) (lf 15838961772) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 6778560549) (lf 1108013066178445416) (lf 6778560549) (lf 6778560549)) (lf 3522881))) (node (node (node (lf 4764852231) (lf 105564055535644) (lf 4764852231) (lf 4764852231)) (node (lf 131403384971431) (lf 7527136368864564609070) (lf 131403384971431) (lf 131403384971431)) (node (lf 8707800064226900869260) (lf 972885280778911752) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 139104127590605)) (node (node (lf 10671480971) (lf 95660598853648) (lf 10671480971) (lf 10671480971)) (node (lf 1515577) (lf 13422461000) (lf 1515577) (lf 1515577)) (node (lf 1761367) (lf 7674728321559367811092) (lf 1761367) (lf 1761367)) (lf 134706416615604)) (node (node (lf 153935386165256) (lf 864790088797028380) (lf 153935386165256) (lf 153935386165256)) (node (lf 4362592311) (lf 16845537300) (lf 4362592311) (lf 4362592311)) (node (lf 6376054815) (lf 15839461484) (lf 6376054815) (lf 6376054815)) (lf 3244303)) (node (node (lf 8486322024707362447522) (lf 7379481348182792060968) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 44535120453641) (lf 1130512371275055172) (lf 44535120453641) (lf 44535120453641)) (lf 7986864231) (lf 3539273))) (node (node (node (lf 2751537159) (lf 900812295390167080) (lf 2751537159) (lf 2751537159)) (node (lf 16308953267) (lf 8264961099116549947444) (lf 16308953267) (lf 16308953267)) (node (lf 1071978771065159878) (lf 7231790286609372577804) (lf 1071978771065159878) (lf 1071978771065159878)) (lf 132507192090799)) (node (node (lf 1204243) (lf 819749693805658128) (lf 1204243) (lf 1204243)) (node (lf 101717107974313) (lf 14362001492) (lf 101717107974313) (lf 101717107974313)) (node (lf 9076798002144061571270) (lf 135249997512726) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 7986913337)) (node (node (lf 10671546511) (lf 1135019264605519900) (lf 10671546511) (lf 10671546511)) (node (lf 175926223028284) (lf 1044920335768289302) (lf 175926223028284) (lf 175926223028284)) (node (lf 15101305049) (lf 8781587028970692018232) (lf 15101305049) (lf 15101305049)) (lf 3490077)) (node (node (lf 101716168335525) (lf 7527172394363048755240) (lf 101716168335525) (lf 101716168335525)) (node (lf 128107668906183) (lf 1130538759688732742) (lf 128107668906183) (lf 128107668906183)) (lf 9076870068535266164902) (lf 3440993))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3162467) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 128104447402121) (lf 109962437656616) (lf 128104447402121) (lf 128104447402121)) (node (lf 114912455598217) (lf 1130533262801600592) (lf 114912455598217) (lf 114912455598217)) (lf 7584161833)) (node (node (lf 4899282953) (lf 878297596391964716) (lf 4899282953) (lf 4899282953)) (node (lf 64325255864357) (lf 7527172400960118521908) (lf 64325255864357) (lf 64325255864357)) (node (lf 1071978770662473870) (lf 114358605185036) (lf 1071978770662473870) (lf 1071978770662473870)) (lf 16040911023)) (node (node (lf 12013723795) (lf 11677319184) (lf 12013723795) (lf 12013723795)) (node (lf 105565532897448) (lf 16107044948) (lf 105565532897448) (lf 105565532897448)) (node (lf 9076798001593970114710) (lf 972891878788300822) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 206715971502136)) (node (node (lf 15101075615) (lf 688156) (lf 15101075615) (lf 15101075615)) (node (lf 1581245) (lf 11007123492) (lf 1581245) (lf 1581245)) (node (lf 1843417) (lf 1108004267937939512) (lf 1843417) (lf 1843417)) (lf 3178789))) (node (node (node (lf 1089541) (lf 3424633) (lf 1089541) (lf 1089541)) (node (lf 11745452171) (lf 8264925065921484406828) (lf 11745452171) (lf 11745452171)) (node (lf 5167996939) (lf 76974940848136) (lf 5167996939) (lf 5167996939)) (lf 7449976939)) (node (node (lf 7453250302387237781643) (lf 918839882200670272) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 9002857885867424759956) (lf 138550545711156) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 101553901350691461164236816) (lf 972858892902105102) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (lf 16175177961)) (node (node (lf 98966046916740) (lf 1135019264605519888) (lf 98966046916740) (lf 98966046916740)) (node (lf 1564827) (lf 16845438984) (lf 1564827) (lf 1564827)) (node (lf 2056413) (lf 1062968270321975332) (lf 2056413) (lf 2056413)) (lf 16980517089)) (node (node (lf 88255274414891845003001860) (lf 95668115193886) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 125907840344261) (lf 16845832248) (lf 125907840344261) (lf 125907840344261)) (node (lf 1990851) (lf 8707800060372300988486) (lf 1990851) (lf 1990851)) (lf 3391797))) (node (node (node (lf 11074183301) (lf 105564055535632) (lf 11074183301) (lf 11074183301)) (node (lf 1062952877763674276) (lf 11543412780) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 130305886871749) (lf 114358336749576) (lf 130305886871749) (lf 130305886871749)) (lf 132507057873101)) (node (node (lf 112161729912970) (lf 688195) (lf 112161729912970) (lf 112161729912970)) (node (lf 135801968418983) (lf 1135012667535818816) (lf 135801968418983) (lf 135801968418983)) (node (lf 16309215443) (lf 90169885884436) (lf 16309215443) (lf 16309215443)) (lf 8389566549)) (node (node (lf 963857191810515078) (lf 1008898681950502940) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 8389107765) (lf 16845471756) (lf 8389107765) (lf 8389107765)) (node (lf 8389369941) (lf 135252279214136) (lf 8389369941) (lf 8389369941)) (lf 3449251)) (node (node (lf 30239724216359) (lf 9298239963929923944478) (lf 30239724216359) (lf 30239724216359)) (node (lf 127008023060679) (lf 16846323828) (lf 127008023060679) (lf 127008023060679)) (lf 16443613413) (lf 3260741))) (node (node (node (lf 10134560903) (lf 123158389325852) (lf 10134560903) (lf 10134560903)) (node (lf 1071961176664260774) (lf 1008901980485746734) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 14027415695) (lf 8560181037701221892104) (lf 14027415695) (lf 14027415695)) (lf 9298240007368016167084)) (node (node (lf 11745353871) (lf 138546786828304) (lf 11745353871) (lf 11745353871)) (node (lf 3825655849) (lf 138551887888456) (lf 3825655849) (lf 3825655849)) (node (lf 119311441748167) (lf 972891878654083092) (lf 119311441748167) (lf 119311441748167)) (lf 7986667575)) (node (node (lf 1269907) (lf 1008906378532012060) (lf 1269907) (lf 1269907)) (node (lf 4228243487) (lf 1130531059751780372) (lf 4228243487) (lf 4228243487)) (node (lf 14967038111) (lf 134155988795496) (lf 14967038111) (lf 14967038111)) (lf 3522833)) (node (node (lf 31338833174565) (lf 7379508369780556333096) (lf 31338833174565) (lf 31338833174565)) (node (lf 57729796874249) (lf 1044942876092203076) (lf 57729796874249) (lf 57729796874249)) (lf 6912794663) (lf 3244369)))) (node (node (node (node (lf 1335429) (lf 3178857) (lf 1335429) (lf 1335429)) (node (lf 128105521160329) (lf 9298077839840896450600) (lf 128105521160329) (lf 128105521160329)) (node (lf 128107668971721) (lf 138004280311912) (lf 128107668971721) (lf 128107668971721)) (lf 132506789404841)) (node (node (lf 92368171745412) (lf 918828892922937388) (lf 92368171745412) (lf 92368171745412)) (node (lf 93091568025198314593222676) (lf 918833285667848244) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 44535388905489) (lf 135249326424076) (lf 44535388905489) (lf 44535388905489)) (lf 62129856946257)) (node (node (lf 1220629) (lf 12080021520) (lf 1220629) (lf 1220629)) (node (lf 499755) (lf 123159664394326) (lf 499755) (lf 499755)) (node (lf 123159866687688) (lf 972868789983297572) (lf 123159866687688) (lf 123159866687688)) (lf 2056427)) (node (node (lf 15033958558) (lf 1135030259721961500) (lf 15033958558) (lf 15033958558)) (node (lf 614467) (lf 11141341222) (lf 614467) (lf 614467)) (node (lf 1892581) (lf 7674737355146901635140) (lf 1892581) (lf 1892581)) (lf 3309861))) (node (node (node (lf 4630585349) (lf 3219847) (lf 4630585349) (lf 4630585349)) (node (lf 59926403915789) (lf 810742496564248620) (lf 59926403915789) (lf 59926403915789)) (node (lf 13758980235) (lf 7674512142180183867400) (lf 13758980235) (lf 13758980235)) (lf 16040943819)) (node (node (lf 24740957888523) (lf 1135012667535679552) (lf 24740957888523) (lf 24740957888523)) (node (lf 1499191) (lf 8265060179407863906358) (lf 1499191) (lf 1499191)) (node (lf 15101206729) (lf 972867688995258382) (lf 15101206729) (lf 15101206729)) (lf 1085498367919587536)) (node (node (lf 3691241495) (lf 14362001424) (lf 3691241495) (lf 3691241495)) (node (lf 2056371) (lf 936833943771676680) (lf 2056371) (lf 2056371)) (node (lf 2056415) (lf 14496874534) (lf 2056415) (lf 2056415)) (lf 16913400032)) (node (node (lf 125905692598437) (lf 98966650126366) (lf 125905692598437) (lf 125905692598437)) (node (lf 918844288368394372) (lf 16845946950) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 7315726437) (lf 1062968273274765392) (lf 7315726437) (lf 7315726437)) (lf 3359035))) (node (node (node (lf 1105927) (lf 112163272884240) (lf 1105927) (lf 1105927)) (node (lf 1062952877763625100) (lf 123156845821996) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 114912724033677) (lf 7231952413996934955016) (lf 114912724033677) (lf 114912724033677)) (lf 130307900154029)) (node (node (lf 25839664226315) (lf 15033983072) (lf 25839664226315) (lf 25839664226315)) (node (lf 135801968320663) (lf 123158187999296) (lf 135801968320663) (lf 135801968320663)) (node (lf 64327135043605) (lf 114359142055956) (lf 64327135043605) (lf 64327135043605)) (lf 7852433461)) (node (node (lf 7896026205551422750854) (lf 1008900880973791260) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 12953559221) (lf 1130537656284774412) (lf 12953559221) (lf 12953559221)) (node (lf 8389369885) (lf 14497136710) (lf 8389369885) (lf 8389369885)) (lf 3383707)) (node (node (lf 100617059377319) (lf 7527046293573482151976) (lf 100617059377319) (lf 100617059377319)) (node (lf 15503777927) (lf 1130517868027969592) (lf 15503777927) (lf 15503777927)) (lf 16443547813) (lf 3211591))) (node (node (node (lf 11208351879) (lf 548892) (lf 11208351879) (lf 11208351879)) (node (lf 8781505959233624260750) (lf 8855401021365870575662) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 16040730767) (lf 1044953869933412360) (lf 16040730767) (lf 16040730767)) (lf 9298240007367613317292)) (node (node (lf 44531361898505) (lf 864783491727163408) (lf 44531361898505) (lf 44531361898505)) (node (lf 3825639465) (lf 8265105227498765598796) (lf 3825639465) (lf 3825639465)) (node (lf 135804250415303) (lf 1098997066267262996) (lf 135804250415303) (lf 135804250415303)) (lf 135805928259798)) (node (node (lf 10478164998020038606868) (lf 1135012667535654940) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 12819292335) (lf 1130538756333289492) (lf 12819292335) (lf 12819292335)) (node (lf 1585320401457348688) (lf 972885284000137272) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3424537)) (node (node (lf 57728185999399) (lf 98967321215016) (lf 57728185999399) (lf 57728185999399)) (node (lf 114912455614661) (lf 1130537660042870852) (lf 114912455614661) (lf 114912455614661)) (lf 15638257831) (lf 3539285)))) (node (node (node (node (lf 1335431) (lf 3244399) (lf 1335431) (lf 1335431)) (node (lf 8560118005452542083208) (lf 1134999473396285480) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 8560262142083443769540) (lf 1130533264412213352) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 128108474212521)) (node (node (lf 109962438189190) (lf 13087637548) (lf 109962438189190) (lf 109962438189190)) (node (lf 103916265447589) (lf 1008905279020630068) (lf 103916265447589) (lf 103916265447589)) (node (lf 62128917192777) (lf 8560226075896518934540) (lf 62128917192777) (lf 62128917192777)) (lf 1657386792662171728)) (node (node (lf 5704491029) (lf 12885426192) (lf 5704491029) (lf 5704491029)) (node (lf 94905178124558540946620442) (lf 131956428636256) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 761931) (lf 114360215797796) (lf 761931) (lf 761931)) (lf 14020088513050675216444)) (node (node (lf 319523) (lf 16912449564) (lf 319523) (lf 319523)) (node (lf 1663171) (lf 138003206160422) (lf 1663171) (lf 1663171)) (node (lf 1876131) (lf 8560226106682844512324) (lf 1876131) (lf 1876131)) (lf 3227943))) (node (node (node (lf 4630814725) (lf 3441021) (lf 4630814725) (lf 4630814725)) (node (lf 11068532865973856059404) (lf 100067101294636) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 59928820162629) (lf 7674521149379438624776) (lf 59928820162629) (lf 59928820162629)) (lf 1941613)) (node (node (lf 42334217707533) (lf 918844288233209928) (lf 42334217707533) (lf 42334217707533)) (node (lf 65424633159703) (lf 8855446061760190873654) (lf 65424633159703) (lf 65424633159703)) (node (lf 132505178579145) (lf 14496677902) (lf 132505178579145) (lf 132505178579145)) (lf 16443662515)) (node (node (lf 100615985488019) (lf 16912449552) (lf 100615985488019) (lf 100615985488019)) (node (lf 9224227824150015983770) (lf 1130531058946473992) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1728667) (lf 972891879862042662) (lf 1728667) (lf 1728667)) (lf 138554573062336)) (node (node (lf 125906229502117) (lf 105563719991326) (lf 125906229502117) (lf 125906229502117)) (node (lf 1630279) (lf 2056408) (lf 1630279) (lf 1630279)) (node (lf 7315693637) (lf 9003074071839315427408) (lf 7315693637) (lf 7315693637)) (lf 3440961))) (node (node (node (lf 4764803079) (lf 86865915133980) (lf 4764803079) (lf 4764803079)) (node (lf 11142328850567594852366) (lf 7527091332868290822190) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 130305886822541) (lf 8560117987306438590472) (lf 130305886822541) (lf 130305886822541)) (lf 139104396091597)) (node (node (lf 9961448981879765196810) (lf 16912449603) (lf 9961448981879765196810) (lf 9961448981879765196810)) (node (lf 9076626847213796245654) (lf 8855355999663247949896) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 12544308434414017740820) (lf 7674674278363839266836) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 138554908754148)) (node (node (lf 3825377289) (lf 1008901980485435420) (lf 3825377289) (lf 3825377289)) (node (lf 16980091061) (lf 1130531059349127182) (lf 16980091061) (lf 16980091061)) (node (lf 138553499295948) (lf 130855843250256) (lf 138553499295948) (lf 138553499295948)) (lf 3326217)) (node (node (lf 100617059360903) (lf 94569274638376) (lf 100617059360903) (lf 100617059360903)) (node (lf 57729259987013) (lf 1130534360702631992) (lf 57729259987013) (lf 57729259987013)) (lf 7986815079) (lf 3408201))) (node (node (node (lf 13356032135) (lf 1134993975838007326) (lf 13356032135) (lf 13356032135)) (node (lf 12148170899) (lf 131953073193006) (lf 12148170899) (lf 12148170899)) (node (lf 14966907023) (lf 78074720927756) (lf 14966907023) (lf 14966907023)) (lf 13503521126143666995246)) (node (node (lf 1225023080250851340) (lf 1134999473395925008) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 532537) (lf 123158993305676) (lf 532537) (lf 532537)) (node (lf 118211661586583) (lf 7305658333195195957270) (lf 118211661586583) (lf 118211661586583)) (lf 135805122822326)) (node (node (lf 10551816850382935736334) (lf 112155823800348) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 1441187619047702584) (lf 1130504671606538262) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 193520556802128) (lf 972891881070002232) (lf 193520556802128) (lf 193520556802128)) (lf 3391773)) (node (node (lf 57727112224777) (lf 8264961092519480180776) (lf 57727112224777) (lf 57727112224777)) (node (lf 119311039013063) (lf 1044943975603830854) (lf 119311039013063) (lf 119311039013063)) (lf 16577781959) (lf 3318163)))) (node (node (node (node (lf 1597579) (lf 3457393) (lf 1597579) (lf 1597579)) (node (lf 3154485291) (lf 9298167911833444024360) (lf 3154485291) (lf 3154485291)) (node (lf 8560262142083443769480) (lf 1130537662727225452) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 8855486620552901755048)) (node (node (lf 11476770955) (lf 12080021539) (lf 11476770955) (lf 11476770955)) (node (lf 103915996881045) (lf 117659824472116) (lf 103915996881045) (lf 103915996881045)) (node (lf 12396716473473078755400) (lf 1062968268711362572) (lf 12396716473473078755400) (lf 12396716473473078755400)) (lf 16175194349)) (node (node (lf 98966046916740) (lf 1080973869248479248) (lf 98966046916740) (lf 98966046916740)) (node (lf 1548443) (lf 738675560167014408) (lf 1548443) (lf 1548443)) (node (lf 104576584825608356753915930) (lf 130852890460196) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 16980549853)) (node (node (lf 1466531) (lf 92369580261406) (lf 1466531) (lf 1466531)) (node (lf 97926090784102505085681668) (lf 1130534359494672422) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1892515) (lf 1062968272469459012) (lf 1892515) (lf 1892515)) (lf 3375405))) (node (node (node (lf 13221568645) (lf 3383707) (lf 13221568645) (lf 13221568645)) (node (lf 130303739125901) (lf 8265060173910305767468) (lf 130303739125901) (lf 130303739125901)) (node (lf 100344827885064449117683724) (lf 91268592222216) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (lf 62129722466349)) (node (node (lf 112711552835717) (lf 13691543628) (lf 112711552835717) (lf 112711552835717)) (node (lf 101717107859607) (lf 138550679928886) (lf 101717107859607) (lf 101717107859607)) (node (lf 1728595) (lf 1044953870336065550) (lf 1728595) (lf 1728595)) (lf 9224480056519836713138)) (node (node (lf 118208171532423) (lf 774711497837576220) (lf 118208171532423) (lf 118208171532423)) (node (lf 4362575901) (lf 1130484879725854732) (lf 4362575901) (lf 4362575901)) (node (lf 6510321749) (lf 14497022008) (lf 6510321749) (lf 6510321749)) (lf 3219847)) (node (node (lf 8412490009117514285188) (lf 10603888670) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 12027736550504384708614) (lf 16846258284) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 15906709733) (lf 1108019663248212084) (lf 15906709733) (lf 15906709733)) (lf 3547567))) (node (node (node (lf 2617434119) (lf 105557613084700) (lf 2617434119) (lf 2617434119)) (node (lf 131403384971407) (lf 105564793733166) (lf 131403384971407) (lf 131403384971407)) (node (lf 8707854109071898132620) (lf 8560172030501967134728) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 139104127590573)) (node (node (lf 11745222795) (lf 98959536390160) (lf 11745222795) (lf 11745222795)) (node (lf 35737953558581) (lf 117661166649416) (lf 35737953558581) (lf 35737953558581)) (node (lf 65426780905495) (lf 972885281584218132) (lf 65426780905495) (lf 65426780905495)) (lf 1135041812513980596)) (node (node (lf 153935386148872) (lf 98961684070428) (lf 153935386148872) (lf 153935386148872)) (node (lf 4362592303) (lf 882790749048438804) (lf 4362592303) (lf 4362592303)) (node (lf 15101321431) (lf 15973679214) (lf 15101321431) (lf 15101321431)) (lf 3293455)) (node (node (lf 8486285992611741450374) (lf 8264925063722461151272) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 57729259986953) (lf 936856485035114564) (lf 57729259986953) (lf 57729259986953)) (lf 7449927751) (lf 3293515))) (node (node (node (lf 1140924421) (lf 918841537642201128) (lf 1140924421) (lf 1140924421)) (node (lf 16308920467) (lf 100067638165556) (lf 16308920467) (lf 16308920467)) (node (lf 999913480043151502) (lf 972858892767887372) (lf 999913480043151502) (lf 999913480043151502)) (lf 16175194343)) (node (node (lf 1543675923) (lf 11543085072) (lf 1543675923) (lf 1543675923)) (node (lf 106115288719529) (lf 1080987063388209236) (lf 106115288719529) (lf 106115288719529)) (node (lf 8191327264458147414166) (lf 7231952421693516349462) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 7986815033)) (node (node (lf 12819095703) (lf 13690830876) (lf 12819095703) (lf 12819095703)) (node (lf 175926223028280) (lf 1130531059885998102) (lf 175926223028280) (lf 175926223028280)) (node (lf 15101305049) (lf 9076734934150581715000) (lf 15101305049) (lf 15101305049)) (lf 3522845)) (node (node (lf 92919941079177) (lf 900812290088566824) (lf 92919941079177) (lf 92919941079177)) (node (lf 119310502125705) (lf 118761215713360) (lf 119310502125705) (lf 119310502125705)) (lf 1908841) (lf 3473761))))) (node (node (node (node (node (lf 1106053) (lf 3228003) (lf 1106053) (lf 1106053)) (node (lf 101716168319113) (lf 918826688598081576) (lf 101716168319113) (lf 101716168319113)) (node (lf 128107668906181) (lf 1130537660848177232) (lf 128107668906181) (lf 128107668906181)) (lf 7047028777)) (node (node (lf 79791760605864921497911300) (lf 864785697394393132) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 64325255864341) (lf 8265042163909842763828) (lf 64325255864341) (lf 64325255864341)) (node (lf 1712209) (lf 14496661516) (lf 1712209) (lf 1712209)) (lf 1080995317913796782)) (node (node (lf 14161207443) (lf 918833285130780688) (lf 14161207443) (lf 14161207443)) (node (lf 105565532881064) (lf 16912449620) (lf 105565532881064) (lf 105565532881064)) (node (lf 123709622509769) (lf 8707800033984021921814) (lf 123709622509769) (lf 123709622509769)) (lf 1024123)) (node (node (lf 1573022) (lf 1008923970718318620) (lf 1573022) (lf 1573022)) (node (lf 1581241) (lf 16845668388) (lf 1581241) (lf 1581241)) (node (lf 1843409) (lf 8707908139066776682552) (lf 1843409) (lf 1843409)) (lf 3195173))) (node (node (node (lf 872488965) (lf 3449251) (lf 872488965) (lf 872488965)) (node (lf 15772016811) (lf 95669054717996) (lf 15772016811) (lf 15772016811)) (node (lf 12175328511995280900106) (lf 972854494452875272) (lf 12175328511995280900106) (lf 12175328511995280900106)) (lf 16040960235)) (node (node (lf 1155085) (lf 105558753960000) (lf 1155085) (lf 1155085)) (node (lf 9002839869819446395028) (lf 8265006136212335362102) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14027432137) (lf 82472901722126) (lf 14027432137) (lf 14027432137)) (lf 132507057856721)) (node (node (lf 12080816260) (lf 13690830864) (lf 12080816260) (lf 12080816260)) (node (lf 2056383) (lf 882790748243132424) (lf 2056383) (lf 2056383)) (node (lf 1810587) (lf 1071975469576732708) (lf 1810587) (lf 1810587)) (lf 16980517057)) (node (node (lf 88255274414894044026257412) (lf 7084360459103108497438) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 112713432342661) (lf 13154607172) (lf 112713432342661) (lf 112713432342661)) (node (lf 1990819) (lf 1044953874094161990) (lf 1990819) (lf 1990819)) (lf 3424565))) (node (node (node (lf 13221666949) (lf 105557613084688) (lf 13221666949) (lf 13221666949)) (node (lf 1062944631225090188) (lf 8265105209906579554348) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 112713566560397) (lf 14496628744) (lf 112713566560397) (lf 112713566560397)) (lf 132507057873069)) (node (node (lf 918828891447050372) (lf 1597524) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 135801968418967) (lf 12885590080) (lf 135801968418967) (lf 135801968418967)) (node (lf 14430134419) (lf 9002749779680795328532) (lf 14430134419) (lf 14430134419)) (lf 8389566517)) (node (node (lf 963870386419851410) (lf 11274616860) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 4094009373) (lf 1130504670935449612) (lf 4094009373) (lf 4094009373)) (node (lf 6241820701) (lf 114362363281476) (lf 6241820701) (lf 6241820701)) (lf 3482023)) (node (node (lf 88859811084653856798556166) (lf 131951999451166) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 118210990497927) (lf 16510050422) (lf 118210990497927) (lf 118210990497927)) (lf 15906676933) (lf 3293509))) (node (node (node (lf 11208302727) (lf 131952334995484) (lf 11208302727) (lf 11208302727)) (node (lf 1071952929991475342) (lf 1080959575597416494) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 14966988999) (lf 972891877848776712) (lf 14966988999) (lf 14966988999)) (lf 8855504637150434525356)) (node (node (lf 783713206178758790) (lf 229392) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 466999) (lf 1080976068271833164) (lf 466999) (lf 466999)) (node (lf 119311441748119) (lf 8707800032884510294036) (lf 119311441748119) (lf 119311441748119)) (lf 13798700558169410289718)) (node (node (lf 1269899) (lf 12214255644) (lf 1269899) (lf 1269899)) (node (lf 12953575607) (lf 1130533258775068692) (lf 12953575607) (lf 12953575607)) (node (lf 1826975) (lf 130857722298476) (lf 1826975) (lf 1826975)) (lf 3277077)) (node (node (lf 22542605918217) (lf 7527082322370501181480) (lf 22542605918217) (lf 22542605918217)) (node (lf 12101532530700077023300) (lf 1130531062973005892) (lf 12101532530700077023300) (lf 12101532530700077023300)) (lf 16040927463) (lf 3375445)))) (node (node (node (node (lf 1597573) (lf 3211625) (lf 1597573) (lf 1597573)) (node (lf 828755251310133384) (lf 112161460944936) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 119311039013001) (lf 138004682965102) (lf 119311039013001) (lf 119311039013001)) (lf 128108608430249)) (node (node (lf 109960357789828) (lf 918841537910636588) (lf 109960357789828) (lf 109960357789828)) (node (lf 101716973740197) (lf 8265060178308352278580) (lf 101716973740197) (lf 101716973740197)) (node (lf 62128917192781) (lf 972878683977482252) (lf 62128917192781) (lf 62128917192781)) (lf 62129856913489)) (node (node (lf 1946329107) (lf 12214255632) (lf 1946329107) (lf 1946329107)) (node (lf 1007677) (lf 131955757547606) (lf 1007677) (lf 1007677)) (node (lf 15034163400) (lf 101166076067876) (lf 15034163400) (lf 15034163400)) (lf 2072701)) (node (node (lf 15033958558) (lf 15033171996) (lf 15033958558) (lf 15033958558)) (node (lf 680003) (lf 16845684774) (lf 680003) (lf 680003)) (node (lf 1925349) (lf 972886384317087812) (lf 1925349) (lf 1925349)) (lf 3326245))) (node (node (node (lf 2483134469) (lf 3375485) (lf 2483134469) (lf 2483134469)) (node (lf 11068316684945203691532) (lf 8264952087519248678956) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 1925323) (lf 972858892499451912) (lf 1925323) (lf 1925323)) (lf 16040943787)) (node (node (lf 42333143932939) (lf 12886237248) (lf 42333143932939) (lf 42333143932939)) (node (lf 31339772698647) (lf 112162400469046) (lf 31339772698647) (lf 31339772698647)) (node (lf 16174948553) (lf 91268994875406) (lf 16174948553) (lf 16174948553)) (lf 1990771)) (node (node (lf 5838725143) (lf 1135030259721961488) (lf 5838725143) (lf 5838725143)) (node (lf 1400987) (lf 1130517864806744072) (lf 1400987) (lf 1400987)) (node (lf 1826971) (lf 127554489745446) (lf 1826971) (lf 1826971)) (lf 16913400000)) (node (node (lf 99517145063557) (lf 8264961087021922041886) (lf 99517145063557) (lf 99517145063557)) (node (lf 8412634141899923931268) (lf 13959913552) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7852597349) (lf 1071975472529522768) (lf 7852597349) (lf 7852597349)) (lf 3350935))) (node (node (node (lf 1006706695) (lf 1335312) (lf 1006706695) (lf 1006706695)) (node (lf 1433647) (lf 131952938975276) (lf 1433647) (lf 1433647)) (node (lf 130306155323533) (lf 7305739390291907379208) (lf 130306155323533) (lf 130306155323533)) (lf 139104396091621)) (node (node (lf 25839664226311) (lf 16107044931) (lf 25839664226311) (lf 25839664226311)) (node (lf 7010591510958326464662) (lf 131954281152576) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 12544308438262509879364) (lf 14496727060) (lf 12544308438262509879364) (lf 12544308438262509879364)) (lf 68727329169461)) (node (node (lf 1543675913) (lf 11543085084) (lf 1543675913) (lf 1543675913)) (node (lf 12953559213) (lf 1130538755796418572) (lf 12953559213) (lf 12953559213)) (node (lf 15101305037) (lf 14497218640) (lf 15101305037) (lf 15101305037)) (lf 3178761)) (node (node (lf 96218610196615) (lf 774711500521963560) (lf 96218610196615) (lf 96218610196615)) (node (lf 8486466154191170060422) (lf 138003206307896) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 15369543845) (lf 3227975))) (node (node (node (lf 13355835527) (lf 1597468) (lf 13355835527) (lf 13355835527)) (node (lf 1466419) (lf 117659421818926) (lf 1466419) (lf 1466419)) (node (lf 16040681671) (lf 1062968268442927112) (lf 16040681671) (lf 16040681671)) (lf 1957999)) (node (node (lf 44531361882121) (lf 900812289282998288) (lf 44531361882121) (lf 44531361882121)) (node (lf 466997) (lf 8855401037858544992332) (lf 466997) (lf 466997)) (node (lf 119311441649815) (lf 8707908119275567382548) (lf 119311441649815) (lf 119311441649815)) (lf 135805928259766)) (node (node (lf 10478164998020038606860) (lf 12885426204) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 12819292319) (lf 1130494776001740822) (lf 12819292319) (lf 12819292319)) (node (lf 193520556818524) (lf 8560172056890246201400) (lf 193520556818524) (lf 193520556818524)) (lf 3490073)) (node (node (lf 57727112241161) (lf 7084369471799921393704) (lf 57727112241161) (lf 57727112241161)) (node (lf 119310502125765) (lf 1130538759554515012) (lf 119310502125765) (lf 119310502125765)) (lf 16577847527) (lf 3359063)))) (node (node (node (node (lf 1597575) (lf 3285391) (lf 1597575) (lf 1597575)) (node (lf 1044936279962468488) (lf 11274977320) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 7969930299079227113608) (lf 1130534363923857512) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 132506789159081)) (node (node (lf 109962438189188) (lf 864790095440904244) (lf 109962438189188) (lf 109962438189188)) (node (lf 101716973625493) (lf 1135006070466052148) (lf 101716973625493) (lf 101716973625493)) (node (lf 53331750363153) (lf 8707800028486463782924) (lf 53331750363153) (lf 53331750363153)) (lf 1657386792662138960)) (node (node (lf 5704687637) (lf 918844280247222288) (lf 5704687637) (lf 5704687637)) (node (lf 1564861) (lf 138553498501216) (lf 1564861) (lf 1564861)) (node (lf 1007709) (lf 14496858148) (lf 1007709) (lf 1007709)) (lf 14020088513050138345532)) (node (node (lf 1351843) (lf 6641584558137745408030) (lf 1351843) (lf 1351843)) (node (lf 1728707) (lf 1044926383417786406) (lf 1728707) (lf 1728707)) (node (lf 1925351) (lf 8707800059272789360708) (lf 1925351) (lf 1925351)) (lf 3309863))) (node (node (node (lf 9463472261) (lf 3473789) (lf 9463472261) (lf 9463472261)) (node (lf 11068532865973856010252) (lf 105564659515436) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 44535388872717) (lf 972859992011096072) (lf 44535388872717) (lf 44535388872717)) (lf 62129722662989)) (node (node (lf 42334217805837) (lf 1135017070347386952) (lf 42334217805837) (lf 42334217805837)) (node (lf 93696104730989123407855638) (lf 9298167919530025418806) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 132506252353741) (lf 127552879132686) (lf 132506252353741) (lf 132506252353741)) (lf 16577880275)) (node (node (lf 118208171532435) (lf 810734797835190300) (lf 118208171532435) (lf 118208171532435)) (node (lf 1548349) (lf 1130534357481406472) (lf 1548349) (lf 1548349)) (node (lf 2056395) (lf 107764488110136) (lf 2056395) (lf 2056395)) (lf 3162371)) (node (node (lf 125905692565637) (lf 8265042151815214858270) (lf 125905692565637) (lf 125905692565637)) (node (lf 12027736550504451858498) (lf 15570526312) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 7315693605) (lf 1062977069904658536) (lf 7315693605) (lf 7315693605)) (lf 3473729))) (node (node (node (lf 1543626759) (lf 94568939094044) (lf 1543626759) (lf 1543626759)) (node (lf 91277957943849737030778894) (lf 8264961095818015064110) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 8707854109071898132676) (lf 7305793433487435923464) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 139104396091565)) (node (node (lf 9961448981879765196806) (lf 16913031292) (lf 9961448981879765196806) (lf 9961448981879765196806)) (node (lf 9076653869361651826838) (lf 9298077857433082495048) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 102762974726246480931749908) (lf 972878684514353172) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 1135041812513980596)) (node (node (lf 153933104447496) (lf 1080959575597105180) (lf 153933104447496) (lf 153933104447496)) (node (lf 16980091053) (lf 1130485979774369812) (lf 16980091053) (lf 16980091053)) (node (lf 6510338135) (lf 134154378182736) (lf 6510338135) (lf 6510338135)) (lf 3244301)) (node (node (lf 127005875364007) (lf 6641611585233067819048) (lf 127005875364007) (lf 127005875364007)) (node (lf 40136939708425) (lf 1130537659237564472) (lf 40136939708425) (lf 40136939708425)) (lf 7047274567) (lf 3424585))) (node (node (node (lf 1122313) (lf 13087522846) (lf 1122313) (lf 1122313)) (node (lf 16308936883) (lf 138550143057966) (lf 16308936883) (lf 16308936883)) (node (lf 16040648847) (lf 972855594232954892) (lf 16040648847) (lf 16040648847)) (lf 1648378493627318318)) (node (node (lf 1225023080250851336) (lf 11274616848) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 466985) (lf 131955086458956) (lf 466985) (lf 466985)) (node (lf 135804116164759) (lf 101165136543766) (lf 135804116164759) (lf 135804116164759)) (lf 1112522164304265398)) (node (node (lf 10551960982613777399830) (lf 1008918473160097820) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1441187619047702584) (lf 882790749182656534) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 15101321425) (lf 8560226100085774745656) (lf 15101321425) (lf 15101321425)) (lf 3440925)) (node (node (lf 57728185999369) (lf 100066832859176) (lf 57728185999369) (lf 57728185999369)) (node (lf 128107132035271) (lf 1130531063107223622) (lf 128107132035271) (lf 128107132035271)) (lf 16577781927) (lf 3375457)))) (node (node (node (node (lf 1335443) (lf 3482023) (lf 1335443) (lf 1335443)) (node (lf 11745468587) (lf 123156577386536) (lf 11745468587) (lf 11745468587)) (node (lf 8560262142083443753096) (lf 1130537662861443182) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 1049465172316979368)) (node (node (lf 13624254603) (lf 13087703092) (lf 13624254603) (lf 13624254603)) (node (lf 134702322458773) (lf 9298167918430513791028) (lf 134702322458773) (lf 134702322458773)) (node (lf 12396644407632368042000) (lf 1071975467966119948) (lf 12396644407632368042000) (lf 12396644407632368042000)) (lf 16175194345)) (node (node (lf 10000416900) (lf 13422362640) (lf 10000416900) (lf 10000416900)) (node (lf 2056381) (lf 747682759421771784) (lf 2056381) (lf 2056381)) (node (lf 1827037) (lf 134151425392676) (lf 1827037) (lf 1827037)) (lf 16980484317)) (node (node (lf 1351717) (lf 9297933719155262193694) (lf 1351717) (lf 1351717)) (node (lf 97926681079912863791333380) (lf 1130537658029604902) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1990891) (lf 1098997069488488516) (lf 1990891) (lf 1990891)) (lf 3391789))) (node (node (node (lf 10000375941) (lf 86865915133968) (lf 10000375941) (lf 10000375941)) (node (lf 130304812884133) (lf 9298077842039919706156) (lf 130304812884133) (lf 130304812884133)) (node (lf 100344827939109294114947084) (lf 7305658325498614562824) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 68726792233005)) (node (node (lf 94567463469188) (lf 13691805772) (lf 94567463469188) (lf 94567463469188)) (node (lf 135802102669479) (lf 109964048269376) (lf 135802102669479) (lf 135802102669479)) (node (lf 5839167571) (lf 7231799298206673846292) (lf 5839167571) (lf 5839167571)) (lf 2007157)) (node (node (lf 118209782210711) (lf 810740295393411100) (lf 118209782210711) (lf 118209782210711)) (node (lf 8389140541) (lf 738675560435449868) (lf 8389140541) (lf 8389140541)) (node (lf 6510321741) (lf 127555697705016) (lf 6510321741) (lf 6510321741)) (lf 3293443)) (node (node (lf 8412526037914533249156) (lf 117658348077086) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 14430052551) (lf 15973179502) (lf 14430052551) (lf 14430052551)) (lf 16443580645) (lf 3178821))) (node (node (node (lf 4764917767) (lf 109964249595932) (lf 4764917767) (lf 4764917767)) (node (lf 105015105872015) (lf 109962840309806) (lf 105015105872015) (lf 105015105872015)) (node (lf 8707854107422429315212) (lf 8707745983091911983112) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 130307497500845)) (node (node (lf 96217938911367) (lf 100059182235664) (lf 96217938911367) (lf 96217938911367)) (node (lf 3825655861) (lf 8855446071655795523656) (lf 3825655861) (lf 3825655861)) (node (lf 12617996332616565440534) (lf 9002893894868871446548) (lf 12617996332616565440534) (lf 12617996332616565440534)) (lf 138554908639412)) (node (node (lf 237595) (lf 1008905279020367900) (lf 237595) (lf 237595)) (node (lf 4362592287) (lf 1130517865612050452) (lf 4362592287) (lf 4362592287)) (node (lf 1843423) (lf 16510550134) (lf 1843423) (lf 1843423)) (lf 3375377)) (node (node (lf 8486322021408760414342) (lf 9297942731852075089960) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 57729796874309) (lf 1130517868833275972) (lf 57729796874309) (lf 57729796874309)) (lf 7449927719) (lf 3391821))) (node (node (node (lf 2751602697) (lf 107213658685480) (lf 2751602697) (lf 2751602697)) (node (lf 8929043885775664726162) (lf 864790090139303988) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1071971074081079438) (lf 90169349013516) (lf 1071971074081079438) (lf 1071971074081079438)) (lf 132507192058031)) (node (node (lf 10134659219) (lf 918829986595848208) (lf 10134659219) (lf 10134659219)) (node (lf 106115288703145) (lf 1135030259721961556) (lf 106115288703145) (lf 106115288703145)) (node (lf 9076798002144061571222) (lf 7674674279463350894614) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 7852597305)) (node (node (lf 12819095695) (lf 117653516222492) (lf 12819095695) (lf 12819095695)) (node (lf 175926223011896) (lf 1130534358420930582) (lf 175926223011896) (lf 175926223011896)) (node (lf 1843421) (lf 1044953873154637880) (lf 1843421) (lf 1843421)) (lf 3359007)) (node (node (lf 128104447402149) (lf 8265042157312772997160) (lf 128104447402149) (lf 128104447402149)) (node (lf 128106595147913) (lf 138003206504528) (lf 128106595147913) (lf 128106595147913)) (lf 7584161895) (lf 3490145))))))
set_option maxRecDepth 524288 in
private def p27181 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xeba223c453088e14ea785c5c11e153c662b1853a9c870e4c2f483fb1c853c5e2ee83b89e2b00fc0604e699cd21e62165c2c505960cd2789c5891ce53c462de81e31e01077e0cc81de9e1f17ac1f885c10c3d3a263e68e848bc7178c7444f0d8e3619b2785c3f10c313c2615f81de9e0f16f4782c6a50c313c0e2de85ed04063c06352861a9dff3b643314efd8d621c6c36a4efb844e0cd277cc1950bca0722723c5ed1c8d3bde2f08e729deb20cc3fc856c8de70e2c0ca85e503920eec15684db0de53bce3e88ee5038d3bc601f80c89ddf16143984eed8b0a143a775ce0f0f993ba60038ee78026047a772c7f50f2d3b8e2f7881d1dc3167c3434edf87723b7672e880c9db7199476cc59f0da939a63d787d30771140e1c983f31cd1140628085290a053b5e35885cb0b513b5628783bf0a1139ae2e58e6a900b0e444024ed3807e3a3a760c2b51d813b462f084dd07751d4e3fa87529d9f019404942d78bea01a41e742d585aa0c8416b4ecd8daa09dc3364ec1832a3b02765c03b00d2024a3adc8210eb53b262d285991d8f13bc1e74ec58016001c0a14ec3800e0512760c5d900ba072275fc20d0557104c04a42a785560c641534e0d8ac60efc27d46df80ea38320a5c4030b8218620a3c14b0026051a36cc42908f919b636f85910db119a6336858f0cd13af63838549016a145431f8235106e1e8640f87a0958b1b1c3668ac49d77120c23d80a301cd3ae62e781c09d6f026c05f4eb5826a041415483009d6718f424980b5192d07861b7837103c13ac61b682ce9d5f169c0114ead9d5a36aa6bdc0ff02891f2e3e58c8e9af3163c3434d779aee35ec3458d7892ef02d44bb4ca18b8e37f23e5cca10dfe326a0d1c82b0f960ee2017c193005e08b40d14ead9b621bfc6ba4eab8d622072754c0ff02453a9e04d80e69d4b026c0614ea38136008a750c7090e611bd635886da8de31bc42cc86f49d3f354c6aa868b1aa13a760cc8e9b8bee078270bc3691c2d3a661c8854f07651eae41387aa9d2f0e442e783b29d2b0914126822101813a4e37786ed059a13f2748c2c109f93a3e04d80c09d1b059c0604e4b9c963562745c19b0442008a739c0551ce53a2615881c89d0f00542d44e858bca0ee61c583b89b7b36f437f8d849d070e2c03083ba9d0309cc19a4d7f8df635fa73fc047023d39f60cc85f30b5139ee3c8874e9cf3041c27384ca9cef157c23e492980c63942485c92912161b1448449298d8e1b344944e759cba1f82739c38b0772021c3e5882b0e9d39c610f82629cdf133c736c8350fd7209c3f54e6b87221024734c03d0761399e2d4870b0d6e14ea732c5e70c35398e002878510561cda730c1931c0e069a412c8350e021d163a288248e270cfc3894e5f87120e7a1dbc38b076d397641587ca9cb7149c29c84589cb3064c0d147138e0e1c4a72bc065011d1c4638387109ca71c2c7294e55871216c41ef839e9ca71acc29d4e51843e028407340c981fe047a062c0c500120322727c16106c604b40bb4515869218fc38b44418ae20dec3ff88010f7110f621e85150881049e27087f10f010486090800b024d025e0cb803b0b9a0a6410381be812b025c00380948e7b011c1d6473b800a1cf439d4e4d8ff61db6413876c9c9734f437e8d5e9c9317041d54e4783320af410181de9c8b16cc0d1478f87261e3a721c4ed079d38b61668e2c9c83028412c80e69c7f09ec19a4e3d84e60b4271dc047024538e66ba8dab0dfa36ca71ac3911c6938de1c881970092008a71ac3b3094e0ec2719c5c708a20eca231c46308ce13d429d4e318b9e01241d747c78fea1f1a717c17b028600640734787905a1e1a716c6b10de51e3e27783f5079d040608083348e871d0c3c740a582ce0292715c5f10bf20992714c54f085212a422c4e278356008a70dc46b1c4d1dfe70d877e8e9b1dfc3a687f70ae1389e23482689c4b17dc0ef4e2383320782710c1050285387e07f81429c3b03941344e1b907a1fda70cc0e51c2f087c1344e159c1215c2709c1990bf207823abc8210ead1d9e40b8766902720844094e118d621b52707c82d0f8138362fc81de8fdf20f43f74e0b8eea1fe23cfc8330f3d382641887f88fe31d143f84e078f8e1fd43c64e058aa6117a701c34f1bdd1e9e3d388270eed38063e0882d101d37fe36383450e2937f631386649bf71e9c41388349bf3087c1324df78bd21862311c58d0ddd1886310858d0c4537d63a488389be7029c31a8dee903b17bc37747478e8e20726ecc3471bb137a61a18de89be3066c0ce83349bdf087c1244ded885a14ea6f5c70906ae19843914dcb8e0e372a6f4c7070a9a1b1c38a4dcd86b637326f3c7470ec603d26f2c7b30eeb20cc3ba43779ba20dda6f1c1a906a6090a3d2c8330f4937861ca83970a75377e25f84d29bbb12fc2704ddb851e37526ecc54d0c761c5a6ebc2731bab087c1a983349ba7057c2a6816c9ba320c43d94dcf8e9a1fbc2704dcd84e20ada6e5c54d0e2920162e583b08f2320ac3c847bb86ee1d2e3a587ba8e731ce4402858a8f4720f43d14dc981fe008a418c8331061371e41e877e9b8b029c1244dc386a609123bdc35d067a057c1bd80b10f7205bc3a4c7490ef515d60af80b102de03d41bfc77510661d821bec37f06120df22b9c5750a2215ca6e0c633065e14ea6dfc42f08f5) (q (ReplayFast.packedGroup 6 0x3e027fec5dd1ff93ffe201861c9ffb009c0778e729ff710ac3194ff984e60b4a7fbc0431d793fd62ef805301da3fce12880871cf6071a7f8c40d0c413fbe2f583fb0c3d3fb62fc81dc9fd7160c2864eeb88660ee47758e5e9fd317340df4fe786a637ba7f2c5c303793f8e01d8fa49f23179c7c84fe18076023a7efc03b048d3f762f685c31fb7077c0ee81bf1bae06f27ecc5cf037d3f5e20780949fab173c0de4fd387fe02527e8c56309f53f3e3c381a49f9b00ec0464f6180c63d827e2c2bd1c263f1479b44618bb207bc0e3445b88b6148c2304fcb8cb21ab27e4c2611f8f17cc7114e9384c23a4a7e2c1cd01ca051a7bfcf7f1de53f0e1b782d29f83132435c810a9c5b0a0409047f38bee38b23e2c7f30f891f8e18482568b1300c421b85888a3b15bc28e87f88b1312843f187e11c1e39742c44fbf8b8e3ef622a83b29c7703fc71d4fbb8d1e34727dcc27305413ede2fb81dc83c3089c2d440d783c23ec206ac0d7000603527dac52f0a7211f27d9c5970cc53ec62b381829f5f179c2de869b0c353eb62de861a9f5701a40464e75886a395224fce851cea127a7d4c42908ad3e9e2b481889f4b01940464edd87721a3c76e4fa38d6e132a7d0c54f08ad3bce0188ef29f3f1ac47ac4f9d8b720e827cdc56706de060a7ccc5c1075d3e5e340847e9f2b00f4034808e9edb0abc7b64f93890210a404fc09f01813e4634f86189f1f019c0484e979d2e343a7c6c0310bae3bcc77583ba9f1710a422c4f898fca1f0a7c3c5c71eb93e160348dfe9f0710b40524f81886e397a2c4c5891cbd3dfe7008f7a9efb3dec2d88033101e383c1d04f7b8b6218227b9c5f1079d3db67428f499dca3be279cc5bd0c313bce21b8e549d6b3ad47424ed78b8e0eba768c5290a6211f275ec5c107613ad63e98799038d3a5e68c81ed1a153a4e2f981dc9bb3147c6ec4e458abe1b62717c5f9079d37fe2f583ce9bb3148c23e46f380c21bca6e6c0ff1d6937062a1856e9aff37847a4483d8bee3a4a419c0711ee515d61a38574905700fc7b6439f87120e7a413c5dd1de5208e1a48ebc9043012474b481f80d638ba40bc70d1b8111361c8844c90170e4476b480980c23b42403c0611e71200637c8d7e8a2b064c72241758e0e14520b6c15f02d905860b0817482f305840bc47198e0e1c620d3c193034d06860c981a0834b064c0d2416f82be05ba0b8c15f02e105a60af816882d7057c0b5439d87120e721d1c38907451ffe16e8dcc82ef05840bb41cb832a072a1ddc38b0775071e0ca81c68feb1c1c6ec47bd8e0e37fa38ac7070e290ef61c583bc8e2f1c1c38b477d8f7a1df23b8c7bd0ee11d963de87648f5f20043ff476f90021dba3a0c7af0e811d563d78754884f1fd4213473f8fea1cfa3e8c7f50fa11d763fa875c8fb3207c3ec479b903e1e6a3b1c81f0ec51f5e41387d68a3b20cc28e47df90661f7a3d4c83d0f511fce40b88228fcb20843f24005905600122c5c80b0b151f76404858a8e6f201c2c5451d8fe61472213c7dd084d001639b80048e7f1cfc00247418e82001276dc71b0b8a3b6a7bcc59f0cc93b260398ec89eef01947974ef980c23be216bc39305ad07860cc81e09d73065c75c402f8b6e00ba73cc3971cf13a160308e848e7b0e4439e4e33872238ca724c3911c911e3e039878e9c8301b4720410b82ca042a35ec70b0d7908a60cd822883bb06640ee41db8332076a0e0c197038106fe0cb81be8377065c0dd41bd832e06f20ecc19903b10eb61c883ac87670e441d946338e1a18ca1e7c393079d09fe0ce827e89970e5c265418382c6060a391c7090e45372e1a58dca875f0e441d743ab87220eaa712c0711c49391e0388e469c2701d47094e31872238c26f5c5531bd5113622683ae9eeb0ca419182d09ee706640ec813f01cd093610086de848f091c18d824c9ee31a043564f6f87fa0252069c03d07e6024a04cc09901a53db608e8f6b803202fa7b4c3fd072613b416b4f678c4e198a7b2c03d08293d8e0f1808c9e37171c78d4dd786da375a7b0c03d01193d7e26d85089e13019c1008f088f331ebc3cc439f806202d41cf4f5d885211727adc063011d3d662f786ec9eaf189c6df4e698bae39a27aac14900160232712c199059a389276ecedd0c113d4e29885049ea3159c7a7c42908f53c260cc8f089e9b1fe43f4c8330fd13d2e6f283749e93394c29d810709953d1e2b3818c9e2f065412881c687430e241d041c9832a0722779c1951e2e09447794f4581d2021a74dc07103320b3474d4efd8b8a3bf27a1c5d707711b7e0cc86de9e8303740114f3f870e0c1a36fc2bd0dbd3bd677a87e89e1317dc7844ec780e63b1a241c4750a7511fe23f852b090520564108814903319d43cc87af10311eb60bd8144862b20f43d683149e1717ac7854f3d86a60aa279dc5bd0c4e1a6c33345898b120ee279cc2af1df13cde0cc86de9e6b00e40474f33869e090a1d8c39107613cc601c808c9d1316fc2f4861a905b14c429584fa8f831f0441680611d113cbe01b808c9e5b00dc0474f2b8a6213ea78dc39100863c6a794c2ff030d3c9e16083049e4b10a424045e3832a178a320c6250c813c8e35c86ee9d8f17ac1c98ec69e4315f42874ec787f63b1a78fc59b0b3a008a768c38b056a3b4477c8ee59dca1f4278ec3930b7a010c1f88f1b88aa) (ReplayFast.packedGroup 6 0xf9405c8003010d06e65db8b85005e1e343a9822d03262c8c20081b903762eac1c5805507ba021c4a4810f01521cfa0ddc78f015906e65db8b85045a2c8c0dc83dd175617e410989d483732e141168b2302ca058c4e5814f214e050c5b8414b80922e145dd8b43005e1e143c8804716b200f4591800d001e058c0dc81a702962eac2f68b8d1df2053c1568ec516e106e620385390a4e1174724414b8b822e145dd802f0f0a16dc0c98b59034e2eac0a5838b177614e429785270a6a205c5df85a90c4a177471b41a79d8e02b60a78b7080f72d0c5dd8405063a0cbc12485390a4e0e642da843b08be069c1168b85176601145ac803b1646009403d80ad1cbe1efc3c881b9037617345e184cd151a044c4ba41b9808a2d6401d8b2302ca058c0f1814f02aa2dc45d08ec5028a07ec15684ef171a3be45d540ad865e0c9419583e307ae0f845db8bab175e30cc2348e431d8e11ac10481ff1c362efc5e382d916a22e845c682510562295203dc03b164606bc0dc807b07c60f5c5db8fef175501ee0d7804516b200ec5918389004a397c3df829b116627ec4b8807b015a42da14dc04516b200ec591816502c6053c0aa8b7117423b140a282f90a0e062a0d3c5270a720e6422f8b43177610ec202831d065e09240d3803b008a2c8c5ac829b129705545d0429b85362d6414c902b14550a6e5ac8fff1785069e29385390732117c5a18bbb087616d42028025063a0cbc12481a70096252c090829b14761c8c5e186c5147d252e5918b85087616d4197832506562e840f8802f139a1e3410c820f0f8e17b472f83d707c22eac5d78bb30f1e390c70d82d31c45069e5c2894b004a00e45ac8113034e1e343e383a3022a252a85dc1632173160c0c450b7821e0012815c11312953ffe2668a3a9c6f1abc39c488f857a3b12446c55921251cd62c38734910717b40ee487989da0b4a202c88f080921c61c984848d43059c0b180e6880b1a8418e832f049214e40b283250a4e059c0b18bbb16862efc5c28405045a117c1c88023033209945c6888304a2210e0738b508d430c7419782490a720594293816717762d0c4478b85045a101422e845f0722008c0cc8595171a1a840f1902b005e2eac3c285e500c21e440e3816310e211b45a880d110851a860cc8b8d0b3a165443c81e9176e1a847ff4405970a08b40b28167111a10e421d8baf174e0e4401181990b2a2e341d7840508062c8c10981e710f1223e5a18bbb063a0cbc124853902ca149c0b381971c6e008c22f8ba70876223c43080b1109939ee73d8086911b05940b3888d111e008a815c5390a4e42dc81583aea16f0fcc1f88212910b0f5c739488382ca059c4428883004540962fc8075204942d605b816ea167191432885a89f2f12bc1df80e51f2d1eae1bc87ab0f6918b6386862d0a7542c60cd819904c542be2a1903ea15b12d41d3841ea15704dc09e8022a153143c28050a783a6084a852c22504d1190e32786430b51428e36886d30b51428603f80f8a13f16642c686daa13b150c6d1509b8a86368c705856ea133382c2b8477f8efe15ca84bc57301ea1d963b28802a12b0f1420a452b8a6214ac27f509382f208de3bf856e846708dc1868232a123032c242508f8ac63d4c242508d89563c926d1c347016205ba6cacd9518d20f5c6d1508b839a099a844c58d0b2e19ac356508789d211f270acecd054109ae037850484cf09ac191826682eb14fc70a8174a10b195422b5083839a0b520edc5f703b542062a087bca0ff0874411507d898e042a83dc06d03b141e679b847ea0ef41a441a507588620292822c10d20893b862cc8ee08e33152438b456b839e075418141718e3237d40b8451b887e146c2b55073839a0992838c7a304a941be10e82348e3318fc2a48718a0db15240ba506b839e008a834c7eb09a5419e0ea8eb0a0cb194c32385a8a06b20ec81a4345868a1b3c38a506383520a82830c2730549417e295845ca0bb171c1d8505b86ee1c5282cc53108b937ee1a28dfb0e29415e2f981daa0ab079c69747ed8efa1fb2829c2430b9206fa828c6050d31413e1a5854d0c6a1c5a826c1a92092412e38d8244a09306a41515047879216a2822c6bf0549410e0368022a083394c36d503f822605b26fdcdfb051540f641887bca0770aa481cc329048940de2a286c50e2940d63628dca856f04c415b50338e8a1c12818c7750ed540be2e3824319eb088c3314c3f839a098a619c5c3037530c63b1878280bb33d402e806100be30c202eccf5187e01746194cf580a2014c02a8cf49f0b0ffc7c2502d8b7e40b26e4c06b1b913f260368fc8a05b179c34f861a9f3b13347ce444d8b9e10042264e9380da3a4a716ce2d034940ae234845ca05301040de414b8d42052a804c0452011409e35a827ea04b173c0248fdaa04707746eb81dea04301c415e81dea03f01142e6829f037d407602183aca037172c1d950199daa107a80bc2290669405631782288b1f167c2c786da9e8b009c0278f44a02703fc14b8122a02307ec36f500f8b9e01241d844e989d2139429d500d84a2118276ec5d31db93a962dd8e5f1cb210cc1158ea48347068c3c2444d808611327eec1ff1fb9120e2388482a017160c28750098412170c803c297037d40162df8618a00716ec72f4ff38bbe009c0748ff2a0030f5c1dc4f818b76))) (q (q (ReplayFast.packedGroup 6 0x3a32483c90716ef00dc0038002920f2ddc4838f6297c3018c7da49078a7214bc4834bdd8a7214bc001890780c6241a5bbc1e3012a103c5d94b3f8072047a593c32f063a059c06080c500820912569c16502ce066403a8022951b09144e6c5390a4e059c06280bf0086115a447c88f139a02c44a04a3f9f12397a51dc5ad03de1822516c54d06961c5a515c3e317c1272e03a8fec92e3058c0c34949971a07bc5db490780d211f2475c3db1ff921ee0b181888eaf000c5a1887b16a203ac3ab8bae90f7018c591887b176522ce1c9847a911f236447880b711d52216197832502ce058c073847704c921362de869b0bce1862421c0870ea2383c7898e5e8317058c0c546f58952062236dc02b004e2cfa2eac5d507c60f945ee45d5965a0f7c593458996ba05340a78b76873f167c33541bb80aa0eea056c6271cf901465d38baf005f171c2c44003805e2edc5a18163176606ec00180511756175c0568b23007a00ec5d38b8507aa07cc0f490bb17422e345d78f091de6223c5e387bf16e2397402f84dd077502b60fa81f703de2e145d08b8d008a2d640b1888f0159014600181bb005e2edc1cf8b2303ea01445c2804516b10e7e00181e31ede2eca028c1f503ee07bc5c28ba1171a40440564003805e2edc0dd839f1766000c02883d10baa2c8c1f183e5174e2ebc22583aa8bab00f45d383df21762eba0a6c16502c613bc0a24051805e2edc0dd85b3004a2ecc5a185390a4e014401e803b007242ec5d38b8516b22ebc22c8ef3086e1f243a181a502262504045897080a300bc5db81bb0b660e7c0128bb31686000c59180510db605342ea8ba08db721ec04345b38b6216cc5d38049170917563a887871c1e00942ea8bc70dea2e9c421804516b23e745e186b105321b6a421c025170a38b402546f5804a01240238b8516b2069414082890dea2f0a2eac7531022175430486890df22f0c38d832f063a3b6c33681b3048505360a686fd178d053637f8efd178501460b2816300aa014c0288bab171a2dc4277814d059a0af45e386fd17410e7e0dd8025176600bc5db8b4300060cbc18e85ab0b1a171c2e485c5174e090c421884d073e012a43dc16301de42e45d7439f976e2c8c1f18b8510f60e7c3c68e2c873f1d4c3e38f811cbe2ebc1cf808700aa01445d5878f16e10e7e1cf80b3127921ee0b182191e520482426cbc3170a2e9c18e832b00722d6415484cd0512257451680b11211210e5c28bc303e607d40f48ba116462e3478486f9178d1e260f181f703ea2e848038b8483772ecc0dd8757a1762eca3aac165023d1cfe0b281670b4a3aba333c5c70802162622583ae8377000c0178bb702ce05940dd80230b2a168c18e832f032e090c0cc8b8d0bb22e140f485890cce0f441d84667975e2edc0cb8b8503322e340f48b430cce2c8c10980ef1081199e5db8197170a06645c681e902c6102443d82110b0a0e1c0c54589975e2d0c29c8527174e11641ef8f7f0d12199a0ddcbaf005e2edc5a180030a720cbc18e852707220e4c2c985a1174e11645d583df086e22d420c81bb0d12199c33182430e362f0c2c482070dfe2e822c4c60510f906ee7798e0f101e175c1ef8f631ef500be5a1853902ca149c0b3802f0376008c1c88393174e2eac2c48baf08b210dc1e988b51766104c59180ef10991626017814b000610145d941bb805e052c0018bb3080a2ecc18e832f032e090c2d1802f000616f429c85270376116435286668377101c1d841a78d4e18620a5c16502ce3c7a017c02f176501ee2de8f00805f069c591814b03c600bc5d38b43000614e429781bb175e03bc1f0807b07f62eac02a839d0bce11ea1cec5bd0b121a2430d407b8006052c0dd81e30b7a01ec29c852f0bce17ac23d41bb83c606e63538ff0834f052c0f180031766104c0d386a70c41069e001802f0296078c5d98413174e00e45ac85bd16862ebc72d84371fde2eac1e98971022a2b4a0a5cbb3005e2e9c0128b43065e0c940d385d10bce17b42f582651756052c591803b007242ec2098baf1cb610dc1e981b913f5052e0a58884834f00bc5d3802500062d0c197831d034e00e40228b2304862e140dd8bbf073a18762028bae873b03bc1f08ffd1f022eac3e48ec70eaa2dc4028808685370f441fd840d17563ff45d741bb8b7a14e4293869b0c4e06ec333840d08b1069e0178ba7004a000c2de8b4316b2069c34d862703760f441fd840d08262eac5d78e5b1646012c02a80ef086e199c04381b303561d444f389411c1e04641ce41a796b200bc5d3800316862efc14d803b164610145d783e11ffa069c5d544058b7a1a9c2068618853700bc00185bd0096104c30c86a5000506e65c28b59065e0c74192832b02ce058c102820d04ca2e8415080e705062d440758906805f000c2de8049007a011c5c28b23005e2ecc20381b91e0906ee2de869b0c3106e65ac8b2302c617442f685eb171a2eac029814f16e202e426d8ec5055a3be43cb87d10779052e0b3816301d2210a05cc16502c6051203dc6a50c3900be0f181e7171a17b45d984070c3d000e202807b174e012401e8b8516462ecc00181e303ea079c5db8b8d0b82101c2f6861e80070c741978249080a2eec5a1807b174e2ecc0248b85045a011c5ac803d1646009401787890f1a1d5c3a9814b176e06e45d7843901de) (ReplayFast.packedGroup 6 0xbc59140998cb20302028c06f1109013e12080be809b005c743402f809a2eec04c802f03462efc02781a70005013e5dd80b9018e013c04c8bab00a23c6c5d381b983722eec0b380c1017e10cc1158241170a16ec0e341a39776031c05c802f175e013c04c8bab00a201540dc81670bba3ff473983b9168603b43e68f1b017e2d447078787174e09047528b84818f009c0638b42817300bc5d78bbb009e02645d58051009a06e45d98407174e00b405c85e90536052a05cc02f013214e429780b908f6068c5dd41c79cbe381c72c40b9809a2ecc05c81c7080e2e9c016802f1776013c04c8bab00a201540dc85390a5e1cfc19280870e9e1e4472e86f3171a11f402781b901322eec5d58051005e0c941ce8bbf0bba1e221cec16702c6241a192cbaf1756015429c852f02c603b45a88ea708f6093c1308589171902e601780990a7214bc23d81b901322eac02a8bbb009e01445d9802f175e01342038ba7005a0a6c05c8bc70bc2071c739816301da2d441308ea681732f1c2f0816502c62e344048b710172136c1dd81430fa60ab43cc8ef885372f1c14d80ed16a201b40358b8d10122dc214dcef7178d071e0268bb3080e2e9c016802f175e2eec02780991756014402a85bd037214e4197831d0a4e000c3ab8b4308b2005c00a8087053610dc3a8874f177e383c3c886270bce3cec72f85a9073a090c2dc820903fe2f0c5d08b8d0d62178c5e341a78bce068e29c852f0896038c23e402f809a00bc2068bb2805f2eec026804f005e2e9c01680991756014402a81b9034610cc22787571085068e5dd804d17661a9c2d9402f880600ba028c3d107ae0f6c02840999766068c1e881a700de2d441c9804f15a62e34029804d03722eec4268bbf038e09443ca875b064a1d5c04c8b42864b17ac78e8ba707c218720d1c1a700de2d441c9804f15a62e34029804d03722eec5d983fb109a2efc7f98b43018e3fd40d141a78726013c569804d0bd62eec0b281670006008c78e8ba7034e2ecc5c683250656390c76383fb178e0b645b882b51141069e2de83d107c2069c5d7404f809a2eec003800300862e9c02783d707c22eac5d78bb30bd61012027c007000600fc5ac804d1776013c781894a809f0fdc5d58007004a01340dc8bbb009e2e345d785d5177e3fd45ae45d58bd60cbc192844b08ee098a1fbc007000600fc5ac8bbb009a06e402a815517423c0c5c683f70bce112c127858887ef2e345df83f7104e2d422d9c583097516262f28eb487ef0cbc19282650d41053608b811511b9013e2f585bd0d4e0fdc30c404d80ee2eec026804f07a23c6c0a683dd07c617545158bd90b66001c01f8588829b013c0268bbb07a23c6c5f283e1180230cc60583d717ea001c01f8b63029e05345bd404f809e2eda28ac1970082008a0e0c5c700863ef20d1cc33175d013e02781a30382145402781a3009a01dc0dc832f064a09945c68baf177e16cc020821317660fd4235880b13b516ce6198bba8a2b013c0d18393009a2b4c02081c100ee0cbc1928163175e11ac13489cb1c26086417e8186838311a45d7404f809a068c0e0894900861d0c020803f03722e145d385b316b214545a8804f010e1d4470787870f920e8228ac1b90a2a2eea3a1c1b9177603b45d38b510a2b11dc5df85d30d1e3dec4078e0f0f0e1d0c28a80c496bb22145a84949809a07044a48bbb02ce02fc28a8e070e852526746804c8383068c1c9804d00ee2eec012802d005600a45698fbf17122d742e48b830482070414b82168347068c026490784c2039a3e4c1170349068e0d18baa8e8710cc2278455175e39545d3451583722eec11582410a2a2e12063c167018d068e02a8bbb02ce031c0dc8bbb02ce068c0608c33017e10cc22a8baf045609045d38e55170a1f243a185148347175c0dc8041170a068c0218ba70b66175c77541a3818a08ac0d18514818f00940634789975606640368e7302ca059c012802d00460e445d340c7805a00ac5d38b8508aa0904063404d809a2eac5db8789004e2d0a3c4c5d707ba1d5c0dc8e728db716c472f444b8c4e1a74343404d8f12000c03a844b00de001c0dc8bbb08d21b6c0268b8c8db70fb4017404d977e1b6c001804d0eae071c3cb8753010e2edc1f18ba6838f177c0e3880b84a22d42225c00300de01d402681b917761e24234844b177e2e9c5c68b51176e2d0c1f18ff288970fb42254789864a000c037832f00ea098c039801503722eec5c68b51176e2d0c5b88baf0bb2009c1f28ff51e8a2efc3a8874f0ea6189c2f88e0f0f2220447798ec1174e2f1c4058bc30b5e182434486868897112c71841b99776078c0dc890712922e2c5c1800300ea078c0dc890717162e0c001894900da1e225c5cbb703ea2e123c4c9070a7214bc3c48484920f241c59147898372078c4a485f3166640840dc81e316e22edc0fa8b850b922e0c00180070f12053c5ac4b33976e07dc5d041b983c614e42978f110bd6179c59981b908f52cce78885ed1666078c2de8b830006001c0df890716462e2c14c85eb1fca1a9431083870e661cbc6f588210b0e105a5c5cb8d03d62e825c1c0411c592cce4838b330bda3c42599cb8d170a079c5914b1f8bda186a58ecb1f163a2cca58fcb1f172e079c5c54b1f83de07d45c14b1d963e07a458e4e2d8b9209040de4c33889e)) (q (ReplayFast.packedGroup 6 0x40024d7c065028526664cc81a9041e43641088353135e0a84773808f0c2e1cb24d7c7c913471a9439649999332062413982cf02c605ec8668a1f04e60d4c17b8c43174a34a465881e701d20cd468782391905266658b89a313ba412452b89af221a266409682e71962207c67b4ca79ca23a9c1244a57994e27764ee8a5700fe0b946214ca7994e4124886894505ce310c658808101da27fc69d84af094e3c02653c17b194e41264fa8caf80fe0bdc6214ca7a21a25141738c4319ee053c81a8a109347443c885806500c6329c4ee8a5713460b940968cf6994f26bc6588ca705ee27d2653ccb1194e0abc65749afa092034488689aea2270efc888c56308f5443e885806521a944360e282e51a51442e1a98f311e5e02340d982a122130ca412150d983520d4c01c803721b142f62b190bca20f15943785105836a16fc15151038bee01b40ee51018bd21bba81ac34b1ba61df481a50ff8012039a87ec74306fe03c287dc7ed1bbd400e2c8861a9e030d2c7808df520050a461488334a1f3126407b50cd86a6019404681b3219943de0388fb0a1eb00dc12150f380d63942878c1b50eb543be032806303053d560328f54a1db087c70e872ca1d7321c62380e9196943a66ae8d590d16356a873c011018143962848d3ca1c71c2c2d450e181922d4286fc219042243760338e9c9f8f019c7e350db843e387261fc653187d38761b88e1ca1b3378c19482a0a1af02040ae50d580c63ec2869c071211d434600381d8a19f3b4427e42e386b60b8a866c0390541432e13a80ff0541432619482a8a18f0cfc38a50c58f620df270ec6811c39208e2a98822a18706a412350c18c6a08d2411c42908be208c8074aed89262bb285fc7232146089e1138632a17b3c7c27e50bb877e105a85cc37b08c142de38e8de1214542d638d82a6a14f3c3c22d505f867a1182824c9dd01a22662822c3bf08fd0f1e1e3850092930c841948948a057159c340902aa0871484298845ea07f067c153502b81ca4232806c19d1e75400e50d87191411400605385d49fff147c82f4ffd8e1a088c19a4ffb8ac642326f3c06301211e0e6f387829feb289471b89549f1303847c44ff3835208427f8c54d0e2d05e61b281789fdf20c438b4f4181c63d027f6c16504ea37527eac54d06963f2c0b64f6381be3d8a7e5cdf51b953f0e3d08778896b12d47e54fbf83663a3a7dec6d50545379636a82a486f737941bd4f9d86a60ca414882429f1b132c29d4f8981b6008a7c3c13102b13e0610d83349eff0ca418d832f03c13dbe194831b05453d8e06c802290e30e544384f4584ee1af23dcc2a3054a01140de476f8ede1ee2319c42f0c653cee13a80228b670d242a685b31c6d3ca61128022839f073c06f82669e3f14c423d49cd844a09b229cc5270a72273422e41e19be2078419a4f1d80823ada789cde506f93c4613b83349e0b09dc1544e2f9c5e0aa2781c3351be2088c2d448b3872a22ca76ec3531db93c06504846112893bfe00c81489dfb1adc2d44ddb843e0d4c0178ddb04853bde05082289dd706cc1234edd848a0a3e14783349ce7129c7394eb984463fea411c4a71eb90c4e19f906d104620ec189874b06f53ad61b783349d6306a43e482a09d5f088c31941338266156c0bb4ea58e962212743c53108ad1c6631c87189ce7029c7ae4e5b8362086271bc54d1b451fd63fa854d1bea368a178c2f106f938be194824a9c5b103c6214dc18cf219f42d44dbd84e63f0a6c1c1a9043135ee2b18480987f0d4c0da8c33843e0912618c3bf0a0119ee33d867f0b510b8e17183749477176451d4c018a7a134a5fac3d91db92f961ef8f7e97c30f647c64a2b885228aa5eec05520012f661a1903e97870d4c82447ad80d61eb2213c05320190e361c6842697170d1c5c54b5d8abe2d723a1c34b0e851cfe2a7873e977f00d4801444b8bde112a1a2c54506892ede0198f9c975701946bd47f389e21fca5d3cdbd0df21bf46c14b518ace2d421fbc5cb07ed2b4e1c98ad2974301247ea4b9780ea38ba5c6c0491d712e2e2a590b49713150c1a1856f1c1642ba5bdc58709752dde1a5854d0eea20c40b690451b952dc62a28115069605b25b1c1cd1d612d7621484a909012d662a38da288c3152c2304b5186e203940c14b438bea13cc1e74a2b9f0e11624a5c9070b521c2c13b8dd4929309d43c4490783a219fc6fc48a18aae3702442c2f506f9213609f8f9a824f049c0bb484382f230c407b48278ab604bc0bb480b8852154c6f586611c0a117412385cb009238d2404c36d187d1f261948319035209123c4c26504d2026c821475b86a640e41514751867e40da3a1c54d02dd1cfe21484a908b91bce24980f48c3b04b40b045d582de16ce3be883b0e2d16260368e9c889f113c240451589563d72230c0b302dd113e753806f08f51016214853b08921202201c44508a214ea15dc5c501590ae615d831105710ff6029846087ef011c1d9439d82ca059c28a432589da1bc214dc5c51dfd071e38d81b98b021cb20d1c4a70db1031e1e88618805f00bc5d9404f8b76068a017c02f009e01a41fe80c6809f00bc02780c721762f82063cf2d0005013e0178409081e2ddc0638bbb02ce013c5ee40c797ba0f4406341a780c611f2030c0610b11068e01a81c6818f2e145d38035037102e60308826805f) (ReplayFast.packedGroup 6 0xb4409f8f9ea14b2d8c0bd908a839f0da41a690b104d2099c852832906623dbc1528045143e073c0e881b1119a008c0f080ff0206060c88386bc94231b145085145a0562532788c70b1e21450e01f8041054d44ae895898ea27344e450e513fa27e09a28a0ceb7017e004411290a5227f098c4bbc5f303bd25364bb894d016628f280ac0a12029251603f894498533cbc01b8011017d274603f89d0984b309461480e901da3212819d0330f6944f608a8c7892ef02c44bb426f84de44ee1c38190a2733f2c4a2513785ea34f215bc6e5056d44d6263853aa263158c67b51298f02448e3b68158a23f0a94837911b9ca61b5288cc6bf021a377a823c48108fe10bc8235029a0de40a4150506f85421734152503f8ace11fc23d817f202d3fd6257850e9f8701cc0a44f818b9a1b5275ac4290956120433c911a974709cc75a423185460cd40cf821b046129ce214911894e30a8c2e487b88f3b01fc50e4707842208640338e2284df09bc4c74517808a130e081811e862b154c18a426f84de064218ac6550e4509be0af870706aa130c5d18a73224e0d1c058821d0f3a29c41378273223e0c5428b8b151b461de43d0906f0c6a18f4391855315e9398e00c811e9ba33e045384ba38e4e1c1a532cfc304691c1e4c787070321270e03581428e0f270c1a6815f098600843838a4b223a0d1c10e8a7104de1e748988a4b043a0d841738ba306291e761a387730f3a05a4532822e94e30d1c15182a5033e0434538470793860d340af84c30e0e0d2c89380b1043a38dc3b987790f4208bc0cf82a304de09cc88f83149b970bdc03f815c94e3448c0b44a65821a40fa526c0630119270e0108a711fea1df441d89c2944b010c75b49c3804228941a4903714c91f1e2b281828987130c0c8478d9ba2372a261c98f0e92270c35f8021050229cc2618a4d225202c41a3821d0ef21ddc3b187a10fd603d40788235045e00ac03f80810b6e06943c687c722662c042a38e62a26710d45df4e63822a1362261c36b0042032c06780cd149a0a047d88129225202c41a3821d0ef21ddc3d0876d0fd608d411785b71602151c0c9811502ae134c03f807d071e130c731513184e62ada897c115206944b617b815a9cc7398c0d24749931e1d2435f912b9f962c5a3a4c6bf0042292c6e588390e922dc4521511f86c22ae24e1d12714e6447c39389c3131e034410e834701622c54580854716b215d43b987790f461e8412a868d046944a65ac8b00a24f008452651258bee1bba7e5cfcb1c6d448e7e1822ea24307cc697511f86ca270a80bc537014610bc80b511d949602c44c6511b8956120433e85a9216644662e58456804300840c850918fbe1d8c21f80f50842424288bc03f1d29049e25f855b024d0dfe1bf80f8a06340c40ae4d438a8e350a886cea7000e3a3a873cf2f006e439a82ad10d1a3241546245115898e1412887c6e10e01443688681ef03ea342a801c547067a350e08a816c9a83018c03382629317159c6f0429386520a4c122425381d2310a010c25306a6400c17f81a900420da410f904d1bc6091413b865d0cc21c6c1538ed31e2a09a4131801d015900861a9825320060bfc0d4910f004209cc5e182a1209a1b44369871b0336088c1238ef11332074c46685a88043094c1a9900305fe443c0d487270e1221ec6f880210cba192c330871b17863dbc15382771bc600fc78a8011003a16a488a8e9d0bda08640478ab904322c5457a82e70926392c2078d3a8043094c38483532006443c17f887b1be206a439387c90eb6091c1508ffd0da21b4c053810d007e047c01080130b52445482485ed1572086403b898b05ce350c6a0868b1a7d262e57e898b05ce151c0ae903102d54456108820f0c1e023a887c36b0311149e38483531dba091429382990e45400e1c39002a1ab3e9486a808ca21b30e40f48c3ca21704546ef5105876620840218242a1db0d4c0d990f493eb0b9c4fa50d9801e008408f5003a006287a773cf3100723b9a801c18906d6400a824c5f30d0d400e03f82f7221e310a780c01103b139b62f490030ddd374e059816a98eb0d2c2304c618696374a599c3c108fd094e12987308c67419431985a884a70e0c129818896472ccc5914253a1da094a52bc3d518c12776031910a933309cc1674955870e1cc2432c08102b5094e398838704a51d7e72883348bab0d2c2a685d48133026412142cd9f123ec2129c189162e0d4c52b89dd035226640cc816310ca255463a827303a62f0c7fe82a10d7e04341298219209216a435882d31de2260409f82470a8a261c31a8ddf1cda1c42129c9dd033206a41398bc303a6070c03b820504a621347d88509059a392a129c35302c609cc7fe8865019605ec16986b10b52171412382451302029c10d80f10ebe1d843d1883104a63a8e184903698eb06a463a82190bda3c047114c759c2606a40cc835300ce3f1c86c8e23011e16642c6859718ea159c23f8cf7095e198c74a4c75a1b2219463a86d5178531d619482751d46378a614cc2918ea03bc6594a579332295c6578a1ea1ef147c2918484a19b1aac34f847ea0930d4c8825001964a2e940fb8bb89e0301b487b4c25985230940758c4499ef10a42424a5780ce442a4eec1a906a60d2c4ee8bc305421afc0868dcb1bea374a4eec54d06960ca43e48de30c6a)))) (q (q (ReplayFast.packedGroup 6 0x122447851338b961b52703ce07226534be1008509083d30f68d58d291a5e07dc61e51aba35631240f68c42a35707bc0f58d3ea18b371c86251a9879e1664265405180a2120a8d3ce95048e091401f90c889e713cc24151a580d601b44cc51a38ad2064256bc49715ad3cee6f88f3b0669450e12991431d9a17142df86aca34309446ae519f8b32163436a4fbd832e06747de519d8a4611ea7dec5a70b2a3ef28cdcd4f188e0f846a451998ea20cfc1bb51979ab6321c1168d16a32b356462383dd1a9922361b2888ca32712444fd51918a8214fc29e8ae8a31f10d402750938ab20d7c849518d8a6212128c5c509231334f46238155199d461e67c8c47029e333a8c2c7af0ae5460e30b8e489bcb41bc6f251819972314c0748c8ea2ff124484b4eff80223bfa8bdc365104d45460b1917b030535e673285e71af13fc61a5877510621d0c7f880a722a145f60979129104d169636685a49bfb16f46fe514d8b9a1b5a57fd14d15fe2a7a8a6c6c7229945d621484a708ad45568aa91750b5143fe03190ff011d45ee19a916f858e45ba3d5c35b0f5545e601b8e8ea2ef006400980e69dfb378477e853aa2eb013400e80e6a2e711dc2368414a2e309fc19a516f820a45b635c827ea2d702cc1bf8460a2d301c4710484381a2210a55ac113156945868b08f30a2cf04fc5a85165898a14ea733c5f51ccd458e08b8ddea2c3004c09147078b1a172438341cf8ac6073c6bd51478356451a8afc35706694576083853a8f570b743d5515b835a08428acc2430c4e455e2e486628b4b0d0c2d289f4a2ab006c00a80e68bff19cc2ff8696a2a71b9438051518c6a091a8a6c6c515292bfe3668afe8e330d2c38c514b807e04728a3c0bd0485451635d84c704fd45060e6836d1bf144e61fc808ea257132435e51278e1609f419a51238032002c060511d80320302870c6cf0a8a045c6fd50d5843e039440450cf877e107285cc33d217142fe4fa8df5068942c61748f4b17b1420e2368fb08b4b04642d25029835602f41235015806e03023ffc35b15711b2e1c387fe8d870e1c641458b8d861b2c2c5428b8d9a0a2a7ecc5eb0b513dd62a986550a2937ce36684d29467448c3bb425d84ba40523ffc11305de1ffa3bec77d146537a60e68f75210605ec4044c8b83aa098a5b1c0410b8606fa0fac1f51a7d2ad608b8980955b02f486a482b8b86091a3bec77d107637a23ffcc831056332a3d5c7ab0ffd28ce2a68bd893eb0d0c2a3811902d927461a5854d0eea20c44e8471998ea37d438c413386c604ca4e8c7431be61c5a4a6c21f128b0dc489c47a78eea05b23c6c0491fb11d26053845a86eb0cfc3c683748b4b1e9c145433b8016004c046426f803600340604253808200fc150423595721b9458641d19906094c65841cf890a0efc25d40ad867608d2010c191070e09bc0e7802103a202b20f0c0c90f39074613981891ba20d541b4887b14121c246f881e10e9207445b181cd0b491d261aa800f21461c7615280450545078613981d713320b440bd85ef04cd07461aa827321c21e72056c945039e21ec858826f06d200840c481d103c20ca413b82750e3a1c7c1aa87091be203942b3826304d23784056865b036216f406282a7043200e43a4471d86aa1c8c2a980c5129a320c4e889f5191618f41738aac83c307440e7826f06aa452a0e8c1cf04de0da438d871d03c20ca41aa87091be2159c6f081d083c3073c38e86d30da20d5438481e104dd27d61738a3293a30b9c55a41e19be203942b38de1219e07824a2c1890042073c4fa826f06d20d548a390bf188627444a280b11906450401f9028a17f3b9c83c4265803a003c05f41d186aa1c8c36986d10aea09940e890bea19f15d42d950b18e4e073a852c4af0c160f0420c50798f3a00ec1504f299d8a395a4e6c68121191696168817b027e04d42d285a70b3a1bb22d2c9cd0dda16947948f10939b166c2f789cd004541ae2538565077e039436c5067877e3f2e2b190ce839f073c3984f5981ca3d620e7c387039d3d6634082669df741e41334dd18276419a50ec22520e928460cd819904c927d617b89f4931b07d4621479d854241bc0de47499e82098c83a906a8b67074413341cf832209bc010834d06d2449c0e782730312058c3a4911d131a1e742d990b1143a37440e68b630e160b4409f8f588b67078c2d9479d8e9209bc1b481cf069a09cc0c481630042449c4c6879d214a42c42d9c2f70b6528263868efa8e931d24396479d854a0a8c02280b11ba20cc45a28eb704d11d2689381cf1422078c1378189004201fc17b8c431852451464145b3a23a320c3ce8c29188515d634186850b51073e396818904de00840e78ab7223a0b9c641902b0189073e1378681224e06242d98749131e0d34137836900423f2c0e780cb0aea450c75b41cf83c6058c0e745b3a24e09bc1b48189004244ac8a6898f016216cc641863f05ee40ac504512b8d7e44aa8a7c5970cc915d63ab86bf016215342d98c83168a15d431a8dd1090e09dc356860d0dde1bec646514da28645028a5c2a5054601148705149827604d40115147865244e60728b51227e01c41315107854601140644a11869a09bc1b48273031242c415282a3008a44e48838a10a2730d3413982a3054a01141379139220f03245b150b18d7e44e40e68b63214a) (q (ReplayFast.packedGroup 6 0x1a0434f82590ace01442b487310bb6154c6ec80c51396309461e88f68bb715a439883551d42058c6f087230da61b4485b8e7d187a220228bc2590ace0144846848108fe1ab42918537085e145c1a6872706d603144ba8567211a0314356847f1f623b1c7de8f0f0bd61204218842f10e205cc0b186110b521abc13b8f110f7208a4708824f184a35746438d5f1a92353c6ad8cb501aa10e42ed83890b6a18943ae884b0fb9145e2f582590ace058c02885690e620d5428b90e30e463f9436990b70c3e0fec8e190eb1081276e1aa86790cfa10a42a983151c6629cc87183b0923f42dc39148f1a1d6465448f488f9a9e311c6ac8d2d03de23c23cec2671aba311c6a48d59196a34b41f1825103de276a28bd08d0d56120423f842f086217ac87180c280a3014434e869f0d4619f433c888f23461c9c1c38d831d2611e423b84730ad20e0c0c48c3d1b060d4c8d3856902c6036c0bd88170a2e1e742878f468f3b15a420e841921b214241c883a704ee1314166810b021a1e7228bc3531f7e155481c8329066214ec88f8517048d1d6e410875aa34f065c8e54fbf86a609147df82489e3b0d4c8d3452786a60e4429383150532472c851452787220d4c41082451d2a0c8c0238526911f15a40c491a30e4e09641a68fbd0706014412e86790cfa11dc351869f0d3a058c0bd8f11111e436478e82190ad2143c7498f46a1b310641c883a50b51223e028825d1e2209647de847908e61a7c2b48555111e085c10c81b11f92370413990d9223d223e0658e93187a223c40b51d390421062147d055051e2ee459281ef171d45fe036917ea36f14b429b847a9f1b384c10b488fa36e3e34248888ea07303040d9903904a547461f18d929747058c5d15143a28603028e7c043076147168e28d9b07ae369a8e6cc671a0a053c67251cb833609128e4d1c518b6471e1ea8c62a38b0f741f18d8ea38734f462381f11a2d3c768078f1d08b546d66338d0502a635d28cec635005d466e4be9193a0da26528c7c49709222b628bfd07b1f6e3fe2490c53f0a7a248278fcf1f0a0923c6478919311dd014612c80510ad2143c0c4817b231d446e0a98cf8a07f1c9c0c850199c620eac39e85cb054d3d1e69e8cf9187a34b48ca8f6d1a993b6669d8c4503d634aa4bac5690a1e25d270ac60d1c4534be2e28ed90cd525d63568e490c8925562df85c3054519166a78d492336311c643843701de245a23ac91f0912249a12cc387234501462b484af00a2185c12c81a90d5a086432b82ff0e6109d64b78ac30166245212cc0510c2e12bc2b48259083210748d182ff0432208421491130a1109660288617095e1ab431a802f0ad20e4c1e08275069a0bfc8d8821708ea191485989551e22096477b495586ce0da4709447585fe0864410901884eb15a425780510c2e1ab42388475077e09d4398864f20311d562a1853f0a7a25d213ac635005e06bc10c821305fe34bc398804706aa1c7c38d8a71055101463aa872704ea255425780510ad20e1c0c483531f7a159c06d80e102f622cc23d900d004614c4085810d0f3a262e88d88e68f3b32bc5118947206a285a3aac27506a6255425780510a3e15a439886570e461b4c3aa8419076610a47a3847a8eab15a439883530cae12bc28f87230da21b4c750860b05261d543ce809b1f5203023cec35304923f9c191832f04463c0c4c591548eab0d4c1c883b3085211ec2978f03064609140cb863285270d4c149427592aa12bc02885690eaa10648da82748eab255425780510ad2184413ac191069a1c9c1c3879d0eaa062408f80e504ea40fa4aac051095e38541a981b322fe1064021804704860ca415085690d5a195c4aa517f9c2a06cc1a9856900a212bc28f86a50c16091c122803f0652088c15090e312a9446e49a912f1255405e8978aea9c2b15a402884af202e10641d48047009206441a687271c29405e25780510ad21a943058611202e03940c45017801a003c28f91b902c6159c23d8dbf0b5209dc8718731069a0dac80b50e3801a003c856c35521461c8a28fc51f2339429e2298554a07729c488f4f8da2fe283a3cec1bd0f393b3668b8d2d03ce311a719c55308ad149e00681b30a4e088c851903a94e309d47c6439f8b220e7a327c64f0caa0eca028c3bf078201bc23a8471072612bc2b48191031221ec1a68727070e0e0c06d817b1daa3ef402886ad083e171c47a8e33201a0ecc25a90b31ca629c247ac00b215a011c02485551f1a0a82028c0e513963ef476a80db077e0f04037847508e20e4c25783d10d4a184478790a7201a0b3402885250aaa3cec22d8eb7045608e4766481791b223d489788f280a33ef423a84710726447c0818051102e438a853c00b2286429c2aa8f8d223e011488d4f8d865a09dc7c6518f99f2311c0a98d3c9d9b353c6ad8d2d1a2e352462381e7231d1e763ce8ecd054d38561c38e15054d47062b48730a363065c8d851bf835e012a8dec247048a3a541948252a377094c06051b98012001c07351b7a12e223c05980b5127946d62e386ac9e070d4c78150a7a14e1ab288dd11b054546ce2a085430a7a260a8d8c199041d42968528e22a35f36846d583dd18cd40ee1a9903aa35b3cac23d43218b8e0eaa14ac321062e0aa211bc039055105de2ac823702ed0a3e14a828ea357155c2b748f1892e) (ReplayFast.packedGroup 6 0x136c27882ad172a3b967a4891c9723078c3858b910bca41dc5f786ed0dde136c27882ad16623be477281baa0ef2e44193832d0dc20ac416888a2a09b3f945924fd98e1a1c2c1c98fd89cc317345ba4bfb8726399a5e7c02700522cf25c9c5cf16eb1c2c38486d496df17ac10b4b3b96f22f3a59bc709037240e2590c5f11d064132559c469166d1bde1c9870d0e16065c2d485cd15662cec37b84ed16412cee37f8c2296431c2c29685330dde13fa559c15316f9178e8078e60855f0f548078b2880bf054c59a405d865a0c9c1678fe503c614b4299821720ee0abc2e8860d0bd6141402e8b791825017602e8327065a0b3c5d28bad00be2dbc15984dd1565017e2f187970fa2017c5b942af832e0cb419382cf1fca085c2e190770e1a1c2c74185a9042e0abc1c9832d064e0b3c84388bb16422dd459d8bfb07ae2fba5bac8a305620ad45ba4b2196422e4c1eb8b90a10f185c5bcc7090b0a1cb2157c32d064e0b3c5e78b9516f20abc4514b3196622fcc1eb8be2a0ef1c2c880504d88d22f7a81dd00f17b540e637e8bcea0332e9437e8bc89fcb081c105870917722e9437f8bc50b9a1bf47088bc89f7f1a3c5d685f117813a0e386870b032e0e442e785a89cc32fdc5f383d7166928fe2d885af17d9129621a85b5147e12921dec20701290246033803b03fa024202fc05f09ba0ef2000c3d3086a16d41dc80011cbd393e08a8a331a85382e08a8c6115ab382c45045bb825a393c16f9128874300b42da83a0874716ec1d14923855a1e4477c491d8bca3a0a48bc917123a12244914917892e124456a43a39cc20e8a24ac4950936245a7a3d09902d53bd629e85571dea377a717c353035238ba412c825218d252613b857512913cae34a87470ff93c762a1853d11c53c161a286cf20ed3bae1a1816c910701b4441475da2061d723a5c74b06f93b1e29e8541142937a617e8de89c4b152c6e941c78d52071a70ec343215d287606e8a1c9b8b09f489542278d06089a6b9c32f005e18d418e8248805700ac68a478994221e226b7c563210d35761a9904c91e30cf44784d5b82ca449a627c5bf21e129ce277807293b7158c8d6497586ba0d6c52c492598b60f7c636491f996a468469648f58ab22672478cf4b02dd01460288fa691df23bc474856f0fee371c727890e911b034444648ef8ab223a2476cdf520d9223e1af882690e32ddc3a183291b8905e606881788f3b294463a894e8eb714b429b84808e6309cc6f245db8ac613f21fbc3f71edd14a6294918c80e701cc1e745278022001c05f45238bf216a21d7c043075d08a617a88ec827714fc29e8a0680a3014409d80d78ad2143a028c5230d3e035c2b48051027608a4351869d0ace3b5436c841910421e72114c3530d3a469c33c867d0d46159c0b183871d421cc42ed8ed51bb104ee291869f0eb60144340867d01ae360c09d8c3d0a4e1a8c114475b8a4e148c06b83530d3a469c33c867d0d021a8c34f856702c601442b483871d421cc44ed85db216e376478e86af0352223a293c5230d3e15a402880d70d3a19f433c86a3083e107423785270d02360c09d8c3d077e0d4c2b381630eb61c9c1b58fb111ea205c06490eb214e40ea3adc353234e3a8439885db216e154c3ad4527870e149c398484b989a0f5462748419ade0f5c6b946d39ab2311c0fb8d3c8c6716a411186328a4715a4291850f0da51e761a991bc8da7148c0288567211a035c1a991a3070e1b4c242847f08621aa4355903911e11b4e0288567211a468c393836b070e035c29190191f62385c35786d31b061e72369c07306a63ef42b3908d10e21aac3528dff090204dc218802322863baa327cc5b238e31b2291c0510ad212bc23f8ed50ad2014406b8567211a12bc59984810a4614dc21784310c9e0e1c3938353228643ac4c5464f86a6159c0b187310cae469c2ed46438b1a0f3a06bc0510ad2035c32782590ad2014406b86430d3a159c354908d0da5190e34e85670d521204217908d10e21a945998643083e193e34e86a91daa11fa321c5c70cd61c6c1aa864f104200340238f050c851ee61aa87228ebb38947cd81da8a2f10c423e42299a9e35646238cb507ca03b4477413ba0ae07741b7813b1f61035e12c805101ae121c25584af0d461aac28b8217043206bc8d1834d0e4e0dac06282292116387419485730ff21dd43ae88e711fa2ddc5c589248ebb20c43ba85690a1e46448c0875d05ce28d23aecda3233508a67d880710ace21c40b186af090a14dc217843104523cea357ce13109a2e5a322cf2b0909145e06b86ab095e12ac12c85690a1e40646ac8d3d188e35240fb83e31409035e12c80510ad2145c8d886450d3e1a0433e8679042e086472d81af01ae0dac7d880710192388c426918a81af159c0b187311d4242dc2ed85211bb20e4c03a8e7d01ae3a6c7a2464584b2145c8d8856702c601442b4908d090211fc35685230a6e10bc21885eb0c2e460c2ed8731069a3b548a186448bb70d5448f451784b2159c0b180510ad2145c34f86810cf2176c1a6872706d63ef47d886af0a1e3b54284847d083204f409b8395086208a40118f1107523702357c6810ace15a435786d30db2272c61e881721d63bc48c446d3818a406432246af8ace058c20f841d174211bc1df83c3219623d40a4827303c1176e28b86790cfa))) (q (q (ReplayFast.packedGroup 6 0x1344ec805d16be024c0488a0700ba1c245068ea10d8a2daa049c05d086a10dc5b38b831679024602689d916be024438587090daa01345af83b501f60174386870b063e1c24196819716d60a9414b81bf001e00ec02085a91636106459e88eb0bce2da2048c05d063e1c2419685c90b9a41bc5b38b6b086a281c50686cf13cd0136048804d07fa1bfc5d2405f80ba3f5a026c09704da306c60683fd00ba1c2c193832d009a163437686ef09e22df4167805f16522cd202fc15317a1013604b826d18360ff45e88c0d01220174386870b050e011405c85f70b5e01345be809300bd02e65e880fb00ba2e6405c8fd7166902e60f588a30bde305c05c8b5502a62df427880ff0f590a1e5e88be70d7e0174386870b063e0cb40cb82a516ca06fc14384cd001e00ec4f485a9166a17dc0f58b98812309b4385870901223e0460c4091812216c42d6879681230ff402e8667101a1e4472e87c11cc22f5c5f680910fe62ce45ab8b81100e2ca45cf47f38bae2f72333c6670f83398460846678bae0ff438587091f0203ec5eb8667012307dc0f68b3901222e7a333c6090d1206e21fec3fd0b02199a1fec097076a03ec02e870b0a5a14cc5f18c131d4230441fe8b6116a616343768e910ddd0ff61da870b0a6614b441e8b950f822eda14bca0313fa1b3c4f241bb80760a5c8b0409784da0ed451f83fd0376303404b841a83770ff451f826d1d42103c0dd8919166906ee51f81bb052e04820ddcb31147e0ff43f98ea10972178413680fb167630645b28bb70f7e39747af81ba96773a8459d47f384da1fca1feca3f04da2ed41fe87f38fe62f9a1fecea116760ff248cc6f916710ff61368b5b00ba2d5c75080fb18322cd41fe89fd00fe24621fec4cd07fa2d925adc52d0dc214cc1da85051fd52cee37c8bc4947f28fc37e8ba48123103c0484b3196621cd638483870e690abe37c81b91675025e04b82ae96af00ec2078ece96a701148034b3b9d423042598c1b9207228fa594c03b081e3e3a51fc26d1771024e2078092855f1be4608426d84da10345da426d80ba1aac31040fb87a203ec13682af147e38c45988b3b0bc62ca41ed83d717bd2ca659783d316512cee13683d1147e38c407d82af16622cac5ed83e10bc62fc251fc2af04da03ec1e8900f166227642f1c5830e12178a4ecc05d0a6e149422c8b8308ad178e355872c855f0abc13680fb0bc50abe07d826d07a227641578b2a93b303ec1e883e307ba40ea136c3d100ba025207dc26d056a0f4407d900f17cd21e615a8bb881f709b41e8900f0e162f8c3f980fb17dd1fce37e86f917963a845f6479797c628fc0e38be884db09b41f183d1164a017476541b98e1206e22ecc05d012509b602e82b504da2cd41e88eca856b065c2e18fd884db0f841e8805d180630342ec879716fa072460d8f3717320ad4198832708d211ac60b826d16aa094404289d88f2f072402e8331064e0cb416c86dd9c36272a2ecc4ef1fd50a7e79b8879172d017614f8bad032e017427685cd03f607fc5dc8ba50dfe2f12291c02d1ce913b6386870b0726148a14fcfe5164a01740ff8bb900ba0a7c74185f709da1bfc37e8b93184513b602e81fb17490a7e02e81fb174a13b402e829f1822054c5c086fd184616be27885ae853f01742ec829f02aa054c5b08b570fe61bf45b645d98b9a1c2c38486dc89db01740fd84ed0dfe2f2a276c1e300ba07ec1ee85d700aa3b7c27645af8e161132276c5d71ef61bfc3448b3a889b17dc376405d80ba2e3a1fec0452025072638580fa80bb3f9402e8b2481f717d427686ec80bb3b9407d805d07ba014c734405d80ba2ed20d8ce83089a072202ecee500ba065c75081b10722173c1fe444d8b5e2f120e4cbb107ca3efc30441b180ba3a8407d8791101a1e5c3a987931c1e3b940f18a3f036207241f283e317bd07265d485d90c12014c01686db010e124c5d841b1a0160fd45d640fb9dca017407d83e507c60f745da8ea1039206c45d48391032e0ff63868537066614b42928bad178a399c192c6f9179107265d48bb1171a0124198831f089903ee0f1805d1dca3d24055c5d900a6072415683fd032a1c2c5d48ea1178a02ac37c8bc9176a1bbc1928bf5175902ae0168389101e204470787530db62edc043843316b6011414b812301f61cec06680ab16a63b4c5a24ea18e161c247504f499dca01740f1870d0a6e1c2c199852d0a4a1c240cb83910b9e2dcc7338bc90df23a845e24b7396e63a0c2ec8053175a2fd47a48bc497eb1c242d786f90c122f245da86890bde2f043968bf50b022ec27a4c5cf0e161c24760c2990db92dce7418053101a39745b98bc10be23d0c5d64b73884e2d4c4068e5d0b9e0e442ec805303920ab41fe824f0e1a14dc199852d0a4a065c40f8b731d8204c45e481bb1cce2eb248ec74f1cba247426d86f09d430a648a64667870e3a82226c44d0cce0922772c05d04122ee2451c70b0dda1bbc26d82ad1dc9017602e8fe5042d178e1e885e280bb01742968327065a14cc0cb85c31fb2228c30685e905a241dc384872d0e5e06140a34b918e122de4396858717fd228e0cb85c31fb241345d2805d1fca1c343858e830b522eb45c883d71e922f24196832705a2228c84386171175421e5bc8b94a0ef2de427d48a38562228a7a4cb9107ae078c38586ed0dde) (ReplayFast.packedGroup 6 0x24e08b81131285021e4f48115127d017e1a4863b0a821c5a02ec03d1009014e6a881f31a7500c60188a1b0c0627fa018c6050c0e2b7a013c04900022b4c8124001804e2ec400080490b9e38d2014c34b06ee28b2013c05f004e025c0138bad032e00042e784ed171e0004741805d0f1a2c940cb85cf09da17f40d381b90a5a0e44292870d0a6e0ccc73380930532009c01884870ba203ec0298029010e1d4c40881b08127009c049809790f22eb2049c027175a00042e783910e1a14dc199852d0a4a065c7339018804f0ed4243870d00020e4438585cf052e2c940dc80270d1200c407d8bbd050e10cc5c786890e12127c048c5690e59009e0008e8301f6009c04881b917722e3c74287cf0fca12845da8433080e38c2048c3b5090e025c59a402781262c942fe83b500023a0c2fd803100ba1e3407d8055034e02ac05c81b9010e009c04841b980620174077809081731d3c491891c815700c402e8b9b173a2e0c4758b4081272c945c7805d00021e342fe81a700aa3a0c2f783b5006203ec0148bbd17922e0c37e8b45174a03bc73d8b72805317f400085cf00ba00a40498b831ad22d9c37e8b5317a5024e00085cf00ba009c5e78b53015500c60188b2500bf121c02f800100ba012404940ab96922d3c37e8b46806302e403b848700023a0c0dc88790062107405540318bce00c20dcc0b900ee121c0008e830bfa02ac1e0841c8173000474180b90be602ac1f784070ba201743c680fb03721a442d681a70c12203472e8bad1d0a2e3a0dcc0010156101c5dc41a780ee0cc41998327051e400205cc00101560fbc01840aba01e0002018c487236d000615882b51772065c15880b909da173402e8f3701560ad400080770062121c4ec80fb175210d45e281a720020afc19241a793f61be420f81c9179102e65d48031015603ec00082b1056a2ee434885231c1e203c1fe40ab977a02ac018805d17062ea421b8b44815700c424389d900ba283c15882b50002065c5dc8bbd03de17242768b8e8003000402e80ab165600ec0468031090e14dc29681a681572c9402fc05d00763eaa018c0310172000402f8bf70002178c5f9405f856a2ee4018c001015600c45ed8b2117d500c605580b90062017c1368ab280bf0004595805f17e500c605580b9000200c45fc8bf30d4606e2018c0ab017200c407d805d037e3a842348c1f03761a2439a41bb8e120a7c5ce81ef1476203c6078e0f07ea06ec1d0429f9e6e0afc37c8c20837f02ac05c82af08d20fd42fe80fb00ba0c9c1968bd503ee06fc3c7829f059e2dfc4f882b30ded0abe05580b908d2303a0dfc5f50dfa3082055c0b90bfa03ec02e82af056202ac8008bb507ea2812055c2b1055e00c434585af101a1e4407d8b25037e2e3c0f780aa8b5f00c407d8b25037e0ff651d8b8e856300045d642af800209b4157840f17e50abe01d866f00ba14dc2968de7090909b601d806907f21762018c001175a0ad45dc846900ba0cc419380310dba01745c781ef164a0fe47654031975200c41c980fb0e1a14dc199852d0a4a065c5e08bbd0ba617247bd8e670d122f241578b36806303ec02e880f1c1e2ef45c18b4500621b6c21986a9050d06fe02e8331064e1b7205cc00117e20ad460180b900022fc415a8c0307261c3429b870b066614b42928709032e17347338ec118121bf45e640b9980e1be460481c917fd0136033808c800302e45d4804d13b21c34385819704da00042e185e70b5206fc5de8435117d06fe38687090d36198a000cbb904da01341da85370a5a11f402e8e93171e000402e81ef037e2c92143c70d0e12455a136c3b5009a46da0dfc0631f9906f602d8f42812f179c8db4001975201344ec805d04da0ac40de85c304da000402689d901f601740cb8b750e1a1c2c3848c07037e133404b8a1510fe18e42d4860b142506f61368001006601344ec80fb00ba1c240de85cd07fa175c1438c07099a285450386391ef90a1e73a8e01050d0ff66018c19086a133450341bd84da01344ec805d037a300c158c435141d06f60de826d009a276402e80b9086a1a4450541bd84da16d40008033009a03ec38587090d1206f42eb86091efa203c2668e0f1cea0ac20dec68904da16d40008033009a27641da80fb00ba1c2c0cb8c03086a27ec43e8e5f08321f0c01d8813037a08ac3208dc1182d09b6000804d13b203ec386870b0e1209b460285c90cc61a243528c030bae3df426682b18daa301a136c001009a276407d805d1cc20ac41fe826d099a27f443f8bbd00ba1c343858709032e2e0c2e48b490b52182c33143fd80ba10dc503811512810ac602689d91cc2000402e82b1086e281c2668bc48563000402689d91cc2175c07d805d04da13345038f7d092623ca14bce7d236d0a1e2eb86911ef509b602e8c1d17062d320dfc70913fa06ee3628a028003000405cc04d1761025e50686c5140d00060008435086e0174048cb4517062ef2000c091009a27641da80fb00ba27ec5038001201206ec20c4001809a276402e8709141a1b1400040938a6e14b40d3808c8003024402e804d13b21c2407d901f0e1a024c60c85d7000230745c185c90cc62d343448be4800316c42eb86910c12203c4068e0f1cba0002049cbd700ba21f4386870b064e0cb40cb85c30b5217b42f482d1173e308c15889f28123)) (q (ReplayFast.packedGroup 6 0x1c24396834d065a0004150810d05461c2c384852d00721b544aa85c5200208644a4452d86d20d3419680010542043440182a30e1614b4384894b002603fc0c486d5030625542e2879713a60984356893d1cb6103c5da493d8e120234800893c93a7084414c893c92970d34196800105461c2c384894b0da9273e1348a1110a5252e1b4834d065a000415183310a6e16544aa85c50f2e252c6a0802301ba02924a5c001200208644ea49498f2e24f64e989cf206a24f24a0ca51148a44bc4a740118022001c06041a38ac60efc0d148f18a9602cc478493f892e15ca491c5bf1c2103de3b280f6923b131c09b84fe923315640bc49178162299484e423f9bbe08fc41348ed877e176a475c2f51c9d235e19c854d216120967a58d4285d71b1c175882489db151c08c84ec824f04bc093423f8fd61e0211dc23b047e0cd2466c5e90d7216a2463ced11c1922fe7898da285d3044c1748f1302d122ee31385f10b5122de29e856e905f1dcc41788b58e8628b405386350e7d22ce02181c10766172c391400f801e3722451c00f1291227e0078f028c67003c3194895801e42b2445c00f201921fe0078f3a90fb003c8a44575801e15d243cc00f1d6921de007904690df003c6e042cd801e0b32430c00f1e81217e0078f8890a7003c7b1484b801e3dfa3c4c00f0f112126007894a873b003c1ce42bb801e0aea421c00f20c919ee007867a9083003c855483d801e42ca41dc00f2145204e0078e8a901f003c73e45a9801e16a2011c00f0045060603881810592387a406c03f1d6d201e0bd90fe90073bb45da47c38a8a3c123e0c03d07591eee7db82d303b11eb62de86628ccb16f4332479780022e1c5a2822d17791e3e5728973151642fc56d475395ca25cc8978ada8ccb1a94332474f9eb61b6239ac3870e5d0dee0348f2c82df0dec0b746ff822a05aa220c49b08811b760078249048a026c713431b801e0db410f82731bae3fb40b38d7304a6008c8d28c8a82e30d2c05b817081270ca418d82a0810f024c0434437801e0e74001439580163b0a1c9c393072a324c21a8c90872b10e421d8d92872736b464e84371b390b8e19e82e2834f15a439940c38ae600767528802801f030c0c480c3119a003c1c9839502c6159c23d8487034e1c246f08553003917461b385d08db70be471e46a786d237e2345c3471a85174617c8ff88b43158c282459b870e346462481f11a7d164e1c3821885333a5c14c81e5224112262a0856e88db0cc4236439187b20f9462b42999a5207a469f40c785ea23c2007c00f119a030e2c280c2801f003c14c80c7117e1a7c34e83930722122445d84190b2601dc1c88d531a8e15cc21d87fd0ec603e4429448987260e442448d511a8e0f546a545938922214a14cc6a3001d09960df8e1c818f003c0d386a30531003e00780c704c912de31a82b19e5615ca132c395072209942c981a6801f003c2c282b088db000412242b18e5a0ac42af85630a12003a1bbc10d014e05aa158c59b0b421a1c063870906ee37842a886a70311031e0078583001e12dc45d84a7090e233400ec5730ff21dd442988bf10de231c00bc1151c49003e0618191001e1b6c06386dc801f231c06188cd0ba21b6c24385a10b36005c007801d0d0e11b40d387090d1621dc429886f018215642b887f90eea0ac484e8895053e087c0018de320451a2e2cd85a10d0e0da436d800f003a420c06480c110a622fc43780b30d151bde0008331063e091236ec4a711751b6e36d859b0b421a9c34346db81860622353c393072a159c072847c8d17045463e45938cc238ca132c5a10b260e541c8826508b2116c2a986648ccf05546614495922e123c24a464f87ba3162320cd43022a40c20bbc12f02ed0dce1b991a28bc740f43fc45d9822e16ea2e8c5430a7e21822d7c365108515de343847e8a4700047ed42998aa60a62276c9f50fda134a24fc49f10823152188c2eb0d8e0cfc3de8dfb10760c443dd44b98cae30ca25bc3d10a1d0e861a683a089430d54152449f90960f741f18d6a87fb1b1419f905a87471f245e143a184e60be4152439784e60be41b382ce864f06fc5c54325822a3d1a07dc129029e060c06580f28187030c07d83a085330e541c8908481870c941d08327018e003c1ca8397003a0a642bb86a7096e0ddc42488b50a761c2418f8331000222dc122888b018618fc05a8b4a85330e84193869f05310c96063832487430e8425682990abe0e4c1ca847d0b42166c34380e5034e1ca40c341a791ae069c43743a1864e166c2c9861886ef005c0078e8d00050c9e1c98391064e0cce2568414864f031c45d43258aa222dc0d3885e855f157427e429f86d239c2063c00f07a2005c047829f07220e4c15791c50d560e441c982af018e4712158c89f10de046477542af853e0abc35582b0856b00d41d142b187260e4432742af87220e4c8e48c6d018f164c2cd80c6853f0e4c1c8829f18b6318c1e98c66853f0e4c1c8829f07b60f846c7429f87260e446c983d71b410a662af88b2852f0f8c52b428f86a606a48648de2850f09cc1a9906284db23b45c541c98ae61fe43ba8b7081f70e4c00b800f072212e420b80fb082906fe3ba81bb8ff215ca0dcd185107106c63bb87eb09a1069e89788c681f7185c04640b98d7e04347ea40ab9cc602fa04bce631e29) (ReplayFast.packedGroup 6 0x344294197801a21220c5c00d1085047e006867a823b00344204099801a20f2011c00d1075007e00685a8803700340114015801a189c2f784791df9003600d81e3032e06640068015011a415432280990e4a003400a801b03c6023408f801e8133047404c8190823f047404c8eee823b006c17b800d002a006c0f1808d101d026600d81e30b3a0c7c1a78099234e01ec0f44099870212e200fc01b0332065c766401b803622041ce8199033606740cb801f069e469c31a802f07060e1c49e89a30421007e0c8801b909e0e740c580990b2a169c00d86d7023e22ac44b8845001a007c435811d0226334200dc18b073a066c0ce81971b860d4c31a865900360b6c45a82a90d7e092c1be87b310621c4c469424b91020bfc457401b9102066c1ce8de300363c54431418b91020e74115859d0b2a06640cb857704de084c30c83d1031622a41a791a7049611542d1418b8332065c440826f041e047c0c5426f9102047c137831b03170bfc0c5431b910215dc3e483d1073a08ac006801b0182047c219818b069e469c22a831a8aef22041ce819b0aed09be440839d0b3a16540cc819b032e084430c840b07fe104413785779432378c454426f8b3a16544408199032e084430c83d10aee09bc1ce822b0b4710cc18d45778b3a1654440839d0b46169c08f818b030a03748aa8576908b1b1c44b418b908a062c42d888b108a062c455819b032e221c6f18dc30c6a219a445ca1311550c6e2ca85a70dae003400f811d032e0c6c4458cc7009e337a50cc19b032e3ccc18f45778b4616742bb48a9823e2862443c11f10b6221c45488450fea22aa50cc8ab112e1df442d4a138efa225a1fec2f307f9213e0c5884e901f06640cb880e9423154c391452380ce00ec2e68522941b0b24161833480af03f402b800485371aa438d829a940f09e483e49e780ea279a501c5470232134a500c00b000e05222c0c581081a14324fec9ed128e287c50c89fb95aa38724f9c2470f1a116a029c0531a2927c666b814f18a508ee000823a8dff151c37f41718a9605c214bc3df052d279e0008fdc919b067446649e58d3637f24ecc0391f4924762b2891c8db70d9c36d41bd87b206f2425c323109527563268eb890ef00045c34849987e21223d5c56310ed18ce437863286570cac538433986721eaa383c5bd0e0d0ade17382b693a70b9c7c3498d8b7a313a425c3311095252629e8a168d7b09ec35e4941892e126c500493d8e12457a449c0b30ba9219e05385d510b519162ce85950c3512e6322831e866f0d5c25c418b866e1c24449835710ce37c4322818a90cf0e0c433444186721102463c05100411dee2a1877a918703e43b187fd0ae522f61a1846091270c7c433c3370321215e2838c308e430efc463452f86aa2e8a19bc729030e058c2c387250e12003400f852f112622f46f8833706ae0d54390811d1186219c7598856918711843ba87b3110a22a44438897092618f40898ce6917b0d6443590b9115d14be006801b017e14bc06048938e52061c45e81630e4a1c242d1859d0336067439f8721066a0dc40bf868716b90ba619e82e88f0703443c14863833a065c1a982a0823f21ac469811f05ea224a08fc8d310d6218c469811f127a21aa08fc8d310d6218c46982db10d61654006801f0b4e047c36a89491186250249ec3531279252e04083e890c7218c18d8fd4929306740cb8f3c927b06740cb80b9854602e415048939126230e2a688bf109d230670491aa904b0cf441244898ab212221cec84f073a22d6006801f023d228e05881689137068c265439d801a006c05f886b11860e7444947c98b3a16540cc800d002a065c047861904250e76058913c86370c6c1ce431f87060c7c2ca85a70f921c2436b888b17890c7e3e4831f0e120e1c7de41e98332065c5dc8b8703d22e3a44cc2ef19b11f261c2819b033a1f2419a488b90c6226c36688c090c71b1c362889890b3347c69881e71895203e6878c4303ce34a23e4c00d002a006c05f80028c8b066c0ce834f234e467419a452f8cc20d5c8d3424b8b4616540cd819704de198c1254099869e00340cd8197003602648d3452588c6191216ec2dd06f911b63ba88311169115e13890e0873b218c08988988637045408b8858857702d4059894e81bb03746b982bb06d23fb410f834d0656094c3c48457054a0a840d4902d073a3504236819706363aac5e38b230a4a27dc3728a188a4b14bc29a84fb0b0a21ea120c241186a33fc0aa8cc084830904616815319a909060a8814f18a1037606e84570a4a1f2412090b48f930da429280dd0576375c6ea821f1b861f2414980411bd6203a292c0dd06d20aec6ea834d1be2087c2928dc3036a0104451480f9d1e1e5e008913e8a4b115c06e8241054e17141b4821f069a3c4436a40dd8576375c1b48dd5043e0d346f182430366149444580dd227d166e330872c8a5b008448d4525869a087c121836905763f9c2e48f111be215d470b806d0d4d115e10f82bb069a0da422b8f9d1ae60cd2236c06f00ea098a22bc369057600fc7f6811e865b166c19681f313190cb661c81f71a1d0aee1a6832d0e121c2c00082a3057611b42e286d485770aec2c28bb485770d34196800105420a8c38683310a6e1c2c292870906d214b440680c504d2098c40782bb0b96115c351872c8a5b))))) (q (q (q (ReplayFast.packedGroup 6 0x12a44ac8131279193e6ca82970c9e3632447c13d023a204c052486f8336131c24185da90c7131c6e287c90a761414237826e83330dc40cc4861822e0d1242fc8131f05217603491388d97087c121451590260cd222bc243048e16f467a42df85be115a1d4c4af07510cde496805710aa1ca428a8337148e261c05880210d962a6a28ac92d00ae215439383371312292428a87c58a861dfe0df8da28e6f34f469d807f1c5a143219bc05710aa1ca4586892d00ae2154393838713120d44394838310f60cdc39b8b0f0936099454e47379bd61984384802105260cd440580a704721dec08689890a8605ac3ba87f90a2a15ca19bc85500ae1c9c394892d0e6e2c3419b898915e215cc3fc8775117a2a7239bc92d10aa015c39b80110e520e1c1a880970ef606a47e6918a8ef7024c82582a68e6f1ca44c4850910c6321a35ac1a91bc6091c38d8f6e8cab055407c451589362c3a176ce4d05d90cde39b877f16110b365128fa882df0bd4063cf132005015e0c38ac9125a2154063805702de29244c48afb0a8e21ba0b7c4290abe154438481631bd6172c0538d7f16a2217c4c48afb067a151c0b74263814e430202bcaf1159224b402b8988820b0414131418d82260bbc51940c7818e2c32068c4291ca60b32063c18d018e21745648733125a40ac53789890ef62922063c73310aa2174564892d018e0cdc0c640c790be19542a985150cae029c06385430f89031e063895301a224e219bcdeb066e17341ab86551bde010410f816310c20dc47f4893d120e1ad408f89d5003d0346068909290bb2b24496885d15e11f1629e897e8dcf2efc3e286e69117045c0ac48898d9a045c60048878102311a442c6b7020e132a0fcc2ef00fe181417681f905121c12440c65d0c96007a31bc22120e9180630086370d3121f61b6907290f316447bc48718eea21c243ac34910851d362ac874d12311cde24d8aec80af015c82f46758cea205439b40578eea015a439c70b1c7d21be17a88be80af1ecc4424017802e015a2c5c0170b151d0600b8740800b005c0024737802e1cda3eec0170fb91ce600b87388e77005c39d486d9ed60512435c08121f1219e39f905d1c51218e0598af090c30dc40b1865906a6087c61f8fe71e221bdc05e811f1fda273a42fc35d14dd217624880c290b70bfc6c14855962226248978afa8eff126c2488aee8bc7246424d877e891315042f1848890a7062c38945cb8aa637ac21486610a761acc8218f5d0b9638d400584ca90a3045c6f940b986a606a413980b88fe30dc470c4105820a1fc2421d0371c1222da3f8c0710291195e32b856702c637ac2a98f75085212ac7198e530b9602f412584b907620f047a844d5879e004c265438982e6062200bc01710da0e2442188d4871321b426a88c5022a0e243f487f90ae6214424d87f0909f172c1d5431f8e3a0c7a424c4c51e89211e13882e10b49211632e872290830d7485c483f877e10a42539110901f159408e81828fdb14ac6bd47db8796176a1c7c727031d0e261c4838f0a7a13423e4c4830a091e0634487328ea3032c0d14017802e06423a5c54111821ef2205c6bf1bd50fc620583ef07e60fc4636440b8816318c2038c64881710242058da6838b071415c44d5802e232a1f3c11707cd05c63628170802f161400b438b8796023a00bc017071622c200bc4d5002e22e42c38851010212643a544d58e56233a1f3c6cd09a90e2e00b88b907161c9446a875111890e2e46788510c060e241c5849907cd1d2e1c4838b0e9514b6214854f02c6157c5a880e516ba14b4342807309ea1dbe401853a8e97319c6d08f951b25190e1d683ab000e190a1f3c2f507ce1d2c3ed44ed910a1dbc432433982620ce200bc01710d9137e36684ec802f005c4628389071e151c08a81b120050ea61df85db217a3f2c26284c70d3e45cc12583a90335005e3c08185002e137c41f4781802e211a26bc7ed1a85005e26f80170f92135c0c2887489af1e040c284df10e615341c4838f16e204543bb87eb0d8a135a3e4c017115a210442e40178e52217400b87770fd6229c1c4838f0a8e203a00bc8a70f92005c45247c98aa22d6444486ff0cc239ca3c0c4df030a215226fc78109be1f223f8c727119d137e2c284df11920efc1c58d4c8f03211446a44df8ab6223c3c087f109bd21164368843a25e2312420d12f114d20f617a9198907718e4516475187120e3c36285451cde1d42407c11509a11f2639488b089bf0e3c1c5812f09bd0bb603f82ed02b913661a68e8089ab135428984d88f8706b43098218833306640c147ab804224ba3c1c5730eca4282389c21f063209e41228def0082006a36ecad715e51b5e4be901715f105e6059878302f1128613984a08cf706a486f4645895239121a2c3450f8620e428c87af116d18ce0378dfe8b5300f42058ebc812f00fc04b45a78e8e1e6c3b1860500fe428417b9051045a07e2296c4a90db107ae5008ece83cf14b454341e583ca314c0f38d2283cb07940f58c3a8b4734340f88d328b3b157c2548f4e8b2b1714314801e801b003445d4577801a1b72007c00d001d15d60068fd8897300343194479801a22521cec00d21b10e060068bfa863f003443e431b801a15d2166c00d10f109be00687aa8497003443741e9801a0b320cec00d10c1066e006885e8333) (q (ReplayFast.packedGroup 6 0x41f42068dbf11990fe640180a504b2468c2b4887b0a1e2c941fc81890f860d3c50684e70e4e29e2484c6bd0491139e0d5859309ce18344844a0d80d605ec7288ca7141a1a9410b43f9a3462c9439385690a1e21ec40180a5070609641a7881f07f21d7c53cc55510dd1f6e0d480931bc51d7e3e19177118e1d7c53c8a810c1a2cdc728475f8ac613fc3ed916d0ebd2c962b4850f014a09648d1849509762d2c5928b6703123a3c39686b50242281c0cd4b678356164c10785ed0c3226345abc12104812d2e31b881f0a022c6e2c482170bd225fa56fcaf9117a2a92273c5630bb613fc1e486e909710fe600381ab0b26385410741db800e06ac5a685930bda083a052c5691652076c27391a30ad22c6c56f840f07f2022c58880a495bf2c6c0ed84e7234609642b48b110a1e2d2c32c86ab20522b7c0524b4b9642395c2cd90289637076c0d18b1a9657001c0d58ad69637076c27384ab03b609642b486370ac633dc5a58ee30be62d3403890a883b715a459481da8d7b0ca411182d309d71ba400f4239898a1af20edc4e70ad213ac0ed840f0a1d076e8d1825909ce08e435584eb0d460e0c2578adf0ac614a40ed8f2909f92b7e1fc80691c262b7a275c23909ce1a8c35582590ad2085c7098ff5090b158c2428529105a3a6c27e42398ad221ec27391a30706096425d83bf04722de4207840d0b26085c6c181ab0e5a2c841a780711c46166484f85f3165643dc710823b0e4508e62b484e709760efc2b1887b23460e0c12c834f09d62c6c208808901161cb438480a51de22c3c5ab89af1c42131c49e84fb0472437a5abc13710262d5a58dc56909ce12ec27583bf0ac621ec8d1825921d61cb4384818907060d3c09e8ad7047206a45ab4ad78b26083c3078e2289d70efc28088ed1dc614a2273c56915ae13ac2734b0f83521dea31bce13163513ae0d1850e89cf15a48d18b2115ae15a428784e70c2e468c2778b67168a2b5c2b4850f2346139c30b84ef0c6e2d9a273c56916522b5c2b484e71daa2d62273cb0f15ae15a428784ef168a15a48d18ad710f62c3c27784e709d6143c1a78b6596ca1cb25b3d1d30b252d965ad847f11662acc2f3841896bf158c5ad847f1da214143758ab296b3158c23f8ed11dc61412587cad70ad2143c8d18c250c6f022c31b8b0895af468c2b48ad716b219648148b0f0cb2091c22d81a3201d2d662b48b2916be2b5c12c8b59006e2d94833808f00d23f2a5b2cb59006e019404786170e420efc86f882108292d665ac86171f1a2d525b0c27b09712d7e6128b5901162b5c2b4851703112d6e1df8dd896b3463c6a74b57a2a22a0427d40a587060d3c5848189044202942b28de30a6e45444164b55882e1074021861507652d4e09c8a06969f06ac59a8f39048d2d36711897e96372dbc4bf4ad7a34609642b48563158a0efc1e58b4d1e4a2c6c5948f2d1c262b5c3838f9115bd2b162b1847f08fa20b42178ac48d7b1ba435e4ad795ae091a4bfc21712fe083a5a6c4951a9d2d2e10b820f0b863e425a4c8130aed2d1e4b18a9301661bfc4b14b458ac6068c23e843120292b162f7868682873b140088142915322a4280492f898e204c54045a39c0624bc12241ed9a7a35640f68d2c828744740a141e5958a07942d14b418792179c8884b3d807a406a4a6d16712992cee2b280e516a22c242778137086211f442f84ba9673272c61e4b3780da018c10b4b3583560842027cd15009e336a598c58d1f652cae1a7836b1f6204dc13f8514965321340c445358a6a2a02592c17b03112c8e194822123752c860c483830f8d04060b2810096373094588c0bd161f02ec584c1890706203a57dc6291af52bbe0d48f6f1bc52bb67098e9d0a012b960088f2c83b715940c1813d03b6085c56fc21115af06ac04741db8aca3a6c35784fa83b3384c83d905703b2076c8694887910e281256acccf1a7a054467c4ac583ca3102559c62d0d0d2a762cc826e953726743a689e0950f09242e48242918b3b84343864d118929c654085631c1a29c44018334950314cc8a28334871723b41c585da94f313148a28ffd003d29c68a284fb09fe0f2c7104a0b893612445054a6f8c26456a176c11705da15b2308c6110739299620a803d0839295e465819c948f14847434a3f86a606a417d90c3222e286251dc5630972092c1e48952943f2dc44954a1b877e01442578f650a2d28661a98eb094270efc85e49f38a3222da4f7c39908b5275608a8aea939f154c23c49a3958e2a0c4fa896e930f2a9458389f5132925fe2e1861892a710a4255847a9273184c356492f80823a3a467c8cf1255242626284b8920f02f481489f28a2f12bc1df85630752047406d851691bb00f476b48d588de13a2469c6cd11b9233e473890d217e24d242fc19b10bd232e0b2913490bf217c05d801a91930534471811312112316111824891831aac61e48bb8492091c0228812917309f483e48b185ea22c245ac1410272006a135c1a91b8506d61248247044206d40d9801f023a204c40784c504d522c617382ef14f122be5628a810d8a29fa456c2e713dd0d16495890d022e24d449583451219197e13982d88c9b197c326801e90bf217c00d489f84e61bac44f48ab86ba298a07bc0f70ae522a6262881c914f0f1430784148523000414848a58d52092244bc40f0802) (ReplayFast.packedGroup 6 0x111c396870900c60e1c7e683f70826014a223c3bf1f6a2b1420980531f9a01941cecb5f16b1090606d80a50482018c2238f2f1f9a091c32c849f0739111e052839d093628821fbc06307060efc43d81f71e5e3f3450985010896091a1cec0db0482032c03b80f68483036c8d1838301ae0efc05281a308fe0904393869d1d8e09f47d8849f153509f67bb8fdf1f49090606b83bf1da211fc7da8b5b0346036c03b91a3070e158c052834f0ad2282c2b987fb0eda2acc39685ef0a0a04a47d289d902ae00ec3bd808683ef05ec36e413b870e10643c6832c81b7036c8d18387195d036e13e91a301ae0efc2b180a50ad2036c463813b0922283c32c883f0dee19e434f867d08320e743c684c5048e21ec223413b8ad2231c393838703ee05ec5ab40db84fa468c1c1838701ae02942b4872d0276282c06d413b8e12158c214880b0aa602f4465819b0311036e8d1870901b604ec54d40db877e158c1a7816301c2036c0bd83f7048204844c6861b1cca17a47a9911287ef10641208121008e0fdc43f4623898a100a1fbc82107ed09f68d180d7077e02941a7856908fe309431187650d3e09f2311c0d7077e158c23e8431234630940d18383014a0d3c2b4827d0e4e231c86684190086203c0fb849f8922283a13ec3bf1da23ed40d1856316c903ce5118b77128d035e8d180a501ae025440185690ac609f4243846501e61c9c31084bb1016154c04d80bd1196066c00d806d070e30f43e140f381ae09f423584872346029404a834f0ad20e1c39688c70d5203cc65381f700da2302079c5690e5a1aac3548383070e121c065834f02f642a488188c1140a020407980a7114a091c194878d059e095c24f427da34609f43938623092a19844058deb0aa63ea405e88048c47029406b86a323460e1c31147c392922a6a311c0950ac61f0c76c86228dbb46e41a7881f21e601ac26c8ca71d4e414a351d1a3014a035c04a8569070e05ec36e86238ad22814040850f18cd09f63518569014a035c04a872d1f4e15a4463817b231e1964483819b0242143c56b8a0720fa09f4311891c8d4715a48d180a501ae025439688c70ac60e1c35181f71db21f0e4e58e9300da3aea36eced91396440c85446a3870e05ec2b4850f236912162c8862287532134868880e81af029404a80d683ef23d476387c281af02948d18569070e0e0c1d48727118e07dc24386a30dba23044e580d709091b7676386dd11ea1f0e2b887f910621f0c84089df0e9a266a3e1c9d70e9a265a36ecfb1109a281409485730ff61db412b886483ef15a41d488c723461c9c0528c2503ee124424b8a050eca1a7c86685eb16c63fec4e5861f0dba2a142df86c710b11d961c38c3d0cf72ca40ec41f78752468c1c380a51a7619ec76c81f7139643346a8467b814a15a428788868753468c2b4872d07522dec588880a8753029431091a3070e158c1d4856907f3143c6a743a9892a250459c86d883ef07dc622425785ce0bbc4f141e9835643d2052c569031215a405283f90196468c1c1825902f62cdc33d87c30387022c8d187270aca0d3c1df81e9095e0ea42638279140e102428282cf021a048437486eb038607f45e184b90316091435f8e951272116c10d866f014e46cc12b85190ade1fdc3fc87a30eea05ac4c2899512b21f8c421425784ae05ac7ea877720d22c1a12bc985132a256426987e70fd61e8c41a8ea304ad03ce2b9876501e51f0e031808f035600dc12386530f8519ee8d18b370e4e02940bd856907f2018c1c182591636185c0458565077e07a425784c70a0a437433d8a6f02423f0451d824b0d5a18d436b84910ae61fe43ba8831130e283451689849637023c0d58037048e1a9459a90df16352cde052817b234615a443d83f900c60e0c12c834f166e1af45a4c08f05971af42b283bf03d2131c13c8a07071614147fe82cf16f2103c165872d209204847a88b230d691af60d580370486091c19482cf0e5a074c32e86bc966f0fe42b491a304b202942b2817b0e0e022c03b80cb07060efc0f484c7071614142078ee31ea203dc592c49b09222bda506c121168e045c1778cd48e0f018c04781ab006e091c3838a0d21ba2c6e70990a8941b2d3c59a83c91bee42a23e1c7c30dd21bac25c47c3a1520b4c1e48b60896b18dc58d90a887f302948d182590ad212d41fc475fa2ee2d347538e510b32378c8b844b5869e21ec27386590dee40a425a8a0d03121d7c30b8b371b062d240908a068ebf143c1a784e70cb21bdc43d84b5141a40a43e18ad6896b139c3af850f0c2e12d47e482168ebf207c273865920521bdc3e1887b07060d3c3af8ad781c2217c4638a3b123a04847e044e783122b5c44f84e695af139c43d850f0312200c09f872d0aa61984814886e89cf06240d6c1ad0a1e2d2a1fcc3f9014a468c1c18259069e15a443d84e70f86185c59b8593042e000456b8a0d03a61af44398335031609e42bb4ad7a3460fe427386170b26208412c8217014a2cdc85244e78ad20fe405291a304b2139c0c4889f90f604fc2b28383077e038453c81e9098e281c2ed850502422de43748d83131a227a53cc13f07060d3c00581ab0b26183c30a86bd0aee21cc440872c89cf15a40c491a304b20fe405281ad903e15945958383077e07a407084c715ae176c28281a9035a16247718121042e))) (q (q (ReplayFast.packedGroup 6 0x79661e83bf03ca170c30d839d0bd207dc35140db81b6083e7f1829883d3013c05188f683b7013c2b491a3070e028c31080950a1e1b4c47b414ba2da1452051d1a3069e15a405181e90296076c17e84e700c6083c2cd8ca6841f0d3c1b382fd09ce21ec0bd82ca83b7052c0f480a3234615a40c481db103e022c2b2883f03360efc771911483b70e1c273414b83d2028c8d185690296076c8dc8f5b05fa139a0edc34f06ce0bf40bd84e700c61af4047414b83d2052c8d18569070e207c383414b900607a405191a3069e15a41c383830c6e076c107806d0b122d340a585ed0ebe216c2b2817b125e1412107c387041e25fc39681a9213e37aa0f4c0a3034615a459481e91c26028c8d1856922620d3c2f98b11118907a612c80a3234615a411181e90076395c59041e98ac608440f490051bd61cb2111c563042e25fc0f4c3c90bce33da0e7c1e9011d04061df856316b641147688100835b158c23f90f7039e423c20785370a49028e0518fa682033ed455940a3a3460d3c2b4816306d6088c05182fd027e04040d68063169106b68d180a3027e0bf41118569113e143c25d849523690406051813f23460bf4111836b02c60d3c2b480070d7a29e425d849516cd028e11191a306d615940b181e3009e0d3c2b4825902f609ec74781ad00c6023c1e8829b0492090c5438de31502000411d81fd04fe1c7c29d80a308e2119400d810111920a7c167c933091e249a14fccc119c633547b68cc884ff198c2cf862904fe1554465429b80c6023c1948813098e41f41df8505071604842c484131fe506b62b491a3044609640d6427b84f6022c383427b965612d2111d1a30ad2088c2b2884d070e09ec584836b030604dc0b1834f0e5a24f424f8431039e3b8404b8b0f04fd09ee1a781e90535088e8d1836b0aca060c09e8137070e21342b4822304f6204a14dcb2b03b509ee0d5827b166a083c01b8247078a0a6a13dce9b1c26388c824827b0bda164a14dc1ab166a083c0e3808b09762a7430c427b88fe14a427d840f16f5099665a80ed188d095e4a38a2304ae1d0a0ecc3bf0eba0764207850083b3158c0ec4257941e02cc4a341d98eba272c78f41d59026090a0e3c6270bce1a6c34341b7996e31240748c8881ef158c2398a5681c7075407b84370669035e10f834f0b4502961b480e30dee087c0db8edd069e0cd40528a81077e035a0dbc0e31c0602f41a7821f048a089c1b48165086e1e240ce86810d0a0a7c39689cf0ad5029619a8edd0149038e32c859a81af158c0db80e31c42141435c881d01ae1a9a029c02f0eae18d4593404fa346014c10f834f0ad206244a68b51009e04f409b914710bd06de2b18e17053e1a148b48f230a09029628780a481ef09ec0eb885281af38848928504814b158c5388a810d7245bc37783c909f9013e02991a3070e03742b4887b0ac60da410f834f21b62534072916716a21fc43968a81025204dc3378709127a4544813827f0b2202947069105164a15cc3fc87fb0eea1db4027840f081a164c0d5849f014e035c07b86ff12cd03de5a382e71115035e2b987f90eea2bac54c88bd1309013e09083bf07a2078c2b1834f04562d6c23e8723084210c431a880f0356022c0258593014e17f43aa81210ae61fe43fe87df0e8e10fc3498ae712f2045402740a580a62d4409b916723460e1c06e8369043e15a443d90db0e5a24f413f8591069e04f43f8894d097612547c88d4f167606ac0f48592810f1b344dd405380a6021c05280cb090e03da052c0a501ae014c8d18387010e15a41c181891f62213409e81d9036630f4206807f05ee314a07bc07f01ed06ce2088fcd0531042e2a18324810f014c24380a50f86014c06b83bf0536468c1c18387090e02941a780e102f615cc3fd876d021601dc2078f2f1e623f34280824322060ca404982cf010e095c0ae410b80a6121c05280d7053605ec8d1856910f6032c1c18387069e1b7424384af094e1d542b985690e5a1fe43ba8b9101c211942b1841b0366066c26388cb0e3e0924085810d128e374c50741b3895e121c2b985690e5a1fe43f48b91094e1d541df8563038e225c0db81b30d561d9425e826510a227b2132c94304ca27a23b2c53b0a0a1c7c3758908838f002c0908f9d1176071c38e46ab912e06cc12b80871995106e1df85db0a021484262910310de106c16786eb06522204124441b8dde16342f4841b0092011c88280930d56095c4f846dd814e425a14dc053090e02943e18053090e029414d80a70ae61fe43ba8a170dfe251a14dd1a307063ec4094884d01ae014c2538387090e02941a7849f0d5606cc123824305363dba355c5730ff61db412b808702b11a8e2948e0c893f3ec409b880f0862223a09dc3871396220c8bf813a878b16f4415439d878a17a4280410b8652042c40943318bd23a24422861a84fb3cc47e682a68483170473240db877e3ed41ce405381ae02948d1834f0ad2036c120805300c63cbc7e684470662090a029d1a300a61c9c12080db07060e1c06b83bf014a068c23f869d04fa3ec48c8849f0922298c44689b8893f0bdc69d40538482036c8d180d7014a15a4029872d0e12111e0318383070e0d3c43d8f2f07ee3f340fb841304860a6419487ba80a715a48d180a501ae036c1208053070e0efc17b8cb101d62d143614053870e) (ReplayFast.packedGroup 6 0x22f40878111154622745298655092215a437980f91a7a34ec06780cd0a1a0fd420085810e8234e469b8d3f0fa61fca0dac07f0276264c0fc8962827702cc07c40f5812203ce393853f01b6092424885570ada1fec3b687f90eea1fdc3d480b501ea03cc378813b12ce04c437289d305ce04340da81b304ad06d617f8d7d0d52286209dc46118ea0c2418582b7157903ce06d82490a7e12442ab856d0ff21dd407a8831069e02d42b482f904e604ec0798a3f03522f0c31a82a10d7e04343888e25132904ee17b873681eb03d44ca874b12c503d663a8ade81b714fc05a88e7125a22843fc877510622e2c47e80db126620ec49a88e7016a24b445087f90eea2f6448687fb0e8a1db43fb87a901ea243c09886e505ce0ae40ad870300ee07bc2fe885b11ed03d605a892d11ce22843fc877517b2243407a870901b624cc1a787fb0e8a2e8c17c827316461ad447b82f70c0a1c0c38286e10d7e174488384a081eb23a447780f5064a241206dc8e711421fe43ba8bd9121a1fdc3d48727069e239c49a813b13a2036c0d4890505b60be447b81b5121d07a621c8c2683b7174436d80710289071605a8336837306a45778377054d06de35f8204836b04c437281c4835b1b944d94177826204bc4d940f586ca05da05ac0f50ad21ccc05a81b705ea06d40d68b511f2e04a449384ed15b106de07a80b5158506d62b480f5031d06ce03f82e502b503d605a81b315ee249c24d80f4836706cc0d680b51f4e249c7cb918e81eb002405a8a41124e06e407a41b3801202d45208927036e150407ac5730ff21dd46d1897c8187039419840b5816a1244167828b016b030c0ed81e903b615a416183a903223e9c05a8009018a0c9c4c9863d0ae606cc07a87f901961dd442681b505ce1b0a1d4c009053a253c2b987f90eea0a7e37f8a4483b7076c145c4911f4e06b47cb847484db0b9c1a08271022e0a2a0edc26d00121c9c0ed426d80120a742b987f90eea20c414f826d23250a7e3ce829e83b7076c4b743538cfe16ca1a2cf3120f1013e000804e86631a0477d432d97b22e2c518432585f2037216fc9c9137a26b416f89b2859718fc58c426d8e862e2c528425d84ba36fc77b41ad8eaa06b20dcc54312f906b60d680090372249c520897d1b461dd43fc857309362bda0dcd1a3035a06dc38786d6836f1c9c57c41ad837206dc24881ad126a09b447341b9836e124400488fc836f0b2c00481ad037206da165c1ad0ae61fe43ba80090a7e0b0c3ce8da320fe2652161c009053d06de53b906d144d06b68d18727035a12542b484bb07f106d64b38b8b146906b60d68727234506b60f48009077e158c29f8573036a241453a8a270c7a02d40d682b0836b06dc2b98009077e158c29f81b50e9a0a7a0dac7fd0e8e23a44e389a1036a18f405a81ad8cde06b20dbc00923460a7414f80c5190a0dac2b987fd0ec603d446180cb00ee3ec41c381d1190e103427881b70dfa323214fc8e7064e23f214ec2bb11ce02dc47e429b892e252a14cc6cd14050a4e1c3832c8523194c49c427f853a0a4213ec36709b109ee0fe852284b30b0c8b4424980120cda11dc3f31f29088e0318f2e842f087c404420f95a6279a102c2e722a507de1a389168203411408085ef0e4107b61ae890483d3124416741e5822a044c53f41db8ae61fe43ba8ac3171628da0ecc35301b5070e05386fe836b18f434a41b38a7e1d843b187df0ffa146a0d6c7f921221ff20cdca4f0c722942071c313146102962b19040814708447f08216809f087c0714009a346002410f804f0ad2028c06e82f905fe2514052892111dd028e2b48189009e00248b380a2827724d47f888e681b720c406d40a3925624344738847121d019e2f584fa801315a40c491a306d615940b1813b00ce0024393804f069e0e1c40b80a30d4a263437b819b233e248c14986d50c3e3ff419a84c5044206b41fd8505023a04dc12981b4835b1bdc0b1833504423ff42b2891d09fe06d4129811c8337468c004806702760e1c1b5856503360142051d1a3070e0dac004805113ba15940c180a3041d066e877827c80cf019c7d3413b809e468c00487270689024e5d38db880cf468c00487270ad2024c2878ed50c2e12bc09d856502c6013c1c388cf00a2019c04581ad1f8e43747119045236e147c2c6919f103e218c0cd41ada3460dac004813f109a032c0e1413ba346013c1c3821103520d12049d1a30e4e013c1c3813b035201440d68067040a286c0478039012643b20d6c04f23461c9c09d8051070e06b453786a50c1a12e426290c3143200dc064838a835b0e1c10881a9027719b44648121121633b2073c03d0765036e82788708147213478083a88013076c2b4887b01460efc39680db0276019c7db81dd011a3cbc2f98009101606b441981d901cd04ee06d85690e5a1c240ed83bf0ac607a4027887b23460e0c1c380a30cf607dc7499103027645fc41f8505090e248425e892b0ae61fe43ba87e91192134c46989f51219036e2b4872d0e1207a40ed887b23460e0c1c380a303ca06cc7eb8413088e036a0d9d1a301460e1c1c1856910f6076c0f4872d03ca1c240f6806303660fda0f6d1a301460e1c1c1856910f6076c0f4872d03ca0efc562841103d9079638483bf0ac60d3c61e8d7903ca1034888847f0a3e14c40fb83310f91)) (q (ReplayFast.packedGroup 6 0x126c2b987fd0e8e1fe43f485530e12058c2b284290a76261425e853d01d219bc15886970c6a180c50889730d7e129c0f740e9893615cc3fe87d90ec620fc4b9886b0c06032c14d83b5226101460028079034e01444b54079a3820244002834d06d615a407480090cb221544738995118e150425591ab0ff21fec4c287e90e8a12fc36284cf040a0e644b3845b00f22ab2074c0050ad203a428885190aae21544738995129e2614463834909561b1403b9037106a20dc41c87eb0ec61ebc267893f073225cc0d1883f01961a743a480f081d3253c4ca8875130901868978ac680bf00141b9824b037e159c219805f066e150c45087f90eea01841a3909d02da04544954061837e22843fc87750e12159c0b180fb00c22c140748a4e81f71c2447e892b01d3070c2e54061893622843fe87630ff21dd42b3842902c6154c384853b097a10cc2a1856900c21ccc2e58deb06d614240538d7f02d602a607d8cf880c3126c45087f90fd21dd42ab854302be291444881150dfe350c77a84d101520c3c35f851d0f7207dc25b405f90aa22843fc877500be287c49a405f8a8622843fc877510621fec3b6805f00c2126c45087fb0eda1fe43f487750fee1e8c2ab854302be07644688b07097e045437f8d431dea1344054830d06120c3c28e81f704aa032c074810e83ef16e43398671071a1b043ee41d991421fe43ba8b7106160ae456382ff03b101865678933149e2c641a5874318c21c5438b80a7021a1afc31a83a11c5e2aec0308a2080bf097484e805f126506fe2b38163001210a42a181bf0e12154c29d84bd03ee293c52288fd093604542b987f90ffa1dd43f487470dfe1344053839908be3e2c31a84a70d32180c51c421d89361f120fbc21d068e154c214854303ee24ac34581150ef21ddc3ba87a10fd61fe426884d30ae60e6435f84870f72098c22c41f78aa6002421481f7213a18d43ba87f90ae624fc243849b15c63d747198a25034506fe00481bf056e293c52288fd0936072215bc009037e0adc499892b00be37d434542b78fea44bc58241bf926a2c6415b849b037d092e028854306e6092c172885505ce0d2c45087f90eea20c43a18717014e18d416790c306170d2c2a188a10ff220c438a86bf0eea318408687fb0eda382c563892b142e0e840308ab085cf12ac2a18a51114219643fc87750fd22c1c25f81150dfe134405389ee80a3159c0b1865700a10b962b381630456014442a855704ba426c705892a84bb155c84d89348497159c0b1800900a2092c528912f1489092e1b981630ace002402882e502c6159c00484ab225e2b1c49582b906d60d3405887750ff224fc56d81a3107e0efc065825d0cf219f487e8f1100ee184412542e5843a0d1c2a18935160e0adc0fb80b1213604543bc87770eea14643d0876d0fd61fe460084d1045e372c2b9893f0d9200d470381a485bb44bc535422184423e0a167ce0b148901462a983551eea0c5402880d1058700dc75b42b9948a38dc4c241f7843a07da15bc99514a2427449a41a78d12069a087c10f02ad0a7e412892a851721e4265406d80da11fa12bc92518cd08ce0a78ce683f303fc73f41ef899e0e647d44159822a151c87d407d8226056403e80f483730be413989550c362c7c2f486da80fb01f43b441b785de332a0dac53b09ea1b620d9c6d11091063625f84de82eb18cc240413b895a141c85d40239786074c011412b86ae19742df872281eb03d45ec4111831a2f6203ec5131b9d0076138835b05ba01f43d84005800a02d4578811115861d5400e4111800a25f405a800515e2044455781310aae150c45087f90ff61dd43b6874517b22a4c49381b32136283c52082ff036e06e2088c00512fa001405a8af10ad2150c45087f90eea1fa45ec8a9305f209cc57589d50d16377c52086bf1786142450782f71a79042e0858772821f04a4098818306de2af2085c7ef1bb903d60898a32803b155c00e856e81e70bec83040db85f23ee2067c07f225901f63d482b680f309cc17d81a9054244645e14005800a468a030c1310365001605a80db019e031414e84910a7e03d4030828101e6264c4c48869129e155c8d5863d0f06230c15887f70ff21ff403e80790fde1e7c3ef8747046610fc21e86010d32069421184250ba61e1472e8739000a2f74371812b09c503ce24883271492155c0858a4480c312442b480f31312258c03082ef0f0627f417e8c8281eb0a74248810f1312253c2ab817501e9043e0df8b8b053d03d6393899481e714fc0df832c819f03cc29f80db049212442ab856d0ff61db43fe87630ff21dd43fb87a9069e03d40678061021e04ec4b389470222274a09dc34f08c23894184830b021a0adc4fb82ff161d044617f810d161d043e03f82f702b604c409d896680c314fc24885570ada1fec3a2876d0ffa1e6c3b187f90eea1fdc3f787a9036a043c4b1896704e20bbc09886e505720adc43284e306c20182087c461117a0c2418582b714f9033e07a80f30a7e036c12484910aae15b43fd87450eda1fe43ba834f016a033c17c8273021e044435a8b231ab904464a38e25022a285a087c07f1b960bdc086815b074204a435f910f0ba1033e29f82490922155c2b687fb0e8a1db43fe879b0ec61fe43ba8569036a27f417e818921aa033c4b182ef21c9033e24880b31c4a) (ReplayFast.packedGroup 6 0x85c0e6821f013600448918e8f202a15dc0d58f670b7a084a12bc21f22b237ba11fc73d008e219a08fc11f109609a2093c127047e1bec8be42558b7a3d9a124c70b0e1a007a11ac069079d087623884e8810f021c4d486c51355021e36380868127024c35f8801174e36ea0fbc25703ee36ac1f08d9a83ef0f948e841d9988634ec0778c8280db384c0368e2283933abc00f40e381c62a4a0b5c55f0a7504665488a9707362a22048c0050f550086002802080f3001411a4009800a1c9456640058122002403c800520563e9a03cc079121a2a644b18aa3093604640e48aa4823301e44868aa3093605ac4b18a99000a15cc3bf87f914621fa41248deb0d7e098a03cc1d900f2001400488cf023227ec42a8b891c3a15643ba87f90ae6125c16f906b0f1d076603c8119001227ec42a8b890ab2459c0ec4119930a21844ca407986e6468c39380790eea1fe42b981f7051a046203cc07904ba09248d187271c3a26144b3894f03ee15cc3fc87a504d901e60b5800904ba01e43ba87f90ade15648d18727051a24b48b388e883ef07dc473407993461c9c70e88e7132601e409088e7130a264c08b826b0936146412a894705fa06da0f0c4291e310146209850e809f087c1b68873023e087c1b688731bf2075c027818b04890026028800903c221843be898483c3468c028800903c21c9c4ca821d160d07860f0805100120974124816b0572265458c8a5109361dfa15cc1e1000a154c38480510012058c2b384290a7612f413587f9051b15cc24d8b05043a264a135c23702d61dd43f48e1d1be6261212ec9fb04d6261211bc117022626120f0c0510012239c08cc21d12550146028825d135a04640ecc9c910c226f2028c11903b207840288a7710c229aa0f0c9191b8e1fdc12e81e11532122458341e18ab222da0ecc119125624d412e8861121904660f08119138e08dc124825d000a10cc0ec8119134a26f44d689a1093615cc3fd87450eda1ff43a387f90fd21e9408b83410d9a22241f3826d05de17fc86b828d09821b9c3804237812204644de826b1359076647481198122076408c800514ea29ac24d80510ab214f42b882370ff61db412a81170bb2278452c82fd05de435c69d84a714bd076608c82b903b2223215cc5e302332434495811911cd08de0288559046e110452e42b785122622158c5271e590aa6032814485471b94554429b8226045c4b442898dca259a135c557116e14f43668f4d22c5099652e8361155105e6249817884c7151c885423786be08da12ec28100a1088605d822084ab14f4176425382c621ba0e1c7090b9504661a1853d023215640e1856e849718ec57c40a58852029211bc36514b902de05b88fa846333941448db0844b0a74493421d93ea1dd43fc89f309bd07f61ae8958838b071411841f78936264a0cdc19b148107be41685f3222107862b4838e83b314f458240918ad202440c441c580020a8a0e1c7a70ff1065e10f826b0c8e065a087c821021d06ee1ed8da6837309946a741b58a42416209ac03b046d043e02382a881230244002410583fa0a8a048c091050240ac02840b58c1e185400f4091800a15a4399828100a22d440bd828100a22d44082828100a2024426d80b505fe0d341398de9039a202413382251f3e0c7a05ac09109b60a04028810505fe03741a6837114023bfc06480bf016a0a9476d82a10ad2208c3964105870e0a040288b510502014406e810f069a0414139813503c2094c38e8edb08b639fc5d08fb8820b0a04028809109b603741a683710209043e1c3828100a22d4404884870ae61fe43f4828100a2037426d85690a120d341b8810504e606e46e881e1068a094c369871d21d623cc46c86bf1e3a442a082ca0103c202d619481048123468c048810f05020144048902b016902460e2833701220a0402881bb01ca06d20dfca65149906d62a987090aca0a04028837102c61f1c21481b483770a04028856506e2058c0dd87c70aa61c242148463226214ec3428683098a273c32d801e83770a040728050834f08947c1416d8cce30da0b5c53d0a862612087c72710a903ee226899880a33e9c004c05114a601440b5810f000a00240b68905034e09243fc87e9069a25642a180fb04e60be45bb8a6b14ee102c88540fb8fee1fbc2ab8a6b01f629620b6c16d001223e449688db11421fe43ba868b1201069e2b9849b12ae22845364009920a00240b6c95914ea0874513416b80a2043c3938a7705ba2562087c05106e62972028c05106e605b4486824902d62a8c4b1849b000a15cc2a187f90fd2043c6f586bf22162a620b6c05102da24345518a31043a258a0b6c05106e605ae0b58727150505ae5528963225e2a620afc6c512b9043e552896303922a62085c10b1a8503ee25f80a881d30bfc15240a982621b942704079893606ea02fc6e5121d014602f837300a201e41aa80050e4e264c07480050852159c4c4855311ce1c9c4c9849b0ae61ff43b187f90fd20dac38481630ad22614284853d01f637ac2e586bf1afe029c0548ef481f70d541b5870902c610a42a9856706560cd44c287470e4e264c473894f0b4e251c17f80fb0c6a192434c8ef70bfa180c0c18973094e35fc75640fb88521c240b185530ace14ec25e835514221afc3688d7f099e132c7d8839900163adc70240e991ce)))) (q (q (q (ReplayFast.packedGroup 6 0x390413f41e78092173c13583b282db079c0b6426b80ea012404d801b00022b4c80783ef004e07ec2e7850308a609ac0f3816d020e120a135c80d03520482112c225148109a62be821c849b0e7484a423785ea056a10bc9f102d907de88d8c4683df07dc20f800883d7122c00441e782a2054c61741df841618820ddc23712c5037e2a8847281b30dc40e69141042e010406f80d902f61964814871305b209ac0cc41a18d8a1b1c54c405f80be24b204cc651013209248b241498c46026208fc2f7052d0216042800881eb10740dd800881b7106407a800881ab0e6c004407987060e1419a400980f22afc3a98729001100c6891914a801300244b9872705ba1df40f3400984d2079c00482ef07120ddc01882fd014a143469e403185da0254018862100fe0e1c62a407980f225ca05cc2fb017101f625482cd1eba10cc5ae407982de2b6a002c00507520c3a038c07d00f2391c867807900e202940c4407180fa391c08f81bb00f213d40fb82bd00e23b1456983ad100605aa038c07d1c8e047c03c81f7057a01c406d81df03f6078c711824f02e603940c2852d08c60524612847501aa00943ac878706420c0414091970342345a0a4c52d2039047e09482bd00e2036c0ef811f05fe2afc56d843f12e5047e55582db151609c44b985a515b5036e03c85f90bee07ba03ec2bd00e208044bb824d00f23c244ed407980fa44ec1268e47172e107c15e901100e20c6403c8709070e05240a38a010602041c1aa816b2036373203cc07d227609347238b97083e1cd415e8e131c8e3dc439285c7057a384c36f81471f8a40ac86d839f00f101f672382bd01b6047c20e807d0de2357a08fc2bd04023d5206dce47057a0f440dd820103d501f656e86e5155501e61b88353023d00260c4826d00fa0fe4052802107ee0bbc00486f100f2036a004c02107ee1ccc1fa86890842235c004407d831209b418a8091014a0b841c68079026201f206dc3871a8900761a680da801309b400e831f059e0024048c021066100260c78009078a029402b80790671007618f832707e60dcc16f809106820074052838e864f05cc0c7831f88fa0b3a0ddd1af03760e44631430b8d9a260a172cfbb1a310afe17782f7063d0a366b0868d1ac5092e146872b163105ae2a7842902d50896115824b04490ae62f590888537177c78b41e583ca0a6c4ad429991c2244489789128443084c10c82bf0b1106de7968fde823b02942c380a508fe05ec2c2858721790296052811d08e606dc8978344836f11cc08e80a502261c3c2118fd4823b11cc1878191014a1c3c090800506161b3c33680bb870e2262052c191014a11cc18780050239029624782b908e60a640c880bb014a0d04089811d82420e1c0db40bb869e2d44072821f129a04dc09e8221228e006a052c36b08e6058c3848553207e37ac330909f0b1e029434385cd107e091c28780bd01760474129880e8533123c136847302c60a64058832d06c20ca4384855303c20c9c25e84de8533123c239816305320cb41b083290e12154c1a1811303c205a424a83268533123c23982e505320d2406284910f010a6614c828c875304541a2429982c61c242a981e1097a11cc1988347022605a43bb87eb05320ea2172c34708e6058c205848908362a8c3848553022607841728169092b12f43bb87eb0531102e2478af7207e102a248c2ef0d85123e244848f0922032c1368315117a02cc3bc87630de60b3a248c48f062a06441b58fb10252152c088448f88e60cc2244c19108fb1c9c146447586e228744074473804209b2143c2fb050d0d7e1af90c5104d11966bb84651b161a446c444659aee11943478d8688cb1a346bb4463997630ac1f28cbc87230f6463641bb87ca06ea14bc2f5115904ae2a8812a81eb03d432782970721117e27491a887fb15141fe40f58c9e03d41f083d318c903d662e83db1b2101f603e851101e911662638122888f05cc0c3444180863e62151c2a3159105c608a8170887f0cf4475443d8c0a40cc1784437892645aa166c4a90a9e0b3439f44338a4e3dcc32244258b1a453a165c54f1f5105b60b68d0084970a74058897c8337066c165863d04950b2e1658af6865f05940ce802f0c6a058c003800306321bd45934319800610dc197831d005e18d454642d3863244220eec3e10849004e384835517460dbc2b081630aa209cc2cf85970c5618c437687b90a7635fc26582d30cbe004c17d81dc800b001455a41e7800a079a018c0050061109600284a48847001457f4421800a1ffa20dc0051625102e0028af28803001425143f9800a25921fbc00514f50fd60028aa687e7001455b43c5800a2ae21d4c00516010e3e0028b0a871b00145864377800a26da1b9c00515950d860028a2e869300145474345800a2a521a0c005153d0cc60028aa0865b00145254329800a28f2193c00514850c7e00289ea862b00144c7430f800a257a185c00513010bb600289fe85cf001424e42e5800a2bf216fc00513810b760028ae0859f001458a42b9800a2bd2146c005162d09b6002893084d3001448d4257868e228a027c96d01662b02020c0412282013c12b8269042d09ae2f78fc116a61bb2020c217008209a61a7825d81ca061a027c6812281010610b809b043e0974027824500820302027c6350ca600bc027425da282) (ReplayFast.packedGroup 6 0xac0268d5485bb23542854191870e0642169ca11097506460c88583041a17043098615037a161c39942bf988a085c6a5429d853a184c30a82bf05932bdc1388932858b16146a442bf8b7a17042438613053a0b2c16742ad84ca1614637429d8c2a09ac136861503d609ac24389270b8216f4165429b89520b2a14bc47701b509fe63782551b510986185896084b7367413f8db6806b09946ce402b9a2a00ac01a8c5884a3045408b89368227260c0898221952e04544b0421d9b5a36945398d0683d3319c0f48c6e839715fc23941c98d3e18820decd491a9e099462341b5821a0a1a0c7c16522b905568ce8538824710a425491130896215a07fcd591a92083c6a640e78b8e039a07bc18b039103b608389ae819b0874319405b88aa016a04fc0c5043e1e5a046c0d518b5016e35281ee80b300dc01d82d280ab157c02a8f731f2501562af86d9013e39da028c5eb1e0d01360c985df00b218943c987990b163f3a019c62500b2177c1288818805b01a479740219a2e01342c280510066103c01680210a120a5c0528593031d0136019858304d900ce2c280331daa344a019c50900aa00b41da80db1a2234540288d1909b601340f18089011609b402d808d0f9a383c7798c7f0136006c2b18032811b175c14d4033898e01440168d190bae0ed42d888770f9a1f44707881105c21a2417286910926346c72a8033198a03fc282844b0e5a1c7c07b405b84da00b468c85d70b62014465581bd08e61f343e881211c1e204466282e10066124c72a404d89b6015401683b501b634642eb8d111a2a03b4655805b037a2f843e687d318fe1e6401b804d1a160654136808d067600840328123057e33cc6628d0f006603f4181873b055a03340e540ed80a2136c0168d190bae088c63f8ef30f7e397414d405580a2102461c80551a1e054c0aa8cf3198a11cc71d405580a2102461c83ef1a2601540168d190bae142426d82c90fa61e640da80ed04b6084c1308fc904420af417d8cf3029e331402384590b41096e0168e931a16415477c82ad08e60c0a076cc391a2a32ac076826c836b01442048c3907de344c02a802d1a32175c26d82c90f9e1f9468a8fbb059e1ab416f81c101de31fa028c02d1a3221dc5c280511872096c13f81f71a26344468a81b519e63b2453984691cf21634233846b080a0eaa0dac051005a346461c81f71a2a09fc688825b1a2621dc5c281b5088611242748fea836b00b468c8051187209fc688873d063d0146805802d1a32345412f82251a22344c7358f691a3e1be4690402d8636344c0168c390826014468a81fb0b523442028c583005a014461c402d805a345420681b5004e09b20dac327005b161418d8d1304aa0ca430781b5080e34440168055059e09b40768493004232ac162829d0f9a383c16e85b50b72346c7868d1e858b21dc5c285e10bba17946908d1d1a1609847e487330d0e0b143178078865316142398297857e3cfc68741b58636344c12a84071a221a2430b81b519560ca45ee87cf0fca0a5c21a86a51a350ca62ee85e51a3a3a4c68541b58d12095402a80ed036a0b7c68d87e10d36397468e85dd05390c9e2c18d148637161418d431f829e331218dc3fb0a1d0c566808d7109ba36120b8c17112050c3e2a782cd22ea0fbc32241719202236c47f817111f10bce1ca852710d90a9615284c31e890bb619e843685cf220412342e187a2182216fc3d108010b761e88e5e85930f441dd429d87a20ee214dc3d1076d0a5e1e882e680130fa4004428d87d6002213fc3e30011020e041800884e31234004426b89320022132c3e10011097e1ef800884b70f74004425587b60022112c3d90011085e1eb8008841f0f5400441fb87a600220fbc3e50011079e303800883bb180c00441d9853a0892009c01308e50736179843c809f013c48941b5805a077202cc0590535069e34d8254833325d413240df81be11e20c0c4f7110904b606f87b88223016414d8795102a09442ef86250ced00a619f802906f225443d985491fdd0346089812d022214442dd4081843e0d3c1b483348093161c07a402781020022007c00f030201242e7826d004e2d741d940a184721ba4729852b085a22d2013c0a1033241242e7819910420604136855f00923a64569900f07de003c01381fb041e11bc068838101250666410818104da157c2e780491d322b4c80783ef001e009c0fd85030b3e18b444d8103020e05b2050c00f0302000402485cf01420ecc569807508aa069c136801b0abe100c264800d16b902860c0826d0b9e01241d9855f0b9e01240008ad3201e0fbc1f6820f004e003c0e680a104b6140c867831b02d61aec26480791f8606640c340a187da0ecc0ec8e9f03ce0a32007d00f077e00040248ad30b9e083c013900f03f6208400780a109060fbc2818075036a00647d184cb0d66024a0dac01b020605b2092c1b51ffe117427f842b09d502861f683ef0a06153c22884770d5a0b3c0fb8464801f0124569900f07de009c0fd85cf0a06097c8c4804901fe003c050827f024905b60b6821684bf097c1648e1283cf3a7c34786911acd07663568b5d059d06060c0900f07de009c0fd8d3c8303403c1f683ef0b9e140c0dc81e7201e0fb401381fb0b9e140c61281d900922b4c80785cf0a060fbc01381fb231207dc0bd81811d52)) (q (ReplayFast.packedGroup 6 0xbdc1144085810a009c47b40358872085a019c033055e056c12a81eb1b5900ce01982af006a36920adc033055e31ac01ac1eb04fd00ce157803503d600ca07ec2cf05c63ea201acbbb01fa056c01a82e3065a0b2c02181711d7a36da0b8c2e3059610a416784e90235056e60a8be90b8215d201ac2af02b605c46cb81eb006905c6321815b01fa0f240b88a730e7a3924677814f1a1105c67248db682b703f462f8c730b820eac2e091cf065903f607e81eb18dd03f60fb80fd02e205fc3218bbb02b505fe0fb83b5177613940bf829b180a05aa0bfc73d0756163414d819082e307dc1578dac82b70a6c602811b865a05ac02183b10b22163426a40fd83ee17f412d829b1b2d02be1578db2814b0a0c00b40a38bd60b8c214807b1e1e0d4a036c3070cbe0c1202cccdd18b6053c6814051814a3562019c2ad1b5900a66568d271a1a00cc692401783d60abc00b83711c92083a00bc0170e36014401480a280a3014415781eb06ee0f2446e806900ee0abc13280170e36171435f805105ba07ac0188f35011e025418a869d0daa38443368d2f007643b414386b3043e01b402c84ff0252056c3b888290e0a029612f8d4881470abc02881eb06ed00a6034919f079d005e05180290b1a07ac02882af0b8e07bc03483cf06c217242d582e1100600c404a808f1e5a3cd468a83731926078c01283830cd208ac72c87850f161d9c27c819317fa364c6828ce5046213cc26682b501fa046c65d80af002d028e014858d03d6014415785c703de01a41e78591062a0c6c34e8653014a028c4268186814707bc04a86ef06e61fb409480a281ff324412f8c9a814701dc04982db0402056c133891f0eda05c43da827101fe296a02cc2db0422047a014c31d0d3a0c6c18a8051055e07ac1bb806900b23f84014405986ee23745cb85f9030e01640c590db047201b202cc39f014a09ba014c1eb055e014418e831506361a741bb88dd0c6a00a41bb8069012a028c79a8f2d11ba061c052826f109a0e241cf4029855e07ac1b0806906360c541e782d7057201641338f2d012a3cd41b980a3051e0b6c48f890b115e09c4455802914c1016602c8f2d0701016640390ff011e3cb402c817f012a3cd405182d907130a3c18043818d960c5c6fc431d80a20abc0f5831d06ef0c840f7431d80620abc03482e103d6200c1bb82d709f22d0c1c58f2d00760e0c334838109e60c7436586a087070b5c0f584f900d22d0c1c5803b1e6a0b7417082af10060c2c0c3816309e621340c1829511620c046ba43818cc63d9c57d437780a20abc0f5823b06e70d846d986f91b550dc615781eb01c223740244265855e07ac6a741fb85ba04644a940cd819a099462d81fb18c50996066825504ca363a1b5c8a90bb50d8e22d8393124e353c0758c868467091c119422d8726249a0b3c2cf02ce37b2033c06704fa14c45a04067864e09f4116806686c336c46dc825f1b3d0896062809d1b85083e6a68d4f03f63522070c0e11b26363c1128d9a81c303846d0820f1b5503860fd825f1b4d0016070800484db09b400242cb85960012101c20300090b161628004855b0ab4002405580aa0012187c30f000909a6134800480fb01f400243539f4200121a8ce77000905ae0b58004859b0b34002423f847e001209dc13b00090d262368004868b167400243418c8a001219cc85700090cce417800486632d74002432d8e7e0012194ce9900090c9e2ae8004863f141c002431b8e4a001218ac72b00090c2e3948004830b0614002430389660012172c4b100090b8e254800485c315fc00242df8af6001216ec57900090b4e2a88004859f153c00242c9800a0efc19942bf895a0012157c58700090a7602b81470de20c5214dc58300090a1634285fa83d716140024031806207ac49342839c520012024c0050b0a0124002427d8c4200ac30c418983de2e8482a41238852158c04c4005800a0622070c507077e068c07080e502f6048c136829b0e7e0b34021885e84db131c15741eb83d60b22119d19707262902116c621005637da10ecee91e6907261b1861c816f02dc46f40ff92a20b8c52a40a59a92356407f825f08d6353a002c473024200140528509199d04ae266828c823307240158f90821f043c1d94091990634ec0758cb0806309ac1388af680571854015850f012100ae015829d0b7a161c2c28dac8057185477680910b0e170c14e8d15043a16fc30a85c1006202442de82cb0256184c0158db1050a364c5fe872f100608b437d8db3090a04647b7827c845b18ec31c86c5056904ae2de85c101220b2c2e1829d1a2a04ac0628d93045a324a048c29d0b8616f42df86130c2a1cb4399812d06a209b41698d15024208c4048421d80560a742de85bf0c26185410e872d0e660d441698d74843b00ac14e821c845b10ec10bc22d148100c6015829d0c260b3c0188217043b161c6ba40318c260b3c01585c10b7a16fc10b803115460e8c2c382cb018a0e4c57b40318c2616fc2de85c10b860a7416782810b0e3454165828505062bdc6cc8ce9087600c464c42178b0a0b3a101c583188d0646119821c819b364c63382171b4100ae106829d0b8218540c88d47175e353c5d882bf1e420b740c8829d0b82083430a8d4f175e351c15f81e30b8600842df8d570b5616f41018d2b1e422ec40668cb31aa6) (ReplayFast.packedGroup 6 0x31e403b82fd030a0a6c0a19186829f01fc11c40bb8efa26143678117050219b409080ba828f0f9c676831f01a905162498ced053633a204fc06b013d049e6548ca502a232e2088c151191d03d630b802081d30abc6d540db857e433a061c34d01d103061a282e303d6046407a408583d60b8c633402f868210a417182cf05ba068c1e5802704d600347968b2d165e35bc3b784f504424732006c331068217c421482e3059e11745158635001a092401784c503c1020e19b8177028e1bc467d404f86760aa2010c1eb009e1a0417281272056436c07280c508fe020c0108f0f0186459c7c28c2504590086041804f0d020b9409380e508fe40ac86d80c516a20c540108f9722ce13e404a8305023e38e40f78ba10109008602786810106049c8158b5121b6031418a8021049e1a2402b80c120423c9c0ec8c9b193e32746518c810b5a174c31286e3032a19d2060c315024e013c81590db018203140ec8c8e81830bdc17a89f8810b348c64780351b01020e172804f0d020b7409380e50902436c8158b5100420c6c00b86a5073e3e5c0618f590b2a1bb415e80928043013c34082dd05ca008430585eb012a254c72480cc8043013c34082e5004217d407a847f037e0252010c3150106013c34082dd05ca0084142847b03ae20b4182811f0539008618a80830b1a166416e82e50636013c34085f907820f241e68095100607bc0428471018244cc04980210609021616e82e51e4a096a041c5970b1a1664172831b009e1a0481590db01ca19ac3ad847f166609bc2fc85eb012a00cc0a28083010a0442027c127030a036c02789f902de285a027c0db029e013c17887b30eea417c18d800f0dad013e06d814f009e2b1a06dc96f03fa0c6c06d404f822a44bc6e5876b0eea1bfc18d800f009d053e0ad817503da053c46c882511e505d618d8298829f0c6c0f6814f11ca0ff4471414f83da056c14f414585ca025407a81ef010a002c1728927002e00440f4400b82c6002c0b5412b83d6319a093c315030d046e18f9066822330ac620811118e1002e005853320ba046a005c00b000e46a2075c0ff01d6353a047c1b7011d048e04580890035031e51b8a45018e253a085c2f506fa1edc3da87d90eda1d14081c02704d607740ae812b0e0903ee2ad812f022a151c09383090142393c37d810a81b726544a383fd1309035e110816a81a707ac67c40c1872a0514194818e817b130c2ed40b7989a334c0a78cfc815717ac16782cb08521a6c0918174807f00fc05540a387320a0a050c4d704c5026e1b780fb1b7901ee157806c80df0aec05b406d83d6038202dc327014100b60f58d7480430db4036400f80b600b404d800707860ec402d802d013601bc19881e300f63c3c00383c3014602f41e680210796003c2e78b1d023502f62e3800c814716441d8409b805a078c02d8f0f01360f0401082e3063205ac0518103020e0fbc03d918681470b8c016805b03c63c3c04d83a707de003c03d8c3d070e028c42f81868147078c0c4409b900600b402d82e308520b741678319013613a40d8409b85c6078c02d802d00f607dc6ac407b80d2034a016c05b05c60b3c0f18f8b005a01ec171823c80f7078c07e805b0bd601ea02dc1e3068a026c07e8faf00b5026e0f5834103c63d84171834503c603d434f824080eb01ac0c3405b86820b8c1678f8b0446036a010c249074a200a007c00f03c602f42fc8021139640845a88186801f078c05e807500b6034c051800f0525016e0f180bd059e0b8c03a80a31f1607ac79781ee8043078c05e80211e1e078c01082e3059e03f47c581eb0b7a026c171805b163d026e7e980bc8043078c00780bd00ea0b8c167802101a63cbc7c5400f817a003c1214021813600840f881f31891026e04d8020817b0d047498344813707d4621408185ea0d7a03cc1eb02260484667406b813601ac8bc80c1008608f40359179030a0c5488680c50616026c060804301ae02f404086a7065e087c76985bd0aea0e1c0f5807904b205b205ec2dd1eae1eb406d4081834e0a5a035c18500d602040ce806305863a9c34280bc833b020423b806b08aa04260f580cd882e0332040c06b08520b3c0c282dd068a113c0378369062a0cbc0408eb705862034005810904ce16f42ba819d061619941c283871f5a18ac504887d1c4205b2133c06b08aa0d140c282dd0852113c04082c3047b07ac0f7419d84d2120c185828a82130c2c212408186d201bc11e8e2b017901ae0c282cd01fa010c0408ea700d6018c1c381eb1dd205b2040c32f0dee0674040810902d502f61b48185069e02f4728864d1ab60672132d02f048d09861a7845684bf0bfc090425b83de190c07a41f7988e07dc6a74255855e353a121c0fd17060a0a11cc49301660dfc71242318bd609f2114d00f0489057e13086c702bd088608184c31cfe00fc1414217830a051a0a9c0d51ada054c681421185ba14ea107c54d0a9225f20f3c247041d020e04181e718d903fe07f8c9280ab033422080f4802300441e78dff0b1a0ebc0f79179006e0152107d19711f90806185818683630b3c08d840320ba05c4005800708bd064e25f81150dfe151c0d8419188520b740ba8344831709444de411384420a0408b811282ff1c741524001869e087c12180011c0618d41b48ddb01b905c6222832082b7))) (q (q (ReplayFast.packedGroup 6 0x6a0bbc00303bd05c612b801a82ab09ac00d4027804e006a0a9c893003505460018424829f16bc00d414d8006066a0a4c1b90035051e0018b30819f033c00d4101800604020a2c2dd1ead05060018ac480a7014c00d4127800621e2092c2dd0385044e0bc801a8207372c00d40ff917e006a07cc003194103de16e832a81eb1c6400d40f183a2006a077cc25003503ae63a801a81c7118400d40d98fea006a06ac757003503360018f0a8183000c76d40b785ba1b62059c2dd1ca502c6058801a815702cc00d40a58926006a04cc0031575023e0018ace811b000c53a407f80062c12039c0f9003501c6078801a80df000c334406d85ba36fa032c07f00350186077801a80bf000c581405d8006299a02cc0031389014600189b0809b000c551404b8006293a024c00313250116001893a8087000c57b403380061cba012c0031631007e181801f0c9a0e94523401b9256006c0b788e680430c7c0a083c680372454185898a80230b7418f82cf0852068c41f83bf000a232c4e1836a801704641a24003801600443788033004a006c19b81eb062a357c144805f0a9a000c16d88bf018d000e001800b00221bc40f580f51c950046008801b03d6008417d91368067004400d81eb00420bd4019803b85f634f2019c00b00360bd400880210352009419f81eb0de200cc1bc87b31fe200d615b8d5e80670c544b88359032a0662008c01105ea006a008c0250036004401a835d107a009400d81a106ea2612008c011007600cc01a403b804a083c00d833f06ba0de43d988310f7a006c54989631082243201ac02512b21df452940338066009400d831b00422a4c4b1890d11e2038c1ad804114f900ce16e8025041e0c540c3801b00160cdc18d80210efa0c44175897d11ce0434144831301b2253a012c01b063600940b78b06804b0c6c4ca401b862a25bc18d831500c22b42008c2dd062a09744e6400b8016000c07a81eb01b5002e18a81870006008404581b6800f1c242974003862a001c001892a800f002c003801100363c6c7fb815108ee012200dc1eb05c2200c4b882e503c203340a781470d4a1a7c31980fd090611c406284c501ed00460c3800702f607ac170880300420b948c38121047e078406680110c6606bc129401183d600d40f0400785ca018c7ad8f2d007a00ec003806d08ee02940a8400b85ba061c0f5802105ca002c0c1831706460dbc008821d0036009456a820d06020a5402e80511a9d009601082e50416403c1de80eb024d006e1588ae506f619641148112802307ac17281b8801707ac17281b903d60b940328e571e5a00f401d800701d632d2003cf2d03d600d2001c003000e002c01082e503d607ec066820b15ca00d2001c00b0006040c172800303d6002c3198147046a01cc00880328007001c172802500062b940f581bc8007001c00580210036082c00184ef006b0b9402140038016008400d820b0796000c0038147029e0924172803504d2010e35281d6806b0084005801b041a087400382e503d6049c35283628037009400d803503d600ce1728c25124e001c0058021006602341048152806b002c0a383cb0006001c0a7824905ca09a40de401b8016051c00d8121004a0f2c001814f049213d427780c9008a00cc0e5848280670b94612801703cd006e01283cb0006001c0058147029e0924172801b09ea13bc35282e10726120c6128926803700941e58003000e002c0a3814f0492008417291871c8609a4612801b124e012c8df80d5041207fc0d5814d05aa02dc65f8ce118f60acc037401b804a0f2c00180070016051c0a7824905ca309449380d500b20b7c6b788d5086209bc45c801a804b0b74003800b05ca0f2c18c80aa800f0b74005814705ca392475e8ff7059e001c0a28025079e10a40af8155013100960058e490b520302005c00b004a00cc14180fd0cb20ac2019c00b004a0b94036800b00d207ac0058ae5004a0b9407f800b03b200a600b808e804b0b7417287c1047600f43a7400b85ca200c02481e1062a07ac0c380250016096a012c049062a061c4b881eb05c2078440183c9079600945a880290d5e2bb423b8253008600cc2e3815080670b7417283ab02920492014c1e1201e084c010402585ba0b940248315030e25c40f582e103c2403c401802103c61a2427a817b027e1dbc0b581bf02e211bc1d683ab109e40740388301006600942d58177050200a40d287850f22013401a8c77193632046138427193d013601081e305ca36bc65d8d35009a36c20f0c2e50479075e22d8232824b0b3c092404d8b6e0132070c1eb01c105fe13b817e82030afc080405596aa01520dfc219004106de18f851683230b8c0c841b1804239b20d3c31f0499067618f88a6832f0b4c4594195832e0082070c41501c1063e18f82c883130c2c125417785ca0a420bac31f11d9046e15f811a82bf0b8c7ae415b863e38320a8c2e50d59053e3098020828f183401041458cb240a4010411385ca07ec070410385ca1a7c0c840b9953202e452240bb8502048433680bb0226040c4bd815f028a2642081c14f050202ec089866d02421b344fa87770fd60d0c05088550206051c57b41038686028442a89f50eee1d143b687790fb20bbc081831f19d9053e05d8b030502044c5748983029e28541778121092602cc11c8ccb199a) (ReplayFast.packedGroup 6 0xe401782bf004e02ac052801f001a0314004400d807200bc01380a5001a019419e8343030e058c00b80330e122a0c4fc8dd705f609cc0d4801300460852013c33d1585007e37882a303d636ca00bc5fd001600cc00b833d05ea05bc1be87b30f6a1dd43a280e30e0a1afc01383fb019a007c5754027857e061c57580b7068a37ac07281c70599005e00b81eb188d005e00582bf005e005c1fd80cd003e353c0528ac2803f002c15f8033050603f405386610292061c0bd801e802f01944fc800b0c1e0afc01c805700662b1c0c68a83002e04b406f86bf085e089c036826301420d4452e866f0fce0c3418480cb20e1005e01c8057158e06345418033001600ac15f871b028a02d413b8109000200cc01c8057158e06345418355136a058c1cc81c1021e064c09280b1146d002e0178155004e00340178025005e002c04a8ae5004a082c00b8031048e013201cc02f0072009401c8187032a046408e4039863e010401981870072011c0be817b027e04dc1808305055e0154103812300ce0d5402980c5032e0274112819d1e22220202ac041063e00e40c3804702f604fc18282af00aa03ba023c31f00b6011c8c34055877e0152023c05b063e011a02dc3bf0072061c18f80410066176c28084c500b60c148738f9b0dd6321c031804d1f9a0b9a02dc04100720c7c1368033040e0224045805b190e01341ab81d480b701048bc811a80730c7c02d805d00722b5202ec05d00b7061c18f817b00b60abc0a4405b830e04dc02d805f00820c7c019812300a61c241698e4b09ee10c4108405b830e0c7c037817b027a04fc08f8069055e016a037c31f00e9017e0c3831f00be01bc03ac05d1dce2b52037c31f02f604f409f811f00d2104402d4069a3123bc4078405f830e0c7c02f817d02f604f409f813700d20afc0a440698c1e00ac0208053063e00cc38483ff0416022c091806906ae225440982450c9601bc44088cd036501be409853502963f42034c31f00820314033ca1d0201017e18f805d07fe022c05e8ad480bb0c7c0b6804782760efc0234039863e00e4261838a809b02ac0588a40808300cc026804080b73cbc182811f01210136002820080971c0c26e83f080870bec04d4041805e002c012402f811e05bc03f401fa30e00fc643401583d633b2008c1551a9d0036157812a800300340008011002a009408c8191066e00940bc85ed0232009c0aa855b0102053c4b780410d4e256200ac17300ea215409782bf002a061c1c381eb17662ed40698d3d02d6085c177810712c63e8c0ed401583d625f40528d4e8023003400081730086007c100818700222614302818f063e036c15f8995128e1b140448319002a25f459e80e7014a18e46da4015831e0c7c15f82cf085220fc01783a5070e01ac1968bb5002a392a008c187057e0c7c1df8a65031e080402380e9181a302c67580a50dae00441c2838705c206ec02d8730803f05cc0c382bf04020c7c1df804b014a25f4007883f005e251c2f3806b01aa00ac124832d02d627940a284c5003d012e15f8d4e8087003401282af03d6019a012c15503ba07ac074400d80020122001c02702b9000600081730006061c0208043061600940ee8155001a0b8c167807d004e05440bc8c95056231a2012c0410616010c167800d00fa18d42ea8024801b0b8c0f58067070e0034166806b01821f2a006c2e302920ac400640438162010c0aa804a8087010c058804a8087010405382830732077402180270519010e16780a702be18d43eb881b0d31010606281d9006300c4004c1eb055e324a001c00100ea111c0018009065a0a0c093815101f244cc1a2883f07de03343768029870e024a004c00302e6002431a80fd059a0c3c1a081a3007e08ec179838702d9002605385d5007e2c1c08a80fb10aa0c7c6674003800602ac062806f057e053464b8153014a0622001c04315f203645204001801200a42238001202e01d457c8001857e01d40b980ab000600040208855063e0efc0128141014a443464940418ab603ec02f811314d1000600182bf00ea0da403c800101ba0be417f809e800702ac03a80eb01ea1dcc3bb8dc70eda0174020885500d20c94001804c80d305cc04c80bb039200040658143023501060978133019e0684020809880bb371c034885501f645ec02e40699b8e0afc0b9831f077e0504065910d237202341b28161025202f41c3811118f900a6004844700ea00a40348027040501a61a7809515ca021403480b90356217403d40b995ca005c12340699c620662014c34f00ea00a4718806915ca0662034c027006204aa014c027006201d40958ae5010a03840348028810b05dc0cd407582e60802004c44706160024012912f00fd0026007822b010a0ccc897877d1b8e002405c813303921d4419b400986921f541718173004e05540ee8009051a0ed41cc834100ea0a0a042c30b069e05cc042833701f62c1a042c00f14460b8c042831f03460efc03a8b07050604540238cce810b009c0aa8085005e018c49481ce81770134068809880170654005404783f2011c05e40b9942e02e4558401b81620ba2001c0030176006a017c02f003506860018a208217042c00d419b800609820ccc00304c90656001823083070bb400d416785ba059a033c00300cd05e6001827c8063000c01840918122)) (q (ReplayFast.packedGroup 5 0x440018339000e000c076815a8023000c0028021001e19b48cf85d10db604e41578b3f063209ec00e400f86160012006c30b0cd900260418001035a26fa001c0050616000400389bd0016002410e800305b600940bc8177233e0a9c4d5912f126d000e0008007137a002c0aa8009043a02540028003126e0bfc00640038002001c4de809500ee001408a864100060d2c1a3876b00f2267c3ba82ff0dfe029c3ed400b8002001c022912f00b10026000821d000e26f404a800505020bbc08b86cd0cda33b466c8ebf05fa33c40ee8045108e0142003c185000b00cc003896f000e0124005800905ea0014003837d02161edc3da87630e8e1db43a2897d014a0034007805700220bec15b86f103d602ba008c0a5000e251c032860520a2033c039804b08760b12007c31f04a90036157802c8017001c4c24009800a001c0248121000e06ec4be80a503d6005a002c00712de0abc0f58007000a0044024400585ea07ac4b881870e12001c004816b001e00140dd894700161bc435b81810085002e01d8034801325c438480d703d6333a003c001001605bc019800905ea00e402b800700ee0df43da876d137a058c11b813102521edc3b18ab11f36032c03880a701620494063400b8072015c006800b031a2b1a006c009000e00e402b80330e120b4c1aa818702c6003400c8013158e028c0c94019806600e402b8009001a37ac56386bf02b21bfa009c037185200fc05f8019085a059c04e80f71f46132c19a80b302fe081c14a400d8162029c51b801f0011002e004800b014e02c400f8a2880170004003800b006e269c00480770072015c0198a7f03ca1bfc3bb876d0fd605740ab8263116204a435f8f9b1bd63ada005c001134e058c0048007001600cc384816b0506088420481e518f900260038077005e00240b7818315d5001e006801305ea05bc1be87b30eea038c575802f00260bd41be87b30f3e1dd43d887ef02de00e402b800d030e00cc01180c70162006c07f817115321444289810d06aa02a45588273000e086c056822f0c6a067c09682a10d7e0bec0e68a1680470bd41be87b50e8a1ecc3ba816f1bd61afc10281cd1562285c01180a705d205a40da8a988047058c0924013801a00e402b8033002600246f586bf01422b1a004c275005e2b0c052800903d62b1c04b8115002f0abc6724013801a061c0b1803900ae00cc5638115031a350c05087790eee1afc3d0876d0206274c51b8a8313f22aa41aa812d05f60dbc13986350389003619e8017001600341818013003e029c11e803900ae0e640c98ac6803f00cc0c3816300720492009c347067a28da006c33d0016) (ReplayFast.packedGroup 4 0x55e07ac0008c47000200140a4806b1a9e018464340018016001c0018001011603242618174800f000c000831f000e002c0448005001a00441a680c301e60bfc7108ad480030004003800b000a0034185800f0012021c00a8001000a001c006800b001e062c004c34d01e60022007c005000e002c0068bab002604841a6800f0011004e005825f0009003e1398105072d002e19d8005001a000c0038ee70016003c1d08009135e0c7c28083ff0051003e77381eb0021002e0008007137a0014006830b1dce002c00780130556005c04380190c0a359200cc001000e267200bcee7001e003400283a10de1004e0068005000e00441d08008802300040028007137a00341858010801f00040028ee7000e26f4006830b00060c7c0078011810e0944676400f80020cec00380051dce00341d089af069a000c18f89bd0616002c0d8800f007a04d413b86ef103a069c181814721d1003e003833b135e000c526811a801b00440078003001a248c3589133031d003600280110de21ac40068013089a0e5a009c005002200341a686f10d62001c1638bab05820c2c6f24011800e0014008800906ce004c154804f1756059413c82fd05a2074c13d801d0019004e0028007002200242e8800c8023))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27181 : (runProg 6 (evenMask 217) (s27181,get4 s27181 0) p27181).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1.H1 := by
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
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
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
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
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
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
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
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
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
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
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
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
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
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
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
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
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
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
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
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
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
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
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4185 := (m.poolC true [13, 62] [16] 0 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4365 := (m.poolC true [21, 62] [16] 0 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4465 := (m.poolC true [25, 62] [16] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4729 := (m.poolC true [61, 62] [16] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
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
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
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
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  intro h12 h24 h44 h60 h63 h64 h72 h76 h78 h80 h88 h103 h106 h124 h127 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s27181 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3763,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1023,Z5378,Z1023,Z1023⟩,⟨Z1855,Z6606,Z1855,Z1855⟩,(R u60 Z2639 60)⟩,⟨⟨(R u12 Z159 12),(R (R Z4310 u63 63) u127 127),(R u12 Z159 12),(R u12 Z159 12)⟩,⟨Z1307,Z5606,Z1307,Z1307⟩,⟨(R u103 Z2027 103),(R Z6964 u44 44),(R u103 Z2027 103),(R u103 Z2027 103)⟩,(R u103 Z2823 103)⟩,⟨⟨(R u65 Z440 65),(R (R Z4819 u72 72) u106 106),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R (R Z1462 u76 76) u124 124),(R (R (R Z5846 u63 63) u106 106) u127 127),(R (R Z1462 u76 76) u124 124),(R (R Z1462 u76 76) u124 124)⟩,⟨Z2239,(R Z7346 u44 44),Z2239,Z2239⟩,(R (R u60 (R Z3075 u44 44) 60) u64 64)⟩,⟨⟨Z767,(R (R Z5173 u78 78) u106 106),Z767,Z767⟩,⟨(R u128 Z1639 128),Z6284,(R u128 Z1639 128),(R u128 Z1639 128)⟩,⟨(R u128 Z2478 128),(R Z7713 u44 44),(R u128 Z2478 128),(R u128 Z2478 128)⟩,Z3463⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3854,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u93 Z1076 93),(R (R Z5414 u63 63) u127 127),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1871,Z6696,Z1871,Z1871⟩,(R Z2679 u124 124)⟩,⟨⟨(R u65 Z232 65),Z4474,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1354,(R (R Z5646 u63 63) u127 127),Z1354,Z1354⟩,⟨(R Z2053 u39 39),(R Z7019 u44 44),(R Z2053 u39 39),(R Z2053 u39 39)⟩,Z2872⟩,⟨⟨(R (R (R Z508 u76 76) u78 78) u106 106),(R (R Z4869 u72 72) u106 106),(R (R (R Z508 u76 76) u78 78) u106 106),(R (R (R Z508 u76 76) u78 78) u106 106)⟩,⟨(R u93 Z1489 93),Z5980,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2314 109),(R (R Z7510 u24 24) u88 88),(R u109 Z2314 109),(R u109 Z2314 109)⟩,(R u128 Z3199 128)⟩,⟨⟨Z904,(R (R Z5221 u63 63) u127 127),Z904,Z904⟩,⟨Z1736,(R (R Z6450 u24 24) u88 88),Z1736,Z1736⟩,⟨(R u113 Z2516 113),(R Z7769 u44 44),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3531⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z3986 u72 72),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1140,(R (R Z5480 u63 63) u127 127),Z1140,Z1140⟩,⟨Z1950,(R Z6811 u44 44),Z1950,Z1950⟩,Z2757⟩,⟨⟨(R (R Z295 u72 72) u78 78),(R Z4666 u106 106),(R (R Z295 u72 72) u78 78),(R (R Z295 u72 72) u78 78)⟩,⟨Z1396,Z5723,Z1396,Z1396⟩,⟨(R u45 Z2089 45),Z7180,(R u45 Z2089 45),(R u45 Z2089 45)⟩,(R u60 Z2949 60)⟩,⟨⟨Z558,(R Z5079 u78 78),Z558,Z558⟩,⟨(R u29 Z1505 29),Z6052,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2332 45),(R (R Z7638 u24 24) u88 88),(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3327⟩,⟨⟨Z934,Z5305,Z934,Z934⟩,⟨(R u103 Z1797 103),(R (R Z6480 u24 24) u88 88),(R u103 Z1797 103),(R u103 Z1797 103)⟩,(R u113 Z2551 113),Z3633⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4156 u78 78),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1193,Z5557,Z1193,Z1193⟩,⟨Z1976,Z6848,Z1976,Z1976⟩,Z2780⟩,⟨⟨(R u103 Z344 103),(R (R Z4757 u72 72) u78 78),(R u103 Z344 103),(R u103 Z344 103)⟩,⟨(R u60 Z1417 60),Z5781,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R Z2212 u44 44),Z7255,(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z2999⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z5125 u78 78),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1564 29),(R Z6208 u44 44),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2412 109),(R (R Z7673 u24 24) u88 88),(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3393⟩,⟨⟨Z988,(R (R Z5339 u63 63) u127 127),Z988,Z988⟩,⟨Z1831,(R Z6542 u44 44),Z1831,Z1831⟩,(R u49 Z2589 49),Z3689⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3773,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1030,Z5385,Z1030,Z1030⟩,⟨Z1859,Z6624,Z1859,Z1859⟩,Z2651⟩,⟨⟨Z177,Z4327,Z177,Z177⟩,⟨Z1327,Z5615,Z1327,Z1327⟩,⟨Z2041,(R (R Z6976 u24 24) u88 88),Z2041,Z2041⟩,Z2840⟩,⟨⟨(R u65 Z452 65),(R (R Z4831 u72 72) u106 106),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u29 Z1468 29),Z5853,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R (R (R Z2291 u76 76) u106 106) u124 124),Z7383,(R (R (R Z2291 u76 76) u106 106) u124 124),(R (R (R Z2291 u76 76) u106 106) u124 124)⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨(R u80 (R (R (R Z825 u72 72) u76 76) u78 78) 80),(R (R (R Z5182 u63 63) u78 78) u127 127),(R u80 (R (R (R Z825 u72 72) u76 76) u78 78) 80),(R u80 (R (R (R Z825 u72 72) u76 76) u78 78) 80)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6362,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2490 49),Z7719,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3491⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3864,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1091,Z5432,Z1091,Z1091⟩,⟨(R u109 (R u103 Z1899 103) 109),(R (R Z6736 u24 24) u88 88),(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,(R u113 Z2713 113)⟩,⟨⟨Z249,Z4538,Z249,Z249⟩,⟨Z1358,(R (R Z5662 u63 63) u127 127),Z1358,Z1358⟩,⟨(R u103 Z2058 103),(R Z7061 u44 44),(R u103 Z2058 103),(R u103 Z2058 103)⟩,(R u128 Z2880 128)⟩,⟨⟨Z512,(R (R Z4887 u72 72) u106 106),Z512,Z512⟩,⟨(R u93 Z1493 93),Z5992,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2318 109),(R (R Z7567 u24 24) u88 88),(R u109 Z2318 109),(R u109 Z2318 109)⟩,(R u128 Z3306 128)⟩,⟨⟨Z920,(R Z5240 u106 106),Z920,Z920⟩,⟨Z1754,(R (R Z6456 u24 24) u88 88),Z1754,Z1754⟩,⟨(R u113 Z2521 113),(R Z7777 u44 44),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3572⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4012 u72 72),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1145 u88 88),(R (R Z5498 u63 63) u127 127),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1961,(R (R Z6823 u24 24) u88 88),Z1961,Z1961⟩,Z2768⟩,⟨⟨(R (R Z299 u72 72) u78 78),(R (R Z4691 u63 63) u127 127),(R (R Z299 u72 72) u78 78),(R (R Z299 u72 72) u78 78)⟩,⟨Z1403,(R (R Z5742 u63 63) u127 127),Z1403,Z1403⟩,⟨(R u109 Z2128 109),Z7219,(R u109 Z2128 109),(R u109 Z2128 109)⟩,(R u60 Z2960 60)⟩,⟨⟨(R Z562 u76 76),(R Z5092 u78 78),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u29 Z1509 29),Z6080,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 Z2337 45),(R (R (R Z7645 u24 24) u44 44) u88 88),(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3337⟩,⟨⟨Z960,(R (R Z5312 u63 63) u127 127),Z960,Z960⟩,⟨(R u103 Z1808 103),(R (R Z6488 u24 24) u88 88),(R u103 Z1808 103),(R u103 Z1808 103)⟩,(R u113 Z2555 113),Z3641⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R (R Z4185 u63 63) u78 78) u127 127),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1198 u88 88),(R Z5570 u106 106),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u103 Z2009 103),Z6857,(R u103 Z2009 103),(R u103 Z2009 103)⟩,Z2784⟩,⟨⟨Z354,(R (R (R Z4783 u63 63) u72 72) u127 127),Z354,Z354⟩,⟨(R u12 Z1425 12),(R Z5800 u106 106),(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨Z2220,Z7269,Z2220,Z2220⟩,Z3041⟩,⟨⟨(R Z692 u16 16),(R (R Z5141 u78 78) u106 106),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u93 Z1581 93),Z6220,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2435,(R (R Z7680 u24 24) u88 88),Z2435,Z2435⟩,Z3432⟩,⟨⟨Z993,(R Z5345 u106 106),Z993,Z993⟩,⟨(R Z1843 u44 44),Z6552,(R Z1843 u44 44),(R Z1843 u44 44)⟩,(R u113 Z2603 113),Z3708⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3799,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1037 u88 88),(R Z5398 u106 106),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1863,(R Z6644 u44 44),Z1863,Z1863⟩,Z2666⟩,⟨⟨(R Z190 u72 72),(R (R Z4365 u63 63) u127 127),(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1341,Z5623,Z1341,Z1341⟩,⟨Z2045,(R Z6994 u44 44),Z2045,Z2045⟩,Z2852⟩,⟨⟨(R u12 Z470 12),(R (R Z4852 u72 72) u106 106),(R u12 Z470 12),(R u12 Z470 12)⟩,⟨(R u29 Z1473 29),(R (R Z5862 u63 63) u127 127),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2297 45),(R (R Z7502 u24 24) u88 88),(R u45 Z2297 45),(R u45 Z2297 45)⟩,(R Z3179 u64 64)⟩,⟨⟨(R u80 (R (R (R Z829 u72 72) u76 76) u78 78) 80),(R Z5188 u78 78),(R u80 (R (R (R Z829 u72 72) u76 76) u78 78) 80),(R u80 (R (R (R Z829 u72 72) u76 76) u78 78) 80)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6412,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2508 113),Z7735,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3498⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3874,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1117 u24 24),(R (R Z5442 u63 63) u127 127),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨(R u109 (R u103 Z1912 103) 109),Z6766,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,(R u113 Z2726 113)⟩,⟨⟨Z261,(R (R Z4551 u63 63) u127 127),Z261,Z261⟩,⟨Z1369,(R (R (R Z5692 u63 63) u106 106) u127 127),Z1369,Z1369⟩,⟨(R u103 Z2064 103),(R (R Z7107 u24 24) u88 88),(R u103 Z2064 103),(R u103 Z2064 103)⟩,(R u113 Z2921 113)⟩,⟨⟨(R u12 Z522 12),(R (R (R Z4897 u63 63) u72 72) u127 127),(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R u93 Z1497 93),(R Z6004 u44 44),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2322 109),(R (R Z7575 u24 24) u88 88),(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R u128 (R (R Z3313 u124 124) u127 127) 128)⟩,⟨⟨Z924,Z5254,Z924,Z924⟩,⟨(R Z1762 u106 106),(R (R Z6464 u24 24) u88 88),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u49 Z2525 49),(R Z7800 u44 44),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3614⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R (R Z4047 u63 63) u72 72) u127 127),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1167,(R (R Z5508 u63 63) u127 127),Z1167,Z1167⟩,⟨Z1967,Z6831,Z1967,Z1967⟩,Z2772⟩,⟨⟨Z308,(R (R Z4729 u63 63) u127 127),Z308,Z308⟩,⟨Z1408,(R (R Z5752 u63 63) u127 127),Z1408,Z1408⟩,⟨(R Z2158 u44 44),(R (R Z7235 u24 24) u88 88),(R Z2158 u44 44),(R Z2158 u44 44)⟩,Z2979⟩,⟨⟨(R u12 Z568 12),(R Z5106 u78 78),(R u12 Z568 12),(R u12 Z568 12)⟩,⟨(R u93 Z1530 93),(R (R Z6122 u24 24) u88 88),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u109 Z2358 109),(R (R Z7661 u24 24) u88 88),(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3352⟩,⟨⟨Z969,Z5322,Z969,Z969⟩,⟨Z1818,Z6512,Z1818,Z1818⟩,Z2575,Z3649⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4194,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u29 Z1255 29),Z5579,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u103 Z2016 103),(R Z6865 u44 44),(R u103 Z2016 103),(R u103 Z2016 103)⟩,Z2791⟩,⟨⟨(R (R Z374 u16 16) u24 24),(R Z4790 u72 72),(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨(R u12 Z1430 12),(R (R Z5806 u63 63) u127 127),(R u12 Z1430 12),(R u12 Z1430 12)⟩,⟨Z2225,Z7280,Z2225,Z2225⟩,(R (R Z3048 u124 124) u127 127)⟩,⟨⟨Z696,(R Z5148 u78 78),Z696,Z696⟩,⟨(R u93 Z1593 93),(R (R Z6246 u24 24) u88 88),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z7698 u44 44),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3439⟩,⟨⟨Z1003,Z5353,Z1003,Z1003⟩,⟨Z1847,Z6572,Z1847,Z1847⟩,(R u113 Z2613 113),Z3719⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3825,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1041 u88 88),(R (R Z5407 u63 63) u127 127),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1867,Z6664,Z1867,Z1867⟩,(R Z2675 u124 124)⟩,⟨⟨(R u1 Z195 1),(R Z4442 u106 106),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1348,(R (R (R Z5637 u63 63) u106 106) u127 127),Z1348,Z1348⟩,⟨Z2049,Z7013,Z2049,Z2049⟩,(R (R Z2866 u24 24) u64 64)⟩,⟨⟨Z478,(R (R Z4861 u72 72) u106 106),Z478,Z478⟩,⟨(R u93 Z1485 93),(R (R Z5871 u63 63) u127 127),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2302 45),(R (R Z7506 u24 24) u88 88),(R u45 Z2302 45),(R u45 Z2302 45)⟩,Z3183⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5203,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1712,Z6428,Z1712,Z1712⟩,⟨(R u113 Z2512 113),Z7745,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3506⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3878,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1127,(R (R Z5472 u63 63) u127 127),Z1127,Z1127⟩,⟨Z1940,(R (R Z6794 u24 24) u88 88),Z1940,Z1940⟩,Z2748⟩,⟨⟨Z270,(R (R Z4587 u63 63) u127 127),Z270,Z270⟩,⟨Z1384,(R (R Z5701 u63 63) u127 127),Z1384,Z1384⟩,⟨Z2073,(R Z7121 u44 44),Z2073,Z2073⟩,(R u113 Z2934 113)⟩,⟨⟨Z554,(R Z5067 u78 78),Z554,Z554⟩,⟨(R u29 Z1501 29),Z6020,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2326 109),(R (R Z7634 u24 24) u88 88),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3318⟩,⟨⟨Z929,(R (R Z5284 u63 63) u127 127),Z929,Z929⟩,⟨(R Z1788 u39 39),(R (R Z6472 u24 24) u88 88),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u49 Z2530 49),(R Z7820 u44 44),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3618⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4138 u78 78),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1186,(R (R Z5531 u63 63) u127 127),Z1186,Z1186⟩,⟨Z1972,Z6840,Z1972,Z1972⟩,Z2776⟩,⟨⟨Z340,(R (R Z4752 u72 72) u78 78),Z340,Z340⟩,⟨Z1412,(R (R Z5760 u63 63) u127 127),Z1412,Z1412⟩,⟨(R Z2162 u44 44),Z7245,(R Z2162 u44 44),(R Z2162 u44 44)⟩,(R (R Z2995 u106 106) u124 124)⟩,⟨⟨(R (R (R u12 Z588 12) u16 16) u44 44),(R (R (R Z5114 u63 63) u78 78) u127 127),(R (R (R u12 Z588 12) u16 16) u44 44),(R (R (R u12 Z588 12) u16 16) u44 44)⟩,⟨Z1553,(R (R Z6186 u24 24) u88 88),Z1553,Z1553⟩,⟨(R u45 Z2386 45),(R (R (R Z7667 u24 24) u44 44) u88 88),(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3384⟩,⟨⟨Z983,Z5328,Z983,Z983⟩,⟨Z1824,Z6534,Z1824,Z1824⟩,(R u49 Z2579 49),Z3656⟩⟩,⟨⟨⟨(R u12 Z146 12),Z4254,(R u12 Z146 12),(R u12 Z146 12)⟩,⟨(R u93 Z1292 93),Z5587,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u103 Z2023 103),(R (R Z6905 u24 24) u88 88),(R u103 Z2023 103),(R u103 Z2023 103)⟩,(R u103 Z2816 103)⟩,⟨⟨(R (R Z379 u16 16) u24 24),(R Z4799 u72 72),(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨Z1440,(R (R Z5816 u63 63) u127 127),Z1440,Z1440⟩,⟨Z2235,(R (R (R Z7336 u24 24) u44 44) u88 88),Z2235,Z2235⟩,(R u60 Z3054 60)⟩,⟨⟨(R Z748 u16 16),(R Z5161 u78 78),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R (R Z1629 u16 16) u64 64),(R Z6268 u44 44),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u128 (R u80 Z2471 80) 128),Z7707,(R u128 (R u80 Z2471 80) 128),(R u128 (R u80 Z2471 80) 128)⟩,Z3455⟩,⟨⟨(R Z1015 u24 24),(R (R Z5372 u63 63) u127 127),(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨Z1851,Z6588,Z1851,Z1851⟩,(R u113 Z2617 113),Z3759⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3764,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1024,Z5380,Z1024,Z1024⟩,⟨Z1856,Z6608,Z1856,Z1856⟩,(R u60 Z2645 60)⟩,⟨⟨Z160,Z4314,Z160,Z160⟩,⟨Z1321,(R (R Z5607 u63 63) u127 127),Z1321,Z1321⟩,⟨(R u103 Z2028 103),(R (R Z6971 u24 24) u88 88),(R u103 Z2028 103),(R u103 Z2028 103)⟩,(R u103 Z2829 103)⟩,⟨⟨(R u65 Z441 65),(R Z4824 u72 72),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R (R Z1463 u76 76) u124 124),(R Z5848 u106 106),(R (R Z1463 u76 76) u124 124),(R (R Z1463 u76 76) u124 124)⟩,⟨Z2240,(R Z7355 u44 44),Z2240,Z2240⟩,(R (R u60 (R Z3077 u44 44) 60) u64 64)⟩,⟨⟨Z776,(R (R Z5176 u78 78) u106 106),Z776,Z776⟩,⟨(R u128 (R u80 Z1642 80) 128),Z6350,(R u128 (R u80 Z1642 80) 128),(R u128 (R u80 Z1642 80) 128)⟩,⟨(R u80 Z2479 80),(R Z7715 u44 44),(R u80 Z2479 80),(R u80 Z2479 80)⟩,Z3464⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3855,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u93 Z1077 93),(R (R Z5417 u63 63) u127 127),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u45 Z1879 45),Z6704,(R u45 Z1879 45),(R u45 Z1879 45)⟩,(R Z2680 u124 124)⟩,⟨⟨(R u65 Z233 65),(R (R Z4512 u63 63) u127 127),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1355,(R (R Z5649 u63 63) u127 127),Z1355,Z1355⟩,⟨(R Z2055 u39 39),(R Z7020 u44 44),(R Z2055 u39 39),(R Z2055 u39 39)⟩,(R u128 Z2874 128)⟩,⟨⟨(R (R Z509 u76 76) u106 106),(R Z4872 u72 72),(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨(R u93 Z1490 93),(R (R Z5982 u24 24) u88 88),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2315 109),(R Z7515 u44 44),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3209⟩,⟨⟨Z906,Z5230,Z906,Z906⟩,⟨Z1737,(R (R Z6451 u24 24) u88 88),Z1737,Z1737⟩,⟨(R u113 Z2517 113),Z7770,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3536⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z3990 u72 72),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1142 u88 88),(R Z5489 u106 106),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1951,(R (R Z6818 u24 24) u88 88),Z1951,Z1951⟩,Z2762⟩,⟨⟨(R Z296 u72 72),(R (R (R Z4670 u63 63) u106 106) u127 127),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1400,(R (R Z5724 u63 63) u127 127),Z1400,Z1400⟩,⟨(R u45 Z2090 45),(R Z7181 u44 44),(R u45 Z2090 45),(R u45 Z2090 45)⟩,(R u60 Z2950 60)⟩,⟨⟨(R Z559 u76 76),(R (R Z5081 u78 78) u106 106),(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u29 Z1506 29),(R (R Z6054 u24 24) u88 88),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 Z2333 45),(R (R Z7639 u24 24) u88 88),(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3328⟩,⟨⟨Z936,(R (R Z5306 u63 63) u127 127),Z936,Z936⟩,⟨(R u103 Z1798 103),(R (R Z6482 u24 24) u88 88),(R u103 Z1798 103),(R u103 Z1798 103)⟩,(R u113 Z2552 113),Z3635⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4162 u78 78) u106 106),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1195 u88 88),(R (R Z5558 u63 63) u127 127),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u103 Z2004 103),(R Z6849 u44 44),(R u103 Z2004 103),(R u103 Z2004 103)⟩,Z2781⟩,⟨⟨(R u103 Z345 103),(R (R (R Z4761 u72 72) u78 78) u106 106),(R u103 Z345 103),(R u103 Z345 103)⟩,⟨(R u12 Z1419 12),(R (R Z5785 u63 63) u127 127),(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨(R Z2214 u44 44),Z7257,(R Z2214 u44 44),(R Z2214 u44 44)⟩,(R u60 Z3002 60)⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R (R Z5126 u63 63) u78 78) u127 127),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1565 29),Z6210,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u109 (R u103 Z2419 103) 109),(R (R Z7674 u24 24) u88 88),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,Z3395⟩,⟨⟨Z989,Z5340,Z989,Z989⟩,⟨Z1834,(R Z6544 u44 44),Z1834,Z1834⟩,(R u49 Z2590 49),Z3690⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3774,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1031,Z5386,Z1031,Z1031⟩,⟨Z1860,(R Z6630 u44 44),Z1860,Z1860⟩,Z2660⟩,⟨⟨Z183,Z4332,Z183,Z183⟩,⟨Z1330,(R (R Z5616 u63 63) u127 127),Z1330,Z1330⟩,⟨Z2042,(R (R Z6977 u24 24) u88 88),Z2042,Z2042⟩,Z2841⟩,⟨⟨Z455,(R Z4836 u72 72),Z455,Z455⟩,⟨(R u29 Z1469 29),Z5855,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R (R (R Z2292 u76 76) u106 106) u124 124),(R (R Z7489 u24 24) u88 88),(R (R (R Z2292 u76 76) u106 106) u124 124),(R (R (R Z2292 u76 76) u106 106) u124 124)⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨(R u80 (R (R Z826 u76 76) u78 78) 80),(R Z5183 u78 78),(R u80 (R (R Z826 u76 76) u78 78) 80),(R u80 (R (R Z826 u76 76) u78 78) 80)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6378,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2505 49),Z7723,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3493⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3866,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1095,Z5434,Z1095,Z1095⟩,⟨(R u109 Z1905 109),(R Z6741 u44 44),(R u109 Z1905 109),(R u109 Z1905 109)⟩,(R u113 Z2714 113)⟩,⟨⟨Z251,Z4546,Z251,Z251⟩,⟨Z1359,(R (R Z5671 u63 63) u127 127),Z1359,Z1359⟩,⟨(R u103 Z2059 103),(R (R Z7083 u24 24) u88 88),(R u103 Z2059 103),(R u103 Z2059 103)⟩,(R u128 Z2883 128)⟩,⟨⟨(R u12 Z516 12),(R (R (R (R Z4888 u63 63) u72 72) u106 106) u127 127),(R u12 Z516 12),(R u12 Z516 12)⟩,⟨(R u93 Z1494 93),Z5996,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2319 109),(R (R Z7570 u24 24) u88 88),(R u109 Z2319 109),(R u109 Z2319 109)⟩,(R u128 Z3310 128)⟩,⟨⟨Z921,Z5245,Z921,Z921⟩,⟨(R Z1759 u106 106),(R (R Z6458 u24 24) u88 88),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨Z2522,(R Z7797 u44 44),Z2522,Z2522⟩,Z3575⟩⟩,⟨⟨⟨Z87,(R Z4013 u72 72),Z87,Z87⟩,⟨Z1146,Z5501,Z1146,Z1146⟩,⟨Z1962,(R (R Z6826 u24 24) u88 88),Z1962,Z1962⟩,Z2769⟩,⟨⟨Z300,(R (R Z4707 u63 63) u127 127),Z300,Z300⟩,⟨Z1404,Z5745,Z1404,Z1404⟩,⟨(R Z2133 u106 106),(R (R Z7227 u24 24) u88 88),(R Z2133 u106 106),(R Z2133 u106 106)⟩,(R u60 Z2961 60)⟩,⟨⟨(R Z563 u76 76),(R Z5093 u78 78),(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u29 Z1510 29),Z6084,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u45 Z2338 45),(R (R Z7652 u24 24) u88 88),(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3339⟩,⟨⟨Z962,Z5317,Z962,Z962⟩,⟨(R u103 Z1809 103),Z6496,(R u103 Z1809 103),(R u103 Z1809 103)⟩,(R u113 Z2556 113),Z3642⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R (R Z4186 u63 63) u78 78) u127 127),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z1199 u88 88),(R (R (R Z5571 u63 63) u106 106) u127 127),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u103 Z2010 103),Z6858,(R u103 Z2010 103),(R u103 Z2010 103)⟩,Z2785⟩,⟨⟨Z357,(R Z4784 u72 72),Z357,Z357⟩,⟨(R u60 Z1426 60),(R (R (R Z5801 u63 63) u106 106) u127 127),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨Z2222,(R Z7272 u44 44),Z2222,Z2222⟩,Z3045⟩,⟨⟨(R Z693 u16 16),(R Z5144 u78 78),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u93 Z1582 93),Z6224,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R (R Z2456 u44 44) u64 64),Z7688,(R (R Z2456 u44 44) u64 64),(R (R Z2456 u44 44) u64 64)⟩,Z3433⟩,⟨⟨Z997,Z5347,Z997,Z997⟩,⟨(R Z1844 u44 44),Z6556,(R Z1844 u44 44),(R Z1844 u44 44)⟩,(R u113 Z2604 113),Z3710⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3813,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1038 u88 88),(R Z5399 u106 106),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1864,(R Z6648 u44 44),Z1864,Z1864⟩,Z2667⟩,⟨⟨(R Z191 u76 76),(R (R Z4366 u63 63) u127 127),(R Z191 u76 76),(R Z191 u76 76)⟩,⟨Z1342,(R (R Z5624 u63 63) u127 127),Z1342,Z1342⟩,⟨Z2046,(R Z7009 u44 44),Z2046,Z2046⟩,(R Z2861 u64 64)⟩,⟨⟨(R u12 Z471 12),(R Z4857 u72 72),(R u12 Z471 12),(R u12 Z471 12)⟩,⟨(R u29 Z1474 29),Z5864,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2298 45),(R (R Z7503 u24 24) u88 88),(R u45 Z2298 45),(R u45 Z2298 45)⟩,(R Z3180 u64 64)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R (R Z5189 u63 63) u78 78) u127 127),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6416,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2509 113),(R Z7741 u44 44),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3500⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3875,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1118 u24 24),Z5449,(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z1924,Z6770,Z1924,Z1924⟩,Z2731⟩,⟨⟨Z262,Z4553,Z262,Z262⟩,⟨Z1370,(R (R Z5697 u63 63) u127 127),Z1370,Z1370⟩,⟨Z2067,(R (R Z7110 u24 24) u88 88),Z2067,Z2067⟩,(R u113 Z2927 113)⟩,⟨⟨Z531,(R (R (R Z4900 u63 63) u72 72) u127 127),Z531,Z531⟩,⟨(R u93 Z1498 93),Z6006,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2323 109),(R Z7581 u44 44),(R u109 Z2323 109),(R u109 Z2323 109)⟩,(R u128 (R (R Z3315 u124 124) u127 127) 128)⟩,⟨⟨Z926,(R (R Z5257 u63 63) u127 127),Z926,Z926⟩,⟨(R Z1763 u106 106),(R (R (R Z6466 u24 24) u44 44) u88 88),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u49 Z2526 49),(R Z7801 u44 44),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3615⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R (R Z4048 u63 63) u72 72) u127 127),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1169 u24 24),(R (R Z5520 u63 63) u127 127),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z1968,(R Z6832 u44 44),Z1968,Z1968⟩,Z2773⟩,⟨⟨(R Z323 u39 39),(R (R Z4730 u63 63) u127 127),(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1409,(R Z5754 u106 106),Z1409,Z1409⟩,⟨(R Z2159 u44 44),Z7238,(R Z2159 u44 44),(R Z2159 u44 44)⟩,Z2990⟩,⟨⟨(R u12 Z573 12),(R Z5109 u78 78),(R u12 Z573 12),(R u12 Z573 12)⟩,⟨(R u93 Z1531 93),(R (R Z6124 u24 24) u88 88),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2363 109),(R (R Z7662 u24 24) u88 88),(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3357⟩,⟨⟨Z971,Z5325,Z971,Z971⟩,⟨Z1819,Z6516,Z1819,Z1819⟩,(R u49 Z2576 49),Z3651⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4227 u106 106),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u93 Z1281 93),(R (R Z5580 u63 63) u127 127),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u103 Z2019 103),Z6869,(R u103 Z2019 103),(R u103 Z2019 103)⟩,Z2794⟩,⟨⟨(R Z375 u16 16),(R (R Z4792 u72 72) u106 106),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R u60 Z1431 60),Z5809,(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨Z2229,(R (R Z7308 u24 24) u88 88),Z2229,Z2229⟩,(R Z3049 u124 124)⟩,⟨⟨Z724,(R (R (R Z5156 u63 63) u78 78) u127 127),Z724,Z724⟩,⟨Z1606,(R (R Z6248 u24 24) u88 88),Z1606,Z1606⟩,⟨(R (R (R Z2460 u16 16) u44 44) u64 64),Z7699,(R (R (R Z2460 u16 16) u44 44) u64 64),(R (R (R Z2460 u16 16) u44 44) u64 64)⟩,Z3451⟩,⟨⟨Z1004,Z5354,Z1004,Z1004⟩,⟨Z1848,(R Z6576 u44 44),Z1848,Z1848⟩,(R u113 Z2614 113),Z3735⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3828,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1042,Z5408,Z1042,Z1042⟩,⟨Z1868,Z6668,Z1868,Z1868⟩,(R Z2676 u124 124)⟩,⟨⟨(R u65 Z221 65),Z4462,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1349,Z5638,Z1349,Z1349⟩,⟨Z2050,(R Z7016 u44 44),Z2050,Z2050⟩,Z2867⟩,⟨⟨Z484,(R Z4863 u72 72),Z484,Z484⟩,⟨(R u93 Z1486 93),Z5964,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2303 45),(R (R Z7507 u24 24) u88 88),(R u45 Z2303 45),(R u45 Z2303 45)⟩,(R u128 Z3195 128)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5206,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1723,Z6432,Z1723,Z1723⟩,⟨(R u113 Z2513 113),(R Z7748 u44 44),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3512⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3879,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1128,(R Z5474 u106 106),Z1128,Z1128⟩,⟨Z1943,(R Z6799 u44 44),Z1943,Z1943⟩,Z2749⟩,⟨⟨Z283,(R (R Z4588 u63 63) u127 127),Z283,Z283⟩,⟨Z1385,(R (R Z5704 u63 63) u127 127),Z1385,Z1385⟩,⟨(R Z2082 u72 72),(R Z7145 u44 44),(R Z2082 u72 72),(R Z2082 u72 72)⟩,(R u113 Z2939 113)⟩,⟨⟨Z555,(R Z5069 u78 78),Z555,Z555⟩,⟨(R u29 Z1502 29),Z6024,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2328 109),(R (R Z7635 u24 24) u88 88),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3319⟩,⟨⟨Z931,(R Z5296 u106 106),Z931,Z931⟩,⟨Z1789,(R (R Z6474 u24 24) u88 88),Z1789,Z1789⟩,⟨(R u49 Z2532 49),(R Z7821 u44 44),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3619⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4146 u78 78),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1187,Z5533,Z1187,Z1187⟩,⟨Z1973,(R Z6841 u44 44),Z1973,Z1973⟩,Z2777⟩,⟨⟨(R u103 Z341 103),(R (R Z4754 u72 72) u78 78),(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1413,(R (R (R Z5773 u63 63) u106 106) u127 127),Z1413,Z1413⟩,⟨Z2189,Z7249,Z2189,Z2189⟩,(R (R Z2996 u106 106) u124 124)⟩,⟨⟨(R (R (R u12 Z590 12) u16 16) u44 44),(R Z5116 u78 78),(R (R (R u12 Z590 12) u16 16) u44 44),(R (R (R u12 Z590 12) u16 16) u44 44)⟩,⟨(R u29 Z1554 29),(R (R Z6188 u24 24) u88 88),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u45 Z2395 45),(R (R (R Z7668 u24 24) u44 44) u88 88),(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3385⟩,⟨⟨Z984,Z5330,Z984,Z984⟩,⟨Z1825,Z6536,Z1825,Z1825⟩,(R u49 Z2586 49),Z3660⟩⟩,⟨⟨⟨(R u12 Z149 12),Z4274,(R u12 Z149 12),(R u12 Z149 12)⟩,⟨(R u93 Z1293 93),Z5593,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u103 Z2024 103),Z6907,(R u103 Z2024 103),(R u103 Z2024 103)⟩,Z2817⟩,⟨⟨Z406,(R Z4801 u72 72),Z406,Z406⟩,⟨Z1441,(R (R (R Z5842 u63 63) u106 106) u127 127),Z1441,Z1441⟩,⟨Z2236,(R (R Z7341 u24 24) u88 88),Z2236,Z2236⟩,(R u60 Z3056 60)⟩,⟨⟨(R u80 Z755 80),(R Z5163 u78 78),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),Z6270,(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u128 Z2473 128),Z7708,(R u128 Z2473 128),(R u128 Z2473 128)⟩,Z3456⟩,⟨⟨Z1017,Z5373,Z1017,Z1017⟩,⟨Z1852,Z6596,Z1852,Z1852⟩,Z2626,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3765,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1025,(R (R Z5381 u63 63) u127 127),Z1025,Z1025⟩,⟨Z1857,Z6612,Z1857,Z1857⟩,(R u60 Z2646 60)⟩,⟨⟨(R u12 Z161 12),Z4316,(R u12 Z161 12),(R u12 Z161 12)⟩,⟨Z1322,Z5608,Z1322,Z1322⟩,⟨(R u103 Z2029 103),(R (R Z6974 u24 24) u88 88),(R u103 Z2029 103),(R u103 Z2029 103)⟩,(R u103 Z2832 103)⟩,⟨⟨(R u65 Z446 65),(R (R (R Z4825 u63 63) u72 72) u127 127),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R (R Z1464 u76 76) u124 124),(R (R (R Z5849 u63 63) u106 106) u127 127),(R (R Z1464 u76 76) u124 124),(R (R Z1464 u76 76) u124 124)⟩,⟨Z2241,(R Z7370 u44 44),Z2241,Z2241⟩,(R (R u60 (R Z3078 u44 44) 60) u64 64)⟩,⟨⟨(R u80 Z813 80),(R (R (R (R Z5177 u63 63) u78 78) u106 106) u127 127),(R u80 Z813 80),(R u80 Z813 80)⟩,⟨(R u128 (R u80 Z1648 80) 128),(R (R Z6354 u24 24) u88 88),(R u128 (R u80 Z1648 80) 128),(R u128 (R u80 Z1648 80) 128)⟩,⟨(R u128 (R u80 Z2480 80) 128),(R Z7716 u44 44),(R u128 (R u80 Z2480 80) 128),(R u128 (R u80 Z2480 80) 128)⟩,Z3488⟩⟩,⟨⟨⟨Z35,Z3860,Z35,Z35⟩,⟨(R u93 Z1082 93),Z5426,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u45 Z1880 45),(R (R Z6719 u24 24) u88 88),(R u45 Z1880 45),(R u45 Z1880 45)⟩,(R u49 Z2682 49)⟩,⟨⟨Z244,Z4519,Z244,Z244⟩,⟨Z1356,(R (R Z5652 u63 63) u127 127),Z1356,Z1356⟩,⟨Z2056,(R Z7046 u44 44),Z2056,Z2056⟩,(R u128 Z2877 128)⟩,⟨⟨(R (R Z510 u78 78) u106 106),(R Z4874 u72 72),(R (R Z510 u78 78) u106 106),(R (R Z510 u78 78) u106 106)⟩,⟨(R u93 Z1491 93),(R (R Z5984 u24 24) u88 88),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2316 109),(R Z7547 u44 44),(R u109 Z2316 109),(R u109 Z2316 109)⟩,(R u128 Z3304 128)⟩,⟨⟨Z907,(R (R Z5234 u63 63) u127 127),Z907,Z907⟩,⟨Z1750,(R (R Z6452 u24 24) u88 88),Z1750,Z1750⟩,⟨(R u113 Z2518 113),Z7771,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3564⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4006 u72 72),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1143 u88 88),(R (R (R Z5493 u63 63) u106 106) u127 127),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1956,(R (R Z6821 u24 24) u88 88),Z1956,Z1956⟩,Z2763⟩,⟨⟨(R (R Z297 u72 72) u78 78),(R (R (R Z4671 u63 63) u106 106) u127 127),(R (R Z297 u72 72) u78 78),(R (R Z297 u72 72) u78 78)⟩,⟨Z1401,(R Z5736 u106 106),Z1401,Z1401⟩,⟨(R u109 Z2121 109),(R (R Z7203 u24 24) u88 88),(R u109 Z2121 109),(R u109 Z2121 109)⟩,(R u60 Z2958 60)⟩,⟨⟨(R Z560 u76 76),(R Z5083 u78 78),(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u29 Z1507 29),(R (R Z6056 u24 24) u88 88),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 Z2335 45),(R (R Z7641 u24 24) u88 88),(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3333⟩,⟨⟨Z941,Z5308,Z941,Z941⟩,⟨Z1799,(R (R Z6484 u24 24) u88 88),Z1799,Z1799⟩,(R u113 Z2553 113),Z3637⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4172 u78 78),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1196 u88 88),(R Z5567 u106 106),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u103 Z2007 103),Z6850,(R u103 Z2007 103),(R u103 Z2007 103)⟩,Z2782⟩,⟨⟨(R u103 Z346 103),(R (R Z4766 u72 72) u78 78),(R u103 Z346 103),(R u103 Z346 103)⟩,⟨(R u12 Z1421 12),(R (R Z5788 u63 63) u127 127),(R u12 Z1421 12),(R u12 Z1421 12)⟩,⟨Z2217,(R Z7265 u44 44),Z2217,Z2217⟩,(R u60 Z3009 60)⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z5133 u78 78),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1567 29),Z6212,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u109 Z2421 109),(R (R Z7675 u24 24) u88 88),(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3399⟩,⟨⟨Z991,Z5342,Z991,Z991⟩,⟨Z1837,Z6546,Z1837,Z1837⟩,(R u49 Z2591 49),Z3691⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3793,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1035,Z5388,Z1035,Z1035⟩,⟨Z1861,(R Z6632 u44 44),Z1861,Z1861⟩,Z2661⟩,⟨⟨(R (R Z188 u72 72) u76 76),Z4334,(R (R Z188 u72 72) u76 76),(R (R Z188 u72 72) u76 76)⟩,⟨Z1333,(R Z5618 u106 106),Z1333,Z1333⟩,⟨Z2043,(R (R Z6980 u24 24) u88 88),Z2043,Z2043⟩,Z2843⟩,⟨⟨Z459,(R (R (R Z4837 u63 63) u72 72) u127 127),Z459,Z459⟩,⟨(R u29 Z1470 29),(R (R Z5856 u63 63) u127 127),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R (R Z2293 u76 76) u124 124),(R Z7494 u44 44),(R (R Z2293 u76 76) u124 124),(R (R Z2293 u76 76) u124 124)⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨(R u80 (R (R Z827 u72 72) u78 78) 80),(R Z5185 u78 78),(R u80 (R (R Z827 u72 72) u78 78) 80),(R u80 (R (R Z827 u72 72) u78 78) 80)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z6402 u24 24) u88 88),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2506 113),Z7733,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3495⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3868,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1114,(R Z5436 u106 106),Z1114,Z1114⟩,⟨(R u109 Z1906 109),Z6756,(R u109 Z1906 109),(R u109 Z1906 109)⟩,(R u113 Z2719 113)⟩,⟨⟨Z255,Z4547,Z255,Z255⟩,⟨Z1360,Z5675,Z1360,Z1360⟩,⟨(R u103 Z2061 103),(R Z7088 u44 44),(R u103 Z2061 103),(R u103 Z2061 103)⟩,(R Z2889 u88 88)⟩,⟨⟨(R u12 Z518 12),(R (R (R Z4893 u63 63) u72 72) u127 127),(R u12 Z518 12),(R u12 Z518 12)⟩,⟨(R u93 Z1495 93),Z5998,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2320 109),(R (R (R Z7571 u24 24) u44 44) u88 88),(R u109 Z2320 109),(R u109 Z2320 109)⟩,(R u128 (R (R Z3311 u124 124) u127 127) 128)⟩,⟨⟨Z922,(R (R Z5246 u63 63) u127 127),Z922,Z922⟩,⟨(R Z1760 u106 106),(R (R Z6460 u24 24) u88 88),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u49 Z2523 49),(R Z7798 u44 44),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3589⟩⟩,⟨⟨⟨Z88,(R Z4016 u72 72),Z88,Z88⟩,⟨(R Z1147 u88 88),(R (R Z5502 u63 63) u127 127),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1963,Z6829,Z1963,Z1963⟩,Z2770⟩,⟨⟨Z303,(R (R Z4708 u63 63) u127 127),Z303,Z303⟩,⟨Z1406,(R (R Z5746 u63 63) u127 127),Z1406,Z1406⟩,⟨Z2156,(R (R Z7230 u24 24) u88 88),Z2156,Z2156⟩,(R u60 Z2962 60)⟩,⟨⟨Z564,(R Z5097 u78 78),Z564,Z564⟩,⟨(R u93 Z1527 93),Z6092,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2339 45),(R (R (R Z7653 u24 24) u44 44) u88 88),(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3341⟩,⟨⟨Z967,Z5318,Z967,Z967⟩,⟨(R u103 Z1810 103),Z6504,(R u103 Z1810 103),(R u103 Z1810 103)⟩,(R u113 Z2557 113),Z3644⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R (R Z4187 u63 63) u78 78) u127 127),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1200,Z5573,Z1200,Z1200⟩,⟨(R u103 Z2013 103),(R Z6863 u44 44),(R u103 Z2013 103),(R u103 Z2013 103)⟩,Z2786⟩,⟨⟨Z360,(R Z4788 u72 72),Z360,Z360⟩,⟨(R u12 Z1427 12),Z5802,(R u12 Z1427 12),(R u12 Z1427 12)⟩,⟨Z2223,(R Z7275 u44 44),Z2223,Z2223⟩,(R (R Z3046 u124 124) u127 127)⟩,⟨⟨(R Z694 u16 16),(R Z5146 u78 78),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u93 Z1590 93),Z6228,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R (R Z2457 u16 16) u44 44),(R Z7690 u44 44),(R (R Z2457 u16 16) u44 44),(R (R Z2457 u16 16) u44 44)⟩,Z3434⟩,⟨⟨Z998,(R (R Z5351 u63 63) u127 127),Z998,Z998⟩,⟨Z1845,Z6560,Z1845,Z1845⟩,(R u113 Z2605 113),Z3715⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3821,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1039,(R Z5401 u106 106),Z1039,Z1039⟩,⟨Z1865,Z6656,Z1865,Z1865⟩,Z2670⟩,⟨⟨(R (R Z192 u72 72) u76 76),(R (R Z4368 u63 63) u127 127),(R (R Z192 u72 72) u76 76),(R (R Z192 u72 72) u76 76)⟩,⟨Z1344,(R Z5633 u106 106),Z1344,Z1344⟩,⟨Z2047,Z7010,Z2047,Z2047⟩,(R (R Z2864 u24 24) u64 64)⟩,⟨⟨(R u12 Z472 12),(R (R (R Z4858 u63 63) u72 72) u127 127),(R u12 Z472 12),(R u12 Z472 12)⟩,⟨(R u29 Z1483 29),(R (R Z5865 u63 63) u127 127),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2299 45),(R (R Z7504 u24 24) u88 88),(R u45 Z2299 45),(R u45 Z2299 45)⟩,(R Z3181 u64 64)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R (R Z5192 u63 63) u78 78) u127 127),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6424 u44 44),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2510 113),Z7742,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3501⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3876,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1119 u24 24),(R (R Z5453 u63 63) u127 127),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1936,Z6771,Z1936,Z1936⟩,Z2734⟩,⟨⟨Z263,Z4556,Z263,Z263⟩,⟨Z1380,Z5698,Z1380,Z1380⟩,⟨Z2068,(R (R (R Z7111 u24 24) u44 44) u88 88),Z2068,Z2068⟩,(R u113 Z2928 113)⟩,⟨⟨Z550,(R (R (R Z4903 u63 63) u72 72) u127 127),Z550,Z550⟩,⟨(R u93 Z1499 93),Z6008,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2324 109),(R Z7605 u44 44),(R u109 Z2324 109),(R u109 Z2324 109)⟩,(R u128 (R Z3316 u124 124) 128)⟩,⟨⟨Z927,(R (R Z5267 u63 63) u127 127),Z927,Z927⟩,⟨Z1765,(R (R (R Z6468 u24 24) u44 44) u88 88),Z1765,Z1765⟩,⟨(R u49 Z2528 49),Z7809,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3616⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4123 u78 78),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1172 u24 24),Z5523,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1969,Z6833,Z1969,Z1969⟩,Z2774⟩,⟨⟨(R Z324 u39 39),(R (R Z4731 u63 63) u127 127),(R Z324 u39 39),(R Z324 u39 39)⟩,⟨Z1410,Z5757,Z1410,Z1410⟩,⟨(R Z2160 u44 44),Z7240,(R Z2160 u44 44),(R Z2160 u44 44)⟩,(R (R Z2993 u106 106) u124 124)⟩,⟨⟨(R u12 Z579 12),(R Z5110 u78 78),(R u12 Z579 12),(R u12 Z579 12)⟩,⟨(R u93 Z1533 93),Z6148,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R (R Z2381 u78 78) u106 106),(R (R Z7663 u24 24) u88 88),(R (R Z2381 u78 78) u106 106),(R (R Z2381 u78 78) u106 106)⟩,Z3359⟩,⟨⟨Z979,(R (R Z5326 u63 63) u127 127),Z979,Z979⟩,⟨Z1821,Z6520,Z1821,Z1821⟩,(R u49 Z2577 49),Z3653⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4247,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u93 Z1286 93),(R (R Z5583 u63 63) u127 127),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u103 Z2021 103),(R (R Z6889 u24 24) u88 88),(R u103 Z2021 103),(R u103 Z2021 103)⟩,(R Z2810 u39 39)⟩,⟨⟨(R (R Z377 u16 16) u24 24),(R Z4797 u72 72),(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨(R u60 (R u12 Z1432 12) 60),(R (R Z5810 u63 63) u127 127),(R u60 (R u12 Z1432 12) 60),(R u60 (R u12 Z1432 12) 60)⟩,⟨Z2230,Z7323,Z2230,Z2230⟩,(R (R Z3050 u124 124) u127 127)⟩,⟨⟨(R Z745 u16 16),(R (R Z5158 u78 78) u106 106),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R (R Z1627 u16 16) u24 24),Z6252,(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R (R (R Z2461 u16 16) u44 44) u64 64),(R Z7705 u44 44),(R (R (R Z2461 u16 16) u44 44) u64 64),(R (R (R Z2461 u16 16) u44 44) u64 64)⟩,Z3452⟩,⟨⟨Z1005,Z5358,Z1005,Z1005⟩,⟨Z1849,Z6578,Z1849,Z1849⟩,(R u113 Z2615 113),Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3829,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u29 Z1044 29),Z5410,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1869,Z6680,Z1869,Z1869⟩,Z2677⟩,⟨⟨(R u65 Z226 65),(R (R Z4465 u63 63) u127 127),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1350,(R (R Z5642 u63 63) u127 127),Z1350,Z1350⟩,⟨(R Z2051 u39 39),(R Z7017 u44 44),(R Z2051 u39 39),(R Z2051 u39 39)⟩,(R u128 Z2868 128)⟩,⟨⟨(R (R Z506 u76 76) u78 78),(R Z4864 u72 72),(R (R Z506 u76 76) u78 78),(R (R Z506 u76 76) u78 78)⟩,⟨(R u93 Z1487 93),Z5974,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2312 45),(R (R Z7508 u24 24) u88 88),(R u45 Z2312 45),(R u45 Z2312 45)⟩,(R u128 Z3196 128)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z5207 u63 63) u127 127),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1734,Z6436,Z1734,Z1734⟩,⟨(R u113 Z2514 113),(R Z7749 u44 44),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3527⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3881,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1131,Z5476,Z1131,Z1131⟩,⟨Z1947,(R (R Z6806 u24 24) u88 88),Z1947,Z1947⟩,Z2750⟩,⟨⟨Z292,(R (R Z4618 u63 63) u127 127),Z292,Z292⟩,⟨Z1394,(R (R Z5707 u63 63) u127 127),Z1394,Z1394⟩,⟨Z2083,(R Z7152 u44 44),Z2083,Z2083⟩,Z2942⟩,⟨⟨Z556,(R Z5073 u78 78),Z556,Z556⟩,⟨(R u29 Z1503 29),Z6036,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u45 Z2330 45),(R (R (R Z7636 u24 24) u44 44) u88 88),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3320⟩,⟨⟨Z932,(R (R (R Z5297 u63 63) u106 106) u127 127),Z932,Z932⟩,⟨(R Z1791 u39 39),(R (R Z6476 u24 24) u88 88),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u113 Z2549 113),(R Z7830 u44 44),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3620⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4147 u78 78),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1190,(R (R Z5541 u63 63) u127 127),Z1190,Z1190⟩,⟨Z1974,Z6842,Z1974,Z1974⟩,Z2778⟩,⟨⟨(R u103 Z342 103),(R (R Z4755 u72 72) u78 78),(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1414,(R (R Z5778 u63 63) u127 127),Z1414,Z1414⟩,⟨Z2209,(R Z7250 u44 44),Z2209,Z2209⟩,(R Z2997 u106 106)⟩,⟨⟨(R (R (R u12 Z591 12) u16 16) u44 44),(R (R Z5120 u78 78) u106 106),(R (R (R u12 Z591 12) u16 16) u44 44),(R (R (R u12 Z591 12) u16 16) u44 44)⟩,⟨(R u29 Z1555 29),Z6194,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2409 109),(R (R (R Z7669 u24 24) u44 44) u88 88),(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3388⟩,⟨⟨Z985,Z5335,Z985,Z985⟩,⟨Z1828,Z6538,Z1828,Z1828⟩,(R u49 Z2587 49),Z3668⟩⟩,⟨⟨⟨(R u12 Z152 12),Z4280,(R u12 Z152 12),(R u12 Z152 12)⟩,⟨(R u93 Z1299 93),(R (R Z5597 u63 63) u127 127),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u103 Z2025 103),(R Z6910 u44 44),(R u103 Z2025 103),(R u103 Z2025 103)⟩,(R u103 Z2819 103)⟩,⟨⟨(R u1 Z408 1),(R (R (R Z4812 u63 63) u72 72) u127 127),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1444,(R Z5843 u106 106),Z1444,Z1444⟩,⟨Z2237,Z7343,Z2237,Z2237⟩,(R u60 Z3061 60)⟩,⟨⟨(R u80 Z756 80),(R (R (R Z5164 u63 63) u78 78) u127 127),(R u80 Z756 80),(R u80 Z756 80)⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),Z6272,(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨(R u80 Z2474 80),Z7710,(R u80 Z2474 80),(R u80 Z2474 80)⟩,Z3458⟩,⟨⟨Z1018,(R Z5375 u106 106),Z1018,Z1018⟩,⟨Z1853,(R Z6602 u44 44),Z1853,Z1853⟩,Z2628,Z3761⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3769,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1029,(R Z5383 u106 106),Z1029,Z1029⟩,⟨Z1858,Z6620,Z1858,Z1858⟩,(R u60 Z2648 60)⟩,⟨⟨Z164,Z4326,Z164,Z164⟩,⟨Z1323,Z5612,Z1323,Z1323⟩,⟨Z2030,(R (R (R Z6975 u24 24) u44 44) u88 88),Z2030,Z2030⟩,(R Z2835 u127 127)⟩,⟨⟨(R u65 Z447 65),(R Z4829 u72 72),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R (R Z1465 u76 76) u124 124),(R (R (R Z5852 u63 63) u106 106) u127 127),(R (R Z1465 u76 76) u124 124),(R (R Z1465 u76 76) u124 124)⟩,⟨Z2273,Z7372,Z2273,Z2273⟩,(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨(R u80 (R (R (R Z824 u72 72) u76 76) u78 78) 80),(R Z5178 u78 78),(R u80 (R (R (R Z824 u72 72) u76 76) u78 78) 80),(R u80 (R (R (R Z824 u72 72) u76 76) u78 78) 80)⟩,⟨(R u128 (R u80 Z1651 80) 128),(R (R Z6356 u24 24) u88 88),(R u128 (R u80 Z1651 80) 128),(R u128 (R u80 Z1651 80) 128)⟩,⟨(R u128 (R u80 Z2481 80) 128),Z7718,(R u128 (R u80 Z2481 80) 128),(R u128 (R u80 Z2481 80) 128)⟩,Z3489⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3861,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u93 Z1083 93),(R (R Z5430 u63 63) u127 127),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R Z1894 u39 39),(R Z6724 u44 44),(R Z1894 u39 39),(R Z1894 u39 39)⟩,(R u113 Z2708 113)⟩,⟨⟨Z247,(R Z4527 u106 106),Z247,Z247⟩,⟨Z1357,Z5658,Z1357,Z1357⟩,⟨(R u103 Z2057 103),(R (R Z7056 u24 24) u88 88),(R u103 Z2057 103),(R u103 Z2057 103)⟩,Z2878⟩,⟨⟨(R (R (R Z511 u76 76) u78 78) u106 106),(R (R (R Z4875 u63 63) u72 72) u127 127),(R (R (R Z511 u76 76) u78 78) u106 106),(R (R (R Z511 u76 76) u78 78) u106 106)⟩,⟨(R u93 Z1492 93),Z5990,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2317 109),(R Z7548 u44 44),(R u109 Z2317 109),(R u109 Z2317 109)⟩,(R u128 Z3305 128)⟩,⟨⟨Z908,Z5236,Z908,Z908⟩,⟨Z1751,(R (R Z6454 u24 24) u88 88),Z1751,Z1751⟩,⟨(R u113 Z2519 113),(R Z7776 u44 44),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3566⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4007 u72 72),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1144 u88 88),Z5494,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1957,(R (R (R Z6822 u24 24) u44 44) u88 88),Z1957,Z1957⟩,Z2764⟩,⟨⟨(R Z298 u78 78),(R (R (R Z4672 u63 63) u106 106) u127 127),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1402,(R (R (R Z5737 u63 63) u106 106) u127 127),Z1402,Z1402⟩,⟨(R u109 Z2122 109),Z7212,(R u109 Z2122 109),(R u109 Z2122 109)⟩,(R u60 Z2959 60)⟩,⟨⟨(R Z561 u76 76),(R (R (R Z5087 u63 63) u78 78) u127 127),(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u29 Z1508 29),Z6060,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 Z2336 45),(R (R Z7644 u24 24) u88 88),(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3335⟩,⟨⟨Z959,(R (R Z5309 u63 63) u127 127),Z959,Z959⟩,⟨Z1800,(R (R Z6486 u24 24) u88 88),Z1800,Z1800⟩,(R u113 Z2554 113),Z3639⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4174 u78 78),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1197 u88 88),(R Z5568 u106 106),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u103 Z2008 103),(R Z6856 u44 44),(R u103 Z2008 103),(R u103 Z2008 103)⟩,Z2783⟩,⟨⟨(R Z347 u72 72),(R (R (R (R Z4767 u63 63) u72 72) u78 78) u127 127),(R Z347 u72 72),(R Z347 u72 72)⟩,⟨(R u60 (R u12 Z1423 12) 60),(R Z5798 u106 106),(R u60 (R u12 Z1423 12) 60),(R u60 (R u12 Z1423 12) 60)⟩,⟨Z2219,Z7267,Z2219,Z2219⟩,(R Z3025 u63 63)⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R (R Z5137 u63 63) u78 78) u127 127),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1580 93),Z6216,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u109 (R u103 Z2423 103) 109),(R (R Z7678 u24 24) u88 88),(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,Z3417⟩,⟨⟨Z992,Z5343,Z992,Z992⟩,⟨(R Z1839 u44 44),Z6548,(R Z1839 u44 44),(R Z1839 u44 44)⟩,(R u113 Z2602 113),Z3707⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3794,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1036 u88 88),(R (R Z5389 u63 63) u127 127),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1862,(R Z6640 u44 44),Z1862,Z1862⟩,Z2664⟩,⟨⟨(R (R Z189 u72 72) u76 76),Z4336,(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨Z1335,Z5620,Z1335,Z1335⟩,⟨Z2044,(R Z6985 u44 44),Z2044,Z2044⟩,Z2846⟩,⟨⟨(R u12 Z460 12),(R (R (R Z4848 u63 63) u72 72) u127 127),(R u12 Z460 12),(R u12 Z460 12)⟩,⟨(R u29 Z1472 29),(R (R Z5859 u63 63) u127 127),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R (R (R Z2294 u76 76) u106 106) u124 124),(R (R Z7501 u24 24) u88 88),(R (R (R Z2294 u76 76) u106 106) u124 124),(R (R (R Z2294 u76 76) u106 106) u124 124)⟩,Z3158⟩,⟨⟨(R u80 (R (R Z828 u72 72) u76 76) 80),(R (R (R Z5186 u63 63) u78 78) u127 127),(R u80 (R (R Z828 u72 72) u76 76) 80),(R u80 (R (R Z828 u72 72) u76 76) 80)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z6404 u24 24) u88 88),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2507 113),(R Z7734 u44 44),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3496⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3873,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1116 u24 24),Z5438,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨(R u109 (R u103 Z1911 103) 109),(R Z6757 u44 44),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,(R u113 Z2720 113)⟩,⟨⟨Z256,(R (R Z4550 u63 63) u127 127),Z256,Z256⟩,⟨Z1368,(R (R Z5679 u63 63) u127 127),Z1368,Z1368⟩,⟨(R u103 Z2062 103),(R (R Z7095 u24 24) u88 88),(R u103 Z2062 103),(R u103 Z2062 103)⟩,Z2893⟩,⟨⟨(R u12 Z519 12),(R Z4896 u72 72),(R u12 Z519 12),(R u12 Z519 12)⟩,⟨(R u93 Z1496 93),Z6000,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2321 109),(R (R Z7572 u24 24) u88 88),(R u109 Z2321 109),(R u109 Z2321 109)⟩,(R u128 (R (R Z3312 u124 124) u127 127) 128)⟩,⟨⟨Z923,Z5253,Z923,Z923⟩,⟨Z1761,(R (R Z6462 u24 24) u88 88),Z1761,Z1761⟩,⟨(R u49 Z2524 49),(R Z7799 u44 44),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3613⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R (R Z4046 u63 63) u72 72) u127 127),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1148,(R (R Z5505 u63 63) u127 127),Z1148,Z1148⟩,⟨Z1966,Z6830,Z1966,Z1966⟩,Z2771⟩,⟨⟨Z306,(R (R Z4719 u63 63) u127 127),Z306,Z306⟩,⟨Z1407,(R (R Z5749 u63 63) u127 127),Z1407,Z1407⟩,⟨(R Z2157 u44 44),(R (R (R Z7231 u24 24) u44 44) u88 88),(R Z2157 u44 44),(R Z2157 u44 44)⟩,Z2965⟩,⟨⟨(R u12 Z567 12),(R (R (R Z5101 u63 63) u78 78) u127 127),(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u93 Z1528 93),Z6096,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2357 109),(R (R (R Z7660 u24 24) u44 44) u88 88),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3351⟩,⟨⟨Z968,(R Z5320 u106 106),Z968,Z968⟩,⟨Z1815,(R Z6508 u44 44),Z1815,Z1815⟩,(R u113 Z2558 113),Z3645⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R (R Z4188 u63 63) u78 78) u127 127),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1254,(R (R Z5576 u63 63) u127 127),Z1254,Z1254⟩,⟨(R u103 Z2015 103),(R Z6864 u44 44),(R u103 Z2015 103),(R u103 Z2015 103)⟩,Z2787⟩,⟨⟨Z366,(R Z4789 u72 72),Z366,Z366⟩,⟨(R u60 (R u12 Z1429 12) 60),Z5803,(R u60 (R u12 Z1429 12) 60),(R u60 (R u12 Z1429 12) 60)⟩,⟨Z2224,Z7278,Z2224,Z2224⟩,(R (R Z3047 u124 124) u127 127)⟩,⟨⟨(R Z695 u16 16),(R (R (R Z5147 u63 63) u78 78) u127 127),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u93 Z1591 93),Z6244,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R (R (R Z2458 u16 16) u44 44) u64 64),Z7691,(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R (R Z2458 u16 16) u44 44) u64 64)⟩,Z3437⟩,⟨⟨Z999,Z5352,Z999,Z999⟩,⟨Z1846,Z6564,Z1846,Z1846⟩,(R u113 Z2612 113),Z3716⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3823,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1040 u88 88),(R (R (R Z5402 u63 63) u106 106) u127 127),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1866,Z6660,Z1866,Z1866⟩,Z2673⟩,⟨⟨(R (R Z193 u72 72) u76 76),Z4426,(R (R Z193 u72 72) u76 76),(R (R Z193 u72 72) u76 76)⟩,⟨Z1347,(R Z5636 u106 106),Z1347,Z1347⟩,⟨Z2048,Z7011,Z2048,Z2048⟩,(R (R Z2865 u24 24) u64 64)⟩,⟨⟨(R u12 Z475 12),(R Z4859 u72 72),(R u12 Z475 12),(R u12 Z475 12)⟩,⟨(R u93 Z1484 93),(R (R Z5868 u63 63) u127 127),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2300 45),(R (R (R Z7505 u24 24) u44 44) u88 88),(R u45 Z2300 45),(R u45 Z2300 45)⟩,(R Z3182 u64 64)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5195,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6426,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2511 113),Z7743,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3505⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3877,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1121 u24 24),(R (R Z5463 u63 63) u127 127),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1937,(R Z6772 u44 44),Z1937,Z1937⟩,Z2746⟩,⟨⟨Z267,Z4584,Z267,Z267⟩,⟨Z1383,Z5700,Z1383,Z1383⟩,⟨Z2070,(R (R Z7112 u24 24) u88 88),Z2070,Z2070⟩,(R u113 Z2933 113)⟩,⟨⟨Z551,(R Z5060 u78 78),Z551,Z551⟩,⟨Z1500,Z6016,Z1500,Z1500⟩,⟨(R u109 Z2325 109),(R (R Z7633 u24 24) u88 88),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3317⟩,⟨⟨Z928,Z5272,Z928,Z928⟩,⟨(R Z1786 u39 39),(R (R Z6470 u24 24) u88 88),(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u49 Z2529 49),(R Z7818 u44 44),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3617⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z4130 u78 78),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1174,Z5527,Z1174,Z1174⟩,⟨Z1971,Z6839,Z1971,Z1971⟩,Z2775⟩,⟨⟨(R Z325 u39 39),(R (R Z4732 u63 63) u127 127),(R Z325 u39 39),(R Z325 u39 39)⟩,⟨Z1411,Z5759,Z1411,Z1411⟩,⟨Z2161,(R Z7241 u44 44),Z2161,Z2161⟩,(R Z2994 u124 124)⟩,⟨⟨(R (R (R u12 Z587 12) u16 16) u44 44),(R Z5111 u78 78),(R (R (R u12 Z587 12) u16 16) u44 44),(R (R (R u12 Z587 12) u16 16) u44 44)⟩,⟨(R u93 Z1535 93),Z6172,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u45 Z2383 45),(R (R Z7664 u24 24) u88 88),(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3375⟩,⟨⟨Z980,Z5327,Z980,Z980⟩,⟨Z1822,Z6524,Z1822,Z1822⟩,(R u49 Z2578 49),Z3654⟩⟩,⟨⟨⟨Z141,(R (R Z4252 u63 63) u127 127),Z141,Z141⟩,⟨(R u93 Z1287 93),(R (R Z5586 u63 63) u127 127),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u103 Z2022 103),(R Z6894 u44 44),(R u103 Z2022 103),(R u103 Z2022 103)⟩,(R (R Z2813 u39 39) u63 63)⟩,⟨⟨(R (R Z378 u16 16) u24 24),(R (R (R Z4798 u63 63) u72 72) u127 127),(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨(R u60 (R u12 Z1433 12) 60),(R (R Z5813 u63 63) u127 127),(R u60 (R u12 Z1433 12) 60),(R u60 (R u12 Z1433 12) 60)⟩,⟨Z2231,(R (R Z7332 u24 24) u88 88),Z2231,Z2231⟩,(R Z3051 u127 127)⟩,⟨⟨(R Z747 u16 16),(R Z5160 u78 78),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R (R Z1628 u24 24) u64 64),Z6254,(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u80 Z2470 80),Z7706,(R u80 Z2470 80),(R u80 Z2470 80)⟩,Z3454⟩,⟨⟨Z1009,(R (R Z5362 u63 63) u127 127),Z1009,Z1009⟩,⟨Z1850,Z6580,Z1850,Z1850⟩,(R u113 Z2616 113),Z3758⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3830,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u93 Z1070 93),(R (R Z5411 u63 63) u127 127),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1870,Z6692,Z1870,Z1870⟩,(R Z2678 u124 124)⟩,⟨⟨(R u65 Z227 65),(R (R Z4468 u63 63) u127 127),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1353,Z5645,Z1353,Z1353⟩,⟨(R Z2052 u39 39),(R Z7018 u44 44),(R Z2052 u39 39),(R Z2052 u39 39)⟩,(R u128 Z2871 128)⟩,⟨⟨(R (R (R Z507 u76 76) u78 78) u106 106),(R (R (R Z4867 u63 63) u72 72) u127 127),(R (R (R Z507 u76 76) u78 78) u106 106),(R (R (R Z507 u76 76) u78 78) u106 106)⟩,⟨(R u93 Z1488 93),Z5978,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2313 109),(R (R Z7509 u24 24) u88 88),(R u109 Z2313 109),(R u109 Z2313 109)⟩,(R u128 Z3198 128)⟩,⟨⟨Z883,Z5220,Z883,Z883⟩,⟨Z1735,Z6440,Z1735,Z1735⟩,⟨(R u113 Z2515 113),(R Z7751 u44 44),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3528⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z3983 u72 72),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1139,Z5479,Z1139,Z1139⟩,⟨Z1948,Z6809,Z1948,Z1948⟩,Z2754⟩,⟨⟨(R (R Z294 u72 72) u78 78),(R (R Z4620 u63 63) u127 127),(R (R Z294 u72 72) u78 78),(R (R Z294 u72 72) u78 78)⟩,⟨Z1395,(R (R Z5716 u63 63) u127 127),Z1395,Z1395⟩,⟨(R u45 Z2084 45),Z7178,(R u45 Z2084 45),(R u45 Z2084 45)⟩,Z2946⟩,⟨⟨Z557,(R Z5075 u78 78),Z557,Z557⟩,⟨(R u29 Z1504 29),Z6046,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u45 Z2331 45),(R (R Z7637 u24 24) u88 88),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3325⟩,⟨⟨Z933,(R (R Z5302 u63 63) u127 127),Z933,Z933⟩,⟨(R u103 Z1796 103),(R (R Z6478 u24 24) u88 88),(R u103 Z1796 103),(R u103 Z1796 103)⟩,(R u113 Z2550 113),Z3632⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4152 u78 78),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1191,(R (R Z5550 u63 63) u127 127),Z1191,Z1191⟩,⟨Z1975,Z6843,Z1975,Z1975⟩,Z2779⟩,⟨⟨Z343,(R (R Z4756 u72 72) u78 78),Z343,Z343⟩,⟨(R u12 Z1416 12),Z5779,(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨(R Z2211 u44 44),Z7254,(R Z2211 u44 44),(R Z2211 u44 44)⟩,(R (R Z2998 u106 106) u124 124)⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z5122 u78 78),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1556 29),Z6204,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 (R u103 Z2410 103) 109),(R (R (R Z7671 u24 24) u44 44) u88 88),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,Z3392⟩,⟨⟨Z986,Z5338,Z986,Z986⟩,⟨Z1830,Z6540,Z1830,Z1830⟩,(R u49 Z2588 49),Z3672⟩⟩,⟨⟨⟨(R u12 Z158 12),(R Z4288 u106 106),(R u12 Z158 12),(R u12 Z158 12)⟩,⟨Z1304,(R Z5601 u106 106),Z1304,Z1304⟩,⟨(R u103 Z2026 103),(R (R Z6947 u24 24) u88 88),(R u103 Z2026 103),(R u103 Z2026 103)⟩,Z2820⟩,⟨⟨(R u65 Z434 65),(R Z4817 u72 72),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1450,(R Z5845 u106 106),Z1450,Z1450⟩,⟨Z2238,Z7345,Z2238,Z2238⟩,(R u60 Z3067 60)⟩,⟨⟨(R u80 Z758 80),(R (R Z5172 u78 78) u106 106),(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),Z6280,(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨(R u128 (R u80 Z2477 80) 128),(R Z7712 u44 44),(R u128 (R u80 Z2477 80) 128),(R u128 (R u80 Z2477 80) 128)⟩,Z3460⟩,⟨⟨Z1019,Z5377,Z1019,Z1019⟩,⟨Z1854,(R Z6604 u44 44),Z1854,Z1854⟩,(R u60 Z2633 60),Z3762⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27181 ok27181)
