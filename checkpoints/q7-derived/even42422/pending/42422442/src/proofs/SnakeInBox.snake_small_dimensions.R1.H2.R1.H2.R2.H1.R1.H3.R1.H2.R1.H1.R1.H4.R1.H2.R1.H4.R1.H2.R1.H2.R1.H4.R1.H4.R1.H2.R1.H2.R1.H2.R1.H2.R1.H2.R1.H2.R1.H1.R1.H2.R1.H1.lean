import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
private def s42632 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 16175194287) (lf 127556503011396) (lf 57349)) (node (lf 10478020865789331144716) (lf 3416479) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 35737953558569) (lf 8264961083723387158552) (lf 35737953558569) (lf 35737953558569)) (node (lf 15101206729) (lf 936833943771676680) (lf 15101206729) (lf 15101206729))) (node (node (lf 40133315338247) (lf 7852597337) (lf 8560262118987189125158) (lf 40133315338247)) (node (lf 8486285992611741450374) (lf 963877533244899358) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 12953559197) (lf 7379454321087469649950) (lf 12953559197) (lf 12953559197)) (node (lf 53332287348809) (lf 108860778528776) (lf 53332287348809) (lf 53332287348809))) (node (node (lf 1171471) (lf 3522841) (lf 1153040265822011472) (lf 1171471)) (node (lf 11611185293) (lf 14362001443) (lf 11611185293) (lf 11611185293)) (node (lf 12027736542807803314182) (lf 100066832859176) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 141302345474257) (lf 7231790286609372577804) (lf 141302345474257) (lf 141302345474257))) (node (node (lf 84022336846697872777953286) (lf 3227975) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 64324987297813) (lf 900818886352863248) (lf 64324987297813) (lf 64324987297813)) (node (lf 5167996939) (lf 8855401021365870575662) (lf 5167996939) (lf 5167996939)) (node (lf 16577781927) (lf 8560172037099036901396) (lf 16577781927) (lf 16577781927)))) (node (node (node (lf 7158066364012550996100) (lf 132507192107241) (lf 130855843250256) (lf 7158066364012550996100)) (node (lf 10551960982613777399822) (lf 1597456) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 94298575369917379513745432) (lf 6346391615862070296604) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 14564352197) (lf 13154607172) (lf 14564352197) (lf 14564352197))) (node (node (lf 92919001325701) (lf 140753999085758) (lf 8781587028970692018232) (lf 92919001325701)) (node (lf 10920940896786378424328) (lf 864785697394393132) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 12819292335) (lf 7527055295275178770462) (lf 12819292335) (lf 12819292335)) (node (lf 119311441666201) (lf 7674593206973476683784) (lf 119311441666201) (lf 119311441666201))) (node (node (lf 44531361898505) (lf 3260709) (lf 1153051262549065832) (lf 44531361898505)) (node (lf 11142328850567594852366) (lf 900803493189845008) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 40136939708425) (lf 123156577386536) (lf 40136939708425) (lf 40136939708425)) (node (lf 1925351) (lf 7305739392490930634764) (lf 1925351) (lf 1925351))) (node (node (lf 118208171532423) (lf 3211609) (lf 118208171532423) (lf 118208171532423)) (node (lf 103915996881045) (lf 13422362640) (lf 103915996881045) (lf 103915996881045)) (node (lf 100344827939109294114947084) (lf 8265042163909842763828) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 132506789159081) (lf 130851950936086) (lf 132506789159081) (lf 132506789159081)))) (node (node (node (lf 10000375941) (lf 16175145169) (lf 134156257230956) (lf 10000375941)) (node (lf 55528088969221) (lf 10200834072) (lf 55528088969221) (lf 55528088969221)) (node (lf 864792845361676440) (lf 7084324429206577840156) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 1098999269854691524) (lf 16509788278) (lf 1098999269854691524) (lf 1098999269854691524))) (node (node (lf 11476787339) (lf 3326211) (lf 8560226106682844512324) (lf 11476787339)) (node (lf 128104447385737) (lf 963877534318641198) (lf 128104447385737) (lf 128104447385737)) (node (lf 12953559225) (lf 8265006123018195828766) (lf 12953559225) (lf 12953559225)) (node (lf 104576584825608356753915930) (lf 8560172030501967134728) (lf 104576584825608356753915930) (lf 104576584825608356753915930))) (node (node (lf 29139004465157) (lf 3408175) (lf 29139004465157) (lf 29139004465157)) (node (lf 12953444525) (lf 783713199668314128) (lf 12953444525) (lf 12953444525)) (node (lf 57730333745161) (lf 8855301941074556616748) (lf 57730333745161) (lf 57730333745161)) (node (lf 7315693605) (lf 101164599672846) (lf 7315693605) (lf 7315693605))) (node (node (lf 31337759285257) (lf 3342691) (lf 31337759285257) (lf 31337759285257)) (node (lf 93694038668630720082395158) (lf 6641539518842936737816) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 8707854109071898083468) (lf 123157516910646) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1941613) (lf 114360215797796) (lf 1941613) (lf 1941613)))) (node (node (node (lf 4764917767) (lf 134706416615604) (lf 1153029267752779812) (lf 4764917767)) (node (lf 8412490009117514285188) (lf 963856087936163868) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1564851) (lf 100066027552796) (lf 1564851) (lf 1564851)) (node (lf 103367511432038939215052822) (lf 140753058881640) (lf 103367511432038939215052822) (lf 103367511432038939215052822))) (node (node (lf 42333143932933) (lf 3244303) (lf 8707800060372300988486) (lf 42333143932933)) (node (lf 8633859947400709554314) (lf 12885426211) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 97926681079912863791333380) (lf 7527046293573482151976) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1810589) (lf 1153035862943596552) (lf 1810589) (lf 1810589))) (node (node (lf 10537312389) (lf 3350935) (lf 10537312389) (lf 10537312389)) (node (lf 3691421747) (lf 11274616848) (lf 3691421747) (lf 3691421747)) (node (lf 114912455598217) (lf 98967723868206) (lf 114912455598217) (lf 114912455598217)) (node (lf 7449944167) (lf 1153040261392826382) (lf 7449944167) (lf 7449944167))) (node (node (lf 119309428007061) (lf 3342703) (lf 119309428007061) (lf 119309428007061)) (node (lf 135801968418983) (lf 6641602569237720039448) (lf 135801968418983) (lf 135801968418983)) (node (lf 1712209) (lf 8855446071655795523656) (lf 1712209) (lf 1712209)) (node (lf 130307497500845) (lf 134151559610406) (lf 130307497500845) (lf 130307497500845))))) (node (node (node (node (lf 1138821) (lf 1958119) (lf 135253084520516) (lf 1138821)) (node (lf 85837127663780156267462668) (lf 89620801110032) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 3825655849) (lf 8265006119719660945432) (lf 3825655849) (lf 3825655849)) (node (lf 132505178579145) (lf 10403020812) (lf 132505178579145) (lf 132505178579145))) (node (node (lf 40133852274697) (lf 1693418338862825560) (lf 1153049059096592422) (lf 40133852274697)) (node (lf 31338833174565) (lf 10603749406) (lf 31338833174565) (lf 31338833174565)) (node (lf 864795044384964764) (lf 8855193846986918133790) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 48934106505241) (lf 129751499767816) (lf 48934106505241) (lf 48934106505241))) (node (node (lf 25840603766799) (lf 3473693) (lf 9003074071839315427408) (lf 25840603766799)) (node (lf 15906218125) (lf 15033172003) (lf 15906218125) (lf 15906218125)) (node (lf 15503794375) (lf 7527172394363048755240) (lf 15503794375) (lf 15503794375)) (node (lf 140752589652184) (lf 107761535320076) (lf 140752589652184) (lf 140752589652184))) (node (node (lf 100615582834835) (lf 3457353) (lf 100615582834835) (lf 100615582834835)) (node (lf 101716973740197) (lf 864791188308672528) (lf 101716973740197) (lf 101716973740197)) (node (lf 1925323) (lf 131953073193006) (lf 1925323) (lf 1925323)) (node (lf 7047274537) (lf 1153040261795479572) (lf 7047274537) (lf 7047274537)))) (node (node (node (lf 2483101701) (lf 141303419363561) (lf 127557845188696) (lf 2483101701)) (node (lf 104464276209806) (lf 878288798956634136) (lf 104464276209806) (lf 104464276209806)) (node (lf 106115288719529) (lf 7526983236581629083676) (lf 106115288719529) (lf 106115288719529)) (node (lf 14161584277) (lf 13959913552) (lf 14161584277) (lf 14161584277))) (node (node (lf 756688309476966532) (lf 17248952545) (lf 9076770962947600744504) (lf 756688309476966532)) (node (lf 128104447402149) (lf 1008900885470511148) (lf 128104447402149) (lf 128104447402149)) (node (lf 1564847) (lf 7084360459103108497438) (lf 1564847) (lf 1564847)) (node (lf 123709622395033) (lf 1153012773199069192) (lf 123709622395033) (lf 123709622395033))) (node (node (lf 1225023080250851336) (lf 3211559) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 16040452267) (lf 10200743952) (lf 16040452267) (lf 16040452267)) (node (lf 57730333745223) (lf 95669054717996) (lf 57730333745223) (lf 57730333745223)) (node (lf 1990891) (lf 1153029266142167052) (lf 1990891) (lf 1990891))) (node (node (lf 7895918115861830975622) (lf 3318163) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 6936804533563976614036) (lf 13690830864) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 112713566560397) (lf 117659824472116) (lf 112713566560397) (lf 112713566560397)) (node (lf 1049465172316979368) (lf 7674674279463350894614) (lf 1049465172316979368) (lf 1049465172316979368)))) (node (node (node (lf 13221666949) (lf 111830139851395719213236274) (lf 135255903092846) (lf 13221666949)) (node (lf 88255274378863047984037892) (lf 734173611149213724) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 499739) (lf 94568469331996) (lf 499739) (lf 499739)) (node (lf 1098999269451923604) (lf 747687708499165220) (lf 1098999269451923604) (lf 1098999269451923604))) (node (node (lf 15944059559947) (lf 3514795) (lf 1153035866970128452) (lf 15944059559947)) (node (lf 128105521160329) (lf 13087653934) (lf 128105521160329) (lf 128105521160329)) (node (lf 1153027620231151800) (lf 8265042151815214858270) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1728715) (lf 7674737322161552801800) (lf 1728715) (lf 1728715))) (node (node (lf 99516071190675) (lf 3391797) (lf 99516071190675) (lf 99516071190675)) (node (lf 16174817455) (lf 900806791724777488) (lf 16174817455) (lf 16174817455)) (node (lf 114912455614661) (lf 7896125292435443646508) (lf 114912455614661) (lf 114912455614661)) (node (lf 15906709733) (lf 118756785979406) (lf 15906709733) (lf 15906709733))) (node (node (lf 10330573011789929414664) (lf 3342697) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 93696104730989123407757334) (lf 86871619387416) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 16040730823) (lf 8265042170506912530496) (lf 16040730823) (lf 16040730823)) (node (lf 62129722466349) (lf 130852890460196) (lf 62129722466349) (lf 62129722466349)))) (node (node (node (lf 11208302727) (lf 7986667575) (lf 8707908128071660404772) (lf 11208302727)) (node (lf 30239724216359) (lf 13087506460) (lf 30239724216359) (lf 30239724216359)) (node (lf 1466523) (lf 8855301932278463594524) (lf 1466523) (lf 1466523)) (node (lf 135804250415303) (lf 1152999579059339272) (lf 135804250415303) (lf 135804250415303))) (node (node (lf 112710479093899) (lf 3457297) (lf 8560262136579375169606) (lf 112710479093899)) (node (lf 59926403915789) (lf 963880277192015939) (lf 59926403915789) (lf 59926403915789)) (node (lf 112713432342661) (lf 7379481348182792060968) (lf 112713432342661) (lf 112713432342661)) (node (lf 6376054815) (lf 1153040260990173192) (lf 6376054815) (lf 6376054815))) (node (node (lf 1237015) (lf 3473729) (lf 1237015) (lf 1237015)) (node (lf 12148170899) (lf 900814488306286608) (lf 12148170899) (lf 12148170899)) (node (lf 128107668971721) (lf 8855256906177794457646) (lf 128107668971721) (lf 128107668971721)) (node (lf 7449927719) (lf 90169885884436) (lf 7449927719) (lf 7449927719))) (node (node (lf 972878684850667668) (lf 3539313) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 135801968320663) (lf 7084333434206809341976) (lf 135801968320663) (lf 135801968320663)) (node (lf 62128917192781) (lf 123158993305676) (lf 62128917192781) (lf 62128917192781)) (node (lf 1080994218401956012) (lf 108863999754296) (lf 1080994218401956012) (lf 1080994218401956012))))) (node (node (node (node (lf 1138823) (lf 62129856946281) (lf 127556637229126) (lf 1138823)) (node (lf 990878240020267148) (lf 105564055535632) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 4362543157) (lf 109961363914776) (lf 4362543157) (lf 4362543157)) (node (lf 1728595) (lf 936833944174329870) (lf 1728595) (lf 1728595))) (node (node (lf 79791760533807327459983364) (lf 1693417238545760312) (lf 1153029269094957112) (lf 79791760533807327459983364)) (node (lf 57728185999399) (lf 900812295390167080) (lf 57728185999399) (lf 57728185999399)) (node (lf 4362592287) (lf 6715389548831227346974) (lf 4362592287) (lf 4362592287)) (node (lf 6510288921) (lf 17180983304) (lf 6510288921) (lf 6510288921))) (node (node (lf 10671480971) (lf 3408159) (lf 9076843038133824847960) (lf 10671480971)) (node (lf 1433647) (lf 16107462768) (lf 1433647) (lf 1433647)) (node (lf 15503909063) (lf 109962437656616) (lf 15503909063) (lf 15503909063)) (node (lf 827427) (lf 127552744914956) (lf 827427) (lf 827427))) (node (node (lf 118208171548823) (lf 3539277) (lf 118208171548823) (lf 118208171548823)) (node (lf 134702322573477) (lf 900825483422728208) (lf 134702322573477) (lf 134702322573477)) (node (lf 59928551710789) (lf 8264961099116549947444) (lf 59928551710789) (lf 59928551710789)) (node (lf 7584161833) (lf 91269531746326) (lf 7584161833) (lf 7584161833)))) (node (node (node (lf 4630618117) (lf 16175194321) (lf 135254426697816) (lf 4630618117)) (node (lf 417827) (lf 819738699561877528) (lf 417827) (lf 417827)) (node (lf 106115288703129) (lf 6346436651858344083484) (lf 106115288703129) (lf 106115288703129)) (node (lf 14832836757) (lf 15570526312) (lf 14832836757) (lf 14832836757))) (node (node (lf 900812294652502150) (lf 141303352131776) (lf 1153055657374416952) (lf 900812294652502150)) (node (lf 101716168335497) (lf 13087637548) (lf 101716168335497) (lf 101716168335497)) (node (lf 1441187619047702584) (lf 98966650126366) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 761931) (lf 7969822176946659196936) (lf 761931) (lf 761931))) (node (node (lf 12013707411) (lf 3326247) (lf 12013707411) (lf 12013707411)) (node (lf 12819226767) (lf 810733698323546128) (lf 12819226767) (lf 12819226767)) (node (lf 57729796874309) (lf 7527082324569524437036) (lf 57729796874309) (lf 57729796874309)) (node (lf 1990819) (lf 1153035863212032012) (lf 1990819) (lf 1990819))) (node (node (lf 7896026205551422750854) (lf 3473761) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 9002857884217955877012) (lf 6198808653873847435288) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 130306155323533) (lf 7527136373262611120182) (lf 130306155323533) (lf 130306155323533)) (node (lf 7449976939) (lf 7674728322658879438870) (lf 7449976939) (lf 7449976939)))) (node (node (node (lf 1006706695) (lf 16309182643) (lf 17181884534) (lf 1006706695)) (node (lf 99517145063557) (lf 774708756574732316) (lf 99517145063557) (lf 99517145063557)) (node (lf 516123) (lf 8855220867485170778140) (lf 516123) (lf 516123)) (node (lf 48934106488855) (lf 891820488761327684) (lf 48934106488855) (lf 48934106488855))) (node (node (lf 42333143932939) (lf 3211529) (lf 8707908145663846449220) (lf 42333143932939)) (node (lf 3154468875) (lf 12080144436) (lf 3154468875) (lf 3154468875)) (node (lf 680003) (lf 8855355976573503766558) (lf 680003) (lf 680003)) (node (lf 1810525) (lf 9002902895471056437256) (lf 1810525) (lf 1810525))) (node (node (lf 12147925139) (lf 3424567) (lf 12147925139) (lf 12147925139)) (node (lf 16174817449) (lf 774711497837576208) (lf 16174817449) (lf 16174817449)) (node (lf 119311039013063) (lf 117659287601196) (lf 119311039013063) (lf 119311039013063)) (node (lf 16443613413) (lf 134149948997646) (lf 16443613413) (lf 16443613413))) (node (node (lf 84122774184073) (lf 3244397) (lf 84122774184073) (lf 84122774184073)) (node (lf 135802102669491) (lf 6715371531134182948888) (lf 135802102669491) (lf 135802102669491)) (node (lf 13624729743) (lf 8265105220901695832128) (lf 13624729743) (lf 13624729743)) (node (lf 110016382146554406048989228) (lf 101166210285606) (lf 110016382146554406048989228) (lf 110016382146554406048989228)))) (node (node (node (lf 13355835527) (lf 16577781943) (lf 8707691956389057855526) (lf 13355835527)) (node (lf 88859811084653856798556166) (lf 878297595452440606) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 4362575925) (lf 8855355975473992138780) (lf 4362575925) (lf 4362575925)) (node (lf 118211661586583) (lf 82472499068936) (lf 118211661586583) (lf 118211661586583))) (node (node (lf 112711552835717) (lf 3195157) (lf 8707908146763358076998) (lf 112711552835717)) (node (lf 11068532865973856010252) (lf 13423370312) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 15369609413) (lf 6715425583125804515368) (lf 15369609413) (lf 15369609413)) (node (lf 12986944728738600517712) (lf 8781713103371979554824) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 47830836387863) (lf 3178821) (lf 47830836387863) (lf 47830836387863)) (node (lf 8929043885775664726162) (lf 810743593928343568) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 8560262142083443769540) (lf 7896071250339426730030) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16040927463) (lf 114359142055956) (lf 16040927463) (lf 16040927463))) (node (node (lf 237595) (lf 3252619) (lf 237595) (lf 237595)) (node (lf 9076626847213796245654) (lf 8264925054926368129048) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 53331750363153) (lf 131956428636256) (lf 53331750363153) (lf 53331750363153)) (node (lf 62129856929839) (lf 129754720993336) (lf 62129856929839) (lf 62129856929839))))) (node (node (node (node (lf 1204363) (lf 1657386792662171752) (lf 17181491270) (lf 1204363)) (node (lf 1302559) (lf 131954482479120) (lf 1302559) (lf 1302559)) (node (lf 35737953443865) (lf 8855401009271242670104) (lf 35737953443865) (lf 35737953443865)) (node (lf 1990867) (lf 11141341222) (lf 1990867) (lf 1990867))) (node (node (lf 79791760605869320014209028) (lf 17249001663) (lf 1153030368606601272) (lf 79791760605869320014209028)) (node (lf 57727112224777) (lf 13087604776) (lf 57727112224777) (lf 57727112224777)) (node (lf 12953575607) (lf 7895981169550786134046) (lf 12953575607) (lf 12953575607)) (node (lf 14564384969) (lf 8560027915313891016712) (lf 14564384969) (lf 14564384969))) (node (node (lf 11745353871) (lf 3522847) (lf 1153055659521900632) (lf 11745353871)) (node (lf 61026049777679) (lf 783709901133381648) (lf 61026049777679) (lf 61026049777679)) (node (lf 1646665) (lf 8265105207707556298792) (lf 1646665) (lf 1646665)) (node (lf 1925349) (lf 135249326424076) (lf 1925349) (lf 1925349))) (node (node (lf 100615985488019) (lf 3359063) (lf 100615985488019) (lf 100615985488019)) (node (lf 134702859493557) (lf 12885426192) (lf 134702859493557) (lf 134702859493557)) (node (lf 59928551661581) (lf 8265006135112823734324) (lf 59928551661581) (lf 59928551661581)) (node (lf 132506789404873) (lf 114359276273686) (lf 132506789404873) (lf 132506789404873)))) (node (node (node (lf 9463472261) (lf 17248952557) (lf 134155988795496) (lf 9463472261)) (node (lf 1466531) (lf 918823944382414872) (lf 1466531) (lf 1466531)) (node (lf 864792845495992488) (lf 8264898035527627112476) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 16443482309) (lf 16375832692) (lf 16443482309) (lf 16443482309))) (node (node (lf 80396297311661228071944203) (lf 3219847) (lf 8707755023276515573828) (lf 80396297311661228071944203)) (node (lf 11342749833) (lf 864786796906020910) (lf 11342749833) (lf 11342749833)) (node (lf 175926223011896) (lf 100066161770526) (lf 175926223011896) (lf 175926223011896)) (node (lf 778315) (lf 1153022668803866632) (lf 778315) (lf 778315))) (node (node (lf 7748434236364146507923) (lf 3391789) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 131403384971407) (lf 1008892084880637968) (lf 131403384971407) (lf 131403384971407)) (node (lf 57729259970569) (lf 7084369473998944649260) (lf 57729259970569) (lf 57729259970569)) (node (lf 7852597349) (lf 82472901722126) (lf 7852597349) (lf 7852597349))) (node (node (lf 48929945346069) (lf 3162467) (lf 48929945346069) (lf 48929945346069)) (node (lf 31339772698647) (lf 85772107743256) (lf 31339772698647) (lf 31339772698647)) (node (lf 8707854109071898132676) (lf 8855355989767643299894) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 15906726059) (lf 1153040261929697302) (lf 15906726059) (lf 15906726059)))) (node (node (node (lf 1543626759) (lf 7852564533) (lf 8707610890496253411364) (lf 1543626759)) (node (lf 125905692565637) (lf 864780749122306076) (lf 125905692565637) (lf 125905692565637)) (node (lf 1564861) (lf 7379508363183486566428) (lf 1564861) (lf 1564861)) (node (lf 103367511432038939215151174) (lf 1044943975603830854) (lf 103367511432038939215151174) (lf 103367511432038939215151174))) (node (node (lf 24740957921293) (lf 3178765) (lf 1153055658179723332) (lf 24740957921293)) (node (lf 15772000427) (lf 900825489529700416) (lf 15772000427) (lf 15772000427)) (node (lf 1728707) (lf 8855446048566051340318) (lf 1728707) (lf 1728707)) (node (lf 1843421) (lf 8560226073697495678984) (lf 1843421) (lf 1843421))) (node (node (lf 99516071190661) (lf 3359035) (lf 99516071190661) (lf 99516071190661)) (node (lf 131954281660588) (lf 900812289282998288) (lf 131954281660588) (lf 131954281660588)) (node (lf 119310502125705) (lf 7084360467899201519662) (lf 119310502125705) (lf 119310502125705)) (node (lf 16443547813) (lf 1153022669206519822) (lf 16443547813) (lf 16443547813))) (node (node (lf 119307280507017) (lf 3211631) (lf 119307280507017) (lf 119307280507017)) (node (lf 101717107859607) (lf 8264898033328603856920) (lf 101717107859607) (lf 101717107859607)) (node (lf 114362766901390) (lf 8855355999663247949896) (lf 114362766901390) (lf 114362766901390)) (node (lf 130307900154029) (lf 118758396592166) (lf 130307900154029) (lf 130307900154029)))) (node (node (node (lf 7305658333200028598407) (lf 7986913369) (lf 7674737338654227218470) (lf 7305658333200028598407)) (node (lf 100616656707719) (lf 900827138461597726) (lf 100616656707719) (lf 100616656707719)) (node (lf 4094074909) (lf 131951865233436) (lf 4094074909) (lf 4094074909)) (node (lf 1108004270019068054) (lf 90169080578056) (lf 1108004270019068054) (lf 1108004270019068054))) (node (node (lf 918828891447050372) (lf 3277079) (lf 1153055658313941062) (lf 918828891447050372)) (node (lf 95119232770189) (lf 13691543628) (lf 95119232770189) (lf 95119232770189)) (node (lf 1630279) (lf 8855247895680004816936) (lf 1630279) (lf 1630279)) (node (lf 1585320401457315920) (lf 1153055654153191432) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 47832446984211) (lf 3293509) (lf 47832446984211) (lf 47832446984211)) (node (lf 64324987412501) (lf 1080959575597105168) (lf 64324987412501) (lf 64324987412501)) (node (lf 8560262142083443769480) (lf 8855337970971087274030) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16577847527) (lf 134150351650836) (lf 16577847527) (lf 16577847527))) (node (node (lf 1302683) (lf 3506553) (lf 1302683) (lf 1302683)) (node (lf 35737953558581) (lf 8264952076524132401176) (lf 35737953558581) (lf 35737953558581)) (node (lf 12396716473473078722576) (lf 738675560167014408) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 1648378493627318318) (lf 17181376568) (lf 1648378493627318318) (lf 1648378493627318318)))))) (node (node (node (node (node (lf 90117) (lf 16175194287) (lf 129755526299716) (lf 90117)) (node (lf 10478164980977407000588) (lf 3383707) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 35737953558553) (lf 100065759117336) (lf 35737953558553) (lf 35737953558553)) (node (lf 16174948553) (lf 1044920334828765192) (lf 16174948553) (lf 16174948553))) (node (node (lf 13745036271621) (lf 7852597305) (lf 8707836071577133973542) (lf 13745036271621)) (node (lf 8486322021408760414342) (lf 1008895937332641822) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 12685058221) (lf 7527028273677414498334) (lf 12685058221) (lf 12685058221)) (node (lf 6510288983) (lf 114358336749576) (lf 6510288983) (lf 6510288983))) (node (node (lf 17043571204107) (lf 3375389) (lf 8707908152260916215888) (lf 17043571204107)) (node (lf 15906218149) (lf 14362632278) (lf 15906218149) (lf 15906218149)) (node (lf 98531217821732469624815622) (lf 7527136365566029725736) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 141302345441489) (lf 90169349013516) (lf 141302345441489) (lf 141302345441489))) (node (node (lf 84023517438318590189256710) (lf 3260743) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 93089501971846011145191444) (lf 918833285130780688) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 1679563) (lf 117659421818926) (lf 1679563) (lf 1679563)) (node (lf 15503777959) (lf 8781532965983954173972) (lf 15503777959) (lf 15503777959)))) (node (node (node (lf 1089541) (lf 141303419363565) (lf 134154378182736) (lf 1089541)) (node (lf 855771350710796430) (lf 734172511369134104) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 106115288719541) (lf 6641539521041959993372) (lf 106115288719541) (lf 106115288719541)) (node (lf 16443449555) (lf 13154345028) (lf 16443449555) (lf 16443449555))) (node (node (lf 110511187370117) (lf 17181884606) (lf 9002947957855609290808) (lf 110511187370117)) (node (lf 11342766245) (lf 918828892922937388) (lf 11342766245) (lf 11342766245)) (node (lf 12819292319) (lf 8264925058224903012382) (lf 12819292319) (lf 12819292319)) (node (lf 15101272265) (lf 7969741112153366380552) (lf 15101272265) (lf 15101272265))) (node (node (lf 44531361882121) (lf 3309861) (lf 1153055660595642472) (lf 44531361882121)) (node (lf 11142328850567594819598) (lf 918817891967762448) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 48933703852103) (lf 131952670539816) (lf 48933703852103) (lf 48933703852103)) (node (lf 1990887) (lf 7674674273965792755724) (lf 1990887) (lf 1990887))) (node (node (lf 118209782210711) (lf 3359067) (lf 118209782210711) (lf 118209782210711)) (node (lf 134702859460773) (lf 963882476215304208) (lf 134702859460773) (lf 134702859460773)) (node (lf 100344827939109294114897932) (lf 109963242962996) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1080992019110461640) (lf 135249997512726) (lf 1080992019110461640) (lf 1080992019110461640)))) (node (node (node (lf 11074117765) (lf 17248952529) (lf 135255768875116) (lf 11074117765)) (node (lf 29140078338053) (lf 10939990040) (lf 29140078338053) (lf 29140078338053)) (node (lf 516157) (lf 7527046286976412385308) (lf 516157) (lf 516157)) (node (lf 990910679371776148) (lf 2097179) (lf 990910679371776148) (lf 990910679371776148))) (node (node (lf 13624270987) (lf 3350935) (lf 8707800059272789360708) (lf 13624270987)) (node (lf 12416524425) (lf 1008901984982138926) (lf 12416524425) (lf 12416524425)) (node (lf 141300197728441) (lf 8855301933377975222302) (lf 141300197728441) (lf 141300197728441)) (node (lf 1810643) (lf 8707745983091911983112) (lf 1810643) (lf 1810643))) (node (node (lf 83417800140907063963435012) (lf 3440943) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 16174669997) (lf 810734797835190288) (lf 16174669997) (lf 16174669997)) (node (lf 99135754527527676485877828) (lf 105564659515436) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 7852564549) (lf 107761669537806) (lf 7852564549) (lf 7852564549))) (node (node (lf 48929945329673) (lf 3178857) (lf 48929945329673) (lf 48929945329673)) (node (lf 93696104730989123407855654) (lf 7379409281792660979736) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 14027415751) (lf 131953610063926) (lf 14027415751) (lf 14027415751)) (node (lf 62129722712141) (lf 118758262374436) (lf 62129722712141) (lf 62129722712141)))) (node (node (node (lf 4765048839) (lf 2023543) (lf 8560262117887677497380) (lf 4765048839)) (node (lf 8412526037914533249156) (lf 1080953531236483100) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1564843) (lf 7379562406379015110684) (lf 1564843) (lf 1564843)) (node (lf 103367511432038389123694614) (lf 76974940848136) (lf 103367511432038389123694614) (lf 103367511432038389123694614))) (node (node (lf 42334217805837) (lf 3293455) (lf 9002947965552190685254) (lf 42334217805837)) (node (lf 1417261) (lf 12886237248) (lf 1417261) (lf 1417261)) (node (lf 11953940559313576148996) (lf 8264916056523206393896) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 14832738461) (lf 8560262102494514708488) (lf 14832738461) (lf 14832738461))) (node (node (lf 12147990677) (lf 3375425) (lf 12147990677) (lf 12147990677)) (node (lf 3691405331) (lf 810742494416699408) (lf 3691405331) (lf 3691405331)) (node (lf 128107668906181) (lf 7084369475098456277038) (lf 128107668906181) (lf 128107668906181)) (node (lf 7047274567) (lf 8707908115977032499214) (lf 7047274567) (lf 7047274567))) (node (node (lf 119309428007049) (lf 3457393) (lf 119309428007049) (lf 119309428007049)) (node (lf 135801968418967) (lf 7895981166252251250712) (lf 135801968418967) (lf 135801968418967)) (node (lf 53331750395977) (lf 123158724870216) (lf 53331750395977) (lf 53331750395977)) (node (lf 1080994218402152652) (lf 135251071254566) (lf 1080994218402152652) (lf 1080994218402152652))))) (node (node (node (node (lf 1204357) (lf 16040911023) (lf 17181474884) (lf 1204357)) (node (lf 103914386137229) (lf 107212987154448) (lf 103914386137229) (lf 103914386137229)) (node (lf 3825655833) (lf 105563317338136) (lf 3825655833) (lf 3825655833)) (node (lf 132506252353741) (lf 936833944040112140) (lf 132506252353741) (lf 132506252353741))) (node (node (lf 40134926016521) (lf 1693418338862825528) (lf 7305793459875714990136) (lf 40134926016521)) (node (lf 22542605918217) (lf 13087522846) (lf 22542605918217) (lf 22542605918217)) (node (lf 1564735) (lf 92369580261406) (lf 1564735) (lf 1564735)) (node (lf 5973401625) (lf 130851011411976) (lf 5973401625) (lf 5973401625))) (node (node (lf 25840603750411) (lf 3490077) (lf 1153051260938453072) (lf 25840603750411)) (node (lf 130304812884133) (lf 15033720928) (lf 130304812884133) (lf 130304812884133)) (node (lf 13490512007) (lf 7896107275837910876200) (lf 13490512007) (lf 13490512007)) (node (lf 140752589652176) (lf 108861046964236) (lf 140752589652176) (lf 140752589652176))) (node (node (lf 118207768879251) (lf 3539273) (lf 118207768879251) (lf 118207768879251)) (node (lf 101716973740181) (lf 918834384642424848) (lf 101716973740181) (lf 101716973740181)) (node (lf 1663115) (lf 7084369478396991160372) (lf 1663115) (lf 1663115)) (node (lf 7584161893) (lf 8707908119275567382548) (lf 7584161893) (lf 7584161893)))) (node (node (node (lf 4630585349) (lf 132507192074449) (lf 129756868477016) (lf 4630585349)) (node (lf 1335331) (lf 774708756306296856) (lf 1335331) (lf 1335331)) (node (lf 106115288719513) (lf 7895918118056491204636) (lf 106115288719513) (lf 106115288719513)) (node (lf 16443400341) (lf 14496235547) (lf 16443400341) (lf 16443400341))) (node (node (lf 900803497552822404) (lf 17248952513) (lf 8707908139066776682552) (lf 900803497552822404)) (node (lf 12416524455) (lf 11543085091) (lf 12416524455) (lf 12416524455)) (node (lf 1564831) (lf 7527082316872943042590) (lf 1564831) (lf 1564831)) (node (lf 1008925627905540248) (lf 7231952413996934955016) (lf 1008925627905540248) (lf 1008925627905540248))) (node (node (lf 1225023080250834952) (lf 3227943) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 12819226791) (lf 711654505045000208) (lf 12819226791) (lf 12819226791)) (node (lf 48933166964745) (lf 6715425585324827770924) (lf 48933166964745) (lf 48933166964745)) (node (lf 1925315) (lf 7969930265536739541004) (lf 1925315) (lf 1925315))) (node (node (lf 7896026205551489900690) (lf 3375457) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 9002857885867424759972) (lf 14362001424) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 121510062301381) (lf 123157382692916) (lf 121510062301381) (lf 121510062301381)) (node (lf 1080992019110232232) (lf 7969822184643240591382) (lf 1080992019110232232) (lf 1080992019110232232)))) (node (node (node (lf 13221798021) (lf 16577896691) (lf 17181818990) (lf 13221798021)) (node (lf 88255274414891845003001860) (lf 711654507528044572) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1007677) (lf 6641611578635998052380) (lf 1007677) (lf 1007677)) (node (lf 1098999269854576788) (lf 1044925283906158628) (lf 1098999269854576788) (lf 1098999269854576788))) (node (node (lf 24740152582155) (lf 3547567) (lf 8560262135479863541828) (lf 24740152582155)) (node (lf 8560118005452542083208) (lf 864790095440904244) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 565315) (lf 8855337962174994251806) (lf 565315) (lf 565315)) (node (lf 1728667) (lf 7969885227341442498568) (lf 1728667) (lf 1728667))) (node (node (lf 10268876947) (lf 3424565) (lf 10268876947) (lf 10268876947)) (node (lf 12953428137) (lf 918821190502694928) (lf 12953428137) (lf 12953428137)) (node (lf 119310502125765) (lf 8265060173910305767468) (lf 119310502125765) (lf 119310502125765)) (node (lf 16443580645) (lf 127552879132686) (lf 16443580645) (lf 16443580645))) (node (node (lf 10330573028832560988180) (lf 3359083) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 93696104730988573316399126) (lf 6346436649659320827928) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 14027382927) (lf 8855337980866691924032) (lf 14027382927) (lf 14027382927)) (node (lf 59930162339885) (lf 134151425392676) (lf 59930162339885) (lf 59930162339885)))) (node (node (node (lf 13355786375) (lf 16577880279) (lf 1153049058962374692) (lf 13355786375)) (node (lf 56628540203047) (lf 756694358199435294) (lf 56628540203047) (lf 56628540203047)) (node (lf 1400987) (lf 105563585773596) (lf 1400987) (lf 1400987)) (node (lf 119311441649815) (lf 81372987424776) (lf 119311441649815) (lf 119311441649815))) (node (node (lf 112711552835723) (lf 3490065) (lf 8707836089169320017990) (lf 112711552835723)) (node (lf 11068316684945203691532) (lf 963880284506996808) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 15369576645) (lf 7527055300772736909352) (lf 15369576645) (lf 15369576645)) (node (lf 1843297) (lf 8707908112678497615880) (lf 1843297) (lf 1843297))) (node (node (lf 30238247673875) (lf 3506497) (lf 30238247673875) (lf 30238247673875)) (node (lf 16308936883) (lf 918828887084204048) (lf 16308936883) (lf 16308936883)) (node (lf 119311039013001) (lf 100067235512366) (lf 119311039013001) (lf 119311039013001)) (node (lf 7986798663) (lf 91269397528596) (lf 7986798663) (lf 7986798663))) (node (node (lf 7969822186296669536392) (lf 3391859) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 7010591510958326464662) (lf 7379481339386699038744) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 53331750395921) (lf 131955086458956) (lf 53331750395921) (lf 53331750395921)) (node (lf 1067481769849749676) (lf 114361557975096) (lf 1067481769849749676) (lf 1067481769849749676))))) (node (node (node (node (lf 1204359) (lf 62129856946257) (lf 129755660517446) (lf 1204359)) (node (lf 990895282651873428) (lf 112163272884240) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 31339638497305) (lf 8855355973274968883224) (lf 31339638497305) (lf 31339638497305)) (node (lf 7718232147) (lf 10403086356) (lf 7718232147) (lf 7718232147))) (node (node (lf 79791760605864921497911300) (lf 1007731) (lf 7674737348549831868472) (lf 79791760605864921497911300)) (node (lf 57727112241161) (lf 918826693899681832) (lf 57727112241161) (lf 57727112241161)) (node (lf 4228309039) (lf 7084324430306089467934) (lf 4228309039) (lf 4228309039)) (node (lf 5973286937) (lf 6125057697579801018376) (lf 5973286937) (lf 5973286937))) (node (node (lf 11745222795) (lf 3440927) (lf 1153049062452035672) (lf 11745222795)) (node (lf 25841409253391) (lf 16107044931) (lf 25841409253391) (lf 25841409253391)) (node (lf 14430036103) (lf 8265060171711282511912) (lf 14430036103) (lf 14430036103)) (node (lf 843843) (lf 129751768203276) (lf 843843) (lf 843843))) (node (node (lf 100615582834823) (lf 3178833) (lf 100615582834823) (lf 100615582834823)) (node (lf 134702322573461) (lf 918839882200645648) (lf 134702322573461) (lf 134702322573461)) (node (lf 59928820162629) (lf 8855256909476329340980) (lf 59928820162629) (lf 59928820162629)) (node (lf 62129453998121) (lf 101165136543766) (lf 62129453998121) (lf 62129453998121)))) (node (node (node (lf 2483200005) (lf 141303419347177) (lf 17181638744) (lf 2483200005)) (node (lf 1351843) (lf 864780748853870616) (lf 1351843) (lf 1351843)) (node (lf 101716973658265) (lf 6641584557038233780252) (lf 101716973658265) (lf 101716973658265)) (node (lf 16443449541) (lf 15570264168) (lf 16443449541) (lf 16443449541))) (node (node (lf 900812294652502148) (lf 3162371) (lf 7674737355146901635140) (lf 900812294652502148)) (node (lf 128105521160359) (lf 810743601377476654) (lf 128105521160359) (lf 128105521160359)) (node (lf 1441187619047702584) (lf 7084369466302363254814) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1007709) (lf 8560117987306438590472) (lf 1007709) (lf 1007709))) (node (node (lf 14161191059) (lf 3375401) (lf 14161191059) (lf 14161191059)) (node (lf 16040583343) (lf 819740897712504848) (lf 16040583343) (lf 16040583343)) (node (lf 44535120437257) (lf 8264952087519248678956) (lf 44535120437257) (lf 44535120437257)) (node (lf 8929278100447367282850) (lf 8707836057283482812428) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 1253401) (lf 3490145) (lf 1253401) (lf 1253401)) (node (lf 9002857885867424645268) (lf 6420169582758764707864) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 130306960629957) (lf 8265006136212335362102) (lf 130306960629957) (lf 130306960629957)) (node (lf 109412288176133265261412394) (lf 1153030366324899862) (lf 109412288176133265261412394) (lf 109412288176133265261412394)))) (node (node (node (lf 1543577607) (lf 1108019665060905138) (lf 6789149506826970382372) (lf 1543577607)) (node (lf 125906229469349) (lf 783715955829489692) (lf 125906229469349) (lf 125906229469349)) (node (lf 1007679) (lf 95667980976156) (lf 1007679) (lf 1007679)) (node (lf 65426915254295) (lf 936856485035114564) (lf 65426915254295) (lf 65426915254295))) (node (node (lf 15944059559941) (lf 3293449) (lf 1153049061109858372) (lf 15944059559941)) (node (lf 7181033515) (lf 12215148598) (lf 7181033515) (lf 7181033515)) (node (lf 1614019) (lf 112160789856286) (lf 1614019) (lf 1614019)) (node (lf 6510321741) (lf 9076689871766028861448) (lf 6510321741) (lf 6510321741))) (node (node (lf 86321931657349) (lf 3473719) (lf 86321931657349) (lf 86321931657349)) (node (lf 105564794618024) (lf 810740295393411088) (lf 105564794618024) (lf 105564794618024)) (node (lf 128107132035271) (lf 123156845821996) (lf 128107132035271) (lf 128107132035271)) (node (lf 15906676933) (lf 135249460641806) (lf 15906676933) (lf 15906676933))) (node (node (lf 101715094462613) (lf 3260781) (lf 101715094462613) (lf 101715094462613)) (node (lf 105015777091751) (lf 7084306412609045069848) (lf 105015777091751) (lf 105015777091751)) (node (lf 16040681615) (lf 117660629778496) (lf 16040681615) (lf 16040681615)) (node (lf 13429734148749316948012) (lf 107763280150566) (lf 13429734148749316948012) (lf 13429734148749316948012)))) (node (node (node (lf 11208417415) (lf 16577650871) (lf 1153022670817132582) (lf 11208417415)) (node (lf 88859811120682653817520134) (lf 810737553727979550) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 4362575917) (lf 112160655638556) (lf 4362575917) (lf 4362575917)) (node (lf 135804116066455) (lf 7674521149379438624776) (lf 135804116066455) (lf 135804116066455))) (node (node (lf 112711552966797) (lf 3277077) (lf 9076843028238220197958) (lf 112711552966797)) (node (lf 11611234469) (lf 963882481382768716) (lf 11611234469) (lf 11611234469)) (node (lf 13758931077) (lf 7084360464600666636328) (lf 13758931077) (lf 13758931077)) (node (lf 12986944728738600517712) (lf 9003074032256896827400) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 47832447000599) (lf 3195205) (lf 47832447000599) (lf 47832447000599)) (node (lf 1482805) (lf 864786790262095888) (lf 1482805) (lf 1482805)) (node (lf 7969930299079227113608) (lf 105564793733166) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16577798375) (lf 118757188632596) (lf 16577798375) (lf 16577798375))) (node (node (lf 253979) (lf 3375481) (lf 253979) (lf 253979)) (node (lf 9076653869361651826838) (lf 95667712540696) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 62127843385361) (lf 698134917183275016) (lf 62127843385361) (lf 62127843385361)) (node (lf 62129856897071) (lf 130854232637496) (lf 62129856897071) (lf 62129856897071))))) (node (node (node (node (lf 1335435) (lf 1657386792662171728) (lf 118761215164496) (lf 1335435)) (node (lf 10551816850382935736334) (lf 286736) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 4362543145) (lf 117657945423896) (lf 4362543145) (lf 4362543145)) (node (lf 1728659) (lf 12348489755) (lf 1728659) (lf 1728659))) (node (node (lf 92919001325703) (lf 17248936127) (lf 7969930289725995352120) (lf 92919001325703)) (node (lf 57728185999369) (lf 783720904101576748) (lf 57728185999369) (lf 57728185999369)) (node (lf 12953575599) (lf 8855211861385427648542) (lf 12953575599) (lf 12953575599)) (node (lf 14564384921) (lf 8707601867903835865096) (lf 14564384921) (lf 14564384921))) (node (node (lf 783713206178758790) (lf 3178789) (lf 1153056759033544792) (lf 783713206178758790)) (node (lf 11142112669538808283150) (lf 810731499300257808) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 44535120453701) (lf 8855401018067335692328) (lf 44535120453701) (lf 44535120453701)) (node (lf 1990885) (lf 17181016076) (lf 1990885) (lf 1990885))) (node (node (lf 118208171532435) (lf 3408215) (lf 118208171532435) (lf 118208171532435)) (node (lf 101716973625493) (lf 918844280247222288) (lf 101716973625493) (lf 101716973625493)) (node (lf 100344827939109294114947140) (lf 8855301945472603127860) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 128108608430249) (lf 118757322850326) (lf 128108608430249) (lf 128108608430249)))) (node (node (node (lf 10000343173) (lf 16175177937) (lf 135255500439656) (lf 10000343173)) (node (lf 1351717) (lf 918817891968114712) (lf 1351717) (lf 1351717)) (node (lf 864792845495992472) (lf 8855193845887406506012) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 14832672917) (lf 16375570548) (lf 14832672917) (lf 14832672917))) (node (node (lf 9597722763) (lf 3227907) (lf 9002902928456405270596) (lf 9597722763)) (node (lf 15637749925) (lf 918829992434565166) (lf 15637749925) (lf 15637749925)) (node (lf 12953575609) (lf 7379562407478526738462) (lf 12953575609) (lf 12953575609)) (node (lf 1007711) (lf 7305793433487435923464) (lf 1007711) (lf 1007711))) (node (node (lf 1220629) (lf 3457325) (lf 1220629) (lf 1220629)) (node (lf 131403384938639) (lf 10469212176) (lf 131403384938639) (lf 131403384938639)) (node (lf 57730333810761) (lf 100067101294636) (lf 57730333810761) (lf 57730333810761)) (node (lf 7047258181) (lf 1153003977508569102) (lf 7047258181) (lf 7047258181))) (node (node (lf 31337759301641) (lf 3195235) (lf 31337759301641) (lf 31337759301641)) (node (lf 65424767508519) (lf 6198817661073102192664) (lf 65424767508519) (lf 65424767508519)) (node (lf 8117504253868195217548) (lf 112162400469046) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16040943787) (lf 91270471270436) (lf 16040943787) (lf 16040943787)))) (node (node (node (lf 2617368583) (lf 1675403390463279156) (lf 1153012775078117412) (lf 2617368583)) (node (lf 125906229436549) (lf 900809546141335580) (lf 125906229436549) (lf 125906229436549)) (node (lf 1548467) (lf 8264952078723155656732) (lf 1548467) (lf 1548467)) (node (lf 103366625961301253300994070) (lf 1044949473161969744) (lf 103366625961301253300994070) (lf 103366625961301253300994070))) (node (node (lf 42333143965709) (lf 3244301) (lf 1153056757691367492) (lf 42333143965709)) (node (lf 11745452171) (lf 900827140743299136) (lf 11745452171) (lf 11745452171)) (node (lf 1613893) (lf 123155906297886) (lf 1613893) (lf 1613893)) (node (lf 15101305037) (lf 8707800026287440527368) (lf 15101305037) (lf 15101305037))) (node (node (lf 10268876933) (lf 3391803) (lf 10268876933) (lf 10268876933)) (node (lf 131954281660584) (lf 918826688060915728) (lf 131954281660584) (lf 131954281660584)) (node (lf 128106595147913) (lf 7379508373079091216430) (lf 128106595147913) (lf 128106595147913)) (node (lf 15369543845) (lf 8707800029585975410702) (lf 15369543845) (lf 15369543845))) (node (node (lf 119309428007063) (lf 3244399) (lf 119309428007063) (lf 119309428007063)) (node (lf 135802102669479) (lf 8855193843688383250456) (lf 135802102669479) (lf 135802102669479)) (node (lf 130855844003982) (lf 112163608428616) (lf 130855844003982) (lf 130855844003982)) (node (lf 132507057823949) (lf 127554489745446) (lf 132507057823949) (lf 132507057823949)))) (node (node (node (lf 1122313) (lf 7986913337) (lf 1153030367398641702) (lf 1122313)) (node (lf 100617059360903) (lf 918823944785068062) (lf 100617059360903) (lf 100617059360903)) (node (lf 4094009373) (lf 6641584558137745408030) (lf 4094009373) (lf 4094009373)) (node (lf 1108004270018969750) (lf 91268592222216) (lf 1108004270018969750) (lf 1108004270018969750))) (node (node (lf 918828892453707914) (lf 3293463) (lf 1153056757825585222) (lf 918828892453707914)) (node (lf 130303739125925) (lf 13690830915) (lf 130303739125925) (lf 130303739125925)) (node (lf 56630687899719) (lf 98967321215016) (lf 56630687899719) (lf 56630687899719)) (node (lf 1585320401323098192) (lf 1153056753664835592) (lf 1585320401323098192) (lf 1585320401323098192))) (node (node (lf 30238650327047) (lf 3342661) (lf 30238650327047) (lf 30238650327047)) (node (lf 31339638464533) (lf 11677319184) (lf 31339638464533) (lf 31339638464533)) (node (lf 8560262142083443753096) (lf 109962840309806) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16040911047) (lf 135249863294996) (lf 16040911047) (lf 16040911047))) (node (node (lf 1269907) (lf 3539321) (lf 1269907) (lf 1269907)) (node (lf 31339772813353) (lf 98966247473176) (lf 31339772813353) (lf 31339772813353)) (node (lf 14027432137) (lf 747682759421771784) (lf 14027432137) (lf 14027432137)) (node (lf 16175194347) (lf 108864805060676) (lf 16175194347) (lf 16175194347)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 1958123) (lf 130855037943876) (lf 77978150488493595035746308)) (node (lf 10478164998020038606868) (lf 89620398407696) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 4362543159) (lf 7379562404179991855128) (lf 4362543159) (lf 4362543159)) (node (lf 16175079633) (lf 140747891343368) (lf 16175079633) (lf 16175079633))) (node (node (lf 22541129293829) (lf 7852466233) (lf 1153040263003439142) (lf 22541129293829)) (node (lf 8486322024707295297670) (lf 1080971123556745246) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12685058205) (lf 7895963155152276619294) (lf 12685058205) (lf 12685058205)) (node (lf 53332287348761) (lf 118756383326216) (lf 53332287348761) (lf 53332287348761))) (node (node (lf 17043571204103) (lf 3391773) (lf 1153049061915164752) (lf 17043571204103)) (node (lf 12684992653) (lf 14362001475) (lf 12684992653) (lf 12684992653)) (node (lf 12027736550504384708614) (lf 8265006128515753967656) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1153045214430691536) (lf 91268860657676) (lf 1153045214430691536) (lf 1153045214430691536))) (node (node (lf 84023517546404981246148614) (lf 3293511) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 93091568025198314593337380) (lf 1080962874132037648) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 15772262603) (lf 8855446057362144362542) (lf 15772262603) (lf 15772262603)) (node (lf 1908841) (lf 8707800032884510294036) (lf 1908841) (lf 1908841)))) (node (node (node (lf 872488965) (lf 132507192107217) (lf 135253889826896) (lf 872488965)) (node (lf 87421510402190) (lf 702645109250031640) (lf 87421510402190) (lf 87421510402190)) (node (lf 101717107974313) (lf 7084261378811794538524) (lf 101717107974313) (lf 101717107974313)) (node (lf 14564352149) (lf 13288824902) (lf 14564352149) (lf 14564352149))) (node (node (lf 110512261111941) (lf 17181819070) (lf 9076734934150581715000) (lf 110512261111941)) (node (lf 101716168335525) (lf 963864889196724268) (lf 101716168335525) (lf 101716168335525)) (node (lf 1564855) (lf 95668115193886) (lf 1564855) (lf 1564855)) (node (lf 15101272217) (lf 8560036922513145774088) (lf 15101272217) (lf 15101272217))) (node (node (lf 1224988445433233416) (lf 3326245) (lf 1153056760107286632) (lf 1224988445433233416)) (node (lf 11745452199) (lf 963853888912556048) (lf 11745452199) (lf 11745452199)) (node (lf 57729796874311) (lf 6641611587432091074604) (lf 57729796874311) (lf 57729796874311)) (node (lf 1892547) (lf 8781478918390379118604) (lf 1892547) (lf 1892547))) (node (node (lf 118209782145159) (lf 3391835) (lf 118209782145159) (lf 118209782145159)) (node (lf 134702859460757) (lf 1008918473160097808) (lf 134702859460757) (lf 134702859460757)) (node (lf 114912724082885) (lf 8265060178308352278580) (lf 114912724082885) (lf 114912724082885)) (node (lf 1080992019110461608) (lf 17181098006) (lf 1080992019110461608) (lf 1080992019110461608)))) (node (node (node (lf 13221601413) (lf 1990771) (lf 17181802604) (lf 13221601413)) (node (lf 88253503491431971867082756) (lf 10201096216) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 499763) (lf 8264916049926136627228) (lf 499763) (lf 499763)) (node (lf 1098999269854691476) (lf 2097307) (lf 1098999269854691476) (lf 1098999269854691476))) (node (node (lf 7453250302387237781643) (lf 3449251) (lf 9002947964452679057476) (lf 7453250302387237781643)) (node (lf 15637881001) (lf 11678277678) (lf 15637881001) (lf 15637881001)) (node (lf 17248559293) (lf 105563719991326) (lf 17248559293) (lf 17248559293)) (node (lf 1810635) (lf 9002893888271801679880) (lf 1810635) (lf 1810635))) (node (node (lf 10182836929063844724740) (lf 3457327) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 12953444521) (lf 819741997224149008) (lf 12953444521) (lf 12953444521)) (node (lf 99135754527527676485877768) (lf 7527172396562072010796) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 7852564517) (lf 108861181181966) (lf 7852564517) (lf 7852564517))) (node (node (lf 48932092846101) (lf 3211625) (lf 48932092846101) (lf 48932092846101)) (node (lf 93696104730989123407855638) (lf 7895918115857467949080) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 16040730827) (lf 7527172407557188288576) (lf 16040730827) (lf 16040730827)) (node (lf 59930564993069) (lf 127554355527716) (lf 59930564993069) (lf 59930564993069)))) (node (node (node (lf 9597689991) (lf 7986896951) (lf 8707836070477622345764) (lf 9597689991)) (node (lf 8412526040113556504708) (lf 10940022812) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1564827) (lf 7527136358968959959068) (lf 1564827) (lf 1564827)) (node (lf 119311441748167) (lf 78074452492296) (lf 119311441748167) (lf 119311441748167))) (node (node (lf 81000834017446539126980612) (lf 3375377) (lf 9076734941847163109446) (lf 81000834017446539126980612)) (node (lf 59926403964965) (lf 12885450816) (lf 59926403964965) (lf 59926403964965)) (node (lf 11953940561512599404548) (lf 94569274638376) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 6510338135) (lf 8707836055084459556872) (lf 6510338135) (lf 6510338135))) (node (node (lf 12147925125) (lf 3408193) (lf 12147925125) (lf 12147925125)) (node (lf 7717969971) (lf 819749693805658128) (lf 7717969971) (lf 7717969971)) (node (lf 119310502109321) (lf 7379517380278345973806) (lf 119310502109321) (lf 119310502109321)) (node (lf 7047274535) (lf 82473304375316) (lf 7047274535) (lf 7047274535))) (node (node (lf 828746454143238280) (lf 3482023) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 105015642742935) (lf 8264916047727113371672) (lf 105015642742935) (lf 105015642742935)) (node (lf 62127843418185) (lf 131954818023496) (lf 62127843418185) (lf 62127843418185)) (node (lf 1080994218402152620) (lf 17181229094) (lf 1080994218402152620) (lf 1080994218402152620))))) (node (node (node (node (lf 1335429) (lf 1958063) (lf 114362497499206) (lf 1335429)) (node (lf 121506572181645) (lf 100066497314832) (lf 121506572181645) (lf 121506572181645)) (node (lf 35737953542185) (lf 7527172385566955733016) (lf 35737953542185) (lf 35737953542185)) (node (lf 132506252353737) (lf 1062926486128656396) (lf 132506252353737) (lf 132506252353737))) (node (node (lf 40134926082057) (lf 1693418338862694456) (lf 7674728341350577111096) (lf 40134926082057)) (node (lf 57727112241189) (lf 774711505823563816) (lf 57727112241189) (lf 57727112241189)) (node (lf 4362592311) (lf 6420241643651337650206) (lf 4362592311) (lf 4362592311)) (node (lf 6510288969) (lf 134149546344456) (lf 6510288969) (lf 6510288969))) (node (node (lf 25840603750407) (lf 3522845) (lf 1153056758496673872) (lf 25840603750407)) (node (lf 130303739076749) (lf 15033172035) (lf 130303739076749) (lf 130303739076749)) (node (lf 127008023060679) (lf 8265042157312772997160) (lf 127008023060679) (lf 127008023060679)) (node (lf 140752589619408) (lf 114358605185036) (lf 140752589619408) (lf 140752589619408))) (node (node (lf 87421443301511) (lf 3391821) (lf 87421443301511) (lf 87421443301511)) (node (lf 134702591025331) (lf 1008906378532012048) (lf 134702591025331) (lf 134702591025331)) (node (lf 15772246155) (lf 7379517383576880857140) (lf 15772246155) (lf 15772246155)) (node (lf 7047258153) (lf 1153049057888632852) (lf 7047258153) (lf 7047258153)))) (node (node (node (lf 1409392645) (lf 16175194345) (lf 130856380121176) (lf 1409392645)) (node (lf 303139) (lf 878297595049787416) (lf 303139) (lf 303139)) (node (lf 101717107875993) (lf 8855148809891132719132) (lf 101717107875993) (lf 101717107875993)) (node (lf 14832836805) (lf 14496784472) (lf 14832836805) (lf 14832836805))) (node (node (lf 900812293645844612) (lf 17248821441) (lf 1153051259327840312) (lf 900812293645844612)) (node (lf 11342766217) (lf 11544059948) (lf 11342766217) (lf 11342766217)) (node (lf 1581121) (lf 8264952079822667284510) (lf 1581121) (lf 1581121)) (node (lf 778333) (lf 7305739390291907379208) (lf 778333) (lf 778333))) (node (node (lf 1543675923) (lf 3260711) (lf 1543675923) (lf 1543675923)) (node (lf 11745419407) (lf 756690501989793808) (lf 11745419407) (lf 11745419407)) (node (lf 57729259986953) (lf 7084360466799689891884) (lf 57729259986953) (lf 57729259986953)) (node (lf 1925283) (lf 8707800028486463782924) (lf 1925283) (lf 1925283))) (node (node (lf 7896026202252887867526) (lf 3408225) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 9002857885867424759956) (lf 15033171984) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 130306155323589) (lf 131953475846196) (lf 130306155323589) (lf 130306155323589)) (node (lf 1080992018976014504) (lf 9076626829067826954262) (lf 1080992018976014504) (lf 1080992018976014504)))) (node (node (node (lf 7231862348606289805445) (lf 16577880275) (lf 135256305746036) (lf 7231862348606289805445)) (node (lf 88255274414894044026257412) (lf 878288799225069596) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 516147) (lf 7084333436405832597532) (lf 516147) (lf 516147)) (node (lf 1761367) (lf 1044926383417786406) (lf 1761367) (lf 1761367))) (node (node (lf 42332338626571) (lf 3383707) (lf 8707836088069808390212) (lf 42332338626571)) (node (lf 1400875) (lf 918833290969448500) (lf 1400875) (lf 1400875)) (node (lf 581699) (lf 109961766567966) (lf 581699) (lf 581699)) (node (lf 1663131) (lf 8560181037701221892104) (lf 1663131) (lf 1663131))) (node (node (lf 99516339626131) (lf 3359031) (lf 99516339626131) (lf 99516339626131)) (node (lf 16174653609) (lf 1080950779503951888) (lf 16174653609) (lf 16174653609)) (node (lf 128106595147973) (lf 8855355984270085161004) (lf 128106595147973) (lf 128106595147973)) (node (lf 15638241477) (lf 129751902421006) (lf 15638241477) (lf 15638241477))) (node (node (lf 10330573028832560988168) (lf 3178861) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 101717107957927) (lf 6420223625954293252120) (lf 101717107957927) (lf 101717107957927)) (node (lf 16040730767) (lf 109964048269376) (lf 16040730767) (lf 16040730767)) (node (lf 13429734148749317144652) (lf 135250937036836) (lf 13429734148749317144652) (lf 13429734148749317144652)))) (node (node (node (lf 10134610055) (lf 16577880247) (lf 7674674288259443916838) (lf 10134610055)) (node (lf 88858040197222780681601030) (lf 774708756708950046) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 855787295240175770) (lf 109961632350236) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 135804250415255) (lf 8707529810309797806088) (lf 135804250415255) (lf 135804250415255))) (node (node (lf 95118293049477) (lf 3522833) (lf 9076770970644182138950) (lf 95118293049477)) (node (lf 11068532857727317475340) (lf 13423108168) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 13490495621) (lf 8855220874082240544808) (lf 13490495621) (lf 13490495621)) (node (lf 53332690018385) (lf 9076842994153359736840) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 47830433718291) (lf 3522881) (lf 47830433718291) (lf 47830433718291)) (node (lf 12282388627) (lf 1080958476085461008) (lf 12282388627) (lf 12282388627)) (node (lf 128107132035209) (lf 7379562416274619760686) (lf 128107132035209) (lf 128107132035209)) (node (lf 7986798631) (lf 101165002326036) (lf 7986798631) (lf 7986798631))) (node (node (lf 972878684850667656) (lf 3178869) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 9076653869361651925158) (lf 7527055291976643887128) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 62127843418129) (lf 123159664394326) (lf 62127843418129) (lf 62127843418129)) (node (lf 1080994217999302828) (lf 118759604551736) (lf 1080994217999302828) (lf 1080994217999302828))))) (node (node (node (node (lf 1335431) (lf 62129856913489) (lf 130855172161606) (lf 1335431)) (node (lf 990895282651873420) (lf 117653516083216) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 3825639465) (lf 112160387203096) (lf 3825639465) (lf 3825639465)) (node (lf 5839151123) (lf 10403102742) (lf 5839151123) (lf 5839151123))) (node (node (lf 79791760605869319544422404) (lf 1007723) (lf 7969885253729721565240) (lf 79791760605869319544422404)) (node (lf 31338833158153) (lf 963862690173468712) (lf 31338833158153) (lf 31338833158153)) (node (lf 4228309023) (lf 7379472335485979164702) (lf 4228309023) (lf 4228309023)) (node (lf 12691792317210438467608) (lf 6789140484234552836104) (lf 12691792317210438467608) (lf 12691792317210438467608))) (node (node (lf 10671480967) (lf 3473695) (lf 8781713147352444665944) (lf 10671480967)) (node (lf 61026049810471) (lf 16107724912) (lf 61026049810471) (lf 61026049810471)) (node (lf 15503777927) (lf 8855355982071061905448) (lf 15503777927) (lf 15503777927)) (node (lf 106994141370981130044981282) (lf 130851279847436) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 118207768879239) (lf 3211601) (lf 118207768879239) (lf 118207768879239)) (node (lf 103916265447589) (lf 963875879145439248) (lf 103916265447589) (lf 103916265447589)) (node (lf 44535388872717) (lf 7379562419573154644020) (lf 44535388872717) (lf 44535388872717)) (node (lf 7047028777) (lf 107762206408726) (lf 7047028777) (lf 7047028777)))) (node (node (node (lf 4630683653) (lf 16175177961) (lf 129757942218856) (lf 4630683653)) (node (lf 1368227) (lf 864774695835664408) (lf 1368227) (lf 1368227)) (node (lf 106115288604825) (lf 7379454319987958022172) (lf 106115288604825) (lf 106115288604825)) (node (lf 14564237461) (lf 15838961772) (lf 14564237461) (lf 14564237461))) (node (node (lf 1138699) (lf 3187075) (lf 7969885260326791331908) (lf 1138699)) (node (lf 128104447402121) (lf 819750800632234030) (lf 128104447402121) (lf 128104447402121)) (node (lf 175926223028284) (lf 7527091324072197799966) (lf 175926223028284) (lf 175926223028284)) (node (lf 761883) (lf 8707691939896383438856) (lf 761883) (lf 761883))) (node (node (lf 12013723795) (lf 3457321) (lf 12013723795) (lf 12013723795)) (node (lf 16040452239) (lf 864776894657298448) (lf 16040452239) (lf 16040452239)) (node (lf 57730333745221) (lf 8855247897879028072492) (lf 57730333745221) (lf 57730333745221)) (node (lf 1876069) (lf 1153040261258608652) (lf 1876069) (lf 1876069))) (node (node (lf 13745439023113) (lf 3514795) (lf 13745439023113) (lf 13745439023113)) (node (lf 1499191) (lf 6641530511643681980440) (lf 1499191) (lf 1499191)) (node (lf 121509793800333) (lf 105565330604086) (lf 121509793800333) (lf 121509793800333)) (node (lf 16040960235) (lf 8707800033984021921814) (lf 16040960235) (lf 16040960235)))) (node (node (node (lf 2617319431) (lf 2007157) (lf 7969741127546529169444) (lf 2617319431)) (node (lf 99517413499013) (lf 810737553593761820) (lf 99517413499013) (lf 99517413499013)) (node (lf 417835) (lf 6715425576528734748700) (lf 417835) (lf 417835)) (node (lf 65426781003847) (lf 1044942876092203076) (lf 65426781003847) (lf 65426781003847))) (node (node (lf 24740152582149) (lf 3326217) (lf 1153051260133146692) (lf 24740152582149)) (node (lf 11745468587) (lf 12214362166) (lf 11745468587) (lf 11745468587)) (node (lf 1630403) (lf 8265105202209998159902) (lf 1630403) (lf 1630403)) (node (lf 6510321693) (lf 1153030365385375752) (lf 6510321693) (lf 6510321693))) (node (node (lf 99516339658901) (lf 3522871) (lf 99516339658901) (lf 99516339658901)) (node (lf 1080969475363537064) (lf 819747494782369808) (lf 1080969475363537064) (lf 1080969475363537064)) (node (lf 114912455614601) (lf 131952938975276) (lf 114912455614601) (lf 114912455614601)) (node (lf 15906676901) (lf 17181032462) (lf 15906676901) (lf 15906676901))) (node (node (lf 119307280507029) (lf 3309933) (lf 119307280507029) (lf 119307280507029)) (node (lf 105015777091735) (lf 7379454317788934766616) (lf 105015777091735) (lf 105015777091735)) (node (lf 16040648847) (lf 123158187999296) (lf 16040648847) (lf 16040648847)) (node (lf 132507057873101) (lf 108862791794726) (lf 132507057873101) (lf 132507057873101)))) (node (node (node (lf 13355901063) (lf 1112522164304265398) (lf 7674728331454972461094) (lf 13355901063)) (node (lf 88859811120685952352403462) (lf 819744752982736926) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 4362575901) (lf 117658213859356) (lf 4362575901) (lf 4362575901)) (node (lf 1108004270019068102) (lf 8707538817509052563464) (lf 1108004270019068102) (lf 1108004270019068102))) (node (node (lf 774704907278172292) (lf 3162391) (lf 1153049061244076102) (lf 774704907278172292)) (node (lf 11611234445) (lf 963882476215304259) (lf 11611234445) (lf 11611234445)) (node (lf 15369543813) (lf 7527082322370501181480) (lf 15369543813) (lf 15369543813)) (node (lf 1585320401457348696) (lf 1153051256106614792) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 30238650327059) (lf 3227973) (lf 30238650327059) (lf 30238650327059)) (node (lf 29140480991253) (lf 900815587817930768) (lf 29140480991253) (lf 29140480991253)) (node (lf 8560226109437932765320) (lf 7527172397661583638574) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 15638257863) (lf 127553281785876) (lf 15638257863) (lf 15638257863))) (node (node (lf 221195) (lf 3424633) (lf 221195) (lf 221195)) (node (lf 9076653868811560468630) (lf 6715425574329711493144) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 62128917192721) (lf 698136016694919176) (lf 62128917192721) (lf 62128917192721)) (node (lf 1648379043718709350) (lf 134152767569976) (lf 1648379043718709350) (lf 1648379043718709350))))) (node (node (node (node (lf 1597579) (lf 1657386792662138960) (lf 127557308317776) (lf 1597579)) (node (lf 10551960965571011592206) (lf 1335312) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 4362543129) (lf 123155503644696) (lf 4362543129) (lf 4362543129)) (node (lf 16309215443) (lf 12349300792) (lf 16309215443) (lf 16309215443))) (node (node (lf 110511187370119) (lf 16577847487) (lf 8560226100085774745656) (lf 110511187370119)) (node (lf 10920724715757726105608) (lf 810742501865848876) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 12953575583) (lf 94568603549726) (lf 12953575583) (lf 12953575583)) (node (lf 123709622509769) (lf 1153011673687425032) (lf 123709622509769) (lf 123709622509769))) (node (node (lf 9346855575561) (lf 3195173) (lf 8781713156148537688168) (lf 9346855575561)) (node (lf 11142328850567594852390) (lf 819738698689216528) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 48933166964805) (lf 117659019165736) (lf 48933166964805) (lf 48933166964805)) (node (lf 1876163) (lf 8560036924712169029644) (lf 1876163) (lf 1876163))) (node (node (lf 118209782145171) (lf 3424599) (lf 118209782145171) (lf 118209782145171)) (node (lf 134702591025317) (lf 1008916274136809488) (lf 134702591025317) (lf 134702591025317)) (node (lf 100344237589254090412032012) (lf 105565196386356) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 132506789388457) (lf 127553416003606) (lf 132506789388457) (lf 132506789388457)))) (node (node (node (lf 11074084997) (lf 141303419314385) (lf 17181769832) (lf 11074084997)) (node (lf 29140078370853) (lf 963853888912908312) (lf 29140078370853) (lf 29140078370853)) (node (lf 833265998702641304) (lf 92369446043676) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 16443482261) (lf 16509747227) (lf 16443482261) (lf 16443482261))) (node (node (lf 11476770955) (lf 3260675) (lf 1153030369411907652) (lf 11476770955)) (node (lf 101716168319113) (lf 963865988708352046) (lf 101716168319113) (lf 101716168319113)) (node (lf 141300197744825) (lf 7527136360068471586846) (lf 141300197744825) (lf 141300197744825)) (node (lf 680011) (lf 7674728314962298044424) (lf 680011) (lf 680011))) (node (node (lf 29139004465171) (lf 3522861) (lf 29139004465171) (lf 29139004465171)) (node (lf 8781505959233624260750) (lf 756691601501437968) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 48933703852041) (lf 7379562415175108132908) (lf 48933703852041) (lf 48933703852041)) (node (lf 7047258149) (lf 90169483231246) (lf 7047258149) (lf 7047258149))) (node (node (lf 48929945346057) (lf 3228003) (lf 48929945346057) (lf 48929945346057)) (node (lf 30239992635415) (lf 6346391613663047041048) (lf 30239992635415) (lf 30239992635415)) (node (lf 8707854109071898132620) (lf 8265105215404137693238) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 15772246187) (lf 101166076067876) (lf 15772246187) (lf 15772246187)))) (node (node (node (lf 4764852231) (lf 16443662517) (lf 8560118002699601379364) (lf 4764852231)) (node (lf 6641602578041397330052) (lf 918823944650850332) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1548459) (lf 8855247889082935050268) (lf 1548459) (lf 1548459)) (node (lf 103367511432038939215151126) (lf 1098992668690514000) (lf 103367511432038939215151126) (lf 103367511432038939215151126))) (node (node (lf 42334217707533) (lf 3293453) (lf 7969930297422576746566) (lf 42334217707533)) (node (lf 15772016811) (lf 918839888039215168) (lf 15772016811) (lf 15772016811)) (node (lf 11953940561512800755778) (lf 131951999451166) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 15101304989) (lf 9002947931467330224136) (lf 15101304989) (lf 15101304989))) (node (node (lf 12147957909) (lf 3440955) (lf 12147957909) (lf 12147957909)) (node (lf 131954281644200) (lf 963862685005709328) (lf 131954281644200) (lf 131954281644200)) (node (lf 119311039013061) (lf 7896017207143898185774) (lf 119311039013061) (lf 119311039013061)) (node (lf 9003074085041038983332) (lf 1153035863346249742) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 101715094446217) (lf 3285391) (lf 101715094446217) (lf 101715094446217)) (node (lf 135802102669463) (lf 92369177608216) (lf 135802102669463) (lf 135802102669463)) (node (lf 130855843971214) (lf 8265105225299742343240) (lf 130855843971214) (lf 130855843971214)) (node (lf 132507057823917) (lf 129753513033766) (lf 132507057823917) (lf 132507057823917)))) (node (node (node (lf 13745036271623) (lf 7986815065) (lf 8707800042780114944038) (lf 13745036271623)) (node (lf 6715398561535624495238) (lf 918841536971112478) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 12953559221) (lf 6715371534432717832222) (lf 12953559221) (lf 12953559221)) (node (lf 1108003719927611542) (lf 101164197019656) (lf 1108003719927611542) (lf 1108003719927611542))) (node (node (lf 7527046286980775231620) (lf 3375385) (lf 8560262142076933308496) (lf 7527046286980775231620)) (node (lf 130303739125901) (lf 13691805772) (lf 130303739125901) (lf 130303739125901)) (node (lf 12027736550504451858498) (lf 7084369471799921393704) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 123709890961617) (lf 78074720927756) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 47830836371463) (lf 3162439) (lf 47830836371463) (lf 47830836371463)) (node (lf 64325255864357) (lf 819754091852234768) (lf 64325255864357) (lf 64325255864357)) (node (lf 1663051) (lf 8855355985369596788782) (lf 1663051) (lf 1663051)) (node (lf 16040911015) (lf 17181081620) (lf 16040911015) (lf 16040911015))) (node (node (lf 1269899) (lf 3187075) (lf 1269899) (lf 1269899)) (node (lf 31339772813337) (lf 7084369463003828371480) (lf 31339772813337) (lf 31339772813337)) (node (lf 15101206733) (lf 882790748243132424) (lf 15101206733) (lf 15101206733)) (node (lf 16175194343) (lf 114362363281476) (lf 16175194343) (lf 16175194343)))))) (node (node (node (node (node (lf 1106053) (lf 16040943791) (lf 134153572876356) (lf 1106053)) (node (lf 10478164998020038606860) (lf 83567380201488) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 31339772715033) (lf 7527136356769936703512) (lf 31339772715033) (lf 31339772715033)) (node (lf 123709085556937) (lf 698136016963354636) (lf 123709085556937) (lf 123709085556937))) (node (node (lf 22541666230281) (lf 7047159865) (lf 8707908129171172032550) (lf 22541666230281)) (node (lf 1384489) (lf 10940039198) (lf 1384489) (lf 1384489)) (node (lf 12684992669) (lf 8264898036627138740254) (lf 12684992669) (lf 12684992669)) (node (lf 5973401673) (lf 127552476479496) (lf 5973401673) (lf 5973401673))) (node (node (lf 25839664226311) (lf 3440925) (lf 8781713142954398154832) (lf 25839664226311)) (node (lf 15906349229) (lf 14362894422) (lf 15906349229) (lf 15906349229)) (node (lf 14430052551) (lf 105564391079976) (lf 14430052551) (lf 14430052551)) (node (lf 123709823844560) (lf 101164465455116) (lf 123709823844560) (lf 123709823844560))) (node (node (lf 87421443301523) (lf 3342663) (lf 87421443301523) (lf 87421443301523)) (node (lf 93091568025198314593337364) (lf 12080021520) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 13758980235) (lf 123156980039726) (lf 13758980235) (lf 13758980235)) (node (lf 7584161895) (lf 8781587009179482718228) (lf 7584161895) (lf 7584161895)))) (node (node (node (lf 1409359877) (lf 16175194349) (lf 17181573200) (lf 1409359877)) (node (lf 104464276209814) (lf 734173610880778264) (lf 104464276209814) (lf 104464276209814)) (node (lf 101717107974297) (lf 7379409283991684235292) (lf 101717107974297) (lf 101717107974297)) (node (lf 16443400389) (lf 13288562758) (lf 16443400389) (lf 16443400389))) (node (node (lf 110512261243017) (lf 16510730430) (lf 8707836081472738623544) (lf 110512261243017)) (node (lf 92919941079177) (lf 963864884029186092) (lf 92919941079177) (lf 92919941079177)) (node (lf 12819226783) (lf 6715425577628246376478) (lf 12819226783) (lf 12819226783)) (node (lf 14564270233) (lf 8707610875103090622472) (lf 14564270233) (lf 14564270233))) (node (node (lf 1225023080250851340) (lf 3162407) (lf 1153056760912593012) (lf 1225023080250851340)) (node (lf 11745452175) (lf 1080947480969019408) (lf 11745452175) (lf 11745452175)) (node (lf 44535120453641) (lf 7084333445201925619756) (lf 44535120453641) (lf 44535120453641)) (node (lf 1892515) (lf 7969876222341210996748) (lf 1892515) (lf 1892515))) (node (node (lf 6715326495144419672198) (lf 3539291) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 134702322458773) (lf 1080976068271767568) (lf 134702322458773) (lf 134702322458773)) (node (lf 114912724082829) (lf 112162266251316) (lf 114912724082829) (lf 114912724082829)) (node (lf 8855486620552901755048) (lf 7305739397988488773654) (lf 8855486620552901755048) (lf 8855486620552901755048)))) (node (node (node (lf 11074183301) (lf 7852679219) (lf 134156391448686) (lf 11074183301)) (node (lf 88255274414894044227608610) (lf 13087473688) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 499755) (lf 8855211860285916020764) (lf 499755) (lf 499755)) (node (lf 1098997070428668052) (lf 2097275) (lf 1098997070428668052) (lf 1098997070428668052))) (node (node (lf 1155085) (lf 3482023) (lf 9076734940747651481668) (lf 1155085)) (node (lf 15637749897) (lf 11677491246) (lf 15637749897) (lf 15637749897)) (node (lf 17248559289) (lf 7527172388865490616350) (lf 17248559289) (lf 17248559289)) (node (lf 1810587) (lf 1153029265873731592) (lf 1810587) (lf 1810587))) (node (node (lf 86321931657363) (lf 3506479) (lf 86321931657363) (lf 86321931657363)) (node (lf 16174669993) (lf 864777994168942608) (lf 16174669993) (lf 16174669993)) (node (lf 99135754527527676485861384) (lf 109962706092076) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 6778560549) (lf 114358739402766) (lf 6778560549) (lf 6778560549))) (node (node (lf 48932092846089) (lf 3309929) (lf 48932092846089) (lf 48932092846089)) (node (lf 93696104703966975552176150) (lf 8264852997332330070040) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 14027415695) (lf 7896107289032050409536) (lf 14027415695) (lf 14027415695)) (node (lf 62129722662989) (lf 129753378816036) (lf 62129722662989) (lf 62129722662989)))) (node (node (node (lf 10134560903) (lf 7986798647) (lf 1153040262869221412) (lf 10134560903)) (node (lf 1368103) (lf 10469531676) (lf 1368103) (lf 1368103)) (node (lf 1466539) (lf 8265006121918684200988) (lf 1466539) (lf 1466539)) (node (lf 135804250415315) (lf 8707502788712033533960) (lf 135804250415315) (lf 135804250415315))) (node (node (lf 95118293049483) (lf 3408145) (lf 1153035867104346182) (lf 95118293049483)) (node (lf 59927477723173) (lf 13087801408) (lf 59927477723173) (lf 59927477723173)) (node (lf 13758963909) (lf 6641611585233067819048) (lf 13758963909) (lf 13758963909)) (node (lf 6510338079) (lf 9076770936559321677832) (lf 6510338079) (lf 6510338079))) (node (node (lf 6641530511650192507012) (lf 3440961) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 12282405043) (lf 864785690750451728) (lf 12282405043) (lf 12282405043)) (node (lf 128106595131529) (lf 8264961095818015064110) (lf 128106595131529) (lf 128106595131529)) (node (lf 7449927751) (lf 1153003977911222292) (lf 7449927751) (lf 7449927751))) (node (node (lf 972861642219094152) (lf 3506545) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 135802505322663) (lf 94568200896536) (lf 135802505322663) (lf 135802505322663)) (node (lf 44535388905489) (lf 117661435084876) (lf 44535388905489) (lf 44535388905489)) (node (lf 8855504637150434525356) (lf 107764488110136) (lf 8855504637150434525356) (lf 8855504637150434525356))))) (node (node (node (node (lf 1597573) (lf 1974385) (lf 118760544075846) (lf 1597573)) (node (lf 846763051944411276) (lf 105557411520528) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 35737953542169) (lf 7896107267041817853976) (lf 35737953542169) (lf 35737953542169)) (node (lf 1080987069898653896) (lf 10403037198) (lf 1080987069898653896) (lf 1080987069898653896))) (node (node (lf 79790579942186610048679940) (lf 1693418338057388088) (lf 8560172056890246201400) (lf 79790579942186610048679940)) (node (lf 31338833174537) (lf 783718705078321192) (lf 31338833174537) (lf 31338833174537)) (node (lf 4362592303) (lf 6641602572536254922782) (lf 4362592303) (lf 4362592303)) (node (lf 53332287234073) (lf 135249057988616) (lf 53332287234073) (lf 53332287234073))) (node (node (lf 9961448974183116652550) (lf 3359007) (lf 8707908156658962727000) (lf 9961448974183116652550)) (node (lf 8707709974640019669132) (lf 15033983072) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 118210990497927) (lf 8855337967672552390696) (lf 118210990497927) (lf 118210990497927)) (node (lf 843877) (lf 118756651761676) (lf 843877) (lf 843877))) (node (node (lf 100615985504407) (lf 3457357) (lf 100615985504407) (lf 100615985504407)) (node (lf 99517816152213) (lf 12214255632) (lf 99517816152213) (lf 99517816152213)) (node (lf 1679437) (lf 7527091336166825705524) (lf 1679437) (lf 1679437)) (node (lf 7584161865) (lf 90170020102166) (lf 7584161865) (lf 7584161865)))) (node (node (node (lf 2483134469) (lf 17248952559) (lf 134154915053656) (lf 2483134469)) (node (lf 319523) (lf 810737553325326360) (lf 319523) (lf 319523)) (node (lf 106115288703145) (lf 86871887822876) (lf 106115288703145) (lf 106115288703145)) (node (lf 16443482329) (lf 14496522328) (lf 16443482329) (lf 16443482329))) (node (node (lf 7379454317793297612932) (lf 141303419248833) (lf 1153052358839484472) (lf 7379454317793297612932)) (node (lf 15637749927) (lf 11543273516) (lf 15637749927) (lf 15637749927)) (node (lf 1441187619047702584) (lf 8855247890182446678046) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 761939) (lf 7674674271766769500168) (lf 761939) (lf 761939))) (node (node (lf 10134659219) (lf 3309863) (lf 10134659219) (lf 10134659219)) (node (lf 16040452263) (lf 774704900767711248) (lf 16040452263) (lf 16040452263)) (node (lf 48933703852101) (lf 7379508371979579588652) (lf 48933703852101) (lf 48933703852101)) (node (lf 1990851) (lf 9002947933666353479692) (lf 1990851) (lf 1990851))) (node (node (lf 7896026205551489900678) (lf 3440993) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 9002839869819446395028) (lf 16107044880) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 114912724033677) (lf 7379562420672666271798) (lf 114912724033677) (lf 114912724033677)) (node (lf 1925227) (lf 1153022669743390742) (lf 1925227) (lf 1925227)))) (node (node (node (lf 1105927) (lf 16577880243) (lf 17181868148) (lf 1105927)) (node (lf 99517413531813) (lf 756694358065217564) (lf 99517413531813) (lf 99517413531813)) (node (lf 516139) (lf 7527055294175667142684) (lf 516139) (lf 516139)) (node (lf 65426915254343) (lf 936849887965347896) (lf 65426915254343) (lf 65426915254343))) (node (node (lf 24740957888523) (lf 3178761) (lf 1153040265016705092) (lf 24740957888523)) (node (lf 3154485291) (lf 12080930868) (lf 3154485291) (lf 3154485291)) (node (lf 614467) (lf 8265060166213724373022) (lf 614467) (lf 614467)) (node (lf 120960373571738) (lf 8707754990291166740488) (lf 120960373571738) (lf 120960373571738))) (node (node (lf 10537312403) (lf 3408183) (lf 10537312403) (lf 10537312403)) (node (lf 16174817453) (lf 10603446288) (lf 16174817453) (lf 16174817453)) (node (lf 110514274869385) (lf 112161729380396) (lf 110514274869385) (lf 110514274869385)) (node (lf 15638241445) (lf 130851414065166) (lf 15638241445) (lf 15638241445))) (node (node (lf 10330573028832560971784) (lf 3195245) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 101717107957911) (lf 6641584554839210524696) (lf 101717107957911) (lf 101717107957911)) (node (lf 16040681671) (lf 112163071557696) (lf 16040681671) (lf 16040681671)) (node (lf 13429734148749317144620) (lf 17181212708) (lf 13429734148749317144620) (lf 13429734148749317144620)))) (node (node (node (lf 11208351879) (lf 16577781975) (lf 8560118003799113007142) (lf 11208351879)) (node (lf 88859811120685952419553314) (lf 783715955963707422) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 1548349) (lf 8265060165114212745244) (lf 1548349) (lf 1548349)) (node (lf 135804116164807) (lf 1153002877594271752) (lf 135804116164807) (lf 135804116164807))) (node (node (lf 112710479093893) (lf 3178773) (lf 1153040265150922822) (lf 112710479093893)) (node (lf 11068532865973856059404) (lf 13422362691) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 125907571875973) (lf 95668786282536) (lf 125907571875973) (lf 125907571875973)) (node (lf 53332555800657) (lf 1153049057083326472) (lf 53332555800657) (lf 53332555800657))) (node (node (lf 30238650343447) (lf 3547567) (lf 30238650343447) (lf 30238650343447)) (node (lf 16308953267) (lf 11543085072) (lf 16308953267) (lf 16308953267)) (node (lf 128107668906121) (lf 7527136368864564609070) (lf 128107668906121) (lf 128107668906121)) (node (lf 6912794663) (lf 107762072190996) (lf 6912794663) (lf 6912794663))) (node (node (lf 972878684850651272) (lf 3277173) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 9076653869361651925142) (lf 7895990173451506008088) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 62128917192777) (lf 131955757547606) (lf 62128917192777) (lf 62128917192777)) (node (lf 1957999) (lf 127555697705016) (lf 1957999) (lf 1957999))))) (node (node (node (node (lf 1597575) (lf 62129722695761) (lf 135253218738246) (lf 1597575)) (node (lf 8117414155484147122316) (lf 117660831105040) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 3825639449) (lf 8265105198911463276568) (lf 3825639449) (lf 3825639449)) (node (lf 1761491) (lf 11007123492) (lf 1761491) (lf 1761491))) (node (node (lf 79791760605869320014209030) (lf 17249001711) (lf 9076689898154307928120) (lf 79791760605869320014209030)) (node (lf 57728185999397) (lf 11275624488) (lf 57728185999397) (lf 57728185999397)) (node (lf 4228243487) (lf 7527046288075924013086) (lf 4228243487) (lf 4228243487)) (node (lf 15101272279) (lf 7969732104954111623176) (lf 15101272279) (lf 15101272279))) (node (node (lf 11745222791) (lf 3490079) (lf 1153052360986968152) (lf 11745222791)) (node (lf 61027123585063) (lf 756688302966505488) (lf 61027123585063) (lf 61027123585063)) (node (lf 8486466154191170060422) (lf 112161460944936) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1892581) (lf 134149814779916) (lf 1892581) (lf 1892581))) (node (node (lf 118209782161559) (lf 3244369) (lf 118209782161559) (lf 118209782161559)) (node (lf 103916265447573) (lf 1080969471201902608) (lf 103916265447573) (lf 103916265447573)) (node (lf 59928820162573) (lf 7527136372163099492404) (lf 59928820162573) (lf 59928820162573)) (node (lf 108807456308923179341512744) (lf 108861718052886) (lf 108807456308923179341512744) (lf 108807456308923179341512744)))) (node (node (node (lf 4630814725) (lf 141303419347153) (lf 130857453863016) (lf 4630814725)) (node (lf 1400995) (lf 900803493190197272) (lf 1400995) (lf 1400995)) (node (lf 7084382990303170461848) (lf 7527028272577902870556) (lf 7084382990303170461848) (lf 7084382990303170461848)) (node (lf 16443449493) (lf 15973179502) (lf 16443449493) (lf 16443449493))) (node (node (lf 1006739467) (lf 3195139) (lf 8560181070686570725444) (lf 1006739467)) (node (lf 12416524453) (lf 878301994572759086) (lf 12416524453) (lf 12416524453)) (node (lf 175926223028280) (lf 8264961087021922041886) (lf 175926223028280) (lf 175926223028280)) (node (lf 778323) (lf 9076626821371245559816) (lf 778323) (lf 778323))) (node (node (lf 14161207443) (lf 3375405) (lf 14161207443) (lf 14161207443)) (node (lf 131403384971431) (lf 900805692213133328) (lf 131403384971431) (lf 131403384971431)) (node (lf 48933166948361) (lf 98967589650476) (lf 48933166948361) (lf 48933166948361)) (node (lf 7315726437) (lf 1153051256375050252) (lf 7315726437) (lf 7315726437))) (node (node (lf 31337759301653) (lf 3539297) (lf 31337759301653) (lf 31337759301653)) (node (lf 31339772796967) (lf 7084252369413516525592) (lf 31339772796967) (lf 31339772796967)) (node (lf 130305886822541) (lf 109963377180726) (lf 130305886822541) (lf 130305886822541)) (node (lf 15906726091) (lf 1153035863883120662) (lf 15906726091) (lf 15906726091)))) (node (node (node (lf 4764803079) (lf 7852679221) (lf 8560036937906308562980) (lf 4764803079)) (node (lf 125906229502117) (lf 819744752848519196) (lf 125906229502117) (lf 125906229502117)) (node (lf 94905178124558540946620442) (lf 7084360458003596869660) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 65426780905495) (lf 936857584546742342) (lf 65426780905495) (lf 65426780905495))) (node (node (lf 42332338626565) (lf 3490059) (lf 1153052359644790852) (lf 42332338626565)) (node (lf 11611234443) (lf 13087719478) (lf 11611234443) (lf 11611234443)) (node (lf 1663171) (lf 117658348077086) (lf 1663171) (lf 1663171)) (node (lf 6241755165) (lf 7969930263337716285448) (lf 6241755165) (lf 6241755165))) (node (node (lf 10537345173) (lf 3277113) (lf 10537345173) (lf 10537345173)) (node (lf 131953073684648) (lf 864783491727163408) (lf 131953073684648) (lf 131953073684648)) (node (lf 128107668906183) (lf 6715425586424339398702) (lf 128107668906183) (lf 128107668906183)) (node (lf 16443547845) (lf 1153011674090078222) (lf 16443547845) (lf 16443547845))) (node (node (lf 101715094462601) (lf 3162479) (lf 101715094462601) (lf 101715094462601)) (node (lf 135802505339063) (lf 7527028270378879615000) (lf 135802505339063) (lf 135802505339063)) (node (lf 130855844004038) (lf 131954281152576) (lf 130855844004038) (lf 130855844004038)) (node (lf 132507057873069) (lf 114360350015526) (lf 132507057873069) (lf 132507057873069)))) (node (node (node (lf 13356032135) (lf 7986913385) (lf 1153029267886997542) (lf 13356032135)) (node (lf 100617059377319) (lf 864780749256523806) (lf 100617059377319) (lf 100617059377319)) (node (lf 4094074925) (lf 123155772080156) (lf 4094074925) (lf 4094074925)) (node (lf 972895731106496662) (lf 1153003977105915912) (lf 972895731106496662) (lf 972895731106496662))) (node (node (lf 918820095354028164) (lf 3211543) (lf 1153051260267364422) (lf 918820095354028164)) (node (lf 15906218155) (lf 1080976073842098252) (lf 15906218155) (lf 15906218155)) (node (lf 8412634141899923931268) (lf 8264952085320225423400) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1585320401457348688) (lf 1153052355618258952) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 47830836371475) (lf 3260741) (lf 47830836371475) (lf 47830836371475)) (node (lf 64324987412517) (lf 918829986595848208) (lf 64324987412517) (lf 64324987412517)) (node (lf 8560262138234951729288) (lf 8265042160611307880494) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 15638257831) (lf 129752305074196) (lf 15638257831) (lf 15638257831))) (node (node (lf 1286299) (lf 3449251) (lf 1286299) (lf 1286299)) (node (lf 1515577) (lf 7084360455804573614104) (lf 1515577) (lf 1515577)) (node (lf 12396716465226405969936) (lf 10402988040) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 13503521126143666995246) (lf 135252279214136) (lf 13503521126143666995246) (lf 13503521126143666995246))))) (node (node (node (node (lf 1335443) (lf 1657386792527921232) (lf 129756331606096) (lf 1335443)) (node (lf 10551960982613777399830) (lf 548880) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 3825541145) (lf 131951596797976) (lf 3825541145) (lf 3825541145)) (node (lf 14430134419) (lf 12349038648) (lf 14430134419) (lf 14430134419))) (node (node (lf 110512261111943) (lf 17181884654) (lf 8707800052675719594040) (lf 110512261111943)) (node (lf 10920940896786378440712) (lf 819749701120606252) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 1581247) (lf 7084333437505344225310) (lf 1581247) (lf 1581247)) (node (lf 123709622509721) (lf 6789149491433807593480) (lf 123709622509721) (lf 123709622509721))) (node (node (lf 44531361898509) (lf 3227941) (lf 9003074085033454960744) (lf 44531361898509)) (node (lf 11142328842320922066958) (lf 864774695634010128) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 57729259987013) (lf 8855446054063609479208) (lf 57729259987013) (lf 57729259987013)) (node (lf 1876131) (lf 8707610877302113878028) (lf 1876131) (lf 1876131))) (node (node (lf 100615985488007) (lf 3539287) (lf 100615985488007) (lf 100615985488007)) (node (lf 134702591025301) (lf 1080973869248479248) (lf 134702591025301) (lf 134702591025301)) (node (lf 100344827885064449117683724) (lf 7527172400960118521908) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 128108474212521) (lf 129752439291926) (lf 128108474212521) (lf 128108474212521)))) (node (node (node (lf 13221568645) (lf 17248952553) (lf 130857722298476) (lf 13221568645)) (node (lf 24741763391493) (lf 963877532842246168) (lf 24741763391493) (lf 24741763391493)) (node (lf 864792845495894168) (lf 6641602571436743295004) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 16443285653) (lf 16510050422) (lf 16443285653) (lf 16443285653))) (node (node (lf 13624254603) (lf 3293443) (lf 7969930296323065118788) (lf 13624254603)) (node (lf 128105521160357) (lf 963865983540813870) (lf 128105521160357) (lf 128105521160357)) (node (lf 17248559295) (lf 7896071241543333707806) (lf 17248559295) (lf 17248559295)) (node (lf 1007699) (lf 7969876220142187741192) (lf 1007699) (lf 1007699))) (node (node (lf 29139004497941) (lf 3359023) (lf 29139004497941) (lf 29139004497941)) (node (lf 11745468585) (lf 774706000279355408) (lf 11745468585) (lf 11745468585)) (node (lf 57729796874249) (lf 7527136367765052981292) (lf 57729796874249) (lf 57729796874249)) (node (lf 7315693637) (lf 91268994875406) (lf 7315693637) (lf 7315693637))) (node (node (lf 48932092846103) (lf 3309923) (lf 48932092846103) (lf 48932092846103)) (node (lf 65424633159703) (lf 6420178589958019465240) (lf 65424633159703) (lf 65424633159703)) (node (lf 8707854107422429315212) (lf 117659958689846) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1071986469458493610) (lf 108862657576996) (lf 1071986469458493610) (lf 1071986469458493610)))) (node (node (node (lf 2617434119) (lf 16443547829) (lf 1153022670682914852) (lf 2617434119)) (node (lf 8412526040113757855906) (lf 963859940924637212) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1548443) (lf 98966515908636) (lf 1548443) (lf 1548443)) (node (lf 103367511405016791359471638) (lf 140751985139800) (lf 103367511405016791359471638) (lf 103367511405016791359471638))) (node (node (lf 24740957888517) (lf 3162383) (lf 8560226107782356140102) (lf 24740957888517)) (node (lf 15771984011) (lf 963875879145463872) (lf 15771984011) (lf 15771984011)) (node (lf 11953832472922519257092) (lf 6641602578033813061672) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 1810637) (lf 9076734907762302648328) (lf 1810637) (lf 1810637))) (node (node (lf 99516339626117) (lf 3473723) (lf 99516339626117) (lf 99516339626117)) (node (lf 1466419) (lf 1080956277062172688) (lf 1466419) (lf 1466419)) (node (lf 128107132035269) (lf 8855247898978539700270) (lf 128107132035269) (lf 128107132035269)) (node (lf 1892455) (lf 8707836058382994440206) (lf 1892455) (lf 1892455))) (node (node (lf 119307280490633) (lf 3309935) (lf 119307280490633) (lf 119307280490633)) (node (lf 100617327796375) (lf 6420241640352802766872) (lf 100617327796375) (lf 100617327796375)) (node (lf 130855441318030) (lf 117661166649416) (lf 130855441318030) (lf 130855441318030)) (node (lf 132507057627309) (lf 130853024677926) (lf 132507057627309) (lf 132507057627309)))) (node (node (node (lf 22541129293831) (lf 7986815033) (lf 1153035864956862502) (lf 22541129293831)) (node (lf 8486322024707362447522) (lf 963859941058854942) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 12953559213) (lf 7084306415907579953182) (lf 12953559213) (lf 12953559213)) (node (lf 1777753) (lf 107761266884616) (lf 1777753) (lf 1777753))) (node (node (lf 918828892453707908) (lf 3424537) (lf 8707836094666878156880) (lf 918828892453707908)) (node (lf 12684992677) (lf 1008923975214694486) (lf 12684992677) (lf 12684992677)) (node (lf 12027664485213765386246) (lf 7379517376979811090472) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 141302345474265) (lf 81373255860236) (lf 141302345474265) (lf 141302345474265))) (node (node (lf 47832447049751) (lf 3211591) (lf 47832447049751) (lf 47832447049751)) (node (lf 64325255864341) (lf 864790088797028368) (lf 64325255864341) (lf 64325255864341)) (node (lf 7181279307) (lf 112161863598126) (lf 7181279307) (lf 7181279307)) (node (lf 16577781959) (lf 7674674278363839266836) (lf 16577781959) (lf 16577781959))) (node (node (lf 1286173) (lf 3219847) (lf 1286173) (lf 1286173)) (node (lf 3825655861) (lf 7379517368183718068248) (lf 3825655861) (lf 3825655861)) (node (lf 16174948557) (lf 891797947497889800) (lf 16174948557) (lf 16174948557)) (node (lf 1974511) (lf 118760409858116) (lf 1974511) (lf 1974511)))))))
set_option maxRecDepth 524288 in
private def p42632 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x49ee23884731a6d49e625288a2a4ef06bc7b681c31fd906be0e081c71ee506ae0d78013035549d693a92771f8a0a547f7527785320a6c7de52759d0e39f414b8e78a4e739ac74683811cf149c6119804304b949be24886e723c949b620983fb081a2ff2935c41f08362fda934c5830bb1499e09781668fdb1b6435187068fd31fb438c87e8a4cb1c242b5870a9277279449d52638bba175c061811a927b25bc49e5261859e0c8292fc75b04c949763708210a4b718a43675259817603d292bc84b10c14956425875710c1494e0888020850b128c2538284a4a312841f5524f8e620082926c12f0351428684e90a11022427a10ac1f70429492e06e8c6e939325844e44249845a00bc1748248842b1b8410a52498176046a923c0bb01f149168be846d109e0dc28b7c1f922de1b3a921c14f246d490611a923f8f020a1291ec70724771b142eb52398db21c1a4a8c9f712a148de37084b88453129c114523583ee0852919c0bb01ed48c60fe81f701ed48be11b82d70041485602b921492fb0eec13948b5919e22d44be8500a45b1864429522b802a1cca914c76f0a031334280522783ba1102912c4cd00c6140a4f7c9dd13dd488e1b3846ca443249c467521f8c361b3a90ec06523dd247648e921b93fe234290cc9271385485e31086cea42b13342808093242725f44fe88cea4231ccc42686cea41f1bac458520d8ac61e8a905c7710f494826116918d0499481e35188b0a40b123c258520388ea12ca4fac88d118b23144fa44e189961382780c02f006e3c0227ec4cd09f948064fe897ca3ff08b412451fd80ce02aa8fdc6230d9d47e61cf8642a3ef132c39d853109c147d62c185baa3e70bdc23651f186f61cf4019824aa3df0b54060811a81ff12ac45240fb81f6002407f51578946455a8f2d1e50de947b636f84e70b7547ae43988a2a3d307cc24a816f043d479e37b91e5896a1ac64d989b512d5168e0fc82268b3f167c35885a2a3c722b48f0c49f1149477e37481f302e208748e7c65d2397267448942bd8b12201445284630f7d02ce119803d0eb20e7415e8262816302cc00380b09173234445bc005117222da2d3c0bf0b4e03e247fc9f711fd472625488a69fab08d41ec82b3050501fe029805500ae0144027807f1e8a3e5c7ea832d046a475c80891c90f02405c43f8fe905560f6413e51c9a3ae404411a91cf050a3fa41f4887f202d020639e824880ff048c029805100fe3e642e58f3880ff048c02a8051009e01fc7a38fd7065a1e0c8eb919d239e40741f48feb10fe409203fc07f00fa020402a8051009e47243c18925239e472c2e591d723be3d2a8e5c783239e249419691cb23bf3d244438f40a39f08d48ef492589aa24928e5c2350f060cb47a58553055e472c8e751df85560f6414151cba3960a0a8eec6170cf1476e3348516a3b3189c31c86cea3af08d43bb82af050147561ee8874a3a70dbc23651d18dbe16f28e7c4d50aa61dd428b51cd86ce0fb28e5c19717a9255e4ee8956a393172c79f51c789a608cc0258020a38b185c36751c38dbe1b3a478c9ff11e1275e4fe89d68ce3170c33886cea3831d6c02584f692f326a44bc5155908245528dfc9ff123946f64258874a3770fe45e749258cd6154428b48c391862492062c1fd018946e6195832508d946ae36d85830bfa16ea465c9190dee232c4db490fa356243a8dbc2850efa1e0445351b58f020a0a8d9c235050946c609a81a6a35f04bc0d3513d8dba44f28d6c487042546ae50189aaa35305840a78020a34f052c0ad8020a34b1ca443042138dc2084a8d1c6df0c8546862e685d5201908a60fc81190451463e0fb918ea33f2034452519d846a1e0c142519b8db6181c2dd48db93e2236a8cccde9115237aa479c9dd11e527464f889d0a32f27fc4b951958f060a0a8c9c9d113e225d24ccca031331464648289ac9273280449c499d918a26728c7c6e3090208528c6c9791352248a4d0c97313fe268289fc6e3227d462e4b989ff138946263da87e4a30f1dcc3d151858e96218439187a28f5b1eb444088831fd91eb67f7888520511eae3d587170f59278e7fa902f110e40e2463c8c713c5460e22283c4a303119c19e517f81de08528bec237047211b28bdc5870d9d45e63c8881ca2ef0a347e65175891a456a8b9c8c711d2049a8b8c965120b280448248eb92d6049c464c8c911d545be09b8226929328044a4516d89ae1364367516b81e20954187516980763a128b3c36722c5459623a8c6ca2c70b54241846ca2c304ec0e5515f890a055425c48cd919a266432e4d65891e12346b2515d864211541e2515b86c20f128acc15d03dd455e0fc818f044d4556162835aa2a7246c493c9fd124d25b6465896c937322d44dc8714a2a3026c0c981ec928b27944a2493f940624fa8a7c12f004145360fc8228a297185c322514984a20b2a8a3c1f3092212d4110914592c6450e501890e922f26d448b51418e2a270c4fe89b8a27f07dc079913d890e085289dc48f121711d40f884b501b225ac10388c9121544e60f880d9040e44de0939135920a2804473421383ee055c10951338e521c840fc82270322063c43a44b983ee084a25bc4b9088612da898c1f10daa11d4102512f83e61b9c248821ea25b029c0f746fb8b0a16e237cc6fb0d5a1be2895c403091a12da894c5890bad) (q (ReplayFast.packedGroup 6 0x91e1168246849b08b41264245845a0912125c22d0495081e0f88206841307c4104420183e20802101c1f10405137626584dc89bf132c26f44e5899613924d1c3f922e9087e0f9821e843b07cc10e4275845e09d2136c22f04d9140e266850284e308bc138426f845e09ba282c4cd0a0925be29a935c92ab25bc4aa491992de2462486c96f121924064b7890091db25bc47640b9936a02e24b0c9b5136523064b088c091ab258446a48bf935222fa4c2c9a9130923ee4d488fa91c726a447148dd935223724c7c9e5131d26264f28988926b279449a48e993ca23a24a5c9f712952126500884892b728044ad48bd940222f24c6ca0113191ece50187b292bb280c4ae494d940625324cbc9f1132d22ce4fe88b2909327ac42447b393961eca38ac9c10e29257e4df87148d83269c360495d93461b024adc9a50d81115e4ae845691af257c22b48bd92b6115a05cc8d70171001645e8004917722ec00248b39166001245fc8bf000923064608004a4bb07dc92e52eb80ba4baa9b8c6dd0e0d4dbe34b92388767078c1d952c580c64b121f9c4d507e50a1611a8284a4bf08cc92f42498e820922914c06324513c060198f00a3e30a5c8f8492580ea249289ec1f7227904e60fd813885c308dc1704281846a0a0213fc23504fd083e0fb820e842307dc108421783ee085a132c23304c9098e119826284bf08cc12f42618466098213ec23504f9145e26a851686e308e41b8425d84660972112c1f90449088e0fc822289ef134c27b51b580e646d2994c77f26513f560398fd4a5d308dc97451d780de475a8f5c4a523d5467603b919ca383134c8e0536d8b5e13da9b5c43d08fa10fa9b4c6170ce94d9e0c38020a32b0ac48ca536580d208d4156832d05014d8e36285daa6c300fc26a875709ee18e43139324a6bf0b0c05453358a6a4cd29aec03526694d6e2ac84d50cd20fca9acc7b50fc54bbe3a992eea6af0d6c8b1835ca2cf12848b3493192c224c2980c29126010f361e6846ca6ab046c1a9924906b603049a9c839061d4d462c185bca43348643cb51b5846a0fa48da52a5a54a1e5a9a7c8b712fd4d36364867c87b708d41ed878104fd4d2e2c185d6850708d41418281079a46e29a4c2ab23294d1e8b884aea66f133499b525b8c76496a9a2c22f063209c2271c4cb09c509ce1178272a60308bc3b29300a5d31ee4974534385560f6421f5341865e48fa45ac76311694cfe08e8092a47f01cc11a83e9247d4cf63b18500a32b08d48ca533b804e070c04a53398226008299bc6510a054cd6265873b09c546561ec9194a66702fc36753318f6e1b3a4e4c8d513921e5a997c80d23914cb690d8094a65704b40dc8184a6430774990529180ea4a42312c6250d9d4ca626a80750ce6145a4eec05f13b94c9e16389fe93c308bc3b483190f6209cc4f087f893ff20b43d349cf93fe273a992c5830d9d237e4fe88de937b1c544de87f513b727c44ed532383be4c8601d80ae93c324c44b089e0a63f02d4087531d91521c2a4acca0312b2115a2e0c6df0b814b463ba92d0a6370ca42365307a60e4baa98cd31301214c5e3a487b510421f9a98ac70f0a014c4e46a8961130e13fe26684fea6230ee4962530f83be4c3601d80aaa57b018c95e92c4a61708d48ca464b83a202ba323c6470d86192a97dc06325f54af695e8930a6131404983c10f11c2260296bc74b0ee61e924b9c97313fe018c96b53058eee0ad496cc56725b14c0e01a812d09c606144b888f593fa23d2388c7110e1e4c061dc8272a5ff1b2433a52ef89a6011497752fd872e0e2c23652fb8ed64aac4be52bf80ae4afc04a52f98b06176a4bec22f12f90f5e1e883d725614bde427846ca5eb1d342b952f38e9a1e92113c22724914bc60968184a5231dd426a85572521475e19691d6a5574aac4c252ef8b6e13da976c5b50b521b3a968c74d25a1476e26a87730aae476a975c7670a014ba619382f701820b82973c19703d94b9615792e3906a1e921f3c3e107ce11b2970c54d0f4d4b7e1ea846c937727fc4dd8714a5bb08d414152db8eea153496cc74d0f514b5e4bf9228a5ab4afc04852d3845e01544bec76d12f902663da87e6812f025c0008098a5a315343d152cb89964b2a967c2dd08d9486e90d8972a59b00ac95052cb8056138a964c22f0eda0efc13952c78eee0abc41f87a4a58b08bc3b782729fab1ddc7ea52c3899a08bc3b782730a064b061da864d10e94afe46a92bd92c2261c914476b899a1dac3278502a5770cbc8eb52b983c64ade16180b0a56b12ac2d152b38c2e19f2958c30505ea11b2957d19712fd4ab643a877923c54aae4d4892ea5530c242db80f8a54f24c43d8881112c227843fb52a5a402270a951c30504164962950c4cb0e86138a94fc69b23b94a7642587570e654a261df9288a5370254469c9a911a54a660ec8067015d0fce3bf806b0a2d0fc61f8846107e54a5e01c9246a52b1d2c3d451f1845a47c2944c22f25114a4e49588e193e22382948c66b0a2d4a3e0058007034d4a3600381a8a51708bc147827124420252944c76500be09ca4eec22f025a06dc1dc8273030a24b447cc9dd11f10ece164856f01610ebe1d9845b075d4a1e2838674a32b01dc8ca528582ae1b8432252838c0a1c2a303c6070fd94a063ff889ea33f12a48cf527f8abe1d343d1527d9b3a) (ReplayFast.packedGroup 6 0x1ae42d054db82c612e2a6cc6dd2765535e17288bca9ab05cc1e254d386c22562a65d4cb0b39534635294cf8db21c22a66c6970e11532e4c78908a9931d6412f54c780924dd2a62c75110c2530e39487e2a983011c12e54bf8e9e097aa5ec6dd246952ee24c842b099152e64748914a96f0154295876f012a484c28154b58e9e00f41305393a5c2156c0cb80aea5c3156c9c9491d8e9a4b8204bc1c12862247404b514f80da453aa59c76f04e104c60988370a9631eec236433b80de0ceaa57c73d0052234446791bf124e0204125931508ee0b3ca5554ad812a01fc04b54ab8eca015498a827306c2124c46bc321128a235aa54c82b0f4d529e01581c7265b4cb495054a58e9e1e9299ac0272676486c99a54a38056512294ec06f253952863a793e0884306ec1dc8420a93f256449b82eea92701142da84f69407009ca494713808609820c0c8cf11ea249c468822f285e0ee4096871304da280c0c0549d86f609129c3c55d270d526e28c84e2a93324bc28c88d30125525e48e824aa8e7011ca3954958e8e4cdaa49c53709c552463ad804b281d523e0238759074e098a3ddc7bb05c152360158094a67f0094028933ea9170adc1ce8262a91300943b08123139320544e48092a90f170ca42c6650d9d5056a0a824aa8ff131ca3f548386324c52a40c54913c951fe155835ca8fb18b431085c70d9d4a963b092a4a8f71d342af89e4a8f3012ca0849e5808a2792a08c2a9282151de3a69442a8eb17443675473857e1d3c1cd8262a8db0df4a3654718e961e8aa37c74709c148863b48025023a4882a36c74504954e263a39388a8d31d9ca34546b9082157c3d35469804a048c90a546790821eaaa32c5850f7d518e1b383eea8c314643d5545f825e168aa2ec76904e1516e9e188cea8b31d342b187a8a8af01dc14154558ed2015409092218632024c9108270a893512404a545390820d72a28c5690f55513e3ba944d8aae1ea2a25c0b70632043aa24d38311a1511ea2282830e2e098c130838905e646e423683d304f9511617f839504b9510e2a684f6a8831e0c140543f85e611b2a1ec33109764552a1dc025023a50e602892eb24260242a1bc069015d50d60ec91fca86713848c58796a86300d41bd824aa53315bc01e82c1253150be02f83b904e550b63ac8262a8571c5c13054298e9e156c3ba87a8a84f062c09c5425858200f40349410a8471d3c13054218dbe4d42a0fc0370e8e138c1bd941d92f6230c125541b806e1d1c9c15419a786246a9e2d3c50f2d505e30d8138a74f1dc49d35415924223cc0a254138e8e47fc8c684e2a8231ddc3a7940fa5ba0a04131916704c1503642087a6a81700fc2b080aca8131d6c130540786020982a02c06703ae02a29a7c4cd269e0bf2a01d38312fd500601e825ca7ff23044c38504a7fb46fc1ff824aa7f701a415680a8a7f346fc12553f780d6156c05653f5807e159c05653f382aa121437184b8a70f16bc3075337806e138a98ac765052609c21bac8d1119e46fc493824b23fe09c4139847706ea0b3c24988bd129e0f128d9c05505264cea25ec8b1097a229a26fc03509bd0cee19d877d23654a7619d929c932b00840cc811a8c634e1c9bc46258c6218920c0c12d036e060217ec061266d02f617e87b9017917de01885950bed264e37a895b135917de2fb89951326465c9009314a7e30d9c1d453ef8f020a029f6c2dd0e654fae36485daa55f4abc97553e98e421f8a261c399098611029f3c7bb017b02f41704c198d221a0c60c53e5893a4532410c7710e9220843d253e38dc64eca8fbc59323ed4e6e9cd85f6a7c320b490553df86220d5a9eec4a508d94f6e263882f06b54f66263835ca7af259c25b53d5925e09d29e9c90522614f461e781aca603017c98053cf807202a29e6c10303014f2e36c8642a793225c2ee53c78d221a0c59252a58a02205495253c593864f0e9009228a783160c8f653bf82a204e29bcc03126f14ef68c584dc917722ec08753bb807e4ee63a684f6a76f0d9c1d553b580d20ab405653b3890212e29d8c49d04454ebe01a92a0a75b128c11153ab8bb6160c9d4c0bf01ed4e9e41487a2a74b0ad403480ac91c31b8c10848bb91c222ea9d1d2af0a054e86321939f8d9216ea9cec2ad00d24b0a9cdc99712e94e6627b87570c894e5e3a99350a72b20fc3d5539380d644e29c8c7710bb94e3e4df85dca71b22fc497538ba32e137a9c4c59509c14c5698a84e0a70f462c9bf5385a6fe1cec01a89c52707465c2714c0f8d061a4460753818b16176a9bfc73b0f2d4df63bd8516a5574aac962537ba36a3eea9bcc59523ed4dde2ca84dea6074c0c91453758ea613da9b9cfc3110e3f129b6c12f22fd4d8636485d8a6bf162c010535d8dba0842993c10f252609c2988c58b0bb14c0e4c3893104e14b9641487aaa5870cbc94ec77d05014a2e01a84e2a41b1b6438551b7895645328bfc1a9035a128c8a651758f06145a89cc7750a2d280e08588b69403018c96149fd83724c0a4fbc54f26c10a0e155828293c3016c4f049f180aa4a2a4f5c47b2271278e11a91b68f5b1eb44f149e589a64db24e5c03926bd2706032935e937f1dc4993471180be1c424dac74925c926ce269929c9353018c9884081845a02024d3c74d241908160f88204843707cc10d422183e608824d2c6e322fd))) (q (ReplayFast.packedGroup 6 0x8848a189ab2a66318c36a86f6aa6712ac24f8cbb091612a46b68b9102121b9c110891511d2049c063914313561164a9986f6ac4b232c11056238bfe4d42b10c0db040d4e8e24f8cbb091612a46b68b91021237243738221122a23a49d1961f893e2e4425485e10bea17ac6e58dc50ffe55ec2c19449a49201c42eb53a3818e127c0938b90889b1b4c37b43b788aa123425783b706350c3601e82b92a750996021830d04c90f26015873b28921d8c015873b0d164e8c27143c7879211341e34285850a168ab0ec38102894c5602a9314ac371554af35619a5c2156cb0b93baa8871d342a6944300ee44e4b0bc6df0b0647126eec6930d221a2c6ee56159c1204747074e518a5a14e472856039c6a07dc0fe83092c05584e1c0824aac23018c952560fa32e582ab06c2b707594e0e01b9382a433486413855d58bf649a2950c06d036146363a3918c9caf1d1c01b92a09ca7575472b851f1ca54c0e0319302a31b00dc8c652a1a5420e04a0e42a9855257ea915c01724554636270918d23fd570e2af95c2a53750c40e0929b12454c0e3b79302812f1d1c04b54318e8e50c2b05c73b09c15826439867cac0f1524ae155fb808657eab02ce1705163862b01c0450b6e03f2b00c0472a7557fe03a8674a7b3011c3234e5980de57fa6fdc83927b137e66fd8df91c05392e43983f49c93387414d8e309bf737ec726828b1c9537ee14982991c9137e66fd828d1bf1395672c85211ca9573614b829b1bf1396eae68e5aabb320d43bb95d8abff07f40fc832d023557f60e880a8abf71d541868260936b1ddc4da52d98ee64b62ae6d5cd1cb157deafb8e16abaf07ec0fe95d6abf307ec0fe872b0e5a0082afbce19051a38c2a9dc3032a7557d690d933aa9171d64a4555f392e20c44af954158e8a0e04a0a55f3924e09c23d3c74f10820aec3d355f194a6036454d55efa2a647faaf6c0450b5e48c2af5c5210a0157a642082c528a1579e01c80acabcb07ec0fe823500ee0082af1c6cd03fa07e408d83350bad578636681f70d8e07f407d80f5008a16e261bc28b01252d4661b8b50abbf1da440a8531051a18c2993c3190ed24c9a61bcce101b230daaeec1fd03f2019408d54418e6e0a4c3cb4e1190723912705d1450965381e03b94409c0314fc39e8299291137d649d89689be737d46f9811d023e38026f9cdf30242382a6facdf51c0e048c70854698a4e51a2aedcdfd1c0557663a487a6a96f06f432894b6abaf1c7438f8020abab14942988e50aba713542eb55d18ec24e12ae7c1fb03fa134c01f8020ab9b146c72a4b3797362cdc0718b6896a32cb45ad80e316a1572e1cd8648ab931ddc3d255c78eee571a8d2d1a50fc9571e15987a4ab8b07f40fc811a8fcf1d243f387210f4537fe15487a49bfb37fc28f8dfca613234404740998ea602622d6c05d261102662d680988a07015c28155c38ea6570a927c1fb03fa1cbc92755c38b5a13daadfc057052a56faae0c28f2b7f071c04a55bd925e261428255b9ab720922addc03f0076190aadcc92311a652b2adbc6e72b014bc632683b500a606d497855b58eee0a02ad9c66907dd56c626a85deab5f124425955ad82e20872a48c78300ee5242ad5c0e3040d1f6e3ea87db0e6556a63a987510c81569e25995a592a2259aad1c6d529c156860cd81a10041567e30b86990c855676043812aa2831f2c3e29140ab37128c0d185a2ab33128c0c78222ab2f064411255958322168aac9c4a3033e088aac8c6d52af1563e36a957923221bd2ac6c6d52af2562e8c886f6ab131be4093958791da26daac2c08b025514363cc850d0ae1560e3648678ab030884178c90f0de90bb6178844705d955fe34d9566aafb04042ef534da69a177aabdc5ff25f155e623d80d9040d55de2c185be904b430476c852121bd02664128098aaeb146c2998eaca28345043cb5573a90a1762ab8c4732a49416674d906905264162ab7c0c72adb055c92e553d890a54f2ab5c0710a2d55a645488012ac1550643995409b1b10442028d8caacf055c3215565832a07b2ab1c4a510e9558625488a4aabf1b748af555d85560cf2aadc8a92505556624f88ad2a95555e3c0827eaaab187c09c5553847a10543c884c720b9554601d80acaa9f17f4383554d8902084aaa5c47d08621322aa4c06f04f9551e16787c901c60bbaaa2c2690639550e994917507d955060cb83eeaa7f162c062553d82aa083aa9dc75504c1527e167949eaa73213c098553788fa1322a9ac8ad0e1554ce3689234928f1d5412f4917922e251aa98c269063554be36e9282aa5b182c36d931caa571b64a66438588aa0e12a94c863114d549e3e09525859e0bbaa91c5830b71548643483c4aa3f09ec928551d917e257aa8dc86d10e254663ee87d70e65545e2069204aa2b27cc44749f992c227e2a89c7ff1149544612783a8aa1f0d9c1d6550d929a21a44d1550b8f22223aa84c6dd227a12e402080e7028e0082a83c951122554163ab84f6aa0709fc8ce88090bb954063be827ea9ff1b7425c54fd8c0a1c1aa7dc96d13f553e63c8881ea9ef05541d654f5849e0eaaa79c6170ced53c62888732a9df09a41e154ed8d3e1c22a75c69f0e0d53a60ae83aca9cf11fc10954e58d3e144c0ca867aa9871c6ca6148af8dba22bc94154e38d061be2a70c13f0409537e30b8640a9bb) (q (ReplayFast.packedGroup 6 0x5b263b08630ad8f1b8c10b567f90e259fab62c8c912d55b0e36f85b8ad831b242eb484d8efe21d2337d1c90d9e1dfc426866f10e9578616d833c8b7b1b1c36695e10b795afe254887110da4fb2b5ed01d1f820a347eb56bb9e7e3cf41468f4aad7301142bd56b389725acc91a53eda2fa4fb423656b786be119c1e1826706795ad602194229acf123c6b356b3808203e2b58d23509720104923551ba2e212da4dec7ff094a546c453478d9fbe3f6c7f18fdd0f621d843c6886513795abe7ed8fe310ee3f82b56c2691e7d5aae0ae843ead5325b425b4d67891a359ab53c36b08d95a96275885f0eb95a8e38d871710e95a86b0983b0923f274448f569f88da45f416c8732aba7135cae9569d80e6278ab4dce0b23d1275e4eb87f4a87f120c1c4943ead3300640d6569780ca0892b4ac06904f95a4e8cf835aad23115418e568f8bf65982b46c4e70b715a2e06082e0ad13139c3538646ad0f0e2423656858956229ab41c163042d202e4058732ad030e24187567f90da1ccab3ec6092cf71b7cb3056478dc2591aa32c2d928c959e606391f4acef0f742d156758496454c13955678d4e559ab39c6e9044159c63ff88a6acdf1244110566d8bf647b2b35c5fb26a159a6080914caccf04240b7821aaccb128c236552182d25482a03c043280d598e304966189ce548aa6dc48529b5597e0bf965d8dd2087ab2dc6c90b715966241816301e6085ab2bc79120795956a048261007a15eab28c4e70c8d587620c84b6ac27119c1875611861e0b541ad47fd864224fc4b147fb8ff61ff439955eb81ba5672a44c5070cf5060602f8180a88f14fca4445f78a3617da152c2a5288d5796b2796508793147c1e455c180665872adfc56d274956e62929610a64f016c99354418eca5102ad6c0552b8155fe29595beaa8300bcadc53358a6a4cd2210c28f0841515e3c19456a60f017498352a58a4a4a92318c5310c61488602d9220a72f160c9cb5443abca510a72dc7452c25394e7298e5aa9ef015caf554f5894a5502a70c6172afd394637495ac9bfb39446fe54ad890a53daa4ec47929c1520e01294aca8d7120ca7a51b38a8246caa09c03329394f463a6946aa7130154a4152a9805e4e22607c0372825225609a93d09127011495448498d1a303a3d9c8950f6507d64498848817307d405c565388f656aaa66c6db2999586e035961aa8df00dca3755d9855e5762a59c063296524763ba891ca59b14dc96654db8dc2536aa22c2b728894a8e02092a2934b07dc4d242658eaa0992af2c4d52bc950260259408a96b0b04a5a53bb8ace4eea8bac07722e9497e025925eaca303fc9d191570ef221d2b27c49d2b29593636985e90ded0e161c282eaab571b5cad5564b8dae12cc8b895aaac931b5423c86910dea4644ad15647897248d405d91a8ac8b058410b564384ee4942b20c5830bfa176ab1fc6db0c161c12b1ec473095d45063e49140ac431b5cb10563b894e046411156398bae1b3cb1bc77f0cde145a9cbd3970b7554262439508ac6b22c48cf563382de44bab18c8b101fd58be37286d50de958b620e84b6a75b068c9d6562b8db617f438251cfa39e087ab14c401096d587e11094b9025153f62428212a9cb1ba40b8821ea307450c4b1891312a2100c8c184aea9bb040411053a38956228a631c18f09460faa56cc7ff01fd198e24f93a31b9212a46b684ab19762e44084848b15b2318c6e386e90442245447494e50cc61c2c2f081268cc75394255849f1976122c2548d6d172204246318dc70dd2088448a88e915b2198c9d18dc91152226ca6e54e5893e2e4456c86632746372422c80c7299a587c6e254cd8b0617f42de4c6395b2198c24f93a31b9212a46b684ab19762e4408484a51b5e122c22c94cd1152226c44c94e529ba031ca7e8703246a4d4463154fd9722031c38392350bfa318e63180db1b8953964729143043605a40b78c050d3e4772a6ecd6d19762e4408494dd024e37142f08583289216f2a66cad9093e4e8ca668dc8a9bb2e446e58adb8bda049a56cc49f27461b646e44663893e4e8c6e486d9093e4e8c6e4962b2c52301434f94fd093e4e8c6e4962b2c52301434f962d0cc637143e084a91ada12ac65d8b9102122b6c56c848b08b2537463187090fd22264a729508a9bb1b5c06d812711ca239c8a1898d29ba0882b14d62d093e198c6e284a91ada12ac65d8b91021212946d7848b08b205bc10d891511d258a2b16d62b093e198c6e293a31b922e442f085ed1b9622a434b8704ac57127c3318dc5274637245c8962b2c5a17b498e8dcaac5b127c3318dc5095632ec24584a91ada2e440848dc70dd2088448a88e908b258a2920c06f248158ae255849f1976122c2548d6d172204246e386e90442245447484590bc258a609380c72c3f036c91a8c628cc7127c9d18dc9095235b42558cbb172204242c186db0bfa198c8fa944911361c2aa24d4490bb554ce03892488cc711943678611093e12946d784ab1976122c8e286211b8e1c14374817f113608842eb891310d213e44ce8662a747127c5c884ab08b21bacb0f9533274617ac6e296278dc648d2b0fc4ab093e32ec24584a91ada2e4408486e7044224444828c632b2234f424f8b91095654cc2f085f50bd6587c6e58dc50b061f7c8e855338956127c65d848b095235b45c881090dce) (ReplayFast.packedGroup 6 0x1f143e5823b07520ec421988551a42222c11f8789051a0f0c1b183652a395ba610d812702d205fc2f085e71bda378c35085072d835b0433b52db8b1220143df4085810a4b6ab72c0ff0956453470dc5cd204d021604287d2937737d4ab848678a0e15ca042cd671b82361c202808515b2336c4338d5308e60b3cb1e829d12c5219e6b38dc1080a361c56c8cdb0212386c2198155090a219c4dd4e1b9b0e2734690975f12c612bc22384450636250c4a896fb078526ee6e084050752093c4e68f592a9241ca433c4612a2502166c38dc1080a359c24281f7096e258c4a680851aa611cc167829d19b61ffc1de84ab229a229c236811122660b821dec35f08c256542d195211bd90a768a18109077a1aec11042419c3e386c45e40859b8210146c384b712d224d44b1893f22862c34584880f1ace5ba4b728433139a3484b8e8cdb0212086c18d83232e2205d40bd82d305a2219c43287f513b222dc4dd808504820a72b8ec1f709564ac4a9e56e59b0e37040aa8485075208ec12789cd1a420a7403d808b1bc65b9466d81092e36086c6f681692e395b96b729758add325346c3835f08c21ffc453886329de0d3469047d38fa658d4b745779adfa5882bb5c6e9228d5ba63e996e9084e0d9c63b8d8711621294a7a8475091e37b4722976d096a120c4b1846d228624fc166976aaeef09441d4577584a20ebabb7c0a122915da611d83aaadd31f4cb1a96e8aec7218c99756e589565404b729684add31f4c96dd2db08660d6a96dc8b125b55b8e06d9136a5b75ba46e0519985a61fc419049d386d236123e9c7d3084e5b8a3e9c7d313a60d0c8cf880107ee203c63b84b708ea37046a9896312ca123406c964b228624148cc9769040d274e3e983f70366359c96d976312c6259448289391ace274c6e052db8fa610cc96d83f72edd5dce4eb891aaee3118c187576f9ace370463b8d871a422b6423a8cdb095e04244b1975fae225bee4319280a5b70fdc25b896312ca24143c6cc7708ea588449f8d67101e46646e08b09161a361c69087df2ebe273466d81092e220c8c43187ef0bfe160ca8194490bae1e3496d85c0adc71f4c1b38c772dc611d4a7a88011bda5bec66d84910dd212d44b18965228624141109621020255ec6f456e398ee11d41b396e32edb361c6a994f5091e0b3c6f684b512c6450c49f976bae36336c0c78c63044a099c080831aadc731dc23a83671b0e53d42478ded096a258c8a1971b19b61ffcb7147d39b821f4c8cf848d0fa6203c63b8475080a12cc4b1896522862414b108343100246646a995792ed31ab4ba28cdb2eb75d6c110576782b20ea2bb2c94d18ee361c66d8475062a04241de5763895e58f423a8c44aec3361c66d89cd02125c623e9cdc11ace06cc20287d3096e258c4b289051272274aaa2c4752c41274e49f880f06e631dc0f884752c42361c6a982cf2276036417586b304020bbc3a0895900660d8c0a288f313a624843e6824b0f6255123e9c4050fa63fe24e6cd2104d2361a3e9cc7708ea101425b8965120a5884171880f107220bc41f8ff11fe63fbc3d887d30ec2275c4e6575f89561ffc6908c771b0e229cb1088631bd25d6cb88575d8fde218cb42575b820255ea6bbc7ff289133266bb810919915d6673d884306023f5c0918f04aeaf019403681e6aeab076c2d157538a0e1772ba8c5dd26160cf2ba7c8010bfe5c02ba2c8032e895d3636186c90b7d5ce60ae83692e715d2e175974984760ebaba3c41b096d5d1608c957aae8708e4b6556cf901a5b3aba0c2d908d90ef60f99143127e0ef44ac573fad8a04a29b3c18d26cd5cf603280ac9b0b494c8a64cd999b23612b63c0f32d8d5cee2559668ae47120c23683a904aa48bab71c48306ce5a1443897232dc545ce8b98914ae73061ca0b5737844a494e08a9252ae6b05a494f573382fe1ba4b98c4af228a087ab88c94d127e09a42009710ae5f07bc0f48067015927de4fb8642ae5b1a6c30b9284ae57022c3ca82a0ae5317fc2c180c723a158e6abd8583022a58e218ac455062a0f0ab93c49704414ce608b9338ae4b07ec1b49162ae47093cb8943cb863611541e5572184aa05641d75717880e5c5ab8fc36703ee12140aa94ad07521d64b5f91c8ae3b1a840f5571b8212125cb3956e398c6063cb718280aa075524a8157199e8255247e8571784d23f42b8ac93b12115c4e0ae83a8ae2353bc22a831aae1f49240039246ae1b1b848b6570b89061f7412b830eae13120c252836703ee055423683a905f2083ab83c07305015c16a2491ecae0707f436685d70bb6142c08d414d829a057c010570183ee160c371866f0bad5bfe8a2821a980310742028c00adfb45c425a56fb831e58eab7cc6df2d195bde8a284b4adeb124420e8e0b29c95bce27385c0ade30ebca048646addf451411056ed883610745ec4ca3891e124465156eb82ba0ebab74c4051ff15b9e42f873297e310745f84cd982123362b72d23f13c65b8e0378224adc3278c037914cadbf129445356dd82e6072ab6dc6e32cd55b66166846c982f305c0bf8bc6adaf119c22e83aaab63135cad84dbd8b4645bc0d64cb7980236f40b88cb690a70dac42956d587560eb40238260ada7231c4b456d1820204a2b67c4a92d0a0b5408c963b067e46d419e56cd8b121efab65c36900410ef618d83bd0435)))) (q (q (ReplayFast.packedGroup 6 0x1772becd6e108fa361c24f84c91156336cbf28c77059e125c08480d91be259848a1893f0f9e086c18d816904ce5eba5f8c497127e2fc4190576f893e544ab70c47d07165f64bf181f9093a593c1a88d872fca0b3c8be91572dc2168c8a6818702022c3c63b8df11d4a3704b308493127e0c843f79685109621d492997952edd5f8ebf197e519b60e2c6c382cf0212125c63b8df11d4a11ecb309143053a5c6c6e08ded2fcf0d9ca7a566188f623944818937024e55e4b1095250bc217cc3688de90f8259846f157e58716354a477c8ef028922e645c8094afc70d44bec57e1ae2a0baabecc38b06ae11f424f97d8afbf5a2c2364ea59aa6036463b4e939d3e3a4c14b8ea4afbb5dec7f79719052639f2bedc47d2fb322ac26457d79156544abead77b1cfa3f441498feeaf2b1dc4bca57d3931a23a42d081270afa55f24fac9f512cd5f463079026a39f1ba48e757cf85163c12be6d249000e48cab76c0392dd95f2e98585de831b063411257c98a0e19dabe3d5b91fd15f161468fd0aa3f064ca8f57c3914a228c402967e8407036c10157c18a121772bdfd5192f7b5b3439957bb8b065e4abdcc2691fc95ab608496acaf6f203419e57b59fca0eec7fc57b38a3e3b22bd8c5d50cf55ebe1b383eaaf5b022434981ccaf57185c32157a980ce5a5abd3c1b91cdd5e962d1806d22995e8e241815f01da083abd0c0a9279e00ec107579f83f2089c111579da4a6088abcdc6c50bbd5e662c185deaf2f482c3d297958ee6229abc9c5070bad5e4601c80aaa307460c754578f9fb620fc7f2578d80ca046c00489c085031e040378280af174a7411257898f4a482c3b988a0af0f019405697858012046aa94c7ef2a515e0e3c7881caf03101c0b78f931cfa5dfe947806701515df6bbe8295051e3eeabbece7b051239e2bbdd77b05220a3c743577b9fb60a6c73d463d8e6618f48b65773a05640b44089028aedb1dccbb2c8750e361e92bb0c5f302515c8e929836908d95bee1b3818f2df6318a9afd2530446176c0c6935e8207168c081914cae130a5c7dd56fb87de1e04140806f04455b5e241825502be0ea28b4c06f00e63ce25f8c7ef114924ce03381ac87170e2c6ea9169086210bc2118d21183a021c6e083f7098e0d041a784bb1b0e1e346f884930f220a7c4999143127e25345f887cea58f127c2645169a2d2336c1c58dd50682361c1a78df102125d8424c83672df6348424187912e125c8c1f583ef10e20a040378e0f1e9611b496382f30e965b5ab91c367161e120cbb2841f183a06240c9972303fa046c7075723890611b4b918159245d5d9670e97651e815c261c58dd52ec21264b84576588da01b48f75761a2d23704b7d8d21071637541a084092ec15d7ea80955711415d6600581acae3b01a49f75169ae3a0e2c6ea96fb2b3637b41b3849d03f234845878b0b090611b48ab85a3229a0bccb6b8c1d0332494c1d48637010e1a2c8b4571d87165becb8e571f80d24b72b8ecdd51a420d043c68dc10fa610247e8570989061322b7dc38b06963752b76c01101ed05ae0b4816b044604048cc83210e2a0b44460438b895a0e2ab74c7c1103d59663719658ad0705bc1e256678fde0c82b09c1690b4556163709682aa3b12944399670a69b01cc9a654ada6c219da1c5d4db0715460e74e828d1ddd457624684030965274e18d8455078127360b7918287170e2cb1a834307151f4e25596e08f9f30746c38cdb2cce37023c6c9cd1b810e2e04282e306e61e344588e4506b60a1c1278fcf0f9e328c3e983f705560b1421282c3096e3f9481e8e9112c61cf43b2802900aa24fc4a6824712362484493920111e609c4139838b13a6227482892891f4a06ac3268505203217542e48f551803048481349d3896e258c6518e47113e412c43197648717120c45288a30fde218c1c5846d25620b3478d811d06410e2e1fb837306be0e2c1e28f7d025a06d40a247d399463fe460089d323d61f4a3e7c78d116202141ad824f1f9e0a1c17183730f9e0fdc15582c5084a0b0c25b8fe5207a359c74889630e7a1d9402a893f129a091c48d892704e209cc2558bf181fe4e8c2d1914d0fde218c0b4810122b91f3e4588e4509063fe46008bf106ce128c247846d059a1f3c4e9c4b508ea31da3e7c963127e03fc8a687ef02020c823c6c34d010a274c17196ed0f1a328c3e7843f094a1ffc45388730fa5273e43988a68fa7258c8a18c1d1bda539466d47cf901e3fe441c883f105e3fc47f78ff30e6e1d843d887f513b2273c3e7478d810a1e3421f84a30b460f74b38478d83f20214b7689d312ca24144b1848305c60dcc3e98ff90f1a20e4251846d25620bcc4078ff91f7a3fc4783883f105e1d040178fef1fe609343b087b12ee51e36042878c93a712dc20e8c1c8fa725944828963010a0d9c3c6cc010f1a3fe23e5c963096d1f1623089d286c7111c25743378906584c1d44103830e494a042c7d3010a040c1b381f7090a12842368155084e0ea4a568759161e5afc1f683372e3d040e04287d3084e0d9cb848d5308e65db2042c7d3010a040cb1a42dd85ba5b3211fc5e72b09040e0aa848503ee37045848b0d095220042468405096e258c4b2896912ce450c4a6893911d223141a18d5308e608a466d932f2e9e218c6f480dd2dd2040408281032d6e11b416682ef05d6) (q (ReplayFast.packedGroup 6 0x3c40758021234e0db40c4941686471b7c0928129018e17842f991f509ce378a18fc323089e0c7ab79c6092de5613ec1686c923d9569ead389a2b09b1234259584b8076059ab2fc4952cbd612638b8860a637129c98d80ff27460cd44278225030e0dc2c23c9050409611601d801302cd541e0bf86e9078a541c10f58438e962182c20c00b002602a2c09c043285960462aa8676af8b5f147f75781808601041d4577ba65e218c1e2560dac1a0ec2bacd3b52eb203e2bb4c5df0a0e183abb3c47305dd5b663db85deadab0eb402383aaa76b004400380f8a59f007400780f4988b0944bb343bd80724ed2042c3bd04520212389c4f302ca468a1c5c6df0b7e1b243244085877a0e2c6a98cdb0e2637540428473183a3114b1a8491083a12bc4b1914329ca6042622c7131baa021460e8cdb09220e2c6a9847303e60ef46e0840302de12bc4b1896512ce450c4a68905118a47a410d86ad0d760404997880d2c6a55e4abd886318ee37a41e284853026037422a9769068e10fa389c3bd071611f424d8c4506ce108c1a483451be234843c88713183a5f8420f8e1d1cfa3fbc967846d016215b4b6a83291fd63fc44098ff28e2734846f8879106ce0e2c6a98b0f16160ef4c218ea518ee5b6413d91b903fa07ec704802102b21c4ab6cc3672f5e0fb443897812ef638747f796d90e965afabbdd77d294a5deabc0c1d12ecb202c01e83a8988b0ef4c208dc1077a126c1c58d5306920d146f88d212f02102462293f31bd21fa43e48ff0988b370469084091be21e447f787ab077a0e2c622880d265e160c2fd97952f265d92bc0cd211b82336c60e97e12f01610e0aa87132a796106263919eae032034b804c4581f63114783583f82de3e7abe5d7cb067960f619e930b2f3160ee401957aa63707e498d80feadab27ecb6a58398d5e1972c1bc1192c76160c406932f306b176cbcc85fb265160ce3a7874b075d60c628394ac99ab05cc0b78cd4a97352e410d47298e521c8443a582f8d32185cc16c4e7234527ee3a887e492ab25544fd582b8f0221d2c13c2db2a7d50862c491c4a4971214ac281630e25202e1d4875904c1201e403880a939b185c34c86df09ce19020cfc19f033200821dec38b077a2734211842506a527361c5982706b2536cc13924b139a0e2c1a98287077a0adc16182c50556203c1b9942115b127361de838b304e0d4c14382b705860b14155880f24960dcc4e69421908620e4c129421188960864408e8c939b609cc1095132502122c43189ccb0531b7c8e258078b0659b2bf6ce871cf60a3473c579f9e0a3c447318293304927366e08c1d19b61f3c4e68dd4a497536cc13838b06b2203c1a98287077a0adc16182c5055660841b980fb1b0e5fb4c148843107220bc92592590016001cc05858309565a142eb979f0ce6601a925cf3f1e96399479e8f4724963d32c14d82707160d6456c838b304e0d64c0580fab04f0e2c1de842f093e131ca898356b04b3c147888e631e063c34789924b80521cf4125853f237e2714a204c45a496311406d8d4a8f7703043dd5823898e3c6abf0d7e1183960861de838b08660d4a4ddc9bb3035492e06c924ab03f5ea40555639ac725a12a6ac86929a95dde30f86ce82bf12140af97769b0b45b46c2581d8a0e498ac0dc473096960662fd9174b02f244cc0ac8ff0395604e43187ff1616215444686930d16378c6f686e102c6180c283959f10de44a44d95811aa3a37b2c07c0dd15b5603603a9268a9e3176c2ee858929e11c4e3ac871307511d661d487590759602e3ff85830bfe5122c04c4a307d9601e03a81acb00b162c07c566586ce5992bb4c9392ed222f21ded4db0779600e8a18e50affb1cdcadc56d587561d54b6a57e1810e3482bbad4b902495b66b6c97e0ae935c5417743bd877a31dab3dc1592ee90ef61c583bd095a0d64b3d838b1aa63a941de8d87059e5d2449f9143095a021460e848f2fda0c6c13397fd19b61f3c10d84a530055ffe2ff9420877b37541de81f12cf60e2c23e8d871aa63a9460e847b059e5f84ba4835f06ce5ffc6e0580382d25ebac00c06d034d5ffe249840b1c3e2562ba4c47b120624dc100974905d55f8623d83ab075a08ec09d97e0aff7054492957e5893e5f5abb4c35f2ed20baabf0d7e104015d2609d9748ae9701940544e3ba6a216e435fc04524b10ef66ea81f12cf611f424f8d872fca11ec16794e92e960d7c1b3894d13325fecb2785a302d237046f6849310d225641de86bb0d7e38ec442865caff70b3c23d8cdb092e0a746e057d9893e22acaa5574b81b211ec49b815d2e9559ee63b967b07160d64b3d97d907165f9406c97fb183a3754bfec4ab0b4646dc56c87ff2d0a107491f8f0724b20d4c41f825100720b2abfdd67b2fb2361c1c597ed2fca0364bfd8c1d083a3752bfdcf071e825fe6924800724b15fde25585a32feb1ffc2c185ff2d0a5fce99485d6afdb040408491b719b55f660428dd4adc3164ca37567b98ee361cbf697d92dc25f9460e8df101b259a4587847b059e07e423e849d22fa59ec48495792ca608043688de90276160cb0b86cf1bda188c30d868b229a49dc787925300723a12b3dc8e91276049c17785e10be617b43e08de32cf637a2b34c49d2cd15fc62f9812aafdf1e3c40f57edafb25fae24e97d6afd3107c0e657e39c0e) (ReplayFast.packedGroup 6 0x160c2fd85b90b821b1c9584cd9ad76595c66c4da5b15a62ac1a08107050e0f6c2159341093e5e348f085cd0ba617546fc978912861d343a597e11bee0f5c3128da5316f20842e057e1820e0a1cbf04da5810a398c9398da49bf35af46fc97ed02460f5c78d5341893e0a1c04281f9274603fc9a091b70b460f742ea85cd087a5794baa81d7109e250cbf692b12d7a048c78d58ad820e0a1cc569692b16b0a247e058b3a456007408d578b8baa17342b85341a6825e2ac58c1d91fd962be2e491e0b15b62ac97ac47f258d250e3d592f52f11250609a88d7909e0dc2104c36108f207c416784930642235c4a089430d66241449c895104120bac1bd83c4aa0f1254a8358aba33e041c1438356ad2309a4204969129dd62a6aca84590425625e3718153312d54de2179536b14f065403281ecad8f121cb6358a584520d5ac40c48731015916370848701da5912b35c6df2cd5628e24e85a2b1430424b0f56edadda4f3ac4fd4c9128e49c492f94c1071561e6b0b9878b13b3c1c9388fbcb137496c2df589982025da2c4bc0ef042134ce23884731a6562561848358b127011492358918dc247120c6d253031a0082c47c77f242162362f3812ab117244c4a89682b1130b3c23b88bcad070d841fe9682b10f15ac9875769aed2176ac40c1572d8d61e63f4904530e737a46a987c91be161460fb917d0dc626942c1916f1b09041e0838d20831f103ca8d949c820f063c19f8106ab574514c2647cf8d4e44b20c7cd21031e31da182c5cd26a1063e0428dab30f2041cc40810730f2063cad5985108de1f3cc438ca308be12d418289631e36450c06d8de91b82585cc395887885a62162088ff88f9f62042378dd5310a328c23784b512c6450c3e75885a3d637546c38cdb1bda620e084976aab5756ac083987931030d3445855ab810a56ac6d5587f83b2168aad5c18f08de1164c3c808530a2168c0b488a310c656ac8ab8d671b82569e1fc95a6b0fb1044a8d58778ffe5a12c28d8791ba9605600d801502353a962529867100a229a3f9c7f30f0e2072584c0db1d490c8e353979528e1063e63b9879031e041c1a68085161236ac6c38dd51be2370466d847919460fe408484af12c625944b49143120a23a4c3987cf04360884b1081690d5a37a410283230d3604ecbe1c07b03cd2c26c3c818f010a12946d58d871baa336c23c8ca3021212d48a389630d5a61dcc32842d1839063e63b80851b56063c083834d30f2021423c8d871baa370424984b512c6259449f894d120a58846f488b10dbe124c25581f901fe4e8c3f78863134605a4112810106420b3423683872649063e042818f1b550b463f79782831f12ac0fc917d020e0d34c3c88b108f212ac083834d30f2021407f93a30fde56ac0c7822502022c245868b0f1b0e37546f8848f082248144b1896512d224fc48288e9064258841688de90dbe605407f84ab2f8661849cb5815818e614409255abb02a56ac7fc587b87fa0f12c3cd8791a41534e24994d2adbb1a2cb6e58798696041ac33c7332cfe2024453585188f206cc06398510402619c0935877892e04248a1893f2e36086c6f6816910e60fc445382670fde0c7a428c8510c3e0dc2c3ac3f930994c6ec3a931b1b3161d620883ff1b650dbe1b783ecb0e7336cb2f8decb0e315540554da598b6036c6d2586f86e261b600c800b01ed61ae00c80f6ac7705a4b1d586988ea12d2c33c04f028204f42f988b8aef311d4bbc5865881e4d1ca4e5863b02a36aac30c5cd0445617e01c80f6b0bb21cc997585b82e2072ac2cc8eb096d27c6295876f13e160662c1832f2f3260642ed58158822105c60449cf882258f242cc4a5139d1c5642b88590e2959863d084e70d4e15eaad5d67708754c6e2028d909d4b17b4b9d8126853b5494b8a95aa820f34840838ea518ee354c98d97e51baa605466d849108f602146d582cf2cc2450cb8d8ded053a54746e0566188f6240c49b896304020bac1bd84aea6374c6cb1a8358a637354c6f8810719b631dc7528d212636616a9c6c063271a52ca98dc47b059e042424b9661228624fc14e971b064237046f687ef0932273a1c1ce452c2d0ce6455919e86371244c0d41079a4202140838c771aa636ac6ea81f108f60ce418d8dc106c20fe4246838312c6259448295790d662564167981486373a9463b8d530956375423d81f1010a36ac208931b085a063c1128101096e258c4b2893f120a55e4359831b302b0d1c6c3531b9baa104463b8c1d2b36168c09f8ded02d208043458e1fb02a241a19ccd53020e375463b847b010a36ac75284891162104425b8965120a080409f8c1d067203fc0c787bb04490c6e167848f063622f4133835f18c5252e20884b28f770cd41ac43878c3618641b84383891a58f219cd31b06b105ae19c87ba820f34841a898591b8231dc7528e1f098e354c0428dab08f20d8470f8435183a04fc1ff8201120e252c1c18243070e215c42c8903129a24fc6f8849d30b62c3458482cf092603fc9d187ef10c60c8418e83c5020e09ac0b54e1f9be202146d583ff1c3e616e1a28d869c3f354c0428dab06c211e40f882cf092646dc70f810112b25982c2cc429010a36ac63b8ea5093a455c60e813f082e45347838f6d00824962c2bc13d028223028d2c751234961560cb8873253d614e3a78262b0a3))) (q (ReplayFast.packedGroup 6 0x11641d84c7d9966106c2028c7c86df1294436836eb20b056402658e1b1c24c2ac81c47508e63122b5dcf411fd6047c7834b41ad7649bc5a08b4b16562cfcc7ec48f246d63d6c7a98fb31fa3c32c80c5e32d79632683188990cd26322c7fc483101e0dcc9a98463114e1dfc334935b03c263fc93a8b60a37b079c5ff4ce99e92406c8168fd91d2e0c645ad8ce883c3117423381e1084e46f41d84ce1a056406c7878fc320523fb42cb82e9052e3382c7fd79f31ea047cc7ec11d1d054c9e7a4901b205a3c3c7e190291fb2047c05b828d264d63ee08f81211cc563e6035803d015963de487821eb1eb3d1c77e81231cc96386a8e917485e31b9c178821eb17f037406c8c28ad0f1244b7753ddacfe229a9aac85513e9420601e973ca0df0e54b43506386ce4f725ffc0b1087e49d4c79902920363e6c7ec8e851fda14fc1dc81bb17fd41769aa905789060d4a82accbd168e309406d98bea0a7079c1cd81ec9d3363845ac4e939d324154829828d05323a4a82ace9905360a4474950539d2a0a4c8294e999d32415414482951d254156837828b1d653a6682e9057051e3a62751c1590292494a5adc5f10bc62d6a74bd0631d2e0a3414c8ea29d2f3a5c1499054a0c7418c771828b210163ce348868d17a95c8e0fc848322fa0bcc12a9722b1e319b42d156a18906011402496a0b1df07e4255917d06ce59dc43889b3075563b67879029203640b47ec902b1d0a1cdc02a9446b1d708cc15189952f5d63a68148fff1e1e18c480d58e7a03a3fac4419022b1cb1ffca8e84a50a2e21c445358e388ce11741d847cba2861f2ac70d8bf1a11637e0c886a10ced6376036806f2f5d2dde5ba85e316ed636e06e8c4181b6310255cc1091571636650485eb14f562eec119581317627d2c6bc6d319a5635623098c8b1a7185c8e285c30ced63468e098cf873a191ac66c6d31b9d632e36485833126190ac64c8a72d4e2132c63c5f11bb527d64fa84b6b18b450c8f458c3890a07dcb65d17d2d9611b264fcd63193d31fe37c89b1136e23a44b68d63318631fa6b1cd632b6d31fe5a38c7f1976022c09458c3ab026306c5d84b69ac7560424b84951ac562fe2f59588b17b4a440f2588b967e17ac64b4c9f9b6a622c64f56258dce1244b1258bb8836322ac11d8bb2b6e12545c48d39304636c2c5dcc93168e608c65e4c83990617ac59e43c3891a0f0ac5cd8630ba215e2c59c491315b382c11058ab892e56da659cc7f081232cac45c4932b6e3312c3cc76913b961be247981b193935d62f885eb1ae9618e3019793109a175ac11c5eb01ba5622a77c49329dd2d763418b5c99331a0c64c57e18ffe019401095d30c0602aa5f1c68317c5560637384912b015f3e36485deaf1b10642018b54af13258437c57858d22223abafc6e523c95bb620e96ecae7f101458e56ed880a300ab5dc47316dd5a66b9f84b6ad271b9432c565788162e22b02c0112d3157de0c881030e5e1c9443a4313892e07cc18954b18bca5fba91bd65322e2606a14ec0e30f920a7265bc43d0991256624b94e4886b1a2c0b8981729c90f0609d92368627450c4a6895904360c4c1e043db87b6540444f4107886a5a4c08394db196d4d0693894c1041d0f861f091b8996f32dc08393412a9a10d421e4cb7820e120424f81f7114610d48cf835729624d0260bcc17196d49e624a988a886b02148cf84352bee58141ac9279235a041a93cd27908755816afb84351146129498d8ff8abef10d43bcc49f114510d68cf87792bee10d4ad38106a9c31b84a7055f7820e1de497b95a7a35a0d6294dc02b25351de608381f70ef20d64243808530c63fe421d94b187ae08523bcc10703ee0d2c9a0842930f2127c083848123c207dc3bc8875109e11b49f38214a683041c97bc481258d4a86c0a98b30e6547ce03297850155369690892a099ab4844c004c1799aa305a664c01906da52c24a1d17d24a525060768153041d24ce21d8ff88d8f146495e43e387c625022dcc48d2b4d0f46c208932826b00f40544107820e0a1cb4998ab0b720bcc18098ad068211fc24f8107050e02141e8843d11460a1c24f80850d8e250c722846d109e0dc400582630e2e0214427837110ea04d430f8cc919b31a84be44cc98026002c14380ad1d22022c6648f549287127c90888d723c211b42e68e092bba38a40918df68d8f127c0fc92f72bc90f46c5585b905e662b423f849f1c8a11b41e888a28b73127c45198ad020e0a1c04286c7087a62ac1a0849f2ebe4d042dc8cd90f565e243b9871b10ea141caea91f31b4a250cb028df69b4b369474851f38a0e1a840eb856d295936966d2811d2cad369679e828b1e7d250ec3792b08b7362b40838287010a1b1c21e98ab0682127cbaf934108fe47843bc85cd100a175490888d71b4a1eacbc488210e361d3443a85b90d425f344a1921d061d369608395f7010a484446b91f31b49484600c80130235369608396bd2d765f346d29210ad770c3c90e97ed0246595ebe78f02a4234924958884f245537e68b692109b4b1c6cb0b88748d8f127c451810731560d04c569341050e0f6c6d28cd9093e5e243a687ab07a210ac23f91e1104216e4363846b2c0a0c3cb768df68d8f62ac24f98ad07a2041c143834126820f6c6d28cd90f565e243a691e1104216e41eb9823208a402c2cc8de88b73) (q (ReplayFast.packedGroup 6 0x210cae98b5d09524cbc08b82dd06860cb44318327237a4d6c2eb86c90d8a160cb3b8a092572420405883af03b22154bd798ba941346f4431867f0d4e159409a80a90c925a9400688552cfe62ea193cb5d065a0c9c1a187ff10720b740898117265e12a418888432ba620fc12d867f020222aca6d8c31101e28242eb95e30b0659dc63f8b512faa30d45ad900d203a14b47414b5181f659dc33f86eb101e0dcca81906f30465e7cac08b51167a2d2cc808b4898ff03ec33f83730a3215d43538633281218d427584ed2f3e59541d796cb16a24dacb3f98d92b022842504c1010ba21dfc33485170a965b0c353866909f2218cae9867f2cee03ec70c862f31922824bea98e719063384ac085eb1a05282607d8373072a4dacbcf96a516a248b46708a0896bb210c41f883904b619fc08088ab29b630c43ff981516ba414c82e85d724c6160cb3b97cd2dce309c6508c7f1ac65f746414ca1894a6372613d6770cfe1baca818c7f1ac610fc82a869b184e359424785e319415b9e89495d30cfe15d4353863309d648b46b1843f18fa5f747f58fe91cfa3fcca348f06a45b0d9c252967f245a619a82ec3530906414c5ae867f02021744038944920ba47bc70c82572d9a63243179063114e1184245922d2542142428891d1184f59dc63f8d63184e415423a91e52d3f1b9466b56778daa1b4c6395503aa3a109c35553ef8dce08842218491092e35bc626962116e5414e0328e9924c61564b9e4ce18dce560437a8b1f172a26ac0b889990cc12ffe42e922c96bb01bc9f742818da62ea212dc843020222aca6d8c310ffe574c140831109524cbc08b811317fe46f441c883f06860c9c19682dd04b6175caf186c90d8a160cc6590530c86191401f885f2e7a02a4b658519073207a467081692caa1bb4a81967f136621bcb3b8b5d0bd6345ab3bd66b18fa08748a189632e8e373c2f58b98acd75f147de5655a01a3f5cb5e930284b746f43ff95d30efe096cb2a973d07e6003401f886b2dce191ab2ac77f0ba246f4ae985190a9e5a94323885d30c61ccc0069259015259ac21395032d7a507e7b88fc11ffa507c7f55503943a47ee2f58af884b763e4b2a871b04b546f60ae816501512ffe1408113022e4cbc45594db0ffe203c1b9883f10720d0c19682dd17fe175c2bc86c90d8a160c07d944720a65e7c5a890578d1a2cda829d4091a13190c1d3864097ff1ffcae9880f06e61dfc68498e52652145c4358bff04b708cca04873310be096c3238151004134262bd850709ce502407d979f288e2d445ae96bd1a12165c7ee9035051a3f1a684c68317452d465a896bd02465fb25ffcbff02ba46f2140cc3105021b7cc05883926a10a066188e99302a1ffcae988ab05020194b9e80a924c6046c284815d0a9e0304323885f10ba5efc1a942819862536cbe6883f302a22ac3ff8281114e118422c846308ca1294a81883906a6511c9a9970b20a6040421f97dd1a1263ca829c15d22b2414cbab98d1303a3692684c5790ba2574c2bd850924b65efc42e83ac850330c4a6d97cd107e484445587ff11320a0441c83531c32511c684905d00da01c42bc94f310920574bab4d0989060a0408087ff287e0bcc8ac8d092d4e5f74c5c98f29d330024003811a9a135474c6e81a92f5d30c642190568c5f18bc8fd4b5196a2036c06e8c30986b3a6461a8d0901b62d6282bc4ab229a1ffcae984ab20ae59dcb9e80b1007e5a7c2eb987f12855a7e82b969eaff7178c2f88ba8acef1bac3ff88ab29b6415cb3b811502324fbc080968509565a7c2eb91290b06168cbfd91c106a6120cc7799050c6a18cc33683af2eaa1aaac82d9052b2a64646888b5b201a4074294901ab20b10fcbee98f320523a1480d902d201e3f0c02b873d25495fee2d185d70b061b1436481190202574c37589430cfe19b4355815d22ae076c324885d06a621d4393810304aa3a4cc8280c72ff5250e36286c903f2190c320816502a20e944a159199d2e1a34c8a991b32321a0c6e35919a2ca6462c8dc6d31bb564666b291e70dca377ac8bc5eb1b8964565d085eb1bb55fee74c8b5b2b122d82b4fc7ff26bf5a14255935eacef574cb4284ab2f2a1ea438f885f0e9a4d7c2eb86c90d8a19240b297faa6bf4ca42d150578ffe045408c95d32d0a12ac455969f2cee48ec82b97392b2a455c051935f2e471cc43938874a0af02a40b284ed2b3e415ab3bc1150232574c2e8850720ae5ce48ab80a326be1cc4c3150578b4604d405483d102ca0d9cb3b905707515a7e25585a3022a04443ff9685115620fcb4f85750af218cc27584ed0d4e1a6431a91c7087e06b41d783692e45471eb3b8199238e0ebab4fc83f0ffe574cb4284ab0ba25a7c35391570af6618c276873102055a7e28385d1107e12ac2d181150ffe5a14455969f30c65a8c21f81ad06d621740058151075e5c8e1d6848304c15a7e3ff96850efe0464ae984ab03f222ac1b3886d10720d4cb9196a52d3d644e90d95acad3f120cb4f58e9a05263a43b0902cb2231294c72842700ea5ebac87c4750d0631d2c86d0291fb20a447f6590bb1ca4672c84c9052ca5641e86e90fd0a5a3b5ab88c48f2e21309e61385e318514fbea8193ef2dbd511e8148e8531da0a4c7ec4e379f7a0ba47f84e199c6a38dc7148e311c3237dc704873700aa0a4ca234cb388c2) (ReplayFast.packedGroup 6 0xd1c03898e526be1f14219815d03ca456434d8da48f8b1bac3ff94db03b6210c1d0834700e2642c2e8834d01f620fc41c8e190f8a1aac312862f0cd2229c23084592c191f1603883a131ca076c1a387ff1156536c421935f19aa20e408d80c12d9a642c1a680fb107e0404143880f06e663b44248ce10c2e144433c96ed10d612dc950896312ca217c1299143120a60949f78781284e62fc7418c9501122ef21d0c1db0ffe210cae98347107e20e414388ab101e146431c83a100ca02949fd82b905861f3c2eb92630b1612acb4285a31862326461386990aca1f14b768c0b081636d23e2c871132a1f1431b8a0523f6408c441901c940b281450850559546036452e47c5aba21f1450885eb15b91f163e28a05883a281264ccce12dda547461a899498633fbc7f88ff31fa23facbfe8fe8984f406c8168fd9205640a4bfe900e8f9f076c1d082c30572536c1a680fb068e5774052863927f6019428c8843107e0a1c3ff880f0ab2141c284854f31d233843e7921103522d74b768fef1fe63c1c7f596c91fcd1f3e40787ff01f663a49e380652ba612acb4281110b461f140a897e122fa0e943d647c5875e574442e85eb10ea2be44ca43a19156536c0ed86390a320d3407d96770ffe210cae98347107e20e40808287101e42041d091290aea15e4b4586330c6a13ac33f869918621f14c0a9055184e48b4b7647c58bae162c36695d309565a1408a85a32d9648fc8e3846f0f8a3a0c80e8fd7203e40349e189c328811f165d187c51e2a3c447828f0b0f9e3c5a5d1ce8b1cf63a1c7408e8d0f9f1ce4adc47c582462e8c2cb903f28d2404a31cc43302ba1f3a1d0c5070ba214640ed94db069a03ecb3b8347108620fc080828711561ffc40787c52e060e8433f854b0c4a30c4ae595d120aa622cc5f8b4087431ffc41c81db068e01c43e2811b01825b344219703302a536c283834d01f6574c41f8101050e203c1b9857b09d618e4916919d31da33849e396ed0f5a0e8415b8c99317e60923e2c8ab29b6076c28380710ba20d3407d90810a3259dc3ff88432ba60d1c41f8839050e203c0fc84ab2d0a168c91f94470cfe152c312862f2a06572cae887c50596109444a95408f8b044411982b731d61f14aa0d54108de5832ae8d021203a3ff4ae88f70ab973c547888eff2ba23c22aa0c1231746165c2ca900297472e8c5c58b930dca12348f255039d1639ec7358e871cfe1da49c2544783b60d1ca6d84ab0b461ffcb42923f03f2141c2e88519069a03ec421883f10720a1c40783730af663b431c925b278e1eb415b9825284e3a0c7b88fc10386550480f542782466084743508189da34224fbc61b13ed1e068408b3e850b1e0491f8284a81f12acb42987f26d54efe2198d090c6659ea9b5d8f10d5546f68e083aea1032cacb298b4aa0df036c610505d8dce232c10e5053a9e62122670c8ab19c1250eae984ab2d0a168c4a197f29acb12acb42959522ae5c8cafb4d0982ca09440264ce99092066c435886f19d21c7c27a802099d313dc006873299c31a446054ca18d1a371a63fc68d1bbd30d63418b0298631b9cadb9581092e1bd46b88be9300626aa613d677184a5a7c37a4c25935a26dc482896d096e32f4649965318492d761b38b5b894a0faa596c727141300841b493be93ef0da4a1346398c72189ca3a43a18dce643cc5941db9086076a1c6c86f265d0b768e08d0884b70e6cc6841db84b61ffc2ed85dd0d921b1436681db00d646f40f0935b0ab2229c05898f908c211640f183a883c327dc32241db8ffe096c2ee86eb05ba0e84c7081db09524cbc1a1833d0efe19a4233845d0a2e1aac003815d3222202cb51826103c1076e45594db1862096c16e883f07421ffc2ee98e10cfe176c2c5957b2cee0d4c2418a0902ba1a6cc8881db03ca5f5403a81b1165a002c07b98f483b71ffca6d88ab1862096cabd96770bba176c36486c50b160b7441f83a131c220e41a9848314120e3436681db184d0e360ae8649238263fcb5080f683b7076c455835310720e741c698ff256222645a89021203e3f5c81296bd1f320efc4f04b51aff66452504c7ff0bba638433f85db0b1655ec37586ab2a3a19a421f88a72faa118459698f507c35e0407b43a1a9b622ac618825b05ba20fc33f87ff0bb6162436686c50d921774abd96772b625f04353854b0a1620e450482351c0e4b7499783e12cfe217cb5283a10c9128262ee850b0a0e176c2c585890d9a1b1436495b114120d4c07d84a9265e0cf4c7a846708ba2cb4bea843f2d7e217cae596a49413120c50497d516a22cb4c7a80f705ea6354bc04b2d967a2d5c596847524dd2d462418367094a418cbd792b105e6493419b4a09890610fc25288a722fa50fcb52967e864f217c1d542dd8ffe096c2ed858b0b121b3436286c90bba56c4abd88ab29b630c441f883905ba638450498e5064e4564bea98f3288e2d4407d82f509525d425a8c353060233a2504c5dd000e01d428980f731ea511c9e3815d03cd0c9e3ff85db0d8a1b242ee95b12af6639421f815d03ce1914321885f10ba13dc005800d29e206c216ec5dd2f8215ec283850b09d613b407b98f505ba4f1c7a4902d20363a147879029288e0144700940f1f850b760ae915903ce191421381b110ba007c399425b9156536c61887ff0202096c33f8839107e))))) (q (q (q (ReplayFast.packedGroup 6 0x1be2c75d8e91c5263ac81354cb81b6532ac75c6ff22d963a63818e450dfa45b2c72c4d509a614f429590b2ad7300e4b5c58e18ada519a1e6c3d30799637628c8749230d4c860349320b1b3047404758d580a2048429f8092b197014cc6558d18e7a1e5ac65c02903760a5404a40318e7e00c2c64c7950f1e3222c5dd8bb1f2e194c80b58bb8ca2193c7d15399a732190a4b9c51b12e65b826f0c5670e9a26fa68fcde11a3e1e3c6864de18f221e546f058b98efe26cac59c1e3015d57f603395fcb1570a4c02a9218b11f1554c7c588b80ba047c2fb548d80ba4cf2018c031291961fe02b802703820252969c28f25a552a63b894a88fa31ec440887d0b0c724c413a55b3a61656cc8ba582780a606ec4f75825805647dac11d31301296086468981da32e604e39d85392595512ea2d933a9b2b015408e944a9b1b36346d783ff1b294aae9559224b017010c1809246b0071354c4757fd804a048c049548d8b3213824f7c539291924b64f7892c854f01a401e82a701595fee3ab914aafe72ebc3e48ba8afc3120410757dd857654eabe2c74f05760c0c12f57c190261ec417487d0a73f1b7c9cf8648a4331d9490c57bfafda0a641498fbaaf7b45d4bcfc5c323895e26248847106c212bc1898962aeaf124437391e6a7bb12849ee5751880a61328e1c58323855d0e015873f09c548263a39208ae4f0e74c09464b80ce00ec3255723ae463b5485e853721dd5c8eb918ee90a42433ab91c51d0a563b1ab85c06501555ad615d96b4986f00a461b56b586025ad2afdc64d244950362b6940ca44b1dbc91242c1858257eaa06c2c728195c0e7de8fd1051639f2b76c03704995b9e1748e88ad971b7c2df56c9890208526ecc6c90d8a19025cfcdd9173e178c5d34dd98be217ac6ec56bf8dbe1902904d20909c92e6e2f785f517352d7e6878bdb01122d7ab52c6910df15a060b7849505e1452e36c8697229556a61d8848308ce5a02998d5a926621f8ab50c6010e0d53a61b3842729d15a7e40d88c7136159ee20895dcaccb25b4c0d560dac1a12cab2ac1f92c2d592e34686f8ac1b5e244b555f79012175aaeecc9929c55746238894aab971e447f755a38dca1a0c37a558588f20812abfc06f2b69559e12e825f000e1c5c96e42038dae080aaa1c6e12acd0f2602b83c8aa8300a4abf522d88ea48b2a81c4332cf5396e0198e5aa95f1d2cae354ab88f2568aa34c113304d511e0148fc086eb00cc1ba5427852652aaa07c293295d0e1623b8384a69f01849a7499580da26524fec4cb13f94fee03a954294ff29fc3428a26a45711d491553ef8cd642029dfcebf0a623b8a5f1c69117c54dae36a8a68a64f11ec103522d88f6350a915d347040d27de0a489f6a4070424c5551fb892253928e3c073249946f62489202a2930424b93508180ea145a82bc011000e03d2829d8f70ded369611c8da49c771914321885f1c33011427b4b5796ae107458b4da588ce0dacbde42df85be1efa6b2c73305b25efa4a1cebf12863b8a6b1d1bd0c91342636486c50c8933a623d820499c308a41a94c9f8df2326635884b6986b006400580f8986316647864c278da6345a612c6d51675202e36a8c6c86d3002c1b4815110153036242958497ff1a343488b20977b02240e64ba386d62ffa5cac539217d2d060fc9664965b49d4c794a1188ea081a3e2c7c5219614848744a098f8a3afc4a1c51f1d951f16296853921691b360cb97ae8c7b17ac2f8869118190e863a5874f07550b768a2981a83c311ecb2541db890a5d0c1d683ab04660532060c7ff018256c40ed86eb05ba210c2ed85dd00d607841d080a10f890e862ee806b0bb61b34055800d02ca00fc1d041e18ffe030442185db0b121b3436286c929b655ec0ed834d01f6177416e82ad057220fc41c97c12d4a153c2ac8507264e0784320885d186a18f23e2c15d0d921b14366858b03c21a6c0ec8b2d0a2d0e86ad885db0d921b140f086490d56217c42e94f085bb210ca6d87ff018255ecb3b81db1156176c2ee858b236e0b74219815d03ca45640b4866b0cfe1a9c9489175265245248e488a701ee0d3424598f505e22d0466242dd9156536c06087ff0bba176c36486c5236e162cad8957b03b60a1c40783a1107220fc1a6834701f663d43e2894305ba01dcc854943acee1bac33f86ab168219ac2898a1114110b7607d837305ba63b482b98248f8b1ffcabd80fb31ea176c36485dd2b620a1c40783730dd6001c00682511a12642c27a9825166e1a3499386ab0c6619a442994f087431ffc2ee91b72af659dc283834d068e03ecc7a93c71682302c6628b73172a05c424b82f08183076ca6d883910860d3406085830dbe38ea060c1db068e210c41c87ff0dd60e843e280652bba0ae4161894302ba02841d7885f10ba281408d92630182030cc7296cd0c5e4a840f485111b4928162558d650b45250e03280ab23e600fca0789428f8b0e840ed94db069a03ec3ff8843068e20fc41c88ab0f8a2814219815d03ca456403693bf1aca498a502c6eb0ffe03ec2eb858b0d9244a4b3b8101050e203c1b98a05023601b40378bbd0cfe1aaca8e867d1ac6327c437886b16825bb49158c2510be094c37c982502462e8a5ded05331d92816ae986eb09565a1408a85a326d648fcc768ce912851f3e119823505951f161d087ff03b6) (q (ReplayFast.packedGroup 6 0x46dc2c88b0f002e1c94523869109aa135c08085d70bc21be44d888e909b204a40438a9889b30d2c26c4a71893229c2542c42323991cbe34880fc8e57127c4534725801e1c7626c83410e561c9438e872f25422a0600b95b094fb3f8c82483191ea529a6ac386f289b35c3426c85e10b222c3c510801709aa135c5348ab10daa55f44f54a79920a26b4b524a718846518a526d18305160a648444a3fb1e23f3a516cf0b1f7e0ba48094a2981b23c6a502c6832b1d003e00b800f14091f1624f88a08c1b149429f8eba8b231834c7484d9aba6005e3ff801689a717ac81340fdb21e52aa00ec5950b263c4a00bc0170b22136435180170bc22bc4392871d09aa134c36c87a31ca645b200bca2909b2003c00e801731ee03d43e2401781fa005c51484d90cfe2c3c37c89b712da2b9c545831b156103f65168a3f1452136433f8a71161e03f4c998a4d208903f6c8d86df01f929c6c8d8a2909b2003c00e98f732161f12516ca3f002e28a426c8a2d0dfe22c2516d16d1c6a29340fb8a2c947f28a4395871d0fc91f16395871d0fca1f1436d86fd149a407a3e2c72b0e3a1f9426b84d322da16fc5268e34802f5c3400b88ad14521cac38e87e5161e136433f87ef259e28fc3e28a4d962a2ac43e48afc8f8b284c58a4017ae1a28a426c867f0e561c9438e84d5002e003c26987e5259e28fc07e8b0f0db21a943518af122da02ac3d187c4947f135c26996ca945b003c26b84d3003a03d42df4a29ae1a1364c758a288f8b37f43e24a29901a13645348a29161e19fc37c89b712da2b9c23a84b5091e2b22514c7ef09b22c54587867f0df226c4463881d0f220d2c54c4a19885e51aa50bcffd1862407a509d69f0df103f607e8a689417618c4c347c59caa576a14ec47b053919568b9822089b31f1457884d90bf6282c32a901a941718342c8d915161d136626c860d161e284c50c44d98b2213642e686558c1a2c3c3e284d509a61a0c8138897324228fc57599470ae513662c8860d161e1f1426a800f09a6136400e91b70caa29f453c86830d222a045148a0b0cea550c44b80f7149a036c78d4655901a183458799350b2246dc32a86e7092e28b437b89ab228608840848683142d28b640691b70caa125c3068b0f0dce135426c867702d2414a32ac60d161e135426c8a710d061a445608a2d2c1219dc55b8169323116463068b0f326a20343f784d509a6406c715900f1ffe38bc2e691b71e9240cc44b992120622b243068b0f0df226c446389ab228665245428a7d15021b9432a89930b22206aca4c60d161e1b9c24b8109043e195c50b59478e4a1c7426a84d30ae2029c3d25945892261a2509c5e9142556ae1fc84712b56597a5cfd1fb228a56ba57bc6d5173d286657b85eb14312e7e23a975697372e7c2f48b9ab28714b475e5941931e26c2358c6b1096564fe0609512b21364244d6593d891e12d2b04c4d509b25822c9dc405096d58260cb9608b2731b544f5593785163f02c9ac6d315f964ce0fb86e322d964c636f8648b25f108c264592d827e072a487c90f2d49628624b98a0b257450c8a44a3f8d221a0c51f5929880a12c2c93c9652c795c360fb970cb24b04ec9d94891a9f62242c76c47d31d9648e2559594b23f1484743550786c20ffc4349506b23b1db413a58ed86ce108c1d64f2986ce108c24c83ea81fb2bf4395871d001e134c00e80fd0fd62ac407196531e523cdc482859331d9643e8c886f8942717d450958f19d220a2c7f2502fa05e3fb41be8fc2960f5df4b814ad795ce135426986910d06291c58394e129e606440cb8a6902d22a2c56b8475225e4514ba8460db23e647430698f1321e1c32c8fc7c515e16476c7887250e3a64743d1554f8db6553ac8ec6012471646e26b84d92e4564063e48f12b1ef07dcc8058f18f8a2bc426a84d331cb18042b8572383f21b3a4a1d8bb1f351f163e2991b0a466394b9198f712855c8e3e2991b0a526394b9185190e4a1c7426998f12001646e26998e509aa3feac72c7c50a3a14d429784d531ee4042b91c7c509aa134c80c851d2015282636e8708928713542698943216e14ec85949438a52148c86047c592861f1416390291412147c2698ffe94131354807494389aa403c28c87250e3a1ea426990290a3e3ffa3e2c4d309aa250c3e285190e4a1c743d184d309aa250cc7287c5107a5c8a3e2c7c50a56150429b90b692876394504991d107a646c4a1591d89a61354b91591b89aa134cc8f851d0a523b02c72d8e53235482601b920892871354269894294131c743928519323a134c26a8a090f463b8ac8ec71d0e4a146426a99230a3a6472c91c4d309aa1464392871d1d763afc29487a31d81648626a84d90ce9647e75d85351d99647629a87a31d99646e26a84d332363afc765851b1dad646e26a84d33236149c29990b4b237135426990bf0a424372c8cc6e7092a414ac8acb150bea2882c88c4a72299556e36c955ab21f20a4ae9590b8db603dac80c6dd22d963fe38086ceb1ef1464392871d09aa63dc80698f1203163dec7b852131fe409cc808e90b20b454ca3659018e3a1c94a0658ff8a321c9438e883f0f4563de28c87250e3a134c8058ffd31e320f43d158e5b1ca135426998f0af6714e4bd958f1b1e23aec2918ebcb1e314bc28e8ec8b1cb14dcc7258ef86ce120ca8858ed935a) (ReplayFast.packedGroup 6 0x3da408e81231e7a3f0408d85cb0622590c7df81d513e23f0a528c23504721b8c470923503a211641f54a23818e08d4006801504660a1c511977d31ee2942551c499090245f2511caa30e5a1c7c11a823314463ef4b3582e91fe220d43f24a2381b2037414380c7046a08cc511842708560d4c1ae84a1155241540918e11108220ecbdf903505d23f12708c235046664dc7eb4aa9850e003411b8015047202b40ee97030c122aa423685bd9c2216f2b81d56d14b92aa6470848894470374143800d002a02a455497030932130451180871bee45f2511c0c71446463c51c5055846a08ccbf68e79106a5b9a554c0d9018e65f4211997b32fe2962551c287001a00545518a6d20aa2aa40548a2b010e37dccc18aa132f65c0acc1c499330313048be5703850e1102554c235046e109c2158a9d06a60d7455084a1092211c425789632286200c19e810104421b9c8cf88a91551415614380c7046a003400a82332e064154c7bd56d01512a8e1438235001a005411c823315465c0c63180a89547128c0fc828722fa13046704a51b302294406d8aa3050e003400a8233046a5df405680c733060a1c0068015046608d4bbe80ad018e0a2414b98f71fb5660606e80d914ba0a1c0068015046608d4bbe80ad018e6604cc1cfbb05223f14c7bd3f727ea15b4c7b85c0b3030a1c0068015046608d4bbe80ad05120a5c1748fdb1fba4fdc2b698f7b1ee4d2a82ac287018e08d400680150466006cb35970327ee4fd40568fe70ada5aec7f5811b0b2a0cd49a59054b2f712b4cbe8287001a0054054997ab2ff0a1c00a84852a7a5e84cbdd97b1d2165f60638235046601ec043977d2e06109c5118a2b090a48d406e86e3147165ee11a82332fda20fc1ae4a4f951a03645274a2394460364515587b86c261eacbcc86f113d65de40088a6b2eb5fcc5b759738252561c37b4b9d810a2e72cb8c011000e03daaeac5072ba9456e0bf83ff10d212548ad519b8db2139c8cd86a30d92190acb7c15d22950eb61b38427075965b636b80db245565ae7fb8fed10fa3fbab7bc4912dee4522cb4c6810be21be2cb3c1710d0a0bc2b32d665136d11362f5844cb2cb17c4b5259638bd61b4cbab44a7894e003acb0c1690435657eac38128b2bb1a1437a595b8bfa1c2acacc4810dba52f4ca884b8b2af4534bd29646b2ab21bc4358732b2a71a14b175951b14663a49f2594f82ae10eaca6c6e72291614624e9850b2970b5407381132a7d60d62c19834b29346dc2e680fe8ef322b43bc59478cae1512c9ad143225d64ce063913c801f453400785a2b2431244c0bd817043d646e40488050e6564562999218abdf0f64b4a430b80520a2c02a95ef04e50bee17d830b08d9642e163871f241563de1638820b1e3028c04e8020b1d74d84943537b850e0a449bd58e981760104007551ba29a116491a5383aa3655e299bc1b52705486e3a3938324364cda012c051004a6362c61d0251ea6048474758b3824a44d4103588f89d203bc2dd58678b1220142ed579d907a1eaab9bc77d065e0f3413f514fa0c621d2007c00f229d4f7600793dc83b7003c0ed4d65801e35926d2c00f1b493a8e0078ea2ae1b003cc61414d801e05320cfc00f033d0636007818ca6cf003c9b356fd801e619a752c00f1d495b2e0079736900f003c40354f1801e53c23fdc00f0ff55a7e007979c8207003c0815339801e4ce2929c00f24a54fb600793ecacff003cb3f49bd801e26f2b23c00f2c8d54260079508aa33003ca8c55a1801e56828d3c00f234d1f6e00787daa353003c8d44995801e2652917c00f245d1cce00787328043003c01056398a665b82b04c0530376023a9fec76500aa0a54014960904e64ff42058094a7fb1cf49fe88d0ac13015439e8295005224a449791bf11a6092c20b8094abeb21043d155db8612491aa07c055281e30daae9c76531a156c62c191c0ab0300fc035854f0a2e585c27b557d82424852a88c047282152461519490a8d70ae4c4753d3abea280a9dec069055a4c8a9c1c02900a602529b5c73723cd4c1e39e91e693bb1d944ee52cfa4aa190a946c74925194a6e03482b526454a3641987e4a4334aa490d97fc986f015461b51e78632016c90c516f856262ca8b6d3bd0f2d42269bf93831389414e3c193ee9e4f00ec03381d101553956099916f08b212e2729c5fd0b0620348e497012c82175c43888731c57045c28b4dfd844a19cc2ee4c31892211d436a8bcfadfa081a58ac40f173d2c3e30b86970c812bf63ff963895e3496c8fa4aeb8bea479a573c46708ba0ea256bc0b7260d2ac611e82ec8b5b16b45e98411179d16b620b841d19e5000e2d6800324292a2e005928c86df003c1b78806879f07bc1e781e695032a045458f2b0b263c9a545c5970b3242fa540d0ff1e66165486644d9881a12da007c00f09b22a2a392c1552a21164636a847523c91366b8684d90b222c3c3928a8126d65602540c1011501136633f8591161e136456b40178cae403a007c00f002d291e23a9750802f005c558472589b22b9a26bc9632b5d13562fa8c9e802f135c26a801689af1a4452344d589b22b9c4db896d096e10745234017802e135426b87250df12b262fa86f895834f4c4d64ab788e2103c2594ab18b222c3a54cc2952535288625288a48e4b17842eb471d9356568a26cca210e3a))) (q (ReplayFast.packedGroup 6 0x8d478282331e060a1c16282c31e22398c39e876500aa59d2137ca9704de032c006801b09ae03d40fb8aa3001a006c07a80f90dc608d400a823904660d4c1ae84a124a20fb45118fbd2efa4dec0568fc50c124fd441a952294470d74006801b01ea03e4371871f046a00541198a232efa0a2414b93cf03b23f6c8af8fd9107e495c442904e944708d4119966b107e3fe226bc23504663c0c78282891e0d09be06587270e3e08d40068015046609bc7818f051c122a5c146828b33060d747888e6327ee4fd4a0688351e163c2478689731e2509be54b800d003603d413784850416075407c871f002a1cc4119835d09ae288c73c89cb015a2184b444a23846608d47dd82931f8a20fc7e744d7801a006c07a81d506ba09bc242820b01f208d451184d705165e3a511c71f046a005439882330f0a0a34bdf89cb03c63f6443088811fc1135e22087270e3e003400a873110c25a2405687a91d0d09be006801b01ea07540fb87270e3e1cc411c835309424fb20eac1f71545032e5118a97019609bc06c80dd03aa031c5168a331576135c5294a33818e07540658a2d04de036406e8233146646dc51c8429149e042452484d714f5293e06380d5058638441ac4a39a36e12940638235002a007c11c83ed07d63d04439811d021206a473e8a4914a229ea519c4a50e5a1c7c1198a331c6e1f9441c95129467129400a801b0236168c21483dd2d0a1ffc1ac4a2d83f2605470e961514570b0c6fb4a27823a3a4226bc5830e5a1c7c37188e124b647d42df85ff0fc9035679e82e91e99032e250826f01ba07545118235046e467c406985d067a04040658345098a2a4a065d32f10c608a406c80dd018e032c06a84d7144e55b45244a2784561b9c3748aff14be2bcc3f5ce530c2b1aa4aa744d7aada2962115d687096d03561148a270fd628cc3748473228d032e114831101aa036406580dd018e08d41158015003e06cc0d487eb09ae39440b889131f22267434581710dd2477c2688615271a198226bc2290e5a1c7c5358a4909ae29ea3f5c72d0e3e297c54a8af309af07dc37183470b0623843f2989a84df07545118a8d04de10942168429153a28ac55084710fd608a453684d7228647ecc2e8aa48fd707545118a8d04de10a455084a5084a2a74238842d14560ed454d848f095e258c4b39143127e23fc3f5959b154a1a2c8db85a3020205a41ee8bbd039a229c09187ef23424af418f47eb953629b40848e51154a54741ac426f83aa09bc54d87eb094629b4c0a81091e811fae137823503aa3f441198fbd1c3a288c546871f04720ed41f683eb22fa1fac48d91bf124e27149628fe9265228b41ac84c51ff128b628c880f0f42574c7f747eb805e09148ff83730e8a495c7fa426f846607547de82351fa2288c546872d0e3e08e41da83110942590c1f6826f125246fc12487eb1fe109be962826f04da3fa43b2807f26523fbc2ad8e7c8fd70d1c3f241d5955a0fdc5118235047208cc1da80dd01b2075452a83ed07d61fac52d8a4f145a031c11b823908da5bcc51c4a2d8466031c006801501564ca45168a5d05d23a24091901f1082298a52ec2331cf2048c7e088410f9e29747e24a4f84660354063800d002a293c0559329145a2aa41748e79148602245764aa987ee1c9c11a82331f8e3f7474492c5125246fca36904128e2298e3e7903514bb14b45484a4f846e08e41198a5b149e11b252dce1705d238d2527c0d901ba031c51c96db14c928e652e8a39090a1204566840f15b91fae0ea8a63149e003400a80ab0bc2031c396871f27821faa527ca2303aa0fdc11a8a5b14c6048c063872d0e3e08cc7328e791cf637dc3f287eb104e20d474587cf1d0e293c39e95df2b721b8c4708e7f1d0218a4a3a4a638e5a1c7c3f2883b1072409a52dc0c7001a00541198101023e04745548a5b0f82384405580a914c620ec7e04e11907663d252dc00d002a08cc52d80a92dce39e2554c11f023a1cb438f87e5152e296e00680150466296c1748e791f8202ac163856b26e5296e00680151d12407c05582c70ad640d4443902a94ab037451184590932128452a811f023a2a4c1ac8235001a0054119880f14b63eec73c8fc1058e02ac41d88311f8a14647e3936b1f91296e1748a5a9527031c52796271525296e11a800d002a08cc53180ab14b60b2a531c80f046a14643d08a631fba40d480f873d23ce20c481f4a63901e20ec4138fd7203a4c1c8104a5589461284c0a8499046a003400a82331e7a3cfc1748f4d06b20d4c531883b104e1f3c7a58f471e9e02ac39e95df2b723d0c2a78f4483ab0fdc11a956f03aa2d7406c82350472318c524823302d2065c52f86e914aa5c4a531c499094260541ac88351e99296e6fb8e8922fa20d424c84a106b1295606c847d14b2124416e821e83ab288cab78a4f01b208cc52a81d5014e296c53181d1032e076452f86871f860dec7b94a6387ee27c611a823916b507561fb823504722d6c06a8a232ade293c06c8a5503aa08cc11a83f7059608e46318a490e5a05a40cb8a5f0dd227c41748a631d1a3a2441a89fa94c71e14524811d0246087448a88c714c620d4420883f2215298e40f8a6293e3036452480150466006c73c811d1e7a087408d9143068a258c18d8a5883ab08cc11a83f70472318c0d9801500360df41bf8fbb1cf2) (q (ReplayFast.packedGroup 6 0x1c7c006801f0e621b3643081672295138e4838a650d3e138c1fb86cd084e10cc53986d90c2e0574cb7864310aa2a8c4318ab988ea12cc4b38a97118a222c3c88b11153a2bca551c6d90d3e2a8c9b44a738916565454146cd8e3e1cc4430869f0db22c3c8a581d329e60e9491c44e389c61b34483871f0e6221843938a730f461b64587927f0fd929ce34f871f0e6221843d646cd94ca241c27186cd0e3e1cc4430869f08ea2b3c20884af12ca24148a5813b2b0a1b5c5ad46cdaad229ca271c9070d3e299411a8ab908b2120c36695951506138c5698aad080a07845adca9d15f1138e55c8459090608d448386cd0e5a1c7c3f2800d0466006c5698aad080a38dc2714aff8d4a48e2565c7270e624a04ab1951294e71244246848f14de455c55a4907920e2b344838acb159e1c7c398886114ca003400f8a4302ce04fc53986a32ca129ce393871f15da54b458887a30f1e3dd2483ca6515ba29945818acb159e2bfc5438b5b08b210444818907129a23fc6318a4314e604fcb0981ca98c72b3c208915715a6168c24683612a412bfe2088afe96b710445358a8715ff1244579c475268e2b7657c954514392b2e56e848314d62a1c2488b0314ca11d411b8015003e2b2c52181a923f605c48a18e1512c6418c257840315a52b2e5358a8716061ba42488ab907ee109c565973095bb2c0c5328475155a2b745668a432dea2a1c5598a65155a2b745668a43160611d4b7a8a8714ca2ab456e84ad306e0d6256ec47515f2594c071923731fa24242278ac512760bbcab48a52959b1a94aa74acb82fe2b4a55cc23904665c4a559c8a915b12aa664c95a2954b5ed48284aa3874a53aa550c235047208cc21397af08b25c4a54ec8a92c7d2a6e37391e8952b1a2c434888c94d707e45354a939dd23ee40da8f88951b128c11a82390346392a541c491091a29d253fc13b229529ee345824294ef03641004a7394861a2c5814a6b895645f2531c66d0d55297e25994fb111d297631092ec94b71a8c0ed4a598c125a3252ac6f523224c9a529cb110f922be2528c5312865293e36d995a94733f1c1c09040945f08d400a801f047206a4c0481ac945b1b74b504a23af7e5fb47ed828b1f8927c6393871f046a08cc7e78fe5051a0a2c81e940d1d210e9638f800d2c0e1524a4094cd09ed09be2e4867a84871ba40b8992083b7180438241d588f26192065c00d002a006c065826f04860e9442a81d513e2076c07a8f07058e220c78849f1959e0e9442a824301960034119801b145a28bc07a80f90dc627c434c84e729bd27c611980cb04860e9451781d504de28b442a80a7002a007c51c8a23043206a44f84a398036003407c85fb01ea1b8c396871f0aca1564a9187e5104e4d2a519c4a322f9288e006801b01ea03e40fb8233205e553c519820b22fa128c5114a3380360034b2880f8945f3c0c1be8f06945b07540068a2d286a090c0ea83a510aa09bc16387ac945b090c4f844e381ea3c1a0eac243046a08e45ad823304de08d412182cb074a0a1c0658015076a07547818f051e0e398c3a2837d0052092c48d8923124e234c96292d31e163c648ed93291e1e1464ad641d584de090c1d28855001a005400d80f501f2076c5168acf001a006c07a8a2f03aa138a517c1f70e4e1c7c3988239046612841a28ae308223ef49f6838104163db2516c233046a0b2c393871f04721e8cafa8347105a28b41f684a3302a4be2516d32926950e9625283a4944729fc54144e3846a08cc16587a106b10e96511824304de0a1c0658235001a08e4119801b076a0fb41f58a2d01ea3c0c7828f07074a18dc3198eff1e123c043a394311236248c4938979258a138c785851926510e96065800d0036288c51680f51c1208dc1378243047208d41f5846d1e0e3c141198f031e1e0e9477f81c5148607bc44382c71e210e961d2863f24ce3c240e880370e8e398c29b9913259528b611a824304720fb438f800d046e005400d970d24ad288e00d800d048600540658f1701ea076c0ea8ff5144628b425098151ea228bc2088ab914ed28be5398109156528b600d800d002a076c1198fcb1fea38e411b823908da082c7bc837b159d288e00d800d002a076c0ea82331f963fd471c8235046e08e42518c6308da082c7bc837b15961074517424384de0a1c065871f046a0034398801b076a1094214842d144603e412188611fc228b416282c320723a343b2805504e6249c4e18287045208d47f0876504663f2c39e8359101e17fc3cb853f204528b6137871f0e6210944308243001a006c1da80cb085210b451180f9146628b418882351fc21cb438f82c505860d1c19a90391d1a1f948238765262a4a9c8204a2d801a006c18882351fc203e41438f5100b60b0c1368e8d1252465c5164a33b02a3d4416183591d1a04842ff9022945b048481182c50b5e40e4c099006848709bc212842d001a006c1da80cb144603d407c8aad159e10b4521885503ee0a1c11983b5145a0b14252917d0416090c9398f691f8a06d443b8f8f07ba3f32121c58f046a090c1c08e6b1ed63dd402a80890eca2bb413984e71252583c7b74a2d885a00544e54a238e3e1cc44308f17148628b451180830586398a516c2351e0a08cc781828707023bfc16282c31e22398c3b2888100aa02241398f0f125218d4a0d8f089447) (ReplayFast.packedGroup 6 0xfc032828d1c7e17542a79049015a247c16190431fee4dd42d993730bf14dee7bd81d11f454dce3109474a6d7172c80b5347a3ee4122913c5d51ea547de2e49024a32b172482451938c6a12e2528d4952011275e31f904c92f3248c4bc9494932f1d8440a82870a624dfc4e291970e762944a37802b1f9a0ae474747d185363a3a1d1c593102a1d84298873b09ba1ec44eb897087234e748248ff7055a0a5c7e6803d061a410c2fc85650ad64024812859311064134a47942d07460e447bd9765006a0b8c8fb91930fa117e644390308987402439d84cb20620a1c3c285191c7e1e44443888120a23fdc82684c701663f341168037051a3f8c9a38f53244e15548ca930b28ae40947d183b5098601640d981dd1ef652544fe812d12e225d44bd8683118223d44cb93cd0bf1489e3c284c7268e3d4c9ce9049201240c428c90170ae24bac421897f28fe465c8df82e312de3f747bd8373244d4d1e9b2832d0f060d6c4218570a65b4c84443888120a23fdc8268843098e02cc1ae8fcd05c6303a990c2c3262b221c7fb5307a4322a6478c92fdb1d23dea953c06d00e262ea94dc1c3037a3decc748fa2a52718648e1528989ee16ae2d585a5242d49ce01585372659494629b94a6a457002c00381aca42b1c0c2b486aa93ff1dc43a782bb13fd247e2cb87410492247cbe04d958632365494994b2a3f352ac8c89952a3cf104435851a188ea258c4b29143120a44bc0dc820495fb07e457e4a598dbe29628bbc6e3311d2c562388b1489cb00d427251738536609a3e8c7370fa1415629897b294b71b6452d5041807657f281fc69726d140e62549976950b12645424b0f8db22c3a803c56f25350ac615893209feb0b1cc704fe18a4a52327eec7472dd93f2e3ec94649b7b5e946de4fc789265a426c2c1f91b093efe23096b68797124c1e543b7888a0eda7ddc035271533260fd8cc89f435814bac4afd8bfe2bf24ddc48f137535963fd8d648b7311c42dc4f8f865a60627c4c4a52df93de620594d49ed7102cb6e423f81ba08fa18ac4930629025e14a80969a1f1254b414c4588663112613d95511452af62f885f51a1d2a9630b86992f9129ce0b497c8941b07dcb0b489d94e634745068c8b16c2309c36a8c3d0d5a1bac5528d07092222745ee81572d8e339423996f7096a33bc4b1919f101a450cbad88b0913b341c64596f508e62272552ca731a3a1a0c5068c8b16c21b5461e954d093e2f740b88aa513561be42fa97d71a452a965398d1d16c2283464586af0d5a450c4cc994d0cba5d8c6774a738daa30f40fb9617184d28365b08a970daa30f45398d0709022832539ca97184e1b5461e84ab14e62f74c4b810294e71b5461e8a73136e25b45524a7394e6348c2fa96a494e71b5461e81f7152e309c36884ab15b222ac6838aa512d6258453985e10be2344427387ff2696470ca9185090c321f6a552caa5096e10745ee4aa58426455c23797511a0129ce37c94e30d223474aca8bdc941b1274cab489da27e3392358c6b10de9226611b8239093e11b200fcab514de005400f81b1157a0eee0bf8fa486ab0d5482584bf06aa08d47ef8459002a007c25584a51132412444e8ad307760efc7f98fa1034e074c25c86dd1161227653988b086ab226c11a8f6b207a0ccc24f84a5113a28341aa82c51ef1283611a8fe506662274828876d094a12ac24f8f6b207a08cc7e782e3141a41143a0835b32160b147488aa5061528365068f6f850e0d6a506c3091e363e24748823506b660541628f55154a04745064f6b84663f3c11a8fe5051a0ccc24f84ab094a22748288f891d2200a47b58f6f06b260541718f550102048448d90272786172480c4f89846a2a5c1618f79954a2b4a7b7c2331f9e1db400a801f00aa00a47b58093242a233c80c8927251221f47d290330cd606c27b5c52d0a7e40642e490269ed31b5c9154f51a2ee3f8a78bc47509221b9c57b84b5023e5bba78ac6e71e1765342fa88ca95bb605411b82390dce0424b7b8e0f1eaa11bc56e846c9e0312a42364a8f846a08cc7818f051dfa3c4478a8319051a2a3a77fc6c90b9e19d254fc4732ded295e52b80d9153d3a3636a913a9ca711e4b104e4b8d3a522271cc50731d538de34e96a09c230374ab84c638bda5b8caa24b5b89225de252fc78f14bd2bce25d8f4095bb12fc4584ab988e2658a551d94d151b04248b94a7f821208aa539c1e115c5241e23a86d704091b360f08b0a89c7131c7f243a589060ea21cbc6812c5d07864838697072e138c4838a65047208cc5218a83083a29cc0f083ab075218fc09d8475096625944828add0402031c8d541e1920e138c5398483155a117c2718a43083a241c5418a6503c2585c57c439789c6241c38f800d003e1cc43668907072e218c36c861726d248e41d291f9161d0e5e1cb84e3120e299438f800d003e1cc45418a7f0d992a0e248848d150e2a345694a7f87ee11d42598965120a185c33c8169150610940d18a872e621ab455c820510aa29fa541c6170cf21b6411b8015003e069c0fc8a6b09561b3c97e83991a110e5e1fb84e3120e299423a800d003e290c551813b02ce0e5c4398a6b15a62a0c543816f148e5cc44b286ad308d2a8e1fb871f0e62452c42a88610732290c00a801f10e629ac56981a7148e53cc4b388c5111a141c3498aec94e7)))) (q (q (ReplayFast.packedGroup 6 0x234c4e387971022226c82440b5836606d421f83d51f45023e03c903b20620bf47fb808f00f240ec0a1901705fa3fdc1ec9031016a3a3c7bd80271c7a390439e82990a063f8c02a91b306ea23444678169237e249c0f3824b04e60dcc1da843b098e4142281c079207602d474782990e7a050c80b82fd1fee0f647bd903103861504013934900ee0aac7d181e725862f547038053209215241969025318627221ecc7650ec23f8c824807705564b0a17ec0790bf240ea0a1cf7b206202d474780792076150402b81431fee0a6c45a987e828701e481d8f7b206202d47478143011f3f34025948b011d050e1fb80570ec613e40e18541004e38f4720873d0532025446888cf20a246fc90084c70496140c17e837331760dd47f182ab07b210e205ad03100f240ec7bd803f0ac63f3439e88bd0e1e405c3b188871fee414416189bf098e25fc4c1898711e246fc47c8931016a3e8c0eb9343087e3f8c1da828d258902d6019822d025a01840dc865126564d3c1da80b508720dcc126814305c6033c0ff80f51e3126fe03c903b0ec600fc17e94051f451c3e8188079207600fc2a7870e917b00fc03c903b0a3214a480b870f80d64c84056456380f240ec81893150166023a1bdd2291fc5023e440904c80f322f43a68f7b1c7e01e42b189bf011e3a3cb0c938e811f3dec45e8079137e40947a9808f06f64e44a2c45b3a87241221bdc74d289d023e090802700a20a1c16282bb055e3fdc7e68fe30b660dec04788d1030246fc7d1824b25221c3c80b8b218a4e55f24dfc5631ea651ecaf48f191fee00b47fa8e8f0b6626fc14382bb055e3f341bd8098937f51ec78c88410e9a4f44a54891d0eee412480b8fe3051e365203cc8bd1ea61d347bd8e3f206201e47479619007e159c16389bf202e4124266805d0ece2c84a3d95bf1e323f8c056802d016e08bc0338fa3317604b49ff4b219c7e58643a68567271d01e681888bd1ea63dec03d8027038601e49098287058a0aec1578ff703de3f341bd8099204a630c29e8dc7202e153459040999fc63d4c028947b1e32636446888cf237e249c122824b04920b8c387904304e2026453e52139ea61d34909884128f6157ca54891d1e32412480b852b2875484e7a9807b204a630c29e8dc7202e247441f90509b8f014404888cf240248a4a1c8fe32576412203ccf7b2062070c01388bd1ea6014403d800700f23e8c03a8073202e3f8c295876f1b8e484cc6192d4a4271d34a3d855f29523c64a1d90489b8f14ac0138051050e0b1415d933b2afa3fdc7e688d1204a46fca3d95c328263c64174904280f33dec81881c3004e22f47a9805100f605a40f38079050e0b141578ff71fc60604012808f1e3251ecc61407980f640c46e38fcd1c023f8c03c828b0eea15345ea93d10a7a4092700cf5300a201ec3bb807727a2405cc5d98c30a564c626e3c00720623d4cb5a8f19023a28cc33d98bb164928ceb5a953b0eea1534a3b93d12b62474245ecf7b1466001c036806500e201bc7d18e8f202e3f8c0da8027117a3f3415d942330a6380481892a70a56371c909922495234e548284a3394663f3454890311c03158c8e086211c7e470a548ce3f14663f34548901728f23f8c0258f7b08ae3a3c01381c30a560aeca11985328b6371eb5a8f1900aa38fcad680911fee048ca1f943d20492a46025854d2272585ca3b4a339ef628cc8eb8fe2946728cc80b85cb05ce4092519c4571d1e00cc71f82e7204a28cc548852b28fa40c2548c28b257d28ce0e081c31fee57a481848bd88ae3a3c145802900da01c47d19017296e40c431a86331ef641340da85a9825a5052173c2e72076115c747828b0b520b147fb88bd0a32149c29e9017206244e42ea86350cd619348248f7b30f23e8a45ec2e72076115c74785a9058a3fdc2d9828b0052015404a88d1237e51b482688bd0c7e3dea45ec2e7207616a41628ff708ae3a3c0148055051616cc04a88cf11a246fc1bd824b0e82410c41a92d111274f0c80b45b3838e070481886351ef516a6173903b0b5215342b1936905ce40ec22b8e8f051600a42d4854d202e158c81894b71f4616cc4498f7b025e015471f88bd119e5ff404a8f1903664a6c951924d146606b245ec2e72076115c74785a90a9a405c2d993c291270b9c81d84571d1e0a2c8188055289516a6173903b08ae3a3c14585b30e9a38fc5ac8a9102463c6402280bb292613dc01085a9243d16d63198f7b1cb641322d9c74d0a4e14f480b944f2061115e03282c727e90b9e2d98f19008a02ec4499043102e0b9c747806508ae146429d80ad20620b0c31993731fed115e0328045051a1d9439e8797138a270c8df89272786405c2a780ad01560b0c7fb91f1285e4dea173c5b31e3202ec4499043102e011414687650e7a040471e8e3f1c820154014853f27fa5104c558ff7138a270c4e38311237e249c4698081049609cc04a82e305ce0b941b08493248e115c45e94270b5216d44a889652b7261ec257901702d206f40b98071044e40c425d854b290a371a2d9c1011c7a39042d98e8f00aa14fc0918e01281d16ce146873d00ca00fc2d9901700c64a9482483352782159481893db13824c529edd031051a405c031873d254a412405388871fee4f369ed9050a78300fc05682c31fee221c818938d8c664dce441904c8b67) (q (ReplayFast.packedGroup 6 0x14c04c8fcd28e65444a478ff700de41340dd98c30e860244468919709c2164c2ca904305523c6204cc2fd1f46009c80482b1204a14cc03d838f1fee475c7a998c3013226d482182b3279a41221c7c027201214cc0dd829524350bf615890250eee08d471f812f1faa01ccb838ff72a220c441c78fcd0a06405c9489031038e0bf401390090a6600ac0288121322a025478c88cf0082237c98f80208a0738fc03995111f9a3f547fb87772e0e0e3c013900905624094299802b00f608d402b93073186024ca0d88d0856301e43bb802720120ac47478a910ad2154c81890173176015c7ea97071fee0e3c928904d0e96140c3d242b180f21934803856d25c240c432598ba80f301e41589051098e4cbc8aa454988ae140e41e905088af009c8049451295e40c4966904c8563009c804807928e63f3481282b12b6a381c0278069202e3a3c29084ff12fe465cb1c90430e9220d4ae342b1804e402403c94731f9a1d1c01b8fd51f46115c74782b10a32156c80b8061280613fa22bc07928e63f3417e90250133048401390090a660cbc82480990567164cb708813273501e63bb802720123fdc03c8e8f0566475c7a98457204a630c2998503071e2d62281c027201214cc028802b1c0e5c1c80b8fa303764c6222bd467056701e47478ff71c7e146415990170aae01dc70390312a220e3c7e691d7004e40243a38e8f038e3d4c02894a285671464013900900f23a3c0158ff70eee13e402b82b32afe56d4b83827f1ea63e8cac981bb08ae630c98c44578ad207b433d8bef178a042459242b3a3ae3fdc03c8e8f071e146422b82b2871f38fc14a8fcd008e508cc29832b071e458a22bc0791d1e015c28c8ff7004e40242b4903109fe25fc4c3919711aa4b34aa0904d291e3f32159ce8f00ae009c804802b31864c4c0494079a08238fca128fcd1f4601e428c856d0ab6409480b806105650bf68eb8f528567009c80484ff12fe465cb708099936a410a03cc03b2749009e04c8e8f00f240ec01393051fc5009e0138079207618d481880991d1e159c159901704ce018c3b782fd0c963e8cc5d84571bc229f405881dd0a0a3fdc4c383b930c50bf603c903b01320b9e1638e8e856702647478e3f2c3201e481d4099804e01e481d863501323f34a3990311fee18fc0a1c885209902660138079207618d48188e3f0566050c80b854d0c7618a41738fa3037a51d404c42e78eea585c84040999ea6009c02480792076050c80b94431fc60a2c31f904d0eea00a4173902527a20264162837d1fed0b9e013804900f240ec0a1901728863f8c02a828b0c7e41340148635206214f4a2a80952092234441691bf123a51b41628ff6828700a40138079207618d4818807b0a56050c143828b052a3f8c7fb91d70eee3f547a993d11f46630c0de8e011b8d050e0138635206214ac02b84f90052050c7d198bb037a608a0a1c2e71fc6009c03c903b0c6a40c47ea8ff70286275a173c027056638fc17390250b4a496a173c029004e18d41739030856700a40138079207618d4818874d009251dc27b90170abe40941598fe305160b9ea5b876f1f462c847a9806d05cd0ace0138079207618d4818804928ee405c31f904d02863fdc01482b31faa3e8c0de91d71c02484a0a1c745005255041be8295292d01e6013863f209a01e4047c881206101e631a8027811e009c7fb8079271a40ea013c0792076009c05ac76307b2405a013c08f00f240ec7bd8e3f016a3f8c15582fd1d1e050c0138fcd00961d6ca229491054a501c130901700de01cc78c82f30a5a3d4c7d19737023a06d42d94143811e02d47f182ab05fa3a3c03c903b0e7a0a642b192c32092140c0a1854b0aba405c81280572549140e03c903b011e0aac17e8e8f05323dec281854911ed050e05a8fe30556023c17e8e8f0ac64b0c824807920760a640a18f1925de410c4088f7b31a215244e2456380f240ec14c8f7b011e01dc03990171f4614b499b88d10a9346fc2d342fd807e15940f194368287050c2da904c828702d47f182ab011e01e481d8f7b1cb6246c47a81430a060bf474745038a320aac296901726924c2c8ba92f11f45050e7bd8e5b1246234c05a8fe302863a3c99b948320a23e8c0d984c7268502d603c903b1ef602d47e6828d0a06050c74780550a92011478c85b5209a396c48d892311a65ff499f90251ea64f0c9b54549816a3f3428181431d1e023c2fc8f190ac6015403c903b051a3dec0478e5b1236248c46997fd204a15742a488928bf302d47e6807920760a3428181431d1e015439e808f1ef616d48268e5b123646fc49389c504e21e5c188880f20a2131cc4a9043102e409438193868b6b18cc04741438286023a281c0b51f9a023c2818e8f0b5f0b0c17e450380f240ec146826700aa14b429f9017204a17242d7891b124e140c13845af8b6a023a2d3ce5b0ac718cc8264549811e38fcb0390430a920b8c1748f1913ca16bc38b93b50b4e18b4a4285168a9301e481d828d1ef600cc13380811236249c13885c90a07172c53e43758e2e13da05ac08f1c7e02d428c862d0c4256c436742fd8a32098e0f180b0816b023c03c903b016a0a4c17e40b580961d6c15b82611c7e098ca1f84bb2a76410ca038f1929164134047807920763dec05a82fd9d1e050e2b292b8816b1ce482880b52906) (ReplayFast.packedGroup 6 0x40920a1c0791d1e047ca149017012e00d47f18027201248a44bf919709be164c2ca904305823c62098cff7023e523c0a14097812e047e03c82e6812f14645484079804e402403c8ff7012e14dc29990312bd2409204bc0791fee00d47f180272012025c08f81311ef6082c7e6874f057e4f82105c0550e8e0a2c9e94131823e025c03c8ff7006a3f8ca398fcd058a20b410581311042410a105c2c50e964f82098c28b004e40243a3867f00aa00ac71f904d259a49cc607897112f606cc0de82e305d2249c4618fa31e32092c097804106e6059c1ab820b041a0c4419983290c8209b42368619076a04c208fc09700f23fdc01a8fe300aa009c804811f20860aa413894730e3e1d2c7e6904d05164b349398c0f12e206f417489271f463c64c7482b284e3412408f90430f62009c804873f006a3f8c3b4809700f23fdc02a802b045e132c71e8e41055251cc7e6828b066241349669273181e25c44bd81bd124e26e4461827104e6211c12583173112253cc3d4331806a3f8c03c8ff7055251cc7e682c52092047c82187b1004e402439f8769045e132c1988723108a1e944dc884112e258e48124331873e610a154c0351fc6025c0139009023e410c39f8f7b140625c4900805527a60a2c7e696b51e3200ac0e1897b11aa024408e8f530246115c812411f812e19fc03c8ff7006a3f8c013811f05163f34a3998cf2f89047e04b80791fee00d47f18055004e402408f8fcd28e63dec9e98743209a0e74be2411f806a3f8c8248769012e01e47fb8055004e40240158e3f0e8e4f4c16288351ef6047c81282a91e3248847a985cb25d2405ca5b8fa303a60cc4171941923fd0cc6036835706ba0c4419884c104e211b44978895130a57ea154c83506120104a2985b106ae491c24d95e101f1047e04b80351fc6015401390090e8e4f4c7bd883500f23fdc162876924323c6418482a92be60d5a04bc0791fee00d47f18055004e402481880971f9a0a2c16295e9204a486478c811f20920deca279017260625cc1889043106a0c241ab437b804e40243a38749208658e42c988130f6206064ba89d10f99047e81880791fee00d47f180971f9a57a481282c5004e4024410882d20861eacb1c8557112625c204bc0791fee40c43a782bf289e405c03c8ff7057e00d47f18055004e4024b5a95e91e32409409185f7101e1eac82884c7240d01e601a8fe300aa009c804802b051e025c03c892f11a62614ad68095206206ec7d19291071d025e04b8fcd004e402428c85210a66405c81287750f4d01e601a8fe3051e01540139009005601e44b8897b11aa56b404a903103763e8c948889280f301e480b80971f9a00d47f1828f00aa009c804802b00f6047c7a982b30b924094c61809306f63e8c388818109c23dec2c982bb2c02410a1bdc0351fc6015414780272012047c03c90170566025c7e6929120624b34826837b1ef64f4c26f873f0b1e410c181931686f70aeca47411f80f2405c04b8fcd004e40242e5902505765ad478c85950062137c82196011ef501e604b8fcd046600d47f1828f00aa009c804802b135252cc9628fa306220ed408f898711aa56b403c8095012640c47bd81b3008e04bc1bd925319a90dee04b8fcd006a3f8c147805500f6630c159856913fd047e01a837a812f025c08f88d105fb465c17e44578b960e3e914901685fb009c52842b39fc6412453e945c8553009c804946f0b1e00d47f1805500564864b1c8f192086010498b95db209251547a9411f806a3f8c02a80272012025c54c8f7b051e00acad698cb20623e8c9489017006a3f8ca0c946d0c6e413204bc0351fc60a3c02a8027201200ac28c85210a6e14cc80b9031204a1dd494885cb10823e8ca3883b9209a51b448d892704da172453e4035855e00d203cc52130fd00d6013900900f23dec08f8e8f012e00d47e691d710823d4c02882a91fee518454c42a9812e210401a8fcd0552047c74780791ef63f542a494af1f4625dc826812d11e6570201ac035023e3a3c8eb96b51ea6047478c4035812e0aa408f8e8f004e402403c8f7b006a1ddc8eb88411ea6014415988d1232e46fc22b8ff705fa52947e642fd852a50c2159c84128c20242158c0772821025e03c8f7b004e402408f8e8f204a14cc15982b11fee025c7e682a9006a475cb5a8f531e3201442ca80911f762342159d1d731850ac608f8e8f1faa3e8c0298027201214cc15480791ef600d404888d1232e4ebc82682b11e325c9ca4a8fcc8563009c9bb90088553047c74780791ef607040da8ff71faa3e8a08fc027201201e47bd80351c7e50940348fcd2b6a0c441548f1923ae3d4c05b8ff5204a165408f939d20920ac407282e92086576428c855b15ae405a158c5950e8e237446d89d512ea5f0495490430a325762154c0690562475c15442b18ada579a154cf530072409415482b1202e156c1de42b19f46016401390091c7e50947e687470eee5c7c1da806900f23dec27c851b056640c42b7916f056202ba159d8bb13f90ac603c8f7b0eee07a4158856f252a4132154c039004e402471f94251f9a1d1c3bb971f00d201e47bd9393202e146c154928a8563009c804851b275e0aa64b8920125d602669ce904880f301e432680991d1e401c9709031208262ea04cc2b1204a009c8048e3f00f600ac29982fd1f46))) (q (ReplayFast.packedGroup 6 0xc60139009006a40ec0308e8f005602bc812803111a2465cb05982526f2163c8218f1920a20c2441c87e88063024c7fb8035004e018403c80af0aea40948048e8f005600c481d873b31aa45cc7a98fa3016601547f182350f060cb4b838099054641247e68761132e20542ca87971e322714c7491bf23e23dea059c03500f2009c03080af0aea15ec74780931fee402481d91731f4619ac0158031204a63547a980952ffa06cc0e08f19145e4bf2049c03500f2009c03080af0aea40948048e8f005600c481d80b50262050c4e289c7232e234cb05982526f2024c2c790431e3217b405998c282870184747803500f2009c0578575026202d48129009006240ec9bf88152092608401a8079004e0184057857520123a3c015803101261754c6140af80c23a3c0139009006a40ecc1080611d1e00c403c80352076009c80480af0aa2172c283850b20623d4c028933513de3dec0d981bd26da3e8a057c0272012018474780352076405c02b933d303a25fa04cc051244d01860188027201200d481d873b015e410c0309025102e164c8b6803520761d943b080991fc501860188079006a40ec0138061201102be1868fcd028641249ce8fe3015e00d481d80790302413444090310ab20e3a0c0c8270f6a009c80480310ea246243f182e30b1e46320a1c02720120c347e68031006a40ec39d8761211200d481d8027201200c403c8815204a01862b5932d206100c603c80352076009c0189043030241240a18e8f00c22054812856b0985050e1058fe3050e00d481d8e3f05360a647fb81851f990186018904304163f8c03c8287006a40ec013900900d2050c7e682971fee130c2ac856b03c6405c81289cb1e324aa4c4589711ea64804196933d2bde01847d141438062050a105c035041640ea0c0c035207606047f1820b85260a34747830d1f9906061438035207638fc1068185273a3f3414c8e8e80630a1c03c8027201200d481d873b00623f8c149828d05223a3c7e68ff7098600f40f185590ad6270480b90251ea6205c2c98fe1311625fc78c9197060249c4272839b1ef500c603c8027201200d481d80311f9a0a6474784c3273a15ac82483a3204900c603c820d050e009c804803520761cec71f820b2586412440887b1054a010c78c80310b320602106c03520763fdc1c887d084170a1c01a903b004e402471f8011000e01bc03480771ea63a3c80b829b1fee5114105830105e63c64b9b820d0061082ea22825d04c20e2438b8719237209fc17083cc830b1d54181953b04be0024003839507120a0c8dc872105c20f3413e40b3804e402401a903b2bb601049c28f7a80f301e47478027201200d481d981d0165047e01a903b0ec24652059c0791d1e00d481d8027201225fc4ec80b3050e0a6c14982990f221e247fb8fe31f9a047c71f8e0728ae0c4419782ff072a41244a387f70f62410a059c92911a201e47478027201200d481d873b016640c41e48881110e405c8268ff720a20f64263813113de4f4c0d981bd1ef63e8c1cf934908763f8c1da8272826301540298fe326923e8a059c8d1004e402403c8e8f0056414405981b3012a015402980571fc63e8c8299016823f53dc80b40b5806a02d481d40b3938a23440139009006a40ec39d80b30f2e1d8c3b09017023e4122059c8d1004e402403c8e8f006a40ec40787870166405c08f9049102a409438186ab0cd63e8c8b984bd1fed047e013900900f23a3c0158035207617547a998d523ed02ce4bf8027201201e4a7b8e8e80f300d481d80791fc60ab49ce80b32062221c7fb88a723920f4cb4a40b380f23f8c1538fcd055a01a49918f7b016604c47fb40b380f23f8c1568262811f0ef41568e0728d20cac98583b50f064d947a991750c9a01a411a803520764ef43358f7b1f4604b402c92b91fee56cc0db836d030a008447b803d237e47c47e6407980f23f3401a903b023e0a447fb80b3209a4ae4047411f80f23f3408f8143861a410a08fc0791f9a047c80b82b931f1047e0139009006a40ec3b2873b278a01e47e6803d006a40ec0139009102e409415c946b0162405c056811f232e00c478c8301276a415c9f9825c823f018c4bf933c80f300d481d8765004e40241468079202e0bf44e2937f023e410c40b8811268d047e01a903b051a047c6884131806a40ec013900912f247c208fc03520761d941468079202e01ac17e89c5023e41343a8802720124dfc407892905864c847fb903126023e8c33581d927de50d43558721007246ac3f1411f804e402401a903b1102395c44190311ef63fdc1619322815f009c8048097a83625fa03cc027201200dc01a903b051a1cec03c82c31fee025c4bf8987237e24c412583ff2589025e01a903b00c64cf203cc063004e402401a903b267a00dc146876512fe261c4c291bf1262271c04094b326fe0b8c188880f06ad00d601a8fe3015e3f3404b80791d1e009c804949512e2480408f855b071d047e08f8a90815f025c08f80791d1e009c804874f007a50a480b8131206215bc0a18f7b0416078c05980af0f5241340328771275e3d4c106d2af2091082e03c8e8f026240c494c8fa30ade52d404b811f006a3f8c7fb83f1077233fc3d5834f083636ba0a1c0791d1e04c4818856f023e077c058413182863deca398130828701e474781431fea) (q (ReplayFast.packedGroup 6 0x3403c44a7801a309a22bc00d31d10f9600698f087bf0034c8d43d9801a65521e9c00d094d003e006800e879b0034ca843c9801a655a1dec00d32b10dbe006836e87730034c5c43a3801a4f721cfc00d1ac90e760068df887370034751414d801a05321cac00d3005067e006819e831b00340c64391801a4d9a1c7c00d1f110e260068ea486f70034b654355801a201a198c00d29e10cb600687fa86570034b4f4103801a040a194c00d1b090c5e0069338861b00349294305801a59fa17fc00d13790bf6006964685cf0034a8c42e5801a573a170c00d2b410b0600691a6857700343ed42b3801a46a2158c00d2a110ab60068994855300344d942a7801a1cca010c00d00410a96a4a874728390a6602f92c8852f2964364982c851700cc2d4428388ea1b54341975e84e321a401342378c0a48e211ac0c115b108ce34891e4841b4164106908705163baa106c299051a3a9a098d1e9228a44aa06ac4651149032e20a926a803f29348c1905b052641aa00dd12b02de5bfa00ac7ff2af5003611b8015098a12fc00681f722f9003611b8015097e131400681f922f9003650e80d5046e0d3c065800d003603d400a8843105e20fc263835106921cb4393871f0e624a841528a8f2d76102452b401581aa08dc1a78349143a1cb4393871f046a0034398801b052e4a8415280cb002a03d400f813114ae5ab4af841319c12083425d84d6803f032c11a8a6d14de29241418a74802b287406a8237069e032c14b87310e3e1cb41a4872725420a941a88235090204c4a97801502125ee453a40158e621c7c3968727254208d4006801504662ad4561801f147e09c4aea80ac826308d41198f3f1e7a04c41448af2854b0d4454b429781aa5fac11b428381b209a47824271846a3f9413489f109a62aea120c5f12c9508e68a1994c846f287411b8b0b01aa09045658271204e1ffc11c4271846a3f9406a883113e2412c54b8347158a0c647aa80ff3029098e241906284832c2c571883f1072210c1208b0304c617ac2f88af92cfa2bb2131c683046a08ccaee96bd20360fdc2028411083a2a5c3e78ad3159e290c0ec8aa08483210c41c882f107e08d41198a8304723f5c80f8fc120425af454b8347069a2b14556831905d223acc0d42398bd617c457c97bb15d908de06a88a901aa2b8c375952f0d99082e454952e83c323fc9eb41438dba1c2436e88430e0d03565888a1d01aa2b8c0f0820b14ca1b3423a86d50bea5d5c0a1420b81aa2b8c0f084a9143a1cb438f800d046e0054119801b03ee5c348be8acf08de121c3f28aad0472032c569848d06c20fe425889651162082a11cc0d503c212a40fb917d090e11bc11b801b002a0034b868a1d15c62b3c208871f0e622184556872d0fca08cc06584b712ca08e451c8ff1329e3dda11ccacf15a60d84571848d0822294c13182e504720902131cae3159e10441198fbd04732b3421d420b9c863f3c72394d72089078606a8ae3158a123c1ac8a1d0472078410581f9095629ac8db92b1090e0c1c53297792c622be436f830484172c2c5628ae315ba2a1a0f0c0d506b22b145718a1d0e5a1c9c38f87310472078489e81f7090e44fc18492b114d62be41aa8a87254217b40848f4d1e8e204430087a31e95050e1148a8681ab287439687270e3e1cc424f80d508fe0d045358ac52542050c54340d5893e035454b8a1d04162c2c2fa823504662ab41ab8263150e1b9c0658ad3092a09c4080961f233e01ec2638b0684e308d411b97b681ab28741058b0b0bea1cb4393871f0e6208cc1a2834b158a1f94556826325422a1c551810901a9098e0fc8899236e1204080993914c9082e10581f709022262106d98109ad082e50e88ad1c8a082c23f889884172994006801b155a03d451441858db254d20c0c6010fd9050e08481319c1e45f208fc6a92d4102d652c97f48167185c34b8678815f06fc0dd8e8481333d545138f1a812750249ec408fa4b613d4aeb4079a34e46ba030c4f51bb101663c9808b0a8d012e1f283df08d9011e71487750e9e0aeca1480471d06012c1588ffd00b23f5ca39948f00aa3fac811828f24a2513480d405985763ff43a78f711c5250a40238e8305623f5c02a8061289e522c80d9023038601649394061a8523a0c714804705623f5c02a96b52fba285c2e08f711fd607041478061317a2f5a023c74f0eea513402380790097012c5194061a0363ff40309273204501e6323806185763ff480d942900f201847eb4079a8523a0c02a8ffd2036523c7b885370eea01e44bd88d500b24cea03cc74f2e864b8c80f40619d0600ac29b96b51c5201dca8891d71ee23d1cc7a81c300a2024446891972e8626d480f4059850e1dd43a787a5107e409a01ac12d00b222ca018c059016e22ea013c027201200d481d80310a32147c29885390a6a405c8128e8f20620184047946b1ea1018601a903b004e402401885391d1e14c4812851f202e0184a358fcc80c301847fb80310a32009c8048035207614c4812851f202e047c29a90310a723a3c03c81d903be3e8c7bd91f11236249ca17808f1fc501e60308ff7006214640139009006a40ec29890250a3e405c08f85391d1e01ac29a9031011e3f8c98780ab1ef6002c8f8891b124e50bc7d1866b0b9645fa030c0352076009c80480310a723a3c29a85af2061) (ReplayFast.packedGroup 6 0x187442949798d361f6a4bbc873207125d627884f307be226419598352d0925ce24797788fb71b7c3ed49718a0e160c2fd85d692bb02fc010495b9162041a0e4c1c9112924762fd96f88393072453349198c2e57542c1982d08ae47b2480c0e901de008231dc5130ced07260e4863b11f31a0c582463b91ea19fc47c94e109da18ec0ca818b0042185c37081f70d9e02fcab648f98d1a2bba31dd4e102ae5cb43ab81f7253e53cc31d81e68f071b840d082e105661e0a47ac6911489169630485a491d71b8427248df8c2e1b840fb82252a364ccc17048d18dc2185c46848dd818e5b2246dc69b206507260c081c91619226e34c9286889321cc46d88588393299c0e4889b0891088e30b84ab05c25a1411185d50cf9226e36981f70f27585c57d444983921124533445187ee1014208841d15aa2b44bf38a448893226c572818108a22a2437388bb0892391c20288b12a3a2b52228c89b15ca060426684ab32464ad45228451083a22c422486bb0f2619b4b38489b895a132c45d889a8f2722ec54484cd201e141c40a44cb899613347238e2f1c46389c455854b16261e4c3c78aee91b7173c33e48d18d3219120e4c1c91609230e45188a70ffe22c245ed039116122ee26884cf03e61b9c4c9475b889649ba228d3a30cda19cc877420f882212da0e4ca670392114450f8afb02ae060458686d30dca17ac26584cf0eb61bcc4d6898d0b3a03745578487041d1d6e0c08b0d0da61b942f584cb099e031c3ad483dafca2c4a228c1c9107a6204aa688950dca07dc50f8ae5155e11cc2288ad5117a470c30d88ba917b2b940c092932dee2b1c997963510e20aecbff48bb95ca060407788bb2dee2b1a45dc80d062e55ecb1a483d8f9e2a223e8c49d0205114626884cd0fa107260e48a448893134426786f508a226ac225844912b907260e48171107a2a2245ac1f70b062bf42ff9177113322648e1445189a2133c358845108a6264a3adc6f5328216721dbc3b70789072644a8a6703921d6c44dca89108a2b923adc895099a1344372875b0cb5226630d830c8eb7267c33cc96d2c59072626684d10dca196c4ce89af133e240448c81f30cf2087c229875b0da2299c10e8a1f15ca4ecc09d81c902421be244ac1811619224e159925c910704ec0b0814f039605a4195484789460f22422c481093a0f2241ec169256920d613483c68303060457288ad0db21c2c38491e3315e171426584cd1ff6389490b48318b861892414c6dd276607dc8f188ad2a6a28242e28624900f04ecc7647fb8996133c06d86d70b391ede05887ab1d0d1e660848ada8e8f124c0b781090e8d1d6e26884cd0eb51e4e26584cd0f310dee34b954e82871a940a1418183020dec57d4181830219fcaa74181aa9e1edc3c987fb0f1e54b40c084ab102a201a40bd7950f4520568db85d526bd201e26584cd201e3fec8089795134d1ede35286970f6d07860f08bbc8ff754b458947f790e255aa3edc583238a185c0fe81fb0fb6065428994f28fb70b0401084f30c851f460bf965f2396196a3e7d8970f9b12ac0814747a97204a21bdc37b0e8e2c4a3dac4f7161d1d1e302874724710f4e243913d01ce12e407683d28e8f1a943e681810f6a28dc5128747140d1ed634b87cf0f6a1f3433f87d114c219e456c8a4a8fa306045778a1f0e8f179c3a347cf86f622a458947cd84161ed23dbca45160a19e454447b586f62c4a3d3c03f00d602aa1bdc7b50f26132c266878f06f6291420e86930a865aa44c5437b8f261ed41bd87a70f1e1244aaf8ad1082246b455787c92c7a5b4c40f479383022bba33cc6e90cf2472c8fd437b8f26299c54487b703022bbc2f286dd099a1f345578487227a039c8d696450972490c50f82b3148a0dec033808900ea3a023e6c4cb0f92167c06e8a1e8f6f2a243c98a67132224f40078aaf0f9208a45638e11143d003e36e8487227a039c25c80ed0956003a3dac1810bca2bba3d3c79314cd1e667118e2725a238ca3c9c18115de17943a38a1e8f131b74243913d08ae12e23c1c4ed2b3d1cc60d187308c3f0d9c21394f489df141c33b96c1295a187430f88292f160cb4277830c8eb716a44cd865a8eab1b7438547478996133caa286d729951bee37d82a68e8718049b7473f93e62232399c0e901de01ac010473190e64772396c3d90c8a1d5cacf4727af26225c943471f90e619ea388c101228d1c3e2c382c08d9b22b438446a9901a590233cc4d1099a05c432d464b88fa488a31dc77f2b0118b63a3853729450be66068163090a492c17c83a88c5302145d645f98d22327a2fbc6f92b0e56722e0c6e1056619222dad8c71bd116ce06d8a8d229116c68c88e528b5f124ca9845a9899e13444ad45a7861a176c9b08225101242022d2c4e70d4e1b7c0ab9543052e4e8430d8619057603a41f287990af516567fa8e848b27101420583ff17ed159e03891388ac70a244be409780c6147404b876a8ab7067c2d142a5806e0a92174c8c7126a23a43c880872b3a107ca7c82e90541155e0fb8e550d9d154624098508a9b0c349f245498bfa49a2281c6530c9e3e9a10acb9d1b41059e010816701ce0852272c48724691386230918089bf17f49a544d780c6282c91444d38bea5632261cfa71f5a193c7d544c18f6a5b6225ec03900ca48cc158979080f31d443db82a6801b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x602504c4cf1b060f5c1b18bab1152123c60d8def0aae060663a8475096a25a447485830bfa06045048d51018e26ec50587c12df2377a267c4cf1ba528d606380d92c461f7c6a844cf86c6133c1eb43b78c0e377a190c3b70436218c48a9143113e25144b187ef06410ede248840302de086c48a8913228625144a88963076d27be24f882913fe31d21ebc3d71ba628d466b8c1b1756379c1b189ef0922379cbbc8c752ad212a46f785ed147235443f480dd06361f244b28969127223a4463880d2ece57ac0938a15103e0b3468e81011bbe1e1420e955d0c02428251cc4a903ee124424382d508da0d7c51c8dbf22ce36a455b896911d22034997833f07ce347419e80872da128e62488403225605bc4b1894d2ef527be66b8d830212006c6df8491094a107425b896911d227c46f78adb13de03746a849efaef231d420e84b712d223a436e89ef15b5006e248801a946f55a46c14a3597560d8c6f383d71ba6269c518c97318ea46dc95a87891aa203744dd87c9156637ba1ebcde707ae28c2519c0fb0fd26402518ccd706c62eac24f88ad105231d44ff919f1b0527fe06d810913fe2b6ca898dee93ff04244f2c8e511ce2fc448284472c410f5e6f38363175607e41de849d27ca628c63a80db115a1de478d80fb017603dc23f922b07ae1322337c1ad1f4204bc9ae45a78db6160c33784de87471b6c2fe880d272e3f2c1d143d38dba0f4a2abc4ab0b0607e436d855713fe5e94480935c830307e42c185fd0db6282436780f101d6186c44c85a713ca008201ac181006900c60c080309173060445c471583021c52517c18130ad289e0c09140800b060400248c183022302459c1811165257e0c0895e937306044dc48bf830222fa45bc181116d28962438390943f18848e14a1d8f1e223a50bc0892ec106168f193e50b9a0612196c60b0db607e43ef97ff2a4603c4278889925260cb4b204a1581126232505c0892fe128260fc91c30c36160c2fe91ab23da13cc2d34a07a9b2280e0fb89ff8b061894aa749fd894a27c6454951293df031c27249e58a1615224ebd3eb0c360c5a4ead6b901f2491c9c049d3a01627463818ffe8e8f02242f98746933f160c0fb80f32d8e496c8d5436386c637b24cdd6cf306e35224c9c48709560f2241ec49330f50d8e41e8bab1336306c4cf8dd306c6264a45ac0f3300d0d8e6e98c1b0ffe17e42f58de70dc622d4abd432186c60c823fec48f059e1ff4b1e49c981de224a4cdc99f175620f460d8dd318ea264c5d591b70202266c6a88343183612ac36a8d83091e0754c9f8da893375644c9c8905133625946c189c5891e606a4dfc36129dd267e4cf8dec937b139c3558d08936b13c42df49b3ad4e453a4cfcbab107a306cbf28def0bea5a944d689b1120a23a48db81010252021c68e89b31b5252ac4cf49b386963544ac894db18e9269e1148d82933f211463a499b8bd65d146f3483d907a37b2486c4032d3520f641e8bab121a335c6e99635099a0d0c6a844cd89221b9c239981b32c6258c2668de6932b040400a49939bde17d42fc490d9756335c6e98d830dce5bdc23a847118ea536c6d448f99e2e30c241ec83d1bd923d62638fbc907b20f466b97e506822eac47c8c1b1bde35442fa83451a3a23d447489b12d4923e61a088bb8dce22ea47ad59d2bd6031c8c78de6917731d46f784d31aa12256348958e907b2eacbf28c1b19ae360c6f787fbb29a17d448747938d225a023add54904fa01cc9d843918dba52f425c8041031b128c2ad80bb229904e6bd1915f2a7a055436180e70722168c230813903191cc693c91e88b5348dc3e480e32ca6113cb8a976689a317bcbc144cf8db617f4a9a44cda286537400a44cb915a467a229d22f2a7d024e12e94c901251146c84964c8393253449f848d04d2274a0c0c5a9236e114444a81810d0628543468ae91336132c56f867f0b5207e40e481150232044455f875b058225cc57a85fb113203c4c2744518b5212acaca85a903f2585c0c0867f0e62225434884cb039228d45188a3b080a1234cb68a0688973bfc8e2418189962b940e48475112a112c3728181099616a425588c303f22c144398ad52ea2259448287930392551450f444b8302132c2d484ab1186218c0e488950daa07c426884cd099e264c37a8453089626ac57286b1133211444ca422387b2088a2fcc41d0bf11d6e0e488950daa2afc553913b142916a62d48a888d83129443988c2899716a454486c1112a593c47c84ca8d83225452286910b522a24265c1f9112a072426586e5160a287cbf58b130bea1be44d6898d0ff61e4a265c1c9112a1b540f884d1099e132c4c945a98392225436a85a911761b040e488950daa16a43ad88ba8d83132c57245a98cfe225437385a908a6112c3608b050c2e1a443468a4515de615456a883d14e6087a41ec8950dce072436a8911228624144b189ab040e081452386f7018e04ec57285e1309e20f2360c683112916a644a8683039207c426784d1112a1b5437386c112da2c142d484750922114425945a9839207c444a86d50dce23d458286170b5226b433f8ae50d1a2bbcc16883d95f6593441e48f5839207c444a86e70daa133c26886c1121a04ecac28ad102ba23d24cdc8950d221a0c51e4997900a129a4cad6931609262e23a97329307129443688a690a7) (q (ReplayFast.packedGroup 6 0x143e24386e12c8a2604c40869b29c2055cb968a7509d6085c0738a3b23ba53cc92b850f149926063709645090e1bac32694db248612e42728167009e144c3ee88b1101e1ffca8e843b0b263fcc7f487670a0a26044ed87f50f620c247f847dda3d62a0c2c9c5930fb927fe301850713fd208e4d59143329a33122c9c59310452a1e0d2819d00412a0e8f58932904710742088bf487eb4a741fa47dd8b262ff420b8d8a8faf12ac3eb87dd07b2129c411968494fb1a445914a7988022c7253aca7529c12936243815513ee2932468d59f24aa234253ad5052e590fd61b383f48fb31f843ec82a694e7657c37c4a6f84aa0ec2412c82520aa650c8594a6d8df2561c0954a6b9dc23d7408e8f3094cf13c4b5f4a658be2645a530d7cf0ced295e33f86b094a711c4c3a4a51936e25b4ae84a3b832a28ea526c2171323039c4c84a4b80d661c2524d2ab1fb1291605594352d2d290e20494ee947b5404aab872a9477062c01041478316051c0f44a318d4228c251bd22f08d928c601083e52ac927fe93181952d8127be1fc8b54934f01c40104725890e1c92277c60309dd114e0a7845305650ca6a2f83288d7f1afca9145098a1257da387c8bf125d0a5eb798a59052e415c387499b88ea2f3a41dc83b204d26460768020927b1f242d048bb82d216e2457c24f15cd21d623985f50da603743e488af2c9a1ae42d0899112da24f443a48af88e626b44db893912da21d63fe844f3035213e53c95908ffb03743e482ee8fd7021c20981cc8f8f0b5ca9f4615a4ce3db22d3c0db2b1113a6b518729072913363c587c7103d0e8e3f887c3103508261f3884f305506060c385a2819306045d580c91aa2034c26683a3115e31d41048a36874713a426680d30302169c63a83a31bce1a9454e45a7899a082c06944e981a62acc266c0d303022b345d584cd18ea03246a88def01b228cc6f34209915a0364274820919ae27bc5278de6841355646d4877910c6478c3f798a322ae05a41048dbe899b0604aa68dd30302034caaf8da90dba37bc0648d51082212dc4b488c7099a047c3f58ddf1bce1f24a5844cd81920d62069c0d32fca37b45d58def0bea03246a885a718ea1b544f588bb020213322d3c1812a9a034a274c101021213368db8cd681a737b46e980d3175603246a884e904521332274c0c91aa22eac27484cd899a335a274cd83019235440c09157256a46dc11a8dbf02d204046d484050ffa5d742dc40d381922eac0698180865b5f0c09540d39aa237b46e98def1476123cc0d896312ca25a48a1890511d26534ac88cd718ea1f3c8db8de70202603a064c18117560cb4064847f093e478c456877910520d3c1a0834b29765a8caab8c751bde360c68e93e11b7e4ab43c88269109e293c72692b11bce036c78e40c981920cb41058c7501a60e8ca968de68747335c6e984752ad2360c24788a9175655144ff8905094a2594c948dbe81a70cb455980c99ba637bc0648181065a46b463a84751756034c6f3822919ae65144b28905101a4cbcb2084df0202045c3bf91470a2e1ab450880c7074646ac2d3887509d2493a069d77918c61244080991119ad03266e98bab03020cb46f78d83133631d423a861519ae04242478b010366451cca297790d5a258c4b289691bce450c48288e9118e086c1028a11027604b406380c901a653343e089a70be6466c6ef49a78252207ca7c807f0f1e22e24cdc61519ae0424247955f227a44fc6d480c71bce11c456d96c50969185695a91b70f1231d423a848f146212d46f389690c2a231c6ef88150be61e3c40e87ef09bd0f6e23c8206865b0cb41a7832d068637b45d58dd31b060f6c66b86e7133631d423a96f693372eac6f68dd31b060f6c66b844d227e379a226d94d228626ac373844c87b70f6c6f3913f18ea11d46f686d5065a1f7c6c1848f096a25944829729040d0f6e6c18bab07b625cc63a43db94120602196c99b068237b45d5832d227e31d436a8def0bea360c1ed83d719ad0f6e0c0899b1b060d2c8ab8d1d1b7e1f4c134840907b63f424cdc32d1bda2eac6f785f51ba6269c51e858f05c6266a4d3cded134e0cb251eccd715ee44fc63a49a79756374c6f78d830b06123c2fa913f18ea1b5423a84b512ca25ac4828961040e1be4063966d18fd0cb66f68bab065a335c0c08de7134e37bc51e83411b0528f637386d31e150cb611481811756379c4d3834b1a3a37b46f785f51b060cb463a80db22ae46dc6df954904d23c147eb87cd0602173401c8a232eda5a124d3cded0da637bc2fa8dd3134e335cb128109147758d46c149a7934e25cc5048c749473019c0d84a35915a5342505c4052409282625581031283121c4a04975a386186c94984ab12e9232e480918e8f8b218c46144e3895264fa267c5f12b190f6e26383db09c50f2e134831f07961fbc43187c4876f2c1c1db97d487af1b9c465994c865b12741968180876f1d3cbcb432d8206054c07697e083030d8c1eb81810bfa160c997880d0bae5904038877f0c0e145a0c0c18107ae293c1b1418186c622a46c18bab0302335c08484cf07ae306c1b18def083a12dc4b488e9142e0eda0c0ca0906c6360c26783d717560604305963f0eaa31d430581f90db628d419691c31aa218844dd87c12a4506065048d83099e0f5c60d8363175637bc24785fd0eaa) (ReplayFast.packedGroup 6 0x2aa062c2d701892c2e033806b29e509be42c887304dd2c1e283867b2f922c1644b97ce960717749b08b01912e19f257dc5dd0bb2225c97f4af9a59e1912579d28f32e22bca57ac50727924a1a0cdc5a303360c32579d86b034d2bc62fa8dea95df14443b885d695db59ac57682912e112bb67e282891fb52ba62fd87d92df11b0e3ec86c295cb40747f582911fad2b7e93b8e6b1cfa07147424add8e2e4fa256ac6cb10a12b4681482911fb12aeec7a830124ea2af444e8a911fd6406c0e38e8287c3119c16b83e0955b1b4c60a4aa1a33a5524a80827d2aae4d32548cbcd07ae2eea53cc0672f412146428846c94cf1b4c6bf49ef8bea17ac6be49e1833a48bc02548db8bea17ac68a48d588f231aa442c59308763d023edc5410a6a3af2019c4911c16653200ec01d048a00ca04cccc5329a35ca019c09900662e62023c04720790e0e3f7989881330e0c8cf80988d87120c8b543e995760c5a1cfc6c32cb50e0e00e86eb018222c2123c0c10705026604c869b073e091c3ed951d069a0fa23edc01d0182091e9078e452c2e0264907869909f9026604c87db048d208e0ae982e8133091c411801d073e03042c7837305c640cc5ff89cd09ce0264c174823848e0e7c00e82e3241e40cc8f58bff07d214642738287049e402c6078fce848f007412282468c73492418743e9887e3fe4bc68a7916ad091e30b839f003a193437588b109fa1464283928707d25f2480c833b247e25fc4c38fe5237e23541ad837305c60a1c1278fcf1fba091c61b900b0e7a3a449dd903c8a1f217c53343a78c2e19d403a91dc873f0074019824589061ffc060993f32f221641a6889f08c221ac1cf825710be0ec4b5583aa806700cc37588b1070502661d3900b24123f3a019c7dd0dd6143c4118617003a0dcc171864d116213f428c86990a0e5f241f4901901320cec4bf91bf06b60a1c12786391f9e46bc12280331ef9208e37588b101fe46dc70d85f50bd637aa3eec6eb2c691f5e43198768ddb1dd433d46438bea17ac638463d8ffe25c22dac68d18d913fe43983f084ff1b5463540478a3e406200ec50f09fe011c34c827f15aa180c34c86172f92246428398df03462b744c0843b0b262a445688a7d001213b443385711fce617c419801c84ff13fc023869915aa011c34c86170a0e19d4be484ff0c0614641a198df034648fc56e89810876164c7e88ad10bd63fa4914802309da25fc9c58fe6808f011c5cc85b509fe1bb413f804709fe299431e864309fd09fe023850f0b6a13fc376967714ca0d0c3468cbb1ada1b9c41186f6808f143c13f80470b6a13fca8e8c25169e1b9c24886f5136e25b455095d1148e2cc213fc5b509fe09fc376c5830fbe17fcbff83431aed09fe27f804704fe18f4321c84311b61f7231ed01b0d3654744c042e78b0617fc2eb427f8dd62b8a023c0470d1a2e82023c4ff068613fc02385ff2a3a143c56f827f069a10e4c42427f89fe210c023c5b509fe0d0c02385830fbe35dc8e8404789fe0d0c28785b52cee2b7c02384710dda409a023c50f09fe547431e87ff0b6a2b7c23886ed2042011c435886f05ce0d3480f827f08723f5c7f58c7d081a0fe44f09624808f54743ff867f0c2e4774b3880270cea190c22c84632f9a011c9a946ed8dda17ac6ba85f11109011e0238aac8c87065430b85db26c6162c51d800d0c8600fc02298f48c7b10ec31e45b583f2585c27f850f15b21ffca8e87d7236e5a140808115022216d44f78ae50d360b04421834d087207bc03d973d30be00fc5408b9314ca29ca4f7c5b509fe143c8db8111022a547456c81f92c2e210c1a689ef15a71a345c849ef887219fc0808a650c7a0b040f7807b0252239c482868d15a516d627f87ff2d0a143c8db8111022a04040fc96172a3a1f5c56c89ef15ca1a6c1608843069a10e40f7807b2e7a617c01f8a8117521bac2da8a7295cb2a4433692b493df13fc3ff968510c6143c8db8111022a04040fc96172a3a0d0c56c8843069a2b944f784b712c62d845c7971116f52b9656f867f02021bac1a684390c7a0b040f7807b08225a64571c5eb0b6918f631e85931fd52b7e3468d9f18b225cc6ad4addab362b5e21d85931ff127fe35089fe95ab1ffc30197930b16141c2ee96c100da0d0c08d4ad39bb631b47298da295a3180c28384ef05c22b160889310910b5bdc66344ff8c9a185c90787dd0d3613fc28c8507250e5f240cb903320321f6c19d897f232e2b144424acf89da15da442d19f10d60f641ef82bd22525314827888511023fe48aa903c958b146439a84eb20164b2c9458e9103a23df227fc7dd0d361f6c27e44d7807e4dd21f4c507203214641da92872f920fa47f2876f09ae4af41888f6e89fb1bac562433b89fe48a427e805d1fca1d9c7aa833b20952b2e3758e452c2e2b12563c47516752b165cd97d095872b0c562851f323d2b1680885391d012b0e7fd90010a5a39fa55fc0ff0956618255dc1fb2eed2ad601f804903cd2abe2c185d7272e0f7a556c87d20390266cb8806d00ce0262553c2d51e012a865c48b7d168a2a7624895d095072a0cb6349ef953a27bc5a94a9d881a10045be4a99ae7e2c7a54bc41d2cad2a4621d85931fd92a3e3ff860324752a3618c8fd89513121c25c4a8383ee1b8c079858315e129368ce82cb06b526062c9843b1fd5))) (q (ReplayFast.packedGroup 6 0x7f42c5830303be1efc95041358f5604d218fc4c700390a26bca87a51fea1d3c3a48afb243a18e209ac6eb1736183c572402f826a2c4c30b801d08fe127c8f588a504b2132439a843d1c8a2b2c1b994db0512217c8e18699154a13ac0178647079a2bca187c499325d0a2623f849f287e132213ecaa50c1d077e1798257248904d658981351c0e007451e885910e61df4b8392b2826b185c00e849f16260144263827d026a0edc33f8bff16164a1c28380a90ae6225c91d95ba826b127c26383b70162141c0ef856b0ade2bb409a806500ce2c0a0efc0b10a0e3fb40ef8fd915f60a24ba5803d1f850bd65508e0710b21df4b838b0084fb01445b0424d91ae28da04ec6171135014600e83411626014412689712baa141c2fd801d069e09f4b27833b013a4924c03427d9626014412695d504fa5d2c078980684fb2c4c028824d12e2141c2fd801d069e09f2028c01d069e0144565424d803a093402891e0851b3f641468fc284fb1a6418f42698ede1412126c24d0baa1734028801d08fe0d2c134964f061e09f4032921d2bc64bd421584310976075c17a430f803a0d3c1a5824d0b9a1754134830f06771a8418f4269803a014423f8269258d0c3e02884fc84d3007425d824d06964a741a785cd00a211fc8f588a304b210f439a8257061e208496b826900ca27044e5803b2b5109a651f8268861f014400e834b069e09a421e8373144601944e5802e84d3236c8134259893e265a126c01d04d20934028847f093e47ac451880507b2539c12c986d2a9639149224259aa7e01448f5801d093e0d3c23f830f04b2095c51d8e4505ea13f2187d53f00a247ac00e849f069e11fc18787530992552c72284fd03a60bd64288cd884d301448f5826905ea00741a7805127ca2bcc55284fc85eb0144402801d093e228c1ec847f069647ac65b82570e6a0dcc00e834f005d09a6a6d801d069601448f5849f08fe32da126c463049a0bd416b846704d1074e0eb81d3009a28ea134c051003a0d3c23f84c91e3613f47aa811d1d2207740eb955507c90936134837305e60bd416c8463003a0d3c02891eb094e1cd4017c2e30c9a3c6c7e784fd005e1464283824d2032246c900833a84df47ac550426988c600741a5805108fe47ac65b419b8d22307a028c01d068200740cd964f110e484413485cd020201443508b1308fe131c25f98a72b8a47bc23684bf098e180c350964f0bc209bc3958aa110de235c43383b70ada2bb418182571b49292630b8af9250d27760cb8aa4910f0074263805104d217ec301819b0d421bac5838195031616563508617250e225cbb4858b07ca0b040f7419b84d20144301819a835f21cc542419b84d2007425f84c700a22c4c0cd81af0b9a1cac42c9241076e01942b9c56d026a2bb22b5c56b0ad25f520efcfed1fb22b441478594835f066c0288269003a12fc2638b13035e2a8442c92c3034a2a920d7c3b70ad615b4576813500ce2c1a0cdc05104d2007426385e1162615cc0cd82690b9a014442c8cd51549066e589959b003a12fc2d1805104d21784263857303361734080872b0cda2f743488a731fda06bc0b281de8ae7141c28c864d27ca22742b98a910c2e1a6455286751fda403c91f840b14911c7e0cb871e84df065c1374867913a2a940b4905d191515ce3488a90863f15e42b9874d241509a600e834f13ba219c0328b13110e04040288507003a131c55d8b212c9e492493187ef157a601c2f585f513de3344ca68915128a0c7c13498551b712af657294a115792c860328887279e02a409a8e99007e2bb4acd8abd164262dc4b84b218bd617d460989ef2e2e36e255ecfd7316a3faa55dc01d098e2774433806500f62c4c443810100a2141c28c8abd2c9e49249318abb201a3f5c5398feb25f6225c0134abd80ca14649e780a9026a00fc01d941f1577601c46d4887aa92566c4434867803a12fc0288b130d32219a4eecb2100a1219e283857910ce5e5497948879c0e4a7403792628fc303f461e41df8816105c6784051962600740ef805104fb5e1cb2780b080a31bac00e834f00a2183c0ef85cd1f9604042f08b130f56131c395885924820f64bea87e112f263ccac480c70dbe13c4abb41df8dd600741a780510c1e2c4c0ef89790161077e00e86eb069e01443078979003a4f94375834f00a2183c2f08b130f56131c17196171c3a37dc718829b2c2a227418095ed1522385c7108089181d0146589801d069e1eac2638051164a3fac80e88870d36406a028cb1300a20074263834f097e077cbc381010f5609f45cd8abd076e3964b0b427d9fd64074741829b113a2a440dd808920ba32020efc7ab003a593cbd285a32b3602c413e97d5157a63cc7f5901d203619b443f802680a32c4c00e834f0f56131c32693e500a202c45928abb03b2077c7cc8f7113ba4e74bf149dda03a3fac7eb8ae513b92aee80e8abb1fd52c9600e834f12f22e6a55dc88720350146263834f0f5663d41809275157a4074184901f0e6e3f041718e83288e47fc49188d31e8e014444e8abb03660254c6483d70f1e33b255dc7ab31ea0c0493a889d157a3f047418309203e40747f58abb16be2a4440881c1037602248108f711f324ff444b88090c6e5c1cb574b23a4862642590c5070d322bea589c34b00392c4642c88732f612c3630b95bb1616) (q (ReplayFast.packedGroup 6 0xbc1c180dd13b217dc1e6c34519150e0e00e81c5193908ce5a781c5803a1b4c01786e7038a17ac37b89ab136e450c4b691e90f260f341198a690da61b9c2f586f71362231c47489ad131a1bac1c14a698bd661742fc8d38879b1b9c8f4802f095225dc1e68491156e0c6cc9f8d2a8f271b9c36981c50bd61bdc4d888c711d226b44c6802f0dd60ce43c98383005e00740e2985d0dce1b4c2f586f71356450c8f48d3a8f270ce4119c6d30dce17ac37b985d14d1071600e86d3005e2a3c2f48acb0466007436989770f260712565c5e906722eba547c6e70da61bdc4d5914323d200740178a8f30ba0712119c6e716da08cc5cb41c58dce2e2424881c4951f1b9c36986f71362231c0178339175e2a3c3e494f9068a2d821c1c0dd0f921684093881b0afa0e0a410c4a1244508ce2488232838b2d941198b88837f11d40e288212b5e240c0df9934838b44c423a8821038a56ba560c31b187d2af62d6841324d52aeec2e802e9543231ca7c4a958bd21f24a7c4a91a93a594c69b4a699356450c8f48dc2947f1b9cb244a3d8afa04d250ac7c918f1284eb2980e32e911a3e3478a691429178e2f185eb16d1265e2f185eb17410a8e0b78b8e805f0a8c6bf8997155a265c151802f147e37ac1409677108a243e2fa86ad31ae243c8a441cf8246073a4cbc2a3182a0a8c0178a3f14261a445d49203093e37ac2fa86f9135e23fc66993e50202168cacd958902d2265c6dd4a138d220a8c00e8a3f1752353c6f585f50df226b4482957918e515ae4c2895e85470a8c2f485eb147e2eba151ca3f054615ac51e80dd17e636243e48d890da61bac34896a52b1226b45098101131a1fbc2d0857d2ed128f61518b7a8ad70a8c00e8d2885471b4c0178a3f15220f5c00e8a9515420a8c42289d88547037436983d70df2562408093e51362231c47480dd19ba28f447982a30a0e15aa550c02f147e2a4454a801d0fd203ec5508691183e0a745dc4aa181ba1b4c1eb86f92b1226b44d88101120a231cabc8c2f18f2127c11293ad05461f24b4e83191e3d2a563698a9107ae00745f38c9d1aaa127cb528691136226bc47488ff152a46dc08085a32b36049c0b48d3b132f031c2058996952b2c246244a91803a65d43698a8f175e2ca414e86911676284c3f78859171e5a044228b4e951f00745b744fd8da61bdc4d888e901ba13f2546c6f9135a241451b4a3fafca00ba51ec0dd179228546664a37aca62cea511c0dd20dd27663488bc89397357ca558c50938315a493a4997a2c25f824c5c68d0d222f0a4c0cfeb10fe40724bacf49151a40b207ec0fd185d24663e48be691e71f2464e48db97e6314c07e8d6091ab2024b83489b8d221a345f54885882e64b22b5c7ef04dd13f6b348126826311cc6a7402f8dd61b0427e802f0ad6221444d86ad31ae04c46dd489b8dd61b04017856b110a1a446dd968119a5221e0db8ac0910b00bc60a48678b062ba20e4c4010391214634c8918907712544c544bd897a4a5a02cc5f300b1208636a91a0805f163c01747bf890e2c8a224c6c908911c960fc89748c9710cc39242f988ce0be22adc4990c95128e251855a8f4f11c446a477d8dba047a39bc01d01911cb62a787a68ceb01949e7463987f25e22318c4912e6116562058a94849737f4b42402f8496178c2ca802f0c6218e434886d32a3a3334b408db68c7318c4017824b0bc20036283951d001900be0178631849617a42f58bae8b2b092c2c6c5eb165115ce2f485eb164d08ce23982328adf11d463942bd88060af227ec4fd0ad615bc65e8c071b8a1a3cc6686eb2d021b046d8456f849613f42f18dcc8ad700bc12c44fd9b9e092c27e856b0a0e178437586c1001b1ffc54797532f2644a406186c90a0e2a9434c806d001a1cb433a456d998a5a046da456b849613f4017c6eb0d8200bc56c44fd8bd2375a25dc6d50da6313a253c5f9177d118e4db896d138910f66eb82a31a850f36c6686e70dee26ac8a18c0b23d236d2002c8f300090c7e6e78b991a860c7c6e6433b86323f5a125c6eb0d82092a18fc0dd14290bd60718b6685bf1a4420e960c857b11d4c2642a38f92206a144c473240909be4d697d31361092e12c802f003a1ffc940997910d62b5c1b990270c061ffc825880f10760d4c42082bd208a0a1c81e82a70f621d8439b82530fea3f3c4ec91bf0492092c78d8029276a5e447484259803a0d620efc58d05bd062e14383b6805f00741ac80c1003a0d4c1438359107e210c41788390b2610ec0c5802f01f626047f78ff11fe63c1c39b891f03be0a8c7de402f803a0d64421882f031648ec894843b0b2600bc1a98287107e5ac422c967124820f6439a81df9fde3fac7f997c71fa1062e21d8593003a0d4c1438359107e210c4178839101e062c07d89811fde3fc47f98f070ec2247c3188fbd24be3f9a0c5c02f0ba204d60fb9890805f00741ac80c1003a0d6441788430bba4674ba98593087622147e88feb1fe60c646ba8b76803b00741a08135003a5dbc0174135803a22ac01740518eea19d2017c01d026a11fc24f84c9162609bc45288a3005e52ec028825912f22d8472284fd154a062c0eb81df147d04d600e802f2c9e2c4c028847f0dd6127c30b869b30aa25e417a8b61063e0edc58581350a0e2a9494380a30512062c44b886f10d628c49178aed0b2a) (ReplayFast.packedGroup 6 0x17dc672842f257a198443f8f20863b26b448289ab127e5884221831d1a510e8e2f5958d0ae50546001826f07c25f942b686e50da61a142f586f3135a13f41fa87e901f626c44c4802f0dd6054428c80890f1e151c30786ab09b62a020a8d68510c65f9437286d30d0a17ac37984fd135e231447f89b1118e26ac4cc894d02a234ec0b987930816165432e86612f0a0f1c30987630e7208bc9819229074615aa0a8d68510c65f9437286d30d0a17ac37989ad120a13f44d788c50846054440386b101b6080c79281c114d9054623e8b412d0a5f940fc815110be0c1435887bd01b618bc799415188460d9c23e98ed2daa05442a64807902222243588855100e080a27ec5eb09fa35521fac7e901f624143698a910d610f861f080030bd609bc37583f50fc322c4b7243f58da61cdc34285eb0dca1bcc4d788ff1356253425586eb07ea0d0c11a88c310c6211c6b987370d0a206c3f08db49037362c3c9834d19e51f860b9883c87eb08d436987370d0a17ac3728a8d0de50f8613796cf04de2114bf286d300061cdc34285eb0dca1bcc4d689051356253413783e111b6314cb1082030886111409d8f7905da35aa1f0d7e50da6000c39b86850bd61b9437989af118a23fc4d5894d04de12ac1f083f50d7a1f846308a7d0b2a124c7bc8c3d10aa0d7c50c47e19b861e4c1a58d228d7b11fc5a082d705b2217c42e838e87eb5f9436987370d0a17ac37286f3135a0fd436987370d0a17ac37286f30956317c53e834b0fc10f86bf286d300061cdc34285eb0dca1bcc4d689051356253413784ab01b658841018443088a04ec1f082ed14da021c1a58f791a010bb623f82ec87c31b4c39b86850bd61b9437989ad120a394c1f085a194fa0d2c67d42ed833e108c9f842d788fe067c21193b684df000c13786d30ada1a142f586e50de626bc47f89ab2286331416b971b02e212946b982ed068e64fc6ce87eb1a0d15b601780c884df5f9401780c90ada2a8466e88f30da61a142f586e50de626c446389ad131a26ac4cc849f10361fbc4538863193a03742d0826f0d7a13e432c4aa18da61a142f586e50de626b449c8905135626648a1971b32ce05c4728844f08860404b108aa1101a4cbc431866109f2177cbcd858b15761204b594abb8fd203ec3584aa19b121ff469445f7810e5fa22b6c56d29b60d041a786d30e6e1a142f586e50de626bc47f89ab2286127c2fb8cdd14fa28de1a58c8a8bef1cdc342971b02e235843f5834b19dd15b61a78737093e0d2c1a086d30d0a17ac37286f3135a24144d591430ada5c6ccb38c53088658822b6cc8b14fa3372001c00317310b5e369856c8007000c16b94db0bee2aea3c3c17302e22d122fbc6852fca2ebc2f485f685db1bacb1a8aca80070b5c17680031731073627c8660800721140178bab0da61b9434286f5135e231447f89b1118e26ac4cc9143169e05c40988e512fca2ebccba8aa10bd22e1c997886329f2105cbc28661039a1e1c3c7800285db0b5c369802f17561b9434286f5135a241451b82ec87eb24141f042d785ae0fd45cc42f385e62b9a568c07b076d0fd601783f52d9e00bcbf283f50da62eac34286e50dea26bc46288ff135625345c7817315ae0d2c9d18b6110c6101c1e38ad103992b5e3e9849f0696131c5b092b507a20eda568c2932f090fd65d58b4f0d0a1b4cb408b8e87c336b4a558c7885af2b441f08b98833f093c2418b4105ae12941b381f92e82095c12a8305033e5a141fa8224951f04c466244a3894a64fa1f0ca8f06ce120c252842315760f840fb96d708da0b5c2518aa1169d0f865478abb0906108c1a786d30d0a1b9437a8367094a2a845a78b4107c20d2c17b82f307560ea431b863f150217845d78b6114fb107c53e4aa18da62a82547ca8f15a30d045cc49cb882e2dfa46dc9cb0bd2236a55dc02f17552a3e369802f151e2aec6e98b730262211c5a34acb8da633140988d7295771b4c422802f17562d3c550c13116f52a3e0178bab0da61b9434286f5135a24145c394ab16752a364d689051b3a52ac6354a7d935e23144d888c70f2245e4a94978490430b6c4104a69929a3de250ad3eb0c89284e09d84b293b309dc19e490d96ce594c59a4847890e211a3c9c1730f251ac62b98c488bef2a345b744b38d0a616a1c1caa1136104c624b9966805f05ec60a838302f61ac455d85f7005e1bacb1a890d083a0d0c09884b2921b12342488cb4896712cc4b191431b7658cc66948b989222432443c08714e51ac62fb817b1b9d06fe23a86d50dce12440df86f50d62221c17845f782f617dc60a4793810e101c0e645f7805e08a42fb45f9974e55e46a645f782f6334c2fb817b1bd61e4c2fa86e702f65a944d5914323d217e23c9c17b005e0a0453e968130ba2e2a2fcc02f30ba36ea2fbc339005d16063e48dd68ae7037450a8f12870708a4017417b805e08a40bd42ed965e52745b141c588e648dc2278a1282f705ec0e28bc882f707141c186d30ae61b9c37b89b1118e23a44d6898d127200740178c1f123261742fb94f91652290460180dd323205ec0ba82ed0b42167c09594b10b0200dc45c45f7803a2f9a2c6cc0b06362f9a1c1c02f0dce071419c8977003a163436986f7181626dc4b68be708e65d44601423388e6658a0e2c1c504660e0c2f585f919890e0e11985eb038a)))) (q (q (ReplayFast.packedGroup 6 0xa6c753428fa10e0a3c77547db919a1f6c0fa48cd8a5e14ec29e8ec0916f0b14220487fa0563a240e18f76852742ac75a829320e121967b98f65037a39aa42dced9320e14a47644857a77e3b5a429c04909ed20f6772910f0526420a40dc0750351201e92f82ca8fe728ecac144fd937227b442d414b86da052ca0b41cb827e072c27e83e08f4b24b442d43a188460d9c1d087a52b921dcc54247f188f6551a27ec4fd11f91f0e6ee86ab1f351ef63438a1c8f671a1c52f47a9922e4982048c51901211e4e20e8a7a8e73258c35d98c4851311cc14447118dae0752379c69b03cd1ad61b397128d631b5c4cd42d985b24b6a347c3df114d19e625291cd28c6235445345ad929a268a2bfc54300ae05622b5c4730f9255c449c8965099310449024159916e4c220a4c14902b20082225c3d910a5103634d936885a715fc3f887c305a61eca0a2c405107500160028144880309540104289aa4a37d414443e7a9b62ee21eec5670bb50f2e1e5840123750f2e5e8840d17e90f0e3b996a30f510eee20084ae85b7117416d96b287232ac42068939324d01fe60e955b00fd099e18288a683eb430487e85371db107163c78bd48197032c2d6414da2e2241a03fcc1d029a01fa0afc0db15b644d4729414d983e305459488291772036c0a680fb0fd22464789414d982a2ca44148bb901b622b43bc849f08fe0d045f9814d17924f94c51810102d2132456d834b07ba23945ee8c03127e25341e5414d8212036c4f28ada80ff305460f8c0b183a01fc2528b290bda05345e4815f17ce24640e280dd17720e448a6848502022fec208985882bf057c5f98973144a2ee20afc1f907a6459c5dc8bfb30fa55120a6cc1f165230542f684a5029a2f9c48c847301ba0c6c4dd896512d22fcc49c88e9118e20343fe812729f20b3408089d917b905365948c15183e1244bbc8bb903ee17b4243814d17e604240af80c90dd264cc32a415f8212121c0fb8491094a216443987ef03ea64f4ba384b708e22f741fb8bfb06ce4734a31815f04f227820fac96312d2450c463821b103a05a43c78e4b1821053625282d522ce2034997985d17f60f9c0648471067a1ba438840d790b221cc225407f981601fc60f40cd83560eea03fcc03091a305459485ed2ef22ee403f8bc9095645342d1840502021e24c2c80dd17cd01fe5948c150bda300c246807f17ce246423980dd303626ec4b1896512d22fcc4a6893911d2203499784a90ffa049c43182cd08aa0404202833d04ce0f0a03fcc03091a30545949779177217b4520814d17e6042420284b730b25a64115896312ca25a406380d7019a01fc35b9143127e231c10d9199099a1fcc0ba88bf1182257c432836503ea1c546068bfa829b121c36e8c03091a184c2b5894d101a4cbcca58863080a12dc7df89690202045c4748127018e085c0a69538816705a443980b28c2707dc2438aa68ad7258cb14833f17b915364c8913c87c30f84a4e44fd8d5e23320e7c379039e000c01786eb06c61a142a68dbb09fa2ea46e7840309aa08d46f544fd8dd600bc1b18003039e153427e8dba8a9b0de4a6d86eb005e0d8c34281cf000659dc18f89ad135e241447f8dbb175231cc3c983f50696345a27ec1730d0a184c357843d31ad0de60018379005e03240e78dcf1b4e36ec1bbc36106ed0de62a688450cf10dde2468a5314d2258a177c43d0d5e5a020e7c56b29b61ce4379856b000600bc37580c91b9e073c35889b712da58d43de41cf9b9e073c6e786850dca40e4431868f05de12dc35784fd12c5073e34284a50f7a25944b3896b127223fc4b0831f0df21acc35a8a670502369c2478471082e59c442388631a9e27d4167988906ee0de40e782ea8f7b369c0a88d7e8e731bcc422856a8de715aca6d867885f30d1417c46b18d0a0c7c37c8af105011a3e20b841d1b2d19e6001802f0d1e1ac46f38679005e000c3478de70c261ac66f386b11bd6635c0b886af0d0a1b94140890f0bea299c37c932f13561af643188cc8d630c7c4d788ff0d0a334c0b881311afe2ea42fb83451a2d1a3e001802f2fca379c3098679b1ae633458a8da68ad759dc01780030ad6379c37282ef1b9d184e18f89ab2286334c8fd8dce85df1a44177456bacee000c0178de7063e26b42b5854d18e6241435e83f48ad759dc01780031bce31cc18f89ad120a000c66981311afe0d041fa454dacee00bc0018de7063e26b4482854d293a369a2a6c00318e513f64cc963b0cb910f624a8869239d0fd66a7957917510f8609f8e1e878f08f478143a388060f1a18fc6e532b90c7626a8d688007000c369831d0ad90bbe17786f4863b107455442ef8cf226da137c483168105462478ab680070f841378003005e05440648691063a17ac37c89b1118e12ac37588c310c60bbc45880ff0fde10f2177c5eb0df226bc46288ff136223a44d689390dca12ac11a87ff1b3a105c44697851a86215c44195eb1a0e0bbc1a38d7285df350c23b85eb2bd6037457086d3059e0c7c34782eb05de180c51383810ec23e1a18ec6910bd646dc08098db2b110546137884504de08a400197e504de0f842b686e50da61a142f586f3135a03ec3f483a307ea26bc47f89b1118e24144d58999129a12ac37584fd02a21fbc35880db2c42111c2218445063a3de440e8f0d30c2172430781690a32) (q (ReplayFast.packedGroup 6 0xb5c5028b7885af215c5bd42ad93f2223a11ac1651ac20ab411a816505ad0bce37c85f518a2654c6c042d797e6073c375965506c6154412886850dca07e43758c5332a626ac4d7899911fe231416b862b1ad50b5e36f88fd1ed61654308813b10aa0b5c367425196f63624694825118a50ab60b280b51ae5000e5f480031add08d6bf28165016a08d46ac41918e4661220b2c165016a0644179801d055a2dfc5d5834b16a6455c95a834f16fa05a45c282ed8d060bb2156c2f30322059405a8a090e6e1b941568d9d0696455c8db92b50202061c1bc86d50fa20dac2fa86f732e626ac4d8807b11d2049c06380db02b60bec6c7832319e90bee25581f90b061c9436f9293009a16fc1b882fa86d7364c67c831590d20c5438e42f382ca2e1c0c88165016a0ab4179836b2c9e46dc064810118be0f442fa99391a6d0f463728a051a690de662e8c5518661a0c1e8436b9a5a315c6cd86d50bea5cec4f542f38322059405a954d1b390ab60b280b52fca36720c8c165170e05945fd819102ca02d4156873709560bcc1b583791b5a17d42d0439b8b0624721bcd7e505e50daeca98c5e85e706440b280b5055a1cdc34286eb18ae654c95a89af02d223fc2fb8cf3069a366c2fa87e0855b0bcc89f8378832305945c3816517f60ab40e7816503f21bacb0b83630dca1a140c842ad816a059415682f3908a2fda156c16506f215440b280b51b3909462fa884e8323317cac78d3682d746dc255968b02d644ccb42416582ca648c12881910956032437292b502d246dc08091570fa610c409c834b069e120c0fc87d107360954b9082f310aa5a9c42f979707be5a1443187290d060ab436a95a315da26ac4d78999118a197444486111a461e3c8e18d110fc61a9cbb942ad8d060dac61e8791055a31821b5cdc318761024191873e832309440b2823532461bac0ae819109065ce425588c311625a8c07f91b707be0c341b5885d14dd0646241842703210c8e434831484a3059425588f30862455caa591b70fa622ac1ab87d107360944050950305960c8c0f743d18f220ab2176c79105d90b5e364885082cb12ac2d3847d046a221c00e92b52f4a0d2c0b489b302ca2eac9e38b17164e1e4417682d716390bb64348409106a255444742d78846067c17682d70cf20e8431b9041050a3a5a156c86908120c54a8a4165a36e044495a83d105da059415643d193660d2c95a801d046a0f4449f89190fa612ac5ee96e5098e0eda44cc1f9113126ce00e81f9039e160c31581cf09561b7c6de462b85da18ac16b499b8812542a315c62b238523f60b988690cb9221e2d3888711fa2ca2443c235236e536c080899b17ce2ee460f88578bea64e2217cc6118f2102c2fa8691110e29cc61e8089085e215c636499b8b4e23f611a91b7256a04444d988fd133526ce23e8423055a0d5c128816527e1266e0e7893fa36e4ad40fc922b113123f6b2a81ce90af17ec7f5432784a60c9a428c6df137a19222d3c0b5046a23cc00e80c90d0646dc08094db10a2073c58f8bb7180e24642d34851846a07e437588b101fe236c404929310cd16be3418ca0862b253449f84091f8e0c542d7480baa6e0d5a3dcc5f5321e56422c4c5fb10a22a92111c4f309e2088a277cda700062fea231d4db17650c76348868317dd0a0e23194e28323067c9f840b5816a35840c880b516f5064605a94db095a1bac11a88b1032231442fa96e4832323f439b8683090607e425584ad0dd608d445880ff1012230c00e89b30daa58bc4d689b7120a25b48988a112e8e291c09d80c703220a0c1fb842706390a0e573824f19dd0646b7288db300e27ba05ac283170e0a0c05a87370322121c10984ef136e25b425b841d17f50646372848f0d06164462f40b5850612b4375927d327a258c4b5899912c202d42559923256a230c064816910c61b9434198392b4502d614180b5095a49f4c9e896b12c213bc064819106b113bead194e30da617845fd88571b4d0646017863d0dc62bf205ac283095a49f4c9e896b12c21bac05a84ef116203fc0c88ac918ba3a3469a419189561224375867f0d0603240c886c1236e05ac2ea8ad50ced13be256927d327a25ac4b084ef18be1be42f585f10daa44ecb178d2f1a6218f406444ef8956544c33f86830d1a03240c884ef18b234bc405913a816b0a0c256848903f21bac1ac84ab256a46dc46183e308da5a2c3dc8589133602d40e7499b976a3a345f0495f984a16448f28473165d24b634180c8923317d42f58c12921f00e492c4283a9b60a0a457c9612b450a0e457848f1676243c1418736922f1a0c2c8490f83f2123c59d8c2516de271491b896b17522584ad188d5ac2e0322457c8d529fa22ba472c657203122be46a88fd0e6e00743728483091e12b40fc86eb02ba1a0c2c884ab046a230c4588c7901fe135440483f7083626cc4578c3c91ab536c25686eb11aa23f400e91b7046a22c407f96e511b617342e988e50c8523f625688f3846a0d62472d6f923da1f7cc4a48db8dd62124355903291ab235439b86e508ea1b54247868323c9235623a86d50dd6123c25a913b12d6258446a836317c658ba46ad655005d233636a847515d5215e2c1996532a6368c62f98072df222d406387c1137634da413c7db10ad0a4e005800703610a46413883901fd0a3e149828f0522) (ReplayFast.packedGroup 6 0xbbc0aa80c1027202d418743638daa2ee2187c30f06f22f22187c64d06c60c3ca71436386c61be21bcc9ab22865c6c5944363983e17d4594430f983217d49e342dd82aa030405a8bc918060b5eb2f817f228626aca7195a30d5e1bbc21e416588fa0c3a0aac0c1033604e405a868508fa0b5c24b817102621abc8e7886302ca12641b3842302aa1d6416e950e82cb0b5c09886d529b60594630431f9b8617d45c742ef88461264bed42d7afca0b5a16ec85d07110b5e16b82dd0846337423e834b0742322c20f95ca85bb1a14a6d825085af19340d58cb902e6102c15ccfa5098e3e4a0cdc0b5027203040cd82b905ae2f2434182dd0daa0f9a16ec48f05e205fc2518c0285af302c15cc19b018204e405a82b9091e0b5c09894e52286258c4e2961d113a536c1a682ee85af0ae4a6d8259063e26dc4b6961d05ae0d3464542d7b0de0ae6662813129b609fa0cdc0c1027202d40cd82b91816536c24786e50d0616445dc42b98d0a0b5c15c82dd037e47ec8a18c7913562b2459d42dd8d0a1b942478591185d0b5e15c827f151d0ae689f81ce8337030409c80b529b6066c605848f320612d44b5896117721b54ad1419ba9b6066c36a825904fe312424b829d85ba47ea0cdc131063e26dc4b6986f198905ee15c93f082ab04ec24b86e50c9a04c40b886af302e473c1fb886328c6471c8e640c181920304bf2813903361b4c0bd836b0dce0554129c01d048a26b4b268bae848b241459d965316dd05ee0cd8139016a055400e8c2f193a0a7466e41558182066c2c7817b0e6e54f48af86c5016a10c4b8786eb2ed24f9c9da815503ee11f424f861f25ee278c1ab8897004e5a9c1ef825330660b2c0538b9b0c1e26020cdc24503365f6406042458336091406082d70272553400e967717521b9c8a483d71e2a244432189050bf10b5e4bc819a848f2cec78a8c78833709140608139048e066a151c5830bfe0b9ca2485110576588a0cdc49f003a202c263802f0b12585c23494db003a11f41ab8327033621644398389100a0b5a0cdc36305462ffc78a819a86c71b546128bb9021210ba18ed82f07262732151c49724060bc41518b28848b02d4122897919a5094666e8b4f193a1ee46174245816a0914123c02f003a17fc2de9616848b00741228c9d19ba2d3c2fa8bc9109e30ba122ca0d005d0306064831d06f204e41238251016a09141b1873732061b4c1b5926f0d1a03ec01780c10ffe3c6c4ff8b36848b0c741bc824704a20d8c122802f2cee15bc09c84970dce0edc8a18221225e04040b4815d0d36185c94f886b0ffe5d5c2f083aa876f258c4e28d4e87574d8c198885f0c890de612398cd063a04e46e78b9906d717ac1eb431d816a04e41288247063a334c1b18c2f31fa091464e4363a9fa00ba18ec0b51989091e123825105e71ffcc9f80c101aa0b9c44f84a525262132177cbe7037e3122123c24704a10b5e42e844a84b31b546174257993a03645a7425184b2032209cc0031ac100b61b3864a8007000c05a802d2fca32943738d8902721a0c3468d831af6208caa68d7f18a6114439b8d28827332946c486e7086211f45bd85f50df226ac4d889af2286231c462813918a6563c69487372cbe35ac128824f0d6909466c4847d19de1e44a7c87c106ce19e4431888910aa0eac16c8257060904e624f81552fc2031c9f98d7f22be1b440fb85f50df226c447489ad127210c4095807b03ca05a41789919089e110c6b587fd06ce4ac4694402d800602d409c8ca51ae61a0c3468d831af600b462988f916f500b630b882313ee07dc3708c0d2a8600749da86cf09da2572002c02d000908ee3418d70827302d40018ca50dce35cc24894fd027108d60bf843c8273164462940039ac202d400197e502722fcc65282350476007418e873702e20d2c12882f316f509464d788ff16f617dc677423b84a22fca11ad65917e6329437381f708fa1bac3488c0d02c6031c506836302e205946b583670846156cc7693f10eb20b3442e823b046a1abc5bd8d890bea5a944d586bd071108d637386f532ce26b4221893905d634a20b2c1710d220bba09cc1cf17e5000e05a81390006073c5df8b1911f2118a09cc0b502ca04e436f87df003a08d4b3188da846b03040b24139846a04e4a6d82d70bc2160c36f993f018235dc2329033143e16ea16bc6f9136e25b46b99903096a124425341398cfe226c09c860901921b7c2738617139a1434287885d05761bea11ac003039e2efc58c8bdf04662fb20b2c3590e6e04e400e86eb06b60a1c12788b111b640cc7e78519054a402c273855d039e2fb481385eb163104e6326831c816b059405a823502723564b278d5d05ae312c36a95a3135e2314341836b0696339c8ab834f1aae357c434899a86d702d40b2823502723564b278d5d16e2349416b8c4b0daa564417dc905135a568a16bc0b502ca08d409c954d1ab104e617d8d73093a593c064843105ae0d2c09c834f2df61d6c25d8c530dca12748db810116f627bc37b9973136201ec47483b7024e036c67542d786d61274aa5964f019246dc455810105ad0daea6d8c5285f735cc24e954b2c9e03242189157256a22ac3e982fb06960dac6b48ced0d061024c5883b686d74fcc62991b702021f4c37286d516f633bc2fa8ad132e50bee8db810127e6314c16bcd290dca))) (q (ReplayFast.packedGroup 6 0x14375849b00865534bf287d1236e03ec0818511009a2e6c142404d82b613b4051804d0a1e15ea142c49b00865f94aa687d12c9e0324375800501f646dc08185110d06406a081c04304525f940b587d10016126c8db91570956001437586a72eaa183c5cd810308ca131481341038dd6183c5cd91b7095607e400293a32d0a13142e9846d0c5e0dc438d93a731cd010e24d84ab03f200142b6967110c61434c5486e102ae03248ab8229236e4ad4bd2956d02060a1489986e52d4604440b492970086011492b85c10c8e1844364867f2eaa19741ce8395133a5e54afb89af1d260b2c2f084a68a1b12ac2b69671000a12248db811908cb12acaca84ab03f24ad48ab818708c90afe35384ed01461434026857b057e07aa2b6c22906b1144608a81110582183c2e584ed01462b3c026850f83de0afc286c4ed0c8e5324026449b893607e494998372bca12ac00291570dbe4c941c3816b0977131423644a7913a1bc224dc7cf03f2585c36f84ab03f2001437598370e4a4c94949861b0912230c1ac8485802a17fc232952310e20aea1bfc37f111111aeba691a288cb1ca446b97de889716c437b42978d4e0a5a221c3ff10d21ef221ec1690b5910be36a841127050f462088c98871354344b1438398f217d459d417f83f6186c99241758f9217a41c186f0800b05fc1b98175016a0014617837302ea02d400280c10d060e24372958f169d0e261b98175016a3274002c37302ea0304341800482ff53f40cd4005833653f4002817f06e605d4001849701821b9413f99032dee257a002c19b29fa0dcc0ba80c10dca1bd44db896d135a2414001849705e205dcadb810d021605fc0cd81b3071227146358ce9264e2b84002438986e6066c0d98c49245a08141038aab000905fe1b9817501821a0c1b9819b2a9a05d4060800302fe10f436a8497184a5c6c0848915228625144d592610df21fbc2fa91e1115631e20bfc37302ea030437286f5135e23144d689050006125c17881692406066c23e954d02fe53a4538885510c62dbc59d88892fca594c9938baf07ea031c3c79807174105fe24b82f102fe480c5c7436998c20b5c63a43398d06379a197cdd305ae36d218ec4912cc905d618e817485bb0b74630431d868a0cba187c48d197108d65a585a9169905d6a6d830f02ea0c740cd8339019227dc346823517410ce63418174861f536c0cd8175063a1bac18783390dce0cbc23e843106d21a0c0648979046a16d4571958c8673066c0ba83d1063a08a4662847d08620da4341868d019208d4666430f833605740ba867f07a20c7403d842f061e11f4218849b06720da4b78976508ce11a41c486830192185cb0b823501f62c2ca3480212b761b14be581010d1a10f43738d450bd665ca21ec6d518910c3e0cd86830d1a03241878d3c885f05d41e8831d0452066c649847d08621a0c3468369019208d464a4339833610f418e430f93ee08d605183e528d20c5caea80fa82eb536c11a83d1063a08a41b9819b036630940ae8b4f0dce1bd44d68905173211f4218976506ce286c5b78b3b171e0c3c1c98495019e037c17895b702ea00d44774235a9b6066c0ae83d1063a08a4217847d08625d941b383390dce112cac78c3d18c2102422186af2cee08d4231c9790191110e63084950dce110a225c6e71892339469d86d508121254221c6f52b6e26ac080894d265e20344318fbe867308a41e8842f06720942217ccc50dce10ba21ec43108fa0d9c0a49764885f31acac78d428847169466643d1895a0cba1d6ca23317e325a18ec19b063a10c419743a1808a54120a4c3672a3e0c7c0a4431d83360c748ac432f8dd6138cb1a431d865e138c33f82290336057434d86a703ca03243d5831d0dca227437a89ab2286322cb2f8d00865f066c1b3951f0942138c1ae847d07420c7c30f814903ca0eb49f8875928121a9c42e93fb06aa2b0c68897d5236a472218fc1fd10410c7693a97d500e606c496e800b28550be645e93a285df24345c942dd971e0c7cac68d3a854b009c7cc86572019066e1b9815509c60dcc0aa86eb2c6a066c1b9834102a9066e0cd837309c60552130c5f50bde2e820d7c6e50191066e16e819b039e2ab42b695a3136e25b45e4858d0336073c55682dd0ada568c4d591431792597c6018423035e12140fb837302aa0be483141af8336073c556856d2b460f444d6419b83360dcc8cf815483370dcc0aa84a90dd606bc33f892d0c2e066c28788b1068a0984bcb84c7054a02c459642a588fa185c287819b09520dcc28c831d139a139c42e83550e5621bc1ec93ed2bf238747188e211c2e2c2cae682a4835f1bac45881af05ba0dcc0aa847d068a131c1b482ef101a4cbc7c78f2915160c5cc1a42ef89521bac406932f1f1e1ca4b5197970fca0e6c35580b1321a5dcc5af8e84835f0dcc0aa94db0dd622c41a281af098e0bbc716961685df12a4375869901621eacb0b880d265e11ac70e8df7307a298c72481011c2a06ec17741af90b20cbc0d743e98b060fa21f3d84713590f5e29390e887a32ca45dc89052b222f9a1dbc06901510eae5d182a6872711ec36a82048713217c42e835486f32414612830f16750bbe1778bb0861f4c9c5b742238c2e07e436f86cf0b0a088a177cbdb162e215c5e542dd86e608a40aa419b8c2e1c4a0aac19b05ba) (q (ReplayFast.packedGroup 6 0x258437b86b90b3a136ca70422b843a02640278043000a334c373972d29c249542398da708225cd4318421d819208ac12086d30439040e3728102843b11cc10e42418456010c0028cb1169e17acb3d423b891e3292115c0991bce11cc04c80430dca08ac669823597525bdc6bf422b809e0264021800519a61f744008da70dca055c37084112bba08ac2f08b5102024cbc9f586a7259e4a120c4c68303110876341926e8313124416541038d06479a04cc04f0dc607dc0218189043a013c0c48099020603242d28b9932d237320c4c04f03ee585c04c8103009e00140648b9932d2055c6e69689234a0e6a04cc04f0dc607dc02180990312087699287ff2a3a1874ba782a2835f07dc34d972d29c260a427992550b0e1fca0c4c0991356450c02786e303ee03243728189264a00543ff82e7020201c4110848b2ce21694b1b41898206126a04cc9ab2286040c02186eb031258d404c418982062e620acc23d082a5caa081c04f02b20624081821d046a16940d7423582b2062408186e7000a1bac93d88b12dee467c694421d892200144db896d24f612d20d7c2411a8d06265b78159809e11cc08186e702b20c6cb7b896312d6450c4b086e70922088408081f72c2e005406486830dd62b24b1a8d8882b3013c0fb96170206013c002831d01921a0c24886e70dc607dc37586f50df21abc2f082d7264a2e1c5c795d1094a258c46191431332218c1108659020213e49b04103809e1b8c0fb8043000a1bac9928b4f020617fc3ff815901921b0430e97010545056621185f102b1040e02781f711aa0014021804f169e040c0acd67b1961040e37185e10bea17c4665815702fe0e6cb44980713f62404402850b2251013e08181590daa062402781af1a85013e0278101020605640c48043198a1b9c07d86d5000a240c4829143135a088410e86f50dee125424b81690cfe17846da8b11029616bc11d831702b60afa0d7d57905dd06260d781590daa040c02781010086160c2ff8cc50dbe25e43ff82e700e208d4bfc811b300e5ffc9cb81fd0faa0e54b38848b031108d63ff82e700e21b7c0bf85ff233e4cbc18b877f09e6145c8fa95230d4e5ae43ea928c835f040c6eb81590206013c0808d4310ae2e620c4c5af2b6d0566635810382060564373804f02021244110914312c661a2081c04302b2013c08080050312040c64b8c8f167e036c72985eb226d040e021815903121b5402780050206095c4828965035e040411a4257aaf21e0211ac23509b2095c1a38c8284af294c36a8295135a1bdc37280c9327254745a24235968632ac2f599388207010c0028103085e08d20c4c043193a010c0c481590daa06bc4b2890504ae28420d7c9c5041e04e20c4c043193a056436a8043031225944b5890512c244c450895790276031c28686f50dee19fc2f0984f169225e41cb80c883130c440c4804302b2013c0808005035e294c2c18803022e4cbc65c887110da21cc17385170576296214ac6d5120a55e45a741af88ea1b545a180d92af2606c9c198b31212113c49d82eb052a0d1c63d418982b21b5402180050312242c276418980860564002848d031213ec2534189800a0fd45a1414b8312052a0acc0df0dce013c08084910442450c4b180052ba22b0206fc043185d013e0218005035e0dc436a804f01be324c5b38d3f1a5a1b9c2f5844a81bf010c0d78371009e03ec0028cc50dce2e6406c958d1dfa29942f598fb1b2e029c0518d0304ba0f1a027c01506e21b540d780430dd6013c6498b671a823c54b1a8d26809f0dc40d7839d0dce013cac784d32b1a17c46e595d51259013e3738005172e2dfc1ac8a0f0daa06cc40684a9265e4be4bcc877f0bc217ec27c86f7172226b44d889af120a262446388c5264e0e4c5698979019e037c09e878f0a2e01342a2804f02b10e761b881af0086330c5a3850d09a50dc663581af808600141b886d508ea0e7447c83d1075a28444828965135a64f42888c97191e32342f58a53035e1bda288c6d511f2010c0029383082232c20d7c1af19210f461b8839d002a010c00284fb07a21436372846287a323e464d85f5000a323c36a83d10ded13ee47c86d512164e0c89d848d08220fd66578ca70272134c0d7d85d035d0e761b886d5000a14343738511073a0fd45b58b63050a1bdc2f085e30ffe5d4c27d43f58a221434248837108ea1b5491b84b512ca24141fa44fbab462eaa1cec5110a1a1b9c00284fb16d62d8c1ce8b6c89f7144428686e706e21b540028543050a1bdc5cd849108ea12d44b19143225e05a4ad184fa8a872e142d48b828a2300541b8850d15ee178497c880d06b1143e0028b868a1b010c5a744ed9686129e36a8411096e25e44b588af17550dc6021800506e203ec59d84a709da11cccb18c7289f72a9406444ed987e2ae462144a7985230841d685eb1e363c3443a884318590dc60028b3b06e2124400a84a7188e30fc2fa8471096a25ac4b094e308c5129e373847306365bdc4b58961094e005437c8ac90bc2314440692f8894f25e449643719676010c0028c23002a30b41e883711591126e0218cc488cb52c43c785990a86195c27d8715111106560ca863a87730ee4322439d850a59321b8c0430d0625e461542cb8dce479a142c49114a1040e6578c8f195616a4611404d882a2074a94888e8087) (ReplayFast.packedGroup 6 0x49c080819302ba10c423f849f27e2052c0828255245e00840fe855a80b3007406483930bea5f9408686d51e2a042c65884310dca1bdc4d6890513622624463868302ba050422288e91356253423f849f02fe016406380f101d6049c0108101020a064e65c8869148628da082c36703260fbc08283ea828358841038cd3018e01662c186df300e33343c7881f0f8216fc19b84db049e0164645410d985e091cca68aa32cee450c0639807135665a4636410b8bea007406486e5093e1b5478a86f7135a26c44d78905118e231472983db19a6031c2c186df300e333426884430f1e1fbc65c881f114e3f2c4c187c110e226d415340e583460074064839316762d3c61281a301ca2e1c2188497003a032423f849f05ae1a0c5c795b705e20d9c080816907de0fac0ae810586ce0ea43ac824f060a381c26082d881cb11e424b8a1b003a032417195a305ae1a0c4d589ad136226bc5c795b705e204144828989118e2314215814b0202042c086816902ee04ec0a083db145e22cc06388d901ca17a4169846517421a9c0f587c707c90e4ebf28c7919ba2ebc36a837f8d06480a0d1c37f108a010c1bf80b52fca307c5f38bf317722ca40f882cf08ee215c269959102021aec3728903044a306ca6981a318050dfe02197e507260e5c5f981f7092e1b9c0218c1f16520424ca68f150bea19548a18209018e26acb0b980706fd0e4e021839707262fca1cbc04317910e4e0218363183e0e2e78a8b2886ff212437c4099813213821bccc411a7d0dc604498a0849b49c4a608216830307e424397a512820604126436bb29a042424b87a8863b44dc1ed41a980ce06a217dc5f50bd63342177d80718210b2e0cd8bfa857f055405a8bc08577123c08142658dce124420898ac84bf11c4a8b4149884e052212ec68b11f90036301800c84af17b42d942458cfe1f6a120c471099105fe36f817e84132ab403f41cf8366066a0aac37302a903061b980c080070dcc00141978366073a0bac6e111a1037e34c8a488133119c1044093ac8a114a027c55d2511010e02797e50086024c027954d000a32743738099048226b448282451892394c69b40998126353c0cb80df0dce05d404c86d5009e024c00297e51a8e601c0638d371aaa095c1ed42538d4e139cac283db0276031c12e96890ea211aa0cbc09316dd05d6231804f012605d4bf28d5482eb02641cb89ab228600140498043193a26bc46289ad120a1a0436a878f16de34dcb8d95851a524cbc431837f111d04f6278838e81bf010c0498c9c8133024c027954d1891024e02780df0dce024c09e81750132134cac8958d2b1e17ac48191430d0603245528169032e087c24a97e51b71026602797e501be04f40ba809901921b9c027954d04a62ea204cc68301322ea212ec6a72d1260b430c886082eb04f436a80930b12601c06480c705f64c9a09ec25d009e553459d813d0fd203ec2b98c72827b013caa6800518be024c35380df0b12601c1cd80c906d246941328683085640ba049c0df009e05d404986e71742134cbf28de4819f0b5c5c7409384ba037c3738175099e11ec36a804f2a9a06cc0028baf14362e1c22882610f1e1a345d486f7020a1b7c4d689b1028204f41bc8989118e031c0678093050e097c26d96e92aed024e06f86e702ea133c0028b87175e013c3d58b6101260a1212fc57f0a8d05d60ba825dafca013a0bac04f2a9a31b4027817501be55343468b3b07061be44d59143329a0d1462940938dd6497c4a3825d24e2097ca0094c12992024c003871707161a6c28b8b9b0c1e20920bac04f2a9a001462f87ab187a31e406f86e7009e553400285b5050a497c4a39271298253241c5967702ea31ca06fc04f2fca010c66e804f2a9a010c12c80df05761ae437280c9169e0364ac885f5121225e44c7893d19a50aee2698b4e81bf013caa680de8547585c30742958d3607ba142c791047a554c83542578bea562a115c7ab15d9088611e841511e9062611e8fc11f863f3c26389c0820b1b9c1f386f481331b9c36980e314a9013e0c48d43009e041412b86e701321b4c11580dd0bd61bdc4d6898d0d0608840644099820a19fc02781570dc2062404c80050d061a340648dc50c2e23449434221a9c2136c51e859c820b041411086d30456095c1b585eb0df226bc46289b111d203740c48099000a1bac6b98d9d100212a44618863068e341c20a823f111e37343c286a70c0627547954105836608841158257020a06246eb41058bd61be44d888c7135a263406e87c9152a167cac48a6d099a52c4082425780860624662422b83122e62110c0990312373a082c10529450876a94881c8313026410e8d4f04561b9c10e86d304ae06240648221050a1bdc2f585e313ba2d92110c4710da6124437383f914ae08820c4c4710da6062212bc6d304561b9c10e800516c617ac1b586f72c4a04e44d589b70202450c4b6912f2e8e05a466f8257019264ecc2e8d2a84af0874002822b05ae34ac406842d04ee1384b2142218da6124437383f914a618c44b1896b02d2450c4b082210dee04042f098310bc50906369964d0dee17ac5b6422b843a010c64e421d800a087411586d304821b9c1198b87153a258c4b5914312c244bc37b8169154a265a120c22b0da608740278043000a32c45a780dd0bd6083c4b2896b131a))))) (q (q (q (ReplayFast.packedGroup 6 0x18f46eb403381ca00cc0788bf30006302c2088b290e6e1a0c26a8343183d03c607280330006302c24795d112d625842388b290e6e65a415d8c11041222d41b140338066282400e80c90d0603c420881030daa3094b3b84d518f259ec3ef85f1073631b2081c01d0192040c078403381e2007406484110d0600cc08586d3027a44fc5d484d5068637aa09ec6d5003a03243418411184a13541a18c7882170074064810388222aa2019c41108e21b9408186d30066620411a98d680671b5461282590066314a081c47102060aec2488ca481e3000c0788d730dd603f61a1963481e3000c075801d01921a0c5cc83732406331425580f122ae06041388db481e3000c3418b992406331425581f92b4626b448289ab13321b941b986eb0f4e31ac1038e53018e373c12986df11864c9457e872510c6184445891f50cba05a455f40ebb19a620413f40e581d6000c0218c0b082212dc4b5896101ca2fccc1b802f0412568c60d40e58006010c6058be701d611c4072848f01e200bc1048103183503c60fb88d50006302c2088b29096e25ac4b0828332d217842fa8c110b06307c00ad17711320052075c04317ce2f240018c0b08e209940808a9d12c6450c594800318161bac119994d182a2fcc8cf8015116103960218bb901ca08a4001804318162ca447c8bc881cb000c0218bb906c6302c5948be722762fca026c369185d000e075804d00b2143c00280032fca36b469b85f52d4a26c4174834519f50166021800517f50136026822900050136075804d019203940cb8a0d00b10136078804d0bea039434286f9135e23fc4d88059000603f464e82e9079903f60728417032e1b8cc9284b2809b03c402c80e5032e000c02685e10dc607dc07e8260809b03c40728003093e1a44b5289b1135e231c462834516c21e4402640f180b2039400197e5175e03c40648cdd0dce4cbcc2e88630e62370a078c1970dc607dc00197e50d0a03c437c99650bc2379407ed807101a4c9407789d681e35f9466e81710d0a000c4d788ff068a1fac691405981ca5f9407e80590bea03c207ec0e5032e06cc00197e502160324997880d30ba218c4b8813d131603f209ec6e70e620b72085c0e5032e000c37291f90d0a1be44d59143133230bc0b88e5102024cbc406858310c607342ef40e581ca03ae1a0800281cb03940858043005e032437080ea8217039489f810a826b6174b80410b81ca07dc37188d501d7010c07280032fca2ca460f85f509020dcc1a2824d0086307c5f38bdd0d0608f41428fc10f563fd40c440e580060d040758bc901d603943738b291772134c5f340eb80060d0402140038006065c07581f911aa000c0cb80eb0aa2042c05a81f92fca47e43428c7918a60e0c20b86f9136226bc4c488ff118a04d4636813d0283160c94985fb0a12219a09ec3830df226b449c8c4908ee04f2085c0eb016a000c0fc819711aa47e44228b3a81d703ac09c800303660554bf280f39b5a2e1c3fd8cb081d703ac00197e5003a03248fc8685032e042c07985f50df226ac4d889af2286262447f88c5028230bc20b8135116a33320a0d1f9329a314c20b8a132d8d03ce63c8d8901e63372085c01d019247e45a78b7b167603ce24b96c7082e04ec21a40eb81d6000c0cb97e501e6042c2fa8003032e07dc34884172d4a26ac4d889af2286262447f88c5028234a465282e9153633bc6b584291fd617ec6bd813511a905062fa80032d4a26ac8a18197329a32742c1810508ee17d4b5289ab228665344d788c511fe26c44c489ad1272105c3488135199a04f6c03839b018e549a09ac0892f5a1e3cca387bc82175f94001819701e603ac24081f7093e2dbc5a78b7b08ee07cc37384970d22160c08596a50dea178413086b32df2601c3e080bd018e11b41af949e8217065c2c189ab22865394082c135019103ce6aa8d8919ba2ebc373914906d61a448a187ef1356659437c85831bca1784b8240eb80065f9407580f10bea1a44b52872f04a226ac11c8c5281e32d3c51f8b3a81d7000cbf280599aaa31e466e8baf0dce2252001c003108a068c00e8059000603ac07880c9016a17d43728363177211e437b89ad120a081c0638e531362231c60a86df0b061c94c0385bf18221f04bf740f180b22ca2075c05901cb5f9460f40598006068c50497e50346000c05a91572c9e03241a5805919de36245bd85f51ad61a0ca718791082a21a4156405980065f940d180b522ae0d2cb2780c9236e040402c80e50bea1a0ca719589135626b4063890501d603c41918c611ca636ea078cc3d1ca6345a075c5f50dca1a0ca7189ab133203aa072d2b502d2593c064915701c903ae2c192b502d246dc0fc86df0d9e184430c865d0cb6218c27c96850b9a2aba072cb8f05da2d8202ccc791a46370c36a83148007000c5f981a300b2007406480032fca307c5e48b292e363c548a18209135603cccb482ee80b3000c1b197e5183e2fcc1c58bc8800755340d1801d01921b94bf280590272000c5bd8d8918a632942fa86d50dee26ac4d689b122862414463965f1ca60f6c6b58d7f018e094c6bd85830f1e1b7c268881f0fde1f047e58983027a16fa02cc1a301ca007406486830dca0e4c2fa97e5021a1b5437b89b1118e262447489ad120a26ac4a6810b1e2a32c4218815d0282111402c8cd301b6) (q (ReplayFast.packedGroup 6 0x33741b0886914a6258c4b3894d118a0f142218169199a07a40f380a70871042e114802c8207104437481032b5e18c44b4816911d20cb2081c491171e2dbc8ad95a5139d03fe009802d1b6a541c1148cc4802700b48cf80f3005a004c0ab86a50296084cab6845b08ba0d7407ec4a104ee10b48a883ed225a07bc4808897097a0cf2009c64d03ee121c1588941154e004c08540f3800636acaa68003005a03cc6ea82f922ae4ad443188bb1b8103ce01780f3000600b466d8dd51aa61ba424884112c7a258c4b28969228624e44a488e92cde04044069635068e55ec6908de9047a08fc06e83851bc61b840ab88550d4e180c50a40f381fa00b601680f301fe557c6b040ffaa9a03cc07f8ab314120d6207fc0ff01e6557c0168d9d19621ba4084971b122a450c4748963020644fc93e91468207557c6588d9d02060c6c69b4103aabe369c6588109227a031c1058adb1b5903fe079955f005a2e1a042c003010903ce01680f1819e03ae0018daa819f000c31440b58dd2195202cc2250b46013622c96b0805b00b402c83bd22ae01346b58d7310d211c41fc848d0962258c21e92b480b3000c6c3804d816a00b4559804d005a02d406787cf256a46dc3c4818702d2455c186815326ba031c02c8dc31a7615ac6dd40cfa56a46dc3c4810102d20ef48ab8db51a86124c1b083ff10d211dc16783c5129e254c49c894524c21fbc07f88a91bae1ff43e78dce816b00b405a800308e212b41b99157256a370498d816910d2268c4a8896724090306001895a816b000caa68dd4809b01340169157256a2e3c0b480598712294a026c02d005e0ef45cc402f80062eb2016c02f000600b46c34043891e382cb8d402d805a00be105802e805b000c016848f08e22eb40268cda805f000c017802d194a2dec6c495ab1ad6361c0198471094a10441078969118e1df46bd85f30f1e08743d9402f808600b4238802f00b233741208965127246b43528c9d059e1ff4aa78cd280b3010c016847100660136b8d914312c6252a021c02d08e200bcab684710482259449c80c7235a1a945b795252a9e5fca017c003175a620c66d402daa9a000cad381431ba900760018dd4802b455c5c74005aa4613cc44c4003805a0054017800500060d0c05a4003805e00b42718003005e0014060802c8007010c02c802f000a000c0cd87370dca005409c848f0d06033c2c8801d005a64fc230804d0c9603ac6698c7d0bd65772075c44d05ae36ea067c02f000a1cdc02180cf169d030600e82f280b3005409c802f000a000c39b81cf0205010e01784a3005900be021802f002a02d4c1b84ee808700540178059016900be00a8cb1018203ac021802d002a000c373849101e2032439b802f12ee49f42c98995315903c600a8131092234dc14e8bfa81d700540018139018203ac93e8113327a258c8a1994d196103ae00a81390182010c5c380f101e5010e075804302630d0c01640f1802a04c2075c0150272010c39b80eb091e1b9409e80f1122e308a09ec0150272010c0898131a27e32c42268da6822700545c340eb808600540018b7f01d60dfc654410d8906109c18f814906ce4fc4a8f840082170c5c04c40f397f632c40df8c5e81e32e1c47c8c5e805b00b400187dc81334cbc406809880b35b3c021402d805a073c00a8139016a03ca016c0150272016424780b502160afc02187370dca04345a7802d05f617d489f8917185900b602187370dca03c4aee841b080a322c0168cb8821b02d4658410b802a04e402c80b50226043489f810b175e23e463c410b8e6e04c447c810a82631b9c24789171675043609c81130e6e007408695a30da60a0419c8ac91bd5043609c81130e6e043416589ab136e450c4b6971b2cbe123c25b84b5171e106c23a836716c2192c59d410d821a1b4c6d3410d821a3c545c341138dce00140218be1153e2c6a086c37f1709030600a80031b39016600a8139016a000c02c81cf1b3632a43fd8b7e80b3005409c80b50006030408180588183005400180c10e6e010c5fb410b8bea0432081cc0b01d62e641bf8cc481e330bc5a788cd19b903be6628c0b1ae60dc46e6402f805e007402140e589220c3a019c491047500560898015095600cc20b80e500061bac06488c310c6065c37181f7264a1844255817f0e4a042ca7185e123ea03bc4808899301a0caa00ac0e50066065c00186eb020600cc0cb80150b0611c4078848f05be178420b869101922c545a784d50be233746668d77300d03c66c18b1519490056019801501e20392089c0e5006603c65068196802b00cc20b80e501e2000c0cb8b990956374c0fb86eb0b06470c0bf88c30e4a1844431810b29c665a42f085f51b9a00546eb410b8dca1a440cb81b30dd626ac4d7899911fe231432e8883111a05a442a832b0c8e03bcc0386aa81e3000c0198dd301ca065c662832f094a03c400186eb020705fcb1a983b02260c5c08b89c881e300cc0018cc502e21a443758d730262125c35787c5239d039607880c90066039420781b3032e0dcc00186eb0d82585c21d8e1c81e300cc34880e5081e065c1b9864d23f22c5459d8c2f09aa4ad463c816901e21f7c59d858314b2078463640f1895607e40cb86df00061bac2449837118605fc949872509090396019819700062e64635872f0be247e42fa8dcd0192) (ReplayFast.packedGroup 6 0xd8c1bc80d918c9092e587804922950896030936f00c245340fc85c7042f1b648e241a1a11a424c2908eae82ab179c2f98dea80c3095c37086172e4601842e885c30b9e092a030c61700c219dc33f867d04ae2114370802f01820da4b91858b03f25084c91965500fe0a1400e83d9044a040408a82b3096e25a447481a1061a555422d8217018e491c092834d010e02240aa41a190c613d49aa85c080c3095c42286170dc200bc06083692e46162c0fc9421019e648c0d082b305c212ac46183d914c64b3c03043698a0e2a943018ac50f05095e12b965504890d8e06d80dd1891095e0178257324603c4acd858f00fe08d4079824708f2394c06d8909120a23a44b2915d003a4f940808ada84af033c07582572fca007212bd9230b1e01fc01782292b36095c079840f32d90d268e096ea84bf26fcad2825e86731094c77432f9032165c40e432d8f222244ba3432b864a1494771432586420c8c29d85231d990c8e29f853d07ad0c8642d99070a8214ac86f41c7a05a3fcc0e38e8a863f0f2c9368bf68637140c84b4267894a099a18ac4592ee10c3e35187aa85df0bbc41290550c190bee7cf8e89036a3dda17cc6a323810bce1d88367087d0bc60e38f9a837321940dc81b503863e6a0dcce85037239c2177c82505de14cc28d8ecc85df3b0429390b685db1b1438342e9882e10d216fc1f70c2e1b74367869709564dc416ec5c722990a9e24683ba853745d45ae41cb83961ab41f0419f833e638c137428f808a4ee2129c78f0f22342a110c16f14a61ce431c41e58db2047a025c2b1049a00bc0f2834900960d040f98085020e088407541e58562065a025c349009606be2638175820e00ba025c3490682033c025989f04c1012e1a4802f020e0d040679271128e1314a609401054e012c9a094bf035e05d406c8f12835f3a247f8829b2069012e4a38e3528025304a5f81af04a60a3c0f29567064a012a15dcf6d1cfa6104c2542b1868a09341a282dd05760d2c1a888ad1052293c1588a331afd0b761a583451a510b6e2fe86db0d7e533216bd05726fa1522168c5fd2a9e0b2e2c191d114ba5b0a15fc6db2a450aee1a883451b110ac65bd8c5301b234a2156c49702121ea4b8d42718f5609c471842a7898e07067f88e8903823dda142c28503e90a76067801d082203aa14ad4db017d0a1620e801c8507054c41d80f28503170c367427f840a08043689678847f14d44b789a1047d09de81486512021000e0018ca280ff000c03f421580060852138c0031a3d09960018c16820f000c0834261800661ca12cc0030f19095e0018d6684ab000c5e3425380062f92128c003171909360018d86848f000c6f84245800637a2120c003174908fe00186948477000c6c84239800636ca11ac0031b8108ce0018dd0843b000c6674213800632b2107c0031981082e0018c088413000c6e4420780062fe2101c0031b3107d60018c1c83e7000c6a941e18006352a0e7c00317b107360018d18837f000c67b41af8006338a0d1c003190d066e0018d04832f000c69041938006319a0c4c00318dd061e0018c5a8303000c59c4175800630e20abc0031a2505560018d0c82a7000c66d414b8006378a0a4c47b14ed051e201816f09220424190414398d6036c6e741399d2206d47be40ef8eda0c2a05dc0bb30bd03960018dd50bc204e46e981430bfa18146e78dd701ca33143748b991ae6095c077801318d503960018dd50c0a375c2fe8dcd1ba64cbc8cf87030d0e1e3c81487ab31ba40ac19f80e48287000c3008dd48273000c6ea81390c02373209cccc50272050c0a58147029231ac5cc8dcf01b614646eb878f067e341c3d5808b1e223a1ccb895e68297000c2fe8dd48273000c6628143029231ac6eb85e11baa35cc09c8c0b0d3e052c2fe8dce8297000c5cc8dd50dae036c12b87990d72239c482898d0406167409d84db0db25eaa09ccb9902121d1c09c8a168293000c6eb81470bc22e646ea813d181602240a48d7302121d1c09c81288293000c6ea813d1732302c0448dd70a320cfc3c787b6828f000c6ea860500062e646ea814718d604f460580890db21a5c28c8b0d0bfa1fa40728e88828f000c6ea8d43173207fc06c81430bfa03ec3f480e51e25050e00186051ba904f636e915f017d04e66da88ed10b227a4168408f8022162c04741318f124ad2089c6d701b662ca085c74f1bfd040e035851681ff1744a4240f3800631da00bd8bb002e009a026c0130192565c0269594817f004c06480bf01e603fc0eb81e303ba1b84b968617042655b4a7095bb08b61d5c92a84f72aaa1ccc33d40ff81e6004c06481572e5a55b434d94e10742625c0f388e101d228ea079c01301921a840ab861702ea4a1a05fc013019203fc05f86e10c2e1a6c07940bf802603240fb86a10146051c518972d2ada538405f91d881ff004c0648157052903f6413824501fa07d429990ca81fb14fc5ca40f3ab7606bc53a402d800634ca009d4db2a9a03cc56680f3005a55a4009802d045232c48d680f3005a004c6ce956d186a084c22d86a502ae467c406822924fa12a436e82db0c9a1ba48a3810106ba557407e81572ada4ed49ae81e9186a06c2072cdd71a861f246e74013aa9a03cc0a180f3002603fc36e86a50e0e042c07285e12ada031c109846f235a055c20881031972))) (q (ReplayFast.packedGroup 6 0x23405941498af2090405941478aea0bbc059410d8cc21adc32f40c38186269a066d725021902ce0598dcd02960614066413588f60364abc95250d5a64ac49b40dd827e0ba2066c2510412037463680cd027e2e840a48d47026a0d046bd413584a2082406e8c6d019a527436b8ddb082e04fc666814b092e10d46ef88ad0d2e58aa066cda3019a04d40b240cd829622b46db8ccd028e54ac06680c88413052c456825904a2240c8a1814b199a467c6bd8959041109660c2814a84a3052c456814b028e0c92104d52b1bbd051e51a814a826b22b40a540dd826a052ca6c8a0301b904d6059820901ba17f45418d3d03ee470c308855719762e4409e8c050cc604d434581171ada0424156952923bd045e2c185fd101a4cbc26f85db022e58da09ac25101bb052c09a88ad01b904d60598dcc8263185c99840dd8dba1c2433f81f7016620a43318b910e162294451813d101a17342e2886300fe35b48db86cf19761844333810923be0322059c1350296051c24780b318da459425a896312ca26644828283026230446ed841d0db6096406480dd199a07e42fe91c30e4a548c8fa861104fe1f0406380bd027e0a245088da31a8e1ab4137835084b302cc6368147091e459425a8965120a0a0c6ed837b029504c60a3848f016631b48b284b512ca2414141814b0262553c6ed40dd8166459406e814682631a940a540ddb1062e82059c0dd026a203c0a584ad0262052c09e8c11199a107425b89632286051c8fd80c91742107425b89632286123c0a581090036086c0598db6826346dc0988358828f04d46bd40dd9bca0374a96814a81bb37940a580dd1566333206ec2db02960d3c636813d00fe107409a80dd04b203244548d7b23f624544a284910212051c0218db7088e599c51040dd85b604d406e8dea84b301fc09a814b115209646bd42db82960d3c636813d00fe107409a8baf16ea2acc4548b4905b62e042388221173e36dc8f580c885b70b6c1a7cba1069e36dc09a814b06be25cc4fe8d7886bf0d3c6db814b13fa37aa1a7c475091a10142578965120a55146ed42158d4a01fa09ac135029617f410a4135974208541af834f08e6052c1b0813d18225bd409a80c886c308540a5834f06be12442398c6d101a590448581010d5a451a10ac14b2ad237941af8ddb042a2e821afc22919990d4612e8db6869f351c5d08229029655a41a78c6d199a37940a5899f042a376a1a7c229199a052c5d08491069e0324ca2896312ca450c48296732a8a04043548dda869f052c1a7994512ca2414aa2838d05aa376c36d880d265e590443586c307d10d3e24884ad265e61744318db71b1a291ccb68963129a368c6ed8d0f12f2304216dd4db18d90b5e2fe82db26a20b5cb20432b86b60f4c1ae4325949e01fa191c6ab1bba3fb2190c32322460c848934323864621dc440911a8647449443c9112864321f488c41b9837201fa189c4071b150a9e15384190826080a153c19b081e06fa10ac80f01ba12442568de52ef217b463682a70c1e0a7410a8085017e01fc58a8feb0192617421d42a789225de4636813d00fe107425b896312ca450c4a6893929ca0324c2e932f1b6e218c0b783c508aa0d7c22287fd0c26351a06ecde516b631b425680c10bda1b7409e807f1af610740849859018e03742728d46850758845d04259a3d6051c6db42518b06041211ed1430457258cca2418baff613da051c18b01460944067823d005e012c2638341050e054c0758259046a04241fd97188317028c1288287019e5534017823d085622ac123804b02a603cc07581090f2210540af8fef048a1eac1cd8309300d028e8ab8341069e08f42638251050e1d6c24e818b0fa2028c01e822a84a30d2c0cb423d805e0d3c0834193901e03c2036d2b500da46da0c3c193040611d40c3419388e211e40c9418981f6060478340f1805e062412381f5047a0944078801d046a0dcc05f80f30506054c00e8373017e03cc5298965120a551412297f70c12029cb304283846a541c069823514a625944bc825f920a55141224251847a0d44123423d848e00bc0c481f52fca065c11a8409003a08f40f9808501d602fc21c847101e60a9c4b289052a8a091412882831c3a585c0694251832e0d0c11a824d0fae097a11ec2e3032e08d420480cf01d602fc21c823d01e60364c4e41e180b6249c186418186c606040f0418984a2062411a801d02a6033c07583770625044e0898244862701840694251afca091a0c4c2472fca0c4c0c44239836607fc09f86148313062411c81b304a2021411d840f126506260c48235062705bc24a801d019e100c075836108e22adc45c89630d76253418983c52ec6093214bc58b150e112212ad3b311610906190832506460cac7654207840e105c20a81ce840f06fc20f82068427084c0d1841304a907260c89294831322ac1234113810e02140758471022603cc0c4961d12c625a4474812500c203240e480dd03e507261a1824d108e08d40b981c883130214075840f048e17b4b4c4159ac6a0d0c04280bf01e607cc06c801d01d658d48ab815309220d1c14e8197031258f41c8824512d21f0449a829702b2052a0c4c29d003a062405f80f283131b5c9c141818312090407181808313037406c818886d3092c3da430d8ed24d12112c4ab04490b8634b867684af) (q (ReplayFast.packedGroup 6 0x82c864839d1d8d082e17780b31dc1082674383f51d09080e805902706ee40620e5d00b207a0e8481341879e1e3c241de8f1082a3101c0a8900106ee40420a8c3a1070a3fea069c367064e061a001c01d01e600bc14e8003096e097c4b24003803a00bc14e800330aa032425280d30d4e17ec1cd980701821ffca89957b05fe243c1f640d3894a034c12383ad06a212dc4b48967118e231440e952901b9034e25296710ffe0b9c3fb957a8007000c11480cf000603cc0698153050a46f4248896312ce450c462985d019247ecb39807f0202160c997880d3076176c43182470bf603761a88393111d034e142820b041e080c069985d0465034e34581712ec6072a001c0f3019e000c00e824d03ea03ac95a959b02d2034c10488ff12ce0542001c01d019e03ac07981f50006054c36080dd01a504fe09f81a08813054c0b78234880f40347fe837b2039100e770837f21cd0b460fa84ab13e207d41ff807f080620548db81f90bfa4d2c16887ba880701fc30381f488035f949ef804a84ff01c413f43ff87fe07d2168c5fd0db61c1c50f82d1061246aa1ffc8ad06490bb633396a282270074089819684e70bb413943fd810a02fa1fdd88730210fe60448e90862702541898cfd07fa33ca189d26d06250fb62db83ec87ef3bbc1de8ec687eb0ef473f43ed906603f21f4cee91dde0e2c76a43e79d020de473f4013802603221f2d0c721ca0dfc76f43cba03a0f147fe431b86360f2a1ebced106ee3b721e5ce7f1d0e0dec74043c787564df49d543aba4d24ea42ec40c38db2185ca7980c30d9d0c6e18d900106fe404218dc391078a3fea0bbd64102ee58aa182c22d0ed2016c3d8892912621c549fc42ed924e270c1e64001a93600041e3429f8ec61cec4bf8985232e271c1e685ed07950a360ae833884a70234771423f898608fc84a8657215108fe328831a846f39f47f681bd1f25079673c81211e79073e0458089039d078e48a88e903bb237409241d78dba004ca7680c8819b1284066409184b20d4440f4035806a233c04841cd8aee0f6a0e4c1cd173e068a0c3c3050755060e263835a82ef1d349d3412d84a60d7c68d4043825a010c456817682fb0d445d7417783c6533c021412d846e017e0c381c902fa05dc02181d703c607741fb81b300f609dc7188f7520523e740968393190a017c65f412d8db2634c9b7405f825a5d1c4b48967126a23141ad82a1053e0c4402f818300be04b447b88fb11e224bcae0888b077e64720e4c04303c607242aa92388393010c0f181c902fa63920e4c04303c6158491c417783ca08fc0bb81c9007e010c0eb81e303ba553c36c83d10e120324b9e8b05002d072601f806b015905de11f81e50392010c0f1828d07b605dc035937d2c36553c17680bb0bb50a3611b817d83ca1eaa0bbc23f03ca075c0f183db07e6009c06483d707d2172c0bb8653077a3e520bbc06b015a008c1f9802722ea3e6c7a48fd9051a3c3c0bb817d016e08bc387829887b70f6c808902906f2400211fc23703ca1eac02181e303ba553c1f283e703ba010c0f281e32a9e0f9411b87ab07da40a480082ef047e40721f6c1dd008607940f1954f07ca08dc3d5823f07d30fa41d083bd20350fa67ff83611ff908fe0d981dd03c6193411f804303ae1c04c69423f9c263884718823f1c590f9e819900b077a40f21f2c03f03150f8651096a287b70f6c1c583bd1ff50f6e807837b1ffd08de02181e3046d0f5e81486531f3907960f2804287a31b649cc427786be0d4464441c9827a010a0c3c1d72569010e1e8915707a210ac021801c82b309dc7ce40438392078c1e883d70192054c213842b017e061c01783f70086056412643d78a0e1c7a0e4c3d130aa0722146d17531f20a320e4c3d108560324213802f03c607741c98197094a0d7c81480c1039220b441f864725b222821e8c02f07a206bebf281ae87a3021421c43cd8a321e5a1e5c51909b90f1e28c8500816714dc05943c58a7202ca1dec5350165022e04580b28777179c05943b18d2602ca1d6c5f301650ea629980b2874314c4059439d8a7a02ca1cbc68901650e4e34380b2872314b4059438d8a5602ca1c5c52901650e2629380b2870b149405943838a4602ca1bfc52101650dee28f80b286f3147405943778a3602ca1b8c54101650dae29f80b286c314ec059435f8f2a02ca1a8c78f0165001636f8004813311a404c432d88360cb21a7c8450181050e0a18b9884eb1dbc13a430d83662af202dc05b06190c7e02d830d1256276c18c87690f621fe2113d5c5044d09d603195bd04e9071e454889e82171064207840319e102561e5831f17a5015e02b8e8b0a5614dc80a900510824b4202bce8b050e02cc2b485530f42157c3cd902d038e4054802805724e600ac8238095119e249c900876b004e212c5008fdf021618b47e443418e9a214a177c52f01650b6e89f807e85133a1c80e81211e95005e00b8942811302240594283940e01fa0aac0b3030203ec3f482610c1e0554796427f8eea03fe07f851684df10744e5416581662af422080b102c907be0f78adf00fd04ce09981370373079c0dc40fd81fa15ec05942598bca02ca128c62328e9090603585c3042e145a023c0b3008e402a104c68b1109068604280ea830b61149864165834255d475585272115052e54b8a98811b) (ReplayFast.packedGroup 6 0x3ea6d800f15662114195405982160c4a007c00f00b2064c1a7405980fe2114153800f015e01640318e7d039e0d3c3018feb0242044a031c6752b264f3a02cc8450881003e057800f01da018a007c02f015e063400793b500b2491c46f866e801f003c01740b582463c1a057c8eb00c7211467040598dba016202bc84502a5010609f80f2806f0eb41dd8dea805702bc0208057058a1d3c3a6874b0f3a1e7c14382c7055e00ac76390d920ee4184014946d1236249c90092d321b600dc85e85cb0b924ca405a90d6806f1c5c38d92c5258209a2015c74b0e9e1d34015847308ca03d474e8ed5006e51b403180d281eb103c0ba40d39236249c9008563258a09a477d83b50c9a5a8a015c74b0e9e1d342e585c901ee00ac059904b0b961d2c3a7871701ea034c7f240f59ec23d5c49280f481a7016c0698fce81ef39a42318ea881eb034c05a8fe481a724a48df946d209d02d63b4805b285e3cea057c79f0082015c162874f0e9a1d243a58735050e42c482f9091215a00dc16382af1d7241cc1bf90990b9617247ac8305215d010622180570e921e7488581750e921d3415f80570e961d3c2218fc1058a1e7c39a8287015e393c851908d050a00dc16382af08f23abc83692911f52113c7bf80411236249c14c90a50cd25a8c2288a208083393c12491ff1e460b8c02080fb276a491c07c86dd2272162cab940af8e921d3415f80570e961d3c2218fc10e6a0a1c16382af079602bc124946d23fe3cbc171875501f502be3a784430e9a0f2c3a482bf00ae1e7c143891b1246249c4698ee10416100c83f929125a63edc88696090376476c03f8011000e01c409e80f714d5015e3a78443016a015c381879f058a1d343a58287015e13e406982c7064e246c49383e5055e114a069c0af09f21e7c3a68443058a02d402b8703050902be22182c5016a015c3818feb0e921d3405a80570e060afc3a784431f821bfc456879f058a1d2c1438ffd204638a48068037252209fca368f991e8e248c46980d300fe06ec74182b5015d034e0d9869f027a4b8489c8e8332e2009478640afa5224b84035869f09fe4c3c1d7859280af0b1c3cf82c50e9a119c05a80d30bfa1c04456879f058a1d343a4871700ae38d41eb85c901d607b403f80af1cea02240a5826f10b20a6a075c6712101015e3cf874d058a02d4069846b0b961724157828700ae03ac0aa831f01e905567a180b31cc903d623b8e7a81d70a1c7a482af063e3f62069d239016b1e7c221874d0e921d2c3ce80d3005e02d40758dd92d8605541308105072643fa075c02f0f3a0d2c06040b58f3a1e7c30786df0f3a1e7c30780d308861d343a4874b1162160c2df80c7005e127c32086470c2e010406482b10652054c24b81090169034e07580d30e9a1d243a5879d0f3e183c1769577054607f436581f7069603d4020993085db1b7c30742a38f3a034c3cf82ed0546004c35542ed81d60d143ce879f01a6183c3a687492aee03ac1a59057264a160c1be889723b6199c17685df0d56455cbfc437d805e1e743a480d301d61e7c307874d2aee031c24f824708861e1445387ef0b9a20744f388c906fa093421080612b321aaa210c127073f04240a9437d81d6127c453879d0f3e034c307874d0e9255dc1a593e7264a00bc262846d010a0e1a075c79d1161034e3ce88b108861e1421284430e9a10843ce87490e96034c72e834b073e0982069c74f08863f041be80d301d51086256874f08863f04162874d0e921d2c3cf8717050e427c8619109006e0df4a36892112ae0b1c1578edb20fa0dfc0598421046511e6846909b01663aba22dc4471ff90a168469093058e0a12229c4531d410f9622a806313524b144be83b507ca5a8c3368e7306fe3ec2201c40321910c9e7e083cb064e51b48469093050b0dfc75740d3858a1d3c3a587190e2e5bac0fa8285081611f40698234881f116c20789d288cb119477c447781663f4a239d07b06fe3aa2235c3e71d0a274c1bf900e87cf0f9c059838d1ff5119e7f68e7d01663f9a02bc0572059119686c837f21f1118e75c8ef71df23b1c74e805b006e64120ecc1d908c32a2ca1a445b88b60e3405990bc88b73b541bc8ec688b3172488b426980c609a222ac455217e3af41c690b288ab1154059837f21b9115676483791dad114e83a837f20f111462e78624873f0e7c8e1444f836a0a2a223ce8306fe4032221c79d0f3e110c223844d9bd60eec5d7444b9cfe0e247fd444987523a22223c74d0f3a110c12387490bc20afa221c79f04b20eb42f0874d0e9200bc15f8ba8887b054438183da85e70bcc22044399cfe0e847434435887210d41d483a11d6510e68468eaf078a427221aceab06d6423a217c3a9200110967f582c52039108e20e841f8f9647ea20cce2d1c4202cc1044327864e438c76e837f2189105620a841907160e4477244199d9e0dc487544159dd6443c1c690f088273a44805840f86fe4062203cef521ee0dfc86a43f587da3b9476183bd1dd50fb61f690cd06e243421f6c3c50166443a1ebc3d71d9e3b941bc8ec287af0f5c866838d21710f5e059837f21d50f2e7e09447006e3af2193c32721760e24762432787520f5a17fc3911d050b9e2a586350316145a12fc3cb1d0508ce87f90e127de3ed2107ce8507163a02105c20b219e44041d48ee88417)))) (q (q (ReplayFast.packedGroup 6 0x66c0d1812108e21244ad781c912c61a648a19961046d003e143804b010a07d400e880f00da01f404487a1001e044421d82ab056e0ed47e78fe5207a1cf43b28272801f007402581f500da02243d08061000a000c1a6800f068e3a643708085053a20bc41c839b248e5ac492e845d2d9a020c05a8fea810710ec15b826709d61d7431b80fc80db018400e80050096003c1a38287010a0a7473e8e83116e0aac15b8e871cf639e439e8e91105e20e47458e892b72247c74095331cc5018600e804b03ea180c42183f8801f003c025808503ea0a7400e880f00fa022430187a105120d1c126806100da04847f5902105560cea036c2871e823d1c7a7843b05560adc0f28761076a3cfc39e827280c300744178f55003a012c0fa80890c063002007c29d003a39f473282ab068e39ec12683191d1620bc7484005809602140fa829d000a10ec03092b52456003c07982390341003e041801d000a012c03092b50ffe5a1403681ad025e46dc25583c9090e003a041c04b000a018414e808508764ad491581f51bba1aac044981f1d61003e0258085003a001403096a324ae1ca421d86e103f208a4041800f0f42180c37087d30ffe175c3648d090c921594403404b810a012a041c5d10729012e05f800380060072020c1a902e23e4a00ec0c1003a5534060801d0146010407d81810fd20984789404181e60104060801d12f203248ab815300961ba406080a3048e125c084971b122224140f98083055a04d440986548083041c00e89790192030405181a106e6127c0bf82352a0e21a40a9802703f208a40b588d70975007606083ff01820104042801d034203cc04981b3035e054c00292b501d248ac11c4041803a024c06481a10082012c24b82e8812701840a98093017a0684079824710b26174126810902be09142c49617075a383c2e68e28817b19340ba86e1020a0a5c0b082548127030400e81750366086404282470082024c05e8089075a3a0c0c28f70817b185c5528699251e1c9c93386c501bd024e04281a10366086407480c1012603cc13e928f035e08e2049c08501d21624b0b808904e228ac70e401d90520072037c1092eea5c6a02bc1d107f50076aa68845027a01bc0f1809300ae012cbf28497108a04f40ba821b02d20072049d7e502ea049c20080a329b6012c0d7806f090221140b48a791cfa084c084849729720772037c14b0126004c1ff80c9108a01bc0b8815280df052c049801307fe021c0cb88450126004c0378141076a04fc0a583ff0112021c1a2813d2d9202f49f1970f02d902f6926845722d201d479f86c71e8901be0a08499076a052c03780bc828321140a58093002602140d5826507fe03a415c413f869602f2074c417081608ea05ec14b0126004c1ff8087032d024e049954d0d320224506807e812712040ab8093017a03a42148141034a0bf2074c0bd010e052c0cb40bd82ae01ec0fb813f0179024e0ab814b00f61204049813f00fe44fc8c789a501d22a1cbf28401003a05d2049c157029601ec42281af15be05040ce81a5119605b44c8809282db5f9413087e9027a3d320abc61702ae160c37181f70d9d055e0a581572a9a01fc044860302ea01ec42281f7035e12fc0f78141025e069c04296c9074e4ed41f192b082af55340a597e502ea01fc044850709022114921861729e6600457a414b8296553414141558c0202220a5c0890d4628b4044414180f608dc0dd82f0827f004c21592e6827b0e7c0254127a56a131c02583112fca00bc1ab94db227e028c103807f057210240a9810902e23d0406484ff253a216200ec4c5097e0d2c02b8127003902f6b0b807e803b07d40178085009607dc95a83112fca04f48c786e3264a0e1c30b846d003a02f4b47413d8fd20984c1f8234824f00bc025805702120d2c2638311098a12fcbf283b507fe01bc0b880c909fe216413c8cc911961fa413082fd1e9901be017804b00ae042424b828706225f941238f3904362454b6488e9018e089c093806f00e20eb47c886c71f2d049612c844c824707f40fd802082330dc405990d282270fdc7744111853a3fe2085c39d07060bbc75d40f7885a010a07ac7ab01e300ac8c340e39c620dc471640d39f66194c87d40cf902e00ac3d540b997522cec0718b6e810700bc06380d9231e03ca001c80f000603c2016c397048500760d582650f85001600297e5000a0074214802f108a455c1ff81a106964f9495a8199082e00bc06780411eda062422b984b1cfa601c044401d800a00bc42280f322ae0ffc067801d048e05d40d0804103f2081c263835727ca0aec0268101010e057c0a08156803b001408c93e4800b46dc00e800301a6455c16894db001e566c06486e1005a0b8c08a811105660014108402d8006211c0f94005805e0a7425b896911d2259449c8963133225ac08080f5005a61dc43187ff101e07e4063812500f60224041807d0f420a4400281f331262754c0581470cfe13e412894750ba204343ae8611072a06d40b686590f5e5b3435c82cd01720bacbb3822d0e8222fc46089df12f6526c7c18f810ec21fd2069c0d3000503d62f0860301125a62069c34f005d02be972802b274d018e36c86a30c6a18843198d62809b00bc05881cf1cf9003e007913f108a60dc1a9400f801e018c8d686dd0099018e00783fd005d) (q (ReplayFast.packedGroup 6 0x10c3d5808303e605f42e180891bee08240dd94c726ea189c0978a8b0371010e03e820b00861b2c1078add01d5083e26b87ab01060f6a021c20b1e4e020c05880432e5e01f4add420b8162010c26b87ab010607a4aa8806b07b5081e19f95c483fb0dc41e28166816740a4059900083eb07cc814864f202107ce10783710722403a0f6d037205a0dc474541bd95ba003a09ec0a91619042e09e81bc817b11540858455017a3afc1bb8eca831b1dc40c68ff50ee205840c681e300fa00349dd834103b907963b9802683c702a404941dd812607bc0c4c2c52f3902f622a8389075242d202bc19500ae029c05080bd00b2062431f81d1011d065e7a18f49077a3d2a0cac0ed00ae0654053809b017a185c0d281d1058247740fe877f032d065605e8617034a0744a794057832a015a0edc77503af00dc0074057817a02a40768617161656ec0d280570159065605e80ed1616502a09ec19506c204f20cac19507060bbc85b4195a1820de486f413d837a0e2c1de90b2811f04bc09e8617017a0654be482c1011e06120e7c06903fa45ea0e4c051001e1b245774051801e03d402841c78c2e06920dfc00f01ea1bb2098c0a9026104ce14981b10266069a0dec1bd217e42d41c290ca837b06f486e837b21f906f61bb83a121d100061738000837763fc00041af887a0002031c063000106a60eb800082ef05dc00041a787a200020d2d3cb0001030e061800083471b3400041a1864a000208bc1170001067610a800083370a0c000419985ae00020cbc2410001064e0e38000831b48f4000418b849600020c4c18b000106161b480008303085c000417f85f200020bac2df000105be71b800082db1d0c000411f823e00020b5c9d30001059e4e8800082cb132c000416189be00020afc5490001055e906800082ab296c0004153b2de00020a7c7790001052e81f80008283076c000413f949e000209ecb0f000104d691c8000825f452c0004127ad420002092d64100010486b158000822354d40004107a63a0002082d52d000103cea95800081df4a0c00040eda6de0002074c6070001039e3f6800081bf478c00040c1a356000205fc6a5000102f634f8000816b1a7400040a98db20002052c8a90001028e4568000813f182c00040998c02000204bc5fd00010256386800081271c2400040878e0e0002042c7050001020e381800080fb1c0400040778dfe0002039c6fd000101b636e800080d31b6c000406595fe000202ec39d221d0166aa78000809b01ac1728a1e8097533400040418d46000201bc6050001007600e8001090e1b743df9234803b44fc00091ad006e006419f801d04f6010421b806900e601dc025848707a607dc03f804d0c6a1a8c0b2805d00b101360648065047d012e00084870dba12e4000801d009601dc039861705c1012e000814f0a9900768d682db000246b400e80190876164c026804b090e0f4c0fb8aa7046e0e1c0d583e32bfe46c2032d539154d018654980612f4e39da030c1c3037a3d9a02ec0891cf90136000804d235a44fc03f804b003a00641e98593087600bc02c81551cf9016600081ab019210ec2c987030f0e3eba026c001067e0d0c1878001003246b400e833f008210dc02584870dba1a8c8c98434809700048d6804b067e1a8c058404b803a00648d68593003a000400c91ad090e0b541e981f7067e10dc05898412efe5e84300806500d660c42ee80c9066611b446b823e8083016404a40378002121ca7f402f8d2e000200ec001090e1b7400e84b8805700dc0928ba8803b0cfc000801d01da44f200ed13f000246b403f81f705aa128424391d307a61b7491a80e706860c24180801d14f204bc543845710360cf4017800105aa128419e86dd0e12225c015402f80021a8c31b86350f561d741aa402b80020b54250833d0dba00648d6807f061a11041da82e303ee1c1c2e2836f24b61cd401580271fa203bc7de402b9d2a3a7c7568eb71d62025c755401d8002006418691ad0882128424386dd07e20fac1b68167003a138401580b1112e4992015c001046e1a5c04c401d8002121c36e923500320c348d684410cea0cd40389561046e1a8c381863502c900664148000801f1eac01587a2801b0f9c742900f06fe3ffa000c001005d001689c80072771000600e97e50001000e00480070072224a000c041001e0b0c002801d009a0034020800f009a027c052800100061b840fb804b000a07d414e80c902e23e4c0d4924d0032186c921925d090e4c9407c404d809607d414e8323001e000c370804b161a0a7400181f7009a3fac1dd96170489013614e8041050e003c001804b00b9000614e8041050e003c001804b03ea00041d88fed0d5601347f5805d8c9a1b840fb8105290e162c2e285c71fd23fcc7a0876700ba14144c3893100b63f4403497911125013600181f7000a0eecb0b821c80030104143800f009607d414e801d101e180c3d08feb1fde0134064868b1fda15642b28fe91fce1d8c14f873b079a462c000404d803a01043d08603010a0a7434c87ad32d62a9433992550ae10106002829d009607d400186e1001e0214220804d02a6610403080410191018632686170d3256ec054974b076e01ac0338f411fa23fa47c9810902de09d2007c04b000a02140fa829d003a003c220804d1cfa180c0438feb037e) (ReplayFast.packedGroup 6 0xe8412f8083008639c4077807481ff018c05f8041016201fc08287ab183e0eb404b825e819700dc08340b3885e097a04fc25f06d610ba045c0831d21018e03180a50115011605481f724ba2a2436780453009022e0208063010602fc058808b00fe00ac74187ab011205f480e408b817e010404f80b302fa022404581c5183d02ce31080410f5638c48e1409f8c4201043d580bf0162027c70191c2813f018c0208083017e02c40be86210c6a073c27980ff008202a46fb8e83013e0e14c7a94751d01027e31080a90d9e29749d440859d0e0e147404063808202fc03183ff0162021474840638c6a18cc05f804102ae027c8e08063088210fc1798cb306ce00dc22f9356813f055c72285aa80c702fc03180cb1ff10216046808916c101d6096817104ed004e225837707523a02002c005000e3a241c4901e800b00148094007800a004c0038415010644841c890f6800f001c00283d70106101a012c09700fd001e0038025068202a40ee405d96de0d8c6a74025800e001404f818d001d001e05f86350e9a38d4027800b000e025c0ce82fb038202cc01781ad15160f5416e4013800a004c20a8ee51d9e00943b981d6804b410c0a5864f0191004e0418ef4800b001402e84db07ea009471a80430026170c3128112808701cc03a810b050206cc021405d8eea075c012c005004a112476d4025800a0ea480f401380d2025ca9140059c6a004c012800500d2025c2c1805b024201748e280af07b9016e04b82ca800b004c71a80850b86046c0c08e35026647042e585c922ea0014106808100b5046e0428037002603148684085a00600940098e35010a060471a80050152440c367839d0c42443a042d1c1004a004c2e885cf010a45d40029103041a0e7488786330c6a016e8348f63223a421c88f8f8b00b6454c72d40858b9e17443628025002600bc042805d80ba440a042c0850e9a4ee4198818b10962e8c41f9184804b004c71a8ec31dd61d3401284f70152001c89c91c5005e170c04340259c6a160c8e186213052159c0bb40139c6a004c76180251dca0d8476d811b1de604ce2e191d8823700944408ee48103170c92d4025804a19ac040863502270bec0ce4081804a199471a91c2804b1e1471a8a1f22ea3a9c71a91c10c6a3a6c1068e6d015218cc31094751de61b3c7338e5b0b9e246c0f08ef0802738d41b5811300260234012808122ea046c8e08635015218cc31082811f0a06d41b5837109f238d483e8fc1221208cca3a8e5b0ef63d6c48d9107124e4e2208dce35143d0206009866b0c6a0bea012c11300260dac1b890ff1c6a170c92d887e80270dac1b88785023643fc0999175107a420c2e580970b923d7c03f91c1222a004c8329389125224bc8df802911a6020401282e301f63cca099c37106d6046c87f8e35026302a4bcf411b9c6a287c0ce4119810604fa089c78507da0dac861808321a9042e04b819c800301ac01f800081ff02a40fb8a8924ba4bb407c40e381c63b4c1c58eec81c70e341b890f2818b1dd400740b38152485a04dc771001d023e10480b3078a0dc47ff407d8226046488983c5219d01de03b90f5217a0f1476a407780ee0dec1c88ec680ef3bbc1bf90d280030dd4000400980fa4dd405280770012020c0159435011e4a4412f408f80fa01dc0049435014a4dd404181bd028d01f60528077001201f456e93ee80fb00240418077014a00ac03e84d7011d01f680680bf1d06111c1c88ffd203a05fc31987e7001e1ddc7e0802f20460b8c3af8fd70e8a48ac1da830a80ef0294004808300ee026c26b802b00fa3e6204dc0770012020c047cadd001e054203ec4471d063ff431a8f71036a067203bcadd001202fc015800f001201dc0418e2900fa619c3f187530ea2097c81180b126b60b0c013887b1fd501f603880fe8013028c0c281bd0011010e09b820e8047388471683bd1c61002604d808f00fe0614004813500860a1c2e585c90fd20b8c0cb802300fa069420c803b1495008e05486cb0c2e5ef4064839702ce3f648169029078a016c1048929149646fc011803d01023f0a04dc00907b5023e0c280090216038c0c280090216023c28a85130265023e04d8009030a042c2e485c30b96010c3f48add0a2e216419f830906062934062843303a65314047409b801206140858043032a026c08d410b81fa042c076806b02372b7428b400989ae0614a6381b90ea64dd409a80430fd22b74a6187e326b204c49ba80070012135ca6381b903764204260833f030e046a0e1cee722220e448764185906e04d2098c131030a21640fc846908be5314622928e8267003c0d78103026506eea6384d703dd061e8ea968483072a2c8fe4133826602ce05982088267020c0fe820881c7020c0de83da80fb01f4041933080871fa43d580430106038c0e685cb06121eac1048187032e02cc08e817c81c7060c0dd80430106531c0f787ab1bf60bdc183813301c637da099d375000e531c0dc81ef038604c409941c3879e4b7a0c1c043010608a40e194c7030607ba0e1c7ab010620540e641bb8086020c03f81c30376082c044817c8377070c0dd804300fa020ca6393750016001c0dc81f903e6083e2e5867122fd082e3d58208838701fc02187ab0106070a0ddc07f00861eac04181bb03873a1c81481c30166531c7ba41bb80fe))) (q (q (ReplayFast.packedGroup 6 0x2ebc0178027018a013407b8a1e809b013400940278172028401340f786a238c2030c1f900c212b407b406180b202e403080f3094a2ebc0208351019e38c407bc0b90082025c2c18625143e470c317939f2d86045cc4a406180c203ce051813e80c303c45d580f3168e1ba45c48495022606ac58f817329ca3854489899d00c20972079c0f1022624fa078c09701d900fe054803e81d702a457c40138172004a026c0bf02090006026800081af02a406b40d5813238e2000c54f0001019e03386f2814b0264ba9409f817e485201bc03724fd027605f81ea807700ec691409580be0082049c03b06b9023e01781c6810f00bca79408180761eaa03ec03b06b501de02f819a80c318448e140458c4218d402240578f2611bc1e0404f84ae04845d44049975203ec5148d4e808f539403f403f85820ee40d24021815202fc0438099023637ac00280f5001e026c06296df081a36c4064886903c900161a880a9017e0194718902907260014064867100ae008201dc037008604d2018c617005e06cc04483b106a204dc0288ee2804b4cbc626401f8082071c27580a9013a50841ec4007804a001c0d992b70366012401f801f000e00c401d8a4b008d00c60188fa48093001c7d28049004a06cc05882c90061009601f800700ce0092024c007011e03ba01fc00700ce0684003801f1f4a025410181cb00d60ecc98780319ff206dc7be401f82ae078c0038037007e02fc39680a5012e04dc9dc804e800f001c05f81570062001c0ab80bf004a055c01b801f207a0314209401f800e055c00f867f0f0a012403b8e05106101261e2816a806318d400f811900fd007e09c8fa4800f055c7d2809300fa001c00f8ee9222600c4889839121de397c099832080633ba41c890ef1cbe172c3bf809702623d8403f91c122ea145c2e49067210a445c0148765063200c200fc00701263e9400f83e906e20e3487a401f809201f404b8131026647048ba8081003e01841b88e9d1df20a2c7374061a24641ac1458f8c809338141b88e60800f024c03e806100920ec403e80371dd2444c1c8808921de2ebcb03800710221162049c09f006e035407580c9012603d488d40eb806e06fa06ac09f006e3e9432881bf0191027e01b81db037e032407a809e816f017c1ff4031845e014c0d480c932e23cd408e80b7021e00c4471817927a902ce05498d28127195c3278fb8811b00fcc0f400d801a009a039c09301a9005e0c180c9002e038c07880b0809f009c0f14045a4ba07dc9768044804f02fc01380e3019202140ec803f2e160234015902727920a92013c0a901c6188404180c91c8a01cc36781d9007e02cc02785c507c2009a071c3db02a2020c02340d381066522065c03f01fd02e605480ca812736b4054805f17f62e1c051814f01a603cc0498155017232c46d48351011205c47ce84611d0d0356054811081a7053c24e97a5170e36b400c8c5f00be2fec05c809907620d4404490291d0e010cbc8834b1e22036469b40b9815203d42b481a2815b026400740a181360582047c1d100cd00362e48083001901ce0478e90801b288404180730b86172400640058132016403381e702360012047d03d07224062006c89f01aa13a2002c0a902b6024c0048005011e00340f994f327720564064408f8132170c2e480c5011e07b492d88111c61019e033809900c9019e050805722ea0fcc056811b017e01640158067001201ac9be9139004e4cbc05c901b1f365dcc7ec85cb077e25d46b440b980ae0e4c06440ad81ee0fc2050c11b014203d405f80ac814302fc05080ad8cf6005c06440a180ce02fc02c81af156a13dc05f94f30eae5a8c07b87ac813f034c8774067817e078a031c0f50136227a02fc0bf00bd004e00980c5013d017e05481a2807b0264073400b815202fc093800a804307cc7439029071a4042005c0bf00b202fc054811b0126019400580210866017cbce808f023602a405f809302ba019400580210866017c21381e7007a069c30b80c90d965e7427b87172d4603ac0fa80e2807b096c0548093001200f43228e3b073258441ae403d8c2e0a4c114835a8043046c05480bf01260024005815d22b20084050803d00720cdc1ae4021817e45640ae81e900ce02a40498009034e185c30c861b0042018c323885f07be077c1c787cd1471018e36586c923b20d22005c0bf0152024c004815d08fa10c48ac81e900ce002c05681a70fa2185c30d817b0361002e218847d02ba046c00580a1007a00e4031833727e2629451c405d817201741b180d918e504de017813c80eb014403a412d8082049a090c2f51669046e01b806481c7038c0e14113817e0162083d233075502f605e828f029102eecb8851722721c5c70c80fd017600e41e34085810a041a009c01308b5042e09f80af02c10216042838906d6404204fc25f013e10e2083d00d05fe407207cca8901f24972082c06b01ff5e4406040ef858e02c2059c8e51f49029601f8a44811b5c2c0af4075805e025c07e40638c2e00bc05495bb161602b2021c0a500ea00bc0648063017e010405880a906362054065817d1d0e02cc71880431f3a0094046817116790296017804101521eac05281071056064c51083c280eb010405480750f5621040834075817e010405880ff011237dc0318e7f005e02a418d8e87102a) (ReplayFast.packedGroup 6 0x5b4064403f847a026424880472ce602fc0809867011e4cbc40685dd0bb64fac285858b007d023e11e808f092202160538d7e80b7107423a8491014a5bd4021804b801a0322009c13f01e603a404b821902260164060804b015e02140af80b900b2025c009809101a616dc1a8805b01b202246fb4085a3e61754042404b8b06025ca24800100950306406932f02c204943bf86691c55014e062810a806f00dc02180c100a500c601880b98e5a0412018c15f022a032cb85400d801a02e401840638172018a00bc0b9002d031605c80c481b702e40e440518172014204dc0b9013501be037800c801f02e4007402b817200aa06cc0b9183d033e05c80ce81af0eec00640d5875a0032069c28900190226044800c81a3620c00640cd94fe0032063c31d0019030605c8580816b628400640ad817203d2053d77900190296cb6800c814304a40064093aa8a0032048d8f50019023eb8d800c81175854006407d81b2003203cc109001901ce06d800c80e304ac00640618172370a02ec0b919b9015605c8dac80a702e46a0404d817231a2021c0b91bd5010605c8dd6807302e463c40378f92350a01aca110d5a087c66940298072041a000c09701da01640138029009a003404b84f3143e00042db81fb062e37ca014c059012e03b401380430b06007c01488090a2a4be4a248207143e0302014c00d0f82025c07687d90206145c949801300e2580c6f9401f81720d6200eca1f0025006e0458012801b02e4030800d00be01fc0a7801b10e62eac34580a3175e00741a58b610f2202e40aa804300c602c4129401d801a006405180b900c203ec3f4997500ba3cda00dc0b9001a006424f80a300c22ea45d7801b16de65d43f480fb02ca2cec5bd8b8f00ba07c423d87f1059e383449b94d306ae54dc039401b801a02a41a58043034500360068b98802b19fc09383b0801b02e400d8061175e0054020802f00560d445c784a5019e0034041901c801b02e4015910501a6003200ac061002a01fc20e801d1756107c00f868b003612b4014803510aa006c030801500fe10745d484b712ca24145c78b4f13262cec36b8907293a04ec0cf8b86805302e4030997501260d6418887e901720a1c5d790a7221e0aac16182b706a2420c772906500aa09b40149498806b00d44c98b4e806b2cec05c801b00c2005403f841d175e2ea436b84b7065a063c4b28905120e2e3c09d8b6106722e1a00fc135017202b439087170e46006c1c78b8e803b018400a807f003a38b40b683b0803b006c06b8b8e803702e401a80c900c22ebc5d4801b003a2dbc2d481751675007600d89930172006c0fc80350192185c054801d091a018400a807f175e2ea459d86d703aa0af45c3896500a62634047972309b615f42cd801f04b1006e05480b9003a018400a807f175e2ea45a7912b12c625a48a188c70036024200ec037017201845d48baf0f922dbc01a80c9091a005403f8b870e222cec00e817516f608845a7405380c2005403f8079175100de05c803700c22ea45d787c916de1f0401a80c9002a01fc02980798276058c59d814d0579014e437812f011e0b64154403780c22ea425680350192123400a807f083a2e8ca6d8b3b057a3da44b280c7120a241c09d812f10be00dc1aa91c8806f02e40308ba9175e1f245b787c101421a3a01ac48d00c2005403f841d10d205cc2dc803512a2259c01b84b0806b02e42468baf00a621a4030801500fe05cc2dc868b083a2ea47bc83a3088a08c41b2826b1416258c4b382d3118a165401a888e80a7018400a807f02e621a42dc80b900c2005403f817310d21a2c246841d175e014c258896312ce25344cc88c51ef20e8c08685951336223c1b294b30f161e92029c061002a01fc24684451ef225444b3912a806f2b1ca6d8b86806b1e2c27e4015802a455c5c780b9080a00545d792b5324605a45d5886900162e1c4d1894d13e602a408f80dc802b0a5459d80b900c22ea45d785a916de00542568b4f092200d401b80c90c3e2e3c2028a471ed225944b48967120a231c46289070276014c5b0879100fa0cbc3f791c910c6222c42a815280a702e4219824f066e0e941d794c315ba01e42348180806f02e4248806117522ebc2d48b6f08ea05145c78367084e129406684b512c625948a189052cba241c0b4813b07d60fbc04e83392e3900d605c8b4f09222ebc0308ba9170e2a744b1896522862414483813b006a014c5b08037175659740a28169171e10b404e80a7058e001201bc0b9175e04bc04780ed0322026401b800480a712b4143807c806b02e45c38baf169e2a744b2890500c22ea4483813b092210447b480d101c2259c4628969118e24d44b19143143616a45b78475017e06cc19f8b610f220cbc3f791c910c603ac445861707022eac150976b2cba03740298034802b01840638ba9002a029435882951656455c05a4015852a005406a806101f60d9c24184272f0248c4c369971245e098a06ac0d509220a5406380b59666101405a40d58922018406386b11751005603080c71752005424886b1002a124414a80c71662104405a4015818e029414a80b5080a005205ac06117523da459d40a5891a005600a8b4e803747ec06480b50036040405280d5112e050203ac0b90c2e04dc03a40a1862a093c03e406180b2010405c8061012e)) (q (ReplayFast.packedGroup 5 0x17840158031000a000a003c0890762004405481b3005e2c34003802b00190046009803d0021004e000805c8023035404483b103660024077800d801a3a42003c617000e073c1114007805e01d2002c1f9012e00c400e40038e4a03f2000c001000601b4096400380020a540fb800300ee01fc04b8a832386045c00f400380060354000829504320ec40448009018a026c0b080050c9a05c4003800d03064eec00b809f1f31001e00381831d21003674180831d09001602580028003000c0008005001a00f406483b1001202b404d808901aa1ba421180b501be0092006c16d000a0034001400986a240f41a8902901060022002c00300020044009880d0952001403f8971002900160b680cf0009005604b80530011004e0018219007a03241c980d506a2003c03f809700b240740628026801f0d4405f9029018a063400740119772017c63580bf0022318420284b712c6450cb2f80c902da185c02880048023615406486e90022640c2388c5f18a6033420d828d18790046c2a80c901a2314a001c0010006036414a80388007000401c801900da000c0b780c90082015cb7a400380da0054044801300da06cc00180ab2e160044035815f008203e420e813b005a04dc06440139d0a011400d400986a2035480e4001802607fc10c803d001201a401080f100020662010c0f3001300240ff80fb014600841a8804300e63c6a010c0632079002601581ff01f60864004849108ea08ac8a1803b096a029c4b289690086353c48288e900fa016c100803500e2008c09d816900f6001404e8189005100260ff804f005603ec78d80090046008407280371e5900ee0ff80a70091008e015803f1e19004e01e8013004600ec02383930192086407280ec808f004c01d8023008e0102005c00b00a9011e011804700fe025403980bf007607fc10c835120520394014c07f017e036c01440478076008c0d9808900820d44023833f010202c47434047811207fc6b9814300de012a01dc05f00fe0224023834b01023a1c1a8835f0075011e02f834b016100fe03f80890762020c7878e8532e25e42014c02b01920e4c79580bb005202f2011c23d092200fc01180c90726011c05f808f265e02b4814835100f1008e01f823d0046467c16a932f30ba2034254806702020cfc19e91b5261617740418a6080cf1244b37821b0d5a05a40334079814e010a033c02b08ea65144b28969120a23a410280a102760224033807e804700fc11e8087092203b40118169043601e40424023805e185c028863b0166008caf6808b05ca37da043c4910432040474c9211043605a4043802f0186144c091403f807e) (ReplayFast.packedGroup 3 0x3044a0002001c001000612ac8db800510c6229c2e68064800b000c00280c9007a0022002c003001600040038043236e040495a8169000a01cc36b80c70bc2039c06b4005800a0034007804d0b720182007c00322ae0002006c2950007001c001807e800f01a404b812d000d00060008005198a000c000800d052a2f22006c001185e00040018bc90026044c0008cd30b52024c0538c9d120a00cc4b2833f318100261c9800e800f04d40018007017e036433f8008800f000c05f805300fd001605b8003807a06cc008800701120ec400280030019001625580cf011a5ea4071937d07e65a12001c4ab019e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok42632 : (runProg 6 (evenMask 217) (s42632,get4 s42632 0) p42632).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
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
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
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
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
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
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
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
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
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
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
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
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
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
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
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
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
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
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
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
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2643 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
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
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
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
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3368 := (m.bitC 4 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4041 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4113 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4545 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4685 := (m.poolC true [42, 61] [16] 0 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 53] [60] 0 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6305 := (m.poolC false [15, 27] [12] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6307 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [60] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6315 := (m.poolC false [15, 34] [60] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6323 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6327 := (m.poolC false [15, 51] [60] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6339 := (m.poolC false [15, 57] [60] 0 0 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 58] [60] 0 0 (by decide))
  have Z6345 := (m.poolC false [15, 63] [12] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6347 := (m.poolC false [15, 63] [60] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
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
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h16 h24 h60 h62 h64 h72 h80 h88 h103 h106 h124 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u42 := (R u106 Z2136 106)
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u127 (R u109 (R u103 Z2422 103) 109) 127)
  have u49 := Z2488
  have u113 := Z2489
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have u63 := (R u127 Z3211 127)
  have good : Claims4 f s42632 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u127 Z2822 127),(R (R Z7447 u16 16) u80 80),(R u1 Z3 1)⟩,⟨(R Z692 u16 16),Z3875,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨Z1418,Z4997,Z1418,Z1418⟩,⟨(R u103 Z2061 103),Z5998,(R u103 Z2061 103),(R u103 Z2061 103)⟩⟩,⟨⟨Z148,(R u60 Z3066 60),Z7612,Z148⟩,⟨Z985,Z4232,Z985,Z985⟩,⟨(R u93 Z1529 93),Z5198,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨Z2247,(R (R Z6784 u16 16) u80 80),Z2247,Z2247⟩⟩,⟨⟨Z300,Z3439,(R Z7802 u64 64),Z300⟩,⟨(R u88 Z1133 88),(R (R Z4685 u62 62) u126 126),(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨(R Z1788 u39 39),(R (R Z5361 u62 62) u126 126),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2475,Z6907,Z2475,Z2475⟩⟩,⟨⟨Z533,Z3645,Z533,Z533⟩,⟨Z1327,(R Z4828 u72 72),Z1327,Z1327⟩,⟨(R u45 Z1880 45),Z5573,(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨(R u113 Z2616 113),Z7251,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z2867,(R (R Z7464 u16 16) u80 80),(R u65 Z34 65)⟩,⟨(R Z748 u16 16),(R (R (R Z4044 u62 62) u72 72) u126 126),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1434,Z5058,Z1434,Z1434⟩,⟨(R u106 Z2164 106),(R (R Z6310 u16 16) u80 80),(R u106 Z2164 106),(R u106 Z2164 106)⟩⟩,⟨⟨Z181,(R u127 (R Z3259 u125 125) 127),Z7708,Z181⟩,⟨(R Z1015 u24 24),Z4326,(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨(R u93 Z1590 93),Z5226,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2277,Z6810,Z2277,Z2277⟩⟩,⟨⟨Z360,Z3493,(R Z7836 u64 64),Z360⟩,⟨(R Z1172 u24 24),(R Z4741 u72 72),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1822,(R (R Z5410 u62 62) u126 126),Z1822,Z1822⟩,⟨(R u113 Z2511 113),Z6983,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z556,Z3726,Z556,Z556⟩,⟨Z1350,(R (R (R Z4866 u62 62) u72 72) u126 126),Z1350,Z1350⟩,⟨Z1948,Z5612,Z1948,Z1948⟩,⟨Z2673,(R (R Z7303 u16 16) u80 80),Z2673,Z2673⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R u88 Z2885 88),(R (R Z7480 u16 16) u80 80),(R u65 Z66 65)⟩,⟨Z899,(R (R Z4113 u62 62) u126 126),Z899,Z899⟩,⟨(R Z1465 u124 124),Z5091,(R Z1465 u124 124),(R Z1465 u124 124)⟩,⟨(R u106 Z2183 106),(R (R Z6343 u16 16) u80 80),(R u106 Z2183 106),(R u106 Z2183 106)⟩⟩,⟨⟨(R u65 Z232 65),Z3327,Z7742,(R u65 Z232 65)⟩,⟨Z1031,Z4400,Z1031,Z1031⟩,⟨(R u88 Z1643 88),Z5263,(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨(R u45 Z2312 45),Z6842,(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨Z476,Z3538,Z476,Z476⟩,⟨(R u88 Z1229 88),(R Z4770 u72 72),(R u88 Z1229 88),(R u88 Z1229 88)⟩,⟨Z1838,Z5460,Z1838,Z1838⟩,⟨(R u49 Z2529 49),(R (R Z7071 u16 16) u80 80),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z579,Z3774,Z579,Z579⟩,⟨Z1381,Z4924,Z1381,Z1381⟩,⟨Z1976,(R (R Z5700 u62 62) u126 126),Z1976,Z1976⟩,⟨Z2734,(R (R Z7403 u16 16) u80 80),Z2734,Z2734⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z2994 u124 124) u126 126),(R Z7530 u64 64),(R u1 Z103 1)⟩,⟨Z932,Z4167,Z932,Z932⟩,⟨(R u93 Z1489 93),(R (R Z5136 u62 62) u126 126),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2214,(R Z6670 u64 64),Z2214,Z2214⟩⟩,⟨⟨Z265,Z3385,Z7771,Z265⟩,⟨Z1091,(R (R Z4545 u62 62) u126 126),Z1091,Z1091⟩,⟨Z1735,Z5318,Z1735,Z1735⟩,⟨(R u109 (R u106 Z2362 106) 109),(R Z6862 u64 64),(R u109 (R u106 Z2362 106) 109),(R u109 (R u106 Z2362 106) 109)⟩⟩,⟨⟨(R u106 Z503 106),Z3613,(R u106 Z503 106),(R u106 Z503 106)⟩,⟨(R u29 Z1255 29),(R (R (R Z4797 u62 62) u72 72) u126 126),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1857,(R (R Z5519 u62 62) u126 126),Z1857,Z1857⟩,⟨(R u49 Z2576 49),(R Z7157 u64 64),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z607,Z3825,Z607,Z607⟩,⟨Z1401,Z4953,Z1401,Z1401⟩,⟨Z2030,Z5779,Z2030,Z2030⟩,⟨Z2779,(R (R Z7420 u16 16) u80 80),Z2779,Z2779⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u127 (R u103 Z2830 103) 127),(R (R Z7451 u16 16) u80 80),(R u65 Z20 65)⟩,⟨Z696,(R Z3982 u72 72),Z696,Z696⟩,⟨(R u60 Z1422 60),Z5007,(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨Z2068,(R (R Z6042 u16 16) u80 80),Z2068,Z2068⟩⟩,⟨⟨Z159,(R (R u60 Z3073 60) u64 64),(R Z7622 u64 64),Z159⟩,⟨Z991,(R (R Z4247 u62 62) u126 126),Z991,Z991⟩,⟨(R Z1552 u126 126),Z5204,(R Z1552 u126 126),(R Z1552 u126 126)⟩,⟨Z2251,(R (R Z6788 u16 16) u80 80),Z2251,Z2251⟩⟩,⟨⟨Z308,Z3455,Z7809,Z308⟩,⟨(R u88 Z1137 88),(R (R Z4701 u62 62) u126 126),(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨(R u103 Z1797 103),Z5373,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R (R Z2484 u80 80) u111 111),(R (R Z6936 u16 16) u80 80),(R (R Z2484 u80 80) u111 111),(R (R Z2484 u80 80) u111 111)⟩⟩,⟨⟨Z541,Z3656,Z541,Z541⟩,⟨Z1335,(R Z4838 u72 72),Z1335,Z1335⟩,⟨(R u109 (R u103 Z1911 103) 109),(R (R Z5582 u62 62) u126 126),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u60 Z2637 60),(R Z7277 u64 64),(R u60 Z2637 60),(R u60 Z2637 60)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z2871,(R (R Z7468 u16 16) u80 80),(R u1 Z38 1)⟩,⟨(R (R Z774 u80 80) u111 111),Z4056,(R (R Z774 u80 80) u111 111),(R (R Z774 u80 80) u111 111)⟩,⟨Z1444,Z5064,Z1444,Z1444⟩,⟨(R u106 Z2171 106),(R (R Z6318 u16 16) u80 80),(R u106 Z2171 106),(R u106 Z2171 106)⟩⟩,⟨⟨(R Z188 u72 72),(R u127 Z3298 127),Z7716,(R Z188 u72 72)⟩,⟨Z1019,Z4350,Z1019,Z1019⟩,⟨(R u127 (R u93 Z1594 93) 127),Z5236,(R u127 (R u93 Z1594 93) 127),(R u127 (R u93 Z1594 93) 127)⟩,⟨Z2286,(R Z6817 u64 64),Z2286,Z2286⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z3500,(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨(R u88 Z1178 88),(R (R (R Z4749 u62 62) u72 72) u126 126),(R u88 Z1178 88),(R u88 Z1178 88)⟩,⟨Z1826,(R (R Z5429 u62 62) u126 126),Z1826,Z1826⟩,⟨(R u113 Z2515 113),(R Z7000 u64 64),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z560,Z3756,Z560,Z560⟩,⟨Z1354,(R (R (R Z4874 u62 62) u72 72) u126 126),Z1354,Z1354⟩,⟨Z1957,(R (R Z5641 u62 62) u126 126),Z1957,Z1957⟩,⟨(R Z2678 u124 124),Z7345,(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z2916,(R (R Z7484 u16 16) u80 80),(R u65 Z70 65)⟩,⟨Z906,Z4122,Z906,Z906⟩,⟨(R u29 Z1471 29),(R (R Z5100 u62 62) u126 126),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u106 Z2187 106),Z6350,(R u106 Z2187 106),(R u106 Z2187 106)⟩⟩,⟨⟨Z249,Z3337,(R Z7747 u64 64),Z249⟩,⟨Z1035,(R (R Z4416 u62 62) u126 126),Z1035,Z1035⟩,⟨(R Z1655 u80 80),Z5272,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u109 Z2322 109),Z6848,(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨Z488,Z3564,Z488,Z488⟩,⟨(R u88 Z1236 88),(R Z4774 u72 72),(R u88 Z1236 88),(R u88 Z1236 88)⟩,⟨Z1845,Z5475,Z1845,Z1845⟩,⟨(R u113 Z2549 113),(R (R Z7075 u16 16) u80 80),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R Z587 u16 16),Z3800,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1385,(R (R Z4935 u62 62) u126 126),Z1385,Z1385⟩,⟨(R u103 Z2009 103),Z5712,(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨Z2750,(R (R Z7407 u16 16) u80 80),Z2750,Z2750⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u60 Z3009 60),Z7552,(R u65 Z117 65)⟩,⟨Z941,(R (R Z4184 u62 62) u126 126),Z941,Z941⟩,⟨(R u93 Z1494 93),Z5144,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨Z2223,(R Z6747 u64 64),Z2223,Z2223⟩⟩,⟨⟨Z282,Z3395,Z7776,Z282⟩,⟨Z1114,Z4567,Z1114,Z1114⟩,⟨Z1751,Z5330,Z1751,Z1751⟩,⟨(R u45 Z2395 45),(R Z6868 u64 64),(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨Z512,Z3617,Z512,Z512⟩,⟨(R u93 Z1286 93),(R Z4803 u72 72),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1861,Z5528,Z1861,Z1861⟩,⟨(R u49 Z2588 49),(R (R Z7188 u16 16) u80 80),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R Z614 u80 80),Z3832,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1406,Z4968,Z1406,Z1406⟩,⟨Z2044,(R (R Z5809 u62 62) u126 126),Z2044,Z2044⟩,⟨(R Z2784 u126 126),(R (R Z7435 u16 16) u80 80),(R Z2784 u126 126),(R Z2784 u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z2841,(R (R Z7455 u16 16) u80 80),(R u65 Z24 65)⟩,⟨(R Z719 u80 80),(R Z4006 u72 72),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u60 Z1426 60),(R (R Z5019 u62 62) u126 126),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨Z2083,Z6138,Z2083,Z2083⟩⟩,⟨⟨Z163,(R (R u60 Z3078 60) u64 64),(R Z7696 u64 64),Z163⟩,⟨Z998,Z4274,Z998,Z998⟩,⟨(R u29 Z1556 29),Z5210,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u60 Z2261 60),(R (R (R Z6792 u16 16) u64 64) u80 80),(R u60 Z2261 60),(R u60 Z2261 60)⟩⟩,⟨⟨(R u103 Z341 103),Z3462,Z7821,(R u103 Z341 103)⟩,⟨Z1148,(R (R Z4714 u62 62) u126 126),Z1148,Z1148⟩,⟨(R u103 Z1808 103),(R (R Z5380 u62 62) u126 126),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u49 Z2494 49),(R (R Z6940 u16 16) u80 80),(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨Z545,Z3679,Z545,Z545⟩,⟨Z1342,(R Z4849 u72 72),Z1342,Z1342⟩,⟨Z1930,Z5593,Z1930,Z1930⟩,⟨(R u60 Z2646 60),(R (R Z7294 u16 16) u80 80),(R u60 Z2646 60),(R u60 Z2646 60)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u88 Z2876 88),(R (R Z7472 u16 16) u80 80),(R u1 Z42 1)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4075,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1451,Z5073,Z1451,Z1451⟩,⟨(R u106 Z2175 106),(R (R Z6326 u16 16) u80 80),(R u106 Z2175 106),(R u106 Z2175 106)⟩⟩,⟨⟨(R Z192 u72 72),(R (R Z3316 u124 124) u126 126),(R Z7731 u64 64),(R Z192 u72 72)⟩,⟨Z1023,(R (R Z4364 u62 62) u126 126),Z1023,Z1023⟩,⟨(R (R Z1628 u24 24) u64 64),(R (R Z5245 u62 62) u126 126),(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u45 Z2299 45),Z6832,(R u45 Z2299 45),(R u45 Z2299 45)⟩⟩,⟨⟨(R u65 Z440 65),Z3506,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u88 Z1182 88),(R Z4755 u72 72),(R u88 Z1182 88),(R u88 Z1182 88)⟩,⟨Z1830,Z5434,Z1830,Z1830⟩,⟨(R u113 Z2519 113),(R Z7015 u64 64),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z564,Z3761,Z564,Z564⟩,⟨Z1358,Z4905,Z1358,Z1358⟩,⟨Z1966,Z5654,Z1966,Z1966⟩,⟨(R u49 Z2682 49),Z7354,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R u113 Z2939 113),(R (R (R Z7488 u16 16) u64 64) u80 80),(R u1 Z89 1)⟩,⟨Z923,Z4130,Z923,Z923⟩,⟨(R u29 Z1475 29),Z5111,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨Z2198,Z6534,Z2198,Z2198⟩⟩,⟨⟨Z256,Z3352,Z7754,Z256⟩,⟨(R u29 Z1056 29),(R (R Z4463 u62 62) u126 126),(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5281,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2329,Z6853,Z2329,Z2329⟩⟩,⟨⟨(R u106 Z495 106),Z3575,(R u106 Z495 106),(R u106 Z495 106)⟩,⟨(R u88 Z1245 88),(R Z4784 u72 72),(R u88 Z1245 88),(R u88 Z1245 88)⟩,⟨Z1849,(R (R Z5497 u62 62) u126 126),Z1849,Z1849⟩,⟨(R u113 Z2553 113),(R (R Z7079 u16 16) u80 80),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z593,Z3813,Z593,Z593⟩,⟨Z1390,Z4940,Z1390,Z1390⟩,⟨(R u103 Z2016 103),Z5738,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨Z2757,(R (R Z7412 u16 16) u80 80),Z2757,Z2757⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u127 Z3043 127),Z7583,(R u65 Z127 65)⟩,⟨Z959,Z4200,Z959,Z959⟩,⟨(R u29 Z1501 29),Z5161,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨Z2230,(R (R Z6764 u16 16) u80 80),Z2230,Z2230⟩⟩,⟨⟨Z292,Z3413,Z7782,Z292⟩,⟨(R Z1121 u24 24),(R (R Z4584 u62 62) u126 126),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨(R u106 Z1755 106),Z5340,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R Z2456 u64 64),Z6874,(R Z2456 u64 64),(R Z2456 u64 64)⟩⟩,⟨⟨Z519,Z3632,Z519,Z519⟩,⟨Z1304,(R Z4813 u72 72),Z1304,Z1304⟩,⟨Z1865,Z5536,Z1865,Z1865⟩,⟨(R u113 Z2602 113),(R (R Z7194 u16 16) u80 80),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z3854,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1410,Z4974,Z1410,Z1410⟩,⟨Z2048,(R (R Z5864 u62 62) u126 126),Z2048,Z2048⟩,⟨Z2791,(R (R Z7439 u16 16) u80 80),Z2791,Z2791⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z2862 u24 24) u64 64),(R (R (R Z7460 u16 16) u64 64) u80 80),(R u65 Z28 65)⟩,⟨Z724,(R Z4036 u72 72),Z724,Z724⟩,⟨Z1430,Z5043,Z1430,Z1430⟩,⟨(R u109 (R u106 Z2115 106) 109),(R (R Z6298 u16 16) u80 80),(R u109 (R u106 Z2115 106) 109),(R u109 (R u106 Z2115 106) 109)⟩⟩,⟨⟨Z167,(R u127 Z3244 127),(R Z7704 u64 64),Z167⟩,⟨Z1005,(R (R Z4308 u62 62) u126 126),Z1005,Z1005⟩,⟨(R u93 Z1580 93),Z5216,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u106 Z2270 106),Z6800,(R u106 Z2270 106),(R u106 Z2270 106)⟩⟩,⟨⟨(R u103 Z346 103),Z3467,(R Z7831 u64 64),(R u103 Z346 103)⟩,⟨Z1167,(R Z4737 u72 72),Z1167,Z1167⟩,⟨Z1818,Z5403,Z1818,Z1818⟩,⟨(R u113 Z2507 113),(R (R Z6944 u16 16) u80 80),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z550,Z3716,Z550,Z550⟩,⟨Z1346,(R (R (R Z4857 u62 62) u72 72) u126 126),Z1346,Z1346⟩,⟨Z1943,Z5603,Z1943,Z1943⟩,⟨Z2660,(R (R Z7299 u16 16) u80 80),Z2660,Z2660⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u88 Z2881 88),(R (R Z7476 u16 16) u80 80),(R u65 Z62 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4086,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1461 u124 124),Z5083,(R Z1461 u124 124),(R Z1461 u124 124)⟩,⟨(R u106 Z2179 106),(R (R Z6338 u16 16) u80 80),(R u106 Z2179 106),(R u106 Z2179 106)⟩⟩,⟨⟨Z218,Z3320,Z7736,Z218⟩,⟨(R u88 Z1027 88),Z4378,(R u88 Z1027 88),(R u88 Z1027 88)⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R Z5256 u62 62) u126 126),(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨(R u45 Z2303 45),(R Z6838 u64 64),(R u45 Z2303 45),(R u45 Z2303 45)⟩⟩,⟨⟨Z455,Z3528,Z455,Z455⟩,⟨Z1190,(R Z4763 u72 72),Z1190,Z1190⟩,⟨Z1834,Z5443,Z1834,Z1834⟩,⟨(R u49 Z2524 49),(R (R Z7053 u16 16) u80 80),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z569,Z3765,Z569,Z569⟩,⟨Z1368,(R (R Z4919 u62 62) u126 126),Z1368,Z1368⟩,⟨Z1971,Z5676,Z1971,Z1971⟩,⟨(R u113 Z2714 113),(R Z7382 u64 64),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u60 Z2961 60),Z7496,(R u1 Z99 1)⟩,⟨Z928,Z4146,Z928,Z928⟩,⟨(R u93 Z1484 93),Z5117,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2210,Z6578,Z2210,Z2210⟩⟩,⟨⟨Z261,Z3372,(R Z7767 u64 64),Z261⟩,⟨(R u93 Z1077 93),Z4514,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5303,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u109 (R u106 Z2356 106) 109),Z6857,(R u109 (R u106 Z2356 106) 109),(R u109 (R u106 Z2356 106) 109)⟩⟩,⟨⟨Z499,Z3589,Z499,Z499⟩,⟨(R u88 (R Z1251 u72 72) 88),(R Z4789 u72 72),(R u88 (R Z1251 u72 72) 88),(R u88 (R Z1251 u72 72) 88)⟩,⟨Z1853,Z5510,Z1853,Z1853⟩,⟨(R u113 Z2557 113),(R Z7127 u64 64),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z600,Z3820,Z600,Z600⟩,⟨Z1394,Z4947,Z1394,Z1394⟩,⟨(R (R u103 Z2025 103) u111 111),Z5757,(R (R u103 Z2025 103) u111 111),(R (R u103 Z2025 103) u111 111)⟩,⟨Z2770,(R (R Z7416 u16 16) u80 80),Z2770,Z2770⟩⟩⟩,⟨⟨⟨Z139,(R u60 Z3055 60),Z7597,Z139⟩,⟨Z970,Z4216,Z970,Z970⟩,⟨(R u29 Z1506 29),(R (R Z5188 u62 62) u126 126),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R Z2238 u111 111),(R (R Z6779 u16 16) u80 80),(R Z2238 u111 111),(R Z2238 u111 111)⟩⟩,⟨⟨(R Z296 u72 72),Z3427,(R Z7795 u64 64),(R Z296 u72 72)⟩,⟨Z1127,(R (R Z4614 u62 62) u126 126),Z1127,Z1127⟩,⟨Z1765,Z5348,Z1765,Z1765⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z6882 u64 64),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩⟩,⟨⟨Z528,Z3639,Z528,Z528⟩,⟨Z1317,(R Z4822 u72 72),Z1317,Z1317⟩,⟨Z1869,Z5547,Z1869,Z1869⟩,⟨(R u113 Z2612 113),(R (R Z7199 u16 16) u80 80),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z3863,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1414,Z4986,Z1414,Z1414⟩,⟨(R Z2055 u39 39),Z5974,(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨(R (R Z2813 u39 39) u63 63),(R (R (R Z7443 u16 16) u64 64) u80 80),(R (R Z2813 u39 39) u63 63),(R (R Z2813 u39 39) u63 63)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u103 Z2823 103),(R (R Z7448 u16 16) u80 80),(R u1 Z4 1)⟩,⟨(R Z693 u16 16),Z3881,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1419,(R (R Z5000 u62 62) u126 126),Z1419,Z1419⟩,⟨(R u103 Z2062 103),Z6006,(R u103 Z2062 103),(R u103 Z2062 103)⟩⟩,⟨⟨Z152,(R u60 Z3067 60),Z7613,Z152⟩,⟨Z986,Z4234,Z986,Z986⟩,⟨(R u93 Z1531 93),Z5199,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u60 Z2248 60),(R (R Z6785 u16 16) u80 80),(R u60 Z2248 60),(R u60 Z2248 60)⟩⟩,⟨⟨Z302,Z3451,Z7803,Z302⟩,⟨(R u88 Z1134 88),(R (R Z4686 u62 62) u126 126),(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨Z1789,Z5364,Z1789,Z1789⟩,⟨Z2478,(R (R Z6932 u16 16) u80 80),Z2478,Z2478⟩⟩,⟨⟨Z534,Z3647,Z534,Z534⟩,⟨Z1328,(R Z4829 u72 72),Z1328,Z1328⟩,⟨(R u109 (R u103 Z1899 103) 109),(R (R Z5575 u62 62) u126 126),(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R u113 Z2617 113),Z7253,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩⟩,⟨⟨⟨Z35,Z2868,(R (R Z7465 u16 16) u80 80),Z35⟩,⟨(R Z771 u80 80),Z4050,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1440,Z5060,Z1440,Z1440⟩,⟨(R u106 Z2165 106),(R (R Z6311 u16 16) u80 80),(R u106 Z2165 106),(R u106 Z2165 106)⟩⟩,⟨⟨Z182,(R u127 (R (R Z3260 u111 111) u125 125) 127),Z7709,Z182⟩,⟨(R u88 Z1016 88),Z4334,(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨(R u93 Z1591 93),Z5230,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u106 Z2279 106),Z6811,(R u106 Z2279 106),(R u106 Z2279 106)⟩⟩,⟨⟨Z366,Z3495,(R Z7841 u64 64),Z366⟩,⟨(R Z1173 u24 24),(R Z4742 u72 72),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z1823,(R (R Z5413 u62 62) u126 126),Z1823,Z1823⟩,⟨(R u113 Z2512 113),Z6984,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z557,Z3733,Z557,Z557⟩,⟨Z1351,(R Z4870 u72 72),Z1351,Z1351⟩,⟨Z1950,(R (R Z5615 u62 62) u126 126),Z1950,Z1950⟩,⟨(R Z2675 u124 124),(R (R Z7305 u16 16) u80 80),(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u88 Z2886 88),(R (R Z7481 u16 16) u80 80),(R u65 Z67 65)⟩,⟨Z900,(R (R Z4114 u62 62) u126 126),Z900,Z900⟩,⟨(R u29 Z1468 29),Z5093,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u106 Z2184 106),(R (R (R Z6345 u16 16) u64 64) u80 80),(R u106 Z2184 106),(R u106 Z2184 106)⟩⟩,⟨⟨(R u65 Z233 65),Z3328,Z7743,(R u65 Z233 65)⟩,⟨(R u88 Z1032 88),Z4402,(R u88 Z1032 88),(R u88 Z1032 88)⟩,⟨Z1645,Z5264,Z1645,Z1645⟩,⟨(R u109 Z2314 109),Z6843,(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨Z480,Z3539,Z480,Z480⟩,⟨(R u88 Z1231 88),(R Z4771 u72 72),(R u88 Z1231 88),(R u88 Z1231 88)⟩,⟨Z1839,(R (R Z5462 u62 62) u126 126),Z1839,Z1839⟩,⟨(R u49 Z2530 49),(R (R Z7072 u16 16) u80 80),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z580,Z3793,Z580,Z580⟩,⟨Z1382,Z4927,Z1382,Z1382⟩,⟨(R u103 Z2004 103),(R (R Z5703 u62 62) u126 126),(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨Z2737,(R (R Z7404 u16 16) u80 80),Z2737,Z2737⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z2999,Z7546,(R u1 Z104 1)⟩,⟨Z933,Z4174,Z933,Z933⟩,⟨(R u93 Z1490 93),Z5138,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2215,(R (R Z6716 u16 16) u80 80),Z2215,Z2215⟩⟩,⟨⟨Z267,Z3388,Z7773,Z267⟩,⟨Z1095,(R (R Z4546 u62 62) u126 126),Z1095,Z1095⟩,⟨(R Z1736 u42 42),Z5322,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u109 Z2364 109),Z6863,(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨(R u106 Z504 106),Z3614,(R u106 Z504 106),(R u106 Z504 106)⟩,⟨(R u29 Z1266 29),(R Z4800 u72 72),(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨Z1858,Z5521,Z1858,Z1858⟩,⟨(R u49 Z2578 49),Z7158,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z611,Z3829,Z611,Z611⟩,⟨Z1402,Z4960,Z1402,Z1402⟩,⟨Z2041,(R (R Z5781 u62 62) u126 126),Z2041,Z2041⟩,⟨(R Z2781 u126 126),(R (R Z7421 u16 16) u80 80),(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u127 Z2831 127),(R (R (R Z7452 u16 16) u64 64) u80 80),(R u65 Z21 65)⟩,⟨Z714,(R Z3984 u72 72),Z714,Z714⟩,⟨(R u60 Z1423 60),(R (R Z5010 u62 62) u126 126),(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨Z2070,Z6070,Z2070,Z2070⟩⟩,⟨⟨Z160,(R (R u60 Z3074 60) u64 64),Z7688,Z160⟩,⟨Z992,(R (R Z4248 u62 62) u126 126),Z992,Z992⟩,⟨Z1553,(R (R Z5206 u62 62) u126 126),Z1553,Z1553⟩,⟨(R u60 Z2252 60),(R (R Z6789 u16 16) u80 80),(R u60 Z2252 60),(R u60 Z2252 60)⟩⟩,⟨⟨Z314,Z3456,(R Z7811 u64 64),Z314⟩,⟨Z1139,(R (R Z4702 u62 62) u126 126),Z1139,Z1139⟩,⟨(R u103 Z1798 103),Z5376,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R (R Z2485 u80 80) u111 111),(R (R Z6937 u16 16) u80 80),(R (R Z2485 u80 80) u111 111),(R (R Z2485 u80 80) u111 111)⟩⟩,⟨⟨Z542,Z3660,Z542,Z542⟩,⟨Z1336,(R Z4840 u72 72),Z1336,Z1336⟩,⟨(R u109 (R u103 Z1912 103) 109),Z5587,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u60 Z2639 60),Z7278,(R u60 Z2639 60),(R u60 Z2639 60)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z2872,(R (R Z7469 u16 16) u80 80),(R u1 Z39 1)⟩,⟨Z830,Z4062,Z830,Z830⟩,⟨Z1445,Z5067,Z1445,Z1445⟩,⟨(R u106 Z2172 106),(R (R Z6321 u16 16) u80 80),(R u106 Z2172 106),(R u106 Z2172 106)⟩⟩,⟨⟨(R Z189 u72 72),(R u127 Z3299 127),Z7718,(R Z189 u72 72)⟩,⟨(R u88 Z1020 88),(R (R Z4361 u62 62) u126 126),(R u88 Z1020 88),(R u88 Z1020 88)⟩,⟨(R u127 (R u93 Z1595 93) 127),Z5238,(R u127 (R u93 Z1595 93) 127),(R u127 (R u93 Z1595 93) 127)⟩,⟨(R Z2293 u124 124),Z6829,(R Z2293 u124 124),(R Z2293 u124 124)⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z3501,(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨(R u88 Z1179 88),(R Z4751 u72 72),(R u88 Z1179 88),(R u88 Z1179 88)⟩,⟨Z1827,Z5431,Z1827,Z1827⟩,⟨(R u113 Z2516 113),Z7009,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z561,Z3758,Z561,Z561⟩,⟨Z1355,(R (R (R Z4892 u62 62) u72 72) u126 126),Z1355,Z1355⟩,⟨Z1961,(R (R Z5645 u62 62) u126 126),Z1961,Z1961⟩,⟨(R Z2679 u124 124),Z7346,(R Z2679 u124 124),(R Z2679 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R u113 Z2921 113),(R (R (R Z7485 u16 16) u64 64) u80 80),(R u65 Z71 65)⟩,⟨Z907,Z4123,Z907,Z907⟩,⟨(R u29 Z1472 29),Z5102,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u106 Z2188 106),Z6378,(R u106 Z2188 106),(R u106 Z2188 106)⟩⟩,⟨⟨Z250,Z3339,Z7748,Z250⟩,⟨Z1039,Z4426,Z1039,Z1039⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5273,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u109 Z2324 109),Z6849,(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨(R u106 Z489 106),Z3566,(R u106 Z489 106),(R u106 Z489 106)⟩,⟨(R u88 Z1238 88),(R Z4775 u72 72),(R u88 Z1238 88),(R u88 Z1238 88)⟩,⟨Z1846,Z5476,Z1846,Z1846⟩,⟨(R u113 Z2550 113),(R (R Z7076 u16 16) u80 80),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R Z588 u16 16),Z3801,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1386,Z4937,Z1386,Z1386⟩,⟨(R u103 Z2010 103),Z5713,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨Z2753,(R (R Z7408 u16 16) u80 80),Z2753,Z2753⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u127 Z3037 127),(R Z7556 u64 64),(R u65 Z118 65)⟩,⟨Z954,Z4190,Z954,Z954⟩,⟨(R u93 Z1496 93),(R (R Z5146 u62 62) u126 126),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨Z2224,(R (R Z6749 u16 16) u80 80),Z2224,Z2224⟩⟩,⟨⟨Z283,Z3397,Z7777,Z283⟩,⟨(R Z1116 u24 24),Z4568,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨(R u106 Z1752 106),Z5331,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨Z2435,Z6869,Z2435,Z2435⟩⟩,⟨⟨Z515,Z3618,Z515,Z515⟩,⟨(R u93 Z1287 93),(R Z4804 u72 72),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z1862,(R (R Z5530 u62 62) u126 126),Z1862,Z1862⟩,⟨(R u49 Z2589 49),(R (R Z7189 u16 16) u80 80),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z615,Z3835,Z615,Z615⟩,⟨Z1407,Z4969,Z1407,Z1407⟩,⟨Z2045,(R (R Z5812 u62 62) u126 126),Z2045,Z2045⟩,⟨(R Z2785 u126 126),(R (R Z7436 u16 16) u80 80),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2843,(R (R Z7456 u16 16) u80 80),(R u65 Z25 65)⟩,⟨(R Z720 u80 80),(R Z4016 u72 72),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨Z1427,Z5025,Z1427,Z1427⟩,⟨(R u45 Z2095 45),(R (R Z6174 u16 16) u80 80),(R u45 Z2095 45),(R u45 Z2095 45)⟩⟩,⟨⟨Z164,(R u45 (R u29 Z3124 29) 45),Z7697,Z164⟩,⟨Z999,Z4278,Z999,Z999⟩,⟨(R u29 Z1564 29),Z5211,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u60 Z2262 60),Z6793,(R u60 Z2262 60),(R u60 Z2262 60)⟩⟩,⟨⟨(R u103 Z342 103),Z3463,(R Z7822 u64 64),(R u103 Z342 103)⟩,⟨Z1160,(R (R Z4715 u62 62) u126 126),Z1160,Z1160⟩,⟨(R u103 Z1809 103),Z5385,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u49 Z2497 49),(R (R Z6941 u16 16) u80 80),(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨Z546,Z3689,Z546,Z546⟩,⟨Z1343,(R Z4850 u72 72),Z1343,Z1343⟩,⟨Z1936,Z5594,Z1936,Z1936⟩,⟨Z2647,(R (R Z7296 u16 16) u80 80),Z2647,Z2647⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z2877,(R (R (R Z7473 u16 16) u64 64) u80 80),(R u1 Z43 1)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4078,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1453,Z5075,Z1453,Z1453⟩,⟨(R u106 Z2176 106),(R (R Z6327 u16 16) u80 80),(R u106 Z2176 106),(R u106 Z2176 106)⟩⟩,⟨⟨(R Z193 u72 72),Z3317,Z7733,(R Z193 u72 72)⟩,⟨Z1024,Z4370,Z1024,Z1024⟩,⟨(R (R Z1629 u16 16) u64 64),Z5247,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u45 Z2300 45),Z6833,(R u45 Z2300 45),(R u45 Z2300 45)⟩⟩,⟨⟨(R u65 Z441 65),Z3508,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u88 Z1183 88),(R Z4756 u72 72),(R u88 Z1183 88),(R u88 Z1183 88)⟩,⟨Z1831,Z5438,Z1831,Z1831⟩,⟨(R u113 Z2521 113),Z7017,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z565,Z3762,Z565,Z565⟩,⟨Z1359,Z4907,Z1359,Z1359⟩,⟨Z1967,Z5658,Z1967,Z1967⟩,⟨Z2705,(R Z7369 u64 64),Z2705,Z2705⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z2942 u125 125),Z7490,(R u1 Z90 1)⟩,⟨Z924,Z4134,Z924,Z924⟩,⟨(R u29 Z1476 29),(R (R Z5113 u62 62) u126 126),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨Z2199,Z6538,Z2199,Z2199⟩⟩,⟨⟨Z258,Z3357,(R Z7758 u64 64),Z258⟩,⟨(R u29 Z1057 29),(R (R Z4506 u62 62) u126 126),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5283 u62 62) u126 126),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u45 Z2331 45),Z6854,(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨Z496,Z3577,Z496,Z496⟩,⟨(R u88 (R Z1248 u72 72) 88),(R Z4786 u72 72),(R u88 (R Z1248 u72 72) 88),(R u88 (R Z1248 u72 72) 88)⟩,⟨Z1850,(R (R Z5501 u62 62) u126 126),Z1850,Z1850⟩,⟨(R u113 Z2554 113),(R (R Z7080 u16 16) u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z594,Z3814,Z594,Z594⟩,⟨Z1391,Z4941,Z1391,Z1391⟩,⟨(R u103 Z2019 103),(R (R Z5741 u62 62) u126 126),(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨(R Z2758 u62 62),(R (R Z7413 u16 16) u80 80),(R Z2758 u62 62),(R Z2758 u62 62)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R u127 Z3044 127),(R Z7587 u64 64),(R u65 Z128 65)⟩,⟨Z960,Z4202,Z960,Z960⟩,⟨(R u29 Z1502 29),(R (R Z5163 u62 62) u126 126),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨Z2235,Z6771,Z2235,Z2235⟩⟩,⟨⟨Z293,Z3417,Z7785,Z293⟩,⟨(R u88 Z1122 88),Z4598,(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨(R u106 Z1756 106),Z5341,(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R Z2457 u16 16),Z6875,(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨Z522,Z3633,Z522,Z522⟩,⟨Z1307,(R Z4815 u72 72),Z1307,Z1307⟩,⟨Z1866,(R (R Z5540 u62 62) u126 126),Z1866,Z1866⟩,⟨(R u113 Z2603 113),(R (R Z7195 u16 16) u80 80),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z3858,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1411,(R (R Z4977 u62 62) u126 126),Z1411,Z1411⟩,⟨Z2049,Z5954,Z2049,Z2049⟩,⟨Z2794,(R (R Z7440 u16 16) u80 80),Z2794,Z2794⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z2864 u24 24) u64 64),(R (R Z7461 u16 16) u80 80),(R u65 Z29 65)⟩,⟨(R Z745 u16 16),(R (R (R Z4041 u62 62) u72 72) u126 126),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u60 Z1431 60),(R (R Z5045 u62 62) u126 126),(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R u109 (R u106 Z2116 106) 109),(R (R Z6305 u16 16) u80 80),(R u109 (R u106 Z2116 106) 109),(R u109 (R u106 Z2116 106) 109)⟩⟩,⟨⟨Z175,(R u127 Z3246 127),Z7705,Z175⟩,⟨Z1009,Z4314,Z1009,Z1009⟩,⟨(R u93 Z1581 93),Z5218,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u106 Z2272 106),Z6801,(R u106 Z2272 106),(R u106 Z2272 106)⟩⟩,⟨⟨(R Z347 u72 72),Z3488,(R Z7832 u64 64),(R Z347 u72 72)⟩,⟨(R Z1169 u24 24),(R Z4738 u72 72),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z1819,Z5404,Z1819,Z1819⟩,⟨(R u113 Z2508 113),(R (R (R Z6945 u16 16) u64 64) u80 80),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z551,Z3718,Z551,Z551⟩,⟨Z1347,(R Z4859 u72 72),Z1347,Z1347⟩,⟨Z1945,Z5604,Z1945,Z1945⟩,⟨Z2664,(R (R Z7300 u16 16) u80 80),Z2664,Z2664⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u88 Z2882 88),(R (R Z7477 u16 16) u80 80),(R u65 Z63 65)⟩,⟨Z883,Z4087,Z883,Z883⟩,⟨(R Z1462 u124 124),Z5084,(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u106 Z2180 106),(R (R Z6339 u16 16) u80 80),(R u106 Z2180 106),(R u106 Z2180 106)⟩⟩,⟨⟨(R u65 Z221 65),Z3321,Z7738,(R u65 Z221 65)⟩,⟨(R u88 Z1028 88),Z4386,(R u88 Z1028 88),(R u88 Z1028 88)⟩,⟨(R u88 Z1637 88),Z5258,(R u88 Z1637 88),(R u88 Z1637 88)⟩,⟨(R u45 Z2304 45),Z6839,(R u45 Z2304 45),(R u45 Z2304 45)⟩⟩,⟨⟨Z459,Z3531,Z459,Z459⟩,⟨Z1193,(R (R (R Z4766 u62 62) u72 72) u126 126),Z1193,Z1193⟩,⟨Z1835,(R (R Z5452 u62 62) u126 126),Z1835,Z1835⟩,⟨(R u49 Z2525 49),(R Z7067 u64 64),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z573,Z3767,Z573,Z573⟩,⟨Z1369,Z4921,Z1369,Z1369⟩,⟨Z1972,(R (R Z5678 u62 62) u126 126),Z1972,Z1972⟩,⟨(R u113 Z2720 113),(R (R Z7398 u16 16) u80 80),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z2971 u42 42) u62 62),(R Z7500 u64 64),(R u1 Z100 1)⟩,⟨Z929,Z4150,Z929,Z929⟩,⟨(R u93 Z1485 93),Z5122,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2211,Z6606,Z2211,Z2211⟩⟩,⟨⟨Z262,Z3375,(R Z7768 u64 64),Z262⟩,⟨(R u93 Z1082 93),Z4516,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1712,(R (R Z5305 u62 62) u126 126),Z1712,Z1712⟩,⟨(R u109 Z2357 109),Z6858,(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨(R u106 Z500 106),Z3591,(R u106 Z500 106),(R u106 Z500 106)⟩,⟨(R u88 (R Z1252 u72 72) 88),(R Z4790 u72 72),(R u88 (R Z1252 u72 72) 88),(R u88 (R Z1252 u72 72) 88)⟩,⟨Z1854,Z5511,Z1854,Z1854⟩,⟨(R u113 Z2558 113),Z7147,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z601,Z3821,Z601,Z601⟩,⟨Z1395,Z4948,Z1395,Z1395⟩,⟨(R (R u103 Z2027 103) u111 111),(R (R Z5759 u62 62) u126 126),(R (R u103 Z2027 103) u111 111),(R (R u103 Z2027 103) u111 111)⟩,⟨Z2772,(R (R Z7417 u16 16) u80 80),Z2772,Z2772⟩⟩⟩,⟨⟨⟨Z141,(R u60 Z3056 60),(R Z7604 u64 64),Z141⟩,⟨Z979,Z4218,Z979,Z979⟩,⟨(R u29 Z1508 29),Z5195,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R Z2240 u111 111),(R (R Z6780 u16 16) u80 80),(R Z2240 u111 111),(R Z2240 u111 111)⟩⟩,⟨⟨(R Z297 u72 72),Z3428,(R Z7796 u64 64),(R Z297 u72 72)⟩,⟨Z1128,(R (R Z4615 u62 62) u126 126),Z1128,Z1128⟩,⟨Z1773,(R (R Z5350 u62 62) u126 126),Z1773,Z1773⟩,⟨(R (R Z2461 u16 16) u64 64),(R Z6883 u64 64),(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩⟩,⟨⟨Z529,Z3641,Z529,Z529⟩,⟨Z1321,(R (R (R Z4824 u62 62) u72 72) u126 126),Z1321,Z1321⟩,⟨Z1870,(R (R Z5549 u62 62) u126 126),Z1870,Z1870⟩,⟨(R u113 Z2613 113),(R (R Z7200 u16 16) u80 80),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z3864,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1415,(R (R Z4989 u62 62) u126 126),Z1415,Z1415⟩,⟨(R u103 Z2057 103),Z5978,(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨(R u103 Z2816 103),(R (R Z7444 u16 16) u80 80),(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R u127 (R u103 Z2827 103) 127),(R (R Z7449 u16 16) u80 80),(R u1 Z18 1)⟩,⟨(R Z694 u16 16),(R Z3974 u72 72),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u60 Z1420 60),Z5002,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u103 Z2064 103),(R Z6026 u64 64),(R u103 Z2064 103),(R u103 Z2064 103)⟩⟩,⟨⟨Z153,(R u60 Z3068 60),(R Z7617 u64 64),Z153⟩,⟨Z988,Z4240,Z988,Z988⟩,⟨(R u93 Z1532 93),Z5202,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨Z2249,(R (R Z6786 u16 16) u80 80),Z2249,Z2249⟩⟩,⟨⟨Z305,Z3452,(R Z7807 u64 64),Z305⟩,⟨(R u88 Z1135 88),(R (R Z4687 u62 62) u126 126),(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨(R Z1791 u39 39),Z5368,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R Z2482 u111 111),(R (R Z6933 u16 16) u80 80),(R Z2482 u111 111),(R Z2482 u111 111)⟩⟩,⟨⟨Z536,Z3649,Z536,Z536⟩,⟨Z1329,(R Z4834 u72 72),Z1329,Z1329⟩,⟨(R u109 Z1905 109),Z5577,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2628,Z7267,Z2628,Z2628⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z2869,(R (R Z7466 u16 16) u80 80),(R u1 Z36 1)⟩,⟨(R (R Z772 u80 80) u111 111),Z4051,(R (R Z772 u80 80) u111 111),(R (R Z772 u80 80) u111 111)⟩,⟨Z1441,Z5062,Z1441,Z1441⟩,⟨(R u106 Z2166 106),(R (R Z6314 u16 16) u80 80),(R u106 Z2166 106),(R u106 Z2166 106)⟩⟩,⟨⟨Z183,(R u127 (R (R Z3261 u111 111) u125 125) 127),Z7710,Z183⟩,⟨Z1017,Z4346,Z1017,Z1017⟩,⟨(R u127 (R u93 Z1592 93) 127),(R (R Z5233 u62 62) u126 126),(R u127 (R u93 Z1592 93) 127),(R u127 (R u93 Z1592 93) 127)⟩,⟨(R u106 Z2281 106),Z6812,(R u106 Z2281 106),(R u106 Z2281 106)⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z3496,(R Z7842 u64 64),(R (R Z374 u16 16) u24 24)⟩,⟨(R u88 Z1175 88),(R Z4745 u72 72),(R u88 Z1175 88),(R u88 Z1175 88)⟩,⟨Z1824,Z5418,Z1824,Z1824⟩,⟨(R u113 Z2513 113),Z6988,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z558,Z3735,Z558,Z558⟩,⟨Z1352,(R Z4871 u72 72),Z1352,Z1352⟩,⟨Z1951,Z5620,Z1951,Z1951⟩,⟨(R Z2676 u124 124),(R (R (R Z7306 u16 16) u64 64) u80 80),(R Z2676 u124 124),(R Z2676 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z2893,(R (R (R Z7482 u16 16) u64 64) u80 80),(R u65 Z68 65)⟩,⟨Z904,(R (R Z4115 u62 62) u126 126),Z904,Z904⟩,⟨(R u29 Z1469 29),Z5097,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u106 Z2185 106),(R (R (R Z6346 u16 16) u64 64) u80 80),(R u106 Z2185 106),(R u106 Z2185 106)⟩⟩,⟨⟨Z244,Z3333,Z7745,Z244⟩,⟨(R u88 Z1033 88),(R (R Z4414 u62 62) u126 126),(R u88 Z1033 88),(R u88 Z1033 88)⟩,⟨(R u88 Z1647 88),(R (R Z5266 u62 62) u126 126),(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R u109 Z2315 109),Z6845,(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨(R Z483 u42 42),Z3540,(R Z483 u42 42),(R Z483 u42 42)⟩,⟨(R u88 Z1232 88),(R Z4772 u72 72),(R u88 Z1232 88),(R u88 Z1232 88)⟩,⟨Z1843,Z5464,Z1843,Z1843⟩,⟨(R u49 Z2531 49),(R (R Z7073 u16 16) u80 80),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z581,Z3794,Z581,Z581⟩,⟨Z1383,Z4931,Z1383,Z1383⟩,⟨(R u103 Z2006 103),Z5708,(R u103 Z2006 103),(R u103 Z2006 103)⟩,⟨Z2744,(R (R Z7405 u16 16) u80 80),Z2744,Z2744⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u60 Z3003 60),Z7547,(R u65 Z115 65)⟩,⟨Z934,(R (R Z4182 u62 62) u126 126),Z934,Z934⟩,⟨(R u93 Z1491 93),Z5139,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨Z2217,(R (R Z6733 u16 16) u80 80),Z2217,Z2217⟩⟩,⟨⟨Z270,Z3392,Z7774,Z270⟩,⟨Z1102,(R (R Z4547 u62 62) u126 126),Z1102,Z1102⟩,⟨(R Z1737 u42 42),(R (R Z5325 u62 62) u126 126),(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u45 Z2383 45),Z6864,(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨(R u106 Z505 106),Z3615,(R u106 Z505 106),(R u106 Z505 106)⟩,⟨(R u29 Z1267 29),(R Z4801 u72 72),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z1859,Z5522,Z1859,Z1859⟩,⟨(R u49 Z2579 49),(R (R Z7173 u16 16) u80 80),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R Z612 u80 80),Z3830,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1403,Z4961,Z1403,Z1403⟩,⟨Z2042,(R (R Z5784 u62 62) u126 126),Z2042,Z2042⟩,⟨(R Z2782 u126 126),(R (R (R Z7422 u16 16) u64 64) u80 80),(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u127 (R u103 Z2833 103) 127),(R (R Z7453 u16 16) u80 80),(R u65 Z22 65)⟩,⟨Z715,(R Z4002 u72 72),Z715,Z715⟩,⟨Z1424,Z5012,Z1424,Z1424⟩,⟨Z2073,Z6083,Z2073,Z2073⟩⟩,⟨⟨Z161,(R (R u60 Z3075 60) u64 64),Z7689,Z161⟩,⟨Z993,Z4254,Z993,Z993⟩,⟨(R u29 Z1554 29),Z5208,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u60 Z2259 60),(R (R Z6790 u16 16) u80 80),(R u60 Z2259 60),(R u60 Z2259 60)⟩⟩,⟨⟨Z317,Z3458,(R Z7817 u64 64),Z317⟩,⟨Z1140,(R (R Z4703 u62 62) u126 126),Z1140,Z1140⟩,⟨Z1799,Z5377,Z1799,Z1799⟩,⟨(R (R Z2486 u80 80) u111 111),(R (R Z6938 u16 16) u80 80),(R (R Z2486 u80 80) u111 111),(R (R Z2486 u80 80) u111 111)⟩⟩,⟨⟨Z543,Z3672,Z543,Z543⟩,⟨Z1337,(R Z4844 u72 72),Z1337,Z1337⟩,⟨(R u109 Z1917 109),Z5588,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u60 Z2643 60),(R Z7282 u64 64),(R u60 Z2643 60),(R u60 Z2643 60)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u88 Z2873 88),(R (R Z7470 u16 16) u80 80),(R u1 Z40 1)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4068,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1447,Z5069,Z1447,Z1447⟩,⟨(R u106 Z2173 106),(R (R Z6322 u16 16) u80 80),(R u106 Z2173 106),(R u106 Z2173 106)⟩⟩,⟨⟨(R Z190 u72 72),(R u127 Z3300 127),(R Z7726 u64 64),(R Z190 u72 72)⟩,⟨(R u88 Z1021 88),(R (R Z4362 u62 62) u126 126),(R u88 Z1021 88),(R u88 Z1021 88)⟩,⟨Z1606,Z5242,Z1606,Z1606⟩,⟨(R u45 Z2297 45),Z6830,(R u45 Z2297 45),(R u45 Z2297 45)⟩⟩,⟨⟨(R u1 Z408 1),Z3503,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u88 Z1180 88),(R Z4752 u72 72),(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨Z1828,Z5432,Z1828,Z1828⟩,⟨(R u113 Z2517 113),Z7011,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z562,Z3759,Z562,Z562⟩,⟨Z1356,(R (R (R Z4896 u62 62) u72 72) u126 126),Z1356,Z1356⟩,⟨Z1962,(R (R Z5648 u62 62) u126 126),Z1962,Z1962⟩,⟨(R Z2680 u124 124),Z7351,(R Z2680 u124 124),(R Z2680 u124 124)⟩⟩⟩,⟨⟨⟨Z87,(R u113 Z2933 113),(R (R Z7486 u16 16) u80 80),Z87⟩,⟨Z908,Z4124,Z908,Z908⟩,⟨(R u29 Z1473 29),Z5104,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2189,Z6426,Z2189,Z2189⟩⟩,⟨⟨Z251,Z3341,Z7749,Z251⟩,⟨Z1042,Z4434,Z1042,Z1042⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5275 u62 62) u126 126),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u109 Z2326 109),Z6850,(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨Z491,Z3572,Z491,Z491⟩,⟨(R u88 Z1240 88),(R Z4780 u72 72),(R u88 Z1240 88),(R u88 Z1240 88)⟩,⟨Z1847,Z5477,Z1847,Z1847⟩,⟨(R u113 Z2551 113),(R (R Z7077 u16 16) u80 80),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R Z590 u16 16),Z3810,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1388,Z4938,Z1388,Z1388⟩,⟨(R u103 Z2013 103),(R (R Z5715 u62 62) u126 126),(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R Z2755 u62 62),(R (R Z7409 u16 16) u80 80),(R Z2755 u62 62),(R Z2755 u62 62)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u127 Z3038 127),Z7580,(R u65 Z125 65)⟩,⟨Z957,Z4194,Z957,Z957⟩,⟨(R (R u93 Z1499 93) u125 125),(R (R Z5155 u62 62) u126 126),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨Z2225,Z6759,Z2225,Z2225⟩⟩,⟨⟨Z290,Z3399,Z7780,Z290⟩,⟨(R Z1118 u24 24),(R (R Z4582 u62 62) u126 126),(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨(R u106 Z1753 106),Z5336,(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨Z2440,Z6872,Z2440,Z2440⟩⟩,⟨⟨Z516,Z3619,Z516,Z516⟩,⟨(R u93 Z1292 93),(R Z4809 u72 72),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z1863,Z5532,Z1863,Z1863⟩,⟨(R u49 Z2590 49),(R (R Z7191 u16 16) u80 80),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R Z616 u80 80),Z3842,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨Z1408,Z4970,Z1408,Z1408⟩,⟨Z2046,(R (R Z5855 u62 62) u126 126),Z2046,Z2046⟩,⟨(R Z2786 u126 126),(R (R Z7437 u16 16) u80 80),(R Z2786 u126 126),(R Z2786 u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z2846,(R (R Z7457 u16 16) u80 80),(R u65 Z26 65)⟩,⟨(R Z721 u80 80),(R Z4027 u72 72),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u60 Z1428 60),(R (R Z5027 u62 62) u126 126),(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R u45 Z2096 45),(R (R Z6234 u16 16) u80 80),(R u45 Z2096 45),(R u45 Z2096 45)⟩⟩,⟨⟨Z165,(R u45 (R u29 Z3125 29) 45),Z7698,Z165⟩,⟨Z1003,Z4290,Z1003,Z1003⟩,⟨(R u29 Z1565 29),Z5212,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R Z2264 u42 42),Z6795,(R Z2264 u42 42),(R Z2264 u42 42)⟩⟩,⟨⟨(R u103 Z344 103),Z3464,Z7823,(R u103 Z344 103)⟩,⟨Z1161,(R (R Z4716 u62 62) u126 126),Z1161,Z1161⟩,⟨(R u103 Z1810 103),Z5386,(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨(R u49 Z2505 49),(R (R Z6942 u16 16) u80 80),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z547,Z3690,Z547,Z547⟩,⟨Z1344,(R Z4853 u72 72),Z1344,Z1344⟩,⟨Z1937,Z5598,Z1937,Z1937⟩,⟨(R u60 Z2648 60),(R (R Z7297 u16 16) u80 80),(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u88 Z2879 88),(R (R Z7474 u16 16) u80 80),(R u1 Z44 1)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4079,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1456,Z5078,Z1456,Z1456⟩,⟨(R u106 Z2177 106),(R (R Z6330 u16 16) u80 80),(R u106 Z2177 106),(R u106 Z2177 106)⟩⟩,⟨⟨Z194,Z3318,Z7734,Z194⟩,⟨Z1025,Z4374,Z1025,Z1025⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),Z5249,(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u45 Z2301 45),Z6834,(R u45 Z2301 45),(R u45 Z2301 45)⟩⟩,⟨⟨(R u65 Z446 65),Z3512,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u88 Z1184 88),(R Z4757 u72 72),(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨Z1832,Z5439,Z1832,Z1832⟩,⟨Z2522,(R Z7021 u64 64),Z2522,Z2522⟩⟩,⟨⟨Z567,Z3763,Z567,Z567⟩,⟨Z1360,Z4908,Z1360,Z1360⟩,⟨Z1968,(R (R Z5661 u62 62) u126 126),Z1968,Z1968⟩,⟨(R u113 Z2708 113),Z7372,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z2946,Z7494,(R u1 Z91 1)⟩,⟨Z926,Z4138,Z926,Z926⟩,⟨(R u29 Z1477 29),Z5115,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2203,Z6546,Z2203,Z2203⟩⟩,⟨⟨Z259,Z3359,(R Z7762 u64 64),Z259⟩,⟨(R u93 Z1070 93),(R (R Z4507 u62 62) u126 126),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5298,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u45 Z2333 45),(R Z6855 u64 64),(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨Z497,Z3579,Z497,Z497⟩,⟨(R u88 Z1249 88),(R Z4787 u72 72),(R u88 Z1249 88),(R u88 Z1249 88)⟩,⟨Z1851,(R (R Z5504 u62 62) u126 126),Z1851,Z1851⟩,⟨(R u113 Z2555 113),(R (R (R Z7081 u16 16) u64 64) u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z595,Z3816,Z595,Z595⟩,⟨Z1392,Z4942,Z1392,Z1392⟩,⟨(R u103 Z2022 103),(R (R Z5745 u62 62) u126 126),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2763,(R (R Z7414 u16 16) u80 80),Z2763,Z2763⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z3049 u124 124),Z7589,(R u65 Z129 65)⟩,⟨Z962,Z4206,Z962,Z962⟩,⟨(R u29 Z1503 29),(R (R Z5181 u62 62) u126 126),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R Z2236 u111 111),Z6774,(R Z2236 u111 111),(R Z2236 u111 111)⟩⟩,⟨⟨(R Z294 u72 72),Z3422,(R Z7786 u64 64),(R Z294 u72 72)⟩,⟨(R u88 Z1124 88),Z4599,(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨(R u106 Z1758 106),Z5343,(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z6877 u64 64),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩⟩,⟨⟨Z524,Z3635,Z524,Z524⟩,⟨Z1315,(R Z4816 u72 72),Z1315,Z1315⟩,⟨Z1867,Z5542,Z1867,Z1867⟩,⟨(R u113 Z2604 113),(R (R Z7196 u16 16) u80 80),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),Z3860,(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨Z1412,Z4979,Z1412,Z1412⟩,⟨Z2050,Z5958,Z2050,Z2050⟩,⟨(R (R Z2808 u39 39) u63 63),(R (R Z7441 u16 16) u80 80),(R (R Z2808 u39 39) u63 63),(R (R Z2808 u39 39) u63 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z2865 u24 24) u64 64),(R (R Z7462 u16 16) u80 80),(R u65 Z30 65)⟩,⟨(R Z746 u16 16),(R (R (R Z4042 u62 62) u72 72) u126 126),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u60 Z1432 60),(R (R Z5049 u62 62) u126 126),(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u109 Z2121 109),(R (R Z6306 u16 16) u80 80),(R u109 Z2121 109),(R u109 Z2121 109)⟩⟩,⟨⟨Z176,(R u127 Z3255 127),Z7706,Z176⟩,⟨(R Z1010 u24 24),Z4318,(R Z1010 u24 24),(R Z1010 u24 24)⟩,⟨(R u93 Z1582 93),(R (R Z5220 u62 62) u126 126),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨Z2273,(R Z6805 u64 64),Z2273,Z2273⟩⟩,⟨⟨Z354,Z3489,Z7833,Z354⟩,⟨(R Z1170 u24 24),(R Z4739 u72 72),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z1820,(R (R Z5406 u62 62) u126 126),Z1820,Z1820⟩,⟨(R u113 Z2509 113),Z6965,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z554,Z3719,Z554,Z554⟩,⟨Z1348,(R Z4863 u72 72),Z1348,Z1348⟩,⟨Z1946,(R (R Z5606 u62 62) u126 126),Z1946,Z1946⟩,⟨Z2667,(R (R Z7301 u16 16) u80 80),Z2667,Z2667⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z2883,(R (R (R Z7478 u16 16) u64 64) u80 80),(R u65 Z64 65)⟩,⟨Z894,Z4099,Z894,Z894⟩,⟨(R Z1463 u124 124),(R (R Z5086 u62 62) u126 126),(R Z1463 u124 124),(R Z1463 u124 124)⟩,⟨(R u106 Z2181 106),(R (R Z6341 u16 16) u80 80),(R u106 Z2181 106),(R u106 Z2181 106)⟩⟩,⟨⟨(R u65 Z226 65),Z3323,(R Z7740 u64 64),(R u65 Z226 65)⟩,⟨Z1029,Z4398,Z1029,Z1029⟩,⟨Z1639,Z5259,Z1639,Z1639⟩,⟨(R u45 Z2306 45),Z6840,(R u45 Z2306 45),(R u45 Z2306 45)⟩⟩,⟨⟨Z465,Z3534,Z465,Z465⟩,⟨Z1200,(R Z4768 u72 72),Z1200,Z1200⟩,⟨Z1836,Z5454,Z1836,Z1836⟩,⟨(R u49 Z2526 49),(R (R Z7068 u16 16) u80 80),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z574,Z3769,Z574,Z574⟩,⟨Z1374,Z4922,Z1374,Z1374⟩,⟨Z1974,Z5693,Z1974,Z1974⟩,⟨(R u113 Z2726 113),(R (R Z7400 u16 16) u80 80),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u106 Z2982 106),Z7516,(R u1 Z101 1)⟩,⟨Z930,Z4154,Z930,Z930⟩,⟨(R u93 Z1486 93),Z5123,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2212,Z6618,Z2212,Z2212⟩⟩,⟨⟨Z263,Z3378,Z7769,Z263⟩,⟨(R u93 Z1083 93),Z4518,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R Z1733 u42 42),(R (R Z5308 u62 62) u126 126),(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨(R u109 Z2359 109),Z6860,(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨(R u106 Z501 106),Z3593,(R u106 Z501 106),(R u106 Z501 106)⟩,⟨(R u88 (R Z1253 u72 72) 88),(R Z4793 u72 72),(R u88 (R Z1253 u72 72) 88),(R u88 (R Z1253 u72 72) 88)⟩,⟨Z1855,Z5515,Z1855,Z1855⟩,⟨Z2574,(R Z7151 u64 64),Z2574,Z2574⟩⟩,⟨⟨Z605,Z3823,Z605,Z605⟩,⟨Z1396,(R (R Z4950 u62 62) u126 126),Z1396,Z1396⟩,⟨(R (R u103 Z2028 103) u111 111),Z5774,(R (R u103 Z2028 103) u111 111),(R (R u103 Z2028 103) u111 111)⟩,⟨Z2773,(R (R Z7418 u16 16) u80 80),Z2773,Z2773⟩⟩⟩,⟨⟨⟨Z146,(R u60 Z3060 60),Z7607,Z146⟩,⟨Z983,Z4220,Z983,Z983⟩,⟨(R u93 Z1527 93),Z5196,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R Z2241 u111 111),(R (R Z6782 u16 16) u80 80),(R Z2241 u111 111),(R Z2241 u111 111)⟩⟩,⟨⟨Z298,Z3432,Z7797,Z298⟩,⟨Z1131,(R (R Z4616 u62 62) u126 126),Z1131,Z1131⟩,⟨(R Z1786 u39 39),Z5352,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨Z2472,(R (R Z6886 u16 16) u80 80),Z2472,Z2472⟩⟩,⟨⟨Z530,Z3642,Z530,Z530⟩,⟨Z1322,(R Z4826 u72 72),Z1322,Z1322⟩,⟨Z1871,Z5555,Z1871,Z1871⟩,⟨(R u113 Z2614 113),(R (R (R Z7201 u16 16) u64 64) u80 80),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z3866,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1416,Z4991,Z1416,Z1416⟩,⟨(R u103 Z2058 103),Z5990,(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨(R u103 Z2819 103),(R (R Z7445 u16 16) u80 80),(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R u103 Z2829 103),(R (R Z7450 u16 16) u80 80),(R u65 Z19 65)⟩,⟨(R Z695 u16 16),(R Z3975 u72 72),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1421,Z5003,Z1421,Z1421⟩,⟨Z2067,Z6030,Z2067,Z2067⟩⟩,⟨⟨Z158,(R u60 Z3072 60),Z7618,Z158⟩,⟨Z989,(R (R Z4246 u62 62) u126 126),Z989,Z989⟩,⟨(R u93 Z1534 93),Z5203,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u60 Z2250 60),(R (R Z6787 u16 16) u80 80),(R u60 Z2250 60),(R u60 Z2250 60)⟩⟩,⟨⟨Z306,Z3454,Z7808,Z306⟩,⟨(R u88 Z1136 88),(R (R Z4688 u62 62) u126 126),(R u88 Z1136 88),(R u88 Z1136 88)⟩,⟨(R u103 Z1796 103),(R (R Z5371 u62 62) u126 126),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R (R Z2483 u80 80) u111 111),(R (R Z6935 u16 16) u80 80),(R (R Z2483 u80 80) u111 111),(R (R Z2483 u80 80) u111 111)⟩⟩,⟨⟨Z539,Z3651,Z539,Z539⟩,⟨Z1330,(R (R (R Z4836 u62 62) u72 72) u126 126),Z1330,Z1330⟩,⟨(R u109 Z1906 109),(R (R Z5579 u62 62) u126 126),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u60 Z2633 60),Z7268,(R u60 Z2633 60),(R u60 Z2633 60)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u88 Z2870 88),(R (R (R Z7467 u16 16) u64 64) u80 80),(R u1 Z37 1)⟩,⟨(R (R Z773 u80 80) u111 111),Z4054,(R (R Z773 u80 80) u111 111),(R (R Z773 u80 80) u111 111)⟩,⟨Z1442,Z5063,Z1442,Z1442⟩,⟨(R u106 Z2170 106),(R (R Z6315 u16 16) u80 80),(R u106 Z2170 106),(R u106 Z2170 106)⟩⟩,⟨⟨Z187,(R u127 (R (R Z3263 u111 111) u125 125) 127),Z7713,Z187⟩,⟨Z1018,Z4347,Z1018,Z1018⟩,⟨(R u93 Z1593 93),Z5235,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u106 Z2283 106),Z6813,(R u106 Z2283 106),(R u106 Z2283 106)⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z3498,(R Z7852 u64 64),(R (R Z377 u16 16) u24 24)⟩,⟨(R u88 Z1177 88),(R Z4747 u72 72),(R u88 Z1177 88),(R u88 Z1177 88)⟩,⟨Z1825,Z5420,Z1825,Z1825⟩,⟨(R u113 Z2514 113),Z6994,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z559,Z3741,Z559,Z559⟩,⟨Z1353,(R Z4872 u72 72),Z1353,Z1353⟩,⟨Z1954,(R (R Z5623 u62 62) u126 126),Z1954,Z1954⟩,⟨Z2677,Z7344,Z2677,Z2677⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u49 Z2902 49),(R (R Z7483 u16 16) u80 80),(R u65 Z69 65)⟩,⟨Z905,(R (R Z4116 u62 62) u126 126),Z905,Z905⟩,⟨(R u29 Z1470 29),Z5098,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u106 Z2186 106),(R (R (R Z6347 u16 16) u64 64) u80 80),(R u106 Z2186 106),(R u106 Z2186 106)⟩⟩,⟨⟨Z247,Z3335,Z7746,Z247⟩,⟨(R u88 Z1034 88),(R (R Z4415 u62 62) u126 126),(R u88 Z1034 88),(R u88 Z1034 88)⟩,⟨(R u88 Z1650 88),Z5268,(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u109 Z2317 109),(R Z6847 u64 64),(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨Z486,Z3542,Z486,Z486⟩,⟨(R u88 Z1234 88),(R Z4773 u72 72),(R u88 Z1234 88),(R u88 Z1234 88)⟩,⟨Z1844,(R (R Z5471 u62 62) u126 126),Z1844,Z1844⟩,⟨(R u49 Z2532 49),(R (R Z7074 u16 16) u80 80),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z585,Z3799,Z585,Z585⟩,⟨Z1384,Z4932,Z1384,Z1384⟩,⟨(R u103 Z2007 103),Z5711,(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨Z2746,(R (R Z7406 u16 16) u80 80),Z2746,Z2746⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R u60 Z3008 60),(R Z7551 u64 64),(R u65 Z116 65)⟩,⟨Z936,(R (R Z4183 u62 62) u126 126),Z936,Z936⟩,⟨(R u93 Z1493 93),Z5143,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2218,Z6743,Z2218,Z2218⟩⟩,⟨⟨Z281,Z3393,(R Z7775 u64 64),Z281⟩,⟨Z1113,(R (R Z4548 u62 62) u126 126),Z1113,Z1113⟩,⟨(R u106 Z1749 106),Z5327,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u45 Z2386 45),Z6867,(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨Z506,Z3616,Z506,Z506⟩,⟨(R u93 Z1281 93),(R Z4802 u72 72),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1860,Z5527,Z1860,Z1860⟩,⟨(R u49 Z2587 49),(R Z7187 u64 64),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R Z613 u80 80),Z3831,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1404,(R (R Z4964 u62 62) u126 126),Z1404,Z1404⟩,⟨Z2043,(R (R Z5805 u62 62) u126 126),Z2043,Z2043⟩,⟨Z2783,(R (R Z7434 u16 16) u80 80),Z2783,Z2783⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z2840,(R (R Z7454 u16 16) u80 80),(R u65 Z23 65)⟩,⟨(R Z718 u80 80),(R Z4005 u72 72),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨Z1425,Z5015,Z1425,Z1425⟩,⟨(R Z2082 u72 72),(R (R Z6110 u16 16) u80 80),(R Z2082 u72 72),(R Z2082 u72 72)⟩⟩,⟨⟨Z162,(R (R u60 Z3077 60) u64 64),Z7691,Z162⟩,⟨Z997,Z4258,Z997,Z997⟩,⟨(R u29 Z1555 29),Z5209,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨Z2260,(R (R Z6791 u16 16) u80 80),Z2260,Z2260⟩⟩,⟨⟨(R Z323 u39 39),Z3460,Z7818,(R Z323 u39 39)⟩,⟨Z1146,(R (R Z4704 u62 62) u126 126),Z1146,Z1146⟩,⟨Z1800,Z5378,Z1800,Z1800⟩,⟨(R u49 Z2490 49),(R (R Z6939 u16 16) u80 80),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z544,Z3675,Z544,Z544⟩,⟨Z1341,(R (R (R Z4847 u62 62) u72 72) u126 126),Z1341,Z1341⟩,⟨Z1924,Z5589,Z1924,Z1924⟩,⟨(R u60 Z2645 60),(R (R Z7293 u16 16) u80 80),(R u60 Z2645 60),(R u60 Z2645 60)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u88 Z2875 88),(R (R Z7471 u16 16) u80 80),(R u1 Z41 1)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4070,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1450,(R (R Z5071 u62 62) u126 126),Z1450,Z1450⟩,⟨(R u106 Z2174 106),(R (R Z6323 u16 16) u80 80),(R u106 Z2174 106),(R u106 Z2174 106)⟩⟩,⟨⟨Z191,Z3310,(R Z7729 u64 64),Z191⟩,⟨(R u88 Z1022 88),(R (R Z4363 u62 62) u126 126),(R u88 Z1022 88),(R u88 Z1022 88)⟩,⟨(R (R Z1627 u16 16) u24 24),Z5243,(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u45 Z2298 45),Z6831,(R u45 Z2298 45),(R u45 Z2298 45)⟩⟩,⟨⟨(R u65 Z434 65),Z3505,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u88 Z1181 88),(R Z4753 u72 72),(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨Z1829,Z5433,Z1829,Z1829⟩,⟨(R u113 Z2518 113),Z7013,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z563,Z3760,Z563,Z563⟩,⟨Z1357,(R (R (R Z4899 u62 62) u72 72) u126 126),Z1357,Z1357⟩,⟨Z1963,Z5653,Z1963,Z1963⟩,⟨Z2681,(R Z7352 u64 64),Z2681,Z2681⟩⟩⟩,⟨⟨⟨Z88,(R u113 Z2934 113),(R (R (R Z7487 u16 16) u64 64) u80 80),Z88⟩,⟨Z920,Z4126,Z920,Z920⟩,⟨(R u29 Z1474 29),Z5106,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2197,Z6502,Z2197,Z2197⟩⟩,⟨⟨Z255,Z3351,(R Z7753 u64 64),Z255⟩,⟨(R u29 Z1044 29),(R (R Z4462 u62 62) u126 126),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5280,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R (R (R u109 Z2328 109) u111 111) u125 125),Z6851,(R (R (R u109 Z2328 109) u111 111) u125 125),(R (R (R u109 Z2328 109) u111 111) u125 125)⟩⟩,⟨⟨(R u106 Z492 106),Z3574,(R u106 Z492 106),(R u106 Z492 106)⟩,⟨(R u88 Z1242 88),(R (R (R Z4782 u62 62) u72 72) u126 126),(R u88 Z1242 88),(R u88 Z1242 88)⟩,⟨Z1848,(R (R Z5479 u62 62) u126 126),Z1848,Z1848⟩,⟨(R u113 Z2552 113),(R (R Z7078 u16 16) u80 80),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R Z591 u16 16),Z3811,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1389,Z4939,Z1389,Z1389⟩,⟨(R u103 Z2015 103),(R (R Z5723 u62 62) u126 126),(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨(R Z2756 u62 62),(R (R (R Z7410 u16 16) u64 64) u80 80),(R Z2756 u62 62),(R Z2756 u62 62)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u127 Z3042 127),Z7582,(R u65 Z126 65)⟩,⟨Z958,Z4198,Z958,Z958⟩,⟨Z1500,Z5160,Z1500,Z1500⟩,⟨Z2229,(R Z6763 u64 64),Z2229,Z2229⟩⟩,⟨⟨Z291,Z3412,(R Z7781 u64 64),Z291⟩,⟨(R Z1119 u24 24),(R (R Z4583 u62 62) u126 126),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1754,(R (R Z5338 u62 62) u126 126),Z1754,Z1754⟩,⟨Z2446,(R Z6873 u64 64),Z2446,Z2446⟩⟩,⟨⟨Z518,Z3620,Z518,Z518⟩,⟨(R u93 Z1293 93),(R (R (R Z4811 u62 62) u72 72) u126 126),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z1864,Z5533,Z1864,Z1864⟩,⟨(R u49 Z2591 49),(R (R Z7192 u16 16) u80 80),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R Z617 u80 80),Z3847,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨Z1409,Z4973,Z1409,Z1409⟩,⟨Z2047,(R (R Z5858 u62 62) u126 126),Z2047,Z2047⟩,⟨Z2787,(R (R Z7438 u16 16) u80 80),Z2787,Z2787⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z2852,(R (R Z7459 u16 16) u80 80),(R u65 Z27 65)⟩,⟨Z722,(R Z4028 u72 72),Z722,Z722⟩,⟨(R u60 Z1429 60),Z5042,(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u109 (R u106 Z2110 106) 109),(R (R Z6294 u16 16) u80 80),(R u109 (R u106 Z2110 106) 109),(R u109 (R u106 Z2110 106) 109)⟩⟩,⟨⟨Z166,(R u127 Z3242 127),Z7703,Z166⟩,⟨Z1004,(R (R Z4306 u62 62) u126 126),Z1004,Z1004⟩,⟨(R u29 Z1567 29),Z5213,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u106 Z2269 106),Z6799,(R u106 Z2269 106),(R u106 Z2269 106)⟩⟩,⟨⟨(R u103 Z345 103),Z3465,(R Z7829 u64 64),(R u103 Z345 103)⟩,⟨Z1166,(R Z4735 u72 72),Z1166,Z1166⟩,⟨Z1815,(R (R Z5388 u62 62) u126 126),Z1815,Z1815⟩,⟨(R u113 Z2506 113),(R (R Z6943 u16 16) u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z548,Z3691,Z548,Z548⟩,⟨Z1345,(R Z4855 u72 72),Z1345,Z1345⟩,⟨Z1940,Z5599,Z1940,Z1940⟩,⟨Z2651,(R (R Z7298 u16 16) u80 80),Z2651,Z2651⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z2880,(R (R Z7475 u16 16) u80 80),(R u1 Z45 1)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4083,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1460,Z5079,Z1460,Z1460⟩,⟨(R u106 Z2178 106),(R (R Z6334 u16 16) u80 80),(R u106 Z2178 106),(R u106 Z2178 106)⟩⟩,⟨⟨(R u1 Z195 1),Z3319,Z7735,(R u1 Z195 1)⟩,⟨(R u88 Z1026 88),Z4376,(R u88 Z1026 88),(R u88 Z1026 88)⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),Z5253,(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨(R u45 Z2302 45),Z6837,(R u45 Z2302 45),(R u45 Z2302 45)⟩⟩,⟨⟨(R u65 Z447 65),Z3527,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1187,(R Z4758 u72 72),Z1187,Z1187⟩,⟨Z1833,(R (R Z5441 u62 62) u126 126),Z1833,Z1833⟩,⟨(R u49 Z2523 49),(R Z7030 u64 64),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z568,Z3764,Z568,Z568⟩,⟨Z1362,Z4910,Z1362,Z1362⟩,⟨Z1969,(R (R Z5670 u62 62) u126 126),Z1969,Z1969⟩,⟨(R u113 Z2713 113),(R Z7376 u64 64),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R u60 Z2950 60),Z7495,(R u1 Z92 1)⟩,⟨Z927,Z4142,Z927,Z927⟩,⟨(R u29 Z1483 29),Z5116,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨Z2209,Z6570,Z2209,Z2209⟩⟩,⟨⟨Z260,Z3368,(R Z7765 u64 64),Z260⟩,⟨(R u93 Z1076 93),(R (R Z4508 u62 62) u126 126),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5301 u62 62) u126 126),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u45 Z2338 45),Z6856,(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨(R u106 Z498 106),Z3585,(R u106 Z498 106),(R u106 Z498 106)⟩,⟨(R u88 (R Z1250 u72 72) 88),(R Z4788 u72 72),(R u88 (R Z1250 u72 72) 88),(R u88 (R Z1250 u72 72) 88)⟩,⟨Z1852,Z5509,Z1852,Z1852⟩,⟨(R u113 Z2556 113),(R Z7094 u64 64),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z599,Z3818,Z599,Z599⟩,⟨Z1393,Z4943,Z1393,Z1393⟩,⟨(R (R u103 Z2024 103) u111 111),(R (R Z5748 u62 62) u126 126),(R (R u103 Z2024 103) u111 111),(R (R u103 Z2024 103) u111 111)⟩,⟨Z2764,(R (R Z7415 u16 16) u80 80),Z2764,Z2764⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R u60 Z3054 60),(R Z7596 u64 64),(R u65 Z130 65)⟩,⟨Z967,Z4210,Z967,Z967⟩,⟨(R u29 Z1505 29),(R (R Z5185 u62 62) u126 126),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R Z2237 u111 111),(R Z6778 u64 64),(R Z2237 u111 111),(R Z2237 u111 111)⟩⟩,⟨⟨(R Z295 u72 72),Z3424,(R Z7790 u64 64),(R Z295 u72 72)⟩,⟨(R u88 Z1125 88),Z4608,(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨Z1761,Z5347,Z1761,Z1761⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z6880 u64 64),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩⟩,⟨⟨Z525,Z3637,Z525,Z525⟩,⟨Z1316,(R Z4817 u72 72),Z1316,Z1316⟩,⟨Z1868,Z5546,Z1868,Z1868⟩,⟨(R u113 Z2605 113),(R (R Z7197 u16 16) u80 80),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z3861,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1413,Z4980,Z1413,Z1413⟩,⟨(R Z2053 u39 39),(R (R Z5970 u16 16) u80 80),(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨(R Z2810 u39 39),(R (R Z7442 u16 16) u80 80),(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z2866 u24 24) u64 64),(R (R Z7463 u16 16) u80 80),(R u65 Z31 65)⟩,⟨(R Z747 u16 16),(R (R (R Z4043 u62 62) u72 72) u126 126),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u60 Z1433 60),(R (R Z5052 u62 62) u126 126),(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨(R u109 Z2122 109),(R (R Z6307 u16 16) u80 80),(R u109 Z2122 109),(R u109 Z2122 109)⟩⟩,⟨⟨Z177,(R u127 (R (R Z3258 u111 111) u125 125) 127),Z7707,Z177⟩,⟨(R Z1014 u24 24),Z4322,(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨(R u127 (R u93 Z1583 93) 127),Z5224,(R u127 (R u93 Z1583 93) 127),(R u127 (R u93 Z1583 93) 127)⟩,⟨Z2275,Z6807,Z2275,Z2275⟩⟩,⟨⟨Z357,Z3491,Z7834,Z357⟩,⟨(R Z1171 u24 24),(R Z4740 u72 72),(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨Z1821,Z5408,Z1821,Z1821⟩,⟨(R u113 Z2510 113),Z6966,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z555,Z3724,Z555,Z555⟩,⟨Z1349,(R Z4864 u72 72),Z1349,Z1349⟩,⟨Z1947,Z5608,Z1947,Z1947⟩,⟨Z2670,(R (R Z7302 u16 16) u80 80),Z2670,Z2670⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u88 Z2884 88),(R (R Z7479 u16 16) u80 80),(R u65 Z65 65)⟩,⟨Z895,Z4100,Z895,Z895⟩,⟨(R Z1464 u124 124),Z5089,(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨(R u106 Z2182 106),(R (R Z6342 u16 16) u80 80),(R u106 Z2182 106),(R u106 Z2182 106)⟩⟩,⟨⟨(R u65 Z227 65),Z3325,Z7741,(R u65 Z227 65)⟩,⟨Z1030,Z4399,Z1030,Z1030⟩,⟨(R u88 Z1641 88),Z5262,(R u88 Z1641 88),(R u88 Z1641 88)⟩,⟨(R u45 Z2307 45),Z6841,(R u45 Z2307 45),(R u45 Z2307 45)⟩⟩,⟨⟨Z471,Z3536,Z471,Z471⟩,⟨(R u88 Z1228 88),(R Z4769 u72 72),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨Z1837,Z5455,Z1837,Z1837⟩,⟨(R u49 Z2528 49),(R (R Z7069 u16 16) u80 80),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z575,Z3773,Z575,Z575⟩,⟨Z1380,Z4923,Z1380,Z1380⟩,⟨Z1975,(R (R Z5696 u62 62) u126 126),Z1975,Z1975⟩,⟨(R Z2731 u125 125),(R (R Z7402 u16 16) u80 80),(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u106 Z2992 106),(R Z7521 u64 64),(R u1 Z102 1)⟩,⟨Z931,Z4166,Z931,Z931⟩,⟨(R u93 Z1487 93),(R (R Z5125 u62 62) u126 126),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2213,(R Z6650 u64 64),Z2213,Z2213⟩⟩,⟨⟨Z264,Z3382,Z7770,Z264⟩,⟨(R u93 Z1088 93),Z4531,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R Z1734 u42 42),Z5314,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u109 (R u106 Z2360 106) 109),Z6861,(R u109 (R u106 Z2360 106) 109),(R u109 (R u106 Z2360 106) 109)⟩⟩,⟨⟨Z502,Z3594,Z502,Z502⟩,⟨Z1254,(R Z4795 u72 72),Z1254,Z1254⟩,⟨Z1856,Z5517,Z1856,Z1856⟩,⟨Z2575,Z7153,Z2575,Z2575⟩⟩,⟨⟨Z606,Z3824,Z606,Z606⟩,⟨Z1400,Z4952,Z1400,Z1400⟩,⟨(R (R u103 Z2029 103) u111 111),(R (R Z5777 u62 62) u126 126),(R (R u103 Z2029 103) u111 111),(R (R u103 Z2029 103) u111 111)⟩,⟨Z2776,(R (R Z7419 u16 16) u80 80),Z2776,Z2776⟩⟩⟩,⟨⟨⟨Z147,(R u60 Z3061 60),(R Z7611 u64 64),Z147⟩,⟨Z984,Z4230,Z984,Z984⟩,⟨(R u93 Z1528 93),Z5197,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨Z2242,(R (R Z6783 u16 16) u80 80),Z2242,Z2242⟩⟩,⟨⟨(R Z299 u72 72),Z3434,Z7798,(R Z299 u72 72)⟩,⟨(R u88 Z1132 88),Z4674,(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨(R Z1787 u39 39),Z5353,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨Z2473,(R (R Z6902 u16 16) u80 80),Z2473,Z2473⟩⟩,⟨⟨Z531,Z3644,Z531,Z531⟩,⟨Z1323,(R Z4827 u72 72),Z1323,Z1323⟩,⟨(R u45 Z1879 45),(R (R Z5557 u62 62) u126 126),(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R u113 Z2615 113),Z7240,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z671,Z3868,Z671,Z671⟩,⟨(R u60 Z1417 60),Z4992,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u103 Z2059 103),Z5994,(R u103 Z2059 103),(R u103 Z2059 103)⟩,⟨(R u127 (R u103 Z2821 103) 127),(R (R Z7446 u16 16) u80 80),(R u127 (R u103 Z2821 103) 127),(R u127 (R u103 Z2821 103) 127)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p42632 ok42632)
