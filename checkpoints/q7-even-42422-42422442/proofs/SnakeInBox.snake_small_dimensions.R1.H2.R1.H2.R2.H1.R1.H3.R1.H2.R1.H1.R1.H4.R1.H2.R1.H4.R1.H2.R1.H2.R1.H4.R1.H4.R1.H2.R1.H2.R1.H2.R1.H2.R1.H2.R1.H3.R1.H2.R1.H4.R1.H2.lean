import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1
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
private def s32834 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3195149) (lf 57349) (lf 57349)) (node (lf 3825524745) (lf 963875879145463872) (lf 3825524745) (lf 3825524745)) (node (lf 581699) (lf 9372081002112122585152) (lf 581699) (lf 581699)) (node (lf 140752589619408) (lf 6493992585651732906004) (lf 140752589619408) (lf 140752589619408))) (node (node (lf 10268778631) (lf 3342661) (lf 10268778631) (lf 10268778631)) (node (lf 8781505959783715651750) (lf 7379472332187444281368) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 128107668971721) (lf 140754333892628) (lf 128107668971721) (lf 128107668971721)) (node (lf 15906726091) (lf 9002803831672416895012) (lf 15906726091) (lf 15906726091))) (node (node (lf 12013707411) (lf 3408249) (lf 12013707411) (lf 12013707411)) (node (lf 9002857885867424645268) (lf 7895990184446622285868) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1513271052884082760) (lf 1130537660177088582) (lf 1513271052884082760) (lf 1513271052884082760)) (node (lf 132507192107241) (lf 1153022670817132582) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 5972893705) (lf 900827139401121836) (lf 5972893705) (lf 5972893705)) (node (lf 1564861) (lf 7084369478396991160372) (lf 1564861) (lf 1564861)) (node (lf 9076798002144061571222) (lf 7969885227341442498568) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 206715971371064) (lf 8781623057767711047736) (lf 206715971371064) (lf 206715971371064)))) (node (node (node (lf 1597579) (lf 3195173) (lf 1597579) (lf 1597579)) (node (lf 8633859947400709554314) (lf 1008916274136809539) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 13490495621) (lf 9298167931624653324364) (lf 13490495621) (lf 13490495621)) (node (lf 1925315) (lf 7305649325995941199894) (lf 1925315) (lf 1925315))) (node (node (lf 1207006482449645572) (lf 3178833) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 11216124835161333678124) (lf 9371729699350954491928) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 1663115) (lf 140754334023716) (lf 1663115) (lf 1663115)) (node (lf 139104127639757) (lf 8707745998485074772004) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 12147925139) (lf 3383707) (lf 12147925139) (lf 12147925139)) (node (lf 101717107859607) (lf 7527136367765052981292) (lf 101717107859607) (lf 101717107859607)) (node (lf 14027432137) (lf 138005219967094) (lf 14027432137) (lf 14027432137)) (node (lf 132506789224625) (lf 9076897053841562697766) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 7969822186296669536392) (lf 1144008871808360492) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 8389107765) (lf 8265105214304626065460) (lf 8389107765) (lf 8389107765)) (node (lf 123709622509769) (lf 9076861008551869251592) (lf 123709622509769) (lf 123709622509769)) (node (lf 9445872513900345131196) (lf 1044953873959813188) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 13221568645) (lf 3522861) (lf 13221568645) (lf 13221568645)) (node (lf 130303739125925) (lf 1135019264605519939) (lf 130303739125925) (lf 130303739125925)) (node (lf 15503777927) (lf 1130485978969063432) (lf 15503777927) (lf 15503777927)) (node (lf 15906676933) (lf 1153018271696814102) (lf 15906676933) (lf 15906676933))) (node (node (lf 1171471) (lf 3473755) (lf 1171471) (lf 1171471)) (node (lf 7717969971) (lf 9297978751853001097240) (lf 7717969971) (lf 7717969971)) (node (lf 112713566560397) (lf 1130512369932877872) (lf 112713566560397) (lf 112713566560397)) (node (lf 1957999) (lf 9002947946860493013028) (lf 1957999) (lf 1957999))) (node (node (lf 5838921751) (lf 864774695634100248) (lf 5838921751) (lf 5838921751)) (node (lf 3825655861) (lf 8265105209906579554348) (lf 3825655861) (lf 3825655861)) (node (lf 16443400341) (lf 8707601867903835865096) (lf 16443400341) (lf 16443400341)) (node (lf 8389566517) (lf 1153030368069730352) (lf 8389566517) (lf 8389566517))) (node (node (lf 417827) (lf 918833290969448500) (lf 417827) (lf 417827)) (node (lf 8523358271) (lf 7896107283534492270646) (lf 8523358271) (lf 8523358271)) (node (lf 2056415) (lf 8707610877302113878028) (lf 2056415) (lf 2056415)) (node (lf 9445881521099197104318) (lf 1062977069367787600) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 4764917767) (lf 3391803) (lf 4764917767) (lf 4764917767)) (node (lf 26941189316623) (lf 1135030264486920288) (lf 26941189316623) (lf 26941189316623)) (node (lf 114912455614661) (lf 1130511268005314572) (lf 114912455614661) (lf 114912455614661)) (node (lf 15638257831) (lf 7305658340891777351716) (lf 15638257831) (lf 15638257831))) (node (node (lf 14027202703) (lf 3309933) (lf 14027202703) (lf 14027202703)) (node (lf 93091568025198314593337380) (lf 8265060162915189489688) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 16040681615) (lf 1130537659237564472) (lf 16040681615) (lf 16040681615)) (node (lf 17114718443) (lf 6789194543922755797030) (lf 17114718443) (lf 17114718443))) (node (node (lf 1677910037) (lf 1080971123154092056) (lf 1677910037) (lf 1677910037)) (node (lf 101717107974297) (lf 7527136368864564609070) (lf 101717107974297) (lf 101717107974297)) (node (lf 103367511432038939215151174) (lf 1044931879700398088) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 140204310323415) (lf 1153052358302613552) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 8412526040113556504708) (lf 963870386754863158) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 11806208975238779568176) (lf 9298059838636526469184) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1843423) (lf 7305649321597894688782) (lf 1843423) (lf 1843423)) (lf 1157564758318907584)))) (node (node (node (node (lf 286739) (lf 3162383) (lf 286739) (lf 286739)) (node (lf 3825606665) (lf 1080969474624847936) (lf 3825606665) (lf 3825606665)) (node (lf 1630403) (lf 9371864833728054919240) (lf 1630403) (lf 1630403)) (node (lf 876647) (lf 8781397857995132813332) (lf 876647) (lf 876647))) (node (node (lf 110511187370117) (lf 3260743) (lf 110511187370117) (lf 110511187370117)) (node (lf 8781505959233624260750) (lf 8855211858086892765208) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 8560262142083443769540) (lf 140754333909014) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 9224444023324234301610) (lf 7305739405685070168100) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 945853788350218387) (lf 3506553) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 65424767508503) (lf 7379508371979579588652) (lf 65424767508503) (lf 65424767508503)) (node (lf 14027432137) (lf 138004280246352) (lf 14027432137) (lf 14027432137)) (node (lf 132507192074449) (lf 1044943976341749798) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 84122774184073) (lf 963864889196724268) (lf 84122774184073) (lf 84122774184073)) (node (lf 1564851) (lf 7527136372163099492404) (lf 1564851) (lf 1564851)) (node (lf 1777753) (lf 7969930263337716285448) (lf 1777753) (lf 1777753)) (node (lf 2089211) (lf 9003074058645175894072) (lf 2089211) (lf 2089211)))) (node (node (node (lf 1089541) (lf 3227943) (lf 1089541) (lf 1089541)) (node (lf 59926672416805) (lf 1135017065582231619) (lf 59926672416805) (lf 59926672416805)) (node (lf 1630279) (lf 9372081008709192351820) (lf 1630279) (lf 1630279)) (node (lf 8929278100447367282850) (lf 8707601875600417259542) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 11610988683) (lf 3277139) (lf 11610988683) (lf 11610988683)) (node (lf 12953460911) (lf 7527082313574408159256) (lf 12953460911) (lf 12953460911)) (node (lf 44535388921869) (lf 1130512369261789222) (lf 44535388921869) (lf 44535388921869)) (node (lf 139104396091597) (lf 1153029267752779812) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 99516071190661) (lf 3506559) (lf 99516071190661) (lf 99516071190661)) (node (lf 135802505322663) (lf 9298023798844391161900) (lf 135802505322663) (lf 135802505322663)) (node (lf 132506252353737) (lf 140754334613612) (lf 132506252353737) (lf 132506252353737)) (node (lf 9445818464107209818288) (lf 7969822198936891752496) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 12617678988) (lf 864786796906020910) (lf 12617678988) (lf 12617678988)) (node (lf 1581245) (lf 8855446060660679245876) (lf 1581245) (lf 1581245)) (node (lf 15101272217) (lf 6125057699778824273932) (lf 15101272217) (lf 15101272217)) (node (lf 2089087) (lf 9076861041537218084932) (lf 2089087) (lf 2089087)))) (node (node (node (lf 11074183301) (lf 3277107) (lf 11074183301) (lf 11074183301)) (node (lf 103915728511117) (lf 1144026468625399884) (lf 103915728511117) (lf 103915728511117)) (node (lf 48933166964805) (lf 1130511267736879112) (lf 48933166964805) (lf 48933166964805)) (node (lf 15369543845) (lf 9076626829067826954262) (lf 15369543845) (lf 15369543845))) (node (node (lf 11745222795) (lf 3408225) (lf 11745222795) (lf 11745222795)) (node (lf 12282388627) (lf 7896071238244798824472) (lf 12282388627) (lf 12282388627)) (node (lf 1062963875027697860) (lf 1130533260654116912) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 13503584177088541573222) (lf 8707836070477622345764) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 100615582834823) (lf 900803493190197272) (lf 100615582834823) (lf 100615582834823)) (node (lf 466999) (lf 8855446056262632734764) (lf 466999) (lf 466999)) (node (lf 16443285653) (lf 6789149491433807593480) (lf 16443285653) (lf 16443285653)) (node (lf 16980549813) (lf 1153035865627951152) (lf 16980549813) (lf 16980549813))) (node (node (lf 1466531) (lf 1008905279020367907) (lf 1466531) (lf 1466531)) (node (lf 516143) (lf 8855355989767643299894) (lf 516143) (lf 516143)) (node (lf 137453853360330) (lf 8707691942095406694412) (lf 137453853360330) (lf 137453853360330)) (node (lf 141304359002305) (lf 1153051260938453072) (lf 141304359002305) (lf 141304359002305)))) (node (node (node (lf 11208302727) (lf 3522875) (lf 11208302727) (lf 11208302727)) (node (lf 91276186993368266130636814) (lf 1135039058432458864) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 119311039013063) (lf 1130493675953225742) (lf 119311039013063) (lf 119311039013063)) (node (lf 16577781959) (lf 8707610890496253411364) (lf 16577781959) (lf 16577781959))) (node (node (lf 14027202697) (lf 3285391) (lf 14027202697) (lf 14027202697)) (node (lf 101716973740197) (lf 8265105198911463276568) (lf 101716973740197) (lf 101716973740197)) (node (lf 999913480043151502) (lf 1130517868833275972) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 17114718383) (lf 1044931881713664038) (lf 17114718383) (lf 17114718383))) (node (node (lf 1677910025) (lf 1144003925751349272) (lf 1677910025) (lf 1677910025)) (node (lf 105565532897460) (lf 7527172397661583638574) (lf 105565532897460) (lf 105565532897460)) (node (lf 135804250415315) (lf 7231952413996934955016) (lf 135804250415315) (lf 135804250415315)) (node (lf 1144050111280365750) (lf 7674728341350577111096) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 100617059360903) (lf 1008913531129298998) (lf 100617059360903) (lf 100617059360903)) (node (lf 106115557171377) (lf 8855355995265201438784) (lf 106115557171377) (lf 106115557171377)) (node (lf 2089183) (lf 8707601871202370748430) (lf 2089183) (lf 2089183)) (lf 3260675)))) (node (node (node (node (lf 1335429) (lf 3195157) (lf 1335429) (lf 1335429)) (node (lf 1333096279248764936) (lf 1135014321366990912) (lf 1333096279248764936) (lf 1333096279248764936)) (node (lf 11953940561512800755778) (lf 9298167929425630068808) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 1990885) (lf 1044953870738587668) (lf 1990885) (lf 1990885))) (node (node (lf 1006739467) (lf 3424585) (lf 1006739467) (lf 1006739467)) (node (lf 62125695688749) (lf 6715398552731947221016) (lf 62125695688749) (lf 62125695688749)) (node (lf 8560262142083443769480) (lf 1130500274499485732) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 68727060930605) (lf 8707691955289546227748) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 1243022086067363858) (lf 3375485) (lf 1243022086067363858) (lf 1243022086067363858)) (node (lf 93696104730989123407855638) (lf 8855247897879028072492) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 15101206729) (lf 138004280311896) (lf 15101206729) (lf 15101206729)) (node (lf 141303419347177) (lf 1153035864956862502) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 119309428007063) (lf 1008913530458210348) (lf 119309428007063) (lf 119309428007063)) (node (lf 2056371) (lf 9298023803242437673012) (lf 2056371) (lf 2056371)) (node (lf 5973401625) (lf 1044953869933281288) (lf 5973401625) (lf 5973401625)) (node (lf 14020088513050675347548) (lf 7674737355146901635140) (lf 14020088513050675347548) (lf 14020088513050675347548)))) (node (node (node (lf 4630585349) (lf 3424553) (lf 4630585349) (lf 4630585349)) (node (lf 90673421238059478307651620) (lf 963882476215304259) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 98531217821732469624815622) (lf 9298239994716249522262) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7852564549) (lf 1153011674626949142) (lf 7852564549) (lf 7852564549))) (node (node (lf 11610988677) (lf 3490135) (lf 11610988677) (lf 11610988677)) (node (lf 132504104607917) (lf 9297969744653746339864) (lf 132504104607917) (lf 132504104607917)) (node (lf 59928820162573) (lf 1130533259983028262) (lf 59928820162573) (lf 59928820162573)) (node (lf 130307497500845) (lf 8707755005684329529380) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 1220741) (lf 878296495538143256) (lf 1220741) (lf 1220741)) (node (lf 9076653869361651925142) (lf 8265042159511796252716) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 12470512451469747699730) (lf 6493920521460625080328) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 7986913395) (lf 9076626843361478115376) (lf 7986913395) (lf 7986913395))) (node (node (lf 12617678988) (lf 1008901980485607470) (lf 12617678988) (lf 12617678988)) (node (lf 16980091061) (lf 9372026952319524274228) (lf 16980091061) (lf 16980091061)) (node (lf 778333) (lf 7674584201973245181964) (lf 778333) (lf 778333)) (node (lf 115457101795695841518534718) (lf 1044953874094030918) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 1006706695) (lf 3473717) (lf 1006706695) (lf 1006706695)) (node (lf 130303739076749) (lf 1135024762163740739) (lf 130303739076749) (lf 130303739076749)) (node (lf 48933166964745) (lf 138004279656456) (lf 48933166964745) (lf 48933166964745)) (node (lf 7449927751) (lf 1044953870872805398) (lf 7449927751) (lf 7449927751))) (node (node (lf 1433743) (lf 3162467) (lf 1433743) (lf 1433743)) (node (lf 31339638579237) (lf 9371810764144247308312) (lf 31339638579237) (lf 31339638579237)) (node (lf 1062963875027648652) (lf 140754334122032) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 16175194347) (lf 1099005863434027044) (lf 16175194347) (lf 16175194347))) (node (node (lf 118209782145159) (lf 918841536568459288) (lf 118209782145159) (lf 118209782145159)) (node (lf 3825639449) (lf 9372026947921477763116) (lf 3825639449) (lf 3825639449)) (node (lf 134154513055892) (lf 1044926382142177288) (lf 134154513055892) (lf 134154513055892)) (node (lf 8523800663) (lf 1062977067220303920) (lf 8523800663) (lf 8523800663))) (node (node (lf 29140078338053) (lf 1080962877555081268) (lf 29140078338053) (lf 29140078338053)) (node (lf 12953575599) (lf 9298167919530025418806) (lf 12953575599) (lf 12953575599)) (node (lf 1826911) (lf 140753058758668) (lf 1826911) (lf 1826911)) (node (lf 141304224686305) (lf 1153052360986968152) (lf 141304224686305) (lf 141304224686305)))) (node (node (node (lf 13355835527) (lf 3473729) (lf 13355835527) (lf 13355835527)) (node (lf 97318524477583) (lf 1144046255204073539) (lf 97318524477583) (lf 97318524477583)) (node (lf 119310502125705) (lf 1130534357884059662) (lf 119310502125705) (lf 119310502125705)) (node (lf 131957033582820) (lf 6789194542823244169252) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 114361021612172) (lf 3408241) (lf 114361021612172) (lf 114361021612172)) (node (lf 134702591025317) (lf 8855446045267516456984) (lf 134702591025317) (lf 134702591025317)) (node (lf 1071978770662473870) (lf 1130534361507938372) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 62129856946225) (lf 1153018272770555942) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 48929945346057) (lf 783720897659125804) (lf 48929945346057) (lf 48929945346057)) (node (lf 105565532881048) (lf 9371846805035894243374) (lf 105565532881048) (lf 105565532881048)) (node (lf 135804250415303) (lf 8707691939896383438856) (lf 135804250415303) (lf 135804250415303)) (node (lf 7986913369) (lf 7674737348549831868472) (lf 7986913369) (lf 7986913369))) (node (node (lf 1035923583015338118) (lf 1144021519950659638) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 869299194305118384) (lf 8855401031261475225664) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 123710025179345) (lf 1153011674090078222) (lf 123710025179345) (lf 123710025179345)) (lf 3449251)))) (node (node (node (node (lf 1335431) (lf 3277079) (lf 1335431) (lf 1335431)) (node (lf 11611234443) (lf 918844288233209928) (lf 11611234443) (lf 11611234443)) (node (lf 11953940561512599404548) (lf 9372081006510169096264) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 1990887) (lf 6125057705276382412822) (lf 1990887) (lf 1990887))) (node (node (lf 13624270987) (lf 3375437) (lf 13624270987) (lf 13624270987)) (node (lf 4362477613) (lf 7895990173451506008088) (lf 4362477613) (lf 4362477613)) (node (lf 1679563) (lf 1130533259848810532) (lf 1679563) (lf 1679563)) (node (lf 68726792233005) (lf 7305793448880598712356) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 99516071190675) (lf 3473789) (lf 99516071190675) (lf 99516071190675)) (node (lf 101717107957911) (lf 7527091331768779194412) (lf 101717107957911) (lf 101717107957911)) (node (lf 1843409) (lf 140754334449752) (lf 1843409) (lf 1843409)) (node (lf 141303419347121) (lf 140753058971686) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 119309428007049) (lf 1135001675037114412) (lf 119309428007049) (lf 119309428007049)) (node (lf 4362575925) (lf 8265060178308352278580) (lf 4362575925) (lf 4362575925)) (node (lf 12691792317210438467608) (lf 1062977064535949320) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 114852565098911132447113276) (lf 1153030369411907652) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 4630814725) (lf 3391789) (lf 4630814725) (lf 4630814725)) (node (lf 90673421238059478307602444) (lf 1080976071694614604) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 13490512007) (lf 9372026976508780085344) (lf 13490512007) (lf 13490512007)) (node (lf 16443580645) (lf 6789194535126662774806) (lf 16443580645) (lf 16443580645))) (node (node (lf 13758734477) (lf 3342681) (lf 13758734477) (lf 13758734477)) (node (lf 1466419) (lf 7527091320773662916632) (lf 1466419) (lf 1466419)) (node (lf 100344827885064449117683724) (lf 140754334040102) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 8855504637150434525356) (lf 7969930278730879074340) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 5838675991) (lf 810731500307120152) (lf 5838675991) (lf 5838675991)) (node (lf 1515577) (lf 7896125292435443646508) (lf 1515577) (lf 1515577)) (node (lf 14430134419) (lf 6789140484234552836104) (lf 14430134419) (lf 14430134419)) (node (lf 16577880243) (lf 1153029268558086192) (lf 16577880243) (lf 16577880243))) (node (node (lf 794649) (lf 819754099167117364) (lf 794649) (lf 794649)) (node (lf 1564735) (lf 8265006136212335362102) (lf 1564735) (lf 1564735)) (node (lf 1007699) (lf 8781388846397831544844) (lf 1007699) (lf 1007699)) (node (lf 141304358887615) (lf 9076861042636729712710) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 1543626759) (lf 3473719) (lf 1543626759) (lf 1543626759)) (node (lf 8707709976289488486540) (lf 1080987063388209219) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 48933703852041) (lf 140754333794312) (lf 48933703852041) (lf 48933703852041)) (node (lf 6912794663) (lf 1153056754604359702) (lf 6912794663) (lf 6912794663))) (node (node (lf 11879440525) (lf 3309923) (lf 11879440525) (lf 11879440525)) (node (lf 64325255864341) (lf 8855337958876459368472) (lf 64325255864341) (lf 64325255864341)) (node (lf 14027382927) (lf 1130522266074546232) (lf 14027382927) (lf 14027382927)) (node (lf 132507192058031) (lf 1153051257985663012) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 7896026202252887867526) (lf 1008895936929988632) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 532537) (lf 7084369475098456277038) (lf 532537) (lf 532537)) (node (lf 48934106488855) (lf 6789194527430081380360) (lf 48934106488855) (lf 48934106488855)) (node (lf 69826975031351) (lf 9003074054247129382960) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 810742502000967812) (lf 1144013269854871604) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 17114325167) (lf 7527172407557188288576) (lf 17114325167) (lf 17114325167)) (node (lf 8523604055) (lf 6125057700878335901710) (lf 8523604055) (lf 8523604055)) (node (lf 1157564759124345056) (lf 9076870070726705397868) (lf 1157564759124345056) (lf 1157564759124345056)))) (node (node (node (lf 1122313) (lf 3195205) (lf 1122313) (lf 1122313)) (node (lf 131403384971431) (lf 6420241640352802766872) (lf 131403384971431) (lf 131403384971431)) (node (lf 114912455598217) (lf 1130500273425743892) (lf 114912455598217) (lf 114912455598217)) (node (lf 131957033566408) (lf 7969786163542802956324) (lf 131957033566408) (lf 131957033566408))) (node (node (lf 1543675923) (lf 3506545) (lf 1543675923) (lf 1543675923)) (node (lf 9002857885867424759972) (lf 9372026936926361485336) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 62128917192781) (lf 1130522267014070342) (lf 62128917192781) (lf 62128917192781)) (node (lf 1657386792662171696) (lf 1044936279760240678) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 5972893717) (lf 819749701120606252) (lf 5972893717) (lf 5972893717)) (node (lf 516147) (lf 9371909855430677545006) (lf 516147) (lf 516147)) (node (lf 135804653068487) (lf 7969876220142187741192) (lf 135804653068487) (lf 135804653068487)) (node (lf 206716105818200) (lf 1044949475107930168) (lf 206716105818200) (lf 206716105818200))) (node (node (lf 3825524773) (lf 918839888039215168) (lf 3825524773) (lf 3825524773)) (node (lf 1153027620231119024) (lf 9298167925027583557696) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 1153045214564909264) (lf 1044949472289357838) (lf 1153045214564909264) (lf 1153045214564909264)) (lf 3211529))))) (node (node (node (node (node (lf 90117) (lf 3244301) (lf 90117) (lf 90117)) (node (lf 3825606693) (lf 1008911876090232867) (lf 3825606693) (lf 3825606693)) (node (lf 614467) (lf 8265060189303468556360) (lf 614467) (lf 614467)) (node (lf 843877) (lf 7674584206371291693076) (lf 843877) (lf 843877))) (node (node (lf 13490004103) (lf 3162439) (lf 13490004103) (lf 13490004103)) (node (lf 8781442908838841073806) (lf 7527046284777389129752) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 119311039013001) (lf 1130493676490096662) (lf 119311039013001) (lf 119311039013001)) (node (lf 15906726059) (lf 9076590807967389319204) (lf 15906726059) (lf 15906726059))) (node (node (lf 14161191059) (lf 3424633) (lf 14161191059) (lf 14161191059)) (node (lf 1499191) (lf 8264925065921484406828) (lf 1499191) (lf 1499191)) (node (lf 1513271053890756684) (lf 1130538759688732742) (lf 1513271053890756684) (lf 1513271053890756684)) (node (lf 141303419363565) (lf 1044942876830105638) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 5973155865) (lf 918828892922937388) (lf 5973155865) (lf 5973155865)) (node (lf 1548467) (lf 7527091336166825705524) (lf 1548467) (lf 1548467)) (node (lf 9076770979996205891734) (lf 1044943974328483848) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1024123) (lf 1062977067757174840) (lf 1024123) (lf 1024123)))) (node (node (node (lf 1335443) (lf 3309861) (lf 1335443) (lf 1335443)) (node (lf 1417261) (lf 1008916280780783688) (lf 1417261) (lf 1417261)) (node (lf 15369609413) (lf 9371954907919625748556) (lf 15369609413) (lf 15369609413)) (node (lf 1925283) (lf 7674584207470803320854) (lf 1925283) (lf 1925283))) (node (node (lf 9887797121270128132100) (lf 3211601) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 106114751783085) (lf 6715425574329711493144) (lf 106114751783085) (lf 106114751783085)) (node (lf 15772246155) (lf 1130500274633703462) (lf 15772246155) (lf 15772246155)) (node (lf 130307900154029) (lf 8781532974780047196196) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 10268876933) (lf 3408255) (lf 10268876933) (lf 10268876933)) (node (lf 135802102669479) (lf 7896071249239915102252) (lf 135802102669479) (lf 135802102669479)) (node (lf 132506252353741) (lf 17181925608) (lf 132506252353741) (lf 132506252353741)) (node (lf 141303419117745) (lf 1153055656166457382) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 972878684850667656) (lf 1144021519279570988) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 8389107757) (lf 8855401024664405458996) (lf 8389107757) (lf 8389107757)) (node (lf 123709622509721) (lf 1153051256106614792) (lf 123709622509721) (lf 123709622509721)) (node (lf 1153060609606975676) (lf 1153040265016705092) (lf 1153060609606975676) (lf 1153060609606975676)))) (node (node (node (lf 10000375941) (lf 3359023) (lf 10000375941) (lf 10000375941)) (node (lf 130303739125901) (lf 1135019269370642508) (lf 130303739125901) (lf 130303739125901)) (node (lf 8486466154191170060422) (lf 1130494775062216712) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15906676901) (lf 7674674279463350894614) (lf 15906676901) (lf 15906676901))) (node (node (lf 3154239499) (lf 3490139) (lf 3154239499) (lf 3154239499)) (node (lf 92487031301390908245950482) (lf 9371765728147973521432) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 130306155323589) (lf 1130517867491098672) (lf 130306155323589) (lf 130306155323589)) (node (lf 69826572574767) (lf 9076734923155465437220) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 84023517546404981246148614) (lf 864780748853870616) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 4362543159) (lf 8855401020266358947884) (lf 4362543159) (lf 4362543159)) (node (lf 16443449541) (lf 9002749773083725561864) (lf 16443449541) (lf 16443449541)) (node (lf 68727329300533) (lf 7969930285327948841008) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 1351843) (lf 918833285130903604) (lf 1351843) (lf 1351843)) (node (lf 4228309039) (lf 8265042165009354391606) (lf 4228309039) (lf 4228309039)) (node (lf 1728715) (lf 1153012773467504652) (lf 1728715) (lf 1728715)) (node (lf 9408965512754617893054) (lf 1071984268622544976) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 4765048839) (lf 3440955) (lf 4765048839) (lf 4765048839)) (node (lf 61026184060967) (lf 1144037461594194016) (lf 61026184060967) (lf 61026184060967)) (node (lf 119310502125765) (lf 1130512367516958732) (lf 119310502125765) (lf 119310502125765)) (node (lf 16577847527) (lf 7674593222366639472676) (lf 16577847527) (lf 16577847527))) (node (node (lf 11879424137) (lf 3162479) (lf 11879424137) (lf 11879424137)) (node (lf 93091568025198314593337364) (lf 8855355973274968883224) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14966907023) (lf 1130538758749208632) (lf 14966907023) (lf 14966907023)) (node (lf 17114718439) (lf 7231916401692590342182) (lf 17114718439) (lf 17114718439))) (node (node (lf 13745439023113) (lf 1134996726496591896) (lf 13745439023113) (lf 13745439023113)) (node (lf 106115288719513) (lf 7896071250339426730030) (lf 106115288719513) (lf 106115288719513)) (node (lf 103366625961301253300994070) (lf 8707655911099364409352) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 140204310323383) (lf 1153055656837546032) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 1368103) (lf 963877534855512118) (lf 1368103) (lf 1368103)) (node (lf 106115691389105) (lf 9371846814931498893376) (lf 106115691389105) (lf 106115691389105)) (node (lf 17114603743) (lf 7674584203072756809742) (lf 17114603743) (lf 17114603743)) (lf 1157563658807279808)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3211535) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1333096279248781348) (lf 1080969471201927232) (lf 1333096279248781348) (lf 1333096279248781348)) (node (lf 1663171) (lf 8265105225299742343240) (lf 1663171) (lf 1663171)) (node (lf 106994141370981130044981282) (lf 7969786154746709934100) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 13490135177) (lf 3293511) (lf 13490135177) (lf 13490135177)) (node (lf 1450033) (lf 9297933715856727310360) (lf 1450033) (lf 1450033)) (node (lf 7969930299079227113608) (lf 747687706351681572) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1941613) (lf 7674674287159932289060) (lf 1941613) (lf 1941613))) (node (node (lf 1220629) (lf 3539321) (lf 1220629) (lf 1220629)) (node (lf 65424633159703) (lf 7527082324569524437036) (lf 65424633159703) (lf 65424633159703)) (node (lf 15101206733) (lf 1130537660848177232) (lf 15101206733) (lf 15101206733)) (node (lf 132507192074417) (lf 1044949473899970598) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 101715094462613) (lf 963864884029186092) (lf 101715094462613) (lf 101715094462613)) (node (lf 1564843) (lf 7896071253637961613364) (lf 1564843) (lf 1564843)) (node (lf 6510288983) (lf 1044949471886704648) (lf 6510288983) (lf 6510288983)) (node (lf 2056435) (lf 9076861034940148318264) (lf 2056435) (lf 2056435)))) (node (node (node (lf 872488965) (lf 3260711) (lf 872488965) (lf 872488965)) (node (lf 59926672416781) (lf 1144024264971190339) (lf 59926672416781) (lf 59926672416781)) (node (lf 12027736550504451858498) (lf 8855446079352376918102) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 1876069) (lf 8781388851895389683734) (lf 1876069) (lf 1876069))) (node (node (lf 13758472331) (lf 3359063) (lf 13758472331) (lf 13758472331)) (node (lf 132504104607919) (lf 7896017195049270280216) (lf 132504104607919) (lf 132504104607919)) (node (lf 59928551710733) (lf 1130517866820010022) (lf 59928551710733) (lf 59928551710733)) (node (lf 139104396091565) (lf 7674737337554715590692) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 10268876933) (lf 3539327) (lf 10268876933) (lf 10268876933)) (node (lf 135801968320663) (lf 9371810775139363586092) (lf 135801968320663) (lf 135801968320663)) (node (lf 15101206729) (lf 140754334695542) (lf 15101206729) (lf 15101206729)) (node (lf 9445818464106941382832) (lf 1044936280431329328) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 1212556) (lf 900827139535339566) (lf 1212556) (lf 1212556)) (node (lf 16980123837) (lf 9298167918430513791028) (lf 16980123837) (lf 16980123837)) (node (lf 14564270233) (lf 6789140486433576091660) (lf 14564270233) (lf 14564270233)) (node (lf 14093884496544902529086) (lf 7969930297422576746566) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 13221666949) (lf 3375413) (lf 13221666949) (lf 13221666949)) (node (lf 130304812916909) (lf 1008923970718318659) (lf 130304812916909) (lf 130304812916909)) (node (lf 40136939708425) (lf 1130512367248523272) (lf 40136939708425) (lf 40136939708425)) (node (lf 9003074085041038983332) (lf 1044942875756363798) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 1171595) (lf 3473761) (lf 1171595) (lf 1171595)) (node (lf 16308953267) (lf 8265006119719660945432) (lf 16308953267) (lf 16308953267)) (node (lf 936861435992506508) (lf 1130534360165761072) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 13503521126143666995246) (lf 9076770951952484466724) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 118207768879239) (lf 900827138058944536) (lf 118207768879239) (lf 118207768879239)) (node (lf 3825655833) (lf 9298167914032467279916) (lf 3825655833) (lf 3825655833)) (node (lf 134154915823812) (lf 7231871349203642138632) (lf 134154915823812) (lf 134154915823812)) (node (lf 1135041812513980596) (lf 1044953872617635888) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 1351717) (lf 1008905283517022260) (lf 1351717) (lf 1351717)) (node (lf 8523341871) (lf 8265105215404137693238) (lf 8523341871) (lf 8523341871)) (node (lf 6510321741) (lf 1044949472155140108) (lf 6510321741) (lf 6510321741)) (node (lf 141304358904033) (lf 1062977069904658520) (lf 141304358904033) (lf 141304358904033)))) (node (node (node (lf 13355786375) (lf 3350935) (lf 13355786375) (lf 13355786375)) (node (lf 91277957943850287122169894) (lf 1135039055815114819) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 128107132035271) (lf 1130500273023090702) (lf 128107132035271) (lf 128107132035271)) (node (lf 16577781927) (lf 8781397866791225835556) (lf 16577781927) (lf 16577781927))) (node (node (lf 96766553849992) (lf 3309935) (lf 96766553849992) (lf 96766553849992)) (node (lf 134702322573461) (lf 8855401009271242670104) (lf 134702322573461) (lf 134702322573461)) (node (lf 1071971074081079438) (lf 1130522266879852612) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 9372026984762366017710) (lf 8707655927592038826022) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 3825410071) (lf 1143997876692082712) (lf 3825410071) (lf 3825410071)) (node (lf 864792845495992472) (lf 7896107279136445759534) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 119311441748119) (lf 7305739390291907379208) (lf 119311441748119) (lf 119311441748119)) (node (lf 1144050111280234678) (lf 1044942878038065208) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 127005875364007) (lf 1080963977066709046) (lf 127005875364007) (lf 127005875364007)) (node (lf 141300197728441) (lf 9298077853035035983936) (lf 141300197728441) (lf 141300197728441)) (node (lf 1843297) (lf 8781388847497343172622) (lf 1843297) (lf 1843297)) (lf 3293443)))) (node (node (node (node (lf 1597573) (lf 3277077) (lf 1597573) (lf 1597573)) (node (lf 1400875) (lf 1144019869408149568) (lf 1400875) (lf 1400875)) (node (lf 11953832472922519257092) (lf 9371954905720602493000) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 1876163) (lf 1062977065341255700) (lf 1876163) (lf 1876163))) (node (node (lf 9597722763) (lf 3457353) (lf 9597722763) (lf 9597722763)) (node (lf 4362477615) (lf 7084333434206809341976) (lf 4362477615) (lf 4362477615)) (node (lf 8560262142083443753096) (lf 1130511269615927332) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 62129722466349) (lf 8781478931584518651940) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 10182836929063844724740) (lf 3391869) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 93696104703966975552176150) (lf 9297969755648862617644) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 16174948553) (lf 1130533263338471512) (lf 16174948553) (lf 16174948553)) (node (lf 132507057856721) (lf 1044953871946547238) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 101715094446217) (lf 1080958479508570156) (lf 101715094446217) (lf 101715094446217)) (node (lf 2056363) (lf 9371810779537410097204) (lf 2056363) (lf 2056363)) (node (lf 6510288969) (lf 8707836055084459556872) (lf 6510288969) (lf 6510288969)) (node (lf 14020088513050675347516) (lf 7969885260326791331908) (lf 14020088513050675347516) (lf 14020088513050675347516)))) (node (node (node (lf 1409392645) (lf 3457321) (lf 1409392645) (lf 1409392645)) (node (lf 90673421184014633310388236) (lf 1008918477656555596) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 12027736550504384708614) (lf 9372026971011221946454) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7852564517) (lf 6494001593950499291158) (lf 7852564517) (lf 7852564517))) (node (node (lf 13758472325) (lf 3539287) (lf 13758472325) (lf 13758472325)) (node (lf 16174686381) (lf 9371756720948718764056) (lf 16174686381) (lf 16174686381)) (node (lf 59928551661581) (lf 1130534359494672422) (lf 59928551661581) (lf 59928551661581)) (node (lf 139104127393965) (lf 9002902910864219226148) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 1482901) (lf 783715955561054232) (lf 1482901) (lf 1482901)) (node (lf 9076626847213796245654) (lf 8855337969871575646252) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1761491) (lf 7305586267904576503816) (lf 1761491) (lf 1761491)) (node (lf 16577896691) (lf 1153022671488221232) (lf 16577896691) (lf 16577896691))) (node (node (lf 188431) (lf 1008913530592428078) (lf 188431) (lf 188431)) (node (lf 1548461) (lf 9372080995515052818484) (lf 1548461) (lf 1548461)) (node (lf 761939) (lf 7969732107153134878732) (lf 761939) (lf 761939)) (node (lf 141304358953199) (lf 1153040265150922822) (lf 141304358953199) (lf 141304358953199)))) (node (node (node (lf 1543577607) (lf 3359031) (lf 1543577607) (lf 1543577607)) (node (lf 6936768500368374268044) (lf 1144031961552699459) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 48933703852101) (lf 1130533257969762312) (lf 48933703852101) (lf 48933703852101)) (node (lf 7449927719) (lf 1062977065475473430) (lf 7449927719) (lf 7449927719))) (node (node (lf 11745222795) (lf 3195235) (lf 11745222795) (lf 11745222795)) (node (lf 64325255864371) (lf 7527172385566955733016) (lf 64325255864371) (lf 64325255864371)) (node (lf 14027415751) (lf 1130511270958104632) (lf 14027415751) (lf 14027415751)) (node (lf 132507192090799) (lf 1108013062688784420) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 819738705199775878) (lf 963853888912908312) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 466997) (lf 9372080991117006307372) (lf 466997) (lf 466997)) (node (lf 134154915709076) (lf 8707610875103090622472) (lf 134154915709076) (lf 134154915709076)) (node (lf 8523800631) (lf 1071984266475061296) (lf 8523800631) (lf 8523800631))) (node (node (lf 55528894341157) (lf 1135006073083625524) (lf 55528894341157) (lf 55528894341157)) (node (lf 17114341567) (lf 9371954895824997842998) (lf 17114341567) (lf 17114341567)) (node (lf 6510338135) (lf 9076861010750892507148) (lf 6510338135) (lf 6510338135)) (node (lf 141304224686273) (lf 1071986469256413292) (lf 141304224686273) (lf 141304224686273)))) (node (node (node (lf 11208417415) (lf 3522881) (lf 11208417415) (lf 11208417415)) (node (lf 131403519221927) (lf 1144052854756982908) (lf 131403519221927) (lf 131403519221927)) (node (lf 128106595147913) (lf 1130538755930636302) (lf 128106595147913) (lf 128106595147913)) (node (lf 1080992019110461640) (lf 7231916400593078714404) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 114361021612168) (lf 3441009) (lf 114361021612168) (lf 114361021612168)) (node (lf 134702591025301) (lf 9298167903037351002136) (lf 134702591025301) (lf 134702591025301)) (node (lf 1712209) (lf 1130537660042870852) (lf 1712209) (lf 1712209)) (node (lf 62129856716849) (lf 7231952430489609371686) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 48932092846103) (lf 878297596391964716) (lf 48932092846103) (lf 48932092846103)) (node (lf 516157) (lf 8265060175009817395246) (lf 516157) (lf 516157)) (node (lf 119311441649815) (lf 1153022668803866632) (lf 119311441649815) (lf 119311441649815)) (node (lf 7986913337) (lf 1044943977549709368) (lf 7986913337) (lf 7986913337))) (node (node (lf 1035927981061849222) (lf 900825489529700416) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 9445602264933595545776) (lf 9298122889031309770816) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 141302345490649) (lf 6789194530728616263694) (lf 141302345490649) (lf 141302345490649)) (lf 3482023)))) (node (node (node (node (lf 1597575) (lf 3424537) (lf 1597575) (lf 1597575)) (node (lf 15772000427) (lf 963880282359513160) (lf 15772000427) (lf 15772000427)) (node (lf 13758963909) (lf 8855401037858544992332) (lf 13758963909) (lf 13758963909)) (node (lf 1892547) (lf 6493992586751244533782) (lf 1892547) (lf 1892547))) (node (node (lf 13624500363) (lf 3391821) (lf 13624500363) (lf 13624500363)) (node (lf 7583703085) (lf 8264925054926368129048) (lf 7583703085) (lf 7583703085)) (node (lf 15772262603) (lf 1130534359360454692) (lf 15772262603) (lf 15772262603)) (node (lf 110016382146554406048989228) (lf 7674728330355460833316) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 10268876947) (lf 3506557) (lf 10268876947) (lf 10268876947)) (node (lf 135802102669491) (lf 8264961094718503436332) (lf 135802102669491) (lf 135802102669491)) (node (lf 1974481) (lf 138004548878444) (lf 1974481) (lf 1974481)) (node (lf 132507057660081) (lf 9076861025044543668262) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 828746454143238280) (lf 1135001672419401772) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 4362575917) (lf 8855355988668131672116) (lf 4362575917) (lf 4362575917)) (node (lf 15101272279) (lf 140753058725896) (lf 15101272279) (lf 15101272279)) (node (lf 141304224719085) (lf 7969930296323065118788) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 9463472261) (lf 3440941) (lf 9463472261) (lf 9463472261)) (node (lf 97318390292645) (lf 1080976068271767619) (lf 97318390292645) (lf 97318390292645)) (node (lf 118210990497927) (lf 9372081019704308629600) (lf 118210990497927) (lf 118210990497927)) (node (lf 15638241477) (lf 7969786155846221561878) (lf 15638241477) (lf 15638241477))) (node (node (lf 11610988677) (lf 3359067) (lf 11610988677) (lf 11610988677)) (node (lf 3691421747) (lf 7896026202248525037592) (lf 3691421747) (lf 3691421747)) (node (lf 100344827939109294114947084) (lf 828759096714264624) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 9298240007368015970476) (lf 1044949473765752868) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 47832447000599) (lf 878300893584719896) (lf 47832447000599) (lf 47832447000599)) (node (lf 35737953558581) (lf 8265060173910305767468) (lf 35737953558581) (lf 35737953558581)) (node (lf 14564352197) (lf 7674584199774221926408) (lf 14564352197) (lf 14564352197)) (node (lf 16309182643) (lf 7674737344151785357360) (lf 16309182643) (lf 16309182643))) (node (node (lf 794689) (lf 864790095440904244) (lf 794689) (lf 794689)) (node (lf 4362592311) (lf 8855301946572114755638) (lf 4362592311) (lf 4362592311)) (node (lf 12765696389844770111562) (lf 9076536751577721241612) (lf 12765696389844770111562) (lf 12765696389844770111562)) (node (lf 9445881521099734106334) (lf 1153056757825585222) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 2617368583) (lf 3506487) (lf 2617368583) (lf 2617368583)) (node (lf 8707709974640019669132) (lf 1080987068958376032) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 12101460473106039095364) (lf 1130484879725854732) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 16040927463) (lf 6494001601647080685604) (lf 16040927463) (lf 16040927463))) (node (node (lf 14026924173) (lf 3342691) (lf 14026924173) (lf 14026924173)) (node (lf 64325524299813) (lf 9298059816646293913624) (lf 64325524299813) (lf 64325524299813)) (node (lf 16040845521) (lf 138004280049720) (lf 16040845521) (lf 16040845521)) (node (lf 17114734831) (lf 1153052357497307172) (lf 17114734831) (lf 17114734831))) (node (node (lf 963870386017198214) (lf 1008889885857701912) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 4362543129) (lf 7896026214343152943150) (lf 4362543129) (lf 4362543129)) (node (lf 65426915254295) (lf 7231916385199915925512) (lf 65426915254295) (lf 65426915254295)) (node (lf 113039213249465437307715638) (lf 9076861030542101807152) (lf 113039213249465437307715638) (lf 113039213249465437307715638))) (node (node (lf 1026919682631049378) (lf 864791194952532022) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 1144019871287656622) (lf 7896107289032050409536) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 778327) (lf 6493992582353198022670) (lf 778327) (lf 778327)) (node (lf 1157564759124345024) (lf 9076897092324469669996) (lf 1157564759124345024) (lf 1157564759124345024)))) (node (node (node (lf 1677795333) (lf 3227973) (lf 1677795333) (lf 1677795333)) (node (lf 131404458746023) (lf 6641602569237720039448) (lf 131404458746023) (lf 131404458746023)) (node (lf 128107668906181) (lf 1130512368053829652) (lf 128107668906181) (lf 128107668906181)) (node (lf 1925227) (lf 1044931881579446308) (lf 1925227) (lf 1925227))) (node (node (lf 3422740499) (lf 3252619) (lf 3422740499) (lf 3422740499)) (node (lf 9002857885867424759956) (lf 9372080980121890029592) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 62128917192777) (lf 138004280164422) (lf 62128917192777) (lf 62128917192777)) (node (lf 13577312605488510795824) (lf 8707691956389057855526) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 31337759285257) (lf 864785697394393132) (lf 31337759285257) (lf 31337759285257)) (node (lf 516139) (lf 8855446057362144362542) (lf 516139) (lf 516139)) (node (lf 135804116066455) (lf 1044942874816839688) (lf 135804116066455) (lf 135804116066455)) (node (lf 206716105818168) (lf 8707800052675719594040) (lf 206716105818168) (lf 206716105818168))) (node (node (lf 2617548809) (lf 918839882200670272) (lf 2617548809) (lf 2617548809)) (node (lf 1153027620096901296) (lf 9371954901322555981888) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 123709958062288) (lf 1044953870335934478) (lf 123709958062288) (lf 123709958062288)) (lf 3227913))))) (node (node (node (node (node (lf 155653) (lf 3260685) (lf 155653) (lf 155653)) (node (lf 3288637449) (lf 1008911876090257472) (lf 3288637449) (lf 3288637449)) (node (lf 680003) (lf 8855355999663247949896) (lf 680003) (lf 680003)) (node (lf 942181) (lf 1044925283435839508) (lf 942181) (lf 942181))) (node (node (lf 10268778629) (lf 3211591) (lf 10268778629) (lf 10268778629)) (node (lf 8781505959783715651726) (lf 7895981166252251250712) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 128107132035209) (lf 1130512368188047382) (lf 128107132035209) (lf 128107132035209)) (node (lf 16040943819) (lf 1153018272636338212) (lf 16040943819) (lf 16040943819))) (node (node (lf 12013723795) (lf 3449251) (lf 12013723795) (lf 12013723795)) (node (lf 31339772698647) (lf 8855220876281263800364) (lf 31339772698647) (lf 31339772698647)) (node (lf 1513271053890756680) (lf 140754334302278) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 132507192107185) (lf 8707745999584586399782) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 48932092846089) (lf 918828887084392492) (lf 48932092846089) (lf 48932092846089)) (node (lf 1548459) (lf 8264961099116549947444) (lf 1548459) (lf 1548459)) (node (lf 9076798002144061472918) (lf 8707754990291166740488) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1040507) (lf 1108013064030961720) (lf 1040507) (lf 1040507)))) (node (node (node (lf 1597587) (lf 3162407) (lf 1597587) (lf 1597587)) (node (lf 26941055131685) (lf 1080973869248479299) (lf 26941055131685) (lf 26941055131685)) (node (lf 13758931077) (lf 9298239989218691383372) (lf 13758931077) (lf 13758931077)) (node (lf 1990851) (lf 7969732112650693017622) (lf 1990851) (lf 1990851))) (node (node (lf 1207006484530044932) (lf 3244369) (lf 1207006484530044932) (lf 1207006484530044932)) (node (lf 11879702701) (lf 7084360455804573614104) (lf 11879702701) (lf 11879702701)) (node (lf 1679437) (lf 1130504672680280102) (lf 1679437) (lf 1679437)) (node (lf 139104396091621) (lf 9002893903664964468772) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 12147957909) (lf 3441023) (lf 12147957909) (lf 12147957909)) (node (lf 135802102669463) (lf 8265006130714777223212) (lf 135802102669463) (lf 135802102669463)) (node (lf 15101206733) (lf 1130537662727225452) (lf 15101206733) (lf 15101206733)) (node (lf 9445818464107210014928) (lf 7231952435987167510576) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 972878684850651272) (lf 810743601377476654) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 12953559221) (lf 9298122882434240004148) (lf 12953559221) (lf 12953559221)) (node (lf 119311441666201) (lf 1153052355618258952) (lf 119311441666201) (lf 119311441666201)) (node (lf 1153060609606910140) (lf 1062977068562481220) (lf 1153060609606910140) (lf 1153060609606910140)))) (node (node (node (lf 11074117765) (lf 3457327) (lf 11074117765) (lf 11074117765)) (node (lf 97318390243469) (lf 1144026466477916236) (lf 97318390243469) (lf 97318390243469)) (node (lf 1646665) (lf 1130500272620437512) (lf 1646665) (lf 1646665)) (node (lf 16443547845) (lf 1044936278686498838) (lf 16443547845) (lf 16443547845))) (node (node (lf 3154239495) (lf 3318163) (lf 3154239495) (lf 3154239495)) (node (lf 12282405043) (lf 7379562404179991855128) (lf 12282405043) (lf 12282405043)) (node (lf 114912724033677) (lf 1130522265537675312) (lf 114912724033677) (lf 114912724033677)) (node (lf 69826438324271) (lf 1153035864822644772) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 100615582834835) (lf 864774695835664408) (lf 100615582834835) (lf 100615582834835)) (node (lf 4362543159) (lf 9298122878036193493036) (lf 4362543159) (lf 4362543159)) (node (lf 14564237461) (lf 1153011673687425032) (lf 14564237461) (lf 14564237461)) (node (lf 16980549875) (lf 1044949474571059248) (lf 16980549875) (lf 16980549875))) (node (node (lf 1368227) (lf 963869287243235380) (lf 1368227) (lf 1368227)) (node (lf 516151) (lf 9298059833138968330294) (lf 516151) (lf 516151)) (node (lf 2056403) (lf 7969786150348663422988) (lf 2056403) (lf 2056403)) (node (lf 141304359002353) (lf 140753059315792) (lf 141304359002353) (lf 141304359002353)))) (node (node (node (lf 9597689991) (lf 3473723) (lf 9597689991) (lf 9597689991)) (node (lf 61026184060943) (lf 1144037459110920259) (lf 61026184060943) (lf 61026184060943)) (node (lf 128106595147973) (lf 138004279689228) (lf 128106595147973) (lf 128106595147973)) (node (lf 16040911047) (lf 7969741127546529169444) (lf 16040911047) (lf 16040911047))) (node (node (lf 14026907785) (lf 3211631) (lf 14026907785) (lf 14026907785)) (node (lf 93091568007182266614972436) (lf 9298077831044803428376) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 16040648847) (lf 140754334187576) (lf 16040648847) (lf 16040648847)) (node (lf 140203773452463) (lf 7674638259462424887334) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 31337759301653) (lf 1134990677303123992) (lf 31337759301653) (lf 31337759301653)) (node (lf 106115288703129) (lf 8265006131814288850990) (lf 106115288703129) (lf 106115288703129)) (node (lf 103367511432038939215151126) (lf 9002803816279254106120) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 140204310192311) (lf 1153056756349190192) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 3691372583) (lf 1008906383028650038) (lf 3691372583) (lf 3691372583)) (node (lf 141300197744825) (lf 7896125303430559924288) (lf 141300197744825) (lf 141300197744825)) (node (lf 1827031) (lf 7969732108252646506510) (lf 1827031) (lf 1827031)) (lf 3162371)))) (node (node (node (node (lf 1106053) (lf 3244303) (lf 1106053) (lf 1106053)) (node (lf 1333096278577676296) (lf 1135012670153392192) (lf 1333096278577676296) (lf 1333096278577676296)) (node (lf 1728707) (lf 8855401035659521736776) (lf 1728707) (lf 1728707)) (node (lf 1892581) (lf 7674674278363839266836) (lf 1892581) (lf 1892581))) (node (node (lf 900803497552822404) (lf 3342663) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 3288719405) (lf 9371720692151699734552) (lf 3288719405) (lf 3288719405)) (node (lf 8560226109437932765320) (lf 1130494776941264932) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 68727060930667) (lf 7969822192339821985828) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 10182836929063844724740) (lf 3187075) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 93694038668630720082395158) (lf 7896017206044386557996) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 16174948557) (lf 1130538760359821392) (lf 16174948557) (lf 16174948557)) (node (lf 141303419363505) (lf 8707800042780114944038) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 101715094462601) (lf 1008900885470511148) (lf 101715094462601) (lf 101715094462601)) (node (lf 2056383) (lf 8265006135112823734324) (lf 2056383) (lf 2056383)) (node (lf 5973401673) (lf 8707800026287440527368) (lf 5973401673) (lf 5973401673)) (node (lf 2056427) (lf 1153051259327840312) (lf 2056427) (lf 2056427)))) (node (node (node (lf 1409359877) (lf 3309863) (lf 1409359877) (lf 1409359877)) (node (lf 59926403915789) (lf 1144024269602144328) (lf 59926403915789) (lf 59926403915789)) (node (lf 12027664485213765386246) (lf 9298167937122211463254) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 7852630117) (lf 9002749780780306956310) (lf 7852630117) (lf 7852630117))) (node (node (lf 13758472331) (lf 3408215) (lf 13758472331) (lf 13758472331)) (node (lf 16174686383) (lf 8264952076524132401176) (lf 16174686383) (lf 16174686383)) (node (lf 59928820162629) (lf 1130522264866586662) (lf 59928820162629) (lf 59928820162629)) (node (lf 132507057627309) (lf 7969885242734605287460) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 12147957909) (lf 774708756306296856) (lf 12147957909) (lf 12147957909)) (node (lf 7010591510958326464662) (lf 7527172396562072010796) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 16174948553) (lf 1152998479547695112) (lf 16174948553) (lf 16174948553)) (node (lf 9445818463007429755056) (lf 8707691961886615994416) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 1540244) (lf 918841538044854318) (lf 1540244) (lf 1540244)) (node (lf 12685058221) (lf 9371954894725486215220) (lf 12685058221) (lf 12685058221)) (node (lf 123709622395033) (lf 7231862344203410636812) (lf 123709622395033) (lf 123709622395033)) (node (lf 14093884496544902398014) (lf 1044949476047454278) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 13221798021) (lf 3391797) (lf 13221798021) (lf 13221798021)) (node (lf 130304007577741) (lf 1080981565829988419) (lf 130304007577741) (lf 130304007577741)) (node (lf 48933703852103) (lf 1130517864806744072) (lf 48933703852103) (lf 48933703852103)) (node (lf 1892455) (lf 1044943975268007958) (lf 1892455) (lf 1892455))) (node (node (lf 11745222791) (lf 3490145) (lf 11745222791) (lf 11745222791)) (node (lf 8929043885775664726162) (lf 8855301930079440338968) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1062963875027697804) (lf 1130537658700693552) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 13503584177088541540398) (lf 1062977066414997540) (lf 13503584177088541540398) (lf 13503584177088541540398))) (node (node (lf 118209782161559) (lf 918823944382414872) (lf 118209782161559) (lf 118209782161559)) (node (lf 4362543157) (lf 9371954890327439704108) (lf 4362543157) (lf 4362543157)) (node (lf 118761350267028) (lf 7674593206973476683784) (lf 118761350267028) (lf 118761350267028)) (node (lf 2023543) (lf 8707836077074692112432) (lf 2023543) (lf 2023543))) (node (node (lf 3557138469) (lf 1008905279020490804) (lf 3557138469) (lf 3557138469)) (node (lf 1040447) (lf 8855401025763917086774) (lf 1040447) (lf 1040447)) (node (lf 8389402717) (lf 1044953870201716748) (lf 8389402717) (lf 8389402717)) (node (lf 141304358904001) (lf 9076861052532334362712) (lf 141304358904001) (lf 141304358904001)))) (node (node (node (lf 10134610055) (lf 3375425) (lf 10134610055) (lf 10134610055)) (node (lf 91277957943850287122169870) (lf 1135039060579942512) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 114912455614601) (lf 1130512367651176462) (lf 114912455614601) (lf 114912455614601)) (node (lf 15503777959) (lf 9002758795676143108132) (lf 15503777959) (lf 15503777959))) (node (node (lf 114358739894408) (lf 3342703) (lf 114358739894408) (lf 114358739894408)) (node (lf 103916265447589) (lf 9298122867041077215256) (lf 103916265447589) (lf 103916265447589)) (node (lf 1071978771065159822) (lf 138004280148036) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 1974385) (lf 9002803832771928522790) (lf 1974385) (lf 1974385))) (node (node (lf 5972893719) (lf 1144021517937393688) (lf 5972893719) (lf 5972893719)) (node (lf 101717040857240) (lf 8265042160611307880494) (lf 101717040857240) (lf 101717040857240)) (node (lf 122610110881991) (lf 7674674271766769500168) (lf 122610110881991) (lf 122610110881991)) (node (lf 1112522164304265398) (lf 8707746009480191049784) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 819750800901554310) (lf 1135007172595253302) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 141300197728433) (lf 9371864829330008408128) (lf 141300197728433) (lf 141300197728433)) (node (lf 6510288977) (lf 9002749776382260445198) (lf 6510288977) (lf 6510288977)) (lf 3318163)))) (node (node (node (node (lf 1138823) (lf 3162391) (lf 1138823) (lf 1138823)) (node (lf 3154485291) (lf 1144019866924638272) (lf 3154485291) (lf 3154485291)) (node (lf 97926681079912863791333380) (lf 9298239987019668127816) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1876131) (lf 9076861015148939018260) (lf 1876131) (lf 1876131))) (node (node (lf 11476770955) (lf 3490121) (lf 11476770955) (lf 11476770955)) (node (lf 7583703087) (lf 7379481339386699038744) (lf 7583703087) (lf 7583703087)) (node (lf 1663051) (lf 1130517866685792292) (lf 1663051) (lf 1663051)) (node (lf 68726792429645) (lf 9076626836764408348708) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 1243022086067363844) (lf 3416479) (lf 1243022086067363844) (lf 1243022086067363844)) (node (lf 93696104730989123407757334) (lf 9371756731943835041836) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1712329) (lf 1130537661385048152) (lf 1712329) (lf 1712329)) (node (lf 132507057856689) (lf 8707836071577133973542) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 119307280490633) (lf 1080958476085649452) (lf 119307280490633) (lf 119307280490633)) (node (lf 1126004373065187498) (lf 8265042163909842763828) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 6510288921) (lf 8781623031379431981064) (lf 6510288921) (lf 6510288921)) (node (lf 14020088513050675216444) (lf 1044943978355015748) (lf 14020088513050675216444) (lf 14020088513050675216444)))) (node (node (node (lf 4630618117) (lf 3522857) (lf 4630618117) (lf 4630618117)) (node (lf 90673421238059478307651596) (lf 1008918473160097859) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 14430052551) (lf 9372081014206750490710) (lf 14430052551) (lf 14430052551)) (node (lf 6778560549) (lf 8707610882799672016918) (lf 6778560549) (lf 6778560549))) (node (node (lf 1417357) (lf 3178841) (lf 1417357) (lf 1417357)) (node (lf 16174817457) (lf 7084369463003828371480) (lf 16174817457) (lf 16174817457)) (node (lf 100344827939109294114947140) (lf 1130537658029604902) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 9298240007368016167116) (lf 9076689887159191650340) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 1237015) (lf 878297595049787416) (lf 1237015) (lf 1237015)) (node (lf 9076653869361651826838) (lf 9298059827641410191404) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1990867) (lf 8707538817509052563464) (lf 1990867) (lf 1990867)) (node (lf 16443662515) (lf 7969876242132420296752) (lf 16443662515) (lf 16443662515))) (node (node (lf 1288081174635397134) (lf 1135002774548742190) (lf 1288081174635397134) (lf 1288081174635397134)) (node (lf 16980091053) (lf 7527136373262611120182) (lf 16980091053) (lf 16980091053)) (node (lf 761931) (lf 1044925282898968588) (lf 761931) (lf 761931)) (node (lf 141304358953183) (lf 1062977068696698950) (lf 141304358953183) (lf 141304358953183)))) (node (node (node (lf 2617319431) (lf 3408183) (lf 2617319431) (lf 2617319431)) (node (lf 8707709976289488486564) (lf 1144031966183538774) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 44535120437257) (lf 1130534357481406472) (lf 44535120437257) (lf 44535120437257)) (node (lf 7986798663) (lf 9076861016248450646038) (lf 7986798663) (lf 7986798663))) (node (node (lf 11745222791) (lf 3228003) (lf 11745222791) (lf 11745222791)) (node (lf 29140480991253) (lf 7896107267041817853976) (lf 29140480991253) (lf 29140480991253)) (node (lf 16040730827) (lf 1130512370469748792) (lf 16040730827) (lf 16040730827)) (node (lf 140203907735783) (lf 140753058955300) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 963853893275631750) (lf 963877532842246168) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 3825639449) (lf 7084360467899201519662) (lf 3825639449) (lf 3825639449)) (node (lf 1761367) (lf 9002758780282980319240) (lf 1761367) (lf 1761367)) (node (lf 7986798679) (lf 1099005864239333424) (lf 7986798679) (lf 7986798679))) (node (node (lf 88255274414894044026257412) (lf 1135006070465912884) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 12819292335) (lf 9298239977124063477814) (lf 12819292335) (lf 12819292335)) (node (lf 8523620447) (lf 6051198666989325418510) (lf 8523620447) (lf 8523620447)) (node (lf 141304224555201) (lf 1108015266275442796) (lf 141304224555201) (lf 141304224555201)))) (node (node (node (lf 13355901063) (lf 3547567) (lf 13355901063) (lf 13355901063)) (node (lf 131403519221903) (lf 1144052852273938499) (lf 131403519221903) (lf 131403519221903)) (node (lf 119311039013061) (lf 140754333843470) (lf 119311039013061) (lf 119311039013061)) (node (lf 128108541542600) (lf 7305703376888051138596) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 114361021595784) (lf 3457393) (lf 114361021595784) (lf 114361021595784)) (node (lf 134702322458773) (lf 9371954879332323426328) (lf 134702322458773) (lf 134702322458773)) (node (lf 53331750395977) (lf 140754334285892) (lf 53331750395977) (lf 53331750395977)) (node (lf 62129722499121) (lf 7674674288259443916838) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 1677893641) (lf 810742501865848876) (lf 1677893641) (lf 1677893641)) (node (lf 499763) (lf 8855355985369596788782) (lf 499763) (lf 499763)) (node (lf 135804250415255) (lf 7305793433487435923464) (lf 135804250415255) (lf 135804250415255)) (node (lf 7986683961) (lf 8707755016679445807160) (lf 7986683961) (lf 7986683961))) (node (node (lf 8486322024707295297670) (lf 900825483422752832) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1153027620231151800) (lf 9371909865326282195008) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 141302345490641) (lf 1044942875219492878) (lf 141302345490641) (lf 141302345490641)) (lf 3547567)))) (node (node (node (node (lf 1204363) (lf 3359007) (lf 1204363) (lf 1204363)) (node (lf 11745452171) (lf 963880277192015939) (lf 11745452171) (lf 11745452171)) (node (lf 112713432342661) (lf 9298122895628379537484) (lf 112713432342661) (lf 112713432342661)) (node (lf 1892515) (lf 6789140491931134230550) (lf 1892515) (lf 1892515))) (node (node (lf 909820592747806859) (lf 3457357) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 62126769446957) (lf 8855220865286147522584) (lf 62126769446957) (lf 62126769446957)) (node (lf 13758980235) (lf 1130537657895387172) (lf 13758980235) (lf 13758980235)) (node (lf 139104396091627) (lf 7969876235535350530084) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 12147925139) (lf 3539325) (lf 12147925139) (lf 12147925139)) (node (lf 105015777091735) (lf 8855256905078282829868) (lf 105015777091735) (lf 105015777091735)) (node (lf 123709085556937) (lf 138004683096174) (lf 123709085556937) (lf 123709085556937)) (node (lf 141303419314385) (lf 1153051258119880742) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 972861642219094152) (lf 1135014320024813612) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 8389140541) (lf 9298077846437966217268) (lf 8389140541) (lf 8389140541)) (node (lf 14564384969) (lf 8781713103371979554824) (lf 14564384969) (lf 14564384969)) (node (lf 141304224719037) (lf 1044949475913236548) (lf 141304224719037) (lf 141304224719037)))) (node (node (node (lf 10000343173) (lf 3457325) (lf 10000343173) (lf 10000343173)) (node (lf 97318390292621) (lf 1080976073842098252) (lf 97318390292621) (lf 97318390292621)) (node (lf 15503909063) (lf 9372081028500401651824) (lf 15503909063) (lf 15503909063)) (node (lf 15638241445) (lf 8707655918795945803798) (lf 15638241445) (lf 15638241445))) (node (node (lf 13758472325) (lf 3391835) (lf 13758472325) (lf 13758472325)) (node (lf 3557187603) (lf 8264961083723387158552) (lf 3557187603) (lf 3557187603)) (node (lf 100344827939107644646129676) (lf 1130504673351368752) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 9298226494919463764140) (lf 8707800041680603316260) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 3691175955) (lf 819744752580083736) (lf 3691175955) (lf 3691175955)) (node (lf 3825655861) (lf 9298077842039919706156) (lf 3825655861) (lf 3825655861)) (node (lf 14564352149) (lf 7969732104954111623176) (lf 14564352149) (lf 14564352149)) (node (lf 2007157) (lf 7969885249331675054128) (lf 2007157) (lf 2007157))) (node (node (lf 303139) (lf 864790088998453300) (lf 303139) (lf 303139)) (node (lf 4362592303) (lf 9298023804341949300790) (lf 4362592303) (lf 4362592303)) (node (lf 1827027) (lf 1153011673955860492) (lf 1827027) (lf 1827027)) (node (lf 9445881521099734106302) (lf 1044953874765119568) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 4764852231) (lf 3522871) (lf 4764852231) (lf 4764852231)) (node (lf 8707709976289488437388) (lf 1135030262339436640) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 12101460469257547055112) (lf 1130494775330652172) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 16577798375) (lf 6789149506826970382372) (lf 16577798375) (lf 16577798375))) (node (node (lf 11879440521) (lf 3195245) (lf 11879440521) (lf 11879440521)) (node (lf 64324987297813) (lf 9371846792941266337816) (lf 64324987297813) (lf 64324987297813)) (node (lf 16040681671) (lf 1130533261190987832) (lf 16040681671) (lf 16040681671)) (node (lf 140203907735727) (lf 9076897052742051069988) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 963870385950048390) (lf 1008913529116033048) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 466969) (lf 8264961095818015064110) (lf 466969) (lf 466969)) (node (lf 65426781003799) (lf 7674638242969750470664) (lf 65426781003799) (lf 65426781003799)) (node (lf 140204310421719) (lf 1153051258790969392) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 1026915284114751620) (lf 900827140072210486) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1581121) (lf 8265042170506912530496) (lf 1581121) (lf 1581121)) (node (lf 1040479) (lf 6789140487533087719438) (lf 1040479) (lf 1040479)) (node (lf 1157564759124213952) (lf 1153056760375722092) (lf 1157564759124213952) (lf 1157564759124213952)))) (node (node (node (lf 4899151881) (lf 3260741) (lf 4899151881) (lf 4899151881)) (node (lf 131403384938639) (lf 6715389545532692463640) (lf 131403384938639) (lf 131403384938639)) (node (lf 119310502109321) (lf 1130522263658627092) (lf 119310502109321) (lf 119310502109321)) (node (lf 7449976939) (lf 8707655926492527198244) (lf 7449976939) (lf 7449976939))) (node (node (lf 5570453523) (lf 3309943) (lf 5570453523) (lf 5570453523)) (node (lf 9002839869819446395028) (lf 7379481350381815316524) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 12396716473473078755400) (lf 1130533262130511942) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 1657386792661942320) (lf 8781478932684030279718) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 48929945329673) (lf 864785690951942188) (lf 48929945329673) (lf 48929945329673)) (node (lf 417835) (lf 9298167915131978907694) (lf 417835) (lf 417835)) (node (lf 9076798002144061571270) (lf 1153029265873731592) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1693418338862694456) (lf 1153035866164822072) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 3825606695) (lf 918841539252813888) (lf 3825606695) (lf 3825606695)) (node (lf 1597507) (lf 9298239982621621616704) (lf 1597507) (lf 1597507)) (node (lf 140752589668568) (lf 9076861011850404134926) (lf 140752589668568) (lf 140752589668568)) (lf 3326217))))) (node (node (node (node (node (lf 286731) (lf 3326221) (lf 286731) (lf 286731)) (node (lf 3825508361) (lf 1008913531800387648) (lf 3825508361) (lf 3825508361)) (node (lf 1614019) (lf 9298077857433082495048) (lf 1614019) (lf 1614019)) (node (lf 827459) (lf 8707610881700160389140) (lf 827459) (lf 827459))) (node (node (lf 13490004101) (lf 3227975) (lf 13490004101) (lf 13490004101)) (node (lf 8781505959783715618958) (lf 8264916047727113371672) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 128107668906121) (lf 138004279771158) (lf 128107668906121) (lf 128107668906121)) (node (lf 16040943787) (lf 7231952429390097743908) (lf 16040943787) (lf 16040943787))) (node (node (lf 14161207443) (lf 3473785) (lf 14161207443) (lf 14161207443)) (node (lf 65424767508519) (lf 7084360466799689891884) (lf 65424767508519) (lf 65424767508519)) (node (lf 12396716473473078755400) (lf 1130522267685158992) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 141303419363561) (lf 1153029267886997542) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 84628054252196339615170568) (lf 918841537910636588) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 2056381) (lf 7379562419573154644020) (lf 2056381) (lf 2056381)) (node (lf 9076798001593970114710) (lf 1153030365385375752) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2072827) (lf 140753059119160) (lf 2072827) (lf 2072827)))) (node (node (node (lf 7158066364012550996100) (lf 3211559) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 26941055082509) (lf 1080973874818842696) (lf 26941055082509) (lf 26941055082509)) (node (lf 8412634141899923931268) (lf 9372026965513663807564) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1990819) (lf 1044925283570057238) (lf 1990819) (lf 1990819))) (node (node (lf 1155211) (lf 3342673) (lf 1155211) (lf 1155211)) (node (lf 132503030849709) (lf 7379508360984463310872) (lf 132503030849709) (lf 132503030849709)) (node (lf 59928820162635) (lf 1130511269750145062) (lf 59928820162635) (lf 59928820162635)) (node (lf 132507057823949) (lf 9076680879959936892964) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 1253525) (lf 3473791) (lf 1253525) (lf 1253525)) (node (lf 135801968418983) (lf 8855301941074556616748) (lf 135801968418983) (lf 135801968418983)) (node (lf 16174948557) (lf 1130538762238869612) (lf 16174948557) (lf 16174948557)) (node (lf 8892402629997261095088) (lf 7674674293757002055728) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 12684796045) (lf 819750800632234030) (lf 12684796045) (lf 12684796045)) (node (lf 12953559213) (lf 9371909858729212428340) (lf 12953559213) (lf 12953559213)) (node (lf 15101272265) (lf 6051171644292049518604) (lf 15101272265) (lf 15101272265)) (node (lf 1139548161054703804) (lf 140753059217476) (lf 1139548161054703804) (lf 1139548161054703804)))) (node (node (node (lf 13221601413) (lf 3309873) (lf 13221601413) (lf 13221601413)) (node (lf 130304007577765) (lf 1144026463994478659) (lf 130304007577765) (lf 130304007577765)) (node (lf 44535120453701) (lf 1130504670667014152) (lf 44535120453701) (lf 44535120453701)) (node (lf 16443547813) (lf 8707691947592964833302) (lf 16443547813) (lf 16443547813))) (node (node (lf 1215997189164187654) (lf 3375457) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 12148170899) (lf 7527136356769936703512) (lf 12148170899) (lf 12148170899)) (node (lf 130305886822541) (lf 138004279984176) (lf 130305886822541) (lf 130305886822541)) (node (lf 69826438291503) (lf 1044953871812329508) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 118207768879251) (lf 878307490654584856) (lf 118207768879251) (lf 118207768879251)) (node (lf 3825655833) (lf 9371909854331165917228) (lf 3825655833) (lf 3825655833)) (node (lf 16443449493) (lf 6494001586253917896712) (lf 16443449493) (lf 16443449493)) (node (lf 16980549861) (lf 8707800048277673082928) (lf 16980549861) (lf 16980549861))) (node (node (lf 1400995) (lf 963869282075697204) (lf 1400995) (lf 1400995)) (node (lf 8523341879) (lf 8265060179407863906358) (lf 8523341879) (lf 8523341879)) (node (lf 2056395) (lf 1153018271025725452) (lf 2056395) (lf 2056395)) (node (lf 141304359002337) (lf 9076861048134287851600) (lf 141304359002337) (lf 141304359002337)))) (node (node (node (lf 10134560903) (lf 3506491) (lf 10134560903) (lf 10134560903)) (node (lf 61026049777679) (lf 1144037463741677664) (lf 61026049777679) (lf 61026049777679)) (node (lf 110514274869385) (lf 140754333827084) (lf 110514274869385) (lf 110514274869385)) (node (lf 16040911015) (lf 1044926384021225508) (lf 16040911015) (lf 16040911015))) (node (node (lf 14027202701) (lf 3244399) (lf 14027202701) (lf 14027202701)) (node (lf 93091568025198314593222676) (lf 9371864807339775852568) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 1071978771065159878) (lf 1130512371275055172) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 16040911023) (lf 7969786164642314584102) (lf 16040911023) (lf 16040911023))) (node (node (lf 48929945346069) (lf 1135014318682636312) (lf 48929945346069) (lf 48929945346069)) (node (lf 864792845495992472) (lf 9298023799943902789678) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 119311441748167) (lf 1153018270757289992) (lf 119311441748167) (lf 119311441748167)) (node (lf 1144050111280365782) (lf 7305793459875714990136) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 88859811120685952352403462) (lf 1008906378532118582) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 141300197744817) (lf 8265060184905422045248) (lf 141300197744817) (lf 141300197744817)) (node (lf 17114587351) (lf 1044925283033186318) (lf 17114587351) (lf 17114587351)) (lf 3187075)))) (node (node (node (node (lf 1204357) (lf 3326223) (lf 1204357) (lf 1204357)) (node (lf 1333096279248781320) (lf 1135012667535679552) (lf 1333096279248781320) (lf 1333096279248781320)) (node (lf 1613893) (lf 8855446071655795523656) (lf 1613893) (lf 1613893)) (node (lf 1925349) (lf 1044936278552281108) (lf 1925349) (lf 1925349))) (node (node (lf 1138699) (lf 3408201) (lf 1138699) (lf 1138699)) (node (lf 35737416622125) (lf 6641611576436974796824) (lf 35737416622125) (lf 35737416622125)) (node (lf 8560262138234951729288) (lf 792723702625468452) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 68727060930637) (lf 1044936279626022948) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 1243006692703223812) (lf 3219847) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 93696104730989123407855654) (lf 8264952087519248678956) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1712333) (lf 140754334384208) (lf 1712333) (lf 1712333)) (node (lf 132507191877809) (lf 8781587019075087368230) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 119307280507017) (lf 1008900880973979692) (lf 119307280507017) (lf 119307280507017)) (node (lf 1466539) (lf 8855301945472603127860) (lf 1466539) (lf 1466539)) (node (lf 48934106505241) (lf 1153035862943596552) (lf 48934106505241) (lf 48934106505241)) (node (lf 2072701) (lf 1153056756886061112) (lf 2072701) (lf 2072701)))) (node (node (node (lf 2483101701) (lf 3326247) (lf 2483101701) (lf 2483101701)) (node (lf 90671650296583557193433100) (lf 963882481382768716) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 12027736542807803314182) (lf 9371954913417183887446) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 7315693637) (lf 9076536757075279380502) (lf 7315693637) (lf 7315693637))) (node (node (lf 1155205) (lf 3424599) (lf 1155205) (lf 1155205)) (node (lf 12953460909) (lf 8855247886883911794712) (lf 12953460909) (lf 12953460909)) (node (lf 44535388872717) (lf 138004279902246) (lf 44535388872717) (lf 44535388872717)) (node (lf 139104127590605) (lf 1044943976207532068) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 12147925125) (lf 774702703288090648) (lf 12147925125) (lf 12147925125)) (node (lf 9076653869361651925158) (lf 7896107278036934131756) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 16175079633) (lf 1152999579059339272) (lf 16175079633) (lf 16175079633)) (node (lf 1990771) (lf 8781478938181588418608) (lf 1990771) (lf 1990771))) (node (node (lf 1540236) (lf 1008901984982138926) (lf 1540236) (lf 1540236)) (node (lf 1548469) (lf 9298239976024551850036) (lf 1548469) (lf 1548469)) (node (lf 1008925627905540248) (lf 7305649320498383061004) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 14093884496544365527102) (lf 1153035867104346182) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 1105927) (lf 3424565) (lf 1105927) (lf 1105927)) (node (lf 130304812884133) (lf 1135024764781297750) (lf 130304812884133) (lf 130304812884133)) (node (lf 44535120453641) (lf 1130522262853320712) (lf 44535120453641) (lf 44535120453641)) (node (lf 7986864231) (lf 1044949472826228758) (lf 7986864231) (lf 7986864231))) (node (node (lf 1171591) (lf 3514795) (lf 1171591) (lf 1171591)) (node (lf 1482805) (lf 9298023787849274884120) (lf 1482805) (lf 1482805)) (node (lf 1062962225558880396) (lf 1130538758212337712) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 140203907735787) (lf 1071984265669754916) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 118209782145171) (lf 918817891968114712) (lf 118209782145171) (lf 118209782145171)) (node (lf 4362543157) (lf 9298239971626505338924) (lf 4362543157) (lf 4362543157)) (node (lf 134154915823764) (lf 7969741112153366380552) (lf 134154915823764) (lf 134154915823764)) (node (lf 8523800691) (lf 1153040263674527792) (lf 8523800691) (lf 8523800691))) (node (node (lf 6778363941) (lf 1008913530995081268) (lf 6778363941) (lf 6778363941)) (node (lf 12953575607) (lf 8855446061760190873654) (lf 12953575607) (lf 12953575607)) (node (lf 8389369933) (lf 1062977064804384780) (lf 8389369933) (lf 8389369933)) (node (lf 141304358772929) (lf 1153051261475323992) (lf 141304358772929) (lf 141304358772929)))) (node (node (node (lf 11208351879) (lf 3408193) (lf 11208351879) (lf 11208351879)) (node (lf 91277957943849737030778894) (lf 1144046257687216240) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 128107668906183) (lf 138004279705614) (lf 128107668906183) (lf 128107668906183)) (node (lf 1080992019110461640) (lf 1153012775078117412) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 936845489046913160) (lf 3375473) (lf 936845489046913160) (lf 936845489046913160)) (node (lf 101716973625493) (lf 9371909843336049639448) (lf 101716973625493) (lf 101716973625493)) (node (lf 1071978771065127054) (lf 1130533261996294212) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 62129856946257) (lf 9076590809066900946982) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 31337759301641) (lf 783720904101576748) (lf 31337759301641) (lf 31337759301641)) (node (lf 105565532897432) (lf 9298059828740921819182) (lf 105565532897432) (lf 105565532897432)) (node (lf 122610110881943) (lf 1044936277746974728) (lf 122610110881943) (lf 122610110881943)) (node (lf 1144050110474928310) (lf 1153029269094957112) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 1035927981531652258) (lf 1144014371850010678) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 141300197695665) (lf 8265105220901695832128) (lf 141300197695665) (lf 141300197695665)) (node (lf 12986944728738600517712) (lf 9076536752677232869390) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3326211)))) (node (node (node (node (lf 1204359) (lf 3227927) (lf 1204359) (lf 1204359)) (node (lf 11745468587) (lf 1144021520621748288) (lf 11745468587) (lf 11745468587)) (node (lf 11953940559313576148996) (lf 9372026963314640552008) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1925351) (lf 1153051256911921172) (lf 1925351) (lf 1925351))) (node (node (lf 13624254603) (lf 3539273) (lf 13624254603) (lf 13624254603)) (node (lf 62126769446959) (lf 7527055291976643887128) (lf 62126769446959) (lf 62126769446959)) (node (lf 5167996939) (lf 138004279885860) (lf 5167996939) (lf 5167996939)) (node (lf 68726792429613) (lf 1153022670682914852) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 10268876947) (lf 3441021) (lf 10268876947) (lf 10268876947)) (node (lf 101717107957927) (lf 7379517379178834346028) (lf 101717107957927) (lf 101717107957927)) (node (lf 16175079633) (lf 1130538760896692312) (lf 16175079633) (lf 16175079633)) (node (lf 141303419347153) (lf 1062977066549215270) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 119309428007061) (lf 1080971124496269356) (lf 119309428007061) (lf 119309428007061)) (node (lf 1548349) (lf 7896125296833490157620) (lf 1548349) (lf 1548349)) (node (lf 5973286937) (lf 1153040260990173192) (lf 5973286937) (lf 5973286937)) (node (lf 14020088513050138345532) (lf 9002902928456405270596) (lf 14020088513050138345532) (lf 14020088513050138345532)))) (node (node (node (lf 4630683653) (lf 3375405) (lf 4630683653) (lf 4630683653)) (node (lf 90673421238057828838834188) (lf 1008918479804039244) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 15503794375) (lf 9298240000213807661152) (lf 15503794375) (lf 15503794375)) (node (lf 15906709733) (lf 9076545764274534137878) (lf 15906709733) (lf 15906709733))) (node (node (lf 1679501) (lf 3277145) (lf 1679501) (lf 1679501)) (node (lf 1080969475564880044) (lf 7379517368183718068248) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 100344237589254090412032012) (lf 1130538757541249062) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 9298240007368016167084) (lf 1153030367264423972) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 3691192343) (lf 810737553325326360) (lf 3691192343) (lf 3691192343)) (node (lf 9076653868811560468630) (lf 9371846803936382615596) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1728659) (lf 6493992579054663139336) (lf 1728659) (lf 1728659)) (node (lf 16577880275) (lf 1044942877501194288) (lf 16577880275) (lf 16577880275))) (node (node (lf 532505) (lf 1144009973803499566) (lf 532505) (lf 532505)) (node (lf 2072765) (lf 7896071254737473241142) (lf 2072765) (lf 2072765)) (node (lf 778315) (lf 8707601870102859120652) (lf 778315) (lf 778315)) (node (lf 141304358953151) (lf 140753059233862) (lf 141304358953151) (lf 141304358953151)))) (node (node (node (lf 4764803079) (lf 3424567) (lf 4764803079) (lf 4764803079)) (node (lf 8707655931444491223180) (lf 1080987066810892384) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 48933166948361) (lf 1130538755527983112) (lf 48933166948361) (lf 48933166948361)) (node (lf 7986798631) (lf 1153051257046138902) (lf 7986798631) (lf 7986798631))) (node (node (lf 9597722761) (lf 3260771) (lf 9597722761) (lf 9597722761)) (node (lf 64324987412517) (lf 8265042148516679974936) (lf 64324987412517) (lf 64324987412517)) (node (lf 16040730823) (lf 1130517868027969592) (lf 16040730823) (lf 16040730823)) (node (lf 16175194343) (lf 9076861023945032040484) (lf 16175194343) (lf 16175194343))) (node (node (lf 963870386017198226) (lf 1008889885857439768) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 4362543129) (lf 8264952088618760306734) (lf 4362543129) (lf 4362543129)) (node (lf 65426915254343) (lf 1153012773199069192) (lf 65426915254343) (lf 65426915254343)) (node (lf 7986667575) (lf 140753059053616) (lf 7986667575) (lf 7986667575))) (node (node (lf 125906229502117) (lf 1144013272338382900) (lf 125906229502117) (lf 125906229502117)) (node (lf 17114325175) (lf 9372026953419035902006) (lf 17114325175) (lf 17114325175)) (node (lf 794719) (lf 6051207674188580175886) (lf 794719) (lf 794719)) (node (lf 141303419248833) (lf 140753327947884) (lf 141303419248833) (lf 141303419248833)))) (node (node (node (lf 13356032135) (lf 3178821) (lf 13356032135) (lf 13356032135)) (node (lf 96218744414351) (lf 1144052856904466556) (lf 96218744414351) (lf 96218744414351)) (node (lf 128107132035269) (lf 1130494775867523092) (lf 128107132035269) (lf 128107132035269)) (node (lf 131957033582792) (lf 7674638258362913259556) (lf 131957033582792) (lf 131957033582792))) (node (node (lf 1204243) (lf 3482023) (lf 1204243) (lf 1204243)) (node (lf 6936804533563976614036) (lf 9298239960631389061144) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 62127843418185) (lf 1130517868967493702) (lf 62127843418185) (lf 62127843418185)) (node (lf 1657386792662171728) (lf 7969822193439333613606) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 3825410069) (lf 810742495423397932) (lf 3825410069) (lf 3825410069)) (node (lf 499755) (lf 8265105211006091182126) (lf 499755) (lf 499755)) (node (lf 135804116164807) (lf 7674728314962298044424) (lf 135804116164807) (lf 135804116164807)) (node (lf 7852466233) (lf 1153030368606601272) (lf 7852466233) (lf 7852466233))) (node (node (lf 3288653861) (lf 900827140743299136) (lf 3288653861) (lf 3288653861)) (node (lf 1153027620231151792) (lf 8855446067257749012544) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 141302345441489) (lf 1044943974731137038) (lf 141302345441489) (lf 141302345441489)) (lf 3178761)))) (node (node (node (node (lf 1335435) (lf 3490079) (lf 1335435) (lf 1335435)) (node (lf 15772016811) (lf 1008916278633300040) (lf 15772016811) (lf 15772016811)) (node (lf 15369576645) (lf 8855446073854818779212) (lf 15369576645) (lf 15369576645)) (node (lf 1990891) (lf 7231862349700968775702) (lf 1990891) (lf 1990891))) (node (node (lf 1155085) (lf 3490125) (lf 1155085) (lf 1155085)) (node (lf 7583834161) (lf 9297942723055982067736) (lf 7583834161) (lf 7583834161)) (node (lf 1925323) (lf 1130538757407031332) (lf 1925323) (lf 1925323)) (node (lf 132507057873101) (lf 1044942876695887908) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 1220755) (lf 3359103) (lf 1220755) (lf 1220755)) (node (lf 135802505339063) (lf 7379562415175108132908) (lf 135802505339063) (lf 135802505339063)) (node (lf 132505178579145) (lf 138005085749364) (lf 132505178579145) (lf 132505178579145)) (node (lf 141303419314353) (lf 1153052357631524902) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 972878684850667668) (lf 1144008874291871788) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 4094074925) (lf 9371864822732938641460) (lf 4094074925) (lf 4094074925)) (node (lf 14564384921) (lf 9003074032256896827400) (lf 14564384921) (lf 14564384921)) (node (lf 141304224653501) (lf 1153035866970128452) (lf 141304224653501) (lf 141304224653501)))) (node (node (node (lf 11074084997) (lf 3506477) (lf 11074084997) (lf 11074084997)) (node (lf 130304007577771) (lf 1135019267223158860) (lf 130304007577771) (lf 130304007577771)) (node (lf 14430036103) (lf 1130484879457419272) (lf 14430036103) (lf 14430036103)) (node (lf 16443613413) (lf 9076590800270807924758) (lf 16443613413) (lf 16443613413))) (node (node (lf 13758734477) (lf 3440987) (lf 13758734477) (lf 13758734477)) (node (lf 7717953587) (lf 8855256894083166552088) (lf 7717953587) (lf 7717953587)) (node (lf 100344827939109294114897932) (lf 1130511270421233712) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 9298240007367613317292) (lf 8781587017975575740452) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 5838659591) (lf 819738699561877528) (lf 5838659591) (lf 5838659591)) (node (lf 31339772813337) (lf 9371864818334892130348) (lf 31339772813337) (lf 31339772813337)) (node (lf 14161584277) (lf 1044925282630533128) (lf 14161584277) (lf 14161584277)) (node (lf 68727329415221) (lf 1044943977012838448) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 319523) (lf 900827139937992756) (lf 319523) (lf 319523)) (node (lf 532543) (lf 7527172402059630149686) (lf 532543) (lf 532543)) (node (lf 1827019) (lf 7674593209172499939340) (lf 1827019) (lf 1827019)) (node (lf 9445881521099733975230) (lf 1153040265822011472) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 2617434119) (lf 3359035) (lf 2617434119) (lf 2617434119)) (node (lf 1433647) (lf 1135030259721961539) (lf 1433647) (lf 1433647)) (node (lf 12101460473106039095304) (lf 1130500272888872972) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 15638257863) (lf 7231871364596804927524) (lf 15638257863) (lf 15638257863))) (node (node (lf 14026924169) (lf 3244397) (lf 14026924169) (lf 14026924169)) (node (lf 93089501971846011145191444) (lf 7896125281440327368728) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 13624729743) (lf 1130534360702631992) (lf 13624729743) (lf 13624729743)) (node (lf 16175194287) (lf 1153056755543883812) (lf 16175194287) (lf 16175194287))) (node (node (lf 1253401) (lf 1080947480969371672) (lf 1253401) (lf 1253401)) (node (lf 106115288719541) (lf 7379562416274619760686) (lf 106115288719541) (lf 106115288719541)) (node (lf 65426780905495) (lf 7969786148149640167432) (lf 65426780905495) (lf 65426780905495)) (node (lf 140204310421687) (lf 9076870037741356564528) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 1026919682161262724) (lf 918841538581725238) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 4362543153) (lf 8855337980866691924032) (lf 4362543153) (lf 4362543153)) (node (lf 15101321431) (lf 7231862345302922264590) (lf 15101321431) (lf 15101321431)) (node (lf 9482770506746634698944) (lf 1153056760912593012) (lf 9482770506746634698944) (lf 9482770506746634698944)))) (node (node (node (lf 9740205143286557491204) (lf 3293509) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 7010555477762724118670) (lf 7084324427007554584600) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 128106595131529) (lf 138004279754772) (lf 128106595131529) (lf 128106595131529)) (node (lf 16040960235) (lf 8781442902787499622436) (lf 16040960235) (lf 16040960235))) (node (node (lf 10134659219) (lf 3375481) (lf 10134659219) (lf 10134659219)) (node (lf 9002857884217955877012) (lf 7527055302971760164908) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1513262256791060552) (lf 1130534361642156102) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 1657386792527724592) (lf 9076626837863919976486) (lf 1657386792527724592) (lf 1657386792527724592))) (node (node (lf 3825410057) (lf 878307491996762156) (lf 3825410057) (lf 3825410057)) (node (lf 11585104751533025017898) (lf 9371954891426951331886) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 8191327264458147414166) (lf 7674737322161552801800) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 206716105588792) (lf 1044953873154506808) (lf 206716105588792) (lf 206716105588792))) (node (node (lf 3288653833) (lf 963875884313002048) (lf 3288653833) (lf 3288653833)) (node (lf 565315) (lf 9372026958916594040896) (lf 565315) (lf 565315)) (node (lf 140752589668560) (lf 1153051256509267982) (lf 140752589668560) (lf 140752589668560)) (lf 3178765))))))
set_option maxRecDepth 524288 in
private def p32834 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x459431d8e9b22ce458a8b2c80d1cc6015c8b2916790f2243c8b051658cea11ec74d912f22c7100420b5161910a42ba8afc1691c45449e893807ea253184439786710c161c2c894480d80ae10040e2866120ce07cc711830306463b0c87f855f1106222448688e90fee20644068eb902e2457603f80050285203602b912f02d201fa217ceab00ae100410082091cc639dc0e2866103e2448c138825f1d7e378c328842f1106221c48688fb0fee2034063800302fe01fa8adc6370ce1456631b914ca2af1dd476151558cfe1ae28a9c4650cdd454619181f2a09715542ac8e230316412a8a7c7110ce14536338914b8e223b128a4c63b0ce945061ff9140a28f1c2c33b514581a203ca850d0a110f1450e0189108a28300c420b479d8f3a1d2a89fc60b0e0e44a289ec6610e3e19c289dc66120cd44e63d98ec4a26f151489ac4171d3544ce0e281f2a26319840e2832b03e544be018802d1c06151474d512d8e0e3b12895c5550ed944a633e8ebea24f1ff4435888d215d449620086550aae10c2891c27320b94486711911f8366378a88ec5330b0d0926181836e847b092411e8394a237409c442511984ce3afa883c1e7220e20ba88bc86b111944560328de300ce444e0d98e22a2230fbc762510f8b7e1322886c61f0dd515ae2b7856b0b91442e1928ec2a2130ffc3188416a20f21ac44690ac8b0b1ddc76045838b0616f42c251058b3e418a881c0d11bc54406017802b1b6143fe32a855f086143f60c790fb80ce023219ac66900d6110a199c33307120cd287cc6390ce943de47d880ca1eb15cc22150f3801e00340a950f1801a0552877c8e910310c0628c907c85fb0c041c182fca1db179421a857ca1d7177c2fd502580ee4092874c1270a9d439e28b90e58bc217fa28ec51d0d7d438e2f486db0f7540d61ec9034a1c311dc31d866e82b7055c5c883a3160d055e1ce839907362c4a00bc15b002e055a86fc34d21b543760e1804503b1436e1ae83591549436624c84e88d7f169c2fd46bb8d7e183c35d50d7870e0e043e387c0a1ab08d4869c919107b23dc41e484190ea2102868c64903c114fe29f85c8a19f1ccc3a5431f863e0c6c1ca50cd81fe0552865c60d0c1e1baa864c5c109d13fe613687851ff1431e3209014a18b17942e4476f8f121e1c3ee476b8ed618643b7509585760dfc84a8910a187047c0d641f58cd607d2860c92b10d30dfc43a8868a17f0c4485ec92510af241442b50bb8a9206b285cc7690ece0cac2bf50b7864a15fa85ac7b907a21baa10cc1c70432009a859c0cf01e51f9e3f38883215942c600c8628a15f1964856c401085d42ae0c98370a15310040318430a14f071433386288fdb20b43f6888b08654296333806903e1428e046806501e1208641090a1921e1fe284fd08b11414276441890d0fed426e03284e89fe31e0c7f850998c521e2c39b85c8a12f196c33850959242217a411c1bd10460752849c5a70fc542461de83e09207245c3be87f18fe2240a847c39d0f2542361ff841488571004215508b921a220a844cbdf036e2b623c9c7830f25421e032806b09d11e463c18790a10b1e0c1d08792a10718fc381879b0d6a02fc35b50818932132a83fc23f072941f62f085faa0f71d243d150798836132a83bc7890bce1d943df50738e8e1d1431445b587461a643cb44bf8bc641ca25cc4b90b6a12fa83ac5cf0d1e3fc2839c7890f9e41c61e987c08f4b1e1c3d187a50e6618fc31443fb838600fc32382f103bd0fe61fd838107f141be7f788c6a0230a8c808481b920a206a836c57b20b541ae1ec87c2a0d318f43395067838a419a820c4092081419e19081f2a0cb0f5c3de50638a661602830c72108d619da82fc571088541760e2866103e1416e1959042a0b318e433850578e664156192876ca0a70b2c1ca5051881211ac32f8442a09f0b14197504d90f2105a825c0ff02b11f0e3c487c2a093243c40848e3921a238a823c649009a109a822c8c510fd410e399876ca08315cc2348442916f23a445b503f89b2135c142503d8cd607ca082c10502a540ee07f8152a0730ecc7f150378262047c013412b823604ac01350358f1217a437487c0a067071433681f4a0630ea41fb480390f623ec401502f87560fda816d02d0f9e1f2c5f4502d983e1f345f3502b91d2204a46fc8fb11bd40a63c387a4a04f243c43c50258cda07ca811c8df11f621ea455c921115520e648a88389163233c45850218fe222ba80fc8b1119e216a80ec3a9035d208e43f88c510451ef63c487bca0370edc0d750198e820e843ca5017839a39ea80ac67f0d6d247e47786fa91eb213c48289168cf3085c14046778cee183433c48ef923e248447747f38fe623d2809cfef122140461d383f0a01f071c0e48394a01b085c12c500ba0020f82426c91510994026205840d0b91401e3488234a00b0b1410b83ad0729400e3c1834f0e820f843c99001922621ba7ffc35b069e2a9a7fec3af024a06b27fdc2bb06212096486882490e724ac1f087f58fea21ca468c7e711a2182a7fcc7af1fef249c422c8f71089210e49088429feb03fc0134ff38a66153a7f8c6fb0f2e23c4489c91512252076490881c903f233c40f4fef9242247a7f6c3a507e13fae1d682549fd3247c490886c817f02fc7f3c3b3035d3f961db8fe3824e06b27f0c49f09cd) (ReplayFast.packedGroup 6 0x10c4442890f1022043a8b7c0d7223d44fe33b8401038a198483381f30cea43e47118303064618ac31b8ec100c23b0c75e87310caa157c87f88851112243c47488d31032050c004913f1d891b2625987011d7908fe745823f0c561b24243847f1d723a6c317916f1d7945fe03180e301ba36c46f1809104ce42b48bec0c721ee221a8b7c7751d8a3b0c38891768d9319d43309172847f3a2c11f8e230d9245bc731848722f73ae40fe8e770eee1dd47628ec11d861c7c8bcc63922ef1974338516f890e3ae40e2866122de07ca8abc5c30b7e15f2364c6770d92398c0fe880c8d93071433081f30cea0cac31c8ec3082b1dcc760423f8d9236c47458eab0802018411f8e630cb245cc243847f1d723a6c2ac8035086222144878879082a44242598ec103fa3af431c8e770e2a19c432e9156a2e719dc8b4916d9cc63a2c826c1fd1ced211e1c7827e847f3aac03086c91b623a2c0e2866103e208fc75591531d36121c75c8db1006a447c20080610ab209f475f86510862413444242a18ce218a410f86d3050908fe8a98e9b006a19840e281f104be100433b86750dda18dc75e84b3082a21fc43b88c5121a211c441823f1cee08ac1ef82a08d933a2c3648e6303fa038c73b516190f2243c03191608d933a2c0e2866103e645b42438eb90d92388c8b7c32b22ad1b26755916d090e3ae433081c503e2097c745855900c210043bb8ec11d8a18e433886ed0e221c1c75e8ebf0ca219f43648430a2db19840e281f31d1619d406b86391bc63b040d98e230656457e3b98ec2a2b30e1413f512da25a3afa8a9c661229311fc8a44815921a20528a6c32502b1452e2e1857c8eb7101c023875aa0ff15142a3907f1d3544d62ba8325002d44ae24c84eca22319f434d51018e163afa87ac6710cee18ec245505fa2d219da47ec65f081211bc87a480f84e241723adc4c7084d181e26085c88c0b18ec8a9442f8aee1722125c4090cba11bc82f423fa2463afc03dc6512159001e75d80070c5608fc73181ff1cee01ec32f91630ce23a6c38a862f1d7901ee03d8ec3047e398c0ff8e7704023a2c02a86031d5610bc38a824b03fe39dc1008e8b085e1c5433b847b1d3618c47608ec507de203a217cec300aa18143018ebd0c5a18bc7608e9b0a863ae489285571116220c462890d11fa1fdc3039169085d181e761805506060c2c8b68e2300fe00b470182f303160db2217c75b0f523b141f783010fc101ee11f8e6303fe39dc1008e8b00aa18ac3038603192a197403d86710cea3af438f870b0c5a18bc7608e9b0e6611ec2328eb91d5645bc82187690aaa179c838843106d20dbc44182f302be243470187f7005a01fa11fc62b038a19840f986710cea0c0c8808ec3085e3a2c8338e23047e3a6c3179103a2963af211fc47b08ca3ae411f8eaa885f455c75c846f085d440633081c503e601ec1918ebd1d1618bc21791631d3541fe3188ec08653015c892424d864e0ca41ca4007800e3aea0b8c17100a6440a11fc1710caa4572003c0070c6e08fc32f914c847f001c03d8ec31d56015c32a91590c2e1984731820103fe3a2c73b8715047e092e75c91251116220c462890d105a1fdc125911106d20dbc0af807f005a04b4701424b9d7206fc18181e704be444415b824d220245ca11fc1ff1cee0804745823f22da44aa11fc7150cee11ec74d912f037e3b0c32a8057080218dc64a8303225608fc12f83d503ce209c417890f10d621e4446841521fe129471186b90632092c83f423f847e3b12849c90f11a6182a475c655080243fc2af888b0eb6231447e423f82be32541f782b706e2092c11f82c5072a0c748af480f8f36424a03dc6370cba19c438a8e77041207fc7458e63064644ca003c07b0cbe001c75c88eb1d8644d4731880f0ce218e48bac7711d8144d603d800711d6458c74d8eb90cbe455c7459067226a388a475d1631d3600c475c88eb1cc601548a08879121e1fe48b9c18100fd23ae32f81c511d607ca8b1c65f08ca452289ac17100a60ffc018807f0ff24136487904c91d73ae4191832b1d16388c0c2805311d618ec31c8e9b1d82440e01891092143428403f48eb9d16082473b913d1d89001e03d865f08123af423784430cea19dc87c85730ae2185431d8ec11c463b0c74d873100a60ffc00381f11cc6203e0ff880da2d239da003c6ed04be1b7c75f867d0c9e1b2c47288ed121e21ac469880f0c16001c06391028d93222c36588c511d501ee75580571d7a10bc745880d1cc61b2432d865d1d7e19f48b1807b226a45c60c08eb8a2db057c8b251359d7a196c75f867d0cba3b0c32c81bf080242bc442890f11a621e430591350e62150c76051639d8619640df8057080244ac75c9125110a220c487890d11a61fdc305807f0e6200c40168ec11d361524701512b80ae44a689791268d933af48b18eb90302203473181ff1cee015c8b6880d1cc619648b781bf00ae1004895807f005a380c8258431110a222c48788c511a623ac89487690d9200c4338863b1d351b263d486ed0e163afc33e86c8a25710043fc87fd121e21ac469888d225244ac218516f83020c0c02b915d1c460c948b6cec3224a220c48687f700fe00c474d863b22d719c48b4c71f1d89457602b84010ab210c44418889121a23a43fb881922b94596888836ea2c744bc4068e6300ae)) (q (ReplayFast.packedGroup 6 0x5c44168d3b00d2398c32c81bf00ca378c0278007088a3aec33b86ed0e161c5475f8ebd04ce19f447681e691bb19f437886ca905b3aec83f86611cc620ae41681ff1ced206648788dc8fdb1fb40f344ef89321722275d123064f13ac2df84ee82e33aac2008007088a3aec0b8882b1d72114422483271a763a6c73180412292018c32c808d0cba057c0c681931d86388c701855701f20c2c0a1881911d22224219482b905a20aa470c0c710132434404482d9d76001c222905e9057100400384451d7639dc41681990cee440404686ed1c06003c020803b1d3636c443f864d0cc2196c32e8e631d7e3b0c0df82631056018c71188e103ce209c48788dd220608ac31784b3222123861818152905706fc03080f90616157c0f3882b11d220640b0814290ff001c2228ebb0cee1bb433a862b0c6e3af411584b31d8a21fc46288e10d3619f4896482d9cee3aec69d882d0cc207fc731482d905a34ea883c191226905c67558007088a3aec82f8170a203065487ac03d011923b6365882f10d623b283fceab105b3aec003844b1d3618ec416417182e245b2762c63b1d3618ac01b8418992b00ec6d848838f96217e2f185fe882b17a48044171864e05c475c4327800e3aec22884491a76454c74d41719d76001c222905f1d163aec19391211d763a2c0b88327864e3b0c42f86390829217e75d8661000e20b622286748d93248442f837e864f44c475d41719d7619847458007088a05c413bcec321f210520b8ce771d7619840e28e8b000e11140b891530cea07c40f990f91d3618dc13b83271d823af4364803d0076380c17e8db104ae0b64259822b09a22c2a364c613000e111404680c9032a009c18cc537021105c674582091a75001e75d8007063201ac69d80751c4601dc731865f0d923ae40ff8e7702e245aa364c46f03fe417c73b46058cbe181218cc007222a0c6233dc3d30f9a0fda1f4c0f902ce00dc08943199d76001c69d888322e23aec00386c91a76444c7318eab223e449c0ff8e77110601b40278019002a05d470185471d82459469d912f0cb206fc2008c9506060c7419283191d861cc476283e9072a41fc88081af10fe08f446288d9105a182c0f3867b04be0882762c659037e441c6f18c9504be099c75f870b056e08f40764883a24e01b46f1911f2226398c69d86c9009e44a40ff8e7721ea220c48687f71d7234ec755807f00623a6c31d8ec507de1c7c1b790972232445a87aceb91d56449403d8ec31d7e197438590f4a25344a475551279a76388c0b491131c46398c893913f1cee3aac32c8eb91a76457418591371d8544fe0ff8d3aa24f34ec89791131d56398c0279126a2731ccc3b3511f82be3aac69d86c9009e447c0c8814b0292062c75c8e03005a01fc3fe886b111a449403d8ec31d7e44e43b5511f9d56444c7318d3b009e388c88f8d3b1d56196475c815f22ba0c2c0ff8ec31cee44de32e916921e9447e0af9128a22701cc0379120a21745f403d46c98d9201a47318e8b22f601a42439172a20341fc89b50f38c0642b2216c40108591b2636480731027398c74582011a751b267458d3b1c460804731806f223d05c631d86391d3605c476040fba1f21b22003c0071a763aec40980faa097071481248799d8643e48ba485183120232409c65f08e6204c87c9163230206640c9855290273a2c32f84730cea18e476086c910231ddc75c46c99d823a2c125915e85cb0f7c14d8ac920222a1211fc3a704a503ee75580071a763aec11f80fb1026388c89d8e630d92121c23f8eb91d361964031815f080205e470180ff102210c4442890f10f221446d8803522120b94760485180c6038c06b8e771bc6098488b81528d93204c711815f2276398c33b904b1cee023401d8db100823a6c014800f0cb2018c200885108622214445890f118a200441686c9060643ca364c65900c606fc36481e6a09719648bf91008d93098c1468ebf0d920292428c55502a9204e409848702da3ae2409c15f011a00f40b08e02902315542ab910b02b103ee75d80071a763aac11f913f08fe3a6c2438eb90116444c6d8803501f644ec7318659102239dc06e917f1d7e196c38586710c723b048b39108902344ec731865900c636c401a840110220db4167881305e6412c760843122364422409c65900c636c401a84011c06045440988e9111210c42aa80169023018c19291171d86098c8928ebf110a243c43c91091d823b14087c6390e0e425a07dcebb000e34ec755823f227e11fc74d91131b6200d404584871d72100471180610ab203ec32c8431110a243c43c881122123b040878e0305cb0bcc80e8370821f00d407c810e81f73aac75c8e230ab2018475d80070672100473181c50cc207cc18183231d86160c87f8889041a1dc447488331d82206447b814310a203ec07c82e51c060bcc55551139d5608fc89f808b08fe3a6c2438eb901c6035c73b8de300ba444c731865904c206cc7119167222e0db416791832076380a8c1c05d080200dc8848ec1230610c4442890f102204528c1c5550aae3b0c32e9042a22f19640df8303064a079c761882f222e44928b3cde300ba459a889cde30cc2419c889513fa27e388c0c69181811a45be01e803b035544fe89f8e630cb2018c8b78db12302023401e81aaa30310040cc81931d72380c2ac80f90066) (ReplayFast.packedGroup 6 0x389a87fc1b31c3143d60d98e1ca1e712bc84650e3a1e6423286fc06702a9435e6f084471bbd4346812854c811f023c007806702aa021404750b99052079a857c18f1d8d42966d484af1cbd420e74384af1b55411e8238eaea0ff114c74f507ba04e105a834c3850359023e0478067000e41a4474808d21fa063483e8e8d1d1217b42268c0b0aae3a5444b90071cb941de2c5859515a941c68388eaaa0eb19942215071a13e1412834c08f00ce3a3c833c18d0119417e3798ecea09b1bb437a88f71bd1411e2238e9ea0831904213503d8eea3b4a819c6f51d9940962de85c309d140461ea832ea00b0ab43394ec5814e009a761c7d707f124361d781ae811f019c003808d21fa062448680f11d86071444b88eb064e41f433381f12266097c36f81451d8a24148028de51d5a3b2c02e8655215a221c87b80c7011e009c30986731d8d40162f68c0b1446303c01380a916620a6c73a85571d053b1620380270156128421384e90c8a16f42a74ec3800e3b0c193907d1d8a401419c85ed1d82404472d83df17ba0fe480cc7070ced40460fe8e75200f3aac44388a50a0a1bb433b4ec59d8a401673281fd1cf13b162268e7503fa3982761c8e91d8339ec0fe8e6692430c9c48ac273121f199c0f8490d80ce038c0468189035524164828ead088e3a72482c453089a3a6247ec5050bd616ba47dc303002d0436086800ba056002a47bc6370cdd23ae336844291d3197c22148db8cd642e246cc78320e920ae331882a91af018447548d58cfe420a467c3a3200d233620388fc8fdb196c3f648c5880243fa461c3dd21bd16d63c185b491831e1c83d47998f061e620eac1bd03a910461ff841088270ffc209441987fe10620f3c1bf03cd10c620084308f571e143d547b18f0a1ec23d6c7850f5921d63c190188f2b1e0c3ca4433880210ca3cbc7830f2d1ebe3c287ae90bb21d442e4865919e219244fc8cf11992256467889e90d7233c44a47ef90d61fba403c86b100d1ff643587fc8fd723143f5488b918a222a44ec8f71139224e47b8892906723dc4194891920a2242427c905109d20c6482883090c7245443147e9922a1fa244dc9151135219e490886690a72484429453191d214c2161c8e90585229647d88a49003243c40047e5921a1f92305c8db0c1522f646c860a9177235c30548a991aa182a2ddc8c10b75219e45d85ba90cb230c2dd4863917a16ea298c8a90a610dfe433837e90c3218c1bf484990ca0dfa3f4c86106fd0b0e42482c280171fa400547e58fca002a3f5c7eb00151fbe3f7800a9d7f187c35b407b80ba01ea75ec59b21d50cd62048334865311441944ebb8386434275cc78921c53aae03190ae9d37178c86b4e8b87a2404273bc78920e1398e03990669c4701d48204e038cc241a2110c1c704411eee3c487ba8f7f1e243df47c18f121f020f8c1c503e107be0e281ee83c3070c0f041df8386077a0edc1c303b507760e181dc83db07140f646898f1a1a223d1c7870f451e863c387a08887102422142cd83920b320ecc1c303b11e9e3c387a6884f101c213489780e6225a07dc5e901f50836334820c9bc701cc89d480f80de203a6d8c3d720ed34ee03b9032992b101c82348fd898a109a476c0270c3607c212ec08d001e055212bc257070a0972473c091018d239623884090ae20cd23adc6410eb523761ea900483e701a40e290a50cce09e413d81f282cf01a40b3482f90d620ba0f9c1f3062e0e52469c4990999205e3318816917f010423e90fc915f19fc7f04897838a0cac81e487f8b86161a43cc25f018d20d61908016905b0714191866b03dd059e0e2816690231004408482ba21a1d9a20bc3ff082d205e3d9876683eb01cc0e2832b03e905c60e281709027034c01348118ab210c2406c1c506564092365c5610b0b16ec4578905117d05c6190902482cf19ac8a840fb8dd241aa004c0f902ce050a003cebb000e111433b880d000e111407d80091a7605c40358ebb0af2380c8b18e9b07fe197c2c2819910fe325404645859d76001c22281710cbe03ec0048d3b00d615e487c91630aa515e60c990f4801320ac004442f8af210ba2bdc07511f9117e29e85c884ef138c2e4420d881201d42bd8442801305c475d865f000e1114731807701f607140f983230852002419c820d106a21d444b887908bd0026003807d02e201dc75d865f01f6419c7118053088a43e476081c503e60c8c7618731060607c412f8409088615548b186770cea3a6c37686df0c5618dc1ff8ebf1d7a193c33e86cb11ca239c48788fb11a6205c004424b8e3e19ca07dc0fb1d723a2c13b858481f73aec0b880fb00d6092a07dc0fb102509de0b88007088a3aec32f90f881f705c400384451d76197c03b8e8b0cea18e476088111d76001c22281710cbe03ea125ce8b0cbe001c222824b04ed0026305800902851fb6385867282e305c40278eab08023aec4168d3b00ce01a40328e231cc6378c0df865911ba196c32e8ebf1d86099c2af830b0fd9237600384451d7620b469d8db10cee3aac8a48e9b08923ae40cc88dd1cee23b415a824891bb20b469d8ebb000e3aac22286750c6e3af433b817100ca378c0348e6300ce388c027912d04c219640df840111ba239c47d8887105210cc0a081e69b6305c44168d3b00d2398c0338e231d160c1482688ed9d56))) (q (q (ReplayFast.packedGroup 6 0x2846d446038b2a162c57540a1800e023c22282611bb202846ed81551bc2180c2f690708c071bd43798de71bd209246f542618cae017400380a1011e11141308e5b1cce121c23f8e651cbe17b4446850511462284813908b215a01ec3018e6b049210442568e68911b001c37a86f31cd209247354261800e028432b805d200e023c22286591d5622344178db3090e11fc6dc826111f644c402e8eab111a20bc32c8261110e23ec4528dbb9b7617b42824dbb8dea1bcc6dd81b3049238a26ddc1b31c5536e6755888d105e39e473985ed1c5a12b473e8dad0cb2017447d8267049239fa6d9c08f088a195c755888d105e196402e90071b66098447d91029b67028473d480b84c2016c0488035095e031c405880910022284051829b0a01195e04786571cc211cc7334657811e195c2398e21011e401c32b848708e611fc0338dafa19a434232bc08f1c62195c8814dad8366386a32bcdad00b6001c0509007011e11142f68e7b04c2005c0038303064a3b4c32b877103ce3b4476a8829114a141481988d520bd23ee47d81e69b5b028476042498cb618dc38086708143028404782491b5337946d3c4871bcd09260508dd9011e001c1248de10bda11140718da71bce11fc6ef84af1c590926047815588e6379a050c007011e0554050847f1cbe121c73284450bda038c8528da9012200d440340a1811e055423f8487088a001c6d78eab110a20041248e9d01c636cc048803501410926803808f088a001c6d7815508fe038c2f68eab111a20bc44388a521ee196402d8e2d0a0a12943768dbb1b5a12bc2568db70c6e425c3388db90c2e099c35c81e7055e09226d6c05b1b5a024425880c71d42099c31b90971d4536ee7529083095e12b46dd4ea59d0e17b43bb87750a0a3a947538e998dda45e26ddcdb70eea18dc8bb8dba9b5f023c0aa847f08e611140038e9901c636ba482c9051c5d05560aa910291fb41fc280415591fa023c85781551c633b1c2388eae91fb440c04785891d9e38c4207848900d6111400390071cce016c0df80e311f9401e045808e9d9f440c76781559cce0174200808f088a06fc755815511193b3e0478445031a399c81e805d085242e4755888d105e3a3c3bb83491da23b540f3833504ce3b3a718c08f1d5e119c74f4e2d9d56427c27f4e058e16425a050c4af014136be6d784af012236bc01a80a11006104a3f7c3d70729055603380e31b6a02440aa90cd01ee381401987ee9c3f229428349059c5638c419a8e2c91fb23f46da480789fe028440388a691fb00d41ff8091095e23f443b841291fb1f9407b81548fdb178435f44eb8e6e1db2047c08f00d21fb4046803b09d51b3684f850089d723ac89741218242042219ac733102d023e48286cd1bb644548948de11bb2023c6eb83350fda3aac44388a5000e23f40b684eb1bc923f66f0800715aa15641938de50cb6413447e4905811e43fc48280070fda023c19a911503663aac44388a5200e13ae33b85af0dda13aa482d1152252023c71046cda22a44a48a344eb8bd61412219ce790ab63a0a19ac7ed000e0cd42198dd900d223ac36690d68867023c19a8dd7120a1fb4003805f1bce44a46f090d70cb218ec70c84a5181616bc33b8def0bd61bb42af8433213e140a19ac7ed066a01a44758e1f00d2023401d84eb01e1387e19a806911d61fb400390470d9b010404643358fda444c19a8905011e001c2d785eb222e06cc3664e198082238e31d84268d9b017433b86ed1c3e3864020863b229219642138c0b0cb612947178e2b0a06099c45088252116238c0f384330eb21b3288bc08f066a388285cc6591d5d389e16282f8866b1fb4047806b066a23a483a84430c9a389c02c808d0076399c6da80911d9e099c76980c7061643dc85c4905800e24146f38de5225211346f04ded80d20232605c65d0ce924163f68007011e24140d99118920b2414020806b01191fb63f69121181606540cc91171baa377404080e31bb60f7c89b8de70cc243e40f8913305fa37b41ea82d9170e457e1d483f0a26f37746ed81fd1bb1445e6058199222e1fb404791030102038c89b915e9c4306cc7105147a28e0c9a8aec3a90359302e88b915d1bc2023c6eb8de50ab244846055165806e44228aed115222e02048ae91378cc207c489b8326a2bb1fb4047911701c644548af819322b9401e7128e190bda401a8afc1b31c3a38640fe8e1aa2a338942ab8e2ea22f023c88b51378dbe19da890c0072242023c4828195222e44dc82351358e0e19ba88bc06b11d2445a890d13522a244846f351398cba44e289ad113226a44828aec327204a196c87c854ea26b023c03588e922053b067608e8e8fdb44d43f65137864e409432d911fa1f2154270fce21088e387a3f6d11f0fda379c0038905226d446e88d8430a2a301ac4748de6a27f16fc2fd47eda22644a488f90250fda18e42a5513b80d2245283fc8a510f52416482806b11d241fc76351379bca023c6eb91291bc21564605c0070bda41f460547eda2520c9c3f680f0a26b06540d5513183663892897c92101e140f681e8e8ea25b1c7c33b512980d623a2893c65b064d447e88f806b222a4486193865b2291447e88a88e9008218ec21383270cb619bc38088d2a23338942268e20a22f440c6f35115a226379a24ec49d0139444e04791038366) (ReplayFast.packedGroup 6 0x20247ea800b1b42024402880a31dae07ec78d807710f24172051c65f001636840158d270c7a077411180a3094a202c7d484af1f8e11ac33987211eb607fc78d80771ba9202e23284268a27002c6d0802b1faa144c7ad880f1e3607ec02a82011dae01fc7c5863d0ff2077c81382f11fb6458c8848fa88fff19b40f847e580160fa46d045138016368469381ff040a3c6c76b806f1ba90fa6328805700560164856407b8016368403d8ed703f63c6c1028f5b1faa081c7c5880f1bfa378c1f44227801605a46d0407b801636842898f8b00f63c6c0ff82268a27002c6d08209044f3d6c7ea82451b6901ee7ec807b1faa3f1c31e86610ce2144c33a407b801636846938fd50c7a37546f181df009e01dc0378e5505de3ee46fe8e15089e00b40b1807b00b3427403f400b801636a402c803b001636b47c581991b4e3d6c046806b00d201940728f1b03ee3b5c7ea863d224e19d202ccddf1caa01647e380df18d101666d384f3001636b47c5819900b2010423e90a280b3369c7ad8dd31bbe39547d483ff006a12bc6f58de51bfa024402c822700d601a47dc8f1b088e202a113cddf1caa374c0058dad1f1606646d38f5b0af2023470a803f01f23b5c0de82270fca1ffc0514de5801636b47c581991bbe39546d380650af2023470a803f02c2379476b4deb9b52002a6efc00b1b52002c6d38f5b21fa00fc6ef8ed69b5b369c7ad8dad04063b5a6d6cfd51b4e3d6c6938deb03fa3c6a408c64703bd002e7ea881100163b5c31e84730cbe19d2597c147021120467ea8d2700163b5c6f58f1b007e18f40ef8da71eb620446fe80d7165e36b41d6800b1dae0bbc0d448119a4e002c76b8deb1e3600fc4088da71eb606cc0fe8e551f1637be03390669bd700fc0348dd49b6b18f40ee4dad80163b5c01f81dd0c7a3f52408c8111b6a3f1a408cfb91b5a020c0058ed7007e369c7ad8d2709e612246ea863d1e36077c4088b2f83fa3e2a408cdad1f5211140058ed707f60bbc7ed8e1505bb18c401b88108017002c6d68def01be3f1c00580d71b4e072c12b8f5b1ba6089c16e8b2f1bd50b7623382dd1fa937be6d38f5b18d237ae6ef8e549bc314cc8624b2f826a3f347dc85830ab2113459742dd91a63862005c1bd1f9a369c7ad8fa91bc239540fb82031faa3c6c7c580690cc237ac06f80e5090a37f46e9857921f201640488e151fb60b740054deb9bc239547e68fa902da369c7ad81cb1f8e114c0d98dfd01ae374c12b84d11bca089c257808b165937a687c85529bcf15342de85fa9bcb13cc7d481cb1eb6374c12b84d1044e12bc5414de19b4e3d6c6efc1f704063f5478d8de31f1537661d982549baf196c89a4dd58cc218f446ed13303e2077c46e81dc9b7719240ef4db9890a1c843394db5890a3f526d3c0e31b4e06aa6d9c24503b936be01f81d887d306cc72a400b806e0ffc07c800b07d1369e6d38fcd01ba37f401e81b31caa43f46d4c4871fa9369e06e8dfd007a369c72a81891b523ee402e806701d2038c7e38dd30bda113404890fb1b5e3c6c89d8fd900f6221c87b80c704be41747ea4daf889a38b42578fa91b5b11fc7ea4da980ce02342398fd49b4f0374634c1b31bf9248608581aa9023458420b4803875e06b2172c039082d09f640180a284f71fa4130c855062107ce3f187d907ca1f0a0b9c27d121d05560308810814319ac82d408f84c20284047844502aa37844908dd700c2369c6f2855902e6059c6f788c5111243bc1938c6900d2199c89d81f322660c0c0048dd5034e03c20b9c26102aa37844908dd71b4e37942ac80a1200e37740b983271bba01a4333913b03e2376c13d8de71b520b945754da98e0e37c26d3c08f04c2369a490c2610142023c6d488971bde379c6f187751bb924161b183f082ab023c13081548487090c47dc683012923561e783f2911b140445188a1204e422c87148358cd607c2406c21f0c511d56142838f043a009c08486cd8b7a170c276426181421b340b3826100ba001c034808f088a22342438de3101a448c6d68835110e42b4216875522a2156476548359bc622946dd8834911b0284366826100d2203433391330642440a41ac1b31c4a1dce0c688348d9b0984050808f0ee6121c366874d112e2034360913121ea1ddc0d989048d9b023c22280a104c21dcc243847f111a1984003805d1b66092446a8e9d1d9639e47648655095a1bd436690ac91ab09242f688d51d2a39c47438e91224a12b437a8e1f110d23563bb87751dba3b7c31c87070ce11dce0508daf11f63a3c73d877312423b4a3b9c08f08fa3a7c003826100ba111432a8773215a3b4476a8887114a36cc46a90331d9a12b42804db3901a09826d7cec7207a248644b9102911b10a444648fb84c210a4050888d80d22482406c429064d201e30b86b484c3023c130880685431a1c04ac095044109860508261000e17b44068eaf0cc201a489981f107aa0a2c0e288fb111a1ddc3ba8eb31d6e3ad431c91390e6619c43e682a10f96281a47dc3df111b3a246f18e20901b02840478473101a05c4881480da07a20348814261811e0984403c8071d5e121c756480788e211cc7634261811e098473a865788e639ea130c007011e02842c48069200e038c2f682611d5e11fc6d78e2084c3111423984671b6a3a7c0488035095e201a050c261011e)) (q (ReplayFast.packedGroup 6 0x73416f917b0471468e32181da84d3079413448f591ea0b828d0c5231105467e34883a30e821e4c48b8919109e20f48ce45b7897616dc2f7519d85360734118837d05c1466e36187aaa33324648cbc7f30df1465648c883d2311464e0ed86470c861e9a8c8c0b72039463e04f9188a31b0f4415583f6a31717547355189842a0a4411a5187839a0b828c2c6990b9e1e628c1c3b7205146062e785b4a2ff1264264517d873645c443783e106f60de411a82e322f7213c41d5171907221348b8517586fa0894170517387360a74467837b200545c611a837d05c5455631f9154a2db151c300516b8fa2439a851c3e110da3fbc8515169875e3b3a890c4a12241459e2ec90a2a2a30f043d64905879e24128a3c8ff0efd440e3a09102a26f3fbc89ac5d51d3944c6158867aa25f037404e40b18a4a17ea054c0b1015144a610b82a501a21ba41ec8284a24f0d3414f83e0a2471b0c3d740a98152009a890c0cb013944662df84cca22f18042fd85e30fb54456432891aa017402c3ca51138bba3a72885c197060138ae1f090010f2d12d671584b4a17b0c4485e87aca213178c3e385fca2070aec83dc3a120f543fe3228426a1eb07bc69d86e3064d43ce33381eea1c71b741ec828100de0a1286bc5dd1cd53ad675a877aa1a3178428b85faa19b178c2fd50c583f63ba285cc1e9019a09fa857c3e10fea242a852c7d10a5e1802851c7510f59288e4fb81bb1445427605a909ca13f244443a509d8352096412981232107190c0ef507f83ca3c6283dc2e3109e245c3ca50718a6615fa833c84f05cd418605a901aa0bf0794187505b816a06a2826c2bb0ea607941878857124a3a72823c5a90bf540f62d1907ca06716a4180501f80de009a803c6c3123d3fd62f085fc9fdb178428c85fe9fbb21d47678aa69fb7211442c4fd992363f5644f85ee9f9b1ab405c8258923f247c3d74fc78a8e1e8a7dcc7d721cd38161d98e049f53434c118484985760794424884504d53ace3c2875905763aca7c5c3ab1d593d6e47a82e29e37248c48988749dbf0e3c12a4ed787160952769c3d30f9e0fda767c13303593b2e80987949d6b1fc44924eb3a1821ec2756c2a907a20fda753c3d105093a963ac87ac9d4704ec1884e9d878e39ae3a987ac9cc30aec3644e5f8bbe397a6e7cecd21ba373a72fc59b0bf9395633081ee9c6322c44944e2b912a246a712c9171c431fc43c04e1f9bf606cc7284e159232227425d4e05816a06ba10dc21b0d6937f62a5804b208137c61e7835f1fd937ae02481d89bcb0f340da87ad026a1d341984ddf8c7a076a6eac1db03b2183400681f09ba70f3c1b183f49b5b06248664da98c7a00fc0ee4da788e644a26d0c06d1fe905be08082cc80f705bc1ca40298c9211d4400400b80f600a40058da102e63c6c0fd8da71dad05ce03781729b4f00a40058da103fe3f547ad863d1c09349e364884b05c531a6364883704692386324804d03b9233602281dc80f701ec7ea427da03e159203dc00b1b4201ec78d827d03f63b5a43cc46f0ced09f6014863d04fa38147ad427d8016368403d81ff1e3501ee0058da1005201ec7ad827d1faa081443c47e580921f92172c63505c91cd639a82cc90f33b5c31e90968d0f012432382f503bd09f60148fd50e0e3f7211ec221072901ee0148dfd00f61c2c7ea416f8d0e088203dc02904e6199c0f880771f7207bc0058da11a4e21e430786eb0bd20f5c3df8fd500f618f431d8ed71f52081c0178f8b062e0fbc33b82b70a2a088c11e8fc71ba612bc048827d02dd21e67ea9097005101ee0058da1088a112c03d8672902b0bc40ef456d8ada159c2e4480b8c7611dc400c047119909de26f82768fcb18f41f1c2ef03bd08ee31c866e844f18d4846416f8c6a43ca0b1c7210ced050e1628330814718ec23d867480f718ec7d440299fb2002c6d0807b00523f540b781431ba6011c0228fa91dae07ec10282070c6a3c6c7ad8f8b101e378c6fe8e5500a2089c05141439faa00a4006800b1b4208ec7ad81ff0412081478d8f8b1dae19846f1804d009218f48998e551f523854181805302c603e403f87f70ff6205445281430aaa0f8c7e390511f7215647e684810ce90f8e37984af0a0108ee7ea8029001a002c6d0823b1e3607ec76b804d009218f47d48e1507c63ee40ba83e88a27120433b43e38a26002c6d0805507c601fa289c00b1b42058c0be8e550af63f321f1c65f0fee1fec40488a507c637f426c8fc7095e1404376867087c7002c6d080550122099c063423b80163684407905d1bfa097c028809122163ee411d807f11c21fda11dc00b1b4208ec0058da11bc615ec7c581851f99028e03f907b0ff101ee7ec807b1ba6028c7ea816f82de3b5c31e8445001636841f18f5b03fe3c6c330867487c711140058da10cee0f8c3908fb9089e3f1a0b7c00b1b4207ec1028fd51e363d6c330816f1f720f8e0058da122c641847d484551f8d05be0058da1089e112c7e38fa90e424382051c00b1b42028c7ea816f1dae07ec1038f1b1f16378c11dc1691ca905be0058da11a4e18f40ef81dd075a05bc72a85131e3608040ff8f8b1eb608ec1f1451380e637521f1c16f1caa057c69382e9072a0f8c18e836e82df002c6d0816f02c63e2c1778e148147002c6d0802b0fca3ee42898dfd00a201fc3fc87f71002) (ReplayFast.packedGroup 6 0x2d7c15691e509e6034436f80f101e60c9c05380af0102009c08b828311d6412c0a383d50ea90a0e143838b050547962e585b50b96478e48c889d0976027c8f0c12703552d7e5af85cb0b6a246441e8215051a08d4118809f039a2e1c57ec3af15f9477e5ee85cb0bae2c7c24a8fe3024e0e041c28387075e06ac6f08b87013e2f6c43a858b1232476c41e84f917be47748ec8b5ea3bb034436f82ad0509476e2e58fd90b69476614691d7842a08d28e8c7cb0dba47428eac1270a99474e2d18300a3a30f643e051cf824a47228e6c0b72035472e2f187c70bfd47261db81aca38f027c8d251c5839a1d041d189171232213c41e8b3705c2042c1be81ab013e08dc34c80b717b1428e2ee90a29fd30f847f487aca3870a641f051c190e21fcc37f4921813e24828dfc127237b02dc0d551bb8d22400a8dcc523236f16a483e51b58e821a648c290031222245c364884f22e945ee59b917b045d46ce33581eea363173443a51af822e46a629c8108a34f07341a98c0d07de3a3a8cbc2b90729462e21f90d8a2db0eac814427b980e09ea886c06f03d9430610a81e504d542f68258326a02f146475e4dd78d86373e1e685dd0f5d30662f185fc980f0ea47f14bc586a646725dfc2b9079e0e525b7c84f05c12dae1e987c907e92cde1cf81cd06a60b9a59ac4a101392c261e882a907e12bf609281a8956f13e448f46838c86077213dce0504f62adc0dc83a90d06407457e868b23222c24596868f166a2c5e3ea902896130ea4348869323521f546034afd8752381413d8ab703721a0c59b85dd079a1bb48c88fed0faa1aec60c85890bee2bf41e882a907e22dbc5b587af124a249c3f887f306721be43bf87810ea62c5c6f8829b166a1d045844b6b85521bb435d8b6b0dda1aec5df4b6f8dda24447f787af16de2efe33b8fc096df1bb45b5c6f30cee3d4257ecc191c0a09ec55b81b90d062cdc8c88fed0faa17741e68bbf0d862bf45b78b690746173c3cb89111fde1eb43a8859b16d52efe702827b156e06e434183a9166e40740d691911fda30642f986ed0faa1aec04f85dd079a1ebc491892712261fcc5df8dd71b9e0d745e24dcf8f521bb46e786eb0f1a1a1422f4dcf8dda1aec333865b0cc6002c3a98b1706be3d4478b81f71b9d401e30c910c9baf0a2c37c4bc58dda0fc47c1865b1bae183c85a4bbf84f6381455b81b90d0646447f687d50dda1aec33b8fd2962f2f1458b8bbf07463f762e787969833381413d8ab703720c04341cb371662464460186930bba0f341d481af014e1a0c7568b6d05221b0c3d78bc3a32e249a341c09f166217741e687a90dda1f643c38c1906ba3f741be82b906ea1a0c5e187530f5a248c41c829b04691a0e1e786831be13f763d486ed0fb21e1c7ee8bc3079e37c416286838d060e527eec5dd079a1d4c09b90bc98331ea437687d90f0e17741e68785172a0d5460c8bc30ea604dc15d90bc98332cc45ca839f013e0f3c60c828b05521a0c5b6839505723b4e10a8c6898332e5459886ed0cee4374606c29b202d1a0e37682a907de19dc11086831f0530263c28753057643043d64b7183d20db259bcb71166e2ccc59886932322300a59bcb3723221a4c6044b71981a0ea480e86ed23222ccc60a86bb18322dc47698b370dda19dc14d8f5096e3027c14580e70552217c5b88b37181208541d185cf119e434c3cb4c0d875206bc04f91911806304c1e98b3107521bb460684f31fba30441d185cf0f2e246441e918916da0aa407d86e901a20fc40798167050d3f7660983a90f921e8c8149155234d303604f83d30dda30347ee8c10981b0f4c1d185cf0f2e244448c8853107a46245b682a907e203ec37480d106721d3414381e306462f0c1e2813706292ade1d48a81181a2b5c2eb919115a61a4c27c85cb200e2b6c1d187971232246c44e889f0bde41dc0d7809f09762adc24a8add0f123782803d19115a613e4540869307521bb480d8ab715ba0f4c7eec7c907ee039c33b8fc4956f175c54083cd05362a0460b8a9507a20aa41f88339013e1bb448f86c101a20a14143821303c6401c55b8fdd1be219dc86e8e7aa00f462c3a98fdf9246249441c8857046a0dd41874c178522401a606ca81075206b460b8c0d15b51ce639c816e9fbb37c40e68aa6982f1a441d1901d013e0ea48c88ad30b9e3f7448c883d23122a541548ed315ba17748d84c158faa3fb2599c7cf1fd909ee702827b075206b45998c0d8faa1e8c28c916c966746447dc8b330a32301460a86990b9e303460b885f8f9e217a606cc1507460f342ee879712223fbc3d687511d7a303274ec7411fbd09ee8d98c0f15ae2cc41d482b5232219ec6018c130bba09ec60883a30d32173c3cb8911122e24647f7884f107a3a745e183cf1be20fc48d78b9484f70ea415a867b18260f343c287d30f463ab41fc83f7035a2db419c82f3079e08545ca8bc3073e1d4c09b82bb04f546ce2eb81b915022b641d482b50cf62b743c283cd23222b4c2e591b115b61f4c3d18ead07f20fdc0d68a9505e60f3c10a8aa7156e0e7c8c582bb218146c634c83a307521e5c488891712323fbc427883d1d3a2adc1e78df107e22a9c8d7c3390e82073417382e102160df40d491ad813e08da8d5c6c9106e08c28d4c68b0d221a4c81480b7180d469e60985e91ced46961cf82bb067a)))) (q (q (q (ReplayFast.packedGroup 6 0x43a2409c0d51025494e2d281a29be737cc8868ee0a1eb443487a5251825a0bda927c07303e1408e811869a825f047409780268aef17a424c857709cd49361ad83451579492e20d84d0a493027c8e7524784260e52406c38f070a2032922c14115d1490e08c8026970f102c5c35241957a04e45e5523f931a2644314523d94ae296c314523b8d222cea915c2c7004d489e20d92270a9548a6096922a8e6f1d8c91445778f1241ac2e486690e6e15dc3b6480da01e20341ca523985720e3c18781e3051148de0228db4a4670ef4919523580de44ca919c3bb16b948c6308860d0ed947d620591f4a45f01a40f6522d88361322915c41b0b56154a174c2e9072948a63af8628a3ab16ac8ea4db3808a36ca913c5c309913f763478fdca44b085c7f5521f91c2077401f8492a33f10e419346d18da21b5c31446d98bca13b2369c6d30db218a260bc3cb182d45d61cf9174a2470f2c8914a818a662a0283bc353233d3f361598fcc87d3113c1f445318b2641da161c4050a6107060e082c2a43b177490f4ea5878e3a928c2c5e1243904362f0810c844f00e41134b6b87562daa8a1c457228536b60338daca0070e8c8c240a18aea0282462c06111891cd61ce900283c3190c0f042eb85d61cd258bc3ab162d386623f8e1891d701dc4754ebb809a3aea911c1ad035e024c81b5221826206c290fc3cd0f593a962ec8ea4a43b126428584eca43702d457e52198fc640d2086c50b0bf1024604880330219485e14b9090a42b1f4c817501f85020a14049901e9dbf0eb476f82f8a427126428584cc8d671acc814511b8a1a234a128c3d90dba1ef20f0c04504a2078218ad11b082d0c4e18a837906251cd60808734a423369c2f284731c3214cc277520f89323782906c79b241717dc3ec52098a124362903c5870bfe16ba858c01b21614816248827a88c31184901c4c3192947fe02291fea29f18dc8a7520187de1f6a46bc73111ad1a0e026868291ef1c5433088f6a3ff190c12881dca3fb00fc34151fb91820dc2341c2470d0547e63908512a3ef112c13d41138e82044a40ac81503be0bbc2a747ff80ee1ffa8e2c83d10e11906320804108f247128fac40909cd47ce2398674a3e31bcc28051ef8c6e1ae430b866ea3db198433842f580920bd28f5c51504f547a633f90a680b3016446251e5890609ea8ebc64108ea47162618426a2e71c4c337513f888e09ea844c6170d79411622c827a9fff12042a64ecf8ae20cc25ecd045083123b60e288ec970f10242784add83ee001a3f3c4450fcd23061d888c095b704cc093836695ab190431f854a8d0b1e3434285c8954f406c02191c885eb0bd48f146a5843a0a122c0c407081613221bbc6a50d3a18a211cc5c30b7e1602119c23906ee08ca540c59f23a921fe2f2887f09e1287e286912a8b6b3e746c5844b1f590a1e22a8d9a84f70a1c13d8b95143e3fb42da82871c0a06dc540839b077e09ec5ca8a1f0a323af456a85db154e2b6c1db87c70fa23b3c56e90891ffe1d4414e8fe8954f16d40db828704f62e5450f85191d7a2b541808589077e3814540913f15a62e1c1cd9181122e1fc45ec8133154e3ffc3a090030efa0a3c3a68751152a03ec56e4bd9850e38142da81b7150209ec5ca8a1f077e44fc5699181123220f45c381ab035a027c1c08385075e473c5ec8aa6a27f0e6c29280b7203606bc0d58adb075e2a9c14c90030d162f8e26884cd0a8a44fa5ecca9522e647748444bc5819e10fc1934b87850e38142da81b7150209ec5ca8a1f0d261a6484487d115b52d7e1d7809f035d16d613d8287172a287c7028b1f0b6a2f6405b8ac5035e0ebc5c38355060202dc0d581af075e2e1c80d8be10e820e5c2a28b5f238a1e4a2dac27b050e2e5450f8fed04f62f145f185dd079a0a1c7028b1f172a287c8eb852f0fa22f842e785b512223fbc3d687511d7a2f6a8ebc27b050e2e5450f830104f60a1c5ca8a1f178a1f6c5f185f70b1247242ee83cd158a04cc75e8b8717b60d543a887ad1c2b24943f8877e978b09ec1438e05163e2e5450f8e150f9642248b487c717c2173c2da8919107a245c427869907462e1c3a08bc49c2b09ec1438b951fda287a608c3b70f45303e2e78e152309300e2a38300972b06e40dd8ac4943f2f740db8ad6850f09ec7029033050e06ec50f91e116620efc7fe8b95069e1cf41cd80b71806303c60891c902160a6459b884d22fb21bc1f04c0f87361a6414c900294470d3c8be4a1f850e06ec59883bf1446287c8eb91e5181e406c60891bb87360a741df91baa3cf17a43df51d7a3d22cc460780b718061a4c04f829d0736173c3cb8919123a20f43fa823907c2072c19c91d7039a2e528ebc12505f9287e0dd8b3123c23f8c0dd809f016e300c05380af23ce287c60886990736461448c883d239e2db41c0838523b9473e1cd828f23ad287e50f83b72392473c3d187a70216045c5ca868b0e321c5c0138081069e03cc8be80cd051e2db28f3c1bb23ce47a67f28c10a3cf06ec7f183af0e822e528f2cafd17290a1e14391bf17b1477e4278b3697bf143c8404b5f8d161a44268852717bd0a1e58f91df050e1a645af51e38c8e07828efc3a3073e2f848e78b86850f0a1c5afcfe517c127ce2f2843f09e11d563748282850f2f742e58b1f1446477c1438bdf09f2478c2da428793e6) (ReplayFast.packedGroup 6 0x1d048014b5d851a4d1247dd2d910e9124e1d4849317522eb48c88b991d5a0f345ab88fb170a2d741578f6096bb2d5c5c28ba9175a2c3c99290c091f73ab45ab82950d860f3c1fb82af161e373c3498bc289270ea42498c392322308c7568b7f079223ec9a58b7f17a6079415d8295169a49140e6839f042a1a4c8d592bb191e322c80d904b21e64434073832691f730e41d48ead16fe0a548c88c23079e0fdc97282af169a49140e6839f042a1a4c9a482311822472441d873d0216419a249c3a92696124c47d83a923223ab492292b70bba2d7414a8b6c96bb2c0c14d8b5c96db41345b64dd3982245548c14b5d96ba2c0c5b981cd0d26374c8e491c72035374e5818b730d264d1a5b6d2ed16362f1c0e6839f0d264cfa424c3c705360e7c3c2884889270f3c2498541855e40c2249c3cf11f60ea48c88dd320623ab4922828b267a1e1c60891832392406c31f868b0a92039c07185410a8e1ae430b867f093e19c42e484931b3617441e68fd10d862a6c03e8b6c9fa3247c8228fd0a67b4d240e68b3b16062d2c8cbc5dd267923ee3c283a923223ab41e68b7b11f62f3c15d9197269702d415781a920620e2c129908384b201248415197a6422d241cf828d042a46ac3459183247523ee1d48ead16f646441e783f705160abc9908b49248a0e7c10a93490f0e460c80d868b11f6465c8d55349a4764d1e35d8ed8a1830a6c36190c0a68b0854135534386da0fe27b0c2950d863d8295dd2bb18761a448d5504d867a41329a0d0dd09a11b9e83987a283d707ac3738282a67f08c4978d2f1106d4cf61d0933ba246404c7ee5339a0261e5a99bc2bb26294cd60a481e90665491686e8deb03510c5e1ca831704fd49069229240a667191c3a552fb872a0a840d752eda5da2c6a922c137248901ee00e82c900f54bd697d92f4a5ff0f4c97f53318bce1f02997d00f24cd4cb61c087a2a65707347475329826a06d2956c839045d48be0f6922f00e6066a8e3c10b238d3d867b081e525594c9e9849180817b048c05e487390e63a92800d00121214c96422892723353ace10a8eb2a64745a455650bf828242fa910c3711e6502ee1d980bb24414c860e68b48a63f027c80d48498d86085442453018d224c0298ec6910e6902f605e81aaa6370e743cb50998cd2426298cc75324f14c5e1e283cd17a54c5610a839f0fd14c4e2e78874a6031d043c9527985760cfc93c479987421e6296dc8390fd20b5c1185015a02a19fc980523ba47630845a58693186d48ee96d868f24754b6e96d8b488d670ed43595311876a0e52987c6430d694c361eb85e90e761b843e1530b867e0c42730c3c31cc11cee2f486290e6e1b8c3e142cd8e7614e41665309a026444a979d30925e62e32984c34f06822ee2983c10b05bd4c1635587d322d94c0e1d08fdca5d30df415c92e8a603183437552ff874e0fda97ec75706252dbe3b280fa90c32dbc43052fb869e0d5456552f98e661da2936c3d724d94bde32f8628a5eb2e341ad8aaca5e70d145c252f19fde448a95bd2b716ba0f1c5bf52ef83c6030413f52ed842a2d72975c2bb17713ace1e186c30bb23aca974c32f03c609aa85fc3c70eb242fc75252e7808a18f40ef52e586a62eb230cc6390ce218643a5524b8a3e492a91ac66124694b8e78d91129b7701346dd52e18c721d2a408c045102130be20684070a952f2e6178bcb17a530be3a98757185d4b7e3f088c085570f441559214a5bb0e6c11852cf873608d2466c3af11990bde967803f05ed233609288cd15f915de3748576a5b71a6460f52d98b66159224ec0ad093942f685e82828edb187c30b876ca5af106c2a64b35843a2cd296ac1c7038a0a02964c81325914b4e24f8de0a5a3179c3e152cf85ee4b040ee52cd8c861ada965c6370ce2185c35b52c985061a940f48026a5574aac14252b1a5623042751c7571d454b1e29985510a9e16743ad4e319c621582962c5390b914b0e5198a37004d233696088cd05ed4b0617b864705f54afe3c3920ea5670f4c95952bd842a08ba95dc7850f0630ea113c4ad044d09b6361826ca5731ffc19352b787860f2c5e94df383ca37ca95ac5c50a994ace3e6925ea5630bcc8e452afa3920bcc3d350c59cf643146b052ada1e63bc2955c6e7226609fa954c35906ba2b2a76bced707e5466e1e1919aa54f359c77881fb1d094a961a4835d15794a8e33386eaa5431f4c460529f841207fc77c4d4b83fa352a94ec7531ec94a6e3ec83f8a5331ba41444bcb8ea22f2a94bc2c506594a564888fef1d494a4e0338152997b32f4651820118894a4684b86710cba1f0a947c1e506923b82946c4350bca139a945c66b00de07c2944c671212e19743de5287890a19da942c3cb22cd4a0e7808d57040e39ba940c663200e1da276fc8570625075e0eb8ede9be70d246f9527fa1e646cc3de527d850a09fc333927b80d244ca93cc137062149de2f283d70eca49aa938d0f324e149d62e784b10f2d49ce039887ea4e334ec8868326a4b7496c5e8526f873a1e52936c7650f8549ae36d87c2a3371d4c8cd46e58dca41aa934c4350915499e80487a4a4bb0ec492e52658ef6498e3a680faa4c30f5c92fc6db24ad287e2f48a1ea4bb1d243d3525b83ca2df208ac435064d044648c9002800b04540028110a4b3085411852578bd21f0292ac59f0a66)) (q (ReplayFast.packedGroup 6 0x209c1c98387071a15cc628803f11ce190c3238d1b1a3e2d6426b80df01ca03a428d8d1d18de3194663903f04b208ac378826516092d6668d844500d6023420785c7070e0e341c88d090992114c2568d1121fa44040cc88e5190e0cc463f92c119b6348418482d91705239e413857318a21114035803f011a10243c683930b8e1e2c2e0838d072217140e192d9213218a40ee81df195e348433288291a12114c68890fd2202066464383310212336c1848027015244bc5ac4829837e0b3c046815f07fe0e4c2e380df01ca31bc632809d00b6009c17680f7012231fa413c1c30c7a4bda2b9c45708aa11146848d1126e215cc26c8c6f0366321a2b9c5711a424ccc68f87310c620ffc03a8e230ae605c483a864d09b232bc68e8c6f037e015413393730606079c4138829212643dc33e8d1b23fe239c63253738322005a9b8c44519b63b3c711866d26dd3b3e66d838d07223b3c9b7c201195d3b3e8258ecf11d54b663c6878b08124b62978c54525e14db63c587890cd61d9a2b8c78b0f1219a42b88766a3af01341c9838723ad4cce3c5878705e24cca8ebc02923ae096297bc78d0f16102497b52cd8e364b3262dc02b005a316a9b5c4b321194b363c68787048e4b329b3c30b0abe4d9a4f8ccf5089631624f1c9f10ea2278a9b4d369189e33e42258ceaa6d34da4624845119cd4da6224845718954d9e1318b5a96b3331c6578393071a0a0468e8263198e336c1c3838d07e20f7c5ac536588e209ea9b1c46d04f54d7e3c6878b0386101c3248628882318b42568410a69f191c2a5534d99f633b42258c509b0f0eac9a748518c8a4d3231ac3a90351000622384ad0c5e42b4000908c883318d420c481185e2204201ec067007a21426becd7d26be361a6cbcd9726c63ecc2278fbea6c7114422c8fae9b2f365c6c7844d1b0d4a0e941820103f235129abd3571f5e3e642298fb2a6c33d3c7a084491e714d7e7cc84571f6535f66be8d9708963e8a6bec44908a235f29abd3571f46111c7df5357885211349ab40f981f202429aec1f91de14d6e232820ca6b3091447050a9848a48da7bbc65921513dbe7bb84491edd4d5e7cf84491f5d4d5632888d0a6434c845d45297839a0d4473843f3874a4a5c1f94823904635046b881f91aa5208e4118207040239a2411ce9103f63bea20cc82308314d4e03481f0a6a33e3476c81f91e393b5e1d38ed6a69f1f543d1534d8b363fca9a5c3ab0faa0fda9a4c51120f949be481926ea68f0a741f0534586760f8299fc3d90f794cf60e68006a65f22c448453258dc617a427352fb869e124a357c6af0e8e1e9a970c3cd22cd4ade037905ca41b0f340da51b5a56e0c9a8cec717241926ce1e289b2966b18e48f640d381a62cd28ccc3a3236937962ee8de4a2e30a548cc501fa5aa407a604c39f22e10f1e1e38c08a13b0e7c8ce4ef387664272446c44711193b9630986749dc707dc7854d3d9a7a35420ebc63903ad399e2b992e0965f1794733411982322cba6aecd5d03f63b926a5cd4b1de607fc6b44d4b8412352a6adcd5b1dc6080479252f18a860bea976c5c10b8e13b2972c71d0e0e0c9a2bfc5e50afd4b8603a8442a5b319b431452bb808e109a95bc6d9088545f63cb8913078245f294fd22b1b214a5e1c4838105f135360fb82051a99471e0e191c6a51316ac2485243a486331a93fc40924b717042e384e6824314dc090524398a2082466d4d61825e06b26a7cd4f1ac148ae7d0844b1f61471e0e38254a2ab18e431e82f89ccb0ec49574d519cf23b9c0fd8d5e9a9f4a7c6a881fd1add34f67328d4f03ee34f2732c20503fe39928a5c1f50af92cbe29b8b2e97b7164c5ed40b38166009a163c4990992458c2734121858e04828a0c6150c461af2597c2c7165d42263069088a14701bc85150f595aa1af2860c3810f85428e2f490f5106a0f5c3e14e67a296139a176c03d24860232174c2ed05d11fbe3c482c50fdd34fe69f8e6703f2081c6a84e679df207ec6b74d3f9d1e399c1008d3e9ac33ba46b082011e5541fe036806f252d419e8139140a0bf0e6c1ce89989fa313d48ed4f81875e403c91583949ec301ac0794f23816e06ba77bc913230137ce7a68dc5045a39e2647cf291dee098c7c04c8b8786417a607c5d30ac12db61468df294af1a641d18c0e9367176c0a081b48a8313dc37f44938782428a1fad2f123110c6e1de85dd0f0a0a741cc82152246248c4958839262a1fd496e82d107c109ae2498789206a17a41e98e770f7e1b0437086e304d62ea44e58b57052a0c6c58783a92322499c5cc923b17560e8c8cc8fdc86370f4c2a0426b89260f4c2a08a57092640d418d83ab16da0c6c1d58a57052a09aa18dc493206a17a473b86e10dc6295c18d89b3135e2c0c83b86e716f90c6e24983d30bd239dc37086e307ee0a2c3df8789265e09ae18d8493206a17a41e987bf1cee1b041a9874d07920fd45e88b4b24b60aec10a826b1fb60c3a1fac493206a0f4c52b831b1916184493f907707ea2c6c970874103ca3c8a645d27f2512076c1fa8b4b24b6073473343f5a0ee41fc58d431b892640d42f48e7707a61efc3c483a920620fd4157831b25f52db6581907716f9295e24990350bd239dc37086e307a61efc3c48a5716f60ea49339191206230dc60f828b055e0e849908b4924760854118883d1232) (ReplayFast.packedGroup 6 0x170424182a71a3632bc3178575a2c200d2115c09f07260e1c14582590f161e2468d8c6f0c5e00d4115817310ee2cfc657908b1eee15543a888171a41120e23087031a45105e3c68787261d042601b84f108521e343c38ced0c7a105c0848cee882f33b401b8ce908521e342e385c10f12105c37686ef0dea33c465f82758cb61bac13a84e8882f105c230c429006e496a20bc4170d1633b431e803719d213c43c683930f160e1c0e1865b0c52004c0ee846118c20964258870b14791186676863d02e6329c6d98cbf03fe035c6244417806e0c5621482dd8b8e4322123c78d0f0e190c12386bc854f05cc27442458cb6496a0bdd0a724b505963c48d1b2272002a01ac03526d5042635a870124b500de01b858908c200dc2c480a18b8a152a024c0e5035d00de084860b1a4234446768037048a00a43c5838d0f120e44024860d0ece1da42aa8575190e0cb405091e518a1028662d80a11a3a1c3c13940a18062018431880290ca20c52024c1090c1634841228d1119da00dc3c685c70f16070c050804903ba05943358629216207c462d92cd1b6624541538d1b099e319468e880b096628f20b2ccdb195e080462880e918b5028639e8c6c806f0914084860b00520e343c4839119da344466d8d1f1a421a1c63f803705ba346c317841710ee422c0508caf04023ddc628855502c90286323878b00521e340e1866b26da0284314859f0b3a05ec4a542dd8f12467469141658ed627c419640a18d0e191c014878d0f16070c1588c57187e0284335936d188218a42ce859f02ca252a122c60b2666347c084860b048a3482158c02923c90916158860b005209146768c7f22ca21dc84582dd0cd63aac65742dd8f161e243b387690aaa0c8c7bb8cae848b182c014878b0f120f8c17781971bd618ac306864306da1d9c191855500b633b46288d1b195e00c47bb81ff110a331c8138245211a12cc63242b1821210a4014878b0b821e242e28ceb1a2e4ccc68a82b118fa0f8c3068767216e1da2158c4290f1617143c485c111b60b7465641098c163444084860b090631443208c4d160a182c63883e30c5600a41588c8718d62312158c3e30c1a0bbc6f581971cc632bc1b882b116b131c6626933318db17142a84c4d8c163444626864098d7419c4424c4d8c16316c3918c4c98b700a48f29242989b182c6914b058c1633b2473c8e7195d09ce3c6878904e64a8a4f8c03f090643f21f1c04907c519063058d110c82348a405c7870f121bc46918cc70bee0abc3ef46418f0e1e24905460b821212042e2854b08c31a1c95a42c7997207fc6684109805209ea02dc393070e0422014c44508c2016c01482c7192a4da4305864109ae27c2402c78d0f0e1c4c35a46418c82113c2258ce88c8331342238c488c17016c22282c7192a118401493691896339c22a8cf70a27135c68242c7805211142e0851311c24d7c32d8677014a1ab440582c68a2700a402d8461070e0e349b484f10c16144c32083f709af17dc26b46418f0e1e24682871d0fb5144e01484f100b611849b486410a46144a320c05b005213c426b89f08c1713c42e392cd2152133a26bc7870f12135a278c5c7099647fc26444d78e3a1f62052c5c7014a23842658713099d02961c985c7070e1ab4266872104b100a602d8461088a4d346288cfb11c236ec64a8451089e088c16784a51a223424014854518ca31fc62d800582ea0294002902b1009042607280e904b1016e02d80650b8211842e3810909d10bb65828c948213118402d806500d2019c074801b0f1a171c3c585c103860bb40848c8685db17043c685c70f16070c1768109195d0bb6176838d072609fc3c6878b0b820e442e281c3036631bc635863d0c52197432d83370b0e31cc9b38c7085db31b40d98c84821318f4314865b09e1016e01f8461088a0e4c1c3808d00b6101c309861b03ba077c08480e501d2096417691731a2233ec2248cec85db111404684070c3604241c387890722182c8ce90f91a45042622283870722135c30590f9012333ec67684471a11016e222803f011a0e4c2e383870722016c04881091f9a4b046dd4109888a11842e3839300b6024426b9101070e06b2048c0e501be027202dc03f088a02340af846107260e1c1c683910b8a070c01380f725ee47f47e680e501be4dc416782ed021206340a282f725560964917864100b6331466c81fd1959016e6698ca918c631b46738c7b037e016c1ff809099a711246538cbf03fa334a7e6c44508c20e4c1c384d711c232547e686771a2234242268cfaa3fb118422285c723fa03a407184cd192a135e26b937319f2111c683537388a6112467b44d799ce33a42268cea88c3111426b8461225e20ba9b8c393070e07640ef864304b14bde87e910102114b062a1860aa25f00fc035808d104e33b4470921b1b75118626b8827088a33b464a90f708c22c1287bc8270386192484cd2d9170732bc5acc1ff198d2c162e3868326b21332230c82709ae33b42e0840903861e342e386492132348496c8caf1b7611846888b050ee2347a582c2f111cf080466d4461904e135c6768649088a20049af866508c223841c9838704b2070c2e084090f1a171c84c8dbb072215142a182fb0b821e1c69185f70e4607ca417c82718a1182e880819905f515ce0df87310616182c41781e689af))) (q (q (ReplayFast.packedGroup 6 0x13601a8037000613cc000935f1b7623840268c9505da031c27985c70b82059409680a082cb0e1c2e083910b8a0bec2a1817d0cba19dc2be86ad02ca33743ba8d1282fb336c6638d1103fa32bc33587751a41031e2798001006a00dc324804d0b8e17042e283fb07c6153c0cc80a1a136023201bc001081e119c89740358006000401a80370142209c87b86831a350286000935f19fa33ec3418661198207fc6544037806a20bc6254035800600049af80350d06314c01b8cdd0402346c3308cb0806f000c000868309e60bb4050847b1a3500d621484f30f1a0004203878b0c9205ec000935f018e00d462286f318a2196c62a4035818e05f43798035000200dc9af417d818e1bb400180291992105c2528ca30dda1e1c3c48cd11c5a17ac3ec40c7800600049af8029018e08ac6648cc7194647fc32d8c5f19960fa465e8eab0fca221c63c88a502fa140466284a5030908ae000935f018e08ac01bc65b006d08ae02b800300024d7c326802903fe32bc6588cb323fe082462e90ad194a0fa444387e5114a31dc8f8817d094a32b40c2c47b1929031e21484f3048a3142001c003030a314400088e10d160e4c1c380c704b213cc11585c70b82035c274422b8002238423380b91929061600084f326be04264138244818f00046dd9359121900d666581ff1965000e00180790d1613cc000935f021243dc01a8491018d0426001800109e60284176935f0c92070c0848827006b196c01a410980f2124496c88e6818f000432485c70b8a325417684cd2486204402e40a18002192402685c5102901761f1854e800700043c38789000611ec02e85a70fb2348a02ec00100ba1924203878b03861b4202ec0010006118c01ac4f324b5000e34584f3000223842e38c9501721332000c00309e6000406387ff00ee01740e18001018e4b6431580a1104e00d4001802919da331c01884ad211a1bd447e40c7806a00044138b83014200044138035000600a46768caf006218bc256908d10f622941008cdb0f0e1e2427f85010bd61bb469183ef0fbd02860008827006a000c27984f10386346c3218247213100de0ff8cae8003000467d80350002339c018800309e613c401481c30c7a028467e862f095a423443d88df006e088c0848cff018e1bb484b41098dde444201bc00119ce000c0508cfd095a00d401880290c5e423443b863d07fe1e343c581c31bbe36d400986290cc208ac6548d0104020bc466a4035800613cc2788001038600dc31e882719ce00d40508cfd095a496c063c78d0f16196c3148a3d0e0e3412050c001104e000c27984f1082e1c446824035800200dc41380351982000c27984f10dda1bd420b8cfc806b00dc0008827189636a41118ce70c7a000c27984f100521e342e385c10f12070c1238db319fa318c31784ad006a21ec46f80a10dda1bbc13a8cfe81431e343c5911119fe196c3858a3d0c5100de0008cfb006e102400184f309e200a43c683930f160e342e281c31a3633b462891ff0c86091c63292d90c52331c2578caf0cca3474140826316d211c40fe8cdb2666152a01bc40900521e343c585c5038600dc6288d1d0cca18a432393650a95017648a805b84e24bb201bc03718a100fe2389100806f00fc00186ef0cfa1a2c0148ced0c5e12b401b8cc700b607746d9822300ba319202dc68b00061bbc67684ad006e331c035803f08120e4c1c885c50386191c050847125ee009c0719120806f1b0400184f309e200a42e2828b0e4e3014238934f0052000c27984f1180a0a2c360838d03864b6490f8caf0cf2098c5ba40038002000c063868b006e016c67d810918a1016e4138c4b00b636a201bc003018e0004014803719ce33ec1ff862f0c7a06143f2933318f634048b288770456341438e86708457193432d865d0cc233fc6818ca90cfa1cc40df88d0830b000466a851319f2061432e87751a0506160008cd503861e2c3c6863d0c52004c6da8025004242c400082090402330465482a511d900de001882719da00dc1638cdb040232bc336822b104e1ffc1388c6f00a2070c96c86471a3e336c0188029030a42848a142c7806e000c4138d230f0e1e24153c723240108ae68884691c463b3a01bc003104e331c0ff8037195d04260149362818f00040638cfd19f64b346608643100a1c4c9438c4b03fe32a42848e02818f070c204882719da346c32192cd25b2331c65781ff18a200fc035846d1052077a01bc393071a40fc3ff4003800233dc4138d08800300dc00080031a1101768118034800700dc214925b000200dc31e90970e0e343a000c109006e13c4014878d0f16070c23080030c7a196c31480131b6a017484b8393070e1bb4385870704b2031c2568cd1000231d40b982c701ae3162063c70b19920c540b98cb103fe035c629405d8f1a1e1c38086b48007042400184ad095e017468d400388c2042401b84f1085200a400184171a36031c16e8cc701821bd4602848d01ae348c1158c64818f105c68d862f005209cc657831501b215d46324003854e000c02ed1ff18c9000e15386ed08c2042401484830e1a346c6638c65000231bc0b98caf03fe035c62840018c5e0174280888d114622840018819204e422c4048001018e1824146869a89070a9c01b872d0852171c2e08c6501b213a2153c461021200dc21480290b8e) (ReplayFast.packedGroup 6 0x2dc48645f58f9209aa2bac6dd0509144e30d86130036004c58483f103e20ad4157867103ba34fa288c3b70e95140605b81b089e31ae48c144c5880e10342a644c3876e06c2259c35f11a9120e05a890c88fb472453091bd146e173c8b48a0714c216244e7834f08f31d04712887488eb022c24644699d0239b40ff8d4288c30e7480544198f0e402220bc2c506be0f3c19643fd943213e451342eda0de17ba123c409080e14b4123405981f20ff4294805905da18021fec0590c36184c9a4866e858f142c83e42758bc61f1c2fc424b949246044d141df83be28f434c899683bf1a3c348898680b3037c204840700b2144407c410983ee3c4a07cc27b01bf0ff412581df0212111430d861301be36e423a827481bf03e406f8449080e077c1fe8ced058e11a21fec0f907fa164c2cb895c87fb301c125c24b01f20ff40ef85170bc217f4205840d02f617243c387da81bf105c2048cfb03be042430d86130036004c06f8f7301d23cfc10181fd1d5e237478440df83be042422280de87fb164c50340df8812037c23c41df81f2102420b81df0892114c7d642759d8619ba125c0f9049609d420b81de84eb092c1fe8109088a186c309840701d2106413a83df1e6d10661fe80f9088a186c309846104ea1062230c0130212111406f824b080e11d46f78df50366392a125c46101f2114c22483fd07ba1114204824b19f63eb439182c7081610343f085e90b91092e30d8613049511861fe80f90892114c222861b0c261024230847d07be09d479f447d87be3cea230c0f908a61124222861b0c26102423086751f59118608480df01f211241fe84450812118423a84799bee10240098def03663932230c449088a186c309840904ea3dca1fec0f908d211d41fe846088eb1114084801b0af2186c2038de888d3101c23484491f4d11a62048fb687fb0ff40848409080e03a41ef936088c310242038f6e8833101c20c84491ed510662048f7287fb1024203935683bf10242038f95089a3e7207cc4450c36184c33a81090026006c222840708ea106406f80e508c20004309861b11ba11a404681df059e057c1fe8f131b9a37ec0df806303fa3dfc0c682ef1ca203e4708447588123ec2234c1090812101c23484791f6111a6009861308c20774222861b0812101c33982b31e7a146c23a4461888a186c309840908c219d47d844618212101c234846108f310640748f4a88c311a400d84450212186c309840b080e19cc23e8479088a184c30d86730212101c07280e922e6149c12b8dc51e6a11847a6447d888a184c30d867308d2042423e80e501d245cc6f9447d8212111430d801b0816101c23cc47501ba1c2c8da44759e86111c79a4469888a186c309867508d111b61d3913088d30424009801b088a101c20c80df011a3b1c1018f7f031a387a230c4b3130d10667de84471f41105e22282fb8c363b92084c40708120bec1f184450c36184c337840708120bec08483e30e3a35f21f1d22b08a2115c7ca42fb82120bec20b871d07c6364220bc407081235f21fdc5e70b910f8e204840705e3360c2248d7a82130424178432f8072106218ac6210c36184c312923d146e1a3c53042fb8c26186c22282fb0cde364217dc6130c361114204831508920bea18ac407088a186c309866f1af50bee3378d8285e3102420382f11af236042238d8885e3102420382f1089e11547c942f18812101c7cd844b1f550bb638382dd8bc247d2163c40b081a17d42e442b1888a186c309866e821304242048407056235d42268d768563114c2248d7e8213115c08442758e3a19ca138c2a91be1091e045848a848b19c4244422b8be640220c2c3a507ed05f636d84e682f71e242f1900882cb352c6ad41098812101c22c84511f21031e2428162814b183430b86b88143198431d900520b90176034857880b3122413d404d80a6016201bc3a9231900d61d186910b9a1e5a019c033006a39340d98df6806b113470f40339c9e06cc6fc402987f20fc41d587d8800b3de41018f448007111c8b082268003001400180291a0e00049af8dbb006a335c1788d0b0ee200ca01ac7750067343432e8d088053000432488e107260e1c0268029192a480c40082590066348c05286768053000401480351b760bc401b404d800236ec01482f1006a142c64a803788ee11e49af8cdb0eea3484628866b26dd00d601a850b006d00d6000800511c200d401bc0050002325423b8d10806b0e4c1c384c50986096468c80338f0e1e2439187d88053000400280290c920f8c2e2854e80530004014847719b600040148477000a00cc68f4029800a00d4000838711c2480c1c9864910020964074800526be193401488270cb619743308037188e335466e8cd919be338c65284010cfa0ca40df888519c218b43989092806f0e441c6865d0cc20cbc01b85c10b8a15f46218c571896313c1838557178100de330865d040232b43ba8cb6806b347c66d80338eee3442002c005000236ec1c3839125e10016001800126be238400291d702123422002c005000211ec8fc82ec800b00046dd88e126b219241f18003059e088c6848c7f18ca11d41588033192a31442528004800700d400086490b8a013423e800307f60172001c0350002013423f80031a361a0c663803709e61924203878d0f16336c0fe817b195d)) (q (ReplayFast.packedGroup 6 0xd7c82743fd8baa448a17dceef04ce3d7a158c0b504a5091617691348027381400941df8f9239da07cc35f0285004e07c8407081a004c278854a80271604804919101f2004c28983150ba2301c27985890372254449891db12cd03e6009919107521884309847d0d721e9c28a91c90a8e03e20eecd9b03f63c620cbcec102cb059410181f71df1059679581f91dd1009643a858b1fb100860688282802711d4009401b87522412009c513062a0084009801b05f6065a00dc4db07f9004e010861b0c2619d4310861300261af423e86b880273f040b28021000a1a2c0ee81df004a006c009865b180e02320efc7d30e4907760b281df032f0ad4318416580420bea012c98114321a4c51340218c26004c0b2802103ba001a010c6210c26008435c81972306065c2048407004a12340108165000a1f241228fc30562265c4d186c312e6034419342b1845a08a46e580e31e890916310861300421ae40b280251f81065e01286210c26008435c816503be3f02012c6ad00430594009861303ba001c15a80050812009400d8021064e034480e88ed01ae09120b2c409080e0014193901d01ae004c06c915d07520344060840b09ce17a494686090a260c54310861b0c26009400d86250042106423e88ed0ece1af48b481b90d0e24140cb82b1001605942568987135a2db44ef46878c42184c35e801303ba254449889351276259c14681cd0d3239f220cd15d0a260c5420c81b90d0e254427c89608d0f065c94d4631800a1884309872b0e4e1f4c35e4609880e10242458005064e035c80e45818b02182406d901c8c1317040028b868b03001493f4513800a102420580591fda17cc2fb84e6848f001c122cd4d1ab900161228005062a3ee44028005062a05ec1238a170c6240240008393070e182412286c10a261c3438182550b0225fc4fe8dcf0c9b404c8c04513900a091c00283150c62402402c8409080e33d46828d0f088e144a123c1b7048e001418a817b0d8225b46e78923122618241238005062a09142978e0508ea24c48c089508c6300142f083148c13001418a8059048a18241db87d11f8e06b2304c247142206dc4b34247800a091c18a45138b4e27da123c5a900b105f672e8e7103fe34e206fc0dd011d001600282470d350016318864d0c12091c28980050baa201412286c10812009400d8407081a0ad46e78929113e17bc06f858902fa15fc24481530e0e1e82326c247048a11f434d42478c62091c7f28608848f091428980050baa1b046e78929113e17bc06f8589048d037e2f7827b0b12037a289c51309ea09ec00282450d82373c0dc8923122619342d582468c9b1a6c23e8e050c9a259a289c6310d0e06e4603895082fb16241238512800b0014122817d080e10340dc91d512d900160dd824502fa18c45248805145a13d440480050e1a1c2c7e24809848a1024203865b0e0e3e7c7d7844b1b1d0016122817d145a285c00281b912d90016122817d0c62292427a80df100a06641fc87071012186c309801b002600140038d091ef223740fe8f0a901313d47a244b3874a12ca402c51b04891e861e790308e1f101c20681270aa118c631882448e030e8c341d3391b9d18b63e4902e882b142c8e541df83be29b44ce86931485091620a8244849730442a391c8848b091412584758816101c31642458c361884375824b0812102c12285e101a213a2158c9e30ea61d5c52a42458d5a0ac430d86210dd6092c12284750cdf0f44154903088eb0c54204840704f611d434d4245848a1f62158c245062a092c26d82b10fb23f1226dc4fb09ea28f2143c2871f4d091612284198c42184c1db906123921ae42a387a68497188426d86130a320c5428a850f049610643ef86b50cde1a6c341903903bd092e30d86210dd61b0412284db0a1e14642798419062a1c042c4870f074e092c2eb85ee8e1f1f647564701a0121e1c304424b918e23247f789131b9e092c53b424581f2145412280f88d5b186c3098670848b186c3098409080e0912354c39d1fb91a6e0dc81bb128d1a1e0dd89fc8d07186c30986731fad19be0dd8a108cb7102420385b48c9b4604498457587b215d20bec51b02f9182e35491828c1317342e58a4282fb102420585e902f9144e2ca858b12a911f63e98c110e7a460c35583b7239200dc08582b5242a0fe433d83b9079e0ce4958854701be11f44c089ab145a27744df839f042a1e1415d8d2688fb091c1b6431588fa281c603847d140e0c545309169139e144c48b88750b9e464451b4513862a29848b489cf12ba0d543a084f1185e162471044f18c2618948b4874a882b1e2420a4315862a11f450387d314b61f2480d91c90752009400d801300423c8c8308609258626443d3869305ea13c41e7860b01c60fbc289460b88fa281c52d861b0c2637c44e78671181913c6533861b0c4a27a43b4875300150c5623e8a0707520c5430582b507f20fdc95883cf06d90c5623e8a07062a0ad418a895d08fa281c1d4861b004a006c31283f70cf60f3c533876913d2054c3a981371cb10c5623e8a07075218843098f230d6a0c5430d86130ce23f5a262cf2320c213c223ec3dd036e2574093847d0989192660887190f4d191e1da86ab0f4119060e682991ce118c620584070a4e18b605b84ca8c17460c304c6210c26464483086b88bf3) (q (ReplayFast.packedGroup 6 0x19c24a3c94714d21a4c51f49478d321a4451c493b8c2a189c3a581c5038620bc23449359a8a07fc73748db8c4618540e281c3032e0124411446988d2236c77681fb1ac924c60e18ed0922b070c76a490d811619d247bc17d11db35640fd8ee091cf071c0e483a70729237e4e8874114d123764e5874114b9236e10281f71aa9235648c891d107a1fd4967837b07c123460e281c92021231630e8615038a070c0cb8e711dc219cc0fd808b1ab1228e19e834d13b522363c383b7201d20d63f09028905f25d43a08998905324dc3a08962904f1c6492f48198752403a34ec2bb26151a2634e88190f8216fc81483850d1120661c090288ae715cc83248158dba1f0a409c5e5086a4822406c14106821d5c1e28ffa9017143c46948098d820c9a3d0c7a10e1f2f3c38781bb177520161cc92fa8f4b0a3c84847a1a0662afc38781b717751c3e6038abf0e1e06e45e7470f8e1e1f3c5eb83cd0faa2f548c88e050a322f2458e918112223fbc8b38ebd17991c3e6038abf03721c3a3a4c6711a7d1cee33c87be8e6f178428585fe8e1f3fb45e746e78ec21d7422546d3886a15fa115c21704fe403411582528da3178c3e783d30f7d1af62f387ba8d5b178c3df86790f81093e3a0834f24dd0906120824f07290c2618483051ddd0c1e71f83071c651a6e81290ec800b024c02180048d0f1d24963925c8cf3198c814867f08cd196e10b867907020952318c67f0cca112a24fc5e9093e1b8427646298e3a19da002c0051b4118960028d608c4300147c0461b800a1b9a097c005025d184e002873a8c13001498645d1800a4b222c0c0050da115ee00288128aef00144064573800a1cda2b8c00524451536002901e8a230014369412b800a04aa1bbc00506ed135e0029036815300140544219800a0862264c00520e5119e00287a4889700143144027800a009a206c40126a90136018844b00990cc61568282854f010403584670886483c2134273906a0cc40f6405f80be09cc585868f162109ce34c86911735017e5ce8b130d262eba004c05f0011028e31b80488123028c660405b8cc249ea024c7110d6d002600480490002325c66d8203198d01260008c970012336c024820718a10126004804904e644ec6f680e900b60104048827a84e7000464b8cdb03f232ba024c3870092321c0d980dd18dd01260c481ac8013002402f8273054e31441c38048854f1e1c3c4840d054e331a206c001040a325a139c00900be1324139840d0002331c64b8caf09ae07ec62844d78b8e170406e84ec881b331c1f7870d081909ce264805f0012135c663870d04e5135e02f84c909ad139e77b886e89af331c92d805b80b61ffa264c4c90b8e170484384c9070e15e40d644c980be000464b820518a10e460fb8cae84771c0c80a41638e96152a063cfef1b9d018601d808c80bf017c03080d1256d018600486770e3a1c1c976405f80121714030865f2032017c38e84d721c208ec2a5405f8cbe171428885710af6197c0008393070e458c896914f21f219d412a862b018e058c64d8c8d1932327c6418c93193a098c329867d00be0ffc2b941638b8e13241c8838d066e1e240fb8cab196e32c46538229095a2cfc3a98b18818f00046518cc3199232446658ccf197e33340df86530cfa12b401c83ff0e622f6445e40a39946330c6648003197d02860008ca3192207ec6224061801219dc383871d24b5002603080a100124ad2030c0091a460004650806118b2081466891f90a99018669180090142000465085c50b0233440fb8cb90cc2447a004cd230aee058c0008ca10b82171431d8c0b0012028c3308cb903f607dc62c8cd1117e06648fc9206801300142bb8d051a46058c31d8c0b1a5619540508c81000232843c6878b0b82171468c857d0aae031c0308a1b111218a48778661197207ec0318c59008237bc644830b0011031e68c8d230aee34140008ca108a211342738c591a1e32e40fb80c719a101867bb8431197201846f18c888b0315dc2e385c101ba03a427445779a4602842e2865f21f215442e280a30a9d144e880911e8a23458c87c854a82c733940008ca102c6081c62c416399ca0004650816304063342273c005038a1e343c584491a4633d4330863b0c51058e0748ce5000232840b181f91971058e89d8d230b8e170440784ec81430004650816319ca348c10381f90406316465c8cd100d223dc0719101014203a42738d1919ea114c6874163800a0004650878d0f161444668851318b207ec6918cb9038a1984314863b02c6153667a8d0f0a7f115413d45138b8e17042bc806b01d2426a288c001194208140fb8c5900ba32e2273cd291a1e000465083930b8e0e1c2668c6704b612c41168b2c81ab142c24c85e10dd241ac2bb918509ce1d8c3b280d50885136e3c480b709b646f2278c5330b36152a260c1b10a9a153c02386450982109a26dc4990a1e17a423ec53f210111d61e992d0881b1e1c3c487da862b073411940b3800a02ac05942dd800a02bc762422b800a190c8f4417b801e43c202cc399224d00168b480050c2618947f185110e1d004e10b82a50509001616e831500b200143c3822b0819001616e8315000a004c0bd84198fb63fb2002c005062a0b76009869a800b001429782dc881b092c02c440ba0361af2204c58b0bdd03e61e780f8880f) (ReplayFast.packedGroup 6 0x63449d4955809225ec0db892c92a3110c19349338ce224560e289151eae07dc78c48e787021314311861512a2418479186b9255e3f8c1b848df838a070c0be81f7040a3522262c61d0c2a07140e184c50ce222341f383e5032d23164738048898b0eac31186150989228e35591c684db07140e3826c9093170c26e857c8c930edc3244829914626ec1a189b88d3710d434d481987820ef44db4717838a07243a687530ea2276c4ff814d07aa0cda2e0c381038e070c2e080b504b51706311861520c202fc35a45799786373a136c3d904d9131e8e3914f12c10dfe3b38336861713dc13d4309856603c2183c07d04210bfe297888285f7178c8e842f98e9a43b2136c6dd050104362ea87ae81431f1c6084049821a028402483d1079e0f4c1c0861d0032008c31381c903861da4136899f136e0a3417c815306ca494217cc1c505f60d9417f896884db189c02483d3079e18743b4810d01420f4400c802304da0d940a982f9038a070c3a98307126604dc71781f71c6d0c1e0e2828d03ca24b409b8e3685f31d4c17c42ff83ca04dc71942f9838a3bbc71f81e5026e24ca136c62700920f4c1e7861d0ed2043413682f885f70bec17f83071c710bfe18583091dc10bee79883091c7d0be63a983491e6109b6024862707a60f3c30e8769021a07140e1875306923bfc0fb8e94821b028402483cf021a25e2112c1c503863a149ae8f32821b0f3c1e889a7051a0f4c4f783810c3a071400c86270392070c3b482fb04da0be417f822507ca0d949538f650af21dc43a8810d1e9e16844f042fb879e189c1e9861d0ed218540e281c31cb63a0c74283e5032e39c433a82010eea34dc2438e7884db0f3c31383d30c3a1da41e889a7051a27bc0e280190046070c13681fb03f20bec9538f331eca3d5c1b2875121f2054c4f08473090e160a17dc3cf07a2269c30e8615038a070c1f281971ab219c408786750e3a121c3eb8f27191e17b44f2426d8c4e0f4c1e7861d0ed218540e281c31de23bbc1f281971dc219d410387751a8e121c7734225870207240e182f907ca3d8a050c04907a20f3c30a862703860284112878f0e9609b44bc89b9134e0a340e68e8084db01241e883d305f6275c136899e85f7185431382250f1e1d2c02483d3079e18743b480a107a2070c17d896f134a07343a98edc85f71854313878f0e9607140f287531e41089602483d1079e0f4c11289d7133e27bc136c9b7038a070c14681e5039a396a112c5dd014201241e883cf077208944b789a5134e0e7c15d81cd067a0b844258fef1cd6269a114c10b23910896114878500920f3c1dc822505f6305413642fb982a274a112c225139606e46038936844b17743c28049079e0ee411282fb209a070c4bc81cd051a3a1217dc049079e0ee41f2904d12f227b43e98353051a2312136c999266e27b2112c10d266e0892114c049079e248c11489b9226a466c4e58fb913a108a602483cf0772188c30a822904da27b458b916b23221ae2136c92321ad08a660388551246043498c913512b108964c681b9125904364f281b91279028639e804907a20f3c1e983b9021a361c050899f12ea25e44b7898d0baa4132050c73d021a01241c087a7021a189c02483d3079e18743b4868b0e7a0e043d183d3079e0f4439e8d8701420ee4311861d038a1f4c1f290b5044a275c4f78a6f136e0e7c15d83410522175c10a8f311dc23cbc65d837f04ce0c2c40f81b4844b1e142ea822513d626e44d3829122460e7c10a92db124508962ea81c30ea644d44938845044a07144d289d1042a0a4417d826c844b1d4c1cf8341078e3cc41128e948143298c4f289af0142272a086c049105e04348c89140821b189c1e983cf0c3a1da41e8810d11be08a434885c0845329cc4e989ed109226d2086c3d3079e0f441c68229021a131c46e410d8fae148c086921322fe178429d8606898f06e460388288453189c30e87690452131c34c85c180161d044eb87531371131e3a089c0845329cc4e989ed136a02861cf85dd042a0f1a024c8190f0e012405085c112aa08a460381b912c508a640c80490c2a189c3c3874b01420e1c1fb878904521d044eb88190092185431387870e9602841c383f70f1217043ec82290e8225542e683a30012171c2e281c3098e259c4b68c98898f450438b84c720f1259e3a080090b8e259c4b6c6991382147e28f922c92cf071466481f71961131e0e281c70d1645043818797098e0a04488854b134a3fbc2ce9285138908a63c386230386327466682291a4a028c68f49558c2a189c3c3874b0386272c46e81cd1939170640c80090b822572050c1c30092185431388190f0e1d2c4178c9d199a07140fb8cb4812307140e18cb9194207dc668404990320e1c1f8896706ca0d7c40c80490f1225a44f7899f0c3a185433881c5038e00640118091051a26dc140870702a604dc64440498c4e1e2430e87690c2a19c40e281c30122012465c81f7194101263c386230c2a07140e381c30e0e012414080a11936323464f82630ea6269a050c1c503ee32dc6588753045225e2048c61d0c2a19d433887870c4607140e18c91014233448a4847312aa01240484967903225866638391838a070c1c88c96928f251c4cc89930d1e260a4aec52b0d7d255600880190a5a02324a8c1c3038a065c4a5c61d0c2a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x89601f801f076a0124310861d0c2a245433a808b23f608920aac15511ab0a6445148d3807e07140e18d508c4300fc0e281c3254e071431081f7111b08146ab4621838a070c49a420383fe351200fc03f003e012411188a302a9007e0e281c302aa007c04881fd040639ba048c1c503863a5c0fb8f00803f055400f803f0c3a1854451891505320a34338826d1351007e19c8155007e187430a88a3122a024414c828d0cea283450989a900221c5c90e8923124a244c3f891810ef627e439e92290d6d004600881c70032007c1b7837107aa1882172c93d05ca276a294c5290c010b961a3894282ab071401f81c3254e089448a8ef11d0a187430a8019004619d48a48445090e11cc79c8f4f1e820b94031865910ee422c0aa8431224a39042aa8f65031a4532414c3cb1ff120665098943134627fa366c7e31eb91ade3a089ba8b830efc1e68a12847f00fc0e381c3047e0122262c71f0e2a460a205c1cd05cd0f9e506869913f10a1e4b783791242235212dc2871f89058e28780b711a500fe01f86230c2a07140b1840b01c61b3412d84c5055e0fb41f386b71016251c4c4900e84b700fc0b1840b01c6096c80d840b01ba00fc15b89b50fb6058a12dc1c7039217044ac87db01ba096a366c40b01c603740b1803f07de406c12d87da8817058c01f861d0c2a07140e1840b01c2146428a86731a7e0fbc12d87e08817058c01f86cd07de102c06887499c0a0ada366c61d0c2a07140e1874884b71e244da825b135a0ada12dc3e704b5102e01f816301da07140e1894b1a7e0fbc06c80b5056e26d43ed888d23920f5456d425b8b820ada0b1c03f0c3a18540e281c304b6038c0b1425b84b602fc205425b881600fc311861504b6418435a45a3a5063c0474b81fb1ae5096e12d840b807e187430a840b01d2038c33885a30d9a188c30a88d320361ada366c6230c2a1ae441445a38386252c76a440b807e187430a81c50386058e33881dc807f0a2c0e282ad05660ad44d3803f02c6102c04f80e321ce26dc8c189c51032168c4d58215125a1b340dd8a32925b06ec52e46cd8d3227040fd8f1c8b4706ec4d7440b934e146c076803f02c6102c4d3851b056a168c38586cc90533f146e889831fad1b360e281c9035e06ac1c083af0d9a3e1c414832d031220be1a990da8d9b06bc1d790ab0355168e30e8615064e47cc392440b8566188c30a840a82c7269c28d861d0c2a126405b911b09961c144db92ed054e0c9a01fc51b134e1c342d18019064e038c0d5803f035e0ebc97686150c3a0a9c80d86cd0c4e058a2d1c51b134e1c7c0e281c312ce34fc07680b7013e0ad42d191c9024e26e22d1c2b505660ab414589c520be168c273c819077e06ec1f08a3309ce297240cc1bb1319168e159905f055a0a2c3e5881907c221b44378fef1226258c0db85a30b9e4604230892d1ffa20ba2d1c9bf0b4625324b1c2b320be0a2c53981b70926258c2d18a4e938b26a44bd8a0d13f208541d1869921aa46024dfca2f25c229124dcc7191cca0dc24d3c9c5137e036406e851b038a070c4db911b134e39bc6a289b90402273c74b49a781b203744db911b138a146c15981c5134e3c747888dc3130708b42588982934f036406e89b7223627144df851b03f607e44d38d2d1b1e368c25889ce938b1c7c38c89bf01b2037415981c50386259c69f911b2036273c311861d0c2a189c0dd81b7139648fc4e2892c939f06ec0db8a33138a25324e5c39b05160efc0dd81b707c221bc489918114ba258c4e2d10b035526fe06c80dd056a0acc156828b135225ec10a89b7223627e44df89c1203628324e0c3a323021a647d449bf839a45a44dd49b9800e36f42588ed8936f07140e187190e2a07760ee8ed4936b07140e383d9253124f61a18357127926b61d9900e935707146cd8d571a5e1c2c1338da4934f07140e18d3f0e3e35ca2fec6db143d168e2ef903d0b4617f2391cecb25c117f639185fc86f30d3c1ce8735210a0de47ad4989931233740fc8cb091db0d3c230425b838e070c1d9825a8b7f07140e1817d0b7e23b24d2d0f323661eea2d0c5a121d5268e3a891670b22385247ec2c92351187e30f86b8844f12b411386ef11f9267e3068426933b178427745358a6a13ba4ccd1c90142151c88446078bce14cc3038a80920717343a0890310e9265e1aa87411c4a25ba46fc3b70f4d0566007800d02b117461ea85d09093486c77945bf8516237a120c5bf1091000600082408823114c20846898f8a1a2240ac3d91029101e1e78406932718e486749918bba48321c9c38b072526260008c98930f00046484981873e4b6a4bfc78724cd25e63c19198862f0f5418b497586f24ba21c4c389247125ce1cf8eb28ba34b542e84625875e18924b7c39f260125b614e931c8c270f5c309496986963a8a0ebc63703ad0ba600082e892cf0ce469f4577878a49e21c9c3930aed1b6624c850f0db125861e792149277179c0efc3ab07a6077a39dc5330b3a1b4a0efc7c90e76077a356c7c70d59239e1da88e69147258449d43b5876a228a473c1c70392239c4ac49618516070c0e382b092b31e1c98842b187660ac249dc28b009225ec14f8293132625bc024897b12aa09b41df899f0c3a071431381c9037626342978ffd207a25d44c4876722ce249442b880d12f20f5419b88d1111a) (ReplayFast.packedGroup 6 0x145c0db894f12be25ac29183c11d7a18244a9450b9cbe2932143c2870a164734535450b81aa1874291850b0fa229d41e086788a17148c06a861d0bfe177c3058a750b662942143c517147645ac52040d58a2e0354143899914810a1e06a85170c26035428b8e05130a45a44e18741073a142c3128691050d189606a8517053a38144c2461385fe28ea285c0d50a2e0d6c1a7894f1ffa270a06ac0d50b120b1a06ac0d50a160b1a06ac2c701aa0d6c1a791690b5224e2285c61d0a160ffc20085a90c4a472c3e386b309e6196c22d829d112223cc37e86ff0d821a2c74d90288c031f1c46040d5873a0efc05f861d0a16178c300874101aa1dfc3a6861310e21fcc30a829d0d221be436087c307023c8a30ad16912ed184e1df80bf072206dc4bb8ffd125d035605f850b0a22242c3fa9217072203544b84601873a0ffc20087811202241c485891311261fd4847845b0dea0f82285c50b2342178c2fd85a90c4d16ee04891bc8b67163430945178c0218542d98517219a13cc1ff84031c0a44244ca8a6b23021a642e784b48b67185430085bb0b66429453845b38c0214441e085190b6628943048ebd149916ce28c85bb0c2a16ca2ddc6010b76189c28bc5170c2a41f22ddc6150c0216ec8688a708b7718041e091e1013e16ec53585170a2228a433ccebd14a218262c686088b7718542e7878507fe101420185dd0b76227425b84f320f918c62c6859712a5185631886150b5206dc4b5465b836e24ba318c2ff0b521804313c1b712bd188e3a0834f0b9e118230ac59b0b1216a40db86148c37177443346018c0206dc18085890b52166c30ac61312a5180630a86010c36188c312c1b712c9188e30d86150c020efc7fe89d5069e40e44cd8693053a47041c8461b9332186c34986228c3718541ff862511e2226c30d46258c3a150414e86239c0a2682310c68b0e7a237a30ec51104f5186e98f84b88c030ffc20186008c2b14441854601873a173c30046138782182620284010ea2459c2ec8e308c031a3c25a8fdc8b8311a445685628b7f246444e84bc844f0edc11345b38fa218022d8cfe51289160621a9157251915ee17c921c8a9f10042c884670a9d15ce29585a08ae31d94876454f880a100c2ed859110c622b4273451f81160672288c5a72691119e2339021124a4b82273c405080204e42b142a78cd20a9a26bc5e924d504260848ec689933e1c6cd82011e31131e048855088d3100c202886288cf16cc2d887510ac1112e37e88ef1b9d0f9e1a2834b06822a921f2c5330086117c2c3809700ee007a1dac07111d1045e08b8224875b483c70c439187364d1a1bfc5cd1e3644d21bbcd6704023bc20acc1591bdd077e83091cd014a460a008c01103bd0b96008893a800b004400242dd802215ca13fc0110c6109b600886e6847f004433c422780221ab2112c01105b902ce00880b28393004431241c78022186a097c011025d07160088612838700443044199802216020aac0110af5054e008897e825700442b840e580221442054c0110255028e00883768123004426b4049802202a201fc0110991009e008846680470044225401f8022009a00cc3d907ae07ba008c011003e05548b483708023024401f81c50386065c00f80110c3a185400c80230ce219d402487110e0e09b446892d50cb60ee41e882e502a625542df80a3053211cc24385831031024601f81c50386065c008861d0c2a189c3388707009209b496a83d50ed1012601f81c50386065c008861d0c2a19c4388801f038e0124051835906a60d7449b80911285012601f88a301ca088c02440a3807e16fc0e281c3032e187430a867508fe111400886710e0e1c743888e711e5a3c9c79782271e4902467f58048803f02441ac803f038a070c00f81970c3a185448685be812300fc0e281c3003e065c00886230c2a02440518049047e471c05c88e70e221ad2051c1990122070c00f81c924a1024601f81c50386007c0cb80110c46187430a8381070e231411283ad076225ec05186710cea022c46d809107cd08961c0803f070e23140ccc9bb007e07140e1801f032e187430a867501160d4c2df4091825a16ac04840e591aa03944d4401f9ffa007a072c28d1145007e0e28155003e004446a88a30536282414689a903320e4401f826d142617742e089bb039a187430a81c70c4e07241b4871707aa1eb4807828104fe24a438180c1103e264409a83370ece1e7449886b7141a049c2cf80e483330554008803f0e0e0da41ea92d482ab004401f861d00920e9c2638154803f004430a86271fca1d2c00f803f0c3a071c0e18a0d137606648a786b71d0207346ec897a8333007c7f28a0d0c2a189c3a586b7007e3d520aac011007e0f94462401f824e007a072c61d038a189c0e4854f0f4e14cc1c0837e8123147c2e192d6803f070c0e2803f003e0044862894b0e3a091c30e86150cea189c8e4874b08d216ac87488d30b7a17b42fd88dc803f007c0c9819907ba00441b480910fc61f6c2f181ab01ca17ea048c18d03260ce400880910f121f2c1eb892d073a26b48de84e681230f74008861d038a189c0e487dd035606b41c083370ece039481e401f83264722008c011007e187430a8932802300fc00f83b5009205544bd86210f0e187430a89150cea022c4a1835d044a0a3404880111351)) (q (ReplayFast.packedGroup 6 0x4aea153c2a709733f9453a42a79502049c92a86450f12179c8829071054e0672143c59512ca25ac2c5895305ca0a1a25bc12502322bf4112814b0102067225ac7ad0f5e1d34360858085f30854414424185f21eb207cc0f9048212d425b84b9037212f42918563125e189e1d9905a8ac712f48de8523129e17342ea8785080a100c88a91808a4746f42e685d50f0a101420181bb10ce24447f1839707660ea43cb897d0d3227ea25ec4bd024e0a1a25ec5cd0baa1e1420284032322219c48885232302158c54084bc8ac7152492a84bd9c0a24ba25cc1bb037228046038952896f12e412084b5097a189c2ea878507fe1014201901b013e06e48c8894f0b96158c43387d31132257c27c84b68ac7406c04f83ff080a100c8c1868b0ac5189e25c84b50372259225ec4b5037612f2312cde1178a181e2508090897b12e425a81b9128912e625c81272392457450744b9837612d612080f901aa292c25c895b097a119e50280d51fca297c8df8a350b0a478406a809f016a12d423344bd81aa090407c8a4b01aa181c25cc0d50972297c0db8a051c0a263c3c280d507fe101420185dd232228d42c2869910ce226425e8615813e407225cc0d50972184e0db8a048973406c04f91c901aa0ffc7029191014e263c51a85330b6602444e6839f0c16279c0a88615109e18943e9861314b2248c349889b097213dc21f8a210b3a15fa312d1c90216304439e8b368c2b054406a89251076184c8b68f8b0d1647644d8461381aa1f4c90e8dcf14b21d3436086c31362034421f887e8c171d4c304c57710ae184a303cc0712b5139e433898f1132139a25ac699131d090607c80d5048212d452f8a4b14ca03541728a05036e17c67f2895a8b7f130c96388de8a171d94285926c8b6704cc34384c28b631e1c3038127098512d607c8241096a15840dc8c0712c912d625a85b105ca301c0dc896a8b6306ec0dc85b08a1713742c344b581f209045298a51097e06ec50042418482294c2858a0101aa292c9599191149a28c434784f9096a38144c5450b81aa06ec5254241848211862e68783080a100c2eb81bb10ca246c0dc887508c245a44de4461a322148c8c0850a87cb1efc3e186db0fc5090606a8a650f120f9406a8241140a0efc2f380d522d238144e6898f0e82093c1a7896d08c21d3452c828f102a26c2120c78904820f969078584848303542f383d307521e24299916921863f8c8ae901d0b9227344ad810b012e1d041aa809120f60ae415d89e70eca49b40a8833707ca09022c7d181051e400225fc5e90021119e1ff84030b7e4c6a07cc46701f203546038fe52072478425f85851482172c52f458581aa17342e78a34897f027c06a83ff080a100c25f8a5f146a263c3c185db0d32158e4338899097912fe04f84050806174c2b087830376219c44c84be8ac306ec5074149828a052411244bf87fe100c4be84e713f5119e8df80f9897e03544ad80f90b9a25942b0840108ce158c4b5456181aa256c07c85cb129e17344b283b70d5e0ffc20091831822230435087451272008c233896b0ac21d5c49f82dd0cca3ecc2a18f988ac303544ad84050802303c459885d101a24fc3b182dd0cca3eea07cc0d512b6174c202840101f21d34607858512ca100c2028561115916162d9896b01aa256c2f48011050d15863c1886281f303544ad80f912ca16cc4b585610ac71f24143456181aa256c8f383d3050f06ec4a240f981f224fc3c180d512b6174c20284010ac205042b140f98f0603544ad85d3080a100c1438135037621944a2891b01f221d449c4561880a100c2c2428781aa256c2e98286897f06e425f44e78d3212f225fc0d5097e29940db85db0272139c50288ad22ba042c80e809f07520f4c06a9169139a3814791898f146a158452f87c916d6304481483f706721cf4345828b181115863c1860a89a702440d544bf8bb21e14200813908ce0a1a22ec2b52061116e0f2831281ab035428884bf13ea405c500845b128a163c22e8a1522d226644de8a0f09a60bfc50544d386aa1d041d089970f0225f448080bf12263f744fd445b81aa12fc22e8a150bc6405c500851113ea40e47fe85a91fca25f44de8c190bf6283c3e584f31416163422d896f1226223a25fc45d0ac214446039169097e1f543e78a7512d628ac4ec858d06aa1d042ed84e7265e1e0225fcff5049643948ae85450a8e45a41ff84010be212fc4ec8a750e8233cc7cb84d308bd12fe2f8915d0f12145c25f4561a2ba117480b8a530f12178c25f87cf10be306428bc4d508bd117680b851107fe15843048a1d180e45a44a98631138e0d5430a8a510e820ffc200807d08ba145c3c04615a03a1f5458b824b0eb63e8a304c51104f60f343044561a02e035450085d9080a100428889f50b1a1d442b090210c27249490e460b8b9e0a1a2e0c58d04f516ce3c284050802100c2ec87510d95116e1ff840108b5126e24d80228a47301c4a7451790d62422285ce050c2912d61ff84030b9e12d48c04287880a10042e040d58a2e0a1c06a8a470c3a0f04304901714610a1e143851100121bb406a83dd0bc20b1c39b84990fb6117c8e442878b66035428b828714e246e452342878c3a0a1c3c785170a220f042d4860920fa142c2918a3124aa2a048f086451001142e06a83dd0fb6142a2d9c61d01aa) (ReplayFast.packedGroup 6 0x1f848c18c110c7e1d723ccc1e51df51ce6349879880f706ec03d471787361e9237dca8d14fa0dfc53d458f873a163a25ac7f5242d06a61d980b5056606a407880cb019e04ba184c0f101ea0a1e067808c84db0e8c14888d8847f0124184407b8bd609b403d827f0372175c5638a93159e2b441e4823f0b12164c7028ac514fe145432684b4847f476c7028a7e80f709b40dc91c92036029c143807b0bae1e1c2f58ac715262b442e583c9047e17bc3f088c70a363fbc12542878b1214cc0488151050d092e3d786c10c4908fe8308a7f23920edc3c385e523063044345863f182e2b3428d824b0b1214cc3128745047d092e1258fbe80f7418480d83b70f0e17941eb876524da01ec112843f02a24472136c26d03722b1c5498ab50f1a2b3a136c1b90f0e1c5c5638a9315a2172c1db901b239241842eb809f14fe09b43e28acd0d260a4437d85ef0b12164c29985b30dfa2b148768739012a1edc1ca46fb9192232c44d87f309761bec2a084950d822b1428a928c84db41848c18c110c7e09b43aec6fd0d7109b675c875d04d91e6614886fa8f1b1e0c1e18e0522d229fc3b7caa5042a46041d190948e2f1c5c2e5876983722b1a38bc7a90bd61c5c3ee876f03722ad412285890b262b1429990ed07b60edc80d91c90b661bf439c83951c0a025238bc5e503722a4c55a82450b12164c562873b0a66145438b81e51e2109162ea82448d032d443478b5284c7098c788437786ee3ccc78081ff1ae50dde1bb82090d011d9e2f38db113491d7e36980068e2f34ec8a546fd8f1a4b4a342c4350bca045481286848dcf07fc78c46d58e561ca41938637086a10f433a4679828e19e2369cee31e891ab61e7856085d30e9c356825484a70ba412946cf8f0e3782365c765080d0fee3c483fa8d6f179c93646b38922122c31d90968d6305cc8514549a08215243d346af829e23f2084c1091e951ab61c583f68be314242f8922c8d47183440346a19e8a3f04344c6f11f851a1e2e685cb15c907b669d910d21e607b48d992728d0b1a14375468183fa355a2e2c2590c86094a166c5c5059a0e522e3c5c7251a0022136c0f904da008c36a86bc8cf31694369466591ea1e62318c5330afa01d483144dd89ba15b2316c03f0b7d142e0a885e70a150f9e31683e70c61196e0a8814f003d18c61ad834f154518b61f38ab506aa2e0230fc0491fcd186e54090ff24a9184e16283368be31ac43518022829709dc2c341478296051a2d8c349191514760f2830c84af43cc8d98474828f051c00f423d86a6389210dc25304ae18dc10d416f911a39ba080c2eb02de237c308861e803b0074080823c83c3478c0f088de886f10dc99241d386b60d3c55541d183a2074c28e45859dbe24922c0c6111d7d15ee1df86228ae3434c46741338e9a04ca28ec51d0a9d158e3478691167115863c5905281ab0354454454f81aa22f2291c0d51175147606a87ea89cf23ac14144c1a2ba130400485e10932117c16344c18bc2147225bc9130f0626048474467a2d22aaa165c2bb191508ae0858b3680034034129822b0596000221dc07d1add10163a088ec88070f4c31644018f9e40d21c9c7d7006d09fe1eb8765026508fe11f827f0af90a261c9828887ff027c345880a87cb143c8954241842a0734956892284731f14996925e82a70f5c3af87c2820b1e243e0838102a61724340902881f31b3c34440d58482035407c8105149616444ad8c0708cd04ce2f483e4820b035412083ff14ca1e2407c85890a66179c2e48105024e49545408645080a04cc867857d047213041c084dd0f8508e60829255150219142028133219e14cc07c858921d904ce7f28105848203541ff8a650a6603e42c4895b0b2e28842b880d5048203e44ad859714420ffc53285e70f1214cc2e4858913ce0f1409b834b08020ea417283d314be1e0c8ae810b0266273415d874107420b8c42588530d921a74109874d072a08e42be843b0209100612080d50c26256a1ffc24101aa1774200895b08060ffc52f4403848203542f884018482035430980d50482057c1d484010806297a200c0d504820ea407c85971442164452584b7080223044e6901b21860894305843b0106279c0a88522896f090406a84b709ce292a25bc0d5048212dc52f87850a9e17c2273c0d5048212dc52f85b3139a14cc1db878701f2162455390c31fc6256c2cb8a2109ce249442b8de10bca10d425090ed20e2007c3a681510aee279a273c24101aa03e425b8a5f076e3f8c4ad8597144214cc2c4857a896f03543d4878f0fba301c1d4840381aa090407c895b080245a40d781ad139a158425b85850806427a25bc0d5048203e44ad8597144216444098a4a880b03e42c484b68807101420187850c350ffe8f0809f0f06035412083ff080a100c05b80b5146a16142734561834e0014095807100ca148e0b681811a6512f6284922c89731974234c2a70ce111863d9823e854f18e431b88de850f10fc2bf424188c203e4120859512ca301c2b042419fca03e423082a7050e03e42c98595129214cc2ea87850b120f3495f894f0b9611a44918240854f12e42ca858b1fca254a143c287054e3f9425cc58b14a10a9e1438589097a2a0421082a70296051c00f84b90a661e242f385c9012e478225ec2870b262a0492a8645024e28a451584c30b62))) (q (q (ReplayFast.packedGroup 6 0x17161d98217016a17121c6c2ad01a20e32261d30709851a960988155823e0552000c3d50766085c05a82a50002004a325c3d5055a0cc435281e90121039604887470e8a03340f480e50661191e37485ec8c6b004415680d10dbe146c07980f10bda2f14030462d86a2436a2d9c2a907a2457c2d9836c8be31fcc15042538552085c12982b08bdb03443d2459d87524074861822484a702d412943fd85520f448af83fba2d20db21e3c3a9203a430c11281e9019a1b7c198438d8a3642f2171c69305430a6c37f426d909a20e414d89812139098e06886df0a361b5204dc4f923b501ee1e8821723b9004603d809b05ca4acc00881b9152e2b8c5728e05071a2a0a0a1c919107a0a82008c09b00f600440dc814305ca2a7a0a1d2b3153a13e429991691c0a40741fd8a8f14f2027c24a82628023026c2f3807b002245a403d809b0372050c1e492b304da2bdc5608ab10682381435d8a8b0d26095c1b687988573150413d426d8b9609b43478e05057229ec80e83a3006a027c8ca42b98d1e13e42e583c710e909b63c18abf155e0e8415d834110ea1d0483d891102161b2431a8215016a2a220a1d2b307a61e243b286b702861b041368af7156213e47028a8b0d261ce41cf88f110720a8630a918884db1b042e582a109f21a3c1368e0505c629ea150c78307920ea455783a110ea24447028a89042a1b2415c8395054240721e3c9190fe60a5437f42e387420a547f842638e82295a0a5c4f9087e20fc8c440db8786052a04dc0db04c6026c0dc8a9684c7036c0dc8ae6829707945ae409b80f606e406d83cb0baa1e140a59061150608541318ae307fa248c54182150f0e0ea41e587850b66026c554839f078e4c545df8ab884c7418454191c902160ea415a87d3242a0fe43d183cf06724ac439e8ab915520aec1cf8d26829706e406d807b15ca3814541915d021645a4554812ba3621d048ef891681b70b8c06d81b91541036e0a582e30b3a13e40dc85ed0f0e2a9c8e4901b20c229e434980db0be204ac28a826281b71794053809f079a17542e585ef087e2324494889b0496373c25d80db0d8212544f992c5003d17b617181b90296167427c85d5153e1a3c7028a790d76476c2f587d90be214547e445b7913612ec24a86ce8b3b06e454e42e3829606e41718af909f2172c2db87872036418404f8a8d0d261674478889b097612546f0459d85221a4c2ce45b7829606e41718af900f62bec7028a8d071b0854148838d00690b8e2ea814b0b9616dc8e4901b014e0b8c27c83fd1252227c2f685ee85c716dc80d80a7239201ec3c381b90296172c2f682e30c5917b62c4859304f6024428a80cf0bd918b68308a89203647243c383cb0baa17bc12288c7157e3fbc125851501ce37c40228aaf0cee07341468e7a8b6f06e42db84f907fa1b0c49387f30e723814545868f0ded16de1e585d50372052c2db84f309ea09ec702869b122220747f787af0f5a1b043a685c7022916de0a581b915ee175470286bb15121a648ed85eb0fb23f242c991ea8b3b1ce42a086c104f604ae28a812a887f172c44f88950b6d0e3648c883d0c2a233a171c4f309ea09ec09582638b3a378427085ec829701ec0a582630fa6304498291c90e7a042c0dc8aa114f20ad422e83f9079e0ce49588a91151e0e7c15d82e3226e212a131c14b00f606e454f8aa1056a381453c869907464604488891712323fbc427883d226a2a441e78df122be2a3c19c81cd0e820b84173837d04b3042c12ac237013e18d20a5c1c7029508ee15a87d30756191c3558259102209520a5c1b90476052c702807b08ba0ee41318a8d15f62b0c10a83a30f061bec8c0426380f6052c702823b037211741dc838d056a098c488864b230210fa131c51b0baa20747f78dcf243a1b04131874d022a18b211dc14b00f60f3c22e414b8372381403d823b02962a3457d8ac3042a46041d1878307921bee48e8869057645a4559414b8296192e5458ac1226a248c3b7857fa2d22ac20a5c51b087e46044888fef1002373a08ac5e5251a052c08a443fa2d21bea11dc51b056a37c41d492450a664074861915d0dfa025411286ad02a22f1421f857f04761c1c0cc85470a8a192a400c6c10c4b171c312915c8297170c060932902951e3634c8c3c85630ea405a82b1210618d23b7c3cb0f0a4cda3b4c45d056a0f3c9a1409b8d9e1bf404d46cb839a08ba2a7c88b0a9d050e1e981428d372a248c08af68d131a3c3498a8a82871b2c1af81430dc6493a131c6c10a361cac5e28f4920ba098a2f8c5950b262a522a4c39b073a2cf20e3c51b038d14d60258548831b12642f84159831a0562285c6f50d1107862e1850a808b01140f042a38f1614d2129ce8b042e0f4415183a704a51a161a789788cc72b4c27d8ae280f706ec03d45ed822a1a14331869a8137026c110407b8ed201ec2f6862d89ea09ea2f6c1b900f617b431684f30bd62a4c5638acf0f6e0f243b787dd0f1a1cec2ce8ab502a2053c68c8de1044a1284269476f959e1e0c13f86db156a04545e28e05019629fc0e4876e8fd7460453f462d80f613cc3f581c7876e1bf40e3812b876e2f14095862c8fd701ec0dc87b7958e13e456646d78d1e4c6a2dfc0910b7d071e36b81c7007e1c0c46f462d8dfa1e1c1938625087a18b23d2c51502291e761478a888ebb) (ReplayFast.packedGroup 6 0x2b0434483bd07360d141f0814390de0ebc41c918f035d048609a83e706d6266457b86bb02421a247c6413d95f22b445468afb052e1a4c1cd901b013e462441c88f10a82187209ac13513322bdc56786bb0d120a5c7ae916902432b3c57b829702422ac209ad16907ae04d41138ab0826b0a2c7f681218bc61f1c57b8acf0d12055c1a7909110e201ee3f9854112ba09ea03bc0770286071c11d846d15ea2b842e7814f00f62af41a485cf2226248c4898875155a249c422892510ae1d4c1e685dd0f06255c12f81e508b616c43cc81350366050409e837d06ea0b0413787970d821b1c36286950a46048428d81ed05862f144318049094e12ac6df407b80f62a6a0a7c46d15ea0e9c15a83cf1be20fc4556833907421d0443a87231222245c574881d1fde1fc490e8dcf0e9a1b0428d85e5178a1e042c49063026a053c4c880c1047d08ee570807702860ad454383a30d3209b455687410476400c48b8919109e20f41a981cd166e45d412c426d874a37c433d8769157908ee3a09003122e213c1d1823b06fa0d4c8c3423ba006246441e83a30d3211820e3c07702860ad457987d3242a0fe41c5823b15e601dc0a18a870eba01dc0a182b508062bd490a83cf157a1d4c1558a9b0fa60fe419c83b90ede0aec42a8311038e490203bce0500ed092e00b8e4080ef2a1c565829900ee2bcc5708a870d322b2c1df8735264501de830824b02860ab436f851b01a20cc419380f100ee089408f91c884972a1c0a180a315ea146c54d8acb051e0ef41cd92a909261c5c574886d1fde1e1c8e485dd0495050e70280018002050c337838915ea2bc457087d901a20aa41e8915f067219bc1d48a870d26406c04f83fd05360f342ee878507a2247c36082850506084c0f1826d157a1d4c7ef921c84db37c41368aac87fb0344543869309e613dc0798ad7010604749228aad06da0a6c0e68c0d03d6453c73e43898286000415483d122be03ec068875506460ff20a1ca8715e22a6c57086930002050c57a86c307122bcc331c5cf0e010e262ee901b013e2bc4570869307ea0e7c991414395362a1c25f8af307462bc434981431fb900063318389054a0ecc05a9061201a1aac30b867f01a2000438344b5896a24aa331ca9b071241845658af3073a2bc414b8ae10cc624743fa92a921210e265658af115c22a1c1c48af507821f843f78663123a1fd495483908fdf2bc45708a870d260a7480d91c91822027c085873d14464c8a1c4c80715e22a1c570869315e22b2c1df83d90f120a7481a80fb01a21ba43f1874d076e406c04f87ef157a4a941c8886d10de214c41c8389248e4b3a3f7cacb053a4aa41c8886f107206c49678aad04261fba403cae115362b2c543839b15e21a4c4038af50bba4cec1fa931f15e5201e5788acb15360ef4543839b053a1a4c40383b72036027c0539189107221bc47883910a820ce4926834f15ae0f5c556811d0fde41fc1108515093d201e5788acb077a2bcc4b6932290031d4454247b78ea22bb208ec3af1006047411281ae8f5b3af456f47a59d7a2bb23cccabd15d2490497e4769a64e2bd23aed2a115591ce6152900c825f13b419384a1087204ba37dc0cd0dd214548cf46b38d664a32365d16914f519a68b4896f1551198e5788af30d522b2a323cfdb01b518d63ab89028c631d344ba45f18d8645c22dbc7d30ed10c5e15d83168b670a3495e451d907a08da11cc1cd24b1028e1db87c50db608e428d90291d721ccc051865d0cd21cac19384c381b2406a18bc3c3062d02ee05a83b3056602ea1a3c3990532073496e837d05bd0c5e1a3851c85c70f3c18b8028843f17c44654219873e0a6c1a881cd036208c404f837d098506c614d831481df023c07940bb817606c408f80ef0122086489040ef819e020c0774155819e0552008c21f002206e40dd8ac681cb472480d80a701c9004610f81b9002218d41548ae304a62a0c2d98ae7080618c457280350d220b8a2d9c5eb002218d412981b9043e0f4415490310f521f6480d809f0c8e248c41c878715060f44154915f07522b8c8b4859d0b662aa40668317073e084c2db46478bd600441e882a9206218d43d487d9154e087c0dc83a91b9e44d436086fd157118c610f80110c8e198a2dbc29b0d9511860e68230887f1a4c5fe440b86aa0e7c20542e5a30224743fa91c285c717c448c421f8c6a06ec0dc8011043e179c2db82e50f6e41841db91c92036029c17185890b2602445ca863108c217b2171cacd14fe1a4c04f843f11f20b8a2dbc011043e18d42f59219043e00445b783fc843f18d437d821f20c217ac3ae421f8df618d40dc85cb20c2406c04f821f151a2be427c86930b6e2be48308a8d11e20a8210fc011055218d40dc80d1043e13cc27a84f901e62b64041859c843f18d400885b300220aa483080d12036027c55383ab16121e1c18b81eb043e00fc46f868b0d721ce42c4853315a91ce621f89291b9e1b0437ed0c30ba109b6150826d11e11bee31a81b90bd61bec3ef86fc8e0f0a0c93d80ea8dfb06ec5678acd0d1e1edc2eb8e0514fe1aec8ed8fc90b2614545ca46fb80220f4431a85eb05521b3a37bc29b039a39f20aac08301e5039604880e5019a304446f87030c9504c609881550c950b8e56682e314fd1b3e3ec903084c70ab413146ab876602d4152900d0d6a)) (q (ReplayFast.packedGroup 6 0x17a43f181b1134a0da478e8f19059e18dc8bb802e85570f5c5fb912916ca0a545fc868f0fc6495c36086f911e2244c981921b171906c65dc834916ca0794161860d03de0aac77c92310cee18ec0d841d5847e01dc83082c0805f0d245fb82950cee07540178bee85872ee41a48b6503ca0b0c15581ed23da2fbc3ab8f8485570d2477f8ef90eae0aac33b42c3a36645dc77c42c197f63f9435d9219164a2d945fb82910d261f8c15b8f5c855707545f7426f8b56069211fce05038e01dc91d823f187630e41ce85cf1fba24743fa8b4d053a0e741df8e2b00b20ce41a18bad04b22f4a11fc1c7243208fa0a7c3bf186e173c1cd931b123a1fd40a7423f847e2d245bd81c7186e48ec03b824f842a0a3c1de85cf0f060e6c2c7931b1382244448c86c9107a0b448e7824f175109b60738006847f071c90c823e84bf020400f4259858a233211fc1c724761aec11f424f813e2bf211fc7e3041f0adc14f8f5c83ab145404585a5086a455c359402f83ca05043ab845b10b2216c4298833103e23fc105820f13661dfc3bd802f018a163431981d5104201fa0aac51502a908ce1a7839083970d3c90b41c79fca01da0d8c5a50a2a022c934412f8e820e843914077808a04bc7dc8076827b1f542ff412f825e405c03b412f9c0a04f40228077182a04bc5718adf15062b949708923122619a2097c077008a04f460a86bb0a32178480e915d20fa027c2c481b10a2209ec00491690a7a172424a81c715d604bc54441c78b9e1a2427b84bb113a24640e341b187521ea43db8af7151648743448923124a002c41c87f10ed60a6c0d882330ef21dfc55881cb0e7a0ce4713413d9c0a01dc0228b3315ce2be45468693203a027c5998c1515f6460448c883d22d206c4559412f879a08ea022c12f00ee04f4022423b8c9a459a09ec52f1d7a0bfc56883cd158e45ac5678ac91c0a29fc1d191671246244c09e41c9a4ea12a488a41c78b9e460443a8a7a825f011403b812f0a5e0efc17f8ae722d645a475e8ae515522b7c8b38741069e1d4449287f10efa1624868412f9c0a01140978076829f0a641ac83e0827b173c8c087950e821b2a09ad295230104be17f812f027a14bc868814f055a1b7c0688134829f29e4550918112223fbc9708ebd153104f68b5852f153e0ab436f80d121a204d614180f3064e19b423880691d7a110a097c13521a216248b485cf05fe04bc297813d14f6093c75e8800827b230c2c7413585fe04bc8b5852f151615fc147839b069e124c3d2412fa2d62a3457d83590b1d0116702804482430f8c1784045808a04845718ac715061a4414e83bf0e6a45a45544121808a01dc09a812115122a7456683bf073a1e3c8c0891d0fea2b3428c8fed01a20c041ac87db07c203ec374828b064e2394079412180ee01140978135152629fc3c78689230224643f985e10a323fb406883010fb603ec374832711ca03cc1458120825f01143c78077025e1ea420c412f8b9e1e3c3448135025e2a3453c830101f616243a6824f0d9504be28c85e10b9e1b5c14e812e826b1e3c3c18143026a0f2c09e8acd15121a6c1ce8699042a27042c7891112321b24168883d155e2d7c8e7413d8b9e1e3c34486c3027a1c0453f413d8d861e3c34485cf073a1a0a09ac1430b9e04d45668a89077e1a64202931b155e24641d7883d249206ba09ac78f0d1204d453f8ad10bc6460403dc07b123104d63c786890bc214642e786d7025f24643f981218a82071a022c077008a2b94571899915ce2b1c541829d0736146409084930f5904861ac8ac6808b01dc09087a9083201dc090804523920edc28c83010fda14d409e8acd151245a414c91c90216406c04f8acd15120e6c55788c31446124c39e84f115d5011603b812f00ee0c0428c8a7f203645a455280450b4e09ec27b933c825f048409791c9060245a453d88c3026a04f6345854711bd04d61cc8519053e0f041f0849310e204f4542412f82420c041ac8693053a0e6c1e083e110e21fcc2a085a704f50486090812f15ee2b3c57d8a9f15160a741cd83bf060203ec2c4874d06b242bc3bf412f829e04bc4cc8ad0825f04bc09a414f93322be209ac999151904be1df91c90bc214648e58aa101a2042c1cd8693053a0d641f0886f10e220e442687f3068e1be42a08ab30d8204bc13d412182422b8c5638a8315ca0e6c80d91c9013e266457385dd07ea1a2c60188de8243048409a8af7159e2a2c344839b0bba0c6c1fa8b5f1561050e0a1879d1599050e14b829114fd04d60a1851904761a2c0a78acd15120a3c80d91c9014e237c09a81c905e60bd4067815501e619dc0348196829f1a4c8b4814e847714640a1823f159a2a24147823b026908fe6eb89270fe608fc53f8297029e150413d8155023908fe36182910df1050e8b481428477146411d8acd2036047404f91cf106e3fbc9428dcf15d61b045e2423b8a3217842ee8c1709ee071e35f827a82870a2c09ac3010bba406c04f814f026a166c0a1414f951229fc53d8dd707320d3c25a4135842a04d41ba823507ea20e45668aaf10de0d3c38b41438d262b345578aeb07364bea09ec7f30b420ae209ac3cb0f0a0854634839b073e2a92090c13d026a04844cc8af7159e1aec5458ac10d120a5c1de839b068a3cb41f0814306d5048614581350242180457b8acf1516) (ReplayFast.packedGroup 6 0x1ce1db8f23008a4724072836b254a06440d981c5036e2ee409b81cd1c3a40ec07f929300e605f20e2c1b7171906ce80d80a7239203941b58191076e00043c382ad0c92038c17581b307b60e5411082430c2e460c0f7871f1a7d06ce051800081cb000407282b512c103960d980e5000106ce0d98b25171a07345b2828d159608541cf800103220dc494b86492392406c39e810b013e45ea0d9c3b71e4603860db8044800345a40008ba9038a30e45a4932101c22f3c15d875306a60e7c90e8923109a08a416f40e180022ea41a9932103c22fdc0ef81c507562d241b1890516122dec10a9193187217745bd828b02be06cc6ee882901ba038406c8d39000e36ac1f48e890ffe34fc302865f1d0e19c425784df0c6e133c60f41b396f630e40d98e1d029a30ac3a88e95105607d474982671cb9077e0008b491752071461c81e117ee0eac578835503be2f3c1b6875305762c245bd8c8b0ede21520efc00126422ea40e281e117ee2d240ef83ab05520e7c61c878701a2472480d8aa705c6042c04f82130dfa1b046e789231072213411b8621166d077e0008ba915e20d540ef800103c22fdc5788b4916f60854146932117520e7c80d809f045e167441d815510620c1c13d41df800207845fb8af117520d54135800116922dec146932103c200045fb83ef038a30e45bd83cb169208541e78ba9073e406c0c884c3013e039c6ee822f0366167441b8e1d00ea202417941c5800207845fb87c9118200040f085f517ed061e32e914e8277022c13740019fca000201fc295089500068b48000803b0d7c16291550ce247b432e8406800300748c8801d000200fc154840302762c3c5a681870c162c6a0c3c13b003a00fc15480010756100c5a68b0906720f344d18b412036029c0c88aa723922cec3c380d103d611a404890c31bc207a40aa85d109aa0c2c3af413b803a00fc1d58b0906da00fc09d86c1003a0eac1548aa70df904ee0c8801d0552100c06881eb08d204ec0c38c0d1731061e349829b0af105460aa859c827730345d6403f807e00040c38b3b169a406c053813b161e0d4458182950d860f248e480911346112c5a084f702a21cec5984187800200fc8e4901b030e042c04f80a70122033c36081c5079a1b0c5ab8b7306aa1a4c14d8315134620e45bb88f1178a13cc15041c596fe2eb4611829103be1a4c47886ff0a8213cc8cf8c12830f472480d810b013e061c6e78923124e1fcc4268839041e07145ab420f8522077c5cc86930df1077e4268839038b0e7c1aa820e830f2dfc5d68c23052208541cf8693046a20e447886f882772c3c5818b4d1636466c3a9892510ae15da080c0cf0b3900fe2fa801d803a057c8e68012803b07841db8f23003a00fc09d82d1014a2ee45fd83b7254a1f843a987a32562040209dcacb17722e3419f8bfb076e1f841b587530f46077c080d2f91f1d00fe01f801d07aa406c05383b71e4647243f08dd30f46077c35280910e8e1d140f48288807f078400e8bfb0bba2c941db8f2317ce2d9401f92df171900fe5fd86932036027c1cf83f4803b45a400e81e115960edc791813b254a0f645dc91c9164a1e1c1738101072a084c01f8bef01f61ba43a685ed0aee2f744298597228d00fe1e285db007d04ee0f0801d164a0edc7918be70d26406c8e48b65052245a45dc809f02162c948d282e6807f0e7c15d813a803b45a40f0801d164a064456582e706aa03ec25c83712655007601f8bef22d22b2c2c885db02720edc5928f2317ce2d941e4829107ae1a4c80d80a7013e47240858aa70f0e0b9c1cf8355231220dc41d8839103a206c47881b5030e1504060807917ba145424f8221003a158400f81c508720a9c20f848c82771d5c09d859112d2215442d87e9116216e42b2433186ba268a18dc5210b56489a17acf2b1bbe39c2179c7851fde210c36486310f550bc61f7826a849f093c28042e7897e2e32168c3b110690b0e75d91a3099d0b0696e83ff045d0aae1f0909107822dfa128c0cb019e007c05984250995085e2f480d1042d0866222807e841f08640e6820e849f179405b84990a1e11f20f0c1b7049d00fe35b86e30dc21e1c6f0803f094207842df424f876e0f747918012842f1ba41f2420f8c420b9a0e3c847066d06461db9192829f181c22f40d38116494a013c0f9004e0942017c00709623a42009c0770026071c81c8be7077e2cec5f38c1f184225b47fe8b98802700bc0e380d317f22fdc03b814f1fba24447f7868f0b9e1774341933b0d822d94068819100260f54107419181a600bc5fb81c717f201dc3d487df0d761a3c0a78fdd0bba4cec4888fef16ca03446ff81b31cae0644107d113177106460a491e0829f0e841d18b8d24362c92069c02f038e01dc10780d3024648ec0a78b4881a7034c091c217054a2122069c7a90fbe1aec91d829f078206441ce85cf0dae38ac4888fef243a1d347fe833925e64cd40688dff0366395c0a4814501a6007c09181aa83232d2c0688dff0366395c0c88ffd175506461e0834d00b23e34436886f03223fbc41c884d1f9e48743b8909c841f00bc0e38077041e2dec7028c372476093c5a4420f9c0a1ea43ef86bb2476083a11fc3c110e5075615d833b217d00be11f8bf703aa2fe434780770582088c5fd9129055600ba0d8c4e501d900be5b28bb903ca)))) (q (q (q (ReplayFast.packedGroup 6 0xab4006852706d2037c06e85fc808b4984022406f855a06dc8df8a9a808b00ac1a682b3001a00bc0e68015836e0052017c00d0a4e0acc0be83691d2d00ae1a680010566055c156800d05161a2c38287190d4e1a7c16e923307c221bc41c802b169608e45be402b85160ab400686a70e321c1434f82dd246600663458734802b46fc5434013896e21ba006c015001a000400c8013055e0aa45a58b0f16762c0c5a491971699004e00a8013001a00041688013013a00043ef81af1f1a06bc009815f00021a8c0224019802a0034145800104461aec91d8019055200ac0178bab17322d5c5d48bad0be24602017c001044648ec35d81cd0fb23b62015cdaf1baa09ac6ef83ef04dd0066000822324761aec00987df013a006476c81cd17562e645c68bad02b6173c8be40199bbe3f5a00ac2b30032377c38587150e3e1c8400a82ad056a0a2c000802b013a025403b81f9005e038c70c808120ba4d447888f071b8612b41168b3a805f168c40792b88057083c74b81a7039a0efc0154019856a0acc0178019161e0d345924019856a00bc000828b05660ab40068019050500be03f80e901c60acc6d78015055a0ad41458001041e069c0378e971b561c6401780e080ff0ab415a82b3001a000403f828b012a081c3ee8d9a812b06c41a68bab161e2e641148b5680ff0054145800d05660ab400082b5041e069c0378e8f1baa1f74264406f877e00040e6802a803307341cf834d17ce2d945fd8bf9079208543c28699235608c4169883d0221005619c82ad056a0acc1458001041e069c1df802b05160acc15a82ad002a000419c820f034e0efc0ab83e110e220cc03c81cd0421005619c82ad056a0acc376828b00020054390871f0e2a1c2c6ef820f034e0efc0ab83e110de21c441c883306d20c0c1b8815f005607340038d450416078c00c844f08aa3adc8b18ea880572d2c3118b3a8033073476c8d451db639bc04a80550ca6228445388250ffa079c03f802b0b65005615682b505660034145801900de00540738242802b000419c820f034e0efc0ab83e110de20e44368fef0ffe1f741b8872502e64a2413d8d970b3e03b404f82eb002a2d348b38b40802b036400a41a7964a07340d8406f80320ad4159800d034e3aec86e851b00dd06c6592822f17cd01be00087dd04b61c94037827a834f000415a800d0fba077204ac001039a001c28384b101b101be0d8848c80330ab415980010e0a1c6c84480190ffe07c4037832680330acc8d1871903b900568ec831516ad00360008019055e0aa415a86bb247602540068daf01c603a40d380151c32076c0f7932103f2370478281d91e1907be91d86bb1b6e001c75084af167630845cc9077183d076e91d86bb1d2237247bd8f6d264207662578b3b184241dc5cc41a7a2760a2200acf831d9a07e478b400d80320abc0068ddf012a000415a86bb24760aa43c487a91046417433087ff03de493c00a830304d60fb433b913d088a183c31c863b0442093400581a703b2081c6cf8d8511ae34d20eccf891eea235c72341a79d2235047588e291d4205fc026400d812a000400c82b5055e48ec35d82a9034e076c0ec860d001a07c4137cf831e2e08046cc41a79d9a3e0c1038d98812b006415a82f08033006404a801302be4bd400087e306e20b447c680b50d75025600c80e301ce0acc15690dd012a037c38f870b0512168a06fcd3f0db60a2204ac36907ae09bc04a40d9873e0b9a04ac01905660ab414580e301ce036406f8001013e0ce414182eb06d20f5c1b890dd0f12127c26b809505c61d34192831f072e069c0ce858905ce2d2c59285cf0e8249ba173c1cd0d322fe41738b7c85d72cec5f3854916e60734173c717238a16ca171cecd039a2d2c59d8b250b9e0e841df8e2a81cb0374074808e80330394009815f0032000404e87e306e23e34168c2df05a21a3c0db8be685bf06dc5fb404b8096109a168c1b717f10a9e6cc81811f95039628d8243055a0acc00c800105060394139cdeb03550396145800101c209cc07240e197ce478407042898ffe1ac41934283971a0d64107427386a607340178daa84df1c7c92f4243a3c20dc2117cb6517f208a610a89c0841f2eac5878b9916ae163c5c640e5969615ec59240198032039415981af835e004a0e2c0870106007a0d7c15f06e1039600080190d76037e1b483d7104d006600080190566004c351815f008902761a88357171901163f192f522b63e1a00cc0010d76422400c80450e0a0ab438a87190e36468c04e81f100de01a4076409d9a7e07140d783812662037c0e680e48033027400086bb23461c6438a871b055a1c14844820f003234fc04580850102410411486bd0b3e08bc2a9422981ba2542107c7c10f7a16f4107808b010a41041178550841f468c107409d80021aec8d18715211208a41c580191a7e020406e81950152027425185c321e908a635d91a30e321c5438d82ad0e0a1f043de85bd045208be31f90ce8453083c04581951bf9083e076928b1a7d07d6139832c83d307a414f829316f507a65b2829517ed00068308000804f009c335828283c314b407941df85ee066a000d169000106ce15686df0041036e7fb80da80033f94000417d9d764d0208dc2c902360c6206fcdaf01bd01ce77891b31ec9000600085b700e62a1c072c1b71649) (ReplayFast.packedGroup 6 0x640dc81bb15a22a4c0618acf20c2071406e40c3803206e48b48aa515260f343c28ac70b9606c44a085d70742381453f8243042a1a6448889190d0620747f786c9107a1b1c362921d057e0af406181b50ab604fc2ae91db10ce072424b81d1046d030e10a80c3018a09940e889c0838b00648e4901b014e0edc0dd81b9158e172c0d8814309ea2e548618091038a055413790bb0c9109b680d819104d9067e931890282fb019c07940a9833e068c04080a8801f05f400782b0848b13d42e5859304890ac629c8678803340e400c425f8bae162c12f880c84b71d6412d41b1802206c200ec3a5003902ee28a80ba855f0abc15842eb8e820de2141c3990505077e00881de83b70f0c0ed41cb8732072a128d21b04a10b9e1d48b08834f033c0d342a5854a1712171c68700ed054e0a98b56820b04143dd42e189f2009216fc4f902850b761a9890285a3172c2c5821e8033301c00c42ab839a0d4c74641e7839a469c76a410d821a2c220a1c5d70b16050a0abc1e7034904361c2810c82771454003410d81a23a9a06fc2a9228900660dd801901be162c2c98b23035e2c7a06fc1bb22d200645838fe5165246c448d889f0bae46fc59085cb0bde13d409d827a803346fc155810d003206ec8b4813b0bae09ec06f8fd0821b00640dd91bf22d2043413d8157035e2f920abc08b22d246fc0dd8b8902522ed409381ab0b5605240ce410d971246c448d889f12223fbc2eb85cd0b26055c2f78be909e60b445f282dd024e043216ec5e5236224441d1878f0f0617ac13f8bb5078a0d0415d89030d921d3410a881516c104365f683cd222604345da86c10d5e2f14169c22503550b462e68b892362164c48b87f10e8204a40978bb517da0f5c26b874d0ef1006600c81af003246fc09381ab015e186a00cd169003204ee0458127035616ac09d819d02920da2137c52d02aa10e4262848c803345a48df81bb05a2172c2eb827b01be13d42f788c711923fbc429883904de3f945c88bf325c220341cf8c01177a0f5c09381ab013e43740e685b3000e2d9c07386dd003109be0dd85d7237e0b442e580df09ea17bc46587f3118e3fbc2f58fe517e60b0c5fe92e10a823004148826e85a33f945f542c38d3210fa160c22523c10aae093859f150206ac02380a70c36051c28f4289869a0d1a141c3bb268909f63488c2884df48645b3426986a60b82107c50f041d05162d581a280ff050403f411b828a046a0d7c59f035d09861a6864081db0a3410a85b30462027c25880ed1b5e001a013c575070a009a0f0c08b03c101fe1e182bb0ba60d042c5875700fe0c442dc827c84bf3f5442d41298b1604a211fc28f067608fa094c3410c69022609480890349096e2c28ea484b32bdc545821f15c9082e29b820a843f1a4c27c821f0bdd09563408b3e84a30d8412c40278dba1f14013933e849f011c87f424d89f22be2121c7eb158d08e636f838c843b0f341e28ac281930874064849c8243048494f422f889e3ec2116cd9b0dce3d5a110c4870ced084656e8f108353146c0d4420f89320942105c7890bd213ba06ecac701ba2b420cdc119024a2bf405380af044a051c040819a83df021412f41e7800a068a01ac215052215c401a41df83722b7a0edc215051a09a20ccc50d033105f62d2817c8333076c0b1878b0b8e1a9c0cc417d8a1e05f20edc3af049d076636182f8836306e456441af8a66179421a85150116122c21086790942032c274417d886a022c409848b019e032c0be41a78bca143c8c5415382a645a40dd8c0716a9065e0a481de82fb107400f41578b9a00d427d8fd882a745a40dc8a8e82870bb4970411183722aba074c499097903860cb8daf1a9d037e2c58bda81ab0a4406a40dd94fe0f2c566814301a903667028a7a81ab17543618693156d02762ca858b153102561cf810b05aa095203fc2bb07864c54130406f8a4e011605b80f0805f1d043be88ff120222ac48988fa80570ea49224019a3c23f8c0578149070a046c2a640158fb209aa006c0152322003200ac015017e003200ac015171a2c9400c800117ee41dc5fc4015805e0d3c00680bf05160e640008015077e0f844368fef003200345a580b7008a2df40e6802b0fbe30ec6e786c10a1e12640689081064e0b0c3028ed48057000400a800d00320efc145839907c221b47f7802b008b02dc0008c371bae30ec28781630bd24204863912b019e032c2dd402b842e2df200ac00d017e0d641df800d002a0034145839907c221bc4268839003200ac34880b70356042c1a3402b85be46fc5784019808a00ac156800d0a4e0acc252800100322c945018b6517f62fe40e68163042a0e7c376828b0d161c1438c91a304623b6c41e86c50d8e2464037401980020acc0ab802b055a0034145834d055621bc41c801916962df40e682150581006614583bf001a00640b1406f8d16468c3c980070e7e1d0c28188a501a900ae0158045971a00be00681b7237e2ab2015c2ad001a149c159800100562c945b28bf9039a08543c183c9008a05f4017871f06a63a3c8df8370805f4984979802e808b0e7c145868b0e0a1c64353869f23560b74975402b801a149c159802b02fa0114386807f002a0f5c006852705660d340008157039a01bc38b886f107216cc04f91190f86054c3b184d1099a108c24d407f8e3e)) (q (ReplayFast.packedGroup 6 0x2e32122c0111755090e0088bac84830044574423d80222af211bc01115e9087e0088af0843b004457941eb80222c6a0f3c0111695077e0088b3a83a3004459241c580222d220ddc01109f906e60088b72836300445bd41a980222d920cfc011183d06760088bfa831b004461c414b8022308a0a4c0111875051e0088b7e828700445a6413f828604fc55740a7a3c2049c08d85a9014e05240f7819c828700445d4851921ca00445d481b7171e2ccc5d883cd23222e6c28c8e0516221f545d7823b1d7a2e8a09fc13f180e2e3a09fc3dd002204fc8198ba8827f2e3c0db8aae825745743ed4129836e03560088bf9027e03542cd8bf281ab050c2aa8011027e2fe42f985f702560354094414380223fb45fc413f80220c045fc412f8ec21b9206ac01117f245a482382ff17c2381426d8acf17220d545fe8beb01aa1aec27b83711ef504a65f98c010fb60f340948acf22d22e441aa89a2825700442888bf8825300445fc852f236d048631e8670822301ac221410989be15b2061c141103a214c0614103851e3b4a076c5e30a32411a05ec08b0ced0126159804901e902b6093925523c2167c540824f017a06740d580ad028d03760088b25039a2e3206cc01106b20d4c5c640158022005206acbfd16521a4c5f540c58b5a14a2061c9b325de0c3204ec011013902ee0088bca81471a443478b20813b073458d409b802209aa04ac0d1018501fe1d98738807f12641518509086e063201ac647006900f62868006806b0cf41654033a1ba09ca012c147235e007a00cc2ad0a3606cc06886df064e07844754011837200440129191002200642fc81bb1549009e05b852700de019407a40258022464400891bd021600640128033017e04ac013403383762b3a013c1bb14fd00968e68011807e006400881b9007a2bb40ef803315d6009c01285d70b3a381480e8a85013e026c01a809d0df614c201ec03f0bae06e400c8033007a45a4051403d812a01fc01382e7067200940198019037200fc17185d7002200f41708603033d01fe01f85d7003206e48b4803300fe028e5548ab1155e162c04d80d880ff01fc04ac019007e06e4572858b0e8208f48d8407f806600640dc803f05c6175c01e82e11c0a00f41d08783007e009c0dc8019153a1a6c54483c90e82244448b8919042a1a64427883d0d92025459b403d803206e401f82e30bae162c7028258806700949598026804b00fc01385d7003200440dc85eb00661f6401281df15de2bb4575866f0d1e13e454c8c171c0a2a12012c03f006600640dc82e322d203140128ab305be2aba012c019037200fc8b480c51c0a06e417185d70b160964097824d004900ce00c81b9002200f45778467004e006400881b9007e2bb41bf8033157500f600c802700fe45a41d48b09007a0db203fc03f037200648b480c5007a087403f8ab315622a8c11d824514f602ec13d407f803206e401f82e31c0a028c03f8129025e2b0a03fcac100fe2a2a062c2e315522b9c0978ae4807b009c00c8011006717ac28d83cf08ba0ad42ce915d019e0554079827b0b5e00f403592e50065028e550812f153d00fe01384bf004e00fc05183ab003200440dc8b09018a41848b4819115560db40689061150a0aa457581eb08d2079a062c019014641842eb81b9018a2b9c57c82d11519031600c80a3004e00fc154906122d206448e481b9018a2aa45718a830ea207340f3829b09723a0a062c5cb05be45a40138019002206e40888a890286073427986a50187023c06f403f818600640dc803f043a028c0088a9903be2bbc575906101aa2a12061c03f003245a405181b920c2030c54b8aa915ce2b8c55c89731505030e0dc9169018a06e40618ab3151a01fc56140c38b9606e49428143124a13e442b8111101a2afa01fc0a3003200440dc80c31532077c5778aeb09f21b0c01f40c3803245a405181b920c2406c04f80c3152e2aa45738ae315064a1414a839f0481030e00c80a3203641848b481b90186130c07380c50b96175c0dc80190b16037457c821f151903762e581b900324a140a1892309f220e40888a89073e073407640c58b962a8416f8a9c8187406c05391c9003245a48308191004e0eac1e780a3002217ac1f8809102aa09ec29886770b5e14d408487ff00ba0482051c019004e45a42db4027818617ac01380a3243200640dc81bb036245a45528ac7004e2b3427c85cb018a097c55a40c58032406c04f81b903762b1c0138acd09f2028c0618e0522d2031455391c914fe1a4c2e5878901ba12ec24a86e90bd2172408185d081bb00640dc81bb158e009c56681b109f2172c2eb889b11921022051c019037206ec5638027159a06c42eb916915262a947028a7f073e028c567858b0135028e349901b013e162c0a54027803206e40dd81b10186028c1ec86dd004e2b3c8b48aa502522ad406891dd0c9641a2013c2ad23921a9401340a3803206ec0d881b9018645a45498aa50792381453f839f042a028c56787830486244436482bb156a0f5c26b874d0b160b72051c0a3018706e400c81bb158e06c456885cb01860b7c56640c5954a418453f81cd04d9030e0618019037206ec56880c5159e0f3400c81b9158e172c0d8823b025e29fc0d48aa4818b0ab400c81b90376472480d80a7158e172c0d8814309ea2e540aa80908187) (ReplayFast.packedGroup 6 0xeec01482bb067638140e281571222245c48e884f0fea0a0c38b81b107b21b24109917501861cf492a82b2826b00a41e9915e81b70e8c0e78697046100a60e381250e1e063401482b301b60ebc09a9191033d036e1d7818d00520acc092870f04da0e7406d81b11c0a071411f83ca81b7063401482b304da1764092870f0eb2454449189130246055c0e24029824a1c3c0c680db036200a413681db824607149848157875e46048df83e28053036c0d8839507a200a206dc157018206341d78e05038a0e8c10a8785024a1c3c06d86c10db2067c8c089111cc2066c09f40db9c0a0714092870f01b6373a0e3ce050389055e092870f031a38140e281db108a249c88940998132117a092c157024a0f3c1ca915e824b00040ab826d0fc606dc10f812505a9055e0e3826d02ae00043ef8203043e0d8416a4203838e06dc13641c782ae0d7c1e78001001a1b3a0abc1c704da0d7c1eb8021075e00340d8919102ae40c20e3c1c7036e0ec410f41c786c206160db821e82af0c5470281c506820a341144095a0660aa41e88095070a0fc401083fa81df0fa411783ec81bf14945f140cd87a20aa40108184812b00841e882a901a2146493e80de80430084200815707a20aa4010934b019a1d341c9919122be094c19c809501de48743a08eb481df1d0412a9085122e1fc43bd409581de094c01083a904e249148c8839302ae0f44154934b038e025435d8b5304fa1bda0e3d01700410256066874d243a24943f88923079a1e1401085190552033401083a907a240c48af8323038e084c19c825304e249140ab874d0602025410185890fd20b6c3be420387a20aa48af833904a600841d48271248a055c066874d060202542c482d70ef9071e1e882810d5a205a077c02122ba0f44154915f0672006c8c8807704a60ea413892450726055c9a580cd0e9a14640cf81c7169e07343528ebd01dd071e1d087410b9e1e5448889171fde1fc43be85890b2248742fd85df1865055e13883c7027e0f4415480212696055c8c8801b22be094c59986bb00be01dc19c8b130536071c7a885730ced055e0108b3304e20f1c09f83d1055200849a580cd0e9a464400d915f04a61aec02f807706720c940ab8203162a107c14d89171c7a1fc40b6877e840703343a6921c82af1d3449287f10efe1624180408b8b5a0fd4045815701e500861e38020821b09948c0825e8043008413880010029008633780cd05521ecc08683230041043606682a90f6604320d9c35306ba0962066c27105520334000837d048a06cc17691910752094c92286bb065a1bdc0f341c7976610645d2417d9ea21bbc7a940cd8a2210241b182a901a2146407880f300c20aa4066817d038d05be0b792a703ee080a1bec41d06fa19bc3eb86d10f1e04ac154859d1d7a1a940e38dad01e5107e5cf91811629107628c837c88330f344d1437d8cde1e3c1be86ed01f61f621bec4090f1e0ce413881b3027e094c8c8874107420d040e2832d033e42142e789190cca20f480e837d235906ce20481b30b3a071e204836304e20aa45b880cd038d06ce19081b284d30d04134440985520f548af440787aa42e20e3c3d5038d100e0db8272877b1e143c1814882df05bc7784013877a0854009871687ff000436643fd869a09621fcc2910e823d621fac08b0a5603d21f6cd9107d208bc2268d82845f116411743e99b163ef42288fac87cf10ec13d43e5a2d20c0400643b98c8a1e9a1cbc5b5072e11542238d82872f35ec2278f94833f45a41dc8077072e067c09c83e8872f0f9461383e317d204fc1f3819f0faa30941dc807706aa0e5c1f4d01718350f9e7f6819e87cb067c1f18b3317d10f8e1dc83db836e01da1e5cffd027d0ee61dc83cb0766306a1e5d1d3033d0ee66038be8876706dc1d98077239a0d3a1d9c1b720660eca1a7c3b3069e40cc57b434f8766176c1ee8391027e0d3c1dc80a70b521e8488b81410eae14ac2e0802e87730f7403b8525016e46f488b854517bd0e467fe83908767087c7fe83b180020f743f182d5827e0004176839d077e46fc702812723c2067c19686bb038a385c04f91810d0a24641be82d50a390ebe00082ec87570d541cb43a7a2d204fa14fc29f0536074214bc3a703a20a5c17c43a785220a740d44185830a4d0a1cdc00103cd0e5e2ec87510b2200ba0abc0d702ad0e568b4800c84ab095413ec3950d2609f21cac78d184d0b167128790832f08544304125858a2bf4092921b075e065a1adc35b05460d3c12c83918bf201da1adc35b06aa0e368b4824c871309bc105c20b041e17f21bfc0010fc50d261a482dc86f306a40f282dc86eb142c35086f31fa50dae0d8868f037102a62cf80a8868f0efc1a1c39d1c5507a63a08258802300440f4400d80220032000c011000101de008807686830044990433d8022490219bc011262d0cb6008923a863f0044979431980224a9218ac01120590c1e0088a8685f3004458142f780222a6a179c01116f90bc600884fe85db004461b42e780221662171c0110a090b860088b8485bf00445e342dd80222ee2168c01117a10b2e0088bd2857f00445a042bd80222fba159c01118550ac60088c2c85470044565427380222fe2137c01117cd09b60088bf684d700444e4426580222c3a12fc011173109660088aac849f00445d0424d8022))) (q (q (ReplayFast.packedGroup 6 0x6fc100840d1ce21cbc82a4227800a10a403c840f091e39e48a18e810916057c0e580051cf245e4110ce830aae0ca40eac889116e09b2002ce7b03aa39d40028d37090e089c1108007227e39cc02085a90b360a1c0474221800a34dc110852f044f001469b84870cee072c0028d37090e075473a8987000e44fc7398e19058a064c11342c5800a34dc24381d51cea001c89f8e7322a6396c2a18e810a8a380470c82c51ce20bf416c8259031e167c70d808f060a0b8408d820e858b001469b848703aa39d41628e73227e001c28d8220858b057c0028d37090e16bc4c383ac844f483c2d74005800a001c240851b0ced05ce43d88a504e100160ea8e75045e11ec739803109e6015c03c80f3000a05cc10c87e70fed05ce32886591cfe05cc72d41d58cbe11bc4c381d51b4e484403585670a2507560ea800708de34dc29f91631ce5075643c81cb8e3a3a12025c2531cf6012c73940059a6e03cc07a817502d238040028e1a81db00043f18e84814f38141ed81df014e2bfc076819f0a5e46dc0ef40a783be072c0538b188397057c1c881df1616072c0cf852f05f62cfc0ea903d1671072e1df815f044e2cfc3a9921d039624aa113c1df07b20b141138b3c858b057c1ac83bf058a2c2c3a0926485ab14ac2d685fa858b242c0e5c7f5058903b60e58dd7167e06dc03b80ed03bd072e0db892b0fea072c1c88b0a858b0e4402c8b0a856b0ad48c88395058a0fbc16a8077203a038c18085a706ba19dc1f342d5a0660e52166c5a9066201da162cfed07290ae610e82a3005209648dd8306856f301c03b42b380d60c9a157c35d0ea20cc42c8837b0efe08d4420890a83831a4c15c40fd81fa0702154c001036e094410e4291857a459c0ce41dd9b3614fc1178fa71f6e238482581dc850700a434881d1036e0c1a13cc3590691028670287c71832105405041bb914a06ea062c7cb0189064e13c80810326046c16942819e7e3c240fb8eae84f73c0c79b81f71d3d09e68b48c0706d109c622282f084db11141734269888a0b8a133c44508250986222908c84bb1114218425b888a10aa12bc445085906ee22281ba84a7115c13d423f8b2e09ea118c45104f508be227827a8457113413d4229889209ea01fc5e9007d087e0af862c8427121431441218cc2048203fc0b500fd080e8b580008393173c0e441e5874219920bbc16102ee390a025c63b0095078e148829d16c5076e229827a839f02740a941c785320a4c17c41c5880608720abc7e10fba1bb40ab400b9fda46447028b3306061dac0af801722ba1f543eb86bb026e1d4c1a58609243a002c724892500be0fbc42b82ef1c7e0c4c0fb8e2e836b130403b417d86ea05f435041b18282139439541098212110a0cdc3df1ead065e033825c82b301040ac418d82ea05e46ca418584ee03ca0b8c0812165056682083b9084d048e09182f2819b1f5c06641578f1e003203ec07d04f504a609483fd05450506246839704f504162e782c481431f1c8c180a10c7e089c1eb85e30d7202946e981050f7615a43b641358b5201da097cc15000104a61ab8351049900be2ed81390b220d5401741038206398a092c851084d040e081866d0cd6199c59740ef81de4812081c1711bc61dcc248827b1bc60c84222815901dd030e1d182e4813b048c0d481030186048c0d48299024606a41df809d0809048e3a091910372173c43a8917109e38148ae822b05f1040e0db82f68187381417c409d8b9e46fc0dc408b86d60bca039c52b011500de1ce83a303a100d604e82e0801b00d4000821d1ffa000401b8273006a08740068369048a40e48f081e721ba098201bc001006a301c10e4035805200d4039800105a20f1409b9169048a0aec19f803708ba4acc179838b0292030c18688550ede0abc0f340c38bba0bcc1688137078a1d4c34e885b10ae207c49281b504ce1ec2039c001025100d6000812900521f343e9814905a21d4c3049169048900a61d783a7024a1c3c01a8029043e0cfc8c883a9035a067c08585cf220500d6136818500530e9c0148123075e1e0c00081250e1e0b3c15d83a1001a301c7028fe3237e478413681c507020e14196809f07760a0408181b0805300a437480c2805300d4014813f2196401c0c683af0002049438787d925021d2c3a98e9c805300a401a8e05031a0004092870f06ca1f6494082b700224a7201ac1b10d8200a4092870f025e1d343d98035027e0d9400881e50e9201ca01ac2cf001a00a4092870f06d200d497f81c4825f04bc092870f036200a400087e3075e0d9409f874107420aec1e18783067238140e28341032d04be2f487bf07a606c409181250e1e00440f287491de1048e0918135000200a4092882d21e604bc15985e703e61d9a097c12f076609b2097c125024604d412b814082470494014813502821c3c1e281e300020ce4097874d02ae0d9409f82bb061e2154426812282af04d4000921882470ebc092870f027e0aec1d08741024609a2097c5e7025e398c82583d90f7e41ac2c387e307d609e41b282cc82830acc1d98c0704d904d60f1802906720494387818d026a0acc12d812502821c3a09ac0c3024a07b2061c00101860e541e886ce81870634136812503b61c3a014c395005204fc000813504da057c0cd834f056500a609a826d075e0e743c181250e1e) (ReplayFast.packedGroup 6 0x136c15a80d50e82043c1aa80e9020a067a04fc07b021e054c0db9169072a16440af82b51c0a027c8e6901b0142064407380e306e2048c5f6869301ee169c155409f82a601ec08781b70b220ad44cb80d480f7056c8b4810f036e0e5415a815d1726178c26d9169027e054c145810f036e0ad404f80d50d220e545c4807b1fb905760878123879a0cc204fd1690516043c0a981b7072a0ad48e6901b0142048c04f82af1725056e15a9169021e054c0db839506e6012c05083311725054e8b4810f056a38140a981b7160d054e08782b51c0a06dc593810f06aa06dc1ca82b51c0a054c59480a108322caa0a9c10f06aa0e542c882b51c0a06dc3a083a10f02240448993030f262c8434580de825b1cdc8e687da821f04b408783951e4646f41c385e10932117a06fd1bd016e037a096c395058e043a091c13f0d262e22089c3532655043e1ca80770b520f92081c5dd0205016602c8fa482070d143a98fe881f303e475e839481f314641ca40f7894a0c2c03e8d8d23de362a074c2b51c0a028e06a80a3164e1a44161819e818b118c2a281250885029e0e381a9051a0742048c1cf05e500c60dc828f006101e635d832d1eb901b611f878080c7073414682f480b308a47da40559e723d048fb8d6680a3464403b401380263814546401380b22a8402a8afb00a22b4414c823700ee02dc1c881ab15660d34009868b01bd01660288ad100aa2bec1df805115a20a641118077016e0e440d580331566042c0e68005055a2be4348805910de20e4426828880af0324013d1bd004e024202ad1cd00ed014e146802c80a306d411b404b84460e7c0ad403f8702456201ec29b005900c6053826e805b073400240238246054a002c0051cf200f469b8023208a08c41298e7b000e39d4739865f03964382011c02d007a34dc0028e790302008a016c03d1a6e0014028805300aa015c6ed8e1b1cb639d40168e7109b2040a016c03d1a6e015472d80571cea19b40298e1b000a39e43bb87751d0241b47414023800a39e40168e831cf6008c01e8d3704da22d48458329006239d2016ce85007a34dc01f8e75005a01dc2528e7b0046012c31d847722ee001c37682570376221a025ce75007a34dc0028e7309161c74113403f9cf600c601e8d3708ca39cc0188023000a39e4136806d117100f601e803f08fe39ea01fc03d0cae39cc011803f000e00f40028e791cea122403c825b110a409c0258e810ee210447418e85030e39f2025ce75000a00f401f848900f2008c003804b1cfe096c44388a50c72018c37686ef20b23a1473e86170f361ad4252827080c700fc00382690079012e73a8005007a00fc24480791ce6008c0038e79049239f40258e810eee1dc42088e711d0621dc0b3908b1cb6018c12e404b807e001401e804b091101e60028e790caa194432c8e831cfe396c0b38e710eee3a04025c10f1d0900f60028e79007a39d4115804a807b00f4025c007007f39ec1098e84807b001473c898703b639cc9088e7a804739ec0028e790b82155401e803f08e611fc2428e750aae15647418e1b0cba031473887771d023a1439991390c720cd401187b51fc100f60028e790b82155402580e901ee386c2ac8e7508e611ac69b8079007a39c43bb8e81227209d4096899281ef001407b8d37031211fc2428de681d3012c0028e790b823a0c21985570eea386c73a8e71031611942358de68097001473c8591058e01da01fce7b000a39e42c885c10aaa012c03b841b007e19740748e1b018a39c41ad87771d023a1489c87cd22f103a602580051cf2164403b84a50b82106c7398d370062099c44087fd00a60862062d057064a13ac2a5403f800a39e42c880770b823a0c21987570ea21dd43b88e1b047a08dc7388e851d020c7431c80e9007e070c26b879b0b01012e73d8d37000a39e42c885c1005a39d4232846b1ce6001c018804b1d0610cc3ba8e1b1ce23a140818e5b00aa08643fd800101e6229427284e304d21bb40f9404b800a39e42e08e7b1a6e155407b8079034600f60168e75000a39e40628e7308ca1814822803d0095031607b8e1b00a600b473a865f02be001473c82530062031203cc0f71c36014c0168e7508ca39cc018865f00f2057c0028e790342031607c8e81018a450a07cc733208644e431c905900460d8407c899281ef00b473a820d01ee00b473a935b1ce600c403a9051000e08340af80051cf2044c10c87f90ff6409c452914304d23a64740402d800a39e40168230822703fc02780551cb60cac0ae40f7805a39d42328e730062197c03c815f000a39e40d290571bc63a0472d914300aa0316440806d8ffa0862016c07902be001473c8057037e39cc11081d50aaa156470d88971cb64314100863b08ee1974738828722ee0c9482b8e010dda1dac740802d018a003410c81e101ea1fe4049806d008e412400f80f702250a1e0028e790316386c2ac81d580ae057c0028e7903aa095a110c15f000a088473c4227800a10a403c840f091e197473c91790ce23a048a1887d116e0a1a0dfc005085201e4207848f02be39e4113887710fa422c45b83291d0619740df867120b23a04143c26d0eee15542ac8e7124620c9470d41bf800a10a403c840f091e39e484583291d06197424580570e121c4c73f8e7d0ca218bc33e825d0aaa156470d88971cb6)) (q (ReplayFast.packedGroup 6 0x1b043458025010a031c488402587ba00043d487dd003200941ee80010fba01ec0c9819b1f0d009628d807b0e5a1cac07980f509ca06c407785ab0eb500661ee87a900320094037c00f0102046c16040258a36003c03d80f501e6046c0678224803300940db83dd06b61ea400c839d00f601dc12085f9017e01bc8de849304b20c1c352828f013902161ee8019211e06dc03b85f903d100961ee87a900320e7400087dd001e0f0428d86ed00f603246688f49016600941ad83e110da3fbc06680d31e8210f48b18675010a18dc7a784dd0e51034e668913f045e3ce41d68d66819b155403d843504d23d04450908b04b6194432a87aa804b00940a6836101a502ce1ee800f015a0f7405940c981920f743d480010fba098c24180a681930f743d480010fba098c1498090816701ec00080cc815706dc11b4079826e0b72007c15700f208e428d92711c0a02ac007831900f602cc7998ef106ce0de40cc83da80f33814007831900f600043ef8079013e3ccc2fc8366816701ec19e824a8153000435d832d1f1900de0a19181029500c60f5918105bd003e01880a900021f74702807b00f209e404f850f001e3d24799867703260772018c0a900021f74702807b0a3608e413c81ed01563d2479983690326046401881a7016500c613c80010fba006401b807b019200c40b7822d0b9e48dc1a384b11b8d00c619b814b0062040c16f40c980320b740ce826f264e0742054c0010fba381403d80bb0ed63d9405480ab8472029a054c0bb00f600043ee876b1eca381404f400f9026032c0074019800203540a483bf0152091406f8019001a0b44702839b053a040a00cc001015209140a480d50156032470280ad056200640728804819300040e240ad835e0092055c00101aa01ec0db821d1c0a46fc03c40a9800203541548001001a1bb406a807b036e17e410e921b00f1011e03d8041008d02167a481db1e710096056800100f6039c702827f004a1f741318085019201e2012c0ad01d2064c040814d03ea0e2c042912101560092042c193029a02a2012c0ad0002039c03d827f1c0a01e428d87dd01d2021404080d70daa243c07b8097004903de0a680ad03260ccc00485e5085e13a2074c081071e0b240f78225224101e63ef809f00f1039e03d801a80af0d5402b4047808e03d2072c1e7051e0bca059c07b0a4e02cc07a405980b217dc03940e384b2073418340df87320e8413940d981b23ca40c08d5881b305fc0c18d5e819b1f7406c9220818307440d4828d01ba00cc00240b180f603d2050c72702fa00a204fc29f005101f67eb86ed1b32346c0bf807d02ea0a9c7c18e13220e16bc3ec87e30ade145c23a40739f4a3ed489f8fc080b301647e540639ed23dc48fb8d6c80bf357c6c986f11b29015e11f8478805709ec89f82808017012c8ae805700161bb40398e0500f60c0409786bb012a45a42a3802b16f22d1c5d3827d07f230d2015c04b22d20254097800b00ae38140158b39161a2d148cb8b008057012c0808e0500161bb402b804b025e146403d80f300c6020c0158677011e1bb435d829b039a017c7a840638b3a012e03180c100e6012c5fa85dd1c0a2c8c00580d103c607645b140638096002c02b8be51c0a2c8c349807317ea01ec28c830101e6028403183b7013d028636086c3064e2d8c23884e6813f01cc0258bf50bba0f34005805717ca3814591869300f6018c3d789270fe60a841858155023a464c01e8b8a80c72fd433180d480af012c8e6919101aa17e40058e0501c5012e00586ed00e60f7409683dd00161bb40398fed0fb614641ed8027a392406c03d8171022d002e8b4809f0142057c7dc8371004e028404f800b1f722e2c7028b2300f60d54031400b804e027c050815f00e601ec058804b16c61f5c1d483f7079e002c5ad404b813e01cc050815f004e02c41018e0500f6025402b8b23171603545f2804b0d3246042e7868312224b8c360881d1fde2edc09883d5035a0e0c1c2828506e203046f240b197ea03345bc4027804e027e28c80df186230545f880b1016e027a06fc0b1016e067c0509169027e38145a18741230206dc48b8bf1109e4574085840a8163028480e81b717e102868198aeb036a009c564407381be2ccc17f80a10bc6381403980d5168a0efc14e80b1183a06dc1c88077174a08cc43887f305aa0702058c2ff014201cc59980d50bc601ec29280b7237a02c407a8195036e2bb2039cb330bc6381403d80730a4a02dc8de85f9016203d4085819501c603940db8a8481cb1a4414e81b705d62aaa071cb2320ee2e2a039cb331c0a038c0398b2281c740cc1ed407380e6178c071903300ed038e4ae823f132d01ce7028563166601ec8b48b8b161a2e5c14e86a90b9e0efc48c83430fe60ce40e980730381037e17f83a716660bfc5f883bf014230c47028b43053238145a187350d161a6406f819e804f009c297809f8bc2411c1ed402780f601bc065802680f7027c03d80f9056a0e542f08e051646043c0af91691fda25745c5803306e244b4089407d82d2394a03dc09f072a01ec2978883021e15540af82b51c0a16440ae8b2b22d20d745c983710066073415580e50b4e01f469c409f836e043a03dc10f056a0e540db807b06aa027c07180a108322ffa071c09f021e01ec0db81390b220ad406a83ab17fe) (q (ReplayFast.packedGroup 6 0x714014807b26a607c43ff8011105a013c00a8f411ec639047b281210ce2456c32a87310abe00143158f5d04ba06f4346854e802f0dc4007c0030cc200340078677002e008482c915b1c0a00341bf807b0002027c7ae831b0659005e016800f0006198400b8363249e051200bc00d06fe000c090802d001e057c330807b0ffe493c33880111c8218ec0768d671e823ce4103804d1e660c8c7b2401580061984006807b002219cc31d8054801f301c702800300b6003491a809f001a01ec00080eb016e0cb435d83fe8007381400a800f005a36a4006807b000219dc011848508e611fc0418487004a005c81d8035000a006c01b8002806b0054007802d004a005c0068677010640ec2438485004636a4000809f006a00de3ec83d30bce4a4431c8ff2806b003401480350dea084201acf1d03ee3b62012c00f001a19dc2438023005a36a40128035001a464404f4035801a000419680351e2a07dc764403580ee0034000832d02da38d40fb8e28804b003c0068677090e11fc2398485004600540168da900f6000400280030fb2009419680771e9a05b471e402580360f4c0068677221e4a4431c9226800701ec79c8ef11eba3d240018f408037003403d837f06b60dbc7994015801e00b46d4800d00f6000400d867700461214239847f090e00541bf809f1eba45fc1964015801a00a403d80010042105c0488295000a038c01a80250b061d9400a40358272164471d4025801a00a403d82bf007a093a00dc00d00360dfc00087d9001e19dc00e848508e6021c23f84870c3200946d68552804b179c3b2865b0afa032c812401b801e00b4012801a805b003405e4025801a01ec259809a803700341bf807b00020714011809f05063d7200cc07b02a1004e006837e801f0034014807b0cee006400d80250a42004c07a824701721bd40118d5303ee003a012c00d00520a5433b8001004a00b46d18d530fb20dfc0fe81f707a635c46a087e50c7a425c9488d9d0b7a1bcc6c684771ffd00b6012800d00020cb403f800d0002022a00dc019001a19dc0148209040a07fc00d802d0de21bd409d800d0cee18f484b8efd1e1e3c7c3f2848106fe38240c68031980e0142016c025001a3c7477d8e6906fe1f947038175056d006e00c81ff040a003433b802900f6148400980f5048e02e437a80231cd10066006807b003205bc1bf91910035008e00680012595006e006807b003205bc1bf8005003623dc1f586770002009401184811a7a00b46b1832d016a086a016c181056d008e012807b0032001407a802d03f6008c775402d804a01ec0118d62804b003400086a322b5008e0068001016a0cb200dc1f9040e351a00cc00d0cee01ec00c848101ea381491b40198002003431e86710cee004c351909700f6006403b801b1bbe36d419680891eba0d941bf4019801a00a403d80d900321f9402f81791a61006e006807b180e0dfc1bb87e50c4d006606c818102ea1f94705401380f6148407a80b9246d003e6a081ff1cd100368b4800f2566006c00c86ed001a093400985cf0711004e00c801b001e4acc16e82bb0002037c00982a300f20f141ad86ed001a1e0c43a91031222042c42986c90c4e203418881d1057a1d3410a85e7102a06a2009c00f0dda006c0068019256646fc8b48e0505ba09bc18f824d03a2173c34c8741057603740f2400f80361bb4006800f00260094016802323221d4c8b48e050c120432016d1911c0a00c2012c01b12223fbc009800f0a36373c90e86c10c4a02ea011c01b001e464401180768027006c0078025180e004a012c01b001e1bb4006802d2322245c012402d803608e40a38857059604dc18b91690485009670280368047006c603800e803701ec0168df1005a46447028025005a006c01a80010042008c1e483cf0a3601ec1d49031248a1c0c036891112323fbc41e80530286459c31282be80a71a2c0008023074618548ec40358002008401183a9248a00d200dc025000200b4010802307920ef470283030a3601ec1d491910036491403b803500da244448c8fef107a014c121826b04ca097c2ee8dcf243a0e8c10a828d0d32193c362874f0d92036c11a8f470a4603f40e4405380da24447f7881d006a0f2403d80530286077c2ee8dcf22ce48742e786c1057e1d342e3811500ad01b601a807b021a4c4c02981de806b01ec000824500a60e6a016ce050032000406a81d1005a0d6c151803511fe24448c0826f016e17e41268741210a1a2c925806c806b146c01280010fba01ec00c819d1fde373c36087290d1648743a683cd0522207401682a306b6177406a85c7022a08fc1c687411c4a4212016c0250a3601ec016806f01e900b6702801903a200940ce83cd0002035405b826f015a08ec15e40259c0a006403d92b3004a021412880c0804b00649599169049a0a8c1eb802524ee0af2012c00101aa04cc01740199c0a009401a8019010a08e200cc0810032009401683bf0286052c1ac80c2810b01ec08d8fe3024e0b4c1c290e2810346fc01240358a36009404091e1024e3ff4000809107ba01ec86e80a706d20014917928f0069020603d811b024e05c4169402d8dda01ec000800d04a2046c702824523c23f8c093839b05a60e1420380e521ba00b2012c0190156082c1ed401987ba146c03d80010f521f7400c872b0e5a) (ReplayFast.packedGroup 6 0x2100020074002800321b200040068009004e083a001c00d0012000400d80070032083a000c01d000a01ec00d8003001a00940088001009a23ac00384e50e4e004c014925d1c0a003a003c00500f603cc078806b00c10006000800d000a006c00580150cee00bc0a0916f011a01a478581f722d238140198006802b0034002801b00960014012801700160004006801b00ee00548b4804925ce0dc410f8031007637b400381f71de900560028025002e002c000800d003601dc0018141007643ec72781390079002e0068005004a006c03b8545008e238c8b4800b002e0dc410f8040801701ec0068005004a006c02380450a8a002400e853b084e17248b488e3000201dc00580f3064e22fc00a8371043e05dc706400b800a0094006801e8003003400280250012007400d804f001614ec2a2804711c617248b480230002007e06b84e1003e004a011c01700ee0dc410f80428003001400d800d004a002c03d80f3117e011c0468069084e18440018c950002183c1938817011e1834471801500461ee4015816480471f6c375803f02b10056307860d002a00b437540018a760014006800900f600040c2400b801a0014012801100f6000c01a8023002e002c009907509ca3d82005c00d000a009401a80170cee004403980150046000c0058e0504aa0f3401c4035809e0034012801b00a600d406b808d00d600dc9728676806f0234035807722d20dc410f8036806b00340028025002201ec00180f3006a0134272801f00a100d6002814122d2006c03b800d06e2087c01a4053815e013a028c7270025013e00680050036012e058916f008901261b8821f00c50116002807b0611010e03b84f3008e238c020ce0f02ea05846b790fb1c8900de7b5913f1ee500d600280350006013201ac035227e14fc6b540359ad208bc7b34031800a01ec1b8882f1e4d000603580410001007600e8024805f001403d8f4480570dc4309836e804f14dc018401f80f602c407980932392151429e8547028201c42634001933e0002009c01300f6009c19380f300d6007427680f1012e00ec00f88e5023e00da013c0111c0a009c015801b00ee19dc017804522ba012a017c013002201ec0be8077008e00d48ae8803001600dc0db813f0e9a00bc06a402b804e002400c802a806f007409590c1035900ae06782d2804f033c00991010196033c0588043023e007a00cc53704ed0046004802100260074013801900564104008804f1cce050403380490942007c07f80368093063c2e4856b020e437a015c021003600aa01bd1c90c4e1aea015c0270042000c0bd40198042000c00c80550e22009c01080130056065c0a0402b80aa009c0bd90408033008401380750032399c8448627023e187a013c021006e00ac013871900321c44010801300120144024814080a30024010801d004e1c64009870300a2035c03281ab0132134a028c0f10076057c159808c809303cc067827700a614dc0249088805700ac01040278042009c015c5450eb606aa013ce0500a20084009804f028201ec00e88af0d761ae432191c9004e01dc01580071c9e05ac7bc805d0da500ae02b913f1c9a05ac0158f7280af392c0b58f6b00570174015405580360082028c0510d461e7c0108441003a00240a781ac80a30084009800900f6014c02880f280a7033c084405180060442010c0050041013e3888676809b01ec6d383b501e5012e0db80a280030314000404580b2000201ec04b0001002e005800080730b340004037826a000201ac125000100c64ce8000805b02540004029827a0002012cfed0001008e58b8000804341f4000401d8be6000200dc5a9000100663e88000802f1f5c00040158f9e0002009c5f70001004670280a4801f0dc4070400d8b4e0002002c5190001000e2cd80019c0a003400080030d16058c19640038006003400080050fb2003c35d8fd6801f003c068807b0a1e0112002c00f01a2000c006807b00020f643748217206a03ec3aa82850d760e1405085150002003435d800f000a057c001802906fe2c240b3807c801f003c0088003001a01ec0009191065a1aec7a8800d053600a2007c00d00520a5c00740118002079c00881d12322077c2e7800522d2099400c8056801f0dfc0074011836e0012007c07b00063d5a002ce05001a0004002803100ee17e415c4005a37e3814000800d0d760cb4018807b07fe0034018809e8007003400080050fb2000c3308677001e395437d9132801f000c3308011004207c4006867700f60552002c0030cc200348ad8121002201ec174800d00061984338863b0c56456c33b812100f6000400780051eba3ce41968039094a148413081731e91003e0018661001e004400681210cee41648ad801300520a5400a801d074a3ab472a401580020db4010809080270034014807b07e63b5c0d980a91e663e3429086f51ef9004600780030cc2003403d8013002a04a4008867106fe3ccc152809e8023003c00a81290026003403d801106fe3cca00ac013001e000c330800d00f60d6c338837f1e66075c04f4013802a005c167800d0006004c000800f038a198403d81210ce2456c31d801b244a027a00dc00d005201ec0028f5d1e721a3c348832e802b000c3308e63001a2cd40098001001e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32834 : (runProg 6 (evenMask 217) (s32834,get4 s32834 0) p32834).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1.H2 := by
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
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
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
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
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
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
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
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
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
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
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
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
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
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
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
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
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
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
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
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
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
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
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
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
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
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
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
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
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
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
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
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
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
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4570 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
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
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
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
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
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
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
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
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6351 := (m.poolC false [17, 18] [60] 0 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6355 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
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
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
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
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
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
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h15 h16 h20 h52 h60 h64 h72 h78 h79 h80 h84 h103 h106 h124
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u14 := (R u78 Z671 78)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u42 := (R u106 Z2136 106)
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u109 (R u106 (R u78 Z2362 78) 106) 109)
  have u49 := Z2488
  have u113 := Z2489
  have u13 := (R u45 (R u29 (R u15 Z634 15) 29) 45)
  have u77 := (R u109 (R u93 (R u78 Z654 78) 93) 109)
  have good : Claims4 f s32834 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3373,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u20 Z997 20),Z4531,(R u20 Z997 20),(R u20 Z997 20)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5752,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R (R Z2487 u80 80) u110 110),Z7203,(R (R Z2487 u80 80) u110 110),(R (R Z2487 u80 80) u110 110)⟩⟩,⟨⟨(R u72 Z172 72),Z3641,(R u72 Z172 72),(R u72 Z172 72)⟩,⟨Z1196,Z4956,Z1196,Z1196⟩,⟨Z1861,(R Z6232 u64 64),Z1861,Z1861⟩,⟨(R u113 Z2713 113),Z7509,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3859,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1359,Z5425,Z1359,Z1359⟩,⟨(R (R Z2053 u8 8) u39 39),Z6592,(R (R Z2053 u8 8) u39 39),(R (R Z2053 u8 8) u39 39)⟩,⟨Z2867,(R Z7587 u64 64),Z2867,Z2867⟩⟩,⟨⟨(R u16 Z583 16),Z4332,(R u16 Z583 16),(R u16 Z583 16)⟩,⟨(R u93 Z1484 93),Z5587,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2238,Z6849,Z2238,Z2238⟩,⟨(R (R u60 (R Z3078 u52 52) 60) u64 64),Z7714,(R (R u60 (R Z3078 u52 52) 60) u64 64),(R (R u60 (R Z3078 u52 52) 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3489,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1091,Z4571,Z1091,Z1091⟩,⟨(R u106 Z1753 106),Z5809,(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u113 Z2516 113),Z7311,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R (R Z269 u8 8) u14 14),Z3689,(R (R Z269 u8 8) u14 14),(R (R Z269 u8 8) u14 14)⟩,⟨(R Z1225 u8 8),Z4978,(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨(R u109 (R u103 Z1912 103) 109),(R Z6400 u64 64),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2768,Z7526,Z2768,Z2768⟩⟩,⟨⟨(R u106 Z495 106),Z3881,(R u106 Z495 106),(R u106 Z495 106)⟩,⟨Z1394,Z5455,Z1394,Z1394⟩,⟨(R u72 Z2069 72),(R Z6668 u52 52),(R u72 Z2069 72),(R u72 Z2069 72)⟩,⟨Z2885,Z7630,Z2885,Z2885⟩⟩,⟨⟨Z615,Z4367,Z615,Z615⟩,⟨(R u29 Z1507 29),Z5638,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨Z2273,Z6876,Z2273,Z2273⟩,⟨Z3206,(R Z7748 u52 52),Z3206,Z3206⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3534,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1128,Z4615,Z1128,Z1128⟩,⟨(R u103 Z1810 103),Z5968,(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨(R u113 Z2554 113),(R Z7342 u64 64),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z300,Z3738,Z300,Z300⟩,⟨(R u29 Z1267 29),Z5000,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z1957,Z6460,Z1957,Z1957⟩,⟨Z2787,Z7543,Z2787,Z2787⟩⟩,⟨⟨(R u15 Z531 15),Z4077,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u60 Z1417 60),Z5494,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u106 Z2172 106),Z6801,(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨(R u60 Z2959 60),(R Z7659 u64 64),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4434,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u29 Z1557 29),Z5666,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u109 Z2320 109),Z6966,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3261,(R Z7803 u52 52),Z3261,Z3261⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3591,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1154,Z4704,Z1154,Z1154⟩,⟨Z1845,Z6064,Z1845,Z1845⟩,⟨(R u113 Z2605 113),Z7492,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u72 Z389 72),Z3816,(R u72 Z389 72),(R u72 Z389 72)⟩,⟨Z1329,Z5024,Z1329,Z1329⟩,⟨(R u103 Z2019 103),Z6524,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨(R u103 Z2827 103),Z7567,(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨(R u16 Z566 16),Z4108,(R u16 Z566 16),(R u16 Z566 16)⟩,⟨Z1442,Z5533,Z1442,Z1442⟩,⟨Z2210,(R Z6823 u52 52),Z2210,Z2210⟩,⟨Z3042,(R Z7684 u64 64),Z3042,Z3042⟩⟩,⟨⟨Z934,Z4490,Z934,Z934⟩,⟨(R Z1628 u64 64),Z5715,(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z7086,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,(R Z3315 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3382,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u20 Z1006 20),Z4538,(R u20 Z1006 20),(R u20 Z1006 20)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5760,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2495 49),Z7223,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z182,Z3647,Z182,Z182⟩,⟨Z1200,Z4962,Z1200,Z1200⟩,⟨Z1865,(R Z6292 u64 64),Z1865,Z1865⟩,⟨Z2731,Z7513,Z2731,Z2731⟩⟩,⟨⟨(R Z455 u77 77),Z3863,(R Z455 u77 77),(R Z455 u77 77)⟩,⟨Z1370,Z5433,Z1370,Z1370⟩,⟨(R u103 Z2057 103),(R Z6608 u52 52),(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨Z2872,(R Z7599 u52 52),Z2872,Z2872⟩⟩,⟨⟨Z593,Z4346,Z593,Z593⟩,⟨(R u93 Z1489 93),Z5599,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2242,Z6856,Z2242,Z2242⟩,⟨(R u109 (R u93 Z3147 93) 109),Z7724,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩⟩,⟨⟨⟨Z35,Z3501,Z35,Z35⟩,⟨Z1108,Z4583,Z1108,Z1108⟩,⟨Z1765,Z5816,Z1765,Z1765⟩,⟨(R u113 Z2521 113),Z7315,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u72 Z276 72),Z3703,(R u72 Z276 72),(R u72 Z276 72)⟩,⟨(R u72 Z1235 72),Z4982,(R u72 Z1235 72),(R u72 Z1235 72)⟩,⟨Z1928,Z6416,Z1928,Z1928⟩,⟨Z2774,(R Z7530 u64 64),Z2774,Z2774⟩⟩,⟨⟨Z499,Z3885,Z499,Z499⟩,⟨Z1404,Z5462,Z1404,Z1404⟩,⟨Z2073,(R Z6688 u64 64),Z2073,Z2073⟩,⟨Z2890,Z7636,Z2890,Z2890⟩⟩,⟨⟨(R (R u78 (R Z718 u77 77) 78) u80 80),Z4378,(R (R u78 (R Z718 u77 77) 78) u80 80),(R (R u78 (R Z718 u77 77) 78) u80 80)⟩,⟨(R u93 (R u78 Z1529 78) 93),Z5643,(R u93 (R u78 Z1529 78) 93),(R u93 (R u78 Z1529 78) 93)⟩,⟨(R u106 Z2281 106),Z6946,(R u106 Z2281 106),(R u106 Z2281 106)⟩,⟨Z3211,Z7761,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3559,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1135,Z4620,Z1135,Z1135⟩,⟨Z1820,Z5992,Z1820,Z1820⟩,⟨(R u113 Z2558 113),Z7351,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u72 Z329 72),Z3759,(R u72 Z329 72),(R u72 Z329 72)⟩,⟨(R u93 Z1292 93),Z5006,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R Z1971 u110 110),Z6476,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R Z2808 u39 39),Z7547,(R Z2808 u39 39),(R Z2808 u39 39)⟩⟩,⟨⟨Z546,Z4083,Z546,Z546⟩,⟨(R u60 (R u20 Z1422 20) 60),Z5499,(R u60 (R u20 Z1422 20) 60),(R u60 (R u20 Z1422 20) 60)⟩,⟨(R u106 Z2182 106),Z6807,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u106 Z2991 106),(R Z7666 u64 64),(R u106 Z2991 106),(R u106 Z2991 106)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4449,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 (R u15 Z1567 15) 29),Z5676,(R u29 (R u15 Z1567 15) 29),(R u29 (R u15 Z1567 15) 29)⟩,⟨(R (R u109 (R Z2328 u77 77) 109) u110 110),Z6987,(R (R u109 (R Z2328 u77 77) 109) u110 110),(R (R u109 (R Z2328 u77 77) 109) u110 110)⟩,⟨Z3294,(R Z7811 u64 64),Z3294,Z3294⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3596,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1169,Z4714,Z1169,Z1169⟩,⟨Z1849,Z6116,Z1849,Z1849⟩,⟨(R u113 Z2615 113),Z7496,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u72 Z398 72),Z3823,(R u72 Z398 72),(R u72 Z398 72)⟩,⟨Z1335,Z5042,Z1335,Z1335⟩,⟨(R u103 Z2025 103),Z6540,(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨(R u103 Z2833 103),(R Z7572 u52 52),(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨(R u16 Z570 16),Z4118,(R u16 Z570 16),(R u16 Z570 16)⟩,⟨(R (R Z1461 u84 84) u124 124),Z5542,(R (R Z1461 u84 84) u124 124),(R (R Z1461 u84 84) u124 124)⟩,⟨Z2218,Z6829,Z2218,Z2218⟩,⟨(R Z3047 u124 124),Z7689,(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨Z979,Z4496,Z979,Z979⟩,⟨Z1643,Z5721,Z1643,Z1643⟩,⟨(R u109 (R u103 Z2422 103) 109),Z7090,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,Z3323⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3413,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R u20 Z1015 20) u52 52),Z4548,(R (R u20 Z1015 20) u52 52),(R (R u20 Z1015 20) u52 52)⟩,⟨(R Z1733 u42 42),Z5781,(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨(R u113 Z2508 113),(R Z7272 u52 52),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3654,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1205,Z4967,Z1205,Z1205⟩,⟨Z1869,Z6356,Z1869,Z1869⟩,⟨Z2749,Z7517,Z2749,Z2749⟩⟩,⟨⟨(R (R Z482 u14 14) u42 42),Z3873,(R (R Z482 u14 14) u42 42),(R (R Z482 u14 14) u42 42)⟩,⟨Z1383,Z5439,Z1383,Z1383⟩,⟨(R u103 Z2061 103),(R Z6632 u52 52),(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨Z2877,(R Z7611 u64 64),Z2877,Z2877⟩⟩,⟨⟨Z601,Z4352,Z601,Z601⟩,⟨(R u93 Z1495 93),Z5606,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u60 Z2252 60),(R Z6863 u52 52),(R u60 Z2252 60),(R u60 Z2252 60)⟩,⟨(R Z3179 u64 64),Z7733,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3510,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1117,Z4599,Z1117,Z1117⟩,⟨Z1789,Z5858,Z1789,Z1789⟩,⟨(R u49 Z2530 49),(R Z7319 u64 64),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u72 Z285 72),Z3722,(R u72 Z285 72),(R u72 Z285 72)⟩,⟨Z1242,Z4989,Z1242,Z1242⟩,⟨Z1940,Z6432,Z1940,Z1940⟩,⟨Z2779,Z7534,Z2779,Z2779⟩⟩,⟨⟨(R u106 (R u78 Z503 78) 106),Z4064,(R u106 (R u78 Z503 78) 106),(R u106 (R u78 Z503 78) 106)⟩,⟨Z1409,Z5468,Z1409,Z1409⟩,⟨(R Z2107 u42 42),Z6752,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u49 Z2895 49),Z7641,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R (R u78 (R Z722 u77 77) 78) u110 110),Z4403,(R (R u78 (R Z722 u77 77) 78) u110 110),(R (R u78 (R Z722 u77 77) 78) u110 110)⟩,⟨(R u93 Z1533 93),Z5649,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u45 Z2297 45),Z6951,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3237,(R Z7776 u52 52),Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3568,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1140,Z4687,Z1140,Z1140⟩,⟨Z1827,(R Z6008 u52 52),Z1827,Z1827⟩,⟨(R u49 Z2587 49),(R Z7377 u52 52),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u103 (R u72 Z336 72) 103),Z3765,(R u103 (R u72 Z336 72) 103),(R u103 (R u72 Z336 72) 103)⟩,⟨Z1309,Z5011,Z1309,Z1309⟩,⟨(R Z1976 u110 110),(R Z6492 u64 64),(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u103 Z2816 103),(R Z7554 u52 52),(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨Z558,Z4088,Z558,Z558⟩,⟨(R u20 Z1427 20),Z5505,(R u20 Z1427 20),(R u20 Z1427 20)⟩,⟨(R (R u106 Z2187 106) u110 110),(R Z6812 u52 52),(R (R u106 Z2187 106) u110 110),(R (R u106 Z2187 106) u110 110)⟩,⟨(R u60 Z3005 60),(R Z7673 u52 52),(R u60 Z3005 60),(R u60 Z3005 60)⟩⟩,⟨⟨Z900,Z4454,Z900,Z900⟩,⟨(R u93 Z1581 93),Z5700,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2382,(R (R Z7026 u52 52) u64 64),Z2382,Z2382⟩,⟨Z3304,(R Z7829 u64 64),Z3304,Z3304⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3617,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1180,Z4719,Z1180,Z1180⟩,⟨Z1853,Z6156,Z1853,Z1853⟩,⟨(R (R Z2676 u84 84) u124 124),Z7501,(R (R Z2676 u84 84) u124 124),(R (R Z2676 u84 84) u124 124)⟩⟩,⟨⟨(R (R u72 Z403 72) u80 80),Z3827,(R (R u72 Z403 72) u80 80),(R (R u72 Z403 72) u80 80)⟩,⟨Z1348,Z5047,Z1348,Z1348⟩,⟨(R u103 Z2029 103),Z6556,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨Z2844,(R Z7577 u64 64),Z2844,Z2844⟩⟩,⟨⟨Z574,Z4315,Z574,Z574⟩,⟨(R (R Z1465 u84 84) u124 124),Z5550,(R (R Z1465 u84 84) u124 124),(R (R Z1465 u84 84) u124 124)⟩,⟨Z2223,Z6834,Z2223,Z2223⟩,⟨(R u60 Z3055 60),Z7697,(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨(R Z985 u84 84),Z4512,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R Z1653 u80 80),Z5739,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨Z2466,(R Z7094 u64 64),Z2466,Z2466⟩,Z3333⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3427,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u93 Z1076 93),Z4556,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R Z1737 u42 42),Z5788,(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u113 Z2512 113),Z7307,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3671,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u20 Z1212 20),Z4973,(R u20 Z1212 20),(R u20 Z1212 20)⟩,⟨(R u109 (R u103 Z1899 103) 109),Z6384,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨Z2754,Z7522,Z2754,Z2754⟩⟩,⟨⟨Z488,Z3877,Z488,Z488⟩,⟨Z1389,Z5445,Z1389,Z1389⟩,⟨(R u103 (R u72 Z2065 72) 103),(R Z6652 u64 64),(R u103 (R u72 Z2065 72) 103),(R u103 (R u72 Z2065 72) 103)⟩,⟨Z2881,(R (R Z7622 u52 52) u64 64),Z2881,Z2881⟩⟩,⟨⟨Z611,Z4362,Z611,Z611⟩,⟨(R u29 Z1501 29),Z5620,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R Z2264 u42 42),(R Z6869 u52 52),(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨Z3183,(R Z7740 u64 64),Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3528,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1121,Z4606,Z1121,Z1121⟩,⟨(R u103 Z1798 103),Z5865,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u113 Z2550 113),Z7332,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u72 Z289 72),Z3732,(R u72 Z289 72),(R u72 Z289 72)⟩,⟨Z1254,Z4993,Z1254,Z1254⟩,⟨Z1947,(R Z6448 u64 64),Z1947,Z1947⟩,⟨Z2783,Z7539,Z2783,Z2783⟩⟩,⟨⟨(R u15 Z519 15),Z4071,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1413,Z5475,Z1413,Z1413⟩,⟨(R u109 Z2122 109),Z6795,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u113 Z2934 113),(R Z7651 u64 64),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u16 (R u15 Z784 15) 16),Z4422,(R u16 (R u15 Z784 15) 16),(R u16 (R u15 Z784 15) 16)⟩,⟨Z1553,Z5658,Z1553,Z1553⟩,⟨(R u45 Z2307 45),Z6955,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z3246,Z7789,Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3577,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1145,Z4695,Z1145,Z1145⟩,⟨Z1836,(R Z6028 u64 64),Z1836,Z1836⟩,⟨(R u49 Z2591 49),(R Z7397 u64 64),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u72 Z382 72),Z3773,(R u72 Z382 72),(R u72 Z382 72)⟩,⟨Z1323,Z5017,Z1323,Z1323⟩,⟨(R u103 Z2010 103),Z6508,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨Z2820,(R Z7560 u64 64),Z2820,Z2820⟩⟩,⟨⟨Z562,Z4102,Z562,Z562⟩,⟨(R u60 (R u20 Z1431 20) 60),Z5521,(R u60 (R u20 Z1431 20) 60),(R u60 (R u20 Z1431 20) 60)⟩,⟨Z2198,Z6818,Z2198,Z2198⟩,⟨Z3018,Z7679,Z3018,Z3018⟩⟩,⟨⟨(R Z930 u84 84),Z4467,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R u93 Z1594 93),Z5708,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u45 Z2394 45),Z7082,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨(R Z3311 u124 124),Z7844,(R Z3311 u124 124),(R Z3311 u124 124)⟩⟩⟩,⟨⟨⟨Z141,Z3633,Z141,Z141⟩,⟨Z1187,Z4952,Z1187,Z1187⟩,⟨Z1857,Z6188,Z1857,Z1857⟩,⟨(R (R Z2680 u84 84) u124 124),Z7505,(R (R Z2680 u84 84) u124 124),(R (R Z2680 u84 84) u124 124)⟩⟩,⟨⟨(R u1 Z408 1),Z3831,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1355,Z5053,Z1355,Z1355⟩,⟨Z2044,Z6576,Z2044,Z2044⟩,⟨(R (R Z2862 u52 52) u64 64),(R Z7582 u52 52),(R (R Z2862 u52 52) u64 64),(R (R Z2862 u52 52) u64 64)⟩⟩,⟨⟨(R u16 Z578 16),Z4322,(R u16 Z578 16),(R u16 Z578 16)⟩,⟨(R u29 Z1473 29),Z5576,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2232,Z6841,Z2232,Z2232⟩,⟨(R (R u60 (R Z3073 u52 52) 60) u64 64),(R Z7706 u52 52),(R (R u60 (R Z3073 u52 52) 60) u64 64),(R (R u60 (R Z3073 u52 52) 60) u64 64)⟩⟩,⟨⟨(R u20 Z991 20),Z4518,(R u20 Z991 20),(R u20 Z991 20)⟩,⟨(R Z1657 u80 80),Z5745,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R Z2482 u110 110),(R Z7146 u52 52),(R Z2482 u110 110),(R Z2482 u110 110)⟩,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3375,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u20 Z1000 20),Z4533,(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5756,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2490 49),Z7207,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R u72 Z174 72),Z3642,(R u72 Z174 72),(R u72 Z174 72)⟩,⟨Z1197,Z4957,Z1197,Z1197⟩,⟨Z1862,Z6240,Z1862,Z1862⟩,⟨(R u113 Z2714 113),Z7510,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u65 Z441 65),Z3860,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1360,Z5426,Z1360,Z1360⟩,⟨(R (R Z2054 u8 8) u39 39),Z6596,(R (R Z2054 u8 8) u39 39),(R (R Z2054 u8 8) u39 39)⟩,⟨Z2868,(R Z7591 u52 52),Z2868,Z2868⟩⟩,⟨⟨(R u16 Z584 16),Z4334,(R u16 Z584 16),(R u16 Z584 16)⟩,⟨(R u93 Z1485 93),Z5589,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2239,(R Z6850 u52 52),Z2239,Z2239⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z7718 u52 52),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3495,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1095,Z4572,Z1095,Z1095⟩,⟨(R u106 Z1755 106),Z5810,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u113 Z2517 113),Z7312,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R Z270 u8 8),Z3690,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1229,Z4979,Z1229,Z1229⟩,⟨(R u109 Z1917 109),Z6404,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2770,Z7527,Z2770,Z2770⟩⟩,⟨⟨(R u78 Z496 78),Z3882,(R u78 Z496 78),(R u78 Z496 78)⟩,⟨Z1395,Z5458,Z1395,Z1395⟩,⟨Z2070,(R (R Z6672 u52 52) u64 64),Z2070,Z2070⟩,⟨Z2886,(R Z7631 u64 64),Z2886,Z2886⟩⟩,⟨⟨(R Z616 u80 80),Z4368,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u29 Z1509 29),Z5639,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨Z2275,(R Z6877 u64 64),Z2275,Z2275⟩,⟨(R Z3207 u110 110),(R Z7753 u64 64),(R Z3207 u110 110),(R Z3207 u110 110)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3536,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1131,Z4616,Z1131,Z1131⟩,⟨Z1815,Z5980,Z1815,Z1815⟩,⟨(R u113 Z2555 113),Z7345,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u15 Z314 15),Z3739,(R u15 Z314 15),(R u15 Z314 15)⟩,⟨Z1278,Z5001,Z1278,Z1278⟩,⟨Z1962,Z6464,Z1962,Z1962⟩,⟨Z2796,Z7544,Z2796,Z2796⟩⟩,⟨⟨Z536,Z4078,Z536,Z536⟩,⟨(R u20 Z1418 20),Z5495,(R u20 Z1418 20),(R u20 Z1418 20)⟩,⟨(R u106 Z2176 106),Z6803,(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨Z2964,Z7660,Z2964,Z2964⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4435,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1564 29),Z5667,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2322 109),(R Z6970 u64 64),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3263,(R Z7804 u52 52),Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3593,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1155,Z4706,Z1155,Z1155⟩,⟨Z1846,Z6068,Z1846,Z1846⟩,⟨(R u113 Z2612 113),Z7493,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u72 Z391 72),Z3818,(R u72 Z391 72),(R u72 Z391 72)⟩,⟨Z1330,Z5025,Z1330,Z1330⟩,⟨(R u103 Z2021 103),Z6528,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u103 Z2830 103),Z7568,(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨Z567,Z4114,Z567,Z567⟩,⟨Z1445,Z5536,Z1445,Z1445⟩,⟨Z2211,Z6824,Z2211,Z2211⟩,⟨Z3043,(R Z7686 u64 64),Z3043,Z3043⟩⟩,⟨⟨Z936,Z4492,Z936,Z936⟩,⟨Z1637,Z5716,Z1637,Z1637⟩,⟨(R u109 Z2411 109),Z7087,(R u109 Z2411 109),(R u109 Z2411 109)⟩,(R Z3316 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3384,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R u20 Z1011 20) u52 52),Z4539,(R (R u20 Z1011 20) u52 52),(R (R u20 Z1011 20) u52 52)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5774,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2505 49),Z7231,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u72 Z185 72),Z3649,(R u72 Z185 72),(R u72 Z185 72)⟩,⟨Z1201,Z4964,Z1201,Z1201⟩,⟨Z1866,Z6351,Z1866,Z1866⟩,⟨Z2734,Z7514,Z2734,Z2734⟩⟩,⟨⟨Z459,Z3864,Z459,Z459⟩,⟨Z1380,Z5434,Z1380,Z1380⟩,⟨(R u103 Z2058 103),Z6620,(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨Z2873,(R Z7606 u52 52),Z2873,Z2873⟩⟩,⟨⟨Z594,Z4347,Z594,Z594⟩,⟨(R u93 Z1490 93),Z5602,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u60 Z2248 60),(R Z6857 u52 52),(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7725,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3503,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1111,Z4587,Z1111,Z1111⟩,⟨(R Z1786 u39 39),Z5853,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨Z2522,Z7316,Z2522,Z2522⟩⟩,⟨⟨(R u72 Z277 72),Z3716,(R u72 Z277 72),(R u72 Z277 72)⟩,⟨Z1236,Z4985,Z1236,Z1236⟩,⟨Z1934,Z6420,Z1934,Z1934⟩,⟨Z2775,Z7531,Z2775,Z2775⟩⟩,⟨⟨(R u106 Z500 106),Z3886,(R u106 Z500 106),(R u106 Z500 106)⟩,⟨Z1406,Z5463,Z1406,Z1406⟩,⟨(R u72 Z2074 72),(R Z6712 u64 64),(R u72 Z2074 72),(R u72 Z2074 72)⟩,⟨Z2891,(R Z7637 u52 52),Z2891,Z2891⟩⟩,⟨⟨(R (R (R u78 (R Z719 u77 77) 78) u80 80) u110 110),Z4384,(R (R (R u78 (R Z719 u77 77) 78) u80 80) u110 110),(R (R (R u78 (R Z719 u77 77) 78) u80 80) u110 110)⟩,⟨(R u93 Z1530 93),Z5645,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u106 Z2283 106),Z6948,(R u106 Z2283 106),(R u106 Z2283 106)⟩,⟨(R Z3233 u64 64),Z7769,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3563,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1136,Z4675,Z1136,Z1136⟩,⟨Z1822,Z5996,Z1822,Z1822⟩,⟨Z2574,(R Z7356 u52 52),Z2574,Z2574⟩⟩,⟨⟨(R u103 (R u72 Z330 72) 103),Z3761,(R u103 (R u72 Z330 72) 103),(R u103 (R u72 Z330 72) 103)⟩,⟨(R u93 Z1293 93),Z5007,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R Z1972 u110 110),Z6480,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R Z2810 u39 39),Z7550,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨Z547,Z4084,Z547,Z547⟩,⟨(R u60 Z1423 60),Z5501,(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R (R u106 Z2183 106) u110 110),Z6808,(R (R u106 Z2183 106) u110 110),(R (R u106 Z2183 106) u110 110)⟩,⟨(R Z2994 u124 124),(R Z7667 u52 52),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨Z883,Z4450,Z883,Z883⟩,⟨(R u29 Z1568 29),Z5693,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u45 Z2331 45),(R Z7010 u52 52),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3298,(R Z7818 u52 52),Z3298,Z3298⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3613,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1170,Z4715,Z1170,Z1170⟩,⟨Z1850,Z6124,Z1850,Z1850⟩,⟨(R u113 Z2616 113),Z7497,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R (R u72 Z400 72) u80 80),Z3824,(R (R u72 Z400 72) u80 80),(R (R u72 Z400 72) u80 80)⟩,⟨Z1343,Z5043,Z1343,Z1343⟩,⟨(R u103 Z2026 103),Z6544,(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨Z2835,Z7573,Z2835,Z2835⟩⟩,⟨⟨(R u16 Z571 16),Z4119,(R u16 Z571 16),(R u16 Z571 16)⟩,⟨(R Z1462 u124 124),Z5545,(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨Z2219,Z6830,Z2219,Z2219⟩,⟨(R Z3048 u124 124),(R Z7691 u52 52),(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩,⟨⟨Z980,Z4498,Z980,Z980⟩,⟨Z1645,Z5723,Z1645,Z1645⟩,⟨Z2435,Z7091,Z2435,Z2435⟩,Z3325⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3417,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1042,Z4550,Z1042,Z1042⟩,⟨(R Z1734 u42 42),Z5782,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u113 Z2509 113),(R Z7278 u52 52),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3656,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u20 Z1206 20),Z4968,(R u20 Z1206 20),(R u20 Z1206 20)⟩,⟨Z1870,Z6364,Z1870,Z1870⟩,⟨Z2750,Z7518,Z2750,Z2750⟩⟩,⟨⟨(R Z483 u42 42),Z3874,(R Z483 u42 42),(R Z483 u42 42)⟩,⟨Z1384,Z5441,Z1384,Z1384⟩,⟨(R u103 Z2062 103),Z6636,(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨Z2878,(R Z7612 u52 52),Z2878,Z2878⟩⟩,⟨⟨Z605,Z4354,Z605,Z605⟩,⟨(R u93 Z1497 93),Z5607,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u60 Z2259 60),Z6864,(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨(R Z3180 u64 64),Z7734,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3512,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1118,Z4602,Z1118,Z1118⟩,⟨(R Z1791 u39 39),Z5859,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u49 Z2531 49),Z7320,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u72 Z286 72),Z3724,(R u72 Z286 72),(R u72 Z286 72)⟩,⟨(R u72 Z1243 72),Z4990,(R u72 Z1243 72),(R u72 Z1243 72)⟩,⟨Z1943,Z6436,Z1943,Z1943⟩,⟨Z2780,Z7536,Z2780,Z2780⟩⟩,⟨⟨(R u106 (R u78 Z504 78) 106),Z4066,(R u106 (R u78 Z504 78) 106),(R u106 (R u78 Z504 78) 106)⟩,⟨Z1410,Z5469,Z1410,Z1410⟩,⟨(R u109 (R u106 Z2110 106) 109),Z6770,(R u109 (R u106 Z2110 106) 109),(R u109 (R u106 Z2110 106) 109)⟩,⟨(R u113 Z2921 113),(R Z7642 u64 64),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u16 (R u15 Z729 15) 16),Z4404,(R u16 (R u15 Z729 15) 16),(R u16 (R u15 Z729 15) 16)⟩,⟨(R u93 (R u78 Z1534 78) 93),Z5652,(R u93 (R u78 Z1534 78) 93),(R u93 (R u78 Z1534 78) 93)⟩,⟨(R u45 Z2298 45),Z6952,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3242,(R Z7781 u64 64),Z3242,Z3242⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3572,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1142,Z4691,Z1142,Z1142⟩,⟨Z1829,Z6012,Z1829,Z1829⟩,⟨(R u49 Z2588 49),(R Z7383 u52 52),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u103 Z342 103),Z3767,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1311,Z5012,Z1311,Z1311⟩,⟨(R u103 Z2004 103),Z6496,(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨Z2817,(R Z7555 u52 52),Z2817,Z2817⟩⟩,⟨⟨(R Z559 u79 79),Z4099,(R Z559 u79 79),(R Z559 u79 79)⟩,⟨(R u60 (R u20 Z1428 20) 60),Z5508,(R u60 (R u20 Z1428 20) 60),(R u60 (R u20 Z1428 20) 60)⟩,⟨(R (R u106 Z2188 106) u110 110),Z6813,(R (R u106 Z2188 106) u110 110),(R (R u106 Z2188 106) u110 110)⟩,⟨(R u60 Z3006 60),(R Z7674 u52 52),(R u60 Z3006 60),(R u60 Z3006 60)⟩⟩,⟨⟨Z901,Z4462,Z901,Z901⟩,⟨(R u93 Z1583 93),Z5701,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u45 Z2383 45),Z7029,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3305,(R Z7833 u52 52),Z3305,Z3305⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3619,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1181,Z4730,Z1181,Z1181⟩,⟨Z1854,Z6164,Z1854,Z1854⟩,⟨(R Z2677 u84 84),Z7502,(R Z2677 u84 84),(R Z2677 u84 84)⟩⟩,⟨⟨(R (R u72 Z404 72) u80 80),Z3828,(R (R u72 Z404 72) u80 80),(R (R u72 Z404 72) u80 80)⟩,⟨Z1349,Z5049,Z1349,Z1349⟩,⟨Z2030,Z6560,Z2030,Z2030⟩,⟨Z2850,Z7578,Z2850,Z2850⟩⟩,⟨⟨Z575,Z4316,Z575,Z575⟩,⟨(R u29 Z1468 29),Z5554,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2224,(R Z6838 u64 64),Z2224,Z2224⟩,⟨(R u60 Z3056 60),(R Z7699 u52 52),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨(R Z986 u84 84),Z4514,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1654,Z5741,Z1654,Z1654⟩,⟨Z2467,Z7107,Z2467,Z2467⟩,Z3335⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3434,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u93 Z1077 93),Z4566,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u106 Z1749 106),Z5803,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u113 Z2513 113),Z7308,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3672,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u20 Z1214 20),Z4974,(R u20 Z1214 20),(R u20 Z1214 20)⟩,⟨(R u109 Z1905 109),Z6388,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2757,Z7523,Z2757,Z2757⟩⟩,⟨⟨(R u106 Z489 106),Z3878,(R u106 Z489 106),(R u106 Z489 106)⟩,⟨Z1390,Z5449,Z1390,Z1390⟩,⟨(R u103 (R u72 Z2066 72) 103),(R Z6656 u52 52),(R u103 (R u72 Z2066 72) 103),(R u103 (R u72 Z2066 72) 103)⟩,⟨Z2882,Z7625,Z2882,Z2882⟩⟩,⟨⟨(R Z612 u80 80),Z4363,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u29 Z1502 29),Z5621,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u106 Z2269 106),(R (R Z6873 u52 52) u64 64),(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨Z3195,Z7741,Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3530,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1122,Z4607,Z1122,Z1122⟩,⟨Z1800,Z5868,Z1800,Z1800⟩,⟨(R u113 Z2551 113),Z7336,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u78 Z290 78),Z3733,(R u78 Z290 78),(R u78 Z290 78)⟩,⟨(R u29 Z1255 29),Z4996,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1948,Z6451,Z1948,Z1948⟩,⟨Z2784,(R Z7540 u52 52),Z2784,Z2784⟩⟩,⟨⟨Z522,Z4072,Z522,Z522⟩,⟨Z1414,Z5476,Z1414,Z1414⟩,⟨(R u106 Z2164 106),Z6798,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u113 Z2939 113),Z7652,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u16 (R u15 Z787 15) 16),Z4426,(R u16 (R u15 Z787 15) 16),(R u16 (R u15 Z787 15) 16)⟩,⟨(R u29 Z1554 29),Z5659,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u45 (R Z2312 u13 13) 45),Z6957,(R u45 (R Z2312 u13 13) 45),(R u45 (R Z2312 u13 13) 45)⟩,⟨Z3258,(R Z7796 u64 64),Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3578,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1146,Z4696,Z1146,Z1146⟩,⟨(R Z1839 u52 52),Z6036,(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨(R u113 Z2602 113),Z7489,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u72 Z383 72),Z3774,(R u72 Z383 72),(R u72 Z383 72)⟩,⟨Z1325,Z5019,Z1325,Z1325⟩,⟨(R u103 Z2011 103),(R Z6512 u52 52),(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨(R u103 Z2821 103),(R Z7563 u64 64),(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩,⟨⟨(R Z563 u79 79),Z4103,(R Z563 u79 79),(R Z563 u79 79)⟩,⟨(R u60 Z1432 60),Z5526,(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨Z2199,Z6819,Z2199,Z2199⟩,⟨Z3025,Z7680,Z3025,Z3025⟩⟩,⟨⟨(R Z931 u84 84),Z4470,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R Z1604 u79 79),Z5711,(R Z1604 u79 79),(R Z1604 u79 79)⟩,⟨(R u45 (R u15 Z2395 15) 45),Z7083,(R u45 (R u15 Z2395 15) 45),(R u45 (R u15 Z2395 15) 45)⟩,⟨(R Z3312 u124 124),Z7846,(R Z3312 u124 124),(R Z3312 u124 124)⟩⟩⟩,⟨⟨⟨(R u20 Z155 20),Z3635,(R u20 Z155 20),(R u20 Z155 20)⟩,⟨Z1192,Z4953,Z1192,Z1192⟩,⟨Z1858,Z6200,Z1858,Z1858⟩,⟨Z2681,(R Z7506 u52 52),Z2681,Z2681⟩⟩,⟨⟨(R u1 Z420 1),Z3854,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1356,Z5056,Z1356,Z1356⟩,⟨Z2047,(R Z6580 u52 52),Z2047,Z2047⟩,⟨(R Z2864 u64 64),Z7583,(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨Z579,Z4326,Z579,Z579⟩,⟨(R u29 Z1474 29),Z5577,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2235,(R Z6842 u52 52),Z2235,Z2235⟩,⟨(R (R u60 (R Z3074 u52 52) 60) u64 64),Z7707,(R (R u60 (R Z3074 u52 52) 60) u64 64),(R (R u60 (R Z3074 u52 52) 60) u64 64)⟩⟩,⟨⟨(R u20 Z992 20),Z4519,(R u20 Z992 20),(R u20 Z992 20)⟩,⟨(R Z1658 u80 80),Z5746,(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R (R Z2483 u80 80) u110 110),(R Z7152 u52 52),(R (R Z2483 u80 80) u110 110),(R (R Z2483 u80 80) u110 110)⟩,Z3353⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3376,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u20 Z1001 20),Z4535,(R u20 Z1001 20),(R u20 Z1001 20)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5757,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2492 49),(R Z7209 u52 52),(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨(R u72 Z178 72),Z3644,(R u72 Z178 72),(R u72 Z178 72)⟩,⟨Z1198,Z4960,Z1198,Z1198⟩,⟨Z1863,Z6260,Z1863,Z1863⟩,⟨(R u113 Z2719 113),(R Z7511 u64 64),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u65 Z446 65),Z3861,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1368,Z5427,Z1368,Z1368⟩,⟨(R (R Z2055 u8 8) u39 39),(R Z6600 u64 64),(R (R Z2055 u8 8) u39 39),(R (R Z2055 u8 8) u39 39)⟩,⟨Z2870,Z7592,Z2870,Z2870⟩⟩,⟨⟨Z585,Z4335,Z585,Z585⟩,⟨(R u93 Z1486 93),Z5593,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2240,Z6851,Z2240,Z2240⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z7721 u52 52),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3498,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1096,Z4575,Z1096,Z1096⟩,⟨(R u106 Z1756 106),Z5812,(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R u113 Z2518 113),Z7313,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R (R Z273 u8 8) u14 14),Z3691,(R (R Z273 u8 8) u14 14),(R (R Z273 u8 8) u14 14)⟩,⟨(R u72 Z1230 72),Z4980,(R u72 Z1230 72),(R u72 Z1230 72)⟩,⟨Z1924,Z6408,Z1924,Z1924⟩,⟨Z2771,Z7528,Z2771,Z2771⟩⟩,⟨⟨(R u78 Z497 78),Z3883,(R u78 Z497 78),(R u78 Z497 78)⟩,⟨Z1396,Z5459,Z1396,Z1396⟩,⟨(R u72 Z2071 72),Z6680,(R u72 Z2071 72),(R u72 Z2071 72)⟩,⟨Z2887,Z7633,Z2887,Z2887⟩⟩,⟨⟨(R Z617 u80 80),Z4370,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u93 Z1527 93),Z5641,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨Z2277,(R Z6880 u64 64),Z2277,Z2277⟩,⟨(R Z3208 u110 110),(R Z7754 u52 52),(R Z3208 u110 110),(R Z3208 u110 110)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3540,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1133,Z4618,Z1133,Z1133⟩,⟨Z1818,Z5984,Z1818,Z1818⟩,⟨(R u113 Z2556 113),(R Z7347 u52 52),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u15 Z317 15),Z3756,(R u15 Z317 15),(R u15 Z317 15)⟩,⟨(R u93 Z1281 93),Z5002,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1963,Z6468,Z1963,Z1963⟩,⟨Z2802,(R Z7545 u64 64),Z2802,Z2802⟩⟩,⟨⟨Z541,Z4079,Z541,Z541⟩,⟨(R u60 Z1420 60),Z5497,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u106 Z2177 106),(R Z6805 u64 64),(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R u106 Z2978 106),(R Z7661 u52 52),(R u106 Z2978 106),(R u106 Z2978 106)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4446,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 (R u15 Z1565 15) 29),Z5670,(R u29 (R u15 Z1565 15) 29),(R u29 (R u15 Z1565 15) 29)⟩,⟨(R u109 Z2323 109),Z6975,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3292,(R (R Z7807 u52 52) u64 64),Z3292,Z3292⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3594,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1158,Z4707,Z1158,Z1158⟩,⟨Z1847,(R Z6080 u52 52),Z1847,Z1847⟩,⟨(R u113 Z2613 113),Z7494,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u72 Z392 72),Z3820,(R u72 Z392 72),(R u72 Z392 72)⟩,⟨Z1331,Z5027,Z1331,Z1331⟩,⟨(R u103 Z2022 103),(R Z6532 u64 64),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2831,Z7570,Z2831,Z2831⟩⟩,⟨⟨Z568,Z4115,Z568,Z568⟩,⟨Z1451,Z5537,Z1451,Z1451⟩,⟨Z2212,Z6826,Z2212,Z2212⟩,⟨Z3044,(R Z7687 u64 64),Z3044,Z3044⟩⟩,⟨⟨(R u20 Z941 20),Z4494,(R u20 Z941 20),(R u20 Z941 20)⟩,⟨Z1639,Z5719,Z1639,Z1639⟩,⟨(R u109 (R u103 Z2419 103) 109),Z7088,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,Z3317⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3385,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R u20 Z1013 20) u52 52),Z4546,(R (R u20 Z1013 20) u52 52),(R (R u20 Z1013 20) u52 52)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5775,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2506 113),Z7240,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R Z191 u84 84),Z3651,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨(R u20 Z1202 20),Z4965,(R u20 Z1202 20),(R u20 Z1202 20)⟩,⟨Z1867,Z6352,Z1867,Z1867⟩,⟨Z2736,Z7515,Z2736,Z2736⟩⟩,⟨⟨(R Z480 u14 14),Z3866,(R Z480 u14 14),(R Z480 u14 14)⟩,⟨Z1381,Z5437,Z1381,Z1381⟩,⟨(R u103 Z2059 103),Z6624,(R u103 Z2059 103),(R u103 Z2059 103)⟩,⟨Z2875,Z7607,Z2875,Z2875⟩⟩,⟨⟨Z599,Z4350,Z599,Z599⟩,⟨(R u93 Z1492 93),Z5603,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u60 Z2250 60),Z6858,(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7726 u64 64),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3505,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1114,Z4588,Z1114,Z1114⟩,⟨(R Z1787 u39 39),Z5855,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u49 Z2527 49),Z7317,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u78 Z282 78),Z3718,(R u78 Z282 78),(R u78 Z282 78)⟩,⟨(R u72 Z1237 72),Z4986,(R u72 Z1237 72),(R u72 Z1237 72)⟩,⟨Z1936,Z6424,Z1936,Z1936⟩,⟨Z2776,Z7532,Z2776,Z2776⟩⟩,⟨⟨(R u106 Z501 106),Z4062,(R u106 Z501 106),(R u106 Z501 106)⟩,⟨Z1407,Z5464,Z1407,Z1407⟩,⟨(R u72 Z2075 72),(R Z6730 u64 64),(R u72 Z2075 72),(R u72 Z2075 72)⟩,⟨Z2892,Z7638,Z2892,Z2892⟩⟩,⟨⟨(R (R (R u78 (R Z720 u77 77) 78) u80 80) u110 110),Z4388,(R (R (R u78 (R Z720 u77 77) 78) u80 80) u110 110),(R (R (R u78 (R Z720 u77 77) 78) u80 80) u110 110)⟩,⟨(R u93 Z1531 93),Z5646,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨Z2286,Z6949,Z2286,Z2286⟩,⟨(R Z3234 u64 64),(R Z7770 u52 52),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3564,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1137,Z4679,Z1137,Z1137⟩,⟨Z1823,Z6000,Z1823,Z1823⟩,⟨Z2575,(R Z7364 u52 52),Z2575,Z2575⟩⟩,⟨⟨(R u72 Z332 72),Z3762,(R u72 Z332 72),(R u72 Z332 72)⟩,⟨Z1304,Z5008,Z1304,Z1304⟩,⟨(R Z1974 u110 110),Z6484,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R Z2812 u39 39),(R Z7552 u52 52),(R Z2812 u39 39),(R Z2812 u39 39)⟩⟩,⟨⟨Z548,Z4086,Z548,Z548⟩,⟨(R u20 Z1424 20),Z5502,(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨(R (R u106 Z2184 106) u110 110),Z6810,(R (R u106 Z2184 106) u110 110),(R (R u106 Z2184 106) u110 110)⟩,⟨Z2999,Z7668,Z2999,Z2999⟩⟩,⟨⟨(R u20 Z894 20),Z4451,(R u20 Z894 20),(R u20 Z894 20)⟩,⟨(R u29 (R u15 Z1569 15) 29),Z5694,(R u29 (R u15 Z1569 15) 29),(R u29 (R u15 Z1569 15) 29)⟩,⟨(R u45 Z2332 45),(R Z7016 u52 52),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3299,Z7825,Z3299,Z3299⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3614,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1172,Z4716,Z1172,Z1172⟩,⟨Z1851,Z6136,Z1851,Z1851⟩,⟨(R u113 Z2617 113),Z7498,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R (R u72 Z401 72) u80 80),Z3825,(R (R u72 Z401 72) u80 80),(R (R u72 Z401 72) u80 80)⟩,⟨Z1344,Z5045,Z1344,Z1344⟩,⟨(R u103 Z2027 103),(R Z6548 u52 52),(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨Z2840,Z7575,Z2840,Z2840⟩⟩,⟨⟨(R u16 Z572 16),Z4120,(R u16 Z572 16),(R u16 Z572 16)⟩,⟨(R (R Z1463 u84 84) u124 124),Z5546,(R (R Z1463 u84 84) u124 124),(R (R Z1463 u84 84) u124 124)⟩,⟨Z2220,Z6831,Z2220,Z2220⟩,⟨(R Z3049 u124 124),Z7692,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨(R Z983 u84 84),Z4506,(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1647,Z5724,Z1647,Z1647⟩,⟨(R u16 Z2453 16),Z7092,(R u16 Z2453 16),(R u16 Z2453 16)⟩,Z3326⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3422,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u29 Z1044 29),Z4551,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1735,Z5784,Z1735,Z1735⟩,⟨(R u113 Z2510 113),Z7285,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3658,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u20 Z1208 20),Z4969,(R u20 Z1208 20),(R u20 Z1208 20)⟩,⟨Z1871,Z6372,Z1871,Z1871⟩,⟨Z2751,Z7520,Z2751,Z2751⟩⟩,⟨⟨(R (R Z485 u14 14) u42 42),Z3875,(R (R Z485 u14 14) u42 42),(R (R Z485 u14 14) u42 42)⟩,⟨Z1385,Z5442,Z1385,Z1385⟩,⟨(R u103 (R u72 Z2063 72) 103),Z6644,(R u103 (R u72 Z2063 72) 103),(R u103 (R u72 Z2063 72) 103)⟩,⟨Z2879,Z7613,Z2879,Z2879⟩⟩,⟨⟨Z606,Z4355,Z606,Z606⟩,⟨(R u93 (R Z1499 u77 77) 93),Z5612,(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,⟨(R u60 Z2261 60),Z6865,(R u60 Z2261 60),(R u60 Z2261 60)⟩,⟨(R Z3181 u64 64),(R Z7735 u52 52),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3515,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1119,Z4603,Z1119,Z1119⟩,⟨(R u103 Z1796 103),Z5862,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u49 Z2532 49),Z7327,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u78 (R u72 Z287 72) 78),Z3725,(R u78 (R u72 Z287 72) 78),(R u78 (R u72 Z287 72) 78)⟩,⟨(R u72 Z1247 72),Z4991,(R u72 Z1247 72),(R u72 Z1247 72)⟩,⟨Z1945,Z6440,Z1945,Z1945⟩,⟨Z2781,Z7537,Z2781,Z2781⟩⟩,⟨⟨Z512,Z4068,Z512,Z512⟩,⟨Z1411,Z5471,Z1411,Z1411⟩,⟨(R u109 (R u106 Z2115 106) 109),Z6774,(R u109 (R u106 Z2115 106) 109),(R u109 (R u106 Z2115 106) 109)⟩,⟨(R u113 Z2928 113),Z7645,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u15 (R Z750 u13 13) 15),Z4414,(R u15 (R Z750 u13 13) 15),(R u15 (R Z750 u13 13) 15)⟩,⟨(R u93 Z1535 93),Z5654,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u45 Z2299 45),(R Z6953 u52 52),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3243,(R Z7782 u52 52),Z3243,Z3243⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3574,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1143,Z4692,Z1143,Z1143⟩,⟨Z1831,Z6016,Z1831,Z1831⟩,⟨(R u49 Z2589 49),Z7390,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u103 Z345 103),Z3769,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1315,Z5015,Z1315,Z1315⟩,⟨(R u103 Z2006 103),Z6500,(R u103 Z2006 103),(R u103 Z2006 103)⟩,⟨Z2818,(R (R Z7556 u52 52) u64 64),Z2818,Z2818⟩⟩,⟨⟨(R Z560 u79 79),Z4100,(R Z560 u79 79),(R Z560 u79 79)⟩,⟨(R u60 Z1429 60),Z5510,(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨Z2189,Z6815,Z2189,Z2189⟩,⟨(R u60 Z3007 60),(R Z7675 u52 52),(R u60 Z3007 60),(R u60 Z3007 60)⟩⟩,⟨⟨Z908,Z4463,Z908,Z908⟩,⟨(R u93 Z1590 93),Z5703,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u45 Z2385 45),Z7039,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3306,(R Z7835 u52 52),Z3306,Z3306⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3620,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1184,Z4731,Z1184,Z1184⟩,⟨Z1855,(R Z6168 u64 64),Z1855,Z1855⟩,⟨(R (R Z2678 u84 84) u124 124),Z7503,(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩⟩,⟨⟨(R (R u72 Z405 72) u80 80),Z3829,(R (R u72 Z405 72) u80 80),(R (R u72 Z405 72) u80 80)⟩,⟨Z1353,Z5050,Z1353,Z1353⟩,⟨Z2041,(R Z6568 u64 64),Z2041,Z2041⟩,⟨Z2856,Z7580,Z2856,Z2856⟩⟩,⟨⟨(R u16 Z576 16),Z4318,(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R u29 Z1469 29),Z5555,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨Z2225,Z6839,Z2225,Z2225⟩,⟨(R u60 Z3062 60),Z7700,(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨Z988,Z4515,Z988,Z988⟩,⟨(R Z1655 u80 80),Z5742,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨Z2469,(R Z7131 u52 52),Z2469,Z2469⟩,Z3339⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3460,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u93 Z1082 93),Z4567,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1751,Z5805,Z1751,Z1751⟩,⟨(R u113 Z2514 113),Z7309,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R Z244 u77 77),Z3675,(R Z244 u77 77),(R Z244 u77 77)⟩,⟨Z1216,Z4975,Z1216,Z1216⟩,⟨(R u109 Z1906 109),Z6392,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2762,Z7524,Z2762,Z2762⟩⟩,⟨⟨(R u78 Z491 78),Z3879,(R u78 Z491 78),(R u78 Z491 78)⟩,⟨Z1392,Z5450,Z1392,Z1392⟩,⟨Z2067,(R Z6660 u52 52),Z2067,Z2067⟩,⟨Z2883,(R Z7626 u64 64),Z2883,Z2883⟩⟩,⟨⟨(R Z613 u80 80),Z4364,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u29 Z1504 29),Z5623,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u106 Z2270 106),Z6874,(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨Z3197,(R Z7742 u52 52),Z3197,Z3197⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3531,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1124,Z4608,Z1124,Z1124⟩,⟨(R u103 Z1808 103),Z5871,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u113 Z2552 113),Z7338,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u78 Z291 78),Z3735,(R u78 Z291 78),(R u78 Z291 78)⟩,⟨(R u29 Z1260 29),Z4997,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z1949,Z6452,Z1949,Z1949⟩,⟨Z2785,Z7541,Z2785,Z2785⟩⟩,⟨⟨(R u15 Z524 15),Z4074,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R u20 Z1415 20),Z5479,(R u20 Z1415 20),(R u20 Z1415 20)⟩,⟨(R u106 Z2166 106),Z6799,(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨Z2946,Z7653,Z2946,Z2946⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4427,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1555 29),Z5661,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2318 109),(R Z6958 u64 64),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3259,(R Z7797 u52 52),Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3579,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1147,Z4702,Z1147,Z1147⟩,⟨(R Z1842 u52 52),Z6052,(R Z1842 u52 52),(R Z1842 u52 52)⟩,⟨(R u113 Z2603 113),Z7490,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u72 Z385 72),Z3811,(R u72 Z385 72),(R u72 Z385 72)⟩,⟨Z1327,Z5020,Z1327,Z1327⟩,⟨(R u103 Z2015 103),Z6516,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨Z2822,Z7564,Z2822,Z2822⟩⟩,⟨⟨(R Z564 u79 79),Z4104,(R Z564 u79 79),(R Z564 u79 79)⟩,⟨(R u60 (R u20 Z1433 20) 60),Z5527,(R u60 (R u20 Z1433 20) 60),(R u60 (R u20 Z1433 20) 60)⟩,⟨Z2205,Z6821,Z2205,Z2205⟩,⟨Z3037,(R Z7681 u64 64),Z3037,Z3037⟩⟩,⟨⟨(R Z932 u84 84),Z4476,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1606,Z5712,Z1606,Z1606⟩,⟨(R u45 (R u15 Z2398 15) 45),Z7084,(R u45 (R u15 Z2398 15) 45),(R u45 (R u15 Z2398 15) 45)⟩,⟨(R Z3313 u124 124),(R Z7848 u64 64),(R Z3313 u124 124),(R Z3313 u124 124)⟩⟩⟩,⟨⟨⟨(R u20 Z161 20),Z3637,(R u20 Z161 20),(R u20 Z161 20)⟩,⟨Z1193,Z4954,Z1193,Z1193⟩,⟨Z1859,Z6208,Z1859,Z1859⟩,⟨(R u49 Z2682 49),Z7507,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u1 Z426 1),Z3856,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1357,Z5421,Z1357,Z1357⟩,⟨(R Z2051 u39 39),Z6584,(R Z2051 u39 39),(R Z2051 u39 39)⟩,⟨(R (R Z2865 u52 52) u64 64),Z7584,(R (R Z2865 u52 52) u64 64),(R (R Z2865 u52 52) u64 64)⟩⟩,⟨⟨Z580,Z4327,Z580,Z580⟩,⟨(R u29 Z1477 29),Z5579,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2236,(R Z6847 u64 64),Z2236,Z2236⟩,⟨(R (R u60 Z3075 60) u64 64),(R Z7711 u64 64),(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨(R u20 Z994 20),Z4520,(R u20 Z994 20),(R u20 Z994 20)⟩,⟨Z1659,Z5748,Z1659,Z1659⟩,⟨(R (R Z2484 u80 80) u110 110),Z7165,(R (R Z2484 u80 80) u110 110),(R (R Z2484 u80 80) u110 110)⟩,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3380,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u20 Z1003 20),Z4536,(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5759,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2493 49),Z7222,(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨(R u72 Z180 72),Z3645,(R u72 Z180 72),(R u72 Z180 72)⟩,⟨Z1199,Z4961,Z1199,Z1199⟩,⟨Z1864,(R Z6272 u52 52),Z1864,Z1864⟩,⟨(R u113 Z2720 113),Z7512,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u65 Z447 65),Z3862,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1369,Z5432,Z1369,Z1369⟩,⟨(R Z2056 u8 8),Z6604,(R Z2056 u8 8),(R Z2056 u8 8)⟩,⟨Z2871,(R Z7596 u64 64),Z2871,Z2871⟩⟩,⟨⟨Z589,Z4336,Z589,Z589⟩,⟨(R u93 Z1488 93),Z5598,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨Z2241,(R Z6855 u64 64),Z2241,Z2241⟩,⟨(R u109 (R u93 Z3141 93) 109),(R (R Z7722 u52 52) u64 64),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3500,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1107,Z4576,Z1107,Z1107⟩,⟨Z1761,Z5813,Z1761,Z1761⟩,⟨(R u113 Z2519 113),(R Z7314 u52 52),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u78 (R u72 Z275 72) 78),Z3696,(R u78 (R u72 Z275 72) 78),(R u78 (R u72 Z275 72) 78)⟩,⟨Z1231,Z4981,Z1231,Z1231⟩,⟨Z1927,Z6412,Z1927,Z1927⟩,⟨Z2772,Z7529,Z2772,Z2772⟩⟩,⟨⟨(R u106 (R u78 Z498 78) 106),Z3884,(R u106 (R u78 Z498 78) 106),(R u106 (R u78 Z498 78) 106)⟩,⟨Z1401,Z5460,Z1401,Z1401⟩,⟨(R u72 Z2072 72),Z6684,(R u72 Z2072 72),(R u72 Z2072 72)⟩,⟨Z2889,Z7635,Z2889,Z2889⟩⟩,⟨⟨(R u78 Z714 78),Z4374,(R u78 Z714 78),(R u78 Z714 78)⟩,⟨(R u93 Z1528 93),Z5642,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u106 Z2279 106),Z6887,(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨(R Z3209 u110 110),(R (R Z7758 u52 52) u64 64),(R Z3209 u110 110),(R Z3209 u110 110)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3550,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1134,Z4619,Z1134,Z1134⟩,⟨Z1819,Z5988,Z1819,Z1819⟩,⟨(R u113 Z2557 113),Z7348,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R (R Z323 u8 8) u39 39),Z3758,(R (R Z323 u8 8) u39 39),(R (R Z323 u8 8) u39 39)⟩,⟨(R u93 Z1286 93),Z5003,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1969,(R Z6472 u52 52),Z1969,Z1969⟩,⟨Z2805,(R Z7546 u52 52),Z2805,Z2805⟩⟩,⟨⟨Z542,Z4080,Z542,Z542⟩,⟨(R u20 Z1421 20),Z5498,(R u20 Z1421 20),(R u20 Z1421 20)⟩,⟨(R u106 Z2178 106),Z6806,(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R u106 Z2989 106),Z7662,(R u106 Z2989 106),(R u106 Z2989 106)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4447,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1566 29),Z5675,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u109 Z2325 109),(R Z6981 u64 64),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3293,Z7810,Z3293,Z3293⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3595,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1167,Z4708,Z1167,Z1167⟩,⟨Z1848,(R Z6100 u64 64),Z1848,Z1848⟩,⟨(R u113 Z2614 113),(R Z7495 u52 52),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u72 Z395 72),Z3821,(R u72 Z395 72),(R u72 Z395 72)⟩,⟨Z1333,Z5028,Z1333,Z1333⟩,⟨(R u103 Z2024 103),Z6536,(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨(R u103 Z2832 103),Z7571,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨Z569,Z4116,Z569,Z569⟩,⟨(R Z1460 u84 84),Z5540,(R Z1460 u84 84),(R Z1460 u84 84)⟩,⟨Z2217,(R Z6828 u64 64),Z2217,Z2217⟩,⟨(R Z3046 u124 124),Z7688,(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩,⟨⟨Z962,Z4495,Z962,Z962⟩,⟨Z1641,Z5720,Z1641,Z1641⟩,⟨(R u109 Z2420 109),(R Z7089 u52 52),(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3318⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3390,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R u20 Z1014 20) u52 52),Z4547,(R (R u20 Z1014 20) u52 52),(R (R u20 Z1014 20) u52 52)⟩,⟨Z1712,Z5779,Z1712,Z1712⟩,⟨(R u113 Z2507 113),(R Z7242 u52 52),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z194,Z3653,Z194,Z194⟩,⟨Z1203,Z4966,Z1203,Z1203⟩,⟨Z1868,Z6355,Z1868,Z1868⟩,⟨Z2748,(R Z7516 u52 52),Z2748,Z2748⟩⟩,⟨⟨(R (R Z481 u14 14) u42 42),Z3868,(R (R Z481 u14 14) u42 42),(R (R Z481 u14 14) u42 42)⟩,⟨Z1382,Z5438,Z1382,Z1382⟩,⟨(R u103 (R u72 Z2060 72) 103),(R Z6628 u64 64),(R u103 (R u72 Z2060 72) 103),(R u103 (R u72 Z2060 72) 103)⟩,⟨Z2876,Z7608,Z2876,Z2876⟩⟩,⟨⟨Z600,Z4351,Z600,Z600⟩,⟨(R u93 Z1493 93),Z5604,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2251,(R Z6862 u64 64),Z2251,Z2251⟩,⟨Z3158,(R Z7732 u64 64),Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3506,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1116,Z4598,Z1116,Z1116⟩,⟨(R Z1788 u39 39),Z5856,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u49 Z2528 49),Z7318,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u78 (R u72 Z284 72) 78),Z3719,(R u78 (R u72 Z284 72) 78),(R u78 (R u72 Z284 72) 78)⟩,⟨(R u72 Z1241 72),Z4987,(R u72 Z1241 72),(R u72 Z1241 72)⟩,⟨Z1937,(R Z6428 u52 52),Z1937,Z1937⟩,⟨Z2777,(R Z7533 u52 52),Z2777,Z2777⟩⟩,⟨⟨(R u78 Z502 78),Z4063,(R u78 Z502 78),(R u78 Z502 78)⟩,⟨Z1408,Z5467,Z1408,Z1408⟩,⟨(R u72 Z2076 72),(R Z6747 u64 64),(R u72 Z2076 72),(R u72 Z2076 72)⟩,⟨Z2893,Z7639,Z2893,Z2893⟩⟩,⟨⟨(R (R (R u78 (R Z721 u77 77) 78) u80 80) u110 110),Z4402,(R (R (R u78 (R Z721 u77 77) 78) u80 80) u110 110),(R (R (R u78 (R Z721 u77 77) 78) u80 80) u110 110)⟩,⟨(R u93 (R u78 Z1532 78) 93),Z5648,(R u93 (R u78 Z1532 78) 93),(R u93 (R u78 Z1532 78) 93)⟩,⟨(R Z2293 u124 124),Z6950,(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨(R Z3235 u64 64),(R Z7775 u64 64),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨Z88,Z3566,Z88,Z88⟩,⟨Z1139,Z4686,Z1139,Z1139⟩,⟨Z1825,Z6004,Z1825,Z1825⟩,⟨(R u49 Z2586 49),(R Z7371 u52 52),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R u103 (R u72 Z333 72) 103),Z3763,(R u103 (R u72 Z333 72) 103),(R u103 (R u72 Z333 72) 103)⟩,⟨Z1307,Z5010,Z1307,Z1307⟩,⟨(R Z1975 u110 110),Z6488,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨Z2815,(R Z7553 u52 52),Z2815,Z2815⟩⟩,⟨⟨Z554,Z4087,Z554,Z554⟩,⟨(R u60 Z1426 60),Z5504,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R (R u106 Z2185 106) u110 110),Z6811,(R (R u106 Z2185 106) u110 110),(R (R u106 Z2185 106) u110 110)⟩,⟨(R u60 Z3000 60),(R Z7672 u64 64),(R u60 Z3000 60),(R u60 Z3000 60)⟩⟩,⟨⟨(R u20 Z896 20),Z4452,(R u20 Z896 20),(R u20 Z896 20)⟩,⟨(R u93 Z1580 93),Z5698,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u45 Z2337 45),(R Z7022 u52 52),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3300,(R Z7826 u64 64),Z3300,Z3300⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3615,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1174,Z4718,Z1174,Z1174⟩,⟨Z1852,(R Z6148 u52 52),Z1852,Z1852⟩,⟨(R Z2675 u124 124),(R Z7500 u64 64),(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨(R u72 Z402 72),Z3826,(R u72 Z402 72),(R u72 Z402 72)⟩,⟨Z1347,Z5046,Z1347,Z1347⟩,⟨(R u103 Z2028 103),Z6552,(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨Z2843,Z7576,Z2843,Z2843⟩⟩,⟨⟨Z573,Z4314,Z573,Z573⟩,⟨(R (R Z1464 u84 84) u124 124),Z5549,(R (R Z1464 u84 84) u124 124),(R (R Z1464 u84 84) u124 124)⟩,⟨Z2222,(R Z6833 u52 52),Z2222,Z2222⟩,⟨(R Z3050 u124 124),(R Z7696 u64 64),(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩,⟨⟨(R Z984 u84 84),Z4510,(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1650,Z5738,Z1650,Z1650⟩,⟨(R Z2456 u64 64),Z7093,(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3327⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3425,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u93 Z1070 93),Z4552,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R Z1736 u42 42),Z5785,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u113 Z2511 113),(R Z7286 u64 64),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3660,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1210,Z4970,Z1210,Z1210⟩,⟨(R u45 Z1880 45),(R Z6380 u52 52),(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨Z2752,(R Z7521 u64 64),Z2752,Z2752⟩⟩,⟨⟨(R u78 Z486 78),Z3876,(R u78 Z486 78),(R u78 Z486 78)⟩,⟨Z1388,Z5444,Z1388,Z1388⟩,⟨(R u103 Z2064 103),Z6648,(R u103 Z2064 103),(R u103 Z2064 103)⟩,⟨Z2880,(R Z7618 u52 52),Z2880,Z2880⟩⟩,⟨⟨Z607,Z4356,Z607,Z607⟩,⟨Z1500,Z5619,Z1500,Z1500⟩,⟨(R u60 Z2262 60),(R Z6868 u64 64),(R u60 Z2262 60),(R u60 Z2262 60)⟩,⟨(R Z3182 u64 64),Z7738,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3527,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1120,Z4604,Z1120,Z1120⟩,⟨(R u103 Z1797 103),Z5864,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u113 Z2549 113),Z7330,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u78 (R u72 Z288 72) 78),Z3729,(R u78 (R u72 Z288 72) 78),(R u78 (R u72 Z288 72) 78)⟩,⟨(R Z1249 u84 84),Z4992,(R Z1249 u84 84),(R Z1249 u84 84)⟩,⟨Z1946,Z6444,Z1946,Z1946⟩,⟨Z2782,(R Z7538 u64 64),Z2782,Z2782⟩⟩,⟨⟨(R u15 Z518 15),Z4070,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1412,Z5472,Z1412,Z1412⟩,⟨(R u109 (R u106 Z2116 106) 109),Z6794,(R u109 (R u106 Z2116 106) 109),(R u109 (R u106 Z2116 106) 109)⟩,⟨(R u113 Z2933 113),(R Z7646 u52 52),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u16 (R u15 Z783 15) 16),Z4418,(R u16 (R u15 Z783 15) 16),(R u16 (R u15 Z783 15) 16)⟩,⟨(R u93 (R u78 Z1536 78) 93),Z5657,(R u93 (R u78 Z1536 78) 93),(R u93 (R u78 Z1536 78) 93)⟩,⟨(R u45 Z2303 45),Z6954,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3244,(R (R Z7786 u52 52) u64 64),Z3244,Z3244⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3575,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1144,Z4694,Z1144,Z1144⟩,⟨Z1833,Z6024,Z1833,Z1833⟩,⟨(R u49 Z2590 49),(R Z7391 u64 64),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u72 Z380 72),Z3771,(R u72 Z380 72),(R u72 Z380 72)⟩,⟨Z1316,Z5016,Z1316,Z1316⟩,⟨(R u103 Z2009 103),Z6504,(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R u103 Z2819 103),Z7559,(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨(R Z561 u79 79),Z4101,(R Z561 u79 79),(R Z561 u79 79)⟩,⟨(R u20 Z1430 20),Z5516,(R u20 Z1430 20),(R u20 Z1430 20)⟩,⟨Z2197,(R Z6817 u64 64),Z2197,Z2197⟩,⟨(R u60 Z3009 60),(R (R Z7677 u52 52) u64 64),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨Z927,Z4466,Z927,Z927⟩,⟨(R u93 Z1592 93),Z5704,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u45 (R u15 Z2386 15) 45),Z7054,(R u45 (R u15 Z2386 15) 45),(R u45 (R u15 Z2386 15) 45)⟩,⟨Z3310,(R (R Z7836 u52 52) u64 64),Z3310,Z3310⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3632,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1186,Z4732,Z1186,Z1186⟩,⟨Z1856,Z6184,Z1856,Z1856⟩,⟨(R (R Z2679 u84 84) u124 124),Z7504,(R (R Z2679 u84 84) u124 124),(R (R Z2679 u84 84) u124 124)⟩⟩,⟨⟨Z406,Z3830,Z406,Z406⟩,⟨Z1354,Z5052,Z1354,Z1354⟩,⟨Z2042,Z6572,Z2042,Z2042⟩,⟨(R (R Z2861 u52 52) u64 64),Z7581,(R (R Z2861 u52 52) u64 64),(R (R Z2861 u52 52) u64 64)⟩⟩,⟨⟨(R u16 Z577 16),Z4319,(R u16 Z577 16),(R u16 Z577 16)⟩,⟨(R u29 Z1470 29),Z5572,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2229,Z6840,Z2229,Z2229⟩,⟨(R u60 Z3068 60),(R Z7704 u64 64),(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩,⟨⟨(R u20 Z990 20),Z4516,(R u20 Z990 20),(R u20 Z990 20)⟩,⟨(R Z1656 u80 80),Z5743,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨Z2478,(R Z7139 u52 52),Z2478,Z2478⟩,Z3351⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3465,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u93 Z1083 93),Z4570,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u106 Z1752 106),Z5807,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u113 Z2515 113),Z7310,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z247,Z3677,Z247,Z247⟩,⟨(R u20 Z1219 20),Z4977,(R u20 Z1219 20),(R u20 Z1219 20)⟩,⟨(R u109 (R u103 Z1911 103) 109),Z6396,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2763,(R Z7525 u52 52),Z2763,Z2763⟩⟩,⟨⟨(R u106 (R u78 Z492 78) 106),Z3880,(R u106 (R u78 Z492 78) 106),(R u106 (R u78 Z492 78) 106)⟩,⟨Z1393,Z5454,Z1393,Z1393⟩,⟨Z2068,(R Z6664 u52 52),Z2068,Z2068⟩,⟨Z2884,(R Z7629 u64 64),Z2884,Z2884⟩⟩,⟨⟨(R Z614 u80 80),Z4366,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u29 Z1505 29),Z5624,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u106 Z2272 106),Z6875,(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨Z3199,(R Z7747 u64 64),Z3199,Z3199⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3533,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1125,Z4614,Z1125,Z1125⟩,⟨(R u103 Z1809 103),Z5964,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u113 Z2553 113),Z7341,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u78 Z293 78),Z3737,(R u78 Z293 78),(R u78 Z293 78)⟩,⟨(R u29 Z1261 29),Z4998,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z1950,Z6456,Z1950,Z1950⟩,⟨Z2786,Z7542,Z2786,Z2786⟩⟩,⟨⟨(R u15 Z530 15),Z4075,(R u15 Z530 15),(R u15 Z530 15)⟩,⟨Z1416,Z5480,Z1416,Z1416⟩,⟨(R u106 Z2171 106),(R Z6800 u52 52),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨Z2953,(R Z7654 u52 52),Z2953,Z2953⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4432,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 (R u15 Z1556 15) 29),Z5663,(R u29 (R u15 Z1556 15) 29),(R u29 (R u15 Z1556 15) 29)⟩,⟨(R u109 Z2319 109),Z6963,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3260,(R Z7802 u64 64),Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3589,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1148,Z4703,Z1148,Z1148⟩,⟨(R Z1843 u52 52),Z6056,(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨(R u113 Z2604 113),Z7491,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u72 Z386 72),Z3813,(R u72 Z386 72),(R u72 Z386 72)⟩,⟨Z1328,Z5023,Z1328,Z1328⟩,⟨(R u103 Z2016 103),Z6520,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u103 Z2823 103),(R Z7566 u64 64),(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨Z565,Z4107,Z565,Z565⟩,⟨Z1440,Z5532,Z1440,Z1440⟩,⟨Z2209,Z6822,Z2209,Z2209⟩,⟨Z3038,Z7683,Z3038,Z3038⟩⟩,⟨⟨(R Z933 u84 84),Z4480,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u16 Z1623 16),Z5713,(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R u109 Z2409 109),Z7085,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3314,(R Z7852 u64 64),Z3314,Z3314⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3639,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨Z1195,Z4955,Z1195,Z1195⟩,⟨Z1860,(R Z6212 u52 52),Z1860,Z1860⟩,⟨(R u113 Z2708 113),Z7508,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3858,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1358,Z5422,Z1358,Z1358⟩,⟨(R (R Z2052 u8 8) u39 39),Z6588,(R (R Z2052 u8 8) u39 39),(R (R Z2052 u8 8) u39 39)⟩,⟨(R (R Z2866 u52 52) u64 64),Z7586,(R (R Z2866 u52 52) u64 64),(R (R Z2866 u52 52) u64 64)⟩⟩,⟨⟨(R u16 Z582 16),Z4328,(R u16 Z582 16),(R u16 Z582 16)⟩,⟨(R u29 (R Z1483 u13 13) 29),Z5580,(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨Z2237,Z6848,Z2237,Z2237⟩,⟨(R (R u60 (R Z3077 u52 52) 60) u64 64),(R Z7712 u52 52),(R (R u60 (R Z3077 u52 52) 60) u64 64),(R (R u60 (R Z3077 u52 52) 60) u64 64)⟩⟩,⟨⟨(R u20 Z995 20),Z4530,(R u20 Z995 20),(R u20 Z995 20)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5749,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R (R Z2485 u80 80) u110 110),(R Z7166 u64 64),(R (R Z2485 u80 80) u110 110),(R (R Z2485 u80 80) u110 110)⟩,Z3372⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32834 ok32834)
