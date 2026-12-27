import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1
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
private def s44194 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 7986667575) (lf 8781478922788425629716) (lf 57349)) (node (lf 3825410069) (lf 1008895936393117712) (lf 3825410069) (lf 3825410069)) (node (lf 65424767508503) (lf 7895990173451506008088) (lf 65424767508503) (lf 65424767508503)) (node (lf 12544200348022960848916) (lf 698140415144149006) (lf 12544200348022960848916) (lf 12544200348022960848916))) (node (node (lf 9739988966106397196292) (lf 3547567) (lf 1153018272636338212) (lf 9739988966106397196292)) (node (lf 12148056197) (lf 1134996726899245086) (lf 12148056197) (lf 12148056197)) (node (lf 1548443) (lf 864777995108745246) (lf 1548443) (lf 1548443)) (node (lf 1826971) (lf 140748629696550) (lf 1826971) (lf 1826971))) (node (node (lf 81605370651179753903570950) (lf 3424565) (lf 1153030368069730352) (lf 81605370651179753903570950)) (node (lf 33538124849165) (lf 112161125417036) (lf 33538124849165) (lf 33538124849165)) (node (lf 1614019) (lf 8265006131814288850990) (lf 1614019) (lf 1614019)) (node (lf 1876069) (lf 140753998405750) (lf 1876069) (lf 1876069))) (node (node (lf 1220629) (lf 3318163) (lf 1220629) (lf 1220629)) (node (lf 26941189365777) (lf 783705505234534416) (lf 26941189365777) (lf 26941189365777)) (node (lf 114912724082829) (lf 8265096213702441074752) (lf 114912724082829) (lf 114912724082829)) (node (lf 130307900154029) (lf 9002749775282748817420) (lf 130307900154029) (lf 130307900154029)))) (node (node (node (lf 1597579) (lf 206715971502136) (lf 1153055654958497812) (lf 1597579)) (node (lf 1269899) (lf 819738699561877528) (lf 1269899) (lf 1269899)) (node (lf 135801968418983) (lf 864774696573861912) (lf 135801968418983) (lf 135801968418983)) (node (lf 9003002017000365523092) (lf 747682760227078164) (lf 9003002017000365523092) (lf 9003002017000365523092))) (node (node (lf 10268844169) (lf 3244303) (lf 8781541981979301953572) (lf 10268844169)) (node (lf 15503646887) (lf 1008900880973979692) (lf 15503646887) (lf 15503646887)) (node (lf 499757) (lf 9298122870339612098590) (lf 499757) (lf 499757)) (node (lf 15101305045) (lf 891813891691561016) (lf 15101305045) (lf 15101305045))) (node (node (lf 1187857) (lf 3350935) (lf 1153055656837546032) (lf 1187857)) (node (lf 130304007577765) (lf 1008922871206674499) (lf 130304007577765) (lf 130304007577765)) (node (lf 8412670172895966150788) (lf 7084369478396991160372) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16443547845) (lf 7674584199774221926408) (lf 16443547845) (lf 16443547845))) (node (node (lf 117108257235077) (lf 3441009) (lf 117108257235077) (lf 117108257235077)) (node (lf 12953460909) (lf 7896026197850478526480) (lf 12953460909) (lf 12953460909)) (node (lf 8707854107422429315212) (lf 9298167937122211463254) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16040911023) (lf 1153035863212032012) (lf 16040911023) (lf 16040911023)))) (node (node (node (lf 11074084997) (lf 1153060609204256988) (lf 1153018271696814102) (lf 11074084997)) (node (lf 253977) (lf 1008895936929988632) (lf 253977) (lf 253977)) (node (lf 4362543159) (lf 9298122867041077215256) (lf 4362543159) (lf 4362543159)) (node (lf 16577650839) (lf 882790749182656534) (lf 16577650839) (lf 16577650839))) (node (node (lf 5167489035) (lf 3440927) (lf 9003074047650059616292) (lf 5167489035)) (node (lf 11879620745) (lf 918833290969448500) (lf 11879620745) (lf 11879620745)) (node (lf 4228243487) (lf 8264961094718503436332) (lf 4228243487) (lf 4228243487)) (node (lf 15101321375) (lf 140750642962500) (lf 15101321375) (lf 15101321375))) (node (node (lf 44533509398541) (lf 3260743) (lf 8781587035567761784900) (lf 44533509398541)) (node (lf 34637904994343) (lf 7084234350616960499728) (lf 34637904994343) (lf 34637904994343)) (node (lf 1908935) (lf 8265105214304626065460) (lf 1908935) (lf 1908935)) (node (lf 16577847527) (lf 7674674271766769500168) (lf 16577847527) (lf 16577847527))) (node (node (lf 30238650327047) (lf 3391869) (lf 30238650327047) (lf 30238650327047)) (node (lf 31339638579221) (lf 1134986279256702992) (lf 31339638579221) (lf 31339638579221)) (node (lf 100949364644899552838074382) (lf 738675560167014408) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 1657384043480219696) (lf 7674638246268285353998) (lf 1657384043480219696) (lf 1657384043480219696)))) (node (node (node (lf 4764852231) (lf 17249050817) (lf 7231871364596804927524) (lf 4764852231)) (node (lf 6510092305) (lf 864777994168983582) (lf 6510092305) (lf 6510092305)) (node (lf 12953526425) (lf 7895990176750040891422) (lf 12953526425) (lf 12953526425)) (node (lf 778333) (lf 1071946881670430756) (lf 778333) (lf 778333))) (node (node (lf 774698310208405636) (lf 3326247) (lf 9003083055948826001446) (lf 774698310208405636)) (node (lf 3154485291) (lf 105564055650368) (lf 3154485291) (lf 3154485291)) (node (lf 141300197744817) (lf 6715425586424339398702) (lf 141300197744817) (lf 141300197744817)) (node (lf 106994141370981130044981282) (lf 1071984265065775208) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 7674638247921714299016) (lf 3375445) (lf 8781695128555888640080) (lf 7674638247921714299016)) (node (lf 131403519221927) (lf 8264852992934283558928) (lf 131403519221927) (lf 131403519221927)) (node (lf 15772262603) (lf 7896161326730020814902) (lf 15772262603) (lf 15772262603)) (node (lf 16040943819) (lf 1153052355618258952) (lf 16040943819) (lf 16040943819))) (node (node (lf 118208171532423) (lf 783715955024183312) (lf 118208171532423) (lf 118208171532423)) (node (lf 134702859493557) (lf 9297870665461944008728) (lf 134702859493557) (lf 134702859493557)) (node (lf 123159329734800) (lf 698139315498287116) (lf 123159329734800) (lf 123159329734800)) (node (lf 68727329169461) (lf 8707601874500905631764) (lf 68727329169461) (lf 68727329169461))))) (node (node (node (node (lf 77978150488493595035746308) (lf 16577781975) (lf 1153029266679037972) (lf 77978150488493595035746308)) (node (lf 101715094462613) (lf 1134986279256612880) (lf 101715094462613) (lf 101715094462613)) (node (lf 93694038668630720082395158) (lf 7084360455804573614104) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 12544308438262509764628) (lf 828747553117241358) (lf 12544308438262509764628) (lf 12544308438262509764628))) (node (node (lf 1188963496839159814) (lf 3227913) (lf 8560118002699601379364) (lf 1188963496839159814)) (node (lf 125905692565637) (lf 878297596391964716) (lf 125905692565637) (lf 125905692565637)) (node (lf 1466539) (lf 9298023791147809767454) (lf 1466539) (lf 1466539)) (node (lf 999920077649821850) (lf 882802292242808880) (lf 999920077649821850) (lf 999920077649821850))) (node (node (lf 96216999387275) (lf 3424567) (lf 9002947953457562779696) (lf 96216999387275)) (node (lf 90673421184014633310388236) (lf 963882476215304259) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 1613893) (lf 7896125293534955274286) (lf 1613893) (lf 1613893)) (node (lf 7047258149) (lf 6493920521460625080328) (lf 7047258149) (lf 7047258149))) (node (node (lf 46732801122323) (lf 3473761) (lf 46732801122323) (lf 46732801122323)) (node (lf 3288719377) (lf 9297942718657935556624) (lf 3288719377) (lf 3288719377)) (node (lf 130306155323589) (lf 9298167925027583557696) (lf 130306155323589) (lf 130306155323589)) (node (lf 139104127393965) (lf 7674638245168773726220) (lf 139104127393965) (lf 139104127393965)))) (node (node (node (lf 1089541) (lf 2072701) (lf 7305649325995941199894) (lf 1089541)) (node (lf 761869) (lf 878307490654584856) (lf 761869) (lf 761869)) (node (lf 135801968320663) (lf 9298023787849274884120) (lf 135801968320663) (lf 135801968320663)) (node (lf 12618104422856248672326) (lf 891797948303196180) (lf 12618104422856248672326) (lf 12618104422856248672326))) (node (node (lf 1138699) (lf 3195157) (lf 8560226089090658467876) (lf 1138699)) (node (lf 8486322024707295297670) (lf 819750800632234030) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12953559213) (lf 7527055302971760164908) (lf 12953559213) (lf 12953559213)) (node (lf 16980353237) (lf 1071957876786708536) (lf 16980353237) (lf 16980353237))) (node (node (lf 44531361898509) (lf 3473729) (lf 1153030368606601272) (lf 44531361898509)) (node (lf 103915460010125) (lf 1135023667417153620) (lf 103915460010125) (lf 103915460010125)) (node (lf 12027736550504854511682) (lf 864790089736650804) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 7449944167) (lf 7305658325498614562824) (lf 7449944167) (lf 7449944167))) (node (node (lf 954846693886673028) (lf 3359091) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 864788446912544912) (lf 864770298527350800) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 52232238784583) (lf 90170356359204) (lf 52232238784583) (lf 52232238784583)) (node (lf 7449976881) (lf 1153051256375050252) (lf 7449976881) (lf 7449976881)))) (node (node (node (lf 13221601413) (lf 1139544861982818492) (lf 9076626829067826954262) (lf 13221601413)) (node (lf 6509813785) (lf 1134996726496591896) (lf 6509813785) (lf 6509813785)) (node (lf 3825639449) (lf 7084324430306089467934) (lf 3825639449) (lf 3825639449)) (node (lf 9076798001593970114710) (lf 1062934734277804054) (lf 9076798001593970114710) (lf 9076798001593970114710))) (node (node (lf 42334217707533) (lf 3211553) (lf 1153052357497307172) (lf 42334217707533)) (node (lf 15637717129) (lf 1008905283517022260) (lf 15637717129) (lf 15637717129)) (node (lf 1581247) (lf 7896071249239915102252) (lf 1581247) (lf 1581247)) (node (lf 1843297) (lf 1071965573368102982) (lf 1843297) (lf 1843297))) (node (node (lf 5436219409) (lf 3391821) (lf 1153051260133146692) (lf 5436219409)) (node (lf 25841409253391) (lf 7895891089861657165840) (lf 25841409253391) (lf 25841409253391)) (node (lf 14027366537) (lf 864791189248278582) (lf 14027366537) (lf 14027366537)) (node (lf 16577781927) (lf 7674728314962298044424) (lf 16577781927) (lf 16577781927))) (node (node (lf 84023517546404981246148614) (lf 3506557) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 31339638464533) (lf 9298122862643030704144) (lf 31339638464533) (lf 31339638464533)) (node (lf 44535523155985) (lf 828747552714588168) (lf 44535523155985) (lf 44535523155985)) (node (lf 16443662547) (lf 1153035863346249742) (lf 16443662547) (lf 16443662547)))) (node (node (node (lf 9597689991) (lf 3162371) (lf 8781397866791225835556) (lf 9597689991)) (node (lf 1351843) (lf 918821190502998046) (lf 1351843) (lf 1351843)) (node (lf 499755) (lf 7527082316872943042590) (lf 499755) (lf 499755)) (node (lf 778323) (lf 792724804284579878) (lf 778323) (lf 778323))) (node (node (lf 918828891447050372) (lf 3506477) (lf 8707691961886615994416) (lf 918828891447050372)) (node (lf 11611234443) (lf 954868679756505152) (lf 11611234443) (lf 11611234443)) (node (lf 141300197695665) (lf 7822230230848925761582) (lf 141300197695665) (lf 141300197695665)) (node (lf 1876163) (lf 140753058881640) (lf 1876163) (lf 1876163))) (node (node (lf 1204243) (lf 3359063) (lf 1153051260938453072) (lf 1204243)) (node (lf 131403384971431) (lf 6715389541134645952528) (lf 131403384971431) (lf 131403384971431)) (node (lf 1679437) (lf 9298122883533751631926) (lf 1679437) (lf 1679437)) (node (lf 1941613) (lf 6493920523659648335884) (lf 1941613) (lf 1941613))) (node (node (lf 7896026205551489900690) (lf 878301992559493136) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 134702859460773) (lf 7527046284777389129752) (lf 134702859460773) (lf 134702859460773)) (node (lf 14430150867) (lf 792718755963994124) (lf 14430150867) (lf 14430150867)) (node (lf 139104664461525) (lf 6789194534027151147028) (lf 139104664461525) (lf 139104664461525))))) (node (node (node (node (lf 1335429) (lf 7986913385) (lf 8707800032884510294036) (lf 1335429)) (node (lf 12416393367) (lf 878288798956634136) (lf 12416393367) (lf 12416393367)) (node (lf 101717107957911) (lf 8264952076524132401176) (lf 101717107957911) (lf 101717107957911)) (node (lf 134704470319301) (lf 1044920335231418382) (lf 134704470319301) (lf 134704470319301))) (node (node (lf 9731907719) (lf 3358987) (lf 1153022670682914852) (lf 9731907719)) (node (lf 56628540203047) (lf 864785690951942188) (lf 56628540203047) (lf 56628540203047)) (node (lf 1548349) (lf 9298077834343338311710) (lf 1548349) (lf 1548349)) (node (lf 8389402717) (lf 1062946279485440048) (lf 8389402717) (lf 8389402717))) (node (node (lf 96217938911371) (lf 3277113) (lf 8781695110963702595632) (lf 96217938911371)) (node (lf 97318390292645) (lf 1135019264605519939) (lf 97318390292645) (lf 97318390292645)) (node (lf 11953868503918561476612) (lf 1008901980485697582) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 7852564517) (lf 6051207670890045292552) (lf 7852564517) (lf 7852564517))) (node (node (lf 3556941829) (lf 3162467) (lf 3556941829) (lf 3556941829)) (node (lf 4362477585) (lf 7822230214356251344912) (lf 4362477585) (lf 4362477585)) (node (lf 130306960629957) (lf 8265105227498765598796) (lf 130306960629957) (lf 130306960629957)) (node (lf 1135037413930401964) (lf 9076590794773249785868) (lf 1135037413930401964) (lf 1135037413930401964)))) (node (node (node (lf 4630585349) (lf 14020088513050138345532) (lf 8781388851895389683734) (lf 4630585349)) (node (lf 2080563215) (lf 83568118751256) (lf 2080563215) (lf 2080563215)) (node (lf 9076626847213796245654) (lf 8265060162915189489688) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 12618104422856248573974) (lf 1071941933398343700) (lf 12618104422856248573974) (lf 12618104422856248573974))) (node (node (lf 11476770955) (lf 3375389) (lf 9076734923155465437220) (lf 11476770955)) (node (lf 15637733541) (lf 95668451000366) (lf 15637733541) (lf 15637733541)) (node (lf 16980091053) (lf 9297942734051098345516) (lf 16980091053) (lf 16980091053)) (node (lf 6510338135) (lf 140749837656120) (lf 6510338135) (lf 6510338135))) (node (node (lf 3288473615) (lf 3178821) (lf 1153035866164822072) (lf 3288473615)) (node (lf 6936768500368374268044) (lf 1135030262339436640) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 15503909063) (lf 9298023803242437673012) (lf 15503909063) (lf 15503909063)) (node (lf 7449927719) (lf 7231916385199915925512) (lf 7449927719) (lf 7449927719))) (node (node (lf 954862087250813060) (lf 3375481) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 12148170899) (lf 9298023783451228373008) (lf 12148170899) (lf 12148170899)) (node (lf 61028197556295) (lf 114359612170320) (lf 61028197556295) (lf 61028197556295)) (node (lf 7315726417) (lf 6493992582353198022670) (lf 7315726417) (lf 7315726417)))) (node (node (node (lf 7231862348606289805445) (lf 17248936127) (lf 8707800033984021921814) (lf 7231862348606289805445)) (node (lf 204817) (lf 774706001822973982) (lf 204817) (lf 204817)) (node (lf 12416639157) (lf 7895981169550786134046) (lf 12416639157) (lf 12416639157)) (node (lf 1843415) (lf 747687708499165220) (lf 1843415) (lf 1843415))) (node (node (lf 81000834017446539126980612) (lf 3227941) (lf 8781478932684030279718) (lf 81000834017446539126980612)) (node (lf 15637880969) (lf 1135014320561684532) (lf 15637880969) (lf 15637880969)) (node (lf 12819226783) (lf 8265060173910305767468) (lf 12819226783) (lf 12819226783)) (node (lf 15101305041) (lf 1044949473161969744) (lf 15101305041) (lf 15101305041))) (node (node (lf 114908697059469) (lf 3359055) (lf 1153035867104346182) (lf 114908697059469)) (node (lf 91276186993368266130636814) (lf 6420178585559972954128) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 1908945) (lf 9298023804341949300790) (lf 1908945) (lf 1908945)) (node (lf 1908967) (lf 8560226073697495678984) (lf 1908967) (lf 1908967))) (node (node (lf 87421443301511) (lf 734170311808974864) (lf 87421443301511) (lf 87421443301511)) (node (lf 93091568025198314593337380) (lf 6641539518842936737816) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 6510223437) (lf 936823497538797576) (lf 6510223437) (lf 6510223437)) (node (lf 16309182643) (lf 7674521155976508391444) (lf 16309182643) (lf 16309182643)))) (node (node (node (lf 10134610055) (lf 3252619) (lf 7231916400593078714404) (lf 10134610055)) (node (lf 1351717) (lf 954849988058832926) (lf 1351717) (lf 1351717)) (node (lf 1007679) (lf 8264952079822667284510) (lf 1007679) (lf 1007679)) (node (lf 1007699) (lf 891803996086911014) (lf 1007699) (lf 1007699))) (node (node (lf 25840603766799) (lf 3440943) (lf 1153022671488221232) (lf 25840603766799)) (node (lf 8633859947400709554314) (lf 963877535526600768) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1153027620231151792) (lf 7084369475098456277038) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 1892547) (lf 1108015258960576620) (lf 1892547) (lf 1892547))) (node (node (lf 10109185075051545919507) (lf 3490135) (lf 1153051262549065832) (lf 10109185075051545919507)) (node (lf 131404458745999) (lf 7822194185559232315408) (lf 131404458745999) (lf 131404458745999)) (node (lf 44535388872717) (lf 7896125303430559924288) (lf 44535388872717) (lf 44535388872717)) (node (lf 7315693645) (lf 6125057699778824273932) (lf 7315693645) (lf 7315693645))) (node (node (lf 1253401) (lf 918813493921341456) (lf 1253401) (lf 1253401)) (node (lf 9002857885867424759956) (lf 8264916047727113371672) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 16309182611) (lf 891797947766325260) (lf 16309182611) (lf 16309182611)) (node (lf 1135041812513980596) (lf 8560081965106489327636) (lf 1135041812513980596) (lf 1135041812513980596))))) (node (node (node (node (lf 1335431) (lf 1693418338862825528) (lf 9003074038853966594068) (lf 1335431)) (node (lf 12416393353) (lf 783715955561054232) (lf 12416393353) (lf 12416393353)) (node (lf 101717107859607) (lf 819738700300075032) (lf 101717107859607) (lf 101717107859607)) (node (lf 14295802005) (lf 1107970730014720014) (lf 14295802005) (lf 14295802005))) (node (node (lf 9731907717) (lf 3522827) (lf 8781532974780047196196) (lf 9731907717)) (node (lf 12282355879) (lf 94568939372588) (lf 12282355879) (lf 12282355879)) (node (lf 8389140541) (lf 7896161313535881281566) (lf 8389140541) (lf 8389140541)) (node (lf 761941) (lf 1098975076504469552) (lf 761941) (lf 761941))) (node (node (lf 783705509597364358) (lf 3440955) (lf 9003074054247129382960) (lf 783705509597364358)) (node (lf 130303739125925) (lf 123151745400899) (lf 130303739125925) (lf 130303739125925)) (node (lf 15369609413) (lf 9298113871936450363438) (lf 15369609413) (lf 15369609413)) (node (lf 15638241445) (lf 7674521149379438624776) (lf 15638241445) (lf 15638241445))) (node (node (lf 99516071190675) (lf 3359083) (lf 99516071190675) (lf 99516071190675)) (node (lf 97318524526737) (lf 7084369458605781860368) (lf 97318524526737) (lf 97318524526737)) (node (lf 8707854109071898132676) (lf 1008923970718318670) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7449960495) (lf 1153029266142167052) (lf 7449960495) (lf 7449960495)))) (node (node (node (lf 4630683653) (lf 141304224719037) (lf 8707610882799672016918) (lf 4630683653)) (node (lf 855771350710796430) (lf 954870333587488792) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 35737953558581) (lf 1134990677303214104) (lf 35737953558581) (lf 35737953558581)) (node (lf 14430134423) (lf 738675561106538518) (lf 14430134423) (lf 14430134423))) (node (node (lf 13624500363) (lf 3490077) (lf 9003056033251550101540) (lf 13624500363)) (node (lf 12416508041) (lf 1008901980485607470) (lf 12416508041) (lf 12416508041)) (node (lf 4362592303) (lf 7822230229749414133804) (lf 4362592303) (lf 4362592303)) (node (lf 6376054815) (lf 1062957274601717828) (lf 6376054815) (lf 6376054815))) (node (node (lf 26939175837705) (lf 3342661) (lf 9076897063737167347768) (lf 26939175837705)) (node (lf 8707709974640019669132) (lf 6346364587667236257808) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 15637995717) (lf 1008905279020580916) (lf 15637995717) (lf 15637995717)) (node (lf 16040927463) (lf 8707655911099364409352) (lf 16040927463) (lf 16040927463))) (node (node (lf 47832447000599) (lf 3539321) (lf 47832447000599) (lf 47832447000599)) (node (lf 16308920467) (lf 9298077826646756917264) (lf 16308920467) (lf 16308920467)) (node (lf 61028197523471) (lf 698134917183275016) (lf 61028197523471) (lf 61028197523471)) (node (lf 1657385143260479568) (lf 8560027918612425900046) (lf 1657385143260479568) (lf 1657385143260479568)))) (node (node (node (lf 2617319431) (lf 140753998954686) (lf 9076861016248450646038) (lf 2617319431)) (node (lf 794641) (lf 810737553727979550) (lf 794641) (lf 794641)) (node (lf 12416639129) (lf 7084333437505344225310) (lf 12416639129) (lf 12416639129)) (node (lf 15101239449) (lf 936838892849070116) (lf 15101239449) (lf 15101239449))) (node (node (lf 95117487743109) (lf 3211559) (lf 8781713119864653971494) (lf 95117487743109)) (node (lf 1044936279761125512) (lf 1008913531129298998) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 4362592313) (lf 8265096202707324796972) (lf 4362592313) (lf 4362592313)) (node (lf 843877) (lf 1098992668690514000) (lf 843877) (lf 843877))) (node (node (lf 97316510998665) (lf 3490127) (lf 9076861042636729712710) (lf 97316510998665)) (node (lf 91277957943850287122137102) (lf 7526983229984559317008) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1044949476048404616) (lf 9298077847537477845046) (lf 1044949476048404616) (lf 1044949476048404616)) (node (lf 109412288176133265261412394) (lf 8781713103371979554824) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 118209782161559) (lf 711647910458277904) (lf 118209782161559) (lf 118209782161559)) (node (lf 134702591025331) (lf 711652309242986520) (lf 134702591025331) (lf 134702591025331)) (node (lf 15101206733) (lf 1098963530357309448) (lf 15101206733) (lf 15101206733)) (node (lf 64329148440629) (lf 6789140490831622602772) (lf 64329148440629) (lf 64329148440629)))) (node (node (node (lf 13355901063) (lf 3416479) (lf 8707655926492527198244) (lf 13355901063)) (node (lf 88255274414894044026257412) (lf 1008893184392323102) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 11585104751533025017898) (lf 7896026205547059920926) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 1810635) (lf 1071947981182058534) (lf 1810635) (lf 1810635))) (node (node (lf 43433863536651) (lf 3244337) (lf 7674737344151785357360) (lf 43433863536651)) (node (lf 24741897609229) (lf 1008913531800387648) (lf 24741897609229) (lf 24741897609229)) (node (lf 565315) (lf 7527136368864564609070) (lf 565315) (lf 565315)) (node (lf 1925283) (lf 1108016360619688046) (lf 1925283) (lf 1925283))) (node (node (lf 12013723795) (lf 3440987) (lf 1153055660864077932) (lf 12013723795)) (node (lf 8781505959783715651726) (lf 6641611572038928285712) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 100344237589254090412032012) (lf 963875879145553984) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 7315497005) (lf 7674584201973245181964) (lf 7315497005) (lf 7315497005))) (node (node (lf 1677910025) (lf 107212048023568) (lf 1677910025) (lf 1677910025)) (node (lf 1499191) (lf 7084333434206809341976) (lf 1499191) (lf 1499191)) (node (lf 46734814781461) (lf 1071941932861472780) (lf 46734814781461) (lf 46734814781461)) (node (lf 1135041811574325428) (lf 1153018271562596372) (lf 1135041811574325428) (lf 1135041811574325428)))))) (node (node (node (node (node (lf 90117) (lf 65428660084791) (lf 9002839851673342902292) (lf 90117)) (node (lf 31337759285257) (lf 1008885487811190800) (lf 31337759285257) (lf 31337759285257)) (node (lf 30239992635415) (lf 8264925054926368129048) (lf 30239992635415) (lf 30239992635415)) (node (lf 12544308438262509879316) (lf 738675560569667598) (lf 12544308438262509879316) (lf 12544308438262509879316))) (node (node (lf 9739988966106397196292) (lf 3383707) (lf 7231952429390097743908) (lf 9739988966106397196292)) (node (lf 15369412773) (lf 1134993975838007326) (lf 15369412773) (lf 15369412773)) (node (lf 1564851) (lf 7822284265248361283614) (lf 1564851) (lf 1564851)) (node (lf 1728715) (lf 828759098861748272) (lf 1728715) (lf 1728715))) (node (node (lf 81605370723237347941498886) (lf 3522869) (lf 8560226095687728234544) (lf 81605370723237347941498886)) (node (lf 59926403915789) (lf 112155421147203) (lf 59926403915789) (lf 59926403915789)) (node (lf 1630403) (lf 9298023799943902789678) (lf 1630403) (lf 1630403)) (node (lf 7315726437) (lf 6493884492663606050824) (lf 7315726437) (lf 7315726437))) (node (node (lf 1677893651) (lf 3375457) (lf 1677893651) (lf 1677893651)) (node (lf 3288719405) (lf 7822203192758487072784) (lf 3288719405) (lf 3288719405)) (node (lf 130305886871749) (lf 9298113881832055013440) (lf 130305886871749) (lf 130305886871749)) (node (lf 139104127590605) (lf 9076536751577721241612) (lf 139104127590605) (lf 139104127590605)))) (node (node (node (lf 1335443) (lf 1024123) (lf 6125057705276382412822) (lf 1335443)) (node (lf 172045) (lf 864774695634100248) (lf 172045) (lf 172045)) (node (lf 135801968418967) (lf 7822284261949826400280) (lf 135801968418967) (lf 135801968418967)) (node (lf 1761367) (lf 792718756500865044) (lf 1761367) (lf 1761367))) (node (node (lf 10268844169) (lf 3457297) (lf 9002902910864219226148) (lf 10268844169)) (node (lf 15503515783) (lf 1008913530458210348) (lf 15503515783) (lf 15503515783)) (node (lf 8389107757) (lf 9298167906335885885470) (lf 8389107757) (lf 8389107757)) (node (lf 15101305037) (lf 936849887965347896) (lf 15101305037) (lf 15101305037))) (node (node (lf 9346855575561) (lf 3375425) (lf 8781532985775163473976) (lf 9346855575561)) (node (lf 103915728511117) (lf 1008922877850550356) (lf 103915728511117) (lf 103915728511117)) (node (lf 1630279) (lf 7896026217641687826484) (lf 1630279) (lf 1630279)) (node (lf 16443547813) (lf 8781388844198808289288) (lf 16443547813) (lf 16443547813))) (node (node (lf 117110136316053) (lf 3457393) (lf 117110136316053) (lf 117110136316053)) (node (lf 11879686289) (lf 8264961079325340647440) (lf 11879686289) (lf 11879686289)) (node (lf 8707854109071898083468) (lf 85221278965768) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 131407344877742) (lf 8781713105571002810380) (lf 131407344877742) (lf 131407344877742)))) (node (node (node (lf 13221568645) (lf 1153060609204256956) (lf 7674674279463350894614) (lf 13221568645)) (node (lf 253969) (lf 1008889885857701912) (lf 253969) (lf 253969)) (node (lf 3825655833) (lf 9298167903037351002136) (lf 3825655833) (lf 3825655833)) (node (lf 118211661586583) (lf 891797948437413910) (lf 118211661586583) (lf 118211661586583))) (node (node (lf 42334217674763) (lf 3473695) (lf 9076861023945032040484) (lf 42334217674763)) (node (lf 15637815461) (lf 918841538447507508) (lf 15637815461) (lf 15637815461)) (node (lf 12953575607) (lf 7527136367765052981292) (lf 12953575607) (lf 12953575607)) (node (lf 1827031) (lf 936857584546742342) (lf 1827031) (lf 1827031))) (node (node (lf 3288473609) (lf 3293511) (lf 1153035866970128452) (lf 3288473609)) (node (lf 26941189316623) (lf 7526956208386795044880) (lf 26941189316623) (lf 26941189316623)) (node (lf 1630345) (lf 9298122882434240004148) (lf 1630345) (lf 1630345)) (node (lf 16040911047) (lf 8707691939896383438856) (lf 16040911047) (lf 16040911047))) (node (node (lf 47832447049751) (lf 3416479) (lf 47832447049751) (lf 47832447049751)) (node (lf 64325255864371) (lf 7896161305839299887120) (lf 64325255864371) (lf 64325255864371)) (node (lf 1712209) (lf 747682759421771784) (lf 1712209) (lf 1712209)) (node (lf 1990771) (lf 1153018271159943182) (lf 1990771) (lf 1990771)))) (node (node (node (lf 2617434119) (lf 17248821441) (lf 7305658340891777351716) (lf 2617434119)) (node (lf 10625756967207314849808) (lf 864780749256523806) (lf 10625756967207314849808) (lf 10625756967207314849808)) (node (lf 864792845495992472) (lf 8264925058224903012382) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 761939) (lf 1098968479434702884) (lf 761939) (lf 761939))) (node (node (lf 918813498284261508) (lf 3375405) (lf 7231952435987167510576) (lf 918813498284261508)) (node (lf 3154468875) (lf 105558351306816) (lf 3154468875) (lf 3154468875)) (node (lf 106115557171377) (lf 7084360467899201519662) (lf 106115557171377) (lf 106115557171377)) (node (lf 1892581) (lf 1099005862830047336) (lf 1892581) (lf 1892581))) (node (node (lf 936845489248256140) (lf 3391829) (lf 8781713142954398154832) (lf 936845489248256140)) (node (lf 105015240155279) (lf 9297870661063897497616) (lf 105015240155279) (lf 105015240155279)) (node (lf 13758980235) (lf 8265096208204882935862) (lf 13758980235) (lf 13758980235)) (node (lf 16040943787) (lf 9076897037348888281096) (lf 16040943787) (lf 16040943787))) (node (node (lf 118209782210711) (lf 878297594512916496) (lf 118209782210711) (lf 118209782210711)) (node (lf 101716973625493) (lf 6420241640352802766872) (lf 101716973625493) (lf 101716973625493)) (node (lf 1728595) (lf 698140415009931276) (lf 1728595) (lf 1728595)) (node (lf 139104664576213) (lf 9002749779680795328532) (lf 139104664576213) (lf 139104664576213))))) (node (node (node (node (lf 1106053) (lf 16577781943) (lf 7674737328758622568468) (lf 1106053)) (node (lf 10268893333) (lf 1135014318145765392) (lf 10268893333) (lf 10268893333)) (node (lf 93696104730989123407855654) (lf 7527082313574408159256) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 14295916741) (lf 882790748645785614) (lf 14295916741) (lf 14295916741))) (node (node (lf 1188963496839159812) (lf 3260681) (lf 8707691955289546227748) (lf 1188963496839159812)) (node (lf 8412526040113556504708) (lf 810742501865848876) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1466523) (lf 918821190637289502) (lf 1466523) (lf 1466523)) (node (lf 1810525) (lf 891809493645049904) (lf 1810525) (lf 1810525))) (node (node (lf 87420906365063) (lf 3473719) (lf 9076734929752535203888) (lf 87420906365063)) (node (lf 90673421238059478307651596) (lf 1008918473160097859) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 55531042086981) (lf 8265060175009817395246) (lf 55531042086981) (lf 55531042086981)) (node (lf 7315693637) (lf 7674512142180183867400) (lf 7315693637) (lf 7315693637))) (node (node (lf 3556974613) (lf 3490145) (lf 3556974613) (lf 3556974613)) (node (lf 35737416605713) (lf 7084360451406527102992) (lf 35737416605713) (lf 35737416605713)) (node (lf 114912724033677) (lf 1008918473160114252) (lf 114912724033677) (lf 114912724033677)) (node (lf 1135037413930598604) (lf 8707655913298387664908) (lf 1135037413930598604) (lf 1135037413930598604)))) (node (node (node (lf 872488965) (lf 14020088513050675347548) (lf 7674584207470803320854) (lf 872488965)) (node (lf 4093812749) (lf 918817891968114712) (lf 4093812749) (lf 4093812749)) (node (lf 7010591510958326464662) (lf 918817892102406168) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 12617996332616565440534) (lf 936833944576983060) (lf 12617996332616565440534) (lf 12617996332616565440534))) (node (node (lf 1006739467) (lf 3162391) (lf 8707800041680603316260) (lf 1006739467)) (node (lf 11879637157) (lf 864786796906020910) (lf 11879637157) (lf 11879637157)) (node (lf 16980123837) (lf 783720898397323308) (lf 16980123837) (lf 16980123837)) (node (lf 16980353229) (lf 1098979472403497016) (lf 16980353229) (lf 16980353229))) (node (node (lf 1140973577) (lf 3506497) (lf 8707800052675719594040) (lf 1140973577)) (node (lf 130304812884133) (lf 1008923970718318659) (lf 130304812884133) (lf 130304812884133)) (node (lf 12027664488512300269574) (lf 7822284277342989189172) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 7047274567) (lf 7674593206973476683784) (lf 7047274567) (lf 7047274567))) (node (node (lf 954862087250813074) (lf 3391859) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 1466419) (lf 7822284257551779889168) (lf 1466419) (lf 1466419)) (node (lf 61028331806791) (lf 91269867986982) (lf 61028331806791) (lf 61028331806791)) (node (lf 7449944145) (lf 9076897039547911536652) (lf 7449944145) (lf 7449944145)))) (node (node (node (lf 11074183301) (lf 17249001711) (lf 7674737329858134196246) (lf 11074183301)) (node (lf 4362330129) (lf 1134990677303123992) (lf 4362330129) (lf 4362330129)) (node (lf 4362543129) (lf 7527046288075924013086) (lf 4362543129) (lf 4362543129)) (node (lf 15101255893) (lf 1071941933532561430) (lf 15101255893) (lf 15101255893))) (node (node (lf 3020005381) (lf 3244321) (lf 1153055656032239652) (lf 3020005381)) (node (lf 12416589961) (lf 1008905279020490804) (lf 12416589961) (lf 12416589961)) (node (lf 12819292335) (lf 8265006130714777223212) (lf 12819292335) (lf 12819292335)) (node (lf 6510321745) (lf 1098987171132375110) (lf 6510321745) (lf 6510321745))) (node (node (lf 82209907429028706310520840) (lf 3457357) (lf 9003083072441500418116) (lf 82209907429028706310520840)) (node (lf 61026049810471) (lf 8264825971336519286800) (lf 61026049810471) (lf 61026049810471)) (node (lf 1908933) (lf 7822284278442500816950) (lf 1908933) (lf 1908933)) (node (lf 15503777959) (lf 8781532959386884407304) (lf 15503777959) (lf 15503777959))) (node (node (lf 87421443301523) (lf 3539325) (lf 87421443301523) (lf 87421443301523)) (node (lf 64325255864357) (lf 9298167898639304491024) (lf 64325255864357) (lf 64325255864357)) (node (lf 6510223439) (lf 882790748243132424) (lf 6510223439) (lf 6510223439)) (node (lf 16443662515) (lf 8781713106670514438158) (lf 16443662515) (lf 16443662515)))) (node (node (node (lf 10134560903) (lf 3187075) (lf 9076545771971115532324) (lf 10134560903)) (node (lf 1368227) (lf 918841536971112478) (lf 1368227) (lf 1368227)) (node (lf 1007677) (lf 810734799580200990) (lf 1007677) (lf 1007677)) (node (lf 778315) (lf 792724802137096230) (lf 778315) (lf 778315))) (node (node (lf 918828891648401540) (lf 3522861) (lf 8781478938181588418608) (lf 918828891648401540)) (node (lf 15772000427) (lf 954870336271843392) (lf 15772000427) (lf 15772000427)) (node (lf 869299194305118384) (lf 7896017207143898185774) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1876131) (lf 1071986464089030764) (lf 1876131) (lf 1876131))) (node (node (lf 1543675923) (lf 3408215) (lf 1153055658985029712) (lf 1543675923)) (node (lf 131403384971407) (lf 7084324422609508073488) (lf 131403384971407) (lf 131403384971407)) (node (lf 44535388921925) (lf 9298167919530025418806) (lf 44535388921925) (lf 44535388921925)) (node (lf 7315742797) (lf 8707529812508821061644) (lf 7315742797) (lf 7315742797))) (node (node (lf 7896026202252887867526) (lf 864780748316999696) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 134702322458773) (lf 774702704026288152) (lf 134702322458773) (lf 134702322458773)) (node (lf 16309199059) (lf 792710508485935116) (lf 16309199059) (lf 16309199059)) (node (lf 139104664461493) (lf 7231916391796985692180) (lf 139104664461493) (lf 139104664461493))))) (node (node (node (node (lf 1597573) (lf 7986913337) (lf 8781587009179482718228) (lf 1597573)) (node (lf 101715094446217) (lf 774708756306296856) (lf 101715094446217) (lf 101715094446217)) (node (lf 135802102669491) (lf 9297969744653746339864) (lf 135802102669491) (lf 135802102669491)) (node (lf 16443482325) (lf 1062934733740933134) (lf 16443482325) (lf 16443482325))) (node (node (lf 10268778631) (lf 3391755) (lf 7305793448880598712356) (lf 10268778631)) (node (lf 10846928735012479320070) (lf 878307491996762156) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 4362575925) (lf 954849988058923038) (lf 4362575925) (lf 4362575925)) (node (lf 794717) (lf 1062946277337956400) (lf 794717) (lf 794717))) (node (node (lf 96217938911367) (lf 3309881) (lf 9076843016143592292400) (lf 96217938911367)) (node (lf 97318390292621) (lf 1135019269370642508) (lf 97318390292621) (lf 97318390292621)) (node (lf 11953940561512599404548) (lf 1135002771931119662) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 6778560549) (lf 6124994647185017716744) (lf 6778560549) (lf 6778560549))) (node (node (lf 5704425477) (lf 3195235) (lf 5704425477) (lf 5704425477)) (node (lf 11215908654132681342992) (lf 7896017190651223769104) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 121509793800333) (lf 9298122895628379537484) (lf 121509793800333) (lf 121509793800333)) (node (lf 9298226494919463764140) (lf 1153018271025725452) (lf 9298226494919463764140) (lf 9298226494919463764140)))) (node (node (node (lf 2483134469) (lf 114852565098911132447113276) (lf 9076536757075279380502) (lf 2483134469)) (node (lf 10551960982613777367054) (lf 107212584894488) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 9076653869361651826838) (lf 9298077831044803428376) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 103367511432038389123694614) (lf 1098963531162615828) (lf 103367511432038389123694614) (lf 103367511432038389123694614))) (node (node (lf 13624254603) (lf 3391773) (lf 1153035864822644772) (lf 13624254603)) (node (lf 12416589991) (lf 107214061289518) (lf 12416589991) (lf 12416589991)) (node (lf 1135012671898681516) (lf 6715425585324827770924) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 6510338127) (lf 891820488761327684) (lf 6510338127) (lf 6510338127))) (node (node (lf 5435957263) (lf 3195205) (lf 8781713129760258621496) (lf 5435957263)) (node (lf 8707709976289488486564) (lf 1135030259721961539) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1035945575395639430) (lf 918833285265195060) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7986798663) (lf 7305703361494888349704) (lf 7986798663) (lf 7986798663))) (node (node (lf 1237015) (lf 3408249) (lf 1237015) (lf 1237015)) (node (lf 16308936883) (lf 918813494055895056) (lf 16308936883) (lf 16308936883)) (node (lf 43435743043599) (lf 129752774959212) (lf 43435743043599) (lf 43435743043599)) (node (lf 7315726385) (lf 6789140487533087719438) (lf 7315726385) (lf 7315726385)))) (node (node (node (lf 1105927) (lf 16577847487) (lf 1153035863883120662) (lf 1105927)) (node (lf 532505) (lf 878296495940796446) (lf 532505) (lf 532505)) (node (lf 101717107974297) (lf 8264916051025648255006) (lf 101717107974297) (lf 101717107974297)) (node (lf 15101255833) (lf 792723704772952100) (lf 15101255833) (lf 15101255833))) (node (node (lf 95117487743115) (lf 3309861) (lf 8781532975879558823974) (lf 95117487743115)) (node (lf 828759099600830600) (lf 864791194952532022) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 1564847) (lf 963864884029276204) (lf 1564847) (lf 1564847)) (node (lf 17248821469) (lf 1062963871671484496) (lf 17248821469) (lf 17248821469))) (node (node (lf 97316511015049) (lf 3408207) (lf 8707908146763358076998) (lf 97316511015049)) (node (lf 91277957943850287122169894) (lf 6641539514444890226704) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1712265) (lf 7822338321638029361206) (lf 1712265) (lf 1712265)) (node (lf 1908965) (lf 8707800026287440527368) (lf 1908965) (lf 1908965))) (node (node (lf 100615985504407) (lf 684626312694005776) (lf 100615985504407) (lf 100615985504407)) (node (lf 93091568025198314593337364) (lf 6715326495137909162008) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 5436448785) (lf 1044920334828765192) (lf 5436448785) (lf 5436448785)) (node (lf 1108019665060905138) (lf 8707538824106122330132) (lf 1108019665060905138) (lf 1108019665060905138)))) (node (node (node (lf 11208351879) (lf 3293443) (lf 7305703376888051138596) (lf 11208351879)) (node (lf 10773132750418740527108) (lf 954870333990141982) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 417835) (lf 9297969747952281223198) (lf 417835) (lf 417835)) (node (lf 1007691) (lf 936839992360697894) (lf 1007691) (lf 1007691))) (node (node (lf 43432789811215) (lf 3457327) (lf 7674728336952530599984) (lf 43432789811215)) (node (lf 1417261) (lf 1008911876090232867) (lf 1417261) (lf 1417261)) (node (lf 1153027620231119024) (lf 7896026214343152943150) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 1892515) (lf 140753327317100) (lf 1892515) (lf 1892515))) (node (node (lf 10134659219) (lf 3539287) (lf 1153055660595642472) (lf 10134659219)) (node (lf 7010555477762724118670) (lf 7895981161854204739600) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 59928820162573) (lf 8265060184905422045248) (lf 59928820162573) (lf 59928820162573)) (node (lf 7315693613) (lf 6493992581253686394892) (lf 7315693613) (lf 7315693613))) (node (node (lf 1677910037) (lf 918823943845543952) (lf 1677910037) (lf 1677910037)) (node (lf 9002839869819446395028) (lf 9297933715856727310360) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 8929188018558074372242) (lf 936833944040112140) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 1135041812513849524) (lf 8707655917696434176020) (lf 1135041812513849524) (lf 1135041812513849524))))) (node (node (node (node (lf 1597575) (lf 206716105818168) (lf 9076861015148939018260) (lf 1597575)) (node (lf 828746454143238280) (lf 810737553325326360) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 135802102669479) (lf 8264961083723387158552) (lf 135802102669479) (lf 135802102669479)) (node (lf 16443416725) (lf 140747891392526) (lf 16443416725) (lf 16443416725))) (node (node (lf 9731907717) (lf 3195149) (lf 7674737337554715590692) (lf 9731907717)) (node (lf 11745419399) (lf 107213927071788) (lf 11745419399) (lf 11745419399)) (node (lf 4094074925) (lf 8265096195010743402526) (lf 4094074925) (lf 4094074925)) (node (lf 8389369933) (lf 1107982275759226928) (lf 8389369933) (lf 8389369933))) (node (node (lf 783713206245908618) (lf 3473723) (lf 9076861030542101807152) (lf 783713206245908618)) (node (lf 130303739125901) (lf 123158389325902) (lf 130303739125901) (lf 130303739125901)) (node (lf 13758931077) (lf 8265105211006091182126) (lf 13758931077) (lf 13758931077)) (node (lf 16443613413) (lf 8707538817509052563464) (lf 16443613413) (lf 16443613413))) (node (node (lf 117108257235091) (lf 3285391) (lf 117108257235091) (lf 117108257235091)) (node (lf 12953460911) (lf 7527091316375616405520) (lf 12953460911) (lf 12953460911)) (node (lf 8117504253868195217548) (lf 1135030259721961550) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7449731119) (lf 8560226075896518934540) (lf 7449731119) (lf 7449731119)))) (node (node (node (lf 4630814725) (lf 141304224653533) (lf 8560081966206000955414) (lf 4630814725)) (node (lf 999886538786652302) (lf 963859940656201752) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 31339772813337) (lf 8265096191712208519192) (lf 31339772813337) (lf 31339772813337)) (node (lf 14967038151) (lf 747682760361295894) (lf 14967038151) (lf 14967038151))) (node (node (lf 7453250302387237781643) (lf 3522845) (lf 9076843009546522525732) (lf 7453250302387237781643)) (node (lf 15637880999) (lf 1008913530592428078) (lf 15637880999) (lf 15637880999)) (node (lf 4362592287) (lf 8264952087519248678956) (lf 4362592287) (lf 4362592287)) (node (lf 6375989279) (lf 1071964473856475204) (lf 6375989279) (lf 6375989279))) (node (node (lf 44531361882121) (lf 3162439) (lf 1153055657374416952) (lf 44531361882121)) (node (lf 8707709976289488437388) (lf 6420151563962208682000) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 13356277897) (lf 1135006070466002996) (lf 13356277897) (lf 13356277897)) (node (lf 16577798375) (lf 8781442887394336833544) (lf 16577798375) (lf 16577798375))) (node (node (lf 30238650327059) (lf 3187075) (lf 30238650327059) (lf 30238650327059)) (node (lf 8929043885775664726162) (lf 954842291477528592) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 100948774286038799349235726) (lf 698136016694919176) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 1657385143260479536) (lf 8781388847497343172622) (lf 1657385143260479536) (lf 1657385143260479536)))) (node (node (node (lf 4764803079) (lf 140753462083774) (lf 1153051257046138902) (lf 4764803079)) (node (lf 794689) (lf 810734798842003486) (lf 794689) (lf 794689)) (node (lf 12953526453) (lf 7527055295275178770462) (lf 12953526453) (lf 12953526453)) (node (lf 1745049) (lf 936838890701586468) (lf 1745049) (lf 1745049))) (node (node (lf 112709673787525) (lf 3227943) (lf 9003074048749571244070) (lf 112709673787525)) (node (lf 1044936280432230536) (lf 918839888039215168) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 4362575921) (lf 8265105209906579554348) (lf 4362575921) (lf 4362575921)) (node (lf 827459) (lf 1107999867945271376) (lf 827459) (lf 827459))) (node (node (lf 114910844559501) (lf 3539279) (lf 1153051260267364422) (lf 114910844559501)) (node (lf 91277957943849737030778894) (lf 711647911196475408) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 1663051) (lf 954863182198456374) (lf 1663051) (lf 1663051)) (node (lf 16040960235) (lf 9003074032256896827400) (lf 16040960235) (lf 16040960235))) (node (node (lf 100615985488019) (lf 878288798419763216) (lf 100615985488019) (lf 100615985488019)) (node (lf 134702322573477) (lf 7822131139562495524888) (lf 134702322573477) (lf 134702322573477)) (node (lf 14027432081) (lf 1107970729612066824) (lf 14027432081) (lf 14027432081)) (node (lf 8389566549) (lf 7305649324896429572116) (lf 8389566549) (lf 8389566549)))) (node (node (node (lf 13356032135) (lf 3449251) (lf 8781442902787499622436) (lf 13356032135)) (node (lf 12148121765) (lf 1008895937332641822) (lf 12148121765) (lf 12148121765)) (node (lf 1564861) (lf 8264961087021922041886) (lf 1564861) (lf 1564861)) (node (lf 1810587) (lf 1098969578946330662) (lf 1810587) (lf 1810587))) (node (node (lf 43433863536647) (lf 3309873) (lf 8560181059691454447664) (lf 43433863536647)) (node (lf 26941055082509) (lf 1135012667535654947) (lf 26941055082509) (lf 26941055082509)) (node (lf 581699) (lf 864786791201767470) (lf 581699) (lf 581699)) (node (lf 1990851) (lf 140753461534830) (lf 1990851) (lf 1990851))) (node (node (lf 14161207443) (lf 3473755) (lf 1153056760375722092) (lf 14161207443)) (node (lf 8781505959783715618958) (lf 6715398548333900709904) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 100344827939109294114947084) (lf 1008911876090347584) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 68726792233005) (lf 8560027917512914272268) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 3825410071) (lf 954842291477438480) (lf 3825410071) (lf 3825410071)) (node (lf 31339772796967) (lf 7527055291976643887128) (lf 31339772796967) (lf 31339772796967)) (node (lf 51132995510293) (lf 1107970729880502284) (lf 51132995510293) (lf 51132995510293)) (node (lf 2023543) (lf 7674674278363839266836) (lf 2023543) (lf 2023543)))))) (node (node (node (node (node (lf 155653) (lf 16577880279) (lf 9076626827968315326484) (lf 155653)) (node (lf 3825410057) (lf 1008913528579162128) (lf 3825410057) (lf 3825410057)) (node (lf 34638307581975) (lf 9297942723055982067736) (lf 34638307581975) (lf 34638307581975)) (node (lf 12544308434414017740820) (lf 747682759824424974) (lf 12544308434414017740820) (lf 12544308434414017740820))) (node (node (lf 1188959098322862084) (lf 3178761) (lf 7305739405685070168100) (lf 1188959098322862084)) (node (lf 99517413499013) (lf 1135014319085289502) (lf 99517413499013) (lf 99517413499013)) (node (lf 1564843) (lf 7896071241543333707806) (lf 1564843) (lf 1564843)) (node (lf 1728667) (lf 828759096714264624) (lf 1728667) (lf 1728667))) (node (node (lf 81605370723245044590043142) (lf 3359031) (lf 8707800048277673082928) (lf 81605370723245044590043142)) (node (lf 90671650296583557193433100) (lf 112163272900684) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 1663171) (lf 918829986730311726) (lf 1663171) (lf 1663171)) (node (lf 7852597349) (lf 7674476113383164837896) (lf 7852597349) (lf 7852597349))) (node (node (lf 3556941843) (lf 3408225) (lf 3556941843) (lf 3556941843)) (node (lf 35737416622097) (lf 7895990169053459496976) (lf 35737416622097) (lf 35737416622097)) (node (lf 112713566560397) (lf 8265105220901695832128) (lf 112713566560397) (lf 112713566560397)) (node (lf 139104127590573) (lf 1153011673955860492) (lf 139104127590573) (lf 139104127590573)))) (node (node (node (lf 1597587) (lf 1007731) (lf 6493992586751244533782) (lf 1597587)) (node (lf 761877) (lf 864780748853870616) (lf 761877) (lf 761877)) (node (lf 105015642742935) (lf 7896071238244798824472) (lf 105015642742935) (lf 105015642742935)) (node (lf 47834326425623) (lf 828747553519894548) (lf 47834326425623) (lf 47834326425623))) (node (node (lf 1187977) (lf 3391763) (lf 9076689887159191650340) (lf 1187977)) (node (lf 100617059360903) (lf 1135001675037114412) (lf 100617059360903) (lf 100617059360903)) (node (lf 1024061) (lf 6715398563727063498796) (lf 1024061) (lf 1024061)) (node (lf 16980386013) (lf 1044936279022436408) (lf 16980386013) (lf 16980386013))) (node (node (lf 1140973581) (lf 3408193) (lf 9076680890955053170744) (lf 1140973581)) (node (lf 130304812916909) (lf 1135023665269669972) (lf 130304812916909) (lf 130304812916909)) (node (lf 56630687948871) (lf 8264961099116549947444) (lf 56630687948871) (lf 56630687948871)) (node (lf 15369543845) (lf 1153011673687425032) (lf 15369543845) (lf 15369543845))) (node (node (lf 117110136283269) (lf 3482023) (lf 117110136283269) (lf 117110136283269)) (node (lf 106114751766673) (lf 9297978747454954586128) (lf 106114751766673) (lf 106114751766673)) (node (lf 44535523139655) (lf 85221547401228) (lf 44535523139655) (lf 44535523139655)) (node (lf 7449976937) (lf 9003074034455920082956) (lf 7449976937) (lf 7449976937)))) (node (node (node (lf 10000375941) (lf 1153060609204125884) (lf 8707691947592964833302) (lf 10000375941)) (node (lf 532511) (lf 1008913529116033048) (lf 532511) (lf 532511)) (node (lf 35737953542169) (lf 6420241643651337650206) (lf 35737953542169) (lf 35737953542169)) (node (lf 135804116164759) (lf 936833944711200790) (lf 135804116164759) (lf 135804116164759))) (node (node (lf 3020038157) (lf 3490079) (lf 1153051257985663012) (lf 3020038157)) (node (lf 12416491657) (lf 954862087988478004) (lf 12416491657) (lf 12416491657)) (node (lf 12953575599) (lf 864785691690139692) (lf 12953575599) (lf 12953575599)) (node (lf 14967038111) (lf 1044943975603830854) (lf 14967038111) (lf 14967038111))) (node (node (lf 5435957257) (lf 3342663) (lf 8781713136357328388164) (lf 5435957257)) (node (lf 61026184060967) (lf 684626313432203280) (lf 61026184060967) (lf 61026184060967)) (node (lf 1712325) (lf 9298167918430513791028) (lf 1712325) (lf 1712325)) (node (lf 16040911015) (lf 8781478916191355863048) (lf 16040911015) (lf 16040911015))) (node (node (lf 84022336846697872777953286) (lf 3441021) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 29140480991253) (lf 9298113855443775946768) (lf 29140480991253) (lf 29140480991253)) (node (lf 53331750412365) (lf 792718755695558664) (lf 53331750412365) (lf 53331750412365)) (node (lf 111830139851395719213236274) (lf 1153030365788028942) (lf 111830139851395719213236274) (lf 111830139851395719213236274)))) (node (node (node (lf 4764917767) (lf 141304224555201) (lf 7674593222366639472676) (lf 4764917767)) (node (lf 303139) (lf 864777994370547742) (lf 303139) (lf 303139)) (node (lf 516157) (lf 9297942726354516951070) (lf 516157) (lf 516157)) (node (lf 761931) (lf 1107975678689460260) (lf 761931) (lf 761931))) (node (node (lf 7527046280383705464964) (lf 3391789) (lf 7674674293757002055728) (lf 7527046280383705464964)) (node (lf 7181033515) (lf 107215269249088) (lf 7181033515) (lf 7181033515)) (node (lf 141300197728441) (lf 7527082325669036064814) (lf 141300197728441) (lf 141300197728441)) (node (lf 1925349) (lf 1108013062084804712) (lf 1925349) (lf 1925349))) (node (node (lf 936845489248256136) (lf 3424597) (lf 9003074071839315427408) (lf 936845489248256136)) (node (lf 131403519221903) (lf 6420241635954756255760) (lf 131403519221903) (lf 131403519221903)) (node (lf 15772246155) (lf 9298113876334496874550) (lf 15772246155) (lf 15772246155)) (node (lf 15772246187) (lf 6493893502061884063756) (lf 15772246187) (lf 15772246187))) (node (node (lf 6715326495144419672198) (lf 810737552788455440) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 134702591025317) (lf 6641602569237720039448) (lf 134702591025317) (lf 134702591025317)) (node (lf 5839167571) (lf 738675560435449868) (lf 5839167571) (lf 5839167571)) (node (lf 139104664576181) (lf 1153011674492731412) (lf 139104664576181) (lf 139104664576181))))) (node (node (node (node (lf 1138821) (lf 16577650871) (lf 9002902902068126203924) (lf 1138821)) (node (lf 101715094462601) (lf 734173610880778264) (lf 101715094462601) (lf 101715094462601)) (node (lf 93696104730989123407855638) (lf 810731501045317656) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 16443416787) (lf 891797947900542990) (lf 16443416787) (lf 16443416787))) (node (node (lf 84122371432583) (lf 3293449) (lf 8781478931584518651940) (lf 84122371432583)) (node (lf 1368103) (lf 819749701120606252) (lf 1368103) (lf 1368103)) (node (lf 1400987) (lf 7822338308443889827870) (lf 1400987) (lf 1400987)) (node (lf 6510321749) (lf 936845489918836784) (lf 6510321749) (lf 6510321749))) (node (node (lf 96216999387271) (lf 3506487) (lf 1153035865627951152) (lf 96216999387271)) (node (lf 90673421238057828838834188) (lf 1008918479804039244) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 46734412128261) (lf 9298077843139431333934) (lf 46734412128261) (lf 46734412128261)) (node (lf 7315693605) (lf 8707529810309797806088) (lf 7315693605) (lf 7315693605))) (node (node (lf 5704458261) (lf 3514795) (lf 5704458261) (lf 5704458261)) (node (lf 4362477613) (lf 7527082309176361648144) (lf 4362477613) (lf 4362477613)) (node (lf 121510062301325) (lf 7896161338824648720460) (lf 121510062301325) (lf 121510062301325)) (node (lf 1135037413930598572) (lf 8781442889593360089100) (lf 1135037413930598572) (lf 1135037413930598572)))) (node (node (node (lf 1409359877) (lf 14020088513050675347516) (lf 8560027923010472411158) (lf 1409359877)) (node (lf 1279072875734794252) (lf 918841536568459288) (lf 1279072875734794252) (lf 1279072875734794252)) (node (lf 9076653869361651925158) (lf 7822338305145354944536) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 12618104422856248672278) (lf 1044920335634071572) (lf 12618104422856248672278) (lf 12618104422856248672278))) (node (node (lf 9814001136676590682123) (lf 3277079) (lf 8781587017975575740452) (lf 9814001136676590682123)) (node (lf 12416508069) (lf 918829992434565166) (lf 12416508069) (lf 12416508069)) (node (lf 12685058221) (lf 7822203208151649861676) (lf 12685058221) (lf 12685058221)) (node (lf 1135030266232471756) (lf 1107986673805738040) (lf 1135030266232471756) (lf 1135030266232471756))) (node (node (lf 26939175854089) (lf 3522881) (lf 8781587028970692018232) (lf 26939175854089)) (node (lf 130303739076749) (lf 1008923977362178134) (lf 130303739076749) (lf 130303739076749)) (node (lf 12027736546106338197510) (lf 7896071253637961613364) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 7047274535) (lf 8781397851398063046664) (lf 7047274535) (lf 7047274535))) (node (node (lf 7822230218758660702340) (lf 3424627) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 3691421747) (lf 7896071233846752313360) (lf 3691421747) (lf 3691421747)) (node (lf 44535523106831) (lf 96767426125872) (lf 44535523106831) (lf 44535523106831)) (node (lf 7449944113) (lf 6051207674188580175886) (lf 7449944113) (lf 7449944113)))) (node (node (node (lf 13221666949) (lf 17249001695) (lf 1153030366324899862) (lf 13221666949)) (node (lf 6509813777) (lf 1135014318682636312) (lf 6509813777) (lf 6509813777)) (node (lf 11511056563710617616408) (lf 774706002561171486) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 1761493) (lf 1098963531296833558) (lf 1761493) (lf 1761493))) (node (node (lf 5167489029) (lf 3178789) (lf 8781442903887011250214) (lf 5167489029)) (node (lf 15637881009) (lf 1008913530995081268) (lf 15637881009) (lf 15637881009)) (node (lf 12819292319) (lf 9298023798844391161900) (lf 12819292319) (lf 12819292319)) (node (lf 1585320401457348688) (lf 1107994370387132486) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 79724190736521) (lf 3490125) (lf 1153052359644790852) (lf 79724190736521)) (node (lf 34637770711055) (lf 9297843639466133225488) (lf 34637770711055) (lf 34637770711055)) (node (lf 1613961) (lf 7896071254737473241142) (lf 1613961) (lf 1613961)) (node (lf 1908841) (lf 7674737322161552801800) (lf 1908841) (lf 1908841))) (node (node (lf 100615582834835) (lf 3383707) (lf 100615582834835) (lf 100615582834835)) (node (lf 64324987297813) (lf 6346391613663047041048) (lf 64324987297813) (lf 64324987297813)) (node (lf 53331750412305) (lf 891797947497889800) (lf 53331750412305) (lf 53331750412305)) (node (lf 16577880275) (lf 9076861011850404134926) (lf 16577880275) (lf 16577880275)))) (node (node (node (lf 11208302727) (lf 3195139) (lf 1153012775078117412) (lf 11208302727)) (node (lf 1400995) (lf 89620801503262) (lf 1400995) (lf 1400995)) (node (lf 516147) (lf 7822230222052832739358) (lf 516147) (lf 516147)) (node (lf 1007711) (lf 828753601303609382) (lf 1007711) (lf 1007711))) (node (node (lf 1171471) (lf 3359023) (lf 9002839867066505691184) (lf 1171471)) (node (lf 11745452171) (lf 963875884313002048) (lf 11745452171) (lf 11745452171)) (node (lf 9445602264933595545776) (lf 8264952088618760306734) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1925351) (lf 1099008061853302892) (lf 1925351) (lf 1925351))) (node (node (lf 3422724115) (lf 3424599) (lf 8781713156148537688168) (lf 3422724115)) (node (lf 131404458746023) (lf 7527046280379342618640) (lf 131404458746023) (lf 131404458746023)) (node (lf 42336231399437) (lf 918839882334961728) (lf 42336231399437) (lf 42336231399437)) (node (lf 7315742765) (lf 9002677717688710758412) (lf 7315742765) (lf 7315742765))) (node (node (lf 7896026205551489900678) (lf 864770297789153296) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 6936804533563976614036) (lf 7822194189957278826520) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 16309215443) (lf 828747552983023628) (lf 16309215443) (lf 16309215443)) (node (lf 139104664330421) (lf 7305703368091958116372) (lf 139104664330421) (lf 139104664330421))))) (node (node (node (node (lf 1138823) (lf 7986815033) (lf 9002947938064399990804) (lf 1138823)) (node (lf 10268876937) (lf 878296495538143256) (lf 10268876937) (lf 10268876937)) (node (lf 105015777091751) (lf 7084369463003828371480) (lf 105015777091751) (lf 105015777091751)) (node (lf 14832803989) (lf 1071941932995690510) (lf 14832803989) (lf 14832803989))) (node (node (lf 1122439) (lf 3440907) (lf 7674728330355460833316) (lf 1122439)) (node (lf 10847144907794593103878) (lf 918828892922937388) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 4362575917) (lf 963857187447881758) (lf 4362575917) (lf 4362575917)) (node (lf 6241820749) (lf 1071953478740197424) (lf 6241820749) (lf 6241820749))) (node (node (lf 6420178585566483398790) (lf 3359035) (lf 1153049059767681072) (lf 6420178585566483398790)) (node (lf 130304007577771) (lf 116553870327875) (lf 130304007577771) (lf 130304007577771)) (node (lf 11953940565910645915652) (lf 7896161322331974303790) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 15906709733) (lf 6493929528659879837704) (lf 15906709733) (lf 15906709733))) (node (node (lf 5704687637) (lf 3309923) (lf 5704687637) (lf 5704687637)) (node (lf 11879702701) (lf 8264952072126085890064) (lf 11879702701) (lf 11879702701)) (node (lf 130305886822541) (lf 9298167931624653324364) (lf 130305886822541) (lf 130305886822541)) (node (lf 1135037413527748780) (lf 8707691942095406694412) (lf 1135037413527748780) (lf 1135037413527748780)))) (node (node (node (lf 4630618117) (lf 141304224719085) (lf 1153011674626949142) (lf 4630618117)) (node (lf 105014031999119) (lf 954852741401444376) (lf 105014031999119) (lf 105014031999119)) (node (lf 9076653868811560468630) (lf 963853888912998424) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14430134471) (lf 140747891441684) (lf 14430134471) (lf 14430134471))) (node (node (lf 11476787339) (lf 3440925) (lf 8707908128071660404772) (lf 11476787339)) (node (lf 11879637129) (lf 954858784151855150) (lf 11879637129) (lf 11879637129)) (node (lf 1564735) (lf 7527082324569524437036) (lf 1564735) (lf 1564735)) (node (lf 6510338079) (lf 936856485035114564) (lf 6510338079) (lf 6510338079))) (node (node (lf 44533509398543) (lf 3227973) (lf 9076861034940148318264) (lf 44533509398543)) (node (lf 8707655931444491223180) (lf 1135030264486920288) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 14027382981) (lf 8265060178308352278580) (lf 14027382981) (lf 14027382981)) (node (lf 7986798631) (lf 7674638242969750470664) (lf 7986798631) (lf 7986798631))) (node (node (lf 30238650343447) (lf 3424633) (lf 30238650343447) (lf 30238650343447)) (node (lf 12282388627) (lf 7822338300747308433424) (lf 12282388627) (lf 12282388627)) (node (lf 61029271330887) (lf 130852286586990) (lf 61029271330887) (lf 61029271330887)) (node (lf 7315529777) (lf 7305649321597894688782) (lf 7315529777) (lf 7315529777)))) (node (node (node (lf 1006706695) (lf 140753999085790) (lf 8707908120375079010326) (lf 1006706695)) (node (lf 794649) (lf 783715955963707422) (lf 794649) (lf 794649)) (node (lf 12953526455) (lf 9297933719155262193694) (lf 12953526455) (lf 12953526455)) (node (lf 1761433) (lf 882795697320525860) (lf 1761433) (lf 1761433))) (node (node (lf 112709673787531) (lf 3326245) (lf 8560181054193896308774) (lf 112709673787531)) (node (lf 1044936280432230564) (lf 1008906383028650038) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 1564831) (lf 1008900880974069804) (lf 1564831) (lf 1564831)) (node (lf 17248821457) (lf 1071971070926241872) (lf 17248821457) (lf 17248821457))) (node (node (lf 114908697059465) (lf 3440975) (lf 8781713137456840015942) (lf 114908697059465)) (node (lf 91277957880799342247591950) (lf 6715326490739862650896) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 15638077577) (lf 7896125297933001785398) (lf 15638077577) (lf 15638077577)) (node (lf 1925227) (lf 8781587002582412951560) (lf 1925227) (lf 1925227))) (node (node (lf 118208171548823) (lf 878285499884830736) (lf 118208171548823) (lf 118208171548823)) (node (lf 93091568025198314593222676) (lf 7084261376612771282968) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 6510223377) (lf 1062934733338279944) (lf 6510223377) (lf 6510223377)) (node (lf 2007157) (lf 9002686729286012026900) (lf 2007157) (lf 2007157)))) (node (node (node (lf 13355835527) (lf 3326211) (lf 7674638258362913259556) (lf 13355835527)) (node (lf 10773348923200854310916) (lf 963857187447791646) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1007667) (lf 7084369466302363254814) (lf 1007667) (lf 1007667)) (node (lf 12765696389844770111562) (lf 1044926383417786406) (lf 12765696389844770111562) (lf 12765696389844770111562))) (node (node (lf 43433863553039) (lf 3506479) (lf 8781532981377116962864) (lf 43433863553039)) (node (lf 26941055131685) (lf 1008911880586788928) (lf 26941055131685) (lf 26941055131685)) (node (lf 1153027620096901296) (lf 8264961095818015064110) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 1990891) (lf 140753327054956) (lf 1990891) (lf 1990891))) (node (node (lf 12013707411) (lf 3359067) (lf 9076870070726705397868) (lf 12013707411)) (node (lf 8781505959783715651750) (lf 8264916043329066860560) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 59928551661581) (lf 9298077853035035983936) (lf 59928551661581) (lf 59928551661581)) (node (lf 8389501005) (lf 6789140486433576091660) (lf 8389501005) (lf 8389501005))) (node (node (lf 13745439023113) (lf 918841536031588368) (lf 13745439023113) (lf 13745439023113)) (node (lf 9002857884217955877012) (lf 6641611576436974796824) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1744981) (lf 1044920335097200652) (lf 1744981) (lf 1744981)) (node (lf 1103514964915290292) (lf 8781442893991406600212) (lf 1103514964915290292) (lf 1103514964915290292))))) (node (node (node (node (lf 1204363) (lf 1693418338862825528) (lf 1153051256911921172) (lf 1204363)) (node (lf 1302683) (lf 810731500307120152) (lf 1302683) (lf 1302683)) (node (lf 135802102669463) (lf 9297978751853001097240) (lf 135802102669463) (lf 135802102669463)) (node (lf 134705007206549) (lf 698140415546802196) (lf 134705007206549) (lf 134705007206549))) (node (node (lf 10268778629) (lf 3244301) (lf 8560181053094384680996) (lf 10268778629)) (node (lf 15503581351) (lf 954870334929666092) (lf 15503581351) (lf 15503581351)) (node (lf 499765) (lf 9298113863140357341214) (lf 499765) (lf 499765)) (node (lf 761933) (lf 140749300785200) (lf 761933) (lf 761933))) (node (node (lf 783713206245908614) (lf 3506491) (lf 1153051258790969392) (lf 783713206245908614)) (node (lf 103915728511141) (lf 138546787237955) (lf 103915728511141) (lf 103915728511141)) (node (lf 14295801989) (lf 9298122879135705120814) (lf 14295801989) (lf 14295801989)) (node (lf 15906676933) (lf 1153003977105915912) (lf 15906676933) (lf 15906676933))) (node (node (lf 117110136283283) (lf 3375473) (lf 117110136283283) (lf 117110136283283)) (node (lf 11879702673) (lf 819734302253563920) (lf 11879702673) (lf 11879702673)) (node (lf 8707800064226900869260) (lf 9298122900026426048596) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 61030076637231) (lf 8707800028486463782924) (lf 61030076637231) (lf 61030076637231)))) (node (node (node (lf 9463472261) (lf 141304224653501) (lf 8707655918795945803798) (lf 9463472261)) (node (lf 999903581552459926) (lf 963853888912908312) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 3825655861) (lf 9298113859841822457880) (lf 3825655861) (lf 3825655861)) (node (lf 16577650887) (lf 792718756635082774) (lf 16577650887) (lf 16577650887))) (node (node (lf 1155085) (lf 3359007) (lf 1153049058962374692) (lf 1155085)) (node (lf 15637733513) (lf 819754099167117364) (lf 15637733513) (lf 15637733513)) (node (lf 4228309039) (lf 9297969755648862617644) (lf 4228309039) (lf 4228309039)) (node (lf 15101321431) (lf 1098986071620747332) (lf 15101321431) (lf 15101321431))) (node (node (lf 3288473613) (lf 3211591) (lf 8781541999571487998020) (lf 3288473613)) (node (lf 1433647) (lf 6641512492847125954576) (lf 1433647) (lf 1433647)) (node (lf 1712327) (lf 7896161325630509187124) (lf 1712327) (lf 1712327)) (node (lf 15638257863) (lf 9002803816279254106120) (lf 15638257863) (lf 15638257863))) (node (node (lf 47830836371475) (lf 3219847) (lf 47830836371475) (lf 47830836371475)) (node (lf 1482805) (lf 963849490866487312) (lf 1482805) (lf 1482805)) (node (lf 100949364581849158054887438) (lf 698139315229851656) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 1657385143260282928) (lf 9076536752677232869390) (lf 1657385143260282928) (lf 1657385143260282928)))) (node (node (node (lf 1543626759) (lf 135255903944894) (lf 6494001601647080685604) (lf 1543626759)) (node (lf 4362280977) (lf 819744752982736926) (lf 4362280977) (lf 4362280977)) (node (lf 106115288703129) (lf 783713201815928862) (lf 106115288703129) (lf 106115288703129)) (node (lf 1843353) (lf 1044925283906158628) (lf 1843353) (lf 1843353))) (node (node (lf 112711552868493) (lf 3260711) (lf 9076861025044543668262) (lf 112711552868493)) (node (lf 1044936280432214152) (lf 918839882200670272) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 4362543153) (lf 9298122878036193493036) (lf 4362543153) (lf 4362543153)) (node (lf 827427) (lf 140751448268880) (lf 827427) (lf 827427))) (node (node (lf 792713258540826760) (lf 3178833) (lf 1153052359779008582) (lf 792713258540826760)) (node (lf 97318524510351) (lf 7822131135164449013776) (lf 97318524510351) (lf 97318524510351)) (node (lf 5302231115) (lf 1008906378532208694) (lf 5302231115) (lf 5302231115)) (node (lf 15906726091) (lf 9076861008551869251592) (lf 15906726091) (lf 15906726091))) (node (node (lf 118208171532435) (lf 774708755769425936) (lf 118208171532435) (lf 118208171532435)) (node (lf 134702322573461) (lf 7895918115857467949080) (lf 134702322573461) (lf 134702322573461)) (node (lf 123709085556881) (lf 140747891343368) (lf 123709085556881) (lf 123709085556881)) (node (lf 8389566517) (lf 7674584206371291693076) (lf 8389566517) (lf 8389566517)))) (node (node (node (lf 7305658333200028598407) (lf 3482023) (lf 9002803831672416895012) (lf 7305658333200028598407)) (node (lf 11611185285) (lf 1008893184392585246) (lf 11611185285) (lf 11611185285)) (node (lf 1548467) (lf 9297978755151535980574) (lf 1548467) (lf 1548467)) (node (lf 1827027) (lf 1107976778201088038) (lf 1827027) (lf 1827027))) (node (node (lf 43433863667727) (lf 3375413) (lf 8707755012281399296048) (lf 43433863667727)) (node (lf 59926672416805) (lf 1135012670153392192) (lf 59926672416805) (lf 59926672416805)) (node (lf 614467) (lf 7822284274044454305838) (lf 614467) (lf 614467)) (node (lf 1990819) (lf 1108019659154571380) (lf 1990819) (lf 1990819))) (node (node (lf 14161436819) (lf 3490139) (lf 14161436819) (lf 14161436819)) (node (lf 1450033) (lf 7084333429808762830864) (lf 1450033) (lf 1450033)) (node (lf 100344827939107644646129676) (lf 1135012667535769664) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 139104127639757) (lf 8707601870102859120652) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 31337759301641) (lf 954870333050617872) (lf 31337759301641) (lf 31337759301641)) (node (lf 31339772698647) (lf 783709903281045528) (lf 31339772698647) (lf 31339772698647)) (node (lf 64327135043605) (lf 140747891376140) (lf 64327135043605) (lf 64327135043605)) (node (lf 7986896983) (lf 8560117993903508357140) (lf 7986896983) (lf 7986896983)))))) (node (node (node (node (node (lf 90119) (lf 16577880247) (lf 9002893894868871446548) (lf 90119)) (node (lf 10330428896601853558792) (lf 1134996725959720976) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 65424633159703) (lf 6715425574329711493144) (lf 65424633159703) (lf 65424633159703)) (node (lf 102762974726246480931749908) (lf 792718756098211854) (lf 102762974726246480931749908) (lf 102762974726246480931749908))) (node (node (lf 1188963496369373188) (lf 3211529) (lf 7674674287159932289060) (lf 1188963496369373188)) (node (lf 125906229502117) (lf 783720904101576748) (lf 125906229502117) (lf 125906229502117)) (node (lf 1564827) (lf 8265006123018195828766) (lf 1564827) (lf 1564827)) (node (lf 1663131) (lf 882802294390292528) (lf 1663131) (lf 1663131))) (node (node (lf 87420906365067) (lf 3408183) (lf 8781587024572645507120) (lf 87420906365067)) (node (lf 90673421238059478307651620) (lf 954875284275494988) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1728707) (lf 7822338317239982850094) (lf 1728707) (lf 1728707)) (node (lf 7047258181) (lf 8707493781512778776584) (lf 7047258181) (lf 7047258181))) (node (node (lf 5704425491) (lf 3440993) (lf 5704425491) (lf 5704425491)) (node (lf 4362477615) (lf 8264925050528321617936) (lf 4362477615) (lf 4362477615)) (node (lf 130305886871693) (lf 9298122889031309770816) (lf 130305886871693) (lf 130305886871693)) (node (lf 130307497500845) (lf 6789194529629104635916) (lf 130307497500845) (lf 130307497500845)))) (node (node (node (lf 7158066364012550996100) (lf 1007723) (lf 6789140491931134230550) (lf 7158066364012550996100)) (node (lf 499725) (lf 864774695835664408) (lf 499725) (lf 499725)) (node (lf 135802505322663) (lf 8265006119719660945432) (lf 135802505322663) (lf 135802505322663)) (node (lf 65426780905495) (lf 882790749048438804) (lf 65426780905495) (lf 65426780905495))) (node (node (lf 1253513) (lf 3424531) (lf 1153030367264423972) (lf 1253513)) (node (lf 127005875364007) (lf 1135014320024813612) (lf 127005875364007) (lf 127005875364007)) (node (lf 12953559221) (lf 7084333445201925619756) (lf 12953559221) (lf 12953559221)) (node (lf 14832804045) (lf 1062950677531951160) (lf 14832804045) (lf 14832804045))) (node (node (lf 26939175854093) (lf 3440961) (lf 9076689898154307928120) (lf 26939175854093)) (node (lf 130304007577741) (lf 1135023662652096579) (lf 130304007577741) (lf 130304007577741)) (node (lf 47834057990151) (lf 9297978767246163886132) (lf 47834057990151) (lf 47834057990151)) (node (lf 1892455) (lf 6494001586253917896712) (lf 1892455) (lf 1892455))) (node (node (lf 810731505810817156) (lf 3539313) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 12953460881) (lf 7527136352371890192400) (lf 12953460881) (lf 12953460881)) (node (lf 44535523139599) (lf 85221681618958) (lf 44535523139599) (lf 44535523139599)) (node (lf 7449976913) (lf 9076861010750892507148) (lf 7449976913) (lf 7449976913)))) (node (node (node (lf 11074117765) (lf 1153060608667254972) (lf 9002839852772854530070) (lf 11074117765)) (node (lf 794655) (lf 1134990677302861848) (lf 794655) (lf 794655)) (node (lf 4362543157) (lf 6641602572536254922782) (lf 4362543157) (lf 4362543157)) (node (lf 135804116066455) (lf 1044920335768289302) (lf 135804116066455) (lf 135804116066455))) (node (node (lf 5167521805) (lf 3522847) (lf 9003083054849314373668) (lf 5167521805)) (node (lf 15637880997) (lf 954870335466537012) (lf 15637880997) (lf 15637880997)) (node (lf 12953575583) (lf 7822284272944942678060) (lf 12953575583) (lf 12953575583)) (node (lf 1826975) (lf 1062958374113345606) (lf 1826975) (lf 1826975))) (node (node (lf 44533509398537) (lf 3375437) (lf 9076861041537218084932) (lf 44533509398537)) (node (lf 61026184060943) (lf 7822104113566684741648) (lf 61026184060943) (lf 61026184060943)) (node (lf 15638077637) (lf 7527136373262611120182) (lf 15638077637) (lf 15638077637)) (node (lf 16577781959) (lf 9076626821371245559816) (lf 16577781959) (lf 16577781959))) (node (node (lf 84023517438318590189256710) (lf 3473789) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 64324987412517) (lf 8265105194513416765456) (lf 64324987412517) (lf 64324987412517)) (node (lf 5436465229) (lf 792708309462679560) (lf 5436465229) (lf 5436465229)) (node (lf 16577896691) (lf 8781587005880947834894) (lf 16577896691) (lf 16577896691)))) (node (node (node (lf 4765048839) (lf 141304157438144) (lf 8560036937906308562980) (lf 4765048839)) (node (lf 319523) (lf 878307491057238046) (lf 319523) (lf 319523)) (node (lf 499763) (lf 7084360459103108497438) (lf 499763) (lf 499763)) (node (lf 1007709) (lf 140748495478820) (lf 1007709) (lf 1007709))) (node (node (lf 918828891648401546) (lf 3457325) (lf 8560118009296671146032) (lf 918828891648401546)) (node (lf 11745468587) (lf 954868685058244672) (lf 11745468587) (lf 11745468587)) (node (lf 141300197728433) (lf 810743595673223214) (lf 141300197728433) (lf 141300197728433)) (node (lf 1990885) (lf 1108013059937321064) (lf 1990885) (lf 1990885))) (node (node (lf 936845489248239752) (lf 3539285) (lf 9076861048134287851600) (lf 936845489248239752)) (node (lf 96218744414351) (lf 6641602564839673528336) (lf 96218744414351) (lf 96218744414351)) (node (lf 1053954476615417994) (lf 8265105215404137693238) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 1071986469458493610) (lf 7674485122781442850828) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 7895918115861830975622) (lf 819744752043212816) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 134702591025301) (lf 7084324427007554584600) (lf 134702591025301) (lf 134702591025301)) (node (lf 7718215763) (lf 747682759690207244) (lf 7718215763) (lf 7718215763)) (node (lf 134706483601589) (lf 9002758786880050085908) (lf 134706483601589) (lf 134706483601589))))) (node (node (node (node (lf 1204357) (lf 1112522164304265398) (lf 1153030366190682132) (lf 1204357)) (node (lf 10268893321) (lf 711652308504789016) (lf 10268893321) (lf 10268893321)) (node (lf 93696104730988573316399126) (lf 7822230218754297856024) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 14295916693) (lf 936833944174329870) (lf 14295916693) (lf 14295916693))) (node (node (lf 9731907719) (lf 3326217) (lf 9076626836764408348708) (lf 9731907719)) (node (lf 30239724199943) (lf 864785697394393132) (lf 30239724199943) (lf 30239724199943)) (node (lf 855787295240175770) (lf 8265060166213724373022) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 6510321741) (lf 1044931880975925296) (lf 6510321741) (lf 6510321741))) (node (node (lf 96217938927759) (lf 3522871) (lf 8707908134668730171440) (lf 96217938927759)) (node (lf 90673421238059478307602444) (lf 1135019267223158860) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 11953940565911115702338) (lf 954858784151945262) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 7852564549) (lf 9002677715489687502856) (lf 7852564549) (lf 7852564549))) (node (node (lf 46732801155093) (lf 3539297) (lf 46732801155093) (lf 46732801155093)) (node (lf 3288702993) (lf 810727102998806544) (lf 3288702993) (lf 3288702993)) (node (lf 130306155323533) (lf 9298113888429124780108) (lf 130306155323533) (lf 130306155323533)) (node (lf 1067481769849749676) (lf 9002803818478277361676) (lf 1067481769849749676) (lf 1067481769849749676)))) (node (node (node (lf 2483101701) (lf 14020088513050675216444) (lf 8707601875600417259542) (lf 2483101701)) (node (lf 1302559) (lf 89620398850072) (lf 1302559) (lf 1302559)) (node (lf 9076653869361651925142) (lf 7896125281440327368728) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 12618104419007622332438) (lf 1062934734143586324) (lf 12618104419007622332438) (lf 12618104419007622332438))) (node (node (lf 9597722763) (lf 3424537) (lf 9002947946860493013028) (lf 9597722763)) (node (lf 11208532105) (lf 918841538044854318) (lf 11208532105) (lf 11208532105)) (node (lf 16980091061) (lf 8264925065921484406828) (lf 16980091061) (lf 16980091061)) (node (lf 1826911) (lf 1107986671658254392) (lf 1826911) (lf 1826911))) (node (node (lf 44531361898505) (lf 3547567) (lf 9076734934150581715000) (lf 44531361898505)) (node (lf 130304812884109) (lf 1135024762163740739) (lf 130304812884109) (lf 130304812884109)) (node (lf 12027736550504384708614) (lf 8265006135112823734324) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7449927751) (lf 6789194527430081380360) (lf 7449927751) (lf 7449927751))) (node (node (lf 954862087049461892) (lf 3252619) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 12282405043) (lf 8265006115321614434320) (lf 12282405043) (lf 12282405043)) (node (lf 61028331806735) (lf 107762542403652) (lf 61028331806735) (lf 61028331806735)) (node (lf 7449747505) (lf 6125057700878335901710) (lf 7449747505) (lf 7449747505)))) (node (node (node (lf 13221798021) (lf 17248936159) (lf 8560226081394077073430) (lf 13221798021)) (node (lf 6510092319) (lf 774708756708950046) (lf 6510092319) (lf 6510092319)) (node (lf 106115288719541) (lf 7822194193255813709854) (lf 106115288719541) (lf 106115288719541)) (node (lf 14430150809) (lf 1107970730551590934) (lf 14430150809) (lf 14430150809))) (node (node (lf 5167751181) (lf 3195173) (lf 9002803832771928522790) (lf 5167751181)) (node (lf 15637815433) (lf 1135006073083625524) (lf 15637815433) (lf 15637815433)) (node (lf 1564855) (lf 7822338316140471222316) (lf 1564855) (lf 1564855)) (node (lf 17248821471) (lf 140750777180230) (lf 17248821471) (lf 17248821471))) (node (node (lf 97316511015053) (lf 3539277) (lf 8707800060372300988486) (lf 97316511015053)) (node (lf 61026049777679) (lf 6346391609265000529936) (lf 61026049777679) (lf 61026049777679)) (node (lf 15637979273) (lf 8265006136212335362102) (lf 15637979273) (lf 15637979273)) (node (lf 860261) (lf 8781541966586139164680) (lf 860261) (lf 860261))) (node (node (lf 118207768879251) (lf 123158389325859) (lf 118207768879251) (lf 118207768879251)) (node (lf 93089501971846011145191444) (lf 6420178589958019465240) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 5436465169) (lf 936833943771676680) (lf 5436465169) (lf 5436465169)) (node (lf 16577880243) (lf 1153051256509267982) (lf 16577880243) (lf 16577880243)))) (node (node (node (lf 13355786375) (lf 3219847) (lf 6789194542823244169252) (lf 13355786375)) (node (lf 1466531) (lf 86866653634590) (lf 1466531) (lf 1466531)) (node (lf 516139) (lf 7896017198347805163550) (lf 516139) (lf 516139)) (node (lf 680011) (lf 882796796832153638) (lf 680011) (lf 680011))) (node (node (lf 25839664226315) (lf 3408175) (lf 9076626843361478115376) (lf 25839664226315)) (node (lf 15772016811) (lf 963875879145463872) (lf 15772016811) (lf 15772016811)) (node (lf 1153027620231151800) (lf 9297969756748374245422) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1990887) (lf 1108015261108060268) (lf 1990887) (lf 1990887))) (node (node (lf 5570207763) (lf 3473751) (lf 9076861061328427384936) (lf 5570207763)) (node (lf 131403384938639) (lf 774698305979777040) (lf 131403384938639) (lf 131403384938639)) (node (lf 59928820162629) (lf 7822338327135587500096) (lf 59928820162629) (lf 59928820162629)) (node (lf 8389501029) (lf 1153002877862707212) (lf 8389501029) (lf 8389501029))) (node (node (lf 7896026205551422750854) (lf 878307490117713936) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 9002857885867424759972) (lf 7895981166252251250712) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14430134419) (lf 882790748511567884) (lf 14430134419) (lf 14430134419)) (node (lf 1135041812513980628) (lf 7674638249566820237332) (lf 1135041812513980628) (lf 1135041812513980628))))) (node (node (node (node (lf 1204359) (lf 7852597305) (lf 1153035863748902932) (lf 1204359)) (node (lf 12416393365) (lf 783709901133471768) (lf 12416393365) (lf 12416393365)) (node (lf 105015777091735) (lf 7527091320773662916632) (lf 105015777091735) (lf 105015777091735)) (node (lf 16443416773) (lf 1098963530759962638) (lf 16443416773) (lf 16443416773))) (node (node (lf 84122371432581) (lf 3490059) (lf 8560172045895129923620) (lf 84122371432581)) (node (lf 10847144912192639614982) (lf 918841537910636588) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 532541) (lf 1008893184392675358) (lf 532541) (lf 532541)) (node (lf 8389369941) (lf 1071953476592713776) (lf 8389369941) (lf 8389369941))) (node (node (lf 711647915559436422) (lf 3391803) (lf 8781713125362212110384) (lf 711647915559436422)) (node (lf 95119232770189) (lf 117653516173379) (lf 95119232770189) (lf 95119232770189)) (node (lf 14295867589) (lf 8265096203806836424750) (lf 14295867589) (lf 14295867589)) (node (lf 16443580645) (lf 7305586267904576503816) (lf 16443580645) (lf 16443580645))) (node (node (lf 83418980840614172431630340) (lf 3342691) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 106114751783085) (lf 9297969740255699828752) (lf 106114751783085) (lf 106114751783085)) (node (lf 130306960629901) (lf 1135023662652096590) (lf 130306960629901) (lf 130306960629901)) (node (lf 1957999) (lf 8781478918390379118604) (lf 1957999) (lf 1957999)))) (node (node (node (lf 2483200005) (lf 141304224719069) (lf 7305658333195195957270) (lf 2483200005)) (node (lf 122606218043535) (lf 954846689523949592) (lf 122606218043535) (lf 122606218043535)) (node (lf 1515577) (lf 1008889885857792024) (lf 1515577) (lf 1515577)) (node (lf 16577650899) (lf 140747421474836) (lf 16577650899) (lf 16577650899))) (node (node (lf 13624270987) (lf 3473693) (lf 8781695104366632828964) (lf 13624270987)) (node (lf 15637815463) (lf 1008901984982138926) (lf 15637815463) (lf 15637815463)) (node (lf 4362592311) (lf 810742496161595436) (lf 4362592311) (lf 4362592311)) (node (lf 6376054863) (lf 1044942876092203076) (lf 6376054863) (lf 6376054863))) (node (node (lf 1140957193) (lf 3293509) (lf 1153051259327840312) (lf 1140957193)) (node (lf 8707709976289488486540) (lf 5829855753602429288464) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1630405) (lf 9298077846437966217268) (lf 1630405) (lf 1630405)) (node (lf 6912794663) (lf 8560081958509419560968) (lf 6912794663) (lf 6912794663))) (node (node (lf 47830836387863) (lf 3449251) (lf 47830836387863) (lf 47830836387863)) (node (lf 16308953267) (lf 8265060158517142978576) (lf 16308953267) (lf 16308953267)) (node (lf 52232104501263) (lf 135250333098102) (lf 52232104501263) (lf 52232104501263)) (node (lf 7047094321) (lf 7674584203072756809742) (lf 7047094321) (lf 7047094321)))) (node (node (node (lf 1543577607) (lf 140753999085758) (lf 8781713111068560949270) (lf 1543577607)) (node (lf 532497) (lf 783713201077731358) (lf 532497) (lf 532497)) (node (lf 106115288719513) (lf 6641611579735509680158) (lf 106115288719513) (lf 106115288719513)) (node (lf 1843413) (lf 891802896575283236) (lf 1843413) (lf 1843413))) (node (node (lf 112711552835723) (lf 3162407) (lf 1153035864956862502) (lf 112711552835723)) (node (lf 1044931881714614408) (lf 1008906378532118582) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 1581121) (lf 7896161321232462676012) (lf 1581121) (lf 1581121)) (node (lf 1153045214564942032) (lf 1071971068778758224) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 114910844559503) (lf 3457359) (lf 9003074066341757288518) (lf 114910844559503)) (node (lf 91277957943850287122169870) (lf 7084261372214724771856) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1908873) (lf 8265060179407863906358) (lf 1908873) (lf 1908873)) (node (lf 7449976939) (lf 1153035862943596552) (lf 7449976939) (lf 7449976939))) (node (node (lf 100615582834823) (lf 734173610343907344) (lf 100615582834823) (lf 100615582834823)) (node (lf 101716973740197) (lf 7526983234382605828120) (lf 101716973740197) (lf 101716973740197)) (node (lf 12396644407632502292496) (lf 1071941932593037320) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 7852679253) (lf 6493992585651732906004) (lf 7852679253) (lf 7852679253)))) (node (node (node (lf 11208417415) (lf 3350935) (lf 8560081973902582349860) (lf 11208417415)) (node (lf 10773348927598900822020) (lf 963877533244899358) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1007659) (lf 7822239229252087496734) (lf 1007659) (lf 1007659)) (node (lf 1827037) (lf 1062940781927301158) (lf 1827037) (lf 1827037))) (node (node (lf 43432789794827) (lf 3522863) (lf 1153029268558086192) (lf 43432789794827)) (node (lf 26941055131661) (lf 1008911876090257472) (lf 26941055131661) (lf 26941055131661)) (node (lf 1597507) (lf 9297978763947629002798) (lf 1597507) (lf 1597507)) (node (lf 1925315) (lf 1099009161364930670) (lf 1925315) (lf 1925315))) (node (node (lf 14161191059) (lf 3391835) (lf 9076897092324469669996) (lf 14161191059)) (node (lf 8781442908838841073806) (lf 9297933711458680799248) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 100344827939109294114947140) (lf 954868679756595264) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 8389500973) (lf 7305649320498383061004) (lf 8389500973) (lf 8389500973))) (node (node (lf 31337759301653) (lf 89619861979152) (lf 31337759301653) (lf 31337759301653)) (node (lf 9002857885867424645268) (lf 6715398552731947221016) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 64327135158341) (lf 1062934733606715404) (lf 64327135158341) (lf 64327135158341)) (node (lf 9298262528114529304756) (lf 9002803822876323872788) (lf 9298262528114529304756) (lf 9298262528114529304756))))) (node (node (node (node (lf 1335435) (lf 206716105719864) (lf 9076897043945958047764) (lf 1335435)) (node (lf 1269907) (lf 819744752580083736) (lf 1269907) (lf 1269907)) (node (lf 100617327796375) (lf 7527136356769936703512) (lf 100617327796375) (lf 100617327796375)) (node (lf 134704470204565) (lf 738675560972320788) (lf 134704470204565) (lf 134704470204565))) (node (node (lf 1122437) (lf 3162383) (lf 8707755005684329529380) (lf 1122437)) (node (lf 12282290311) (lf 1008900885470511148) (lf 12282290311) (lf 12282290311)) (node (lf 8389107765) (lf 8265105202209998159902) (lf 8389107765) (lf 8389107765)) (node (lf 1024093) (lf 882806692436803640) (lf 1024093) (lf 1024093))) (node (node (lf 783713206178758790) (lf 3522875) (lf 9076897059339120836656) (lf 783713206178758790)) (node (lf 97318390243469) (lf 963886874261880899) (lf 97318390243469) (lf 97318390243469)) (node (lf 117111747289221) (lf 9298167915131978907694) (lf 117111747289221) (lf 117111747289221)) (node (lf 15906676901) (lf 6493992579054663139336) (lf 15906676901) (lf 15906676901))) (node (node (lf 99516071190661) (lf 3408241) (lf 99516071190661) (lf 99516071190661)) (node (lf 106114751783057) (lf 7822239221555506102288) (lf 106114751783057) (lf 106114751783057)) (node (lf 8707854109071898132620) (lf 9298167936022699835476) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16040943791) (lf 8781587004781436207116) (lf 16040943791) (lf 16040943791)))) (node (node (node (lf 10000343173) (lf 139104664527037) (lf 8781442895090918227990) (lf 10000343173)) (node (lf 999903581552459918) (lf 963877532842246168) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 35737953558553) (lf 8265105198911463276568) (lf 35737953558553) (lf 35737953558553)) (node (lf 14430036119) (lf 828747553654112278) (lf 14430036119) (lf 14430036119))) (node (node (lf 3020005387) (lf 3408159) (lf 8781713118765142343716) (lf 3020005387)) (node (lf 12416589989) (lf 864790095440904244) (lf 12416589989) (lf 12416589989)) (node (lf 4228309023) (lf 7084369473998944649260) (lf 4228309023) (lf 4228309023)) (node (lf 1843423) (lf 1107993270875504708) (lf 1843423) (lf 1843423))) (node (node (lf 5435957261) (lf 3227975) (lf 8707800059272789360708) (lf 5435957261)) (node (lf 26941189349415) (lf 6715299469142098378768) (lf 26941189349415) (lf 26941189349415)) (node (lf 15638077639) (lf 8265096207105371308084) (lf 15638077639) (lf 15638077639)) (node (lf 15638257831) (lf 1153018270757289992) (lf 15638257831) (lf 15638257831))) (node (node (lf 47832446984211) (lf 3375485) (lf 47832446984211) (lf 47832446984211)) (node (lf 31339638579237) (lf 1008885487811280912) (lf 31339638579237) (lf 31339638579237)) (node (lf 100949364644900102929465358) (lf 698140414741495816) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1657385142991847472) (lf 1153011674090078222) (lf 1657385142991847472) (lf 1657385142991847472)))) (node (node (node (lf 2617368583) (lf 17249050849) (lf 6789149506826970382372) (lf 2617368583)) (node (lf 6509764625) (lf 819741998096760862) (lf 6509764625) (lf 6509764625)) (node (lf 12416622745) (lf 7822203200455068467230) (lf 12416622745) (lf 12416622745)) (node (lf 123159665344664) (lf 1062939682415673380) (lf 123159665344664) (lf 123159665344664))) (node (node (lf 112711552835717) (lf 3309863) (lf 1153051258119880742) (lf 112711552835717)) (node (lf 1400875) (lf 918841539252813888) (lf 1400875) (lf 1400875)) (node (lf 11806208975238779568176) (lf 9298167914032467279916) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 843843) (lf 1062977065811017832) (lf 843843) (lf 843843))) (node (node (lf 936828446616682632) (lf 3244369) (lf 8707908152260916215888) (lf 936828446616682632)) (node (lf 97318524477583) (lf 7895918111459421437968) (lf 97318524477583) (lf 97318524477583)) (node (lf 5302214667) (lf 1135007169977630774) (lf 5302214667) (lf 5302214667)) (node (lf 15906726059) (lf 1153051256106614792) (lf 15906726059) (lf 15906726059))) (node (node (lf 100615985488007) (lf 878296495001272336) (lf 100615985488007) (lf 100615985488007)) (node (lf 103916265447589) (lf 8264852997332330070040) (lf 103916265447589) (lf 103916265447589)) (node (lf 15101206673) (lf 698136016963354636) (lf 15101206673) (lf 15101206673)) (node (lf 7852433461) (lf 8560027921910960783380) (lf 7852433461) (lf 7852433461)))) (node (node (node (lf 1122313) (lf 3514795) (lf 9076590807967389319204) (lf 1122313)) (node (lf 15369347237) (lf 1008913529518686238) (lf 15369347237) (lf 15369347237)) (node (lf 1548459) (lf 7527136360068471586846) (lf 1548459) (lf 1548459)) (node (lf 1827019) (lf 1107976776053604390) (lf 1827019) (lf 1827019))) (node (node (lf 81604190059559036492267526) (lf 3391797) (lf 8781541988576371720240) (lf 81604190059559036492267526)) (node (lf 59926672416781) (lf 1135012667535679552) (lf 59926672416781) (lf 59926672416781)) (node (lf 680003) (lf 7896071250339426730030) (lf 680003) (lf 680003)) (node (lf 8929278100447367282850) (lf 140753864188020) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 7748434236364146507923) (lf 3539291) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 35737416622125) (lf 7527055287578597376016) (lf 35737416622125) (lf 35737416622125)) (node (lf 130306155323595) (lf 7896161332227578953792) (lf 130306155323595) (lf 130306155323595)) (node (lf 139104127639725) (lf 8781388846397831544844) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 1677893641) (lf 963877532305375248) (lf 1677893641) (lf 1677893641)) (node (lf 65424767508519) (lf 7822203197156533583896) (lf 65424767508519) (lf 65424767508519)) (node (lf 12544308438262509879364) (lf 698139315632504846) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 7986896951) (lf 8707691946493453205524) (lf 7986896951) (lf 7986896951)))))))
set_option maxRecDepth 524288 in
private def p44194 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x442a192c6ff0f9a1a2213cc4fb04ce235c49d8297100214ba06bc71b106a1e2c3c6856901ae16544258583064a185c3fc87ef0dde09e46f987b7065637a213cc481091a09e440a832b06620f9475187b71d050cae1ca87a284f30ef41798edb0f6e04fc74d83211cca00cc13c88d110e2227406887a301560d9470c43258b2a20d438d83250c2e1fe2192c3250a9637d2192c8350ed20c942a58e5d07d6088c7164325895a1234245821f0f2e09c4198837d0f76268443d89b5064a0e8443343258faa185c410843707da013432e81a884f30994019870904f1035e38d88350f161e3442880d724f60cac1928315091e1f2c3f783a124ed4a4e4e6891486571c6c41a878b01ae49ec428878d06560b9c3d186ef0fde4a4c3f852958972137a949d18924ed4a464e2881b251f21ec4da528d893220b2945c4f90a2514a627d8528a51326ec49d5287848e2f3a93dc67b0d0e166a195c0d710a21c6c41a878d065649ea942c26504e90cae38d832b091e1f2c1ed87f0a4f70cc425684a924ee1fe293ccb5704822d02416c82310591f9e09b814502863e222cbcb37048a2d0206bc84f0e3620d43c5878d0ed2037419380df065a161c06b8597065e1f9c34492750c1a1fba3f3c21f24f21bec37e87e7004d21e61b987a28fcf1bbc428884b0f2e49fc3f3809305a6118432e88668fcf122c10f821d0faa1f9c3fc81a923120fb4433843708a2025416b874d0a82208432889b303d221e44e0928324f64a145a38b4d0d3220ae411882aa50b05140a18e8ca4fb2d2459f81c3166d49ee6e78ddb1b9a36fc93e862716911f9e3f3927b05aa155c169527ba4f6025416b527f85361e8a93dc4370c36087c10e87d50e9a0b4441086570c9a26cc4da886710f221ec22a89c1134207a493d928124fe4a0e70e8dbf03e636f270ec1ff03f23872940c823093e20b293fcc43169a17543dc527b843a49ec3dc927d829205146e2527b967a2d4c1248b94a4f3122c3f787f10c360fb422d92778cae219a3e4c461034d184627c87070a2516463d182e7091d160e41a871b0b06164442786890f9218443f752758f921a22939c3c90e1200dc13b52718fda2112937c173035149b626a823ca4d71574347857881d71b1c26a885a81cf039c00680eaa33b13348ce52698d4e145c2cd52678d86203442c52658fd21f8c37f526389461dec418423d843a08f2930c4c90d7e218c42c874109561a94423875b0361496e35f925aa4bf1a34366525d8d361dd48c7525b90c64966264885aa4af47dc460525584a2095c61344f58d56211a0d8c845108e1f1c38d86fe835706ac00781b089e713d423d84f2a4a7007400b86c5022d21be004886f10d949463b08566a49b01e4926524f872e475a457c9b7115d493628186470e8e14ca925c4d310b949263848274823b48243a58503023a078c29952478c36197a922c4292455490e3e3841d101d49061db848ea47f0ebc216523d809a06b291dc01d03cd48e625784b1051548de0b981ea9223266c48852358a0209a40278026a46717a43445231937a22a2917ce150d1124de4c08936a45b26f4467522b8f8e203a46ac04b07d606b243bc87711a902ee11080baa4531d0c3a58374a44f47ac703522584fa009a911c69f0d26337a910c01d03dd487e1b3848e918721f4461521da40226fa90dc2a90e8a1d2442e521984d60aa290bc17303c925464a889cd130506860cd81a1004d485637a87f0a4271d1c908c5030a654836230920ca41f1184254920d874213aa905c5030e9614ca904c26b0e960aa2903c6a30bb2166a49ac935240b26bc44e520391c648064e6895092071f1c3f748819102240a8ffc9bd126525a64e6896892af22cc4c2487d90fa255a472c9c311c947f68c58984a3f725a44e689bea3f347d43194971931a25c28fbc87b12d947d64b8898d121947ce48489b712a947c649b898111a547be25491d0a3db24044db88b4a3d708741108116a3d31f7424f882ea3cf1d6c3c651e5873647528f1c901136e27128f0c87b121210328efc2e706e9477643f89c8a3b746c43bb89c723b31ef44d1c87d134546c625091b0a3af12a427551c9893a47228eac46109d5461e22e9186a3a709b4137848ea3a30b9c19b51cf91ae26ec49851cd8ac61a228e5c4b10f1221228cfc823233d4726411869f0fba20ba8e3c4b7234122ce4e188b2a38b220c26f51c384f612b419851c1822608fa8dfc17b047923fe4e188fea37b14142838688a3770eb41e951b98bca180a8dbc8010d6e46d62f2862ca31b46343e051b38eee0c2a8d8c69f0eee20c28d7c3af235b0b9c256848ea357208c22387dd09be20b4441d18b1249198641184a30eee1ef44ce899f110621e44a889c11062198433251a99f0e04dc79751a79002469626f88ed9246220c476890523470d5c239840ca3430eb4206519f8d3e20ba8cec21d03a608f28cdc8cd132326ec46b411b8236005408e492d910224b247bc88111ed21ae43589910dc123ce4d288f2a3330d5c4ce9197939a23b28cac173004d464e10e823ea3230a0416c518f8f7a20c48c6c99f2317270c4e048bd939a22f2462c98d1189199633285bea313116c8c3c4a709d546162568332917311bc185487f90fe22e28c1c6f50dda087411e81d503a6203a8c0c3870f361efa8bfc5610b3145f63b3848d0d11) (q (ReplayFast.packedGroup 6 0x1d6c856872f0a5e42cc40093612161288e9b684fb0e2a152c84a85150a2617d42b48a232162204c85790b3106a4cb6996878a94470adc83a936d09f64dcc51181f103fa080c8158fdd0c8248da511c4fb0e2a152c84a85150bea288a9b9d36d0e2a152c84a85150bea0adc83a8429205607f4511d0b326e242bc3ef8a22a6e31f1c41a87ee8eaf42a42a08756a6df0aec843529785de123a523d2971265187630e88370fdd200e1338735080e0a5a3abd0ab2152426c27d805b26da0214447888d124226044a288df10060fe49ac90650eae421c20d841921624c6c81547578eae42a2511c4dd08991d5e02d936d010a22344c088df10060fe49ac90651226223c4908945110e26f4499899309f64dc48588733102614bc85790b30ffa0adc83a936f040a1cfc14c87570dc2285c2a590950a260e1c3ba8a2310c2291a9b7c2b720ea1cfc1fc81f109ba11341de829926de1c5c3d186f526e51d5e3aa875726cf1e8c856535984ce1cdc14b480380b64db4042888f1242251427d880320564c6c9ac90b0900722344c088fb110e26f44998993110a26ec9ba908726b2200c9b35359a6e24d648324893912602b29bac4fb26ea42c4399827920ca0adc83a84dd0e7e09ac15b907505520cf41c987790a96144c84a537589f61cec9b8864120ca203c13387370f861b843ab9356a6e7196c3fa40f7838a002411780a901ee047c7db5371856e41d4859884b26df1ea4856536d80624da2401d0b10e6e099c27d8887111e22344de89211302264c4a288df0a5e0a5c14a8803067a1b843aa8757215a1ce43d1536b89aa1b1c42c53698a964252950c26703fa0ff49508088a6cf0aec83253598e764d629b2c34305294d8e42590aca6c313ec407884b0c4642b4397852ea6bf13ec1338737052e14bc1fc8623101d4d7619e811ea6b31cdc13384fb110e223c44689bd124226044c9894511be14bc14a8623067a4d629adc943267e0a529acc80f0dea1f0c3d186e10eae42b29abd0ad26a7212c859432386464d4c2a68f20a6ab0b2c8435353a156048409581431f6e41d403887a5215a42cc1b2884f24da046a9a8c26711ae0a5419e811b269f13549a6c6c704794bf613392fca69726ec4428086a68718640d44323a156014c84a93431e4204ac7db807300ea01c4832909b267640aa189c3230626123a9a4d1ff12794d1e1659074a68b186c1f381aca6874254037909b00da4194035902b2156014c99d5341901e1d0492d533f9302237a99ec67f0b314cee27c87a5215a42cc99e88e11242251498d933aa67b4c8499dc84b21614ce619380e50ad2165484a80310a251c0e00580150e0642ac3838327212a16540724363824200b47ee817300624254280931f005239640a1812b20ea3edc057802704de09b499b848f046a0d8c973533786464bc299ac34505294cce133872d0dc14cc641a932f8f1a4cb637a87eea65713e41c987a905e642ac85988350f1a1e4437a85690fde17d42885329877a1fd2993c7c70e421bfa98ec4f900ca189c98d931d03914c9602b81c9000a021a991c1f9010d4c862039308a63f00bc0158f78838f13ec29781c7263b0fdc4a0531b8e66189c2975319810e10ce4c0888c886310c42418432a4e7099493953178fde0ecc3ca530984ce4c2298ac4c9230d4c4e46d88a1935e2282988c00f00160792987c00b03cd4c36133829526174a7c04353098e5a018c14b47f9839223741fbc99b11590fce1fb847d07e507b6267885883d307b400b81e88fe705cc0d347958ff21b9c3f947918f2a1b943c8530788f6217c42d53058bb21a8c2d1530390461a6c06492630ef60c2c980c9c711cf269447352ff8fba1f7c6c148eb925e23aa4e0c7dd105a27044e389c3134a267c47387bd027e0c2a97ec8d712760a5407a92b2a5f70b841ab52f98e4a0a2a97bc429083a0b5297ac5cf071e1982979c3571382270c47752f1815e0382977c7c70fe14bb626684d105514bae265842aa5d31bf40134fc782e6079a7e0c5cf01ea1e6c7e34f898b9e17542e98d8a84eb0994019830304e93d9e0b981ac9ecb3d947c48f67027a3f02973c0af02294b96363823ea5c7474c24787cf07754b863e387f4a5bf441488387a522054a4e23c9293137d46fe10e91bf0d114b7613592db8e920aa296cc11905d202bc19c52d78a021a843518520a5ab0e8425484c909e14b4e12c92d2923f11e4497891e921326dc48452d384a2090c5ef525584b24952968c25704a2090c5ea4f89826204947c452cf815e038a966c22101c54b2e2f587d2a59302bc08b432b8656440a7b2c133027e05247b252c784da0ba401352c5966e091c5a552c390961f4a960c73300b64afe95889b50111463e02d918ea57b46243e452bb87fe0a5a95cc4c509d54ade19e87a2a56b006437f52b38e6e4ac627d852ca55f13ec033852ea55b04dc04252ab8422079a7cdc145026e3e6a954c21703514a9e240848d06614a9613587450dfd435602c805b21a94a8e428848ea5430a5c94fc991110918e60bd86390be54a761a18b80a5374a6c5cb87db17214a6e3ee87df17894a6604288cf919e4a5e4de888691f326bc47c49a184f22684042495da51225728c7c4fb0a5a442e04289b5927626864dd888492cb005c00e8116913b17fc43dc9c510e326dc4b245839046463a195d1091022) (ReplayFast.packedGroup 6 0xd8c043533584ce4cd29ddc67512db25b44db8978a77314dc84a53b78e5a4d929d6c07524214b9603892e4a7534e1c9be53818f8e1c849c0537da4de42c29b6c815216149be9d482a891533f74016874b83fe021a299c37d05521d3416b93ad205601dc45485030e9618fc29948a986fa0aa43a682dd275a40ac10882d71e42426c2ac88a926da19340ff8fdd009a49ba9b6c8a90832084403b937c9ef3145c32f48a98a02016c154872b09f6106410880771cb24db4297862303d607a400e800f02d205cc0bc817b1fba00b40438887137a22a49db865f0d82088c7bc90b30da61a242c285670dca14829dbc2a91cb217d428b819704460ef47bc846301d2131c3d984a921560c6c24753b584224df60f5817326f94eb679081f91e42015c1be82a90e9a0b5c9d6850300f61d2c29b909509f21c1c0188087110e26f449985130ad24ed4858863d0a654ed615488110f661eb485990af215642b49d9c71b27631d6c9d7c8350f154eb679080570552426c27d936d26364eae85893a9a166212c9d3c7ad21594db649d89bb110a4db297ec4fb0bea186497e9095006214545238086a74b4a7c040460f8c1e1a2244fc9bb113d4e6e0ff80808ff3016c0fa816b0ff11e76108879ca6cf007408f47f9880e189c3fc9358a6c304ac04050a98d7e1b5a48ac9cd122a11e2154d0a90a820aa4854939b05a242a4154939b1e424e94832909b0e6e4d9c9b093a6a5cb190497281e8a6c301c47db8053025a4d849b253a7859a41d29b2c26726c94d9e790902b03f24d9a9b6c14300014d9e790936d00a6021c447888d124226044a288df00a640ac84d84fb263642c439d93a520ca1cdc133939b059a0a549af9075067a1bd41a29366a74b0aec9cdc55721363c848438053273601dc03890651f6e4db4102873709f64c34043833d069e223c44690ad1242260439c894511be14bc95d93590c4642c41fc93a38f461bd4407539ba6da421c029902b27364e8c832539b83fa4e6a9d1d087205607f49b684fb00a601cc7db812b0106223c490894526364e7c9abd35721614e8638a808aa73f1cbc2dc92b0a73b1bd43d1539b810e4a7c9ccc3fd26b14e5e264918885530aa4790855721514e560f98fdca7274ac49c7c103114224fa9c6c6e50f451b769738fb686bb26ec45542a9a1520aa42a0835c86db0ff414b435d8dba07c41ae8205210e04dc0fc81ff1ef240ac7ee817325fa01142a581ad212a0f9c1b652fd8c32186c1b690948f3b190420e81e88dbb426c36e835d0db20adc832936d00b60484043888513764bf47db938f015e1e7295dc26725754e261f381aaa70b1f3c24741c982d607223cec1371ef10d761ae93848eaf1bc4379802686bb016c3ce90b10eae41949c3902b06c61e74858805b0eae41949c3902b04ce1ccc0908e59028641d409581371f6e3de4057938f010e07c410281ff210e3f74022933702e60d749c6894286bb13ec29793890c4608d408c81eb06ba4e46208848ea71f099c446938d9302237c14a938b867a04629c4c4fb0a5e188c91d8116a70f13ec203931b26b24cfe99f89428f3b4e1436e82cd210e0adc83280590f3a4db402c934a8f3b221c447888d137a24844c08993128a237c3ce92b2a70b150484d45938b261614344536f810e00b47ee53698c8207aa9a5c205010d4cae9a5893a8eaf0adc36ec14320e90aa685482a90ead0c561ae8315016a0bc21b6c70f215d0aa62a086d92136016c9c3909b26de42c402d938526da0214446898111be0aa483286dd26b241d41ff82cd210d0aa69b482b720ea42c402d86db26da02144478921128a4c6c81582bb210e09ac36c852f0c4622344c088fb110e26f449993850e02396438790af27120aa419e84dd26560e4c85682f30eb60db41b4878d107e20d4247885902f21b1c0f75389856e41d402d936d010a22344c08913110e26f449993850576421c9b6820507f21c3c85787010db642cc41a93790dea1e2c2b485110bea1e5426e83bd08994de641a87f124ee0ef426b844ca6df4dbc84d46dd8dba1b64446898111be0a5419e9378a6df016c9c286db0db24db48c78085110e223c4468885137a24844c089bb10da251446f88ab0a5e188c9b7906526be1f1c9c5536fa6de4db49c4938ba15e1c3c9b453898e021b7436d87c7101e0fe414c8429205607f407b816b1fba186c9b890b2a70f1cfc39d906521624db44d05385a1561c2c9b45383937a264c3705277906a49dc3f753818c3e0f9c3fa537f87ce4df60ff8fdca6f702bc0a781188eaf42a42a08756a6f30d1491b90aca5771cd495d408b8eb61e3a044c4d3091d0006044800101154dde27c80310a2948de3ad87a29447082491b479d8e6e099c14a833d09f61e723abd0a914461d5a9bac2f30f1d4dce05e81669447426c5119087057641949b6873704ce016c9b98295067a13ec042918f110e223c44289bd124226ec4c9894504f242c43cec73b26be1bd43e186e10f3a4d9a9b9c05b26c3235c4dd888526da0212511c05b09f64db40428887111e223444289bd124226044dd8993128a237c511906504ce1cdc959829504f242c439d935f0f861b843ce93569447016c9b68085111a260447d8913111e24844a28887137a24cc27d871504d61cfc51183f908820aa415b833d20ea0e4c179854b212a144c2b4878f0dea))) (q (ReplayFast.packedGroup 6 0x45a28ac2a9000a0b2c9c393ab20e90db61b68fdc880302d408c436d83660aa400282cb20ea0db4857881127550db600282cb20ea099c154872b09f6153484a870700720db4297893d137a264c49985150bea1ecc85990ab0ed61c6c41a87c30fdd0db600282cb20ea099c154872b06da4d6414a880126ad0db6002854d212a00e415487070e56396c46c8421137a1ff44c989330ed642ca14bc1c7047f0ae400241c7a10e3f74154909b0e56396c0e3902b08024254383879920ca099c40a90b10c8210841b682970e820fe485687ad047e41d2210c03909f6236447089bd124224cc4a2852c847f0aa440b90af0f8e42cc3208005041e01ac72c81e9084207ac42586f30dc605e426a884d215a08fc3d290ab062a49dc273848e8a5b144c28a852f0a5a17ec2fc86b70aba19d44b6862c8f33071c8158703a10e1b76154936d000a0ad4154874d0c824bdc3a484208803153400241c7a10e3f7484d80050e0641940368fdd02d606cc84382a921361cac0028e590dba1c0c83282b520ea10047db81310462071c31390b10e921e640528b368f3309ac9768238880300147ee90870e06419415a907504d605ac154854d08011c0e15484fb000a4e1c19188172162236485789bd0a9a24cc84a870700724cec28a90ab0bea21b48594401a12a1e64381840126391e661fc931d26f91c0e85892db06de4e9a36ec0a7000914ce4e18962884f49d4344817b0be503de03d920a800b0aa479080f70c46001431e90b10c7e40ac40a90870a6641d415990652642101c46b88dd1376266c44288ad03f24c9207bc53320ea3c8407b86dd00b2109a36ec7030f3240ac07b8f2105521b748588811215e22a4108861b27111b7638180050f3240ac03c80f71e4210749da86dc8e0700143cc902b00f203dc79082a9110e223438189bd130241944c9893311be099c396829707f2288c7ee802d25fa42c415487ff102242cc85793b90ed70aa427c87070a261b842b487550ed642ac38d93aea5fb01e45118fdd05521d1c9158537215e4254382893b8bfa244e27c85148f333c843cc81f90db91e6600282a9110e22344de89811326237c381906504ce1cb49908295261242c41fc87472456203c85787c30e0a4d4c8568799266613e49dc4703a66203de154908726da14cc83a8f2101ee016402b805520ca40ac7db835f062503de07b8f21040a1b760028f21010e00c49dc40f78a6641d479082a901ee016402b805520ca40ac7db835f0e0503de00282a9111a260446f80f726da1d1c1b6c2a908424d4c1fc8429215a4194394836384ce0a5a07bc0051e4240ac0fe80f68647099c396836c81ef22344c089130552205c40a90af216242cc3a387c708424d4c1fc90ad0f4a42ac38d9378800b3c8484d805b01ee0aa439584fb06c6188c297893b1376221499c89431302237c49e89bd126614cc83a80050c824bf48588811215e42cc27482b320ca099c14b83f926fe118a002d02b1e42426c02d80f705521cac27d83630c4614bc4a1898111be4cc48328267052a07e400243158ebe0c52002c33d05521cac27d8f2100b614bc49d89bb110a24f44de89330002021c0908029000a4c7c0e38323045e03c436e533983e2085c9b753318a660acc83a43e7895e123a1b1d09b01ee4cc4815821106c642c4790805b05521cac29990750e9a204485782b320ca09e44dd888512624bf40ff8fdd07ce05cc30d923d0ab14cc61b190b1213603dc790805b0a6641d49c38427856641921b1d09b26624d4c07b879d083a13541088f2100b60aa4395853320ea42b41599065084e0d8c9728fb700e24ed2972c267273e0d3c9ad43639cb24b941b1442781ee14cc83a82b320ca099c790805b05521cac27d888f111a24844c0894511be14b42138294a66314cc83a909b01ee0acc832902b1e4207e499880f71e42016c154872b09f614cc83a8001010e04840148031005a4c7c84a8fdd270242bc38290b302563edc9a880af137624c499c9363a1561e949b1533184ce3c8402d82a90e5613ec447888d124226044a288df0a5a0a549a98426a5fb3c8402d84fb06c60004043800b06464c7a213c79b215903de8438f2100b60aa439584fb0e9a0b6407b86230a5e24ec4dd8885084e40ac03b92fc884f0aa439584fb1e42016c2978941133622b449d89bb110a24f44de893304d614cc83a81fd0002021c9928029006200b498f83f9080242547ee83232162186496d839506c2205c85690af21661e943909331215503de154874d05b2421c790805b0a6641d407b8077084e248444792fd840a0d8a455c12301090d8e02d8362884f0aa44a284270e074db4189c07704d610a496d40f785521d3416c90871e42016c81581fd01ee00040438031005a4c7c84a8fdd25fa4db429990750e920c4c210442786be0d847db939f21590c8e090853320ea3c8415480150e064ce419144218552205c40787c7215d0c4e0908e590532109c21083130552205c85790b30f8e1c843f78861075103de154874d05b23c8402d84fb2056223c4908945263642c43a4908703fa205c85790b30f8e203c42583f9053e0a6485680f725fa1e94855886d8e364dc207bcf2100b6223c490894505521cac27d852d110a26ec4558887137a21b4843902b03fa3f74016816b01ee1e6c10d8a16a6af0d149ab43638002) (q (ReplayFast.packedGroup 6 0x1eac7bd40ef8596029c0e380ef1f5a3ebc7dc8fb30a863ed47ed83ff902a3ef48d890ad10963efa077c2cb038e03bc8119027115a40a42d691b120620ffc4259034915b0b2c04a9213206503be1658095014e029404f81c711ae150c2a688ad213a419c844909709f616b40308e5b04ce49448d8893d128a0fe43e181eb052a05a40b98fdf007221bc0778443168922b60e388ad1eef417c3d5881520d241b4425906a915b071c92888ad210a420c2d68e5b0e0e46c449e83f923fe07ac00e81730f623f648458039064e3e12456c05f038e41840f583f906c6237c7bb89431cb620543d890a5102e429c84f88ad2145418602f81c702e63ddc1b18fdb87f23e0c0f44f85a51615a40724f8389aa3dfe36391929ef7429493a90a09eef236446f91ff1286396c8498fdb0e0e00e440a87b11226429440b90a7213e17d443690a29ee31a8c2cc48d78596025405381c70a863dec976854d1ee23ddc83188d720c13dde13392db256613e48494f719eee3dc403089cd1efe20547c1884b1f094ace055805f24a24b6c849803525654bb6842905f25b63dd27bdd09d20ce4b6c7bd52e58eb626aa96dc05f015604a42d68e5b236224fc1fc88a103d208bc08052b3a33e24c44c8800906c605a493bc3f903d5467e01a919ea4eb212c853526f8e1e244a935c7b7038d499e2d6909aa4c71edc82e50b5a05216b485a5031a05a1eac818526188f610d292ec67f0dad49463968737213907ee0fd81331689041609a8104a38f0af48e38fb8a16b408c02f9029216a4092927c3fd2361492636c928aa4731a0c2cd521b8d8e08ea46bc72b0b5a018401a88d7233d40ce8169027102a40ca904c6c1047547a672b868887ff0ff41ff9032a3b715c494551cb8f6e3ec28e3c7b7056a3ec28e0c05f276d46ce3968294820b017c1a182952626041285bc7b70f5e42da8d8c963235f4cfc4c9519f8ae2184285ac737068642ae8558962a1671edc3da90b4a163396c39b8343215542be3609192a15b16b42d58fba8207040c9898294a15725143e18294a13741cc3db909ca12b309c1228bdea10f04cc0a48fb0a0eb019c9af49a18e6a2682213d1bd084d419602c930ca057208c92e4fdd9046476a4e6c72f25c9270e251930281af1d6c06b49bd84d6486a4ddc4a323650a5e03b8296936f01549db49af80b24d924d6c14f266d26ae28093269353019c9c349a589f64c6a4ccc0672731265e1329248932b208c931498da4c2496a4c5c5c524d520ce411883284e70994139427784ca09da287c4f90a1d144627c8510930310e48e3429384ce0a4a297c4fb0a5d0a56133829492ff13448e0497d904646c2497c82323d120be411882e8a5713ec2954831904620c244bc92f112d243e497890e918f24bc46348bb925e22ea48cc98d123121a64c6886892b326344c5494d931a2562490c98d129921d64908874911f24844474873930221ca4a1c9811285252e4d2894a91472694451497b936e25ea0b8c9b702e124064db890092f3270c4bc49179386245a44cc9c3113122564e188949127270c4494949938625223e2c9cd0f891d664e687589237273448d4891939a2242482c9cd1209257e4d7895e919726bc465489b937a226a004c9bb00111f164d487c492f726b43e2497993561f123acc9990eb11b864cb86e092ef2654370467592fe19d24bac9790ce924764bd8674923725d433a491992fa19d248bc9770ce911e648e8478914f246423c48a5923611e244cc91708f105c64538170912b22940b840ad912a02b2448c8910159225e44c80ac90d3225c056400990d20022439c873001121d643a80089f6f20d438d932e9e431bd43c64e5b8e6e019c72cc5ad2561266e030939e9327019c9ac496d84d24be213ac70d04e918e6283863892c7019c95949338d7e4c1a470c50524a12236262924e8f3309a491c417f843e05fa178c26d05e1159e2828566851709a414545218a0214821ddc26f077517ce28385f28477087411d4239843a08e23b5c4a5233d0c5613683148e07133c93346dd80f6482228ac6ab23950aa603080671f5d08fe24484850859071e154909b038e019c8328005047e0ae438145138396009a19dc107004d08fe002902b047e01942a1909a866b0cd423f833a86db19d423c888d12f90aa62a1800484f30cbc247423f800a150c0e3c1c7210e00149a38515038e421c3cc8fdd06da0aa484d872b09f6001493790b1102242cc857854d212a00e411f90650f5a09e485689bb1262144c3d98569276642aa210c75b0f1508fe11f81c78a2a06cc0e382a921361cac0028e5b102a110c1b6854d212a1b74832876b26b210847ee4515838e40ac28a939491af4d2495845158a2a41d4002876b26a91456815851520ca4ea484d4515800a14541548817102a1ecc85790b1216642ac456c61b10d908fe11f90869153132c8d7488d931a247214bc173052d1ff61de81ac86db001415487070a9a42520e3c1c7000a426c1b690650ed6421c3cc902b270e42c493793468f8724844704799800a085401f82a900d605cc9a290af102242c420e864114451dae1548817102a42bc85890b30c3621b49b1436d800a0db428ac2b9210d0db600281c70552205c40a90af216242cc30d886d21561ecc15a9074852f10a40f541c7838e0a5c832909b06da1454815452d82a6) (ReplayFast.packedGroup 6 0x151494591468c77015c01593228c6b18ec31a868884bb08dc8b7825d22b2408c8ba52ed8ad24a2a959d175046e45bc39491b306c60cf421e83a909d244d2831c143223526b629e91588e9708540ff8f5c8b4704ac042425da2ea08dc8b78729042a3d7412e81210e96168c8c7474b8b7216ac7e6815122cd097612e80290092011c02291472186406c10a8f5d00b626b4219874a935b08dc8b7917522f61eb488d870711be234c8478997226a0bcc27483a905660cf48d990dc84bb08547ae9175046e45bc394825d1f9a16e44d6812b231d26b68ba823722de168e95985a284bb08547ae906322ce097401892ec84bb45d410a8f5d00b608dc8b7872904ba4ac42da85b10a5e418c8b380bd1de226b480d81ff010e221c8ff92db25db451c2c592ce935b45d411b916f0e5208547ae805b04ba14bc31192b10b6a16c48319167017a3bc44d6861b0a8a451c96d8939111e021c0f890330cbd4b6e3839274935b418c8b3823722de45dc8ba87ad102e446c8bd9135135a1b5427485e110ce1634424425da0c6459c05782151eba016c4a2888f256602140438143040a07e40ff825d04be446c89a9059203601c40b9917b0daa13a457a8af9004d4ace10a8f5d006215148a35063a2ea08dc83150bb857e42cc89a4237842a3d7411b911b028642ea93bc3c923630aec89a50bba2ea42ec8ac8237223649dc8a391b121ba3f6c2a39166a36349dc8a391752176456439782151eba0ac48618547005e46c48b35277a2ea42ec8ac872f042a3d7402d823722363bc4018918f010a16c42da85ab110e22148ff922d13224a24931852f21ba0ac48618713212649d6489928b0d2a17942bd894b1239499e15890c2a4c71cc499a52518a96451a909c731135d472e1e59212a17708dc88d91750a7e1ebc8b350b5842a02147ae4237a2ea0adc86e82cd226a08547ae90b51f4e00ac85d91cb22ce42b47e68157026e08da922c713251508de8ba8731042a3d7404292a1110a41644c88295067a046c11b823510b942b6398802b024642b28e5c2c32396430a909c71104ed472e10a8f5d216a3e9c01590bb22ea04ec042888723fe482c8e59146a4171c4c8ed51cb8a7245648e3c72f005604ec8d8c5ab231d1d9e2b08766a17b0ebc21750bb842a3d7402c82b721b942e629f9158a16b0b3489a90b322ea0adc86e8731042a3d7402c82c321860b3489a90b9052a423419e834f20b242d47e650b9842a3d74017930aa16b01c49bd50b3842a08147ae50b1867a42aa856c34f214b0214851d29f052924ee49d9176a13f151c8a3509b80aa426a84ec21503f23d7284dc99b136a020a10ac5570429425e2619188a063088c80d4215a2de0854818509380660bec942508f80720f2413b508d80c60ff41b15089895a4742842c0dd0b39085610a87b72235420e49c887704ed41b689a83c9203541ae3839146a0d31c4c94291f11225419e3db9166a0c71eac8b7506189d245ea82fc27721850ad61118fa6842b08542a19158842b0ad486e854d228e155c8b7855322ce08547e680610e5616b4958893d128a1f0c916870705960b0489a8993218610f401d8276a0530adc8b742cf8f5645d210ac54d228e027c0a982cf056a45bc86e9029042a3e9c00e80690aa6150c8b39159233e3f1c4984215a0523e9c16090c300661c2416591350aa6459c8cf893910ee49cc13b901b077a0f2c8bb82150c3606b2819c6d522f540a681490318aa6459a814c069205140b6813911aa0531edc88d87ab22ea409e1b2937a8ffb00ec48982770bea1ff2811c53d0b471eac8b3459d8b3a19e42d14fdf93223f1c4c9801d24ed3f6e39b8067068a16ac8554fc78e6e019c4c8938b052918561b7874524310cee0b9833b1f8d183e30a860e9fb305ac0fb81c482671d24922405d826601748e381c68637115c27540b186361d7c0584fbf898613b27dec8e711493eee030899b068e4e3a7dcc17324793ed63db87ab20f53dee1d783ec91af47fc945429785de1bfa099c05d057204ca0fdc81520fd04ce0e381331ef616b402e82bd056a029405388ad0f6e42240fd82972176204c46b48ada0ee41bc40a88ac83f707ec8164297852e3f7c1008b449f670d1c5c04fad8dda1e2a7bdc1c71ef61edc7d64faf8ec602c605882f09f5b150c2ab909c9ef7017403682b5241641ca7bbc5f50cbd257639c9236926b1c2c055803505fe034449a928a91af42e485e90b301ae42da1ffc96312ba175a114c4cf091d089e113822906d9041620881ea81df1d0c908405d8aae071c077805d1f72419c83b88d700bf017c858405d81de041402e8faf1f62150c7da89a91f7a3efc3d6884b1f7501760e380ef020a150c93181c70f6e017483989a9139a3ddc1ff907a820b03bc0e391cb038e03bc16a8543216a498c0e39267038e029c02f872d012a3dec1fc8a2303d208bc08290731fae396c4e6854d127a41ec83891ff0e0e00e448987b10bfa3e16840907901ae41f27bdd1b121353dde02f90a5216241fa456c7ab0f6e41ec83f83ff90964202077c1c7059603bc1ff8fb920ce422445688d78a864272456c5ad249d06f60de886e87ff03bc16581c7115a3ebc7d983fd07fe150c7da48ad81de071c45682cb1eed22b602e82cb115a150c84289a9139a423c846884b212122b602e832311be250c72d8543102a)))) (q (q (ReplayFast.packedGroup 6 0x47fc10a8f5d005a42e43809302a173011c443811d1dde0a2c253839b05863ebc8b7906522f613842475065a45a47fc10a8f5d005a1c1c9818913051617f41ed917687f705bc1fd916723ea0e8488d43fb85e605bc26b901b042a3d740b5913504060d8486e802d1f9a01540978081111223e41fd911b06860e4a1fdc3a102df406c10a8f5d02d644d4101836121ba00b47e6805502de1b641fd9167025e02044438885245a26449b2829522360cf41d482f30f8a08ac86147c5842a3d7480d802d06c243740b591351f9a0154101812f01022214944888711360bcc18f8fa7015603442b891470db7396c29b915887f705bc36d86d9203608547ae816b226a080c1b090dd005a099c7e6805523ea446c0439065110e221419e922d13220ea41b182f30456430c18f827b1f4e02ac091886f030a11045c5422b879209ca0b7d01b042a3d740b59135040600b47e6805526c20d8486e87c522de1cb40b7916723ea446c80d82151eba05ac89a8fcd00aa04743cb8ef1110e2214916899124e646cc1b190c3067a0d241a683fb07520c7c7d3822b23b222923e2c16f22ce47d488d901b042a3d740168fcd24ce221c442922d13221f1419e90b8a4cf08547ae8055216b04ac85a50b986c2437410a8f5d1f9a015485c8294a3eb406c10a8f5d02d644d4101836121ba00b47e68055025a4c94040916f110a26449b290b98e6e42e20b7c2151eba406c016836121ba05ac89a8fcd00aa080c0978081110a26440b7916f261605bc8b782151eba406c016836121ba05ac89a8fcd00aa080c0978081110a2644443922d0f8a0cf49338294a363396c92847c587520b0c1799285218505be10a8f5d203600b41b090dd02d644d47e68055040604bc04088851322221c916872d24e64c948d983632186446c19e83a9087a110413d8b8a82d705ac80d416da3623f320b5c2151eba3f34095931322de0d8486e872d042a3d7421b802d04ce3f3402a811d0f2e3bc40428887110a47fc4c891b306c60d241a6816b22b214f48b3816d080605bc3acc537228d05be27c870712264a2c2fe85f90ad6206c4d887590f8a21aa0b6cfcd262645bc10a8f5d005a01541b090dd010a22144c891b304ce10dc3968363069a05ac8ac811d0e86416403c89ac82d700b402a8085110a4a2444384fb231e14bc2db80f910de05ac0b7816d081a47d4316532586c2437410a8f5d005a3f3402a9323825a45d48e05313842a3d74016836121ba3f3402a854122b21cdc166911b025a45d49b2530ba2364d94933c73724a315048ac51b1842a04ac7ae517591be10cc0424361a2ea45bc8d8925122ea45bc10a8f5d1f9a0d8488d812d00aa499c861802f216a221c91691cb22ee4c4c82c81fd26160ef41e4901b0c3606aa989c2151eba08148ba916f042a3d741b0911b24ce430c0178fcd00aa04b485a8887245a472c8bb91ff24a24c2c1de83c9203605cc9898fa7066a424c17d8b390e26427c0b05313a62601148a387fd8e261ff298fc6c52325499e8ba82b122dd49468ba916f24a208547ae80311f9a01541b0911b025a07c48ba916f0106221c91682b121861c4c8498fa722ea45bc93382151eba00c47e6805506c2446c09681f10106221c91691ff251615a48ba916f06c20854158855121864a1498ec2f302ca039a98dc48f0f971f2c1dd5313808a4c3630f81aea61708547ae802f025a01540408887245a221494482770db21c4c8a3854722ce396610a8f5d00aa14e472c9158a4cf1c4c9335307808a06ba981c93b211e430a97ec6d50bc124ee38087250e4624ec8a35175a2ea456429e836120ce446a97cc96b0c514bde3db853522cd45d610a8f5d06c2446c7e6812d0e564bdc8a392f9005e00ac8618fa722ea162c83352f9842a3d743958fcd06c2446c096918f0b5a15148b352f78e5608547ae836122363f3409680551de200c43838085231e221c44285ad0b6616dc8ff928922ce4a2c297856925b602f48bd92b38daa05742f05175842a3d7481985450c32459c80d85ad005a463a835c709212540ce392804f0a4140a62619186a04702cc47049ad8c7e48422d1c76305e10d868148fcd06c208547ae80550556430c01785a28c6b00c4043436186c20aac8614361823a0d8410a8f5d0e8a1c240178887245a09dc1de82b3226a472c8bb92730c3b097480d42cf823a48443d186f50dca1d843818eef0c3a18d212ec11d0f46186c11bc6f50dca1fd208ec11d135a3f3208ec11d046e45bc8ba87ab22ce1eb488d903320d50476167905922ea08dc8b787ad2236097486e80770f56459c10a8f5d00aa016c7e6915906be055c08e425d842a3d748ba805904ba3e9c8568fcd046e45bc81190c30e121eac8b38157005645ec8358887110a48b44c8899704ee0bcc95949ad846e45bc12e8fa722ea08547ae88ab0f5622148b39289135922ae01580551155408e8ba823722de1eb488d902305564372811d175046e45bc3d591670f5a446c811825d1f4e08547ae8059215a40cc7e65023a2ea08dc8b782151eba41ac02d902322b141ae10a8f5d04ba3e9c01592ac859f08547ae825d1f4e00ac02b9323046e45bc83582cf22cd41ae11b916f22ea1eb488d8885251245d48198fcd135b266c4d65033910e47fc0ab9033046e45bc97b854520d54bde10a8f5d04ba3e9c01585e10ad2) (q (ReplayFast.packedGroup 6 0xb8c88d8143044e0c462af889710d2256c33a84790b7e1b2c26d826284bb000c8b7872b059e430c1808885251214bc31190591322097486e899307f201c418891351446406c15f911b04460ffc10881ea87ff3e9c82c800300e2007420a8fc6863b01c49b381ee8623264486e899307f2000c038821522de0b3c861811d1dde10dc40b82db22ee409c3918fa707fe07bc11a82232036012c1f5828b06220c7498d43ff82e640c212ec00300e2047430a836f04ba406c1ff801d03b6047a1ffc2cf2186085400180710a46088c7d380af023248d40a8855884bb0b3c861916f055a44d440b9177023a000c1b7874507d609721fdc623059e430c10a8f5d0c3a3f7c82c83fb055a0ffa1fdc2cf2186085485d90dd05b6264c1fc8a2307f53f7e10a8f5d03fa06e489a8993055a437230ec00300e601c486e90590372264a180c2151eba021404390bb20c50b3e8b7800301da04743cb82151eba3bc4138802f059e456402d830100e6437416b837d1f5e18740434faf8e1200bc4438885245a26444cb82772366126c1708fae8c3b000c038909d20b10c0610a8f5d22de0b3c8ac872b00b600bc001902d1f4e418430e90dd060223344698991251210cc4c9852f1f9a021431181f1037204847ef90588c3b08547ae805b20c2446c001811d0e8a0dbc15991350c3a08147e6461d842a3d74384802f110e48b413b91cb24e60ef430e9176a0c300bc09c929920d540b610a827122de000c08e80af204e446c16b836f023210560a89066859f09c4001811d042a1d0c03a9211059e3e9c057902705ba0b5c30a836f20be105408f86c5047924fe0018075023a1d0c908893f2059417e30a836f03c6047a49fc2151eba015c042893f0a7a459a167d16f023a000c03a82151eba00bc13882cf06fa04e483582dd05ae234c30a84330832021402b9058859f08547ae802f22360b3c46984331f9a417c89a82b321ba0164956505f800601d408e8743242208547ae81fd205b18fc82c42cfa23645bc38482151eba00bc13b830121ba0acc89a91cb079245dc167901a9f9b04dc00042cf8006047403a861506ca1d0c1674301a2de08547ae802f132e0be4180870904ee047400180ed0f2e3bc402c8faf11be10cc9564faf8e5a01648d98363075a12f472cc35711e6229249fc00300ea047410a8f5d0276051c8168fa69277126c1d684bd05c22264477838306ad228646b88868ffb1afc42c474b808e059a2c5c5fd24dd0ffe102913487f71d2c80d4361a3fe016413380310e0e21bc489928b0abe0c8e34a816d8b7e05ae43e891c80070c8c0b58217064608547ae8fcd00aa000c8a3803102da0214442899106c243741fd936506c6446c1fc83ff22de1c1c2c5906108c5162e19182151eba3f3402a8003228e00c40b68085110e48b40b583bd07c6417a1ffc36121ba08547ae8fcd00aa000c8a3803102da0214442899107f64d9488d82cd06450fee19182151eba3f3402a8003228e00c40b68085110e48b48ff816b06c2437436c87370e5a4a2c8ac916f0ad20b1c861928505e60b3488d90931f4e01143fe801d01ca14fc0b24323842a3d747e680550006451c018816d010a22144c8836121ba0c8c1fc83631326499a191c3ff0646162c1fd91930d8e0fea2c5c16b04160c8e89a82151eba3f3402a8003228e00c40b68085110a26441b090dd20b2266419191f487ff0474428917a87f705ac0b982151eba3f3402a8003228e00c40b68085110a4a241b090dd03ca07a403c862322b21cdc297434d837621ba001c36121ba08547ae8fcd00aa3bc41fd854b22de000c861802f216a0d26384802f0e5a01544438885245a26444cb8277136e46cc1b183ad09360d241a68101922a238c185400386c243740b5854b22de1cb430c83fb1f4e08547ae8fcd00aa40cc29b85690b1645648b38e5b0b5a04bc49f8945231e0ffc450888f0006040412480008f8b4adc14a46db877a085c0d543fb86c2437410a8f5d1f9a22ac44292890db50ad6377939c82df16b48c7416b86c243749818fcd042a3d7402a836121ba406c016816b226a080c0b7812101022214944899126ca446c1fd916f056a46c48b343fb86c243740b59135042a3d747e68055203600b4101816f02420204442928907f6451c36dc5450db6459a1fdc36121ba08547ae816b226a406c0168fcd00aa080c0b78121010222144c8936522360fec8b382b582b60ad21fdc16b226a08547ae901b005a0d8486e8fcd00aa080c0b7812101021c1c8bd888723fe244c2fe9177110a26449169273218624ec14a833d26ca446c08e8eef233e1f147d380471f5e0a2c83283e9254505be80d82151eba05ac89a820306c243740168fcd00aa05bc1fd909f22ce04bc0408887110a47fc4c8930b26ca446c72c916f05b247648a3919f21723e9a72cc2151eba00b402a8203025e02044429289110e48b416190c3079209dc3898e59228d4c2e1b090dd26071cdc933c72d23eb45642a0916ea3b308547ae901b005a0d8486e816b226a3f3402a8203213e459c0978081110a4a2436d509f842a3d747e6812b23ea446c80d82151eba05ac89a8203005a3f3402a8081110e47fc84f90c30a8a451c8ec82c322dd476610a8f5d005a1c1c945917b0ad24bf284fc887245a08547ae802d079249cc13b916f0e26427a85cc887245a) (ReplayFast.packedGroup 6 0x4a8e1e989679102259a93bc29f085549be3f090dc8e4b1f6c34b881b0e4a20ba933c77524a3137c4418830a41b187c2bb51f581ba059a8ecc55d0aed46c635c81c3100246d28cac3ad21bb127c86e48c1897e1ae40e188010466103448488c0a30348042df517b8b8e46028bbc10d06e545be4b3888107a9459e45d8966a2b310241188350a28f1aec07e8232a26b194c92d84c90d7e21643a0922aa23712a41d08ef0a1bb0f4c48089c5105d430e25484c9241942ee8c6882aa17309ec85990b5906a0cca859c27b07dd225e2548397112d427e3ef881aa13b15742df506d83460fc2833c073004d0fee37383faa0cb174c815506389523bc282fc9c912b21b3282cc0dd066d40de34b892ea0631f6c415502d8d82467280dc77712fa4c041834fdf895623523ecc4d10fb13f6625483a51de13f1e1d6849f0fba24bc0c58fa7a3c60f4a7aed18b125d3ca619b80b90eca159a78bc3f509120cca789c0bd04593bc6264886309e1285e34b87db105d26b63ed876a92f74d043a0939c92c71324277493f90e217fa46ac39f112f1314278460d8c1a1a22448c1b9081921a61d689149073126c34a80cf103b065411647d9821e42ba3acc461074e13ca365c57b0d9608b23aac8f712b51c9694789c48d97252c45b461f9242272230ec9c5251e20822b5c5670d11136e4e3894b0af511e6198840585d61e2a1ffc71b0fe20fee37a878a87cf186c3ca436d85320dca18ec77b1f510b3e261845709dd018e167806300ce01947894063859e3ca40318f16859f015c02c805b206d09763899092844f2d1459d80fd166d085602a812d01010716101908f119e00020dec143010902a60389194800702a42a58002823b1cdc14a40ad8fea1fbc1d783e6800702a43a9811d0e72000c10a8f5d228e00c4056911b06ca0b34161913521861c4c3d186f5037a221c8ff922d1226472c13b85f5265245da0dec1bd042a3d748598086815b08547ae9147006213e405481bd023a1ce400180ed1de207148ac822700e601c486e905904ce1cdc18e8887110a47fc9168991251226644c9829512c614bc89a81bf08060cf419f8625058e21bc3d185512186157c3aa91670e264e0c905891304ee1f644bd80ac844f451c0e29159042a3d7401881bd00060474778822721861c4c1808fa7015e097482c831d110e22148ff922d13224a249458913250a09dc34a849b05ea0b3c0a891670ad60fec86e87371326258c2978405075a1adc2f2836c87f70dbc20a811f06bb133c9a642cf80060b3c08e431d837a02a410a8f5d010a051c2a8916684bb000c10a8f5d037a451c018822721861c4c1808fa7015e07148ac811d04ba417c31190dd0e6e14bc49e8945245a1f0c4479285052a0e040424301a12604e494c425d844e430c12e9146859f3f1c08c836f21b9097605e8713038a456410a8f5d006206f4054855122ce051c0428887110a48b44c8928504ee0bd412e82cf03d60fe41808993008a437493b901a860308547ae80310e2606f40428887245a4a1417991ff251615a400180af01d10b3e105821120d90976054855122ce08547ae80310e2647fc945856b245a09dc13284f9037a1d3400180ed02d205cc437901b11220f242c589b11039089e8a381c522b208547ae8031015206f400182b1058e0c0486e9135110a222439b89912512232c846829506c64ac42979059067a0fe4311831d045e08140a184dd04c6089c7d380af1f8e05442e59166844f188c05482b121ba0b1c89a8991037a1cdc1b183f9211a4164111901b02e6082c0f541c58a8202a20dec0a9042a3d7402d92508153047410a8f5d0152014c02b805900b6416486e91590e8a26b2054d16f0006047410a8f5d0152456403a81bd203600b449f888723fe14f48b381c52236409c7d3919f0eb10716054915922de14f483341bd837a0b3c86180030152456403a811d0e8648448b781c5226a205c8bb864d07d606aa0e2d16f059e430c15f911b0152456410a8f5d038a10cc97b9147006224fa0e2d16f059e430c15690dd0e5a0f8c0de80a922b2237c8d98363067a0fe4231811d0e863bbc3d1917b10a21bd43b184e5091e05d41dd41bd8152456408e8743000601d432a9210815308547ae80a9005200c4016802b228e406c7d381bd042e0b3c86181bd0c320f8c0d541bd859e430c392916f0006047410a8eef226a205c8bb83eb0c3e0a2c18f81ab05b601cc05787250a0209a401381750332066c145903306520c5c06e848f06e20462054c2151eba45bc39584fb059e430c001811d0602221c442888913224a241ae88f90a5e0fec12e81b3044e46cc86e807306de0aac1568415223644d41fc881722ee1c8c054821b00960fac0a184dd05160bcc1c940a9800602a41178fd9038a406c0b483fe8153285c08f8bcf015206f220ac0730c290ffe30d88d4844f0cf416790c3042a45bc180888525121cac12e89910a5e0fec445891106ba000c08e822721ba01cc30a82ab055a0fe488d9135102e13748bb844d0e460ef48bd83ff045e047c08d800d015e02d40b3828b066e1b5441c84a910cd0ffe7ec81c5203605a4025861b035d089e8b7872b042a3d7416790c306022214944852f04ba18944c883fb25621adc44488cb09f6000c076811d0f2e3bc41338993133212f420181c3037e44d400482bf0abe))) (q (ReplayFast.packedGroup 6 0x1684280802704d60dd47349415069e047c70342c98902123419b8687043e19ec110821d05923a446f494191ca60c0c2a485a10a02009c1358a4f1cd24d7413a8e8b119a1cdc0338991052a0cf408f8a9901fa381a2a4ce530606087c11094290ae615d47468e870a02009c1358548a83337a47488481091a0cdc343821f0cf608841349235004e168474385030aea1c2c01a8e8b152e03144fa928b014a24e46e2888f283d250e73783431c151dc66f38ddf1bca0d0c17e941485930b24240848d066e506410f82210ee20bf417f8de504d2009c4a1942b8f6a37ca4a1c2ff0a0637c4110821f05fa379491a8def1bce50ac0338737128636e4a16c031153d50ae37b86f1091a121c43c4a9f8442087408f91eb067a048485247718902123419b82c90ee219ec34385a1153e50a2549d189048a2a4a54fc21f090219ec1108a9f004e1dd4553884710c2217c549825b15452a7e240867b0eea2a94423886110be2a3c12d8a9ea853087c1108a95152e009aa13d4270ae615bc6f754279be615d475a54238482284a54dc21d15362a5c52980fd1c1615d46ef477185921204246833728321a1c10f867b0442140491a8027153215242cf8a9526ba1dc405289dd0b92031c6f947718ee2171c6f98dcf038e3b0c066941c928705548f542c98902123419b9419043e08846fb82c9004e09a472f82fb12863ae454c82691bee120424683370d0e19eca118a950b3e15262a3854905ad508e13480c713ba029416b85470b8e3b4a9aec53b0a720b5a4a1c481091a0cdc73b82691cbe37dc17d86870cf6142412e85a1119a2a544c88571018e3b4c4ee89431d8e14fc05282d69287088410e873700ce4d72164c481091a0cdca0c8e771bee1e5c110821d0a02140c75c8ec7006a1cdc03382c91cbe0bec389928528462332164ce770a063b1c03387370a023ae401a86e90442087414589431dbe0b246ea8139010a2214a11c99126bb4d94544c29526ba384a4a1ce770a063b1c03387370a023ae401a8db3091a121c3839423284e24dc4a189132516467c958852f0d2a15b42f286b7122e254c2df80ed06860dcc0678a88a84f019c39b8221043a237c8e082950f6e384c19e8ed302aa0452a11c5011d72140c763874d1cee019c01a8dd505b604e41f183e5010a38bc776888723fe162aa0cc687043e19ec110826b004e14042d094191bee508c72f82ad05623a9c76f8815284b3bcc4258eeea847140475c803505f62a5c0639421a8423b7c2808eb90e2600d42818ec7057a50746ea542193be140c763899711a602942198dd5283f016c04254198cf61a1c28085a128320bf454b941f282e19ec34385010b420bf454b941f1bde15bc2a88df2a83f1c342818501006615d475987b31d6e0af46e5941d80b60c02a0cc50128320bfc54b85751caa0ac4a0dc7b31d6d50666f282b1282f1ecc6fa5415843e08845448a87004d504e17e8de4a4e31aa42579270a8230a6422c82daa81f1d8434441e183ba078401353eb85420b5a1f5c3eb27d5503628085050b31502e3479352a8131f943f586fea80f133436281e30479501637786e30fe9500e26681d3047150062dd896f90fa25ba9ffc6c503aa08f2187c4cd03be08e2184c30f08d20c229fec25927f7091c5ab53f984b227aa9fbc6970fc220cc43d91b8a7eb1d742b353f3811e4fc61ce8164a7df1f748bc535b8d36136c9ad53ed924a137a9f1c49506fe4f8a8bbc47f08f60a6c8bb53eb8e460a2a9f4c29b05a54f9e22c829f05a50dee361885886ef0dec2428376a7cb028416e49958d1e417c4ca53e385c20c2a9f0c5e512354f7e14c8430a76b20349da53dd853208fc1ba53db8e320a2a84fc447213d4f664968674a7af0e740b353d589a6216a9e9c495071a137a9e8c6a50d7e217c36b53cf873a05441bc53cd8992218c9de539d8d4a4e729e5c691125d4f2625584c910c213c24e1c2e10702270a9e3c7e107a5479626291e4a26b218c25586a5108a4f0c89a53c58f2245e29e1c4ab10ca0b3a9e0d35f06ae465c47153bf8956211a9dec4a708ba13ba9dcc38305c21de4067830aa76f0b8407e8356a6834d044e253b583b210ba9d9c90107a14eae264886109dd4ea61d39186a74f13141cf84eaa73f03f43aac3570eaa16fa9b0c4c526c122ee25088390fc222ec4e5935aa73b219442353998d3620c29cac2e10201485e20c8077242d4e3e25384eea717033c9a95389a5221daa9c3c79724b542a643190a8a70703f44605159922a238c18348a5897e229c452890911e645629c0c233118b231447a537f878a08b28f1d1e307a14df69ad937ba3ba08b29bcc57b0cd61b329b8c47f08f611f414c8375109610b29b7c3ad087a0f429b6c777094625f40629367938e239c9af5363874e13c29b0c39f230d4d7e170838306154d6e3bd869b10654d6634d8994a6af1164169535588e60bd41e853538aba15ea9a8c0a104354d263ed881a8d7b1af436b53478e361fd437a878ea68b22044dc534190e2180a99fc1b30c594cee15292eaa67321cc4bb5337812e059a99ac77510610c6e261831aa66711542755331875a10f486e532f84f60ec41f65329939225642e886cca64f03640698026a64b0e8c13d82d2a6370ebc1f853138cfe167a985c8710ab617fc284859aa60724644e452f7900226028e2d1c5105d) (q (ReplayFast.packedGroup 6 0xcc437c80070e2a1a1c33d854b2827166c3c7531194f6091457a4757843e08843ab52059c7a485c73442c98a96001c6f4848d09020b2401f804b1b8a0cc490285731d29481638a86870cf61d6c3c785510b350b262a580070e2a0b243ad85510aae49ec02888d184fa1e3a164cde91d2a0b240208dc50ae7154474691c70a823a2a164c54b0aae0142068c21f090e122c10e81e703de084421640078592060c7488de926223a1c0278e530606010c6e2802904ea23444699205086615147468573027603440038084a737233c0405311830637a474882c90e1615d49cd83031ca600a4945893112722644447804b1c4601046e2821f043a3f340f881f5040638f4741931103ce0ab41fc863f1cd2264c745539b8cf61a1c28485a1030637a474885750592120424683372736012ca0982811969504ea1d8e22a737060c6f48e91059200a472985750e1609d4544c8d3126e4a2a0c1c2c9030637dc5448e251ba94ace0a0857116d9389601f82231c5d2a260c182c91c4a37dc0148a891dbe4acc849d0930f5a3baa849d35d06de424c73b52b383060b247128eb9005237dc33d86870b422a2476f807f1c2622ac44391ff233e3b4c9598ef295133ae49cd8e5f282622144c8941d0a823b1ca0b8221043a1cdc4d78a88a83b0164a0bc2b11ced504e09c808500b61504763539b82720974469843328263b7c9cd941f1d8d504e12e88d3086604e445580850f5a384c02c8eeb26ba0dbc73b539b84ba234c49b920b0a7e3b4a712cdf70052013c021804d2826397c6ea8e2f02723894a0b8e4927363b7c4cb88cd13223f3410f821d03e2080c98881e71d4e0fe431f84191d8e264c73b539b80521504763805b2735505e02b81f5010138966fb8887245a41ac2a58ede8ee312042458ccf032a1dc465a845f07d91526055812701a1060e240848d066e0b240c1854905fe1a1c33d9417283a167c6e7857302823892a0ec1830902123419b82c90a920bfc343867b283a14242ba85a1043a312c2408487048e09146688cc30daa13c2a0ec481091a0cdc1648183282e15246e5804d2837088c6de54178a9200fc11185530f6a38aa2a4c687090219ec2458db90086010401f85a128261ecc6fa8555284e02741688be91bda0fb42248cb48307060ca0b81830a9237c429f942a8a93060c2a482c9283a377c014812d0f6637d402d8085110e2214916899128360ac46f3873726c9506e6f2870d283550760148a92a837504c9428de49527016c110821d023e0dbca198de68307152416480290902123419b8a93283a506c02d81830f6638449ae836f1cea50ce39b8a9e8307016c27d8139005202ac3d994331d6e013c0268e5d1c5a099413a88cd11a600242198183010150ce09c8934a83700a4a0d87b31d89506e17f86870cf6088410e85350b42506ca19811f23d60dbc2ef94370aea312c1238cd0a86f3adc8498e6ea83704e449a941a91f710cc47d54338f663842a0eca93283a15cc3d98ed0a83b1a1c33d859f02720bfc03f8481091a0cdc712509380b21cb454f4e2582ce2db2549c2c900522a4c3868e25283a00a4386909311a2481409c82ff0602001c0688573284e14e47614e2595261c3484988d30866152416480290442087429f83011156016c02c8e0d286639c2549c13905fe0b240148481091a0cdc343821f0cf608845499437246a012c14082c70b4238942a894269c4b32d4a1d8e211c4e389402c870b089250f64508080a87706540c58ccf0cb62fa2a1bc0291ca2016409c943728761ed40e3543b8a8e39543859439a516291c04254378aea15cc72a8547038d2a4e2a482b1152650d6110821d28670dbc08f4a9382720bfc03f82c90052380c54980ab2866221c44d80d10aea151c72a543380aa50660148084926b15d449a4a938902123419b86870cf6167c0b081c70ae62db22a4c48d090e2a4c1bc82c909020cdc110821d0a9250c43d486870cf637e46eb82ff0086168475d857501322db22a4c2c900521524a0c870d0f661ea43da8ee11bf23b5429f941d1d9150c60908116a843106498854198f523982549c2c90a921ea454941c980ae07d40e44a939cc21c346fc802904ea234c21989371526010c0268dd71c621a1c340867b0d0a088410e81ff042a2a6e08f922e952737e40148ebb0aea4a2a3b8c18d17d11526164804b0f5237e41118e308593087c11082c90a9209a491a9419004e1dc454982ff28652a4e33d86870b4212342438df71dd62a4c1ba8e77068a033c5574a9385621eb476f47718902123419b85490442087c13480270dd20a2c243821d1526294a2a4c2c90902123419b821f090e08842a48771282650a454d837504d6009ca10943128671ea46fc54318aea50caa10d4131bee397c06380cd28412a6ea09821f04420874a0a943115363bac72f8345068e00cc73b8e1304d60454013812128412a6ea0a8221043a047c10f8221285e09ac0138501153550ce28087a91d7550c6a0a8221043a37e41a3811f1bbd504ea1894131bed1dc62a482c90902123419b8687043e121c33d82210b421404013826b06ea4d74a17941528621dc46fb543185f60bfc72f542fa85e0d1c1a18e78a85f1a1c340867b0d0a38141a2922ea6bb088410e811e8a930b24240848d066e1a1c10f84870cf6088410e8e911bd23a5472985490606) (ReplayFast.packedGroup 6 0x2144428889251223e43d189a51dfa0cf472386230726079c10884dd1d494ebe4258ee8a5fb12342438221043a176c3d1811706e53bee19185511ba5399e77b8dda9c33033c5b24da78f5a3aea31dc88701010c8e164821f04424ebc31d8e19246a399c01581391b4e50c4955872b00b6463c0428887110a47fc9448efd06461eb40ae8ebb0e0e4a2c2b492fd1df50c8e35b85c301da1eb46da8ebb0e0e244c94585e50ada0c8aa18c53d0c754dd608f815ca5571eb47644da78c76088410f8e19246a369c6d593af0592399c09c802b000e1c7c955853d26ea1c9c3a28e7100b22a7c0428e0d110a26444db53758e0e1d6c01587a310963b349ba888723fe4a2c2b488110f1620d47655375805622ac0428e0d00b20dbc73852ab8a7a3b3a76cc56926e936ae29e8eb29b4f4ebc164863b1c32399c09c802b0442087c91a872b00b6021444292891dfa188c6d3821f043a3b044258ebf102a269474f92ab1c81369e9d782c90c763864733813900561cac8c7805b010a22149448efd0d6e222447c889f1322221c8ff80070eb61e5c38f85c30e0e244c94586950bca15a42b6878f0f160bcc6d58da7015626dc76c87450f460cf41c9824501fd3b66740884b106a39f44088e7a9b4f16fc6d3816a9b571e5c110821d01da047c54f85bf06de254c6d589169ccf088410f92350592001c3b48def006250c46fc853d1db2399c6f8872b00b6442c77e4e678062170c29e8ed91cce37c270cc63b0b860b249d780070ed2123424083310f5a38646f28df9005e14f46f8872b00b63b64042888525123bf47338def1ccb1c747324e6780b61cac6d2918f010a1adc4438a9323fe377c2d992da9c330b243d68481091a0cc431d93af000e00ac09c853d2882016c83080851cc2399c44391ff0a8a395438389130bea3edc4258e631022386276cc12123d650da31dc2c90c761edc6f9463b8e9a087c1109443246a1564343867b0442087ca2192350b36001c38f93af00560b24a1d8503288e1d6c3c5863b110e47fca1f87b71d6a3b742c588351db1512619e935ca88f0b24a22c7b70f5a3b52a21c2c9275e50eca219441288a41ac3d688d308661edc31d8ed4a88b49ac16454438056088410e872b00b6463c83081c7238e16b47308e03153e047c1b78e50a8831d3434386810cf61a148f490610f5a016402a80571d9239c47068e430c2a106416e543f843e08841349235004e012c715919f1c4d18ee0158fcd115602140f8805900ae18ec71d94351c0150ee0a381391be550de09681391bbd50c63d682c8a75f0b249d787ad1bad3eee4088dd8824f02ac09385b91f754ebe0038ddd2862372c6dc82c927621d6c3a68221043a14f46e6872b1096376c9d79437023e48dc6dd874500c226942978dbf0c460342a1bd43700ce01846e1836f1b7550de10f821d134a14bc6df862303ce50440f753af806a1c1c49e91ff245a4a2c83588110ad237046ec871f275d50c61648007091a087c2408221246a0cc43d68dd70eb61c743c7858927631edc6e74f019bba20d43c64e658b12022a70ccdfb1cca41843d6805900aa3be473e94351c313bfe77f87450e8239f277fcef90e9239e270dce1b1096386277ec05b0a5d3ac64258eb09def212c6ee486d90da3bdc77e884b1dfd21b638d886d1df24ec4780486d8e361f1c4368efb1d024b863ad92a4a5533b34767886d1d95485e10e8a11048a28a2902c6ed0f1d18ee10f821d0c7e079a164d2a9013e0b2474792a9284e18ec0148de9000e371490292ad242e4b8474154278e0e1c24743804f1ca54b86443922d23fe00a4a138e9b283a4b8474394310096388c2c58e990f8e0f943fa54318052394c02886db04ed4b86014804f009a394c7118277077a0f349708e98a83b48b48ff80290bea244c743804f1ca6507413b5427910e47fc01488111d323a74a1385f50c2e244c7435427906a12342408fb70f2a505e1428330a42f221c91691ff0052485c7438707122617d4a0b88151d35505e40b8e9910da3a7290bc04f009a394c9398e22a40b087c10e805b00b2015c7458e691c7a18fc0f7842908323a6c40a8e828c774aa4014801100260b246f48007091a1204110821d0e021c7438f871b1d0e0cc47298e99282e3714028863b0bea06844898939111e21dc8e58e83026e021402c8057240918ee6e28e53043a0b7416b8217242e06ac71e83bd04ee234c219863aa82f3a647298e87090219ec2458685007e388c31083f50bfa0f3465c8099018a2e42954c21f044250dc01386e90442087ca1b80270a063a2ca0b82c91d1e151474385531b8a016c3838de9006a4aa42fa89131272223c110821d11560214a188e06a553505c1648e8f000e15147438221043e50dc01392e91bd2509c74c85031d16154c6e2805b006a087c09b8085110e47fc2c588171c464aa47415437a82e0b24134826b2857154c16b54278fde507e41a8e9ca5d3087c11086fb25d1507630c86171c460f3474c5417800e0b24110821f282e009c37586f9090212341348331283a09a4135854d05ad5076343867b2825505e1648e8f000e1a1c24684810cf6140428186e90dee166c2ac878f0f163a7419888351d320b1440b8e82859337a4343821f0cf608841649417004e140474385511d1a166c2b885571b8a04ec0b389f4a82f1544240848d04d2))))) (q (q (q (ReplayFast.packedGroup 6 0xc8c045813911a21ce43d1851d1b9e3b0c02d8a93091a121c3b88373286639ca3b8c00705920c8c045813911a21234240877105620cc23b8d3a128b249ea393ceb300b616ac2d68ebb1c161d6c39c87a306de50cc737451d8a3a1dc454985c70e4d185630a8df09527087c11087f9246a3f32393c77102722b0c6f882c9011650ec28e8569000e0c8c4688715090219ec8c787270e5e1cdc3998df91bce37ec3ad8a9304d6212c3c5816113f206c2561c2c90646022c09c88d10a3a15c45618569000e1c54164848d043e120411087af0ba23aec760875b27421e2c198885f04d22c6c9124ac38ee200ac164808b287614742b4832302722344003848d043e1204110923506624e843d78e611d92016c8c786d906011dc628e856905920c8c045813911a2001c246821f090208846dc85711b9648d419893a12899147600382c90646022c09c88d10d0e087c33d82210a3a1dc46e092350b36513439c82690e2a2b0c3ad878b09161a142e58ddd106a212c42f87d3161a1bfa561d3a10442087c1348b0524491dc628e87709137117c169477185925134240848d04e20cc416480070646022c09c88d12742152c93d45499bba20d46ec451d8592022ca1d83230272234428e85491be118562d58df88a93016c164821f044215246f292351f9a37bc042888723fe4a2c3d786d91bf2463c2d68a931bbd152602d8007059212342408271005e0cc40428887110a47fc94492451bde1ebc6fc93a128b2379c72d8737153e377a28ec2c90646022c09c88d1000e1a1c24684810cf600ac2a48271288e0cc428e859b1d664e848e38eba8a3b022ca2782c90a9212042468271066250ec09c889b16da50a40b0804d0a3a333c3b886151c51226e2808481091a09c419882c9011650ec10f82210a36009c0b389dc8c2b00ac110821d00b6471c18080850db2221c9168273023e2a7c0ca8e211c620a6430a45498592022c191813911a2001c343848d09021a0433d86850a920cc48f4805b005650ec8e380851cc222149d0928924f65164a284549a89e00ac164808b2876001c191813911a21a1c10f867b044248d42cd8e6d05620b1c7388ea100b2021444388851112226c4c888f90a92498c5614e6d811600ac164943b00b6442c02d8687011619ec110821f246a166ca27802b059250ec191813911a2001c7368085238e221c444889b11f21524561c2b104d2087c1108a9b0eb61ce49d087a304fa09ec19e80271586111c1c94e6d805639b254dc687091a1a04243867b0d0a088410e8375153539b602d82b1058e39b472d8737153e3822a28c05b28b5513ea2788852512264444382c905f60bcc015808b2876001c191813911a25144a2a91c728ae39849d0927b28b2516e7288e5b0e6e2a7c70154598a02087c110826b0a36009aa2bd1c723fe0bcc0158687043e1a0433d8685044248d42cd93a11d764a2c36c918f0b5a48bc54f82b11cf1515617d82f30d0e087c33d82211cae48d42cd93a11d92498ca29c2b11ce15146164808b064604e4a2888d0a89f0b2417d808b064604e4468944f28a3016c02c8e710562395aa27c2c90056022ca1d808491a3087c1108df511a20beca2748d19bea374c7688ec52876087c11088d1289f397491a855891a3234402d802b044208748e3808506023b8444386d9113615247088a9f023e0dbc73a48d180b600ac10f82210ae23adc91a8e5d06021b642e3918e8273022c19182c90a823b4409c87af1dc104e6164808b064615047688df50442087c281813904d6009c01480070d0e19eca27859b1d6e511c72e875b0e3e2342a27c0070eb6088410f8503027209ac013848d09021c7491a83310a361e3aa26c7af1bad51260268e2aa74b01649d292628273150409c535d80564d747398e6f1ca2511e12e91f124154d760158059010a221c442922d1322498c730825d1d7504e604583230592087c1108df51ba63b4473a944700b204e40158571010a221c44291ff13224a2c36c89af052a51247084ee980b223ee8ba9262811714f41918551059237d40458007091a121c762935d067a0dd41bc854504d63b146e9805b027200ac10f82211d6e3994042888723fe48b412e8e5d0e3e3ba41568ea5040a137447d82f30f221e3c41a86f71dc6009c2c5804b1c59512e10f804b07c6085c0d3535d864615440458ee11bea0b24093935d1c21511e75b923505ad510e39d885ca883379c73c8e71024e3812a1fc37526b93f3601580311bdd23ee09c8fcd11f60e4aa1bcccb048e3122a18d431070e0e0c5b55215a42a1e32a18cb65071a2df297ec72f231d435638983009ccb176c8f5408b8aa2022a3fcc02f00563792045c0070ff2399419182c91bea374c75b802b0272022c72e825d0e26234c21983011156016470894351ce9022e6e9808b0e4e1d0c3a290d51cea02144428a9f2585022e3ad871f01164bf4a188055286a3842a18c71f011615a43ad878d1cca3adc3408487010a221c44291ff25124a2c36c870f1dc620d429e8ec51dfa188c3d18859053248aa1f5c04b07d54b0e4c889af1c213bee96188448ff3001c19182c9091a12041988efb0aa237d41798139005614f4762805b28621c9c3ab87410e8a012c7728e751c5a1fe40428e47110a034494486231df950c629e8ec5027200ac3ad93af1dca1ccc02d821f043a) (q (ReplayFast.packedGroup 6 0x7ba07fc34f0e6216bc081400984ce227c4c88295052603fc36f81bb001141ae8358c8104823082835c253048a2f6277dc34316fd2d562d68b5498ff091c63f4ea38442087446dc073023d050610e88db043a0502736c24116c1399e7468ed524c639ca710c69f094a20c26f2ce8d0b563a2a667c9990b5e16b47644cbf944a09045314ca591ce24a25b7c5af1bf12d565b780cf1765278e243868110b5266634386810cf61a14707922f0b56383246dc25b048a2d821a3c21f268509d673b8e491d8e3a9c39b92a08273022c09c8dbb00e6370c0388dbf068e09d41638dc907fa36e46e288db1baa0bfc240848d066e122c243842b02622da40868ca5070e13ac65f4275811604e46dd807311b637546dc899900ea37346e180711b7e370413a88cd1322264c2038e66933337143d48dd691b70d1c6e288db1bae1ebc2a88dce91b71d6c1a387390e2a022c09c8dbb00e236fc0398dc300ea3734098801900361234240867b11b60b1c198878d1352376c49ac84b0361236e3ad87390e2a01cc6e287a305a61d0c17980711b7e01d46e680731b8637244cc88db11f20ff424584870856087419e810d072609145aa4743803600643ad86ff0016120433d848b0d0a1e3414594091df50d1e04581391b7601cc6e18dc5026236e41a383451bae0cf46e980711b7e01d43a187b31ba91d0e6e6875b13521e8c3a08dda868f36ec0398dc51ba601d403882db068e04343a187ad1dee375a3a1cdbf1b863734340848709161a146ed84350c92189c2038cf2868f36ec0398dc300a601d46e68737052a1ecc6ea88d9245a41ac6e0871f00160d1c179828b07c6506a1a3cdbb00e6370c02980751b9a1cdc14a88db11f208741c987b71b9e3774122825b0daa2d8209cc08b0272373403c8dbf1b8a01ec6e18343090e03b4246837312690b163a19236827303b4098808b043a0b1403b8dbf053e04e46e781610b5a2d6c5ce81c3036a2ef432a8b4482730b146e289e3068e375c3a2833d1b7204c42a281391b952b0e2a882dc93c7022c162829b01160b1403b8dbf126b03b4098821d02ba08c45a842c58a4603b46e2808b091a121c6e1837300fa0d0c6dc8131043a05745a88223048236f41058b3a827348dc49a8dd48263022c0988de9026e04946e280691c0d04c60a1813d026236e40348dde81171204243821d0116029c4f18139058a13ac968413993c6022c053821d25a2022c09c89e3014e087456185d925a52b0e0038481090e13c4246833110c21e424f1c08b014e029404f821f044208744f1802713ae2ace12089d093c7022c05380a5043a275412089da859308744ed824513dd05069fe8bae8273022c09c826b00860b246f9800702821d6c343867b0b36123410f848104420abc19889e3004e1ba43c749e3807e088c71542c9811604e413580430592278c15e82af0f6e3adc72e8aaf8ae200d417d8aad8e262a26544928493c7022c09c82c9057a2b0a0a0c2c913c605046fa86158f5a37e20a0c2c9011604e44f182af199e2ab434382c9011604e433d826b0086166c4f18481091a0abc1988ccf156605040038aaf013218545b74ab384d6087c11085031565333e76a87ad1da1185630a8ea315633acc2d58eba955f087c11080270dd21bdc3c74aad85f61ebc73049e382720af40454943831e4fda09cc9e302710aa634386810cf61a146f882fb23d104e6240848d155e0cc409c808b0592001c243837315620aa4a17895d0a3a0bec556906b11a624dc667919f1285333e0a08043014a2772556ce11068639d228ece510686380a154c2c91562121c24683730552120455783310116147454382fb019e395c556853b24f5147609c82a901161a1c10f867b0442010c2cd851d1567027c0134043843e08842808043004d2ac6243848d06e60aa409c808b059237c46f38ddf026a0d0c281821f0442027c6f28026855304e404582c9091a087c24382211566278c1b982a91bce377c09a85ad06862ac45c08099004d0aa6243848d13c60dcc3438ab309022abc198813901160b2433d8e6d0b36333c2b88e2105520bec751c09b25650aa60a08e510552380c39b85ad01560d0c9c94e21843e088401394291c422c02736c487091a0dcc0a0821f0442010c3ab80270df237943d1942e9c430bec2d68e029bcb02944f04ccf9caa382c73782fb0b5a0d0c6554adf891a121ca1f4ac38f6e37d2559c481091a2abc19880070d0e19ec28086e90dee504a557c13901160b240038687091a087c243867b044209a491a80410b361d5c013851d13c60dcc5618aaf246e50ba557caaf156615c42d68e0a9587379c6ef8a938b5a0d0c55949e38116234605291ea8ee329141208a7e8a3b140c0458481090e08746f88eb30ae229ac1118241048a38a45168adf042613aa09ccdf3059204f409c80a501150c8e10e9423149d04e68f58e731be6022c164848d043e1204243822106e6383c1a189e313c2009c0208331038e0bec5b2408b859212342438221043a022c09c851d1b9e3b0ca1d87711daa0c8c1ba8e73023e0d140b08e0f0b722e02191c08b0a3a373c09c8ec300b62a4c164943b1be60c8c468821f044209ac56181c705763a8c66780270a02435475a4ccf80b60bec0428301110e1c4c9168eb504565122561c2c901160c8c09c82b111a11dc6003875b0592) (ReplayFast.packedGroup 6 0xa4c05e831f024622ac8c78887110a16dc2d985b923fe26449448eeb12264a2c77e86950bca246c4ce835f1cee14b41be818300ee3bcc724884b134a000a296c0070f790d7e4d787bc863f02f413a805b0e563ae401884f9000e3b4c6d98e13063e04840ab8085231e022c7488887110a01c403989912512392473b8efd0f5a4c2431286b7037e0d8218fc05b04ea3ae4018831f110a4ab218fc05b043a26448f5811b00e60cf414a8e768527016c13a8eb90062001c7698221043a37dc1498e1302a2038c732856900e64a2c08d8e771262085619e8214852737dc13a8eb9000e36cc1108293024204b4070831f1d210a4e02d8031010a463c44388850b6e16cc8ff928924ea3bf213ac0070a8a3b4a10ac99105290026004888481ff0d0c0fe83fd042a4a7c149408fa3d6384a037d19b2509010e090918e800f0d7c13a8007012a010a003c08f1c2614b476385ad00c20d7c13a854f1dbe1cac95889450f86001c6fb806f02b2087413589f714da39dc078829480df170c1af80071bee01bc24684810666029407f452d84ea14ec1afc0071bee09d40248501011e384c0378e5f1b663754017812f00aa0d7c1558e77010a0d2429c8ede86bf3754763808f1c2616b41af812f00de397c017918f0e561cdc76f82b71ced0d7e047806f000e37dc2e1848d09020ccc0b280fe8557087c110826b00f6009a13ac06f1cbe3ae4389803b0b8619ec3438599011e384c0038df7044209d409082ab1baa01540428103110e0bcc8ff922d01d2244c13b8045032a38ba155c48d0902088401e8159066603a213ac5c30cf61a1c2cc8eb9011e384c0378e5f000e37dc07f92cd05e600f46ea812f00aa040e389803b25324a12047c103000e37dc0478e91029e47ac0398e77011e3a440038df7029e087413a8365023509d6763873700ce023c74880071bee053c10e8eeb0b5642c408d4103800e37dc2e1808f1d22053c07f8221043a01d41ca8114811f023c03a806f1cbe001c6fb85c3091a12041be833301fe05346ea802f0a82424c76f408f80de397c0038df70b861234240837d066603fc0a68dd50242023c10f82211d8e040c73b826b00e6009c02480451d7215647178713038a0aec7534103800e37dc2e1848d00de12041be833301fe05346ea8e5f005e1a1c33d822100ce1cdc54f800b01d209d42cc40ff8d0e19ec11080e701c201242cc408f8cf60884009940d01d101be0038df70b861a1c10f867b044209a402380ff1cee01bc91a80271d72166428192cd1d8e019c39b808f029a50b46ea408f800e37dc11080470b8619ec343821f00de48d42cc80e9063e3a4413480270a063b1c07f8e77091a121c7098373152501be07f8e7700de3b1c0478e4900e201ac1558e131baa3a4472d812f128a223c15f8001040a3a9a047c06f1d8e03fc73b80071bee123424381b3011e384c03e85ad06be3a441b9813502064a721afc04704420c7c0ac80e0811f001c6fb80470442023c748814f055f0c7c070408f811e09d62a587b71dbd023e037805301fe001c6fb80470b861a1c33d82210b324b340748121063e3a44155808f1baa09d41638558855701bc76380ff1cee01c402f8e12820703b4048807c80df014c07f8e77000e37dc02385c30d0e19ec110806f00ea01e46ea8e131c9204bc0818eb90b3200c4074831f1d220d0c3db80851dbe22144c8829307fa0b1c753410380f201d40378dd500a6384c0978e4901fe39dc29c8edf0e5a4a8475382bf0f6e3a4207fc0ff00a601cc036807b00ee384c6ea8ec71c9216b409782ad05623a9c76f81fd0e564afa07fc0071bee011c13485c3043e088491a80270a060abc1588558800f02f407f8e13000e0d7c73b40078556040c6ea813b01fe384c05e852d1dbe16bc16180068b5f0164146807500e20b1c13a452d8206375409d802b00b2021444292891322221c91891ff051a0aac07f8e130b861a1c33d80bd0b3e087c2408221043a1cb48cf83631d7248d4819807500e217d47638e4904ea14bca2586170cb6070c0dc81bf1c5e3bb44248be10fba065a155c1031baa00ac09d80ff1b66397c1558edf0a5a39dc02c87ab010a41847d7452d81fe384c05e835f80e6001c1af8ea28557397c155854b1d710aae0818dd5005604eca23920b1d2224e415b888f1cee04a602c8084820703fc70980bd04420874034852d000d03fe2e186870cf602f42cf821f044204a407f8dd5020616b4763850300de14ec75c8571013e009c05289f2820703fc6ea81290b861a1c33d80bd0b3e040c155854d1d710aae2b880911765040e07f8dd50b861a1c33d80bd0b3e087c11082ab1d7215c45808102855702f4246821f09020884021923516020ce40678a9882072c14712802681ff04a407685c30d0e19ec05e859f091a120403f80ff0206022c19b816100f62d54763410382063a9c07f802b043e0aac15b88ab1cbe3b7c443870923fe48b413b920b239649cc1de8eb91dda38bc026930c82070acc07fc8ab253e02ac09480551cee03fc77581031c9200ac4558887110a47fc94480091cb60d0c7638e910b5e4c2476f863f0586397a31fd20b0a723ae22d7c4072849040e73b802b00aa22ac443888523fe4a2472d8ec70b5e26441b183f9020516be36c872d1dbe14e48ed8eb882072214944821f043a396c76380790c7e))) (q (ReplayFast.packedGroup 6 0x37a2154c72d0116014c0988085110a26448d982a9068a3a2c3cd918e8553022c029872d02620214442899106c64a24443848d090e01cc1ba807101da01fc10e8ec91c9636d427d918f0a5e1adc31281bf0236059c2e1854506c23aea10ac08b00a604c47478df51cea3b8401588fa824f01f4003875b011601c403989b700a604c410a81271be239c4721802b010a22144c891b326420cf40208ecc824f04c40458053136e01f40398071000e1d6c154821507fe049c4258dfc87ff1cac003875b01da1a04243821d005602148c78887110a264494484331c7a38ec83091b31c720cf408d80411c9e216440892bb1c9a38fc2ed883507ca0ffa219c72b0a5e1adc27d85c3000e1d6c3cb89a50c4a0d1c8d98993067a06fc0208db706c2151475f43479cfa212c74042159d8a37d473a8e4700561cdc4d480851dca221410a80408553001c3ad808b00fa01c403989b705520d1c7628e751c8e26a40208ee4868f022c029800b026221b446f8433010a00047e6802b005a07c41a38de090db26dc03e82a9000e1d6c045807100e601044368e711c864c84766486d811601f4038807300a604c4093802b010a221494485b30f6e39cc72289a91db516ce71e89a51d350aa6045807100e6014c19e82a91d8a39c42d991b28553022c0298131055237d473a802b0e6e4292154c08b00a604c415485b3236618fe3db8e688b67022c029813111be10cc0428001005618fa154cdf31ce600ac8ba91b2824f378c6f389a91bf501f64db807d024e3b12151c9350d02121c24586850fa620d442c41279c1a3a2c6f88007115622144c891c11ce2022c43692aa80fb001c151871f136e022c0298131024e1cac03e8077055200ac042918f110e22148ff9289135e381c2d987ad1c2916ce03b8e011c0e1e5c3db85b2935f022c03b80070b5a16e42d98e4b10db1d6c3a2927e8b67014c4d285b310da3b5476d884b1db921b62a28ebb0b6f3afc4258ec08b670a3400d87072516244c2b485f50b6e0ab42d947f990961d6c0d8878a8b6f001c40b886c8b673aa47588eac85531cac6d28ddf13ee221c44291ff25124ac429785b30b6e16b46f985451f9a4b6c6f7407d80fa3f340158de91bbe379c02f85451be501f603f808b00fa1cac02981310d0e1a0433d8685043a02144428991251214bc31182a91c0e38149318993245e0fe40f48e1b010a22144c892bb04223822154c72b0116014c0988085110a4a2429786231322221c8ff8487091a0dcc03f807d000e08744cd82a91d2a39a43ad899307f201040f48e9b2576084474142a98e56463c2d680070d02121c8e094411ce61d6c3d180411dfe21644088e7b106a15143c58e6f0ad21842093c08b00a604c47478df51c2200ac04288851322049c72380771cea1cdc4d741279d1e38446fa808b024e3b840988053005602144429289134a4ebc77242a3936e022c0298131091a121c3fc8085110e48b415482a316ab0a6c1b942a99d8a3a2c15489971cad0a8e045807f05ae0a8c09880530ff226dc042888525122d546d98a990e52418430a4db3a46e001a5aac08b00fe0b5c15180770262014c3fc8007010a22149448887245a00647478e5d1bea3844723825d0602049c4d28eb70e223b847728b01a5ca3b8a54cce0313363982394ce8b1c0e3a3c74a87290e6316e48c7434f8e62498c14a834f1c0d26de243808b00ea123403d837300f2014c0988007058a26dc74a8e691c0e42b46f449b7936e38543d68e10936f27dc4428991152626dc9098ee0952739d4536c7ad1cf100267078e451be639cc4fb802b01560d0c00449f7800222ac31f49f3a88239a244fc0490b2a03a236fc8351bb918fe0fc8de28b5f1d1491b4597825604dc6ef41238cb6048a296c52d0adb09141238af88a77087418f452d843a0d7e533825b14fd0c7e121825714cd0a4e12c814084eb163c9664189a5a2165a0c1c7150f1d048e10e92d32589030e240867b0f221e3c38d8844811f087c11086f70df2009a020c7410f45001e0038ed3063e09d475c80411cbe1c4c01d826509f2001c7698db3011e3b1c02d81230242060c443888523fe48b4944891325161a542a88edf0e56463c297810304ee1adc2ae85e50fbe246c93a89610186180c0c4886e8307048c090808f1d8e016c13a8eb90082397c01d80848247023c763805b04ea3ae40208e5f0076048c04382510109048e0208e5f000e3b4c13a8eb90e2600ec240867b110e47fc9168913251609dc2fa8569077a1f7c77685e10f2a1b54423408f800e14f47694041800e3b4c1498183009638bc0208dd5005209d475c80071da6016c2a88edf0e0e048c2c589131dda17d4391808f110a4a241af89a51dde1f1c14087f486bf36cc0c1804b1c5e09d475c80071da6154476f87070052048c48985f925161a540238df70ada01046ea872b011e22149448efd00b64ac435b891712d6188c005821f043a392431681e704222054753408f811e060c0208dd500b65062091c0071da6154476f808f0e56060c0208dd500b6012c71780290016087c10e893112724a244478efd0c46020c0f881f503ce3922047c1830082375400580471bee0484091808e8307001c76981830aa23b7a0c1c0071da6060c18fc5531ba9060e0038ed303060a4e29e8ec68307016c39582751d7200c438380071b66) (q (ReplayFast.packedGroup 6 0x6f40428103110e0bcc8ff92ed01d106f6090814704ea3b42093c007043e0884280871d0092165429080e9259a0bcc19681211cba00bc0938e7504d60aac0138ec500a601cc03b80851c22391c4438885245a4a24942899b134a1c447708ee51dfe2c02093c02f024201640428887245a4a1438886171dc5030e03e807f000e08840618503037a0d140148031005e00b4155886d024e03a429a832d00090d160de80c300fa001c21983490a3a0d142818523055601246d58eb48a3b01f406184330a06147415580491b4e3a1a28ec07d018606f421983490a3a14d476a87ad1d1914767438e6f0e5201647438e0b025a0214743942f12690d26003886d017a0884005805300f601d407492cd135e0cb409085351caa02146d78e6f0692382a219c1bd018601f4003848d090e088438484330016014c03a8373135e163c162827501d20484179832d010a040c729851d126926be74689b71ce510ce38481bd018601f40038433068b0d147398059135d0d162468487058a0d141b949af8e5a26ba4dbd3231c1d26be003848d090e0b1454f837288671c240de80c30a0601f403f84331cd23a3402c89af008e0b5a4d7c0070b1e087c1108275004e03a4090826905e6040c72944338e5250bc2198055126a04b40424935910a26448d98a928e5303b4219c7ad08651c260de80c300fa1c24394812100f647ac0958e068e5324d403d812d0e5124d603d94350a7a3a3446fc12d1c1d21ae711812d1bfd1c2603e80c30a060aac02281bd0e1214f471547098186140c155807d008e1c1c03d81bd00fe001c384888723fe48b4435891311be50d429e81c7263a265a46fc5030556011c38388df1ca6065413b48df8f5a14f476a47298e5210cc3d68e068e5303b421987ad068a3a32384c1ff000110ce34386810cf61a1491783451da906f63db8433284e01f40238e5300923a1c0de800b0e120114711800703fe000444391ff245a50742c582771d320ef4a0f87948e13087409081470c7f04bc9648e068c2b04bc913443380fa06f421987090186140c155863f0c291c2600382210242051c07088df23e224d230ac615010918fe003888723fe1edc49a461580b218fa219c0c30a060aac03e807f000e0884074832d05ad06f6061850300fa01fc0038029006200bc01682ab0a6e049e72a8e270e3e0cb414583e305b5030e03e807f000e049c3ad80c3037a00a4018802f005a10cc2e186150b2a156230ac22101d20cb472a8e1f0e3a1864290443380fe001c110886d01d20cb43848004837b01fc0038221037a1edc219812101c609d4070886b05e60cb449c8729000910ce3db81bd000e185402d8085110e47fc219886b8ad21844436443380b60214443922d23fe001c05e822101d20bcc19689970866071c384c5451ca9185600382211d86163c13a815101d23834179832d00aa395c04288cf132d06f6003875b00161c2430a856901b606f48ff86110f6e21b2384c0470092002c05e86870d0219ec34282f301b206f48ff922d132e47a472a8143086506f6384888703791c26110821d00b6016402a8e711c1a0dbc08a4615808e011402480bd043a039c0908615110e0214000805b00b2015c0f88eb31c52395c7388e430e0e0714a108ea08c2b001c91686151c4e395438482770f1e0f3438d8ebc8c2b47fc00384331c52162c765871b0f1d10ce38384f900b61cac042918f110a4a2429788ab104a209c6d4826510d5030e00382211d16016c30a8433010a221c8ff922d11be24d40748049008a509c7438e231226162c2fa8e991f6e030a49ac5690b2a184474348df800e0bcc19689971ca510ce11084328c2b016c003822102421854014803101c6165474346158242001c110861501c603842b4859505e60cb474386111ca624e4394c877132d1856090872b1b5a02f40248047284e3a1c729861501ce0bcc4cb88cd11a64a2449b92b10a5e4a2c2ae86b70b924b6a30ac0491d0e509c39580070ad2163c9458e8d12624a242e792b0824f01f40038127024218547458e9500b6237c014872891bf3a5413a87ab1d191ca63958dad017a001c02480471d0e394c3d58e8d0b1e039c1798997119a234c9448937256214bc2da85b125b5185609080070d0e1a0433d8685025a051c3d6922f1daa09d400591ea824f01f40938729255602f4003822100b61cac8c78085110e22148ff922d251214bc3d68db511be22ac75d86150b2a265c47dc2f301d122ae35b87070f6e22ac94548df9b6a1adc05e8049008e3aec7308707248a1edc455c55d24e921b62c785951d691ca60038029006200bc3d6861487ff1a1c340867b0d0a08848f483ff1d6518561108ebb07fe3982093c12700fa001c1108e8b1d2a1cac10a8729086700a421942159d1609ac0398215231e37941a2c15123d5085610f8221005200c401385011d0d049e03e8007091a121c1108375024e016439682151d163a544e68e0705520d148c78433806200bc7438e5307ff16541b0c32d01d10d1610e8de502a2046a154c059001600a454f4215824e016403e80bd0f5a36d410a800b0052011c0428e6106922a6a10ac7ad1b6a016405e8007044251142c7827501d205441968e151cc200bc1a48084824f29b4734407d811601f40398127042a2a4c7344215811601f40398127136e0854154802b0c2a) (ReplayFast.packedGroup 6 0x15a42c7859505e60cb400280070b2a163c39c875b0f460cf428e836f0a5a0a6c2b9452d828e237a28ec0070b2a163c2b4805b0a3a051c739886d023a473c922451d80b6021408188851cde264408e400580b601fc0028e55028e0214443888523fe264494586d9231e16b43d18e03067a0dbc08e8e50872701ec39c80070eb6034402d812d0e2a01fc246848704420a8c28e8121010a221c44291ff245a26443d1833d023a14d41b992a5072603a415885690b1e14b4922928b1c06001436c816e8a5b140400387150eb61ce41f185231d6a1c9c8c787330b6d0e4e02d8007025a034428e8121010a222447c804305e60e4c26b85b30bbe14b22d9c07f02c915ce02d8085110e48b42918007250a040c36c8eb50e4e463a29ac007025a147403d815106de4f4429a82f3065a39449428e810e2220d473d45358e2a1d6c39c82a307c6087c243822101d215a42ca8e6f248a3944134828b004e4624296451d8442038c3c480e087c7006c95a42a38e721d6c37d86fd05450d1e3ad82a281a3022c003807b01a20c0403880730e721d6c02d8131010a221494489910f460cf408e8e3b134a0d1a180c7390eb6123424388790e721d6c93f808a81a3016c0988085110a4a244c8804300f60f8c068851d0db21cbc6fc830105622a6228ec6870d0219ec342918f0a3a48bc2d685511da914762d585b90aa2383a1f1c08b00e60874246848706ea046c03f83498aa2059a10ac72f0e6e39e2068c52313e650bc08e408f800e088407180e10ad20bcc1968aad1ca5010e1a48e8d025a01f4745807b0a963a1c01880430e7614743ab404387c601ec2a58e8700620d2403e8e8b091a121c10e80d1011e085470380731cd21cdc29a8e9506ea3794021811a8a6b006400d80070e2a120433d875b10961bfc0d887c70f161e3474c856905e60cb43878a891ca5085600c801b00620d24746800700fa3a2c02d807b0e2a120433d812f0b5a02148c788870db21cbc8ff928b1d2a15a43fc408f80f603441f1854b1d0e00c41a48e8d025a01f4745805b091a121c974808f0a6a02144428991251241d473482151c0e266c2d68e950a561e8c311836d101d085603e8e8b069214d4a1a8e950e5e085229ace8d043a048431f40d180f6152c743803106923a3403e8e8b1d361ccc28e80d11d2a37948c781210c29034603e8e8b00b6001c1a48e8d00f6152c74380310a3a034474d873307c61d6c29a918f0b5a1e8c1b78e068a6b0874090812f1c0e0dbc97340d19d361ccc10f821d1cd226a471e80d10c46195429781e5128a0fe43e189928a3b3a6c28e812f1c0e01cc0388e69135238f228ece9b0e66016c042918f110a16b49448e0700e216ca1f1c07b0a963a1c01883491d1a001c03e8e8b00b61c54343848d090219ec04581311bd2166c00d8019010a15cc2b88887110a3a548ff89910eb61ce49d0928b0dfe0cc438782c705623a647418e690f8e4aec74d43498aa201ea154c56911f504b609682a900fa3a2a154c00b011601140968e23008e394c0248e8700520044009800700f61c5402d89af1d060aec1f18e691d2a2b7c4e68e06825b002c0458047008a0124014807b00fa0d241548535057624d402d851d0e62080c0968087135e22149448a98825b3aec705812d21351cc6005808b008a00a4718886b1bfe1cbc398451d9d523824397851c935f049c101931911a524d67598e291cae38347508713025a0712394c887110a48b494492b10db21cbc9428e608a6b01ec1a482a90016022c0228221043a15448f5811f01b2036c29a47098b564bf229ac73f000e1c543c787910dea0a6415d8481274e087c10e853503e2079470e45358d02121c10e885d27a2203c32a909504b6091c5ea42a980f60d2439f800b0116004c00387150eb60aa49524349869201f4005808b0022004c003807b0e2a0f8c0058e71005239e456f872f1c0a14760968730869301f4005808b0022004c003807b0e2a15441a483e38eb61ce437f82a987c60aa21f2c73721550f8e3ad801100260a8e240867b05450d26146802900162b7c1a28e0d1c1e3f6c70a434580b20a340968085110a264494492631cce396c76442a98f16037c3c641bd8e260712093c713211d030e0ca818d167901f62a0807b80fa030c74781271d6e00c403d8e7506923b140de81430e6e016404282a9258622120dec0c300f639d402c807d1d1e049c75b803100fe001c0de8345010a3974443871f065a0a2c8ff82db07c60f94716858b1dc50d26061807b1cea016403e8e8f024e3adc018800704420d240058075037a0d1470880851cba221c442832d23fe26440749365086715a492443498a06030c03e821f04420d2472e8269008e009a1a4c07b00fe09c416b407b818601f474781271d6e08742198503055601ec02280471c5a39743898535038a14747528057069114d6090812d23d6384228ec0c300fa3a3c0938eb70866140c15580471cba1c4c0228e2d0062001c0428103110e0bcc8ff922d2516244c2c582770ad217d477183bd268d10ce093807f000e088476284331cba0cb402380e90b1e1562219c05b024e3adc1a280451c5a050c389805b0062001c10e8085038a221c4428ea523fe48b494489130b1609dc2fa8ee3077a1c6c3fa87c71dca26941a4ce47042250821a2c1271d6e1c4c01880070442)))) (q (q (ReplayFast.packedGroup 6 0x4adc1f2406d8a82373407f8005000e1ce491b83651b7616b46e7808f1b86019c19e811d11b20b0c6e0875b0a8e01b46e540ff9bae03fc2a08dcd011e370c0338005044208741668dc90aa2373c2d583e5249e0cf46df810380e2047a07fcdd70a8237340478dc300ce27346dd408f856e001203dc2451ae501b601d91ff245a4914021856905e6060a030c46105a5017e389807a801314ec1644005800a150c004402981ba1e2a002c009000a371429e85411b9e1edc6e940098012087c11080290a9a154c04780611d1e3b14768806d00be39d4135802711a2384409a85ad014a27e202fc06d00be2344708406d80da01a473a805f1c21023e005803d0115018603080a5000e0884047832d01c10186030808f812a022a030c0a500c20884071856901c20bcc047870700f649aa047c7b71d6901ee01d8a8880c3394c743803b011d00a600480051b8a37346e993b10e56001409c80bd1b8a368c00382210a8a163c6e5807b02a236ec030802901d20bcc1968dc10076010c46688d3251224dc95888ab0a5d00a600281390e0e001c2c78029008a011c06c8dbd1b821e442a480ab8b160f34841407b800e163c13a80e70052011402382f31b7a3704021906911a617f449b8dd90e36377441a807c801300142ab854b1b9637346e28551000e1c5403d8dc300121d6c39c80ab058e370401d80d1119a24c40218ed92489034639b806713221f12055c739000e1d6c00285570a96372c6e281390e2a087c2408487044208746e480d1015609a419680470e86009c27584dd14ce15b4120865d242d034609c871505a60cb4780407b800a155c2a88dcf1b8a01ec77b944c815737246e0803b0e26087c240848b07de37648e588d3126e244c2c585f5260e36f203dc2bb0aae00142a58dcb000e0ac46e087151b9201ec6ee883500fa24e443b8043024e0bcc6de861b1f6d01f601d8713248a244c2b485f5265901ee6e48ddb10263762021c03b0e264a12004cdcd1b9e375c7ed8dc2800b01ec004853f000e01ec096800901a2151c00280430e2a3acc03e808b0262006c00c8053010a221c44291ff132202ac0398e7124c63b243ad87390dfe1e8c1a3833d0f1610cc14a40ab8d02001433d86870d0a001c03d812d0012151c759807d1be2010c06881310116014c0428887245a09748f4888513220c04764834f28a501f600382210b1e09d40a880e902423834196805501fe395a004c005008601f476181bf00fa0014003807b001202ac1588e570e7e09ac021812d0e2a1d6c0818eb30a02165437f82a30f15040e1358ec3028e087c240848704421c4c07f805300ae009c72182bb09d63a8426e8205038a28a41058e288157010c002807d1d86051c004812d000e01ec1108e7100b202ac138832d07fe0b1c07480311d4215a40428887110a47fc4c8851125164aec2fa870f255102ae03e80051ce201640218ec3028e00240968e5701fe02ac75940ff805e021444391ff0442040c15492448157152c03d4009800a010c096800700f601fc2468487011604c400d8009062203fc15580750a7202ac1b98161254e4e84a17935d17022dbc6ef40ff825a010c002808b0262002418880530032006c003807b0e2a01fc6f8802b010a22144c880ff00e639c49318ec90eb61ce410a40ff826212342438e0d02c20c047648ccf06f23eca055c12d00860014045813100120c44029801b00f601fc2468487055601e403a853906e605847e68085110e0b1c0558de71bc6377c07f8dec8157122c243842b043a0d147378e3b1c0a13e42b880ab13e22d641a68b9a868b0e4c1a28e4106c238021c9ce9f1c120d862b88efa868b121c245843707fa03fc2158e0b0ae22e6a004c05300363b0c155807900ea0022188d27b0116014c0988005008601ec00385391be200ac0428885132206fc180807300e239c47218ecf1096200c76641bf8f5e3b22002c07b000a06fc2a58fcc837f01ec002802f006206fc2a58e54842b1e2c1a386fe837f001c03d812d000a00b4018805b00861c5410f8487044209a4196828b05620b1c07480e10b2a21b40908e271cde3a7c39b805f2542382c72080712312009c102820b242d034601780310442151c7e68e550b1e0d82002c05b025a01ec003822101a200140df85470b1e09d40a880e902420bcc1968085110a4a2454c81031c16266c75d41bf800a034402d8523008604b403d81bf056208542968085110a4a2454c83111332333c4cd8ed48623016c042888723fe001c110918f0e521cbc17980e90ad216549228eba842b0ac413580bd00b6087c110821d00e64ba49648027023e04842808085110a4a241a28311231e14ac397862304290d1602d8085110a4a2444391ff1daa36c475a81c70e5e4914389918f0a5e15742da92748623016c0908085110a4a2444391ff0442087c13580270a024ba429185ab15620854311864d0caa194429781a90db238c494581ff0b8a291210ac21f043a085477c89a51c960a640f742158e7e0a6440741bf817a016c27d848d090e08741ba8215068a03b456f811b00e20484042918f110e221444489912512232c733852f0b5616a46da8e791c96099c08e899303f218941a0833f080606fc0e1831110dd0d1610a85230a5a463c4cc8ccf068a39ca002c0d10086001c03d87150eb61ce41c9878b0f1a) (q (ReplayFast.packedGroup 6 0x6e40da8c9e9c931bd4376880e9c8f35ec30b8d729c8b1c6c3c649b9921e26e2721d3d510ae1b0c3a4880e86d3212c1b44e4184da09ac1ba4e3f89460e3c3bb89bb1c774c044164e318d862172717d0e920de0c0c7c34e2da6020c321b4c36908590d9e1b392ea9c571bb43c641df83be076c0134e29808a011c1f94e278d4e48ca712c00b0231387636387308b4702d42d14e1b8d5613d43be8db6951306cc5444891900222422a4c28d0a9138568fb862c9c2726fc50b4e1187da1c8c1f84dcf929214cc2bc866f0bfd162e2668dce87170ebc2c54385871634041c28381199536d60cf8db4851f0a4414793389c1f01c40f24da59b4a0c12706c73f243136960c08da49c171adc90089690b7e19bc3164dcb875e372a704c699031a1822703c79b0cc13816407863e9c07131c8c94e018d4e16626efcddf060937fe14682d29bfb131c8c34dfb818a337a6fcc6c7237937de39c94429beb0b9c1ca83329bbf09c46ef4df383ae4cea6f8c48907b60cca6dbd36b01d61b1c3a08db69bdf004c01281a89bdb12b43f58785108537a61d7842a9bcf11444cc4de58ba615ea6f1c23d00e2464a6f0c4890661377e0c083ec9bbb17cc3444ddb80d607aa6ecc443184d375e1d091889bab0e842794dd3898e46226e7c1df24ed36ee2698dba9b9b13448d64dcb83c610ba6e4d407187d266636384d51331371636380eb26d608f48c987970ff606cc07691a29b8712644174dc1901a21726dfc3af099a123c36389f29b7b068c1f94dbb8f421e7c43c4db98ff64cfa6dbd1bd036136d614083f29b67134c3d083750e9218fa6d8c7d5155936be14680ed06a136b60cf83ec9b571e5c6d4c7fb0c7d369e108823c9b4b09c41f94da384de227a667c67726252dbe175848e8a2707442894b018eee0b841834adf87562452558c21f076246b2207c35108e6103a47dc11311f52ab6142819f07e52a7e433936a9537435c82983fd22612a66320865e8c2f4d6430f86169527243c4e54a8981da486a536d193015e1cc2495c94d125527de363919c93e7464c05a873093e31fbc1f849cd8fde0fca4dbc0c7129618524d7c44b0882306a30bc69b0ef6185a4d4c4b90976318a4d2c75b0665266e2b18730933326f40398f7e932f1b8c9c6417782ee0fca4bfc48f05d61e8a4bcc44118f525b6244847f091a0a5a4a1cc3f03862f7a49ac48908fe0fba47dc111004d23e611e91bf03d5237e60d8d67036e31ea468c3b30fa522ae3bb8cd0913f0ec40134879895a46b48e983b30dfd186e405861a90db15842b182f090d73de42ac4297a3a60a5c2474803897612dc63d438b870a0e2c65747c589721f123fcc27b05ad1f1625b8cf48f870ecc24747578dce1b8c4074743891e474c17586fe8dbf12b436f4731847a464c03881188e5301242904727803a07aa382c0b505e11c069b5804101d51b7e19983d787ae123a36dc7970c7f1b1c26a885c8c4b1e8437f461b900e1bfa30bc0c90c2b17249a945b785d61d9a2dac5cf0f7916ce07691928b1f1e7c3b3458b899a123a2c4c775273115ce14182dc8a931e5c1a9453f924223a229cc27b05b914d6252901a85530a8c154452d8d1a180a295c49b26a9147602c92a088d7131c0df44338d6246d2201c05b25610ffe26793b487cb127c4a143dd81264f9a1c9c10d27e50db62e2940a86c312b4859422b806e08aa019c03324150d3e01d9068820b05e4082434d904a25e213ac39504e90a4e3648292868f00ec922411d80ce04721a2c39d22ed0c4625593aa82671904099430180ca2692164c4c7215d0b0e24c91aa856f08744bf41278e3e049a055c3dd01550aae255939c809f013c4b642a98d8e03ac9b5919d0e82203a151c4c727fd09d626987a1053a477a12ec29925d507b635f81ec842b219c07541c5870e4a520dfc3a509e1060e265836c82eb074c266842a8283122423e827b066504e61ba8379015e419a09ac499142d04c603992dc825b1e2427a4127808e0cb4145412388ea247207fc46b1239035e35b85e5280218aa055c1750f95023e01d8713122501f6002800704420c9c44f406d9002264a02fc06d1ba6035c6eb805f0f56373a02fc0d71bae0014003813101560c9c190808f1b723704469922d126e377407f8dd900be20d437a807d0fde185c6e540ff80da374c40b8dc9025a506a055c0d71bae01b46e98005000e02ac8ff80ff0f22048c6ec8705102e37242a28dcb024e04e2091c6df000d03fe2c480fe815704d46de81231b9237740368dd3000a001c36a84e910ce20d46ec85450e0a372c01c80ab02730afc6e0412380da374c00388171bb2377436a88350f223edc10085db024504d60368dd3000e04b46e488171bb2186c7db8ddc825b24f40968004826301b46e98005000e1c0438e871f0e36372c6e08dd9007602ac6de8127127a205c6e4812d842e377410e84e90daa4b440a0853d02ae37344cd8dba824f00ec0558dbd23fe48b448991cb04ee17d436d8dc881af01b46e980070eb63bdc6ed812701ae3eec02fc005000e1c6c41a878d0f160bcc19085690b12370402f8dca81af049c0368dd31dee376c003881101ae3762093cef70d02121c42c40ff9b9615a42c78611006a36e2047c06d1ba6001400382f3064e0c846dc8dc10066265a036c06d000e03fc39c875b0a8237340478dc300ce) (ReplayFast.packedGroup 6 0x48be348868f17711836309860c8e8712b43a15227848e298a90bc0a502c9485613582d298ff096c63f4f17895a3c5a909c24704b609545ea47298e3a1ca2905c4cf100e3b3a8f8c19f00a10f7e30d885c87af0f7c1eb4229875e08a28f5c757120547a612c8b98a3b71b2412d925504aa2d028eac07100e637a28e3c25904b64fea44fd1d3113e123a8e0c6ef0dc61fba44dc27b1135102e25b840a9c23371c48a49f19c2227c28d9c441167d46ae3588994a353110c5cc4727802a1c9a8d1c4a326b5466e37d86f1101d45de8fd8432a2eb1ae40e18232a2631bec37487f49c37135470d510b81424fc20dfc4c9095206fa726ce4d125d435e22b84f2a1ab314c1208bf0a1670eb4732c7dd1cc942c61d68efa91bf1e547699120836b06d446f50ad8f464962855c71523cd424e26490689f9b1e844074fbd8e461fc2769cfbd1da635127dec7dd1f993bbe22a845b0775045677081150dfd3ac603881e692870f2c24741b5836a250a743c7b12219108e20e84628797108c1e547999d623bbc697436b9d0e1e647258e25214a495426a86c7047a072c8ce80eb1f0610549b5836b2306419c13e8da720353c163f38f05027a3cd2743c799214a495426a86c726d603ac7568e869c97095c57a4e2584ae2be23ccd2d506d500360068e2487c700340058116864b46f419243c18fba4e2208ac3e3004204521b5c12106d642947de8f8301d64954363919d082a13549ff936b0e823a4410e8e4b0782203c37387cf091e12bc45b8da70f31419e47d80408f33406c3cc809d008e46a280dc0a705a53ef675683a89c37087470d436b87820dac9698dfb88c20c422d1c6c327a90dae26483c1095608749b580eb0d8e0c447c1823d06d63a442479069079705e471f436b86d6168a1e0c3cb0782429410e936b01d61b1c26a8f83233a08f40e58e911f7a406c8338dfb04ae3622833c2571995406e85284d50d8e08f40e5919d01d63e0c20a8ead1fb6095c57c8af511f53f6e22f8281013a0b4a6fdc777094642940758f8301da1e5c7258257018a353c6fd8d009f7b12cc9714e3f8f9e0eea1e5c3c109924ef41e58cbb1a8a424c1c78777094603ac3638f83018a1e5c8ce80ed08c23494279839b19da37ee17084bd27810f2e26483c10796337c6fd838f0486328c9b580eb0d8e3e0c3fd8797233a08f40768d6b0366270468f8ead1ded27061d6849d05c212f41ab8e5911de23c433388b311ca24241168305079210321e5c3c108c20f2c855936b0d8e467466082a90f8e1f7421e913a87970f0423084f307360f2c84782e10fba031471f4413885e06cc11943cb87821ddc23084f3073613249de936b01d61d04363849f02421a7c06287310f4648dc536800d0dca3e541458f7d07960f249bd8ef8878349549698fdb20361ddc1c784c920d2419c20983c11d5a3ef2209c0eb0f2e0b843bb838f094627021b5c413083a123c1b5921a8b47104c20e848f0b46486a40ec49d0d3220726eac4611ba942ae1218c529d47073475150a584ae090c643509b91064a52849c24318e1423e1218c62a107173c7ee506988b64e3a833c25118213ef63ee8fbca0c326fc4be501b84a22fc27edc25118850f061288c0286ef0ddc1e0822c9f9b1f6c69f4fbda24239f488e4e8189360be41e583bf1d0120b63bb882c9ddf135c7774fbb89260f4a7d9c271079d3de6676843919e93c0624c88309dff3e9c77c499b8cfe266a77dc2e109362262416c7dd10593be624f88329def11842794ef3a31620b41e3c8e511320f1c18348ab915636543bc8cde91571dd4455412d896204b2777ceb108963042776c4b1091d05d614c845902e93bae25888669dcb1a9c28b85a09dc70cc43ad871f0f153b8600f801902293b7e400881a9dbb1dfc3c2861a9b6f135410e91d31b6e211a76dc01d002e046276cc86125a93b5621d840c9b6f1dfc6db4ed38fbe367a434c4bd10d13b463e885ef077522de76888b71a5d3b46223843d1a9d3b3e1db842c9d9b0eb41e84ecb872a0a6426591de8be317c43e94ec98772123a763c01d001e038a762c7e10d2e063c86e4ec388760f3a75fc3a11d7b130c9994ebb893e162275cc26904d60b5274ac47307563a52733c1951ccd3ade13e80df066900f601e80e29d6b131c8ea4eb389524cca453d3b3114d3ac62238449184d3ab607583651f05386e8e98e1a9b83133c6e04ea9898611542764ea7832a1f7c1e943598faa0d62752c79b0b7d22de2208d2487830f241e08fbd06090dde24d88b686d30a640c1837709120da2751c3b504b93a861b283a89d3f123c748c36b0b4522de45888b7122a239c7484e9ba1da39f48744e95885a0a341a94e9188e60efc1824e8b81d64dac743d18300813a0e0c2819110e93a0648f89cb105939f638d9214936f26dc4e34e79876a123a1acc27107a10d561ac846f06a939de38c83349ceb06549e34e738d3e06549374e718dc61fc2737c64f1b0139a60e583ba916b22d448083ce9ccf47b41e94e658d3e4372730c01f0022038a72fc45d0621397624a83068c4b1e7c312430b892a0c2a72dc3f100960fba2f5c5eb0d11395e010801301c136b61408dac9cab12bc3f686a91091393e7c184d11c9e13c2728c6a70b421a0c3104e4f86ca03aa6ecce4f135e3762727c9af1a9d3936331862c9c970e441c78cca836b))) (q (q (ReplayFast.packedGroup 6 0x894157835f04224d3a4f8c6f10df6273e40784f789aa4ffa112c2af030227c41af8af9044a110456c81d326a108960c089f126a20abc4f8822506be04840f889cf0de2140c27b86fb0a0206cc10781d303aa2b644078b2d10023abc8938f47224a016c0188083110e196c5918b1b030e179435b886f0c5a157c9dd4ae58d8e1a2251fc6a90c4127c65028e25055f27c450286fb0dd21bc40c08013004228fc59a84a50992090c1118a7f043a0a8c3638b2d237a08f48ce8da726462b64407879710022b948c3837d20ca2c343538b230fde1f6c1f982af1f552b9659a86e90df62b343f887dd087a44e254ec86106d527c64f88b35147f397c5668195153927c60c08829094a28fc5638b23032a2b3422e93611576129c59188290dd21bec3f789f1142e0fcc24189c704e213ac473837d074a2c045514ac78dee1ba428286fb0a02141c35386210fe24c541d2832702b639142d04a3f947e2a7632d8b22947f20a49968b0d094a1bec0c085f5032a2b3422e84a726c22aec2c48223138e239c9af8aa3074a461c24189f08bfb12648e244878fb62b1a18ec4870cf6141418e86a10d521a9c30785708bef450c2ba8fa08ae31bdc3748013004215c42fb8223153a03a43c98fa90bfa095450a877b149917f659a877b154517de2b8801300422a7459480e904aa3b047b74571961a0954516431d890e1a2c01280130a0206a418e90090bfa2bac2fb8a9d0da21a8c80b8571147e3f64533d35d14ce094c5084a3fa02e140c8078e37160e2b942d285a9122e25ac9b584d50ff608f40d986410c5a28fc57845718a024024009802101c63dbc2b8813f13e92c1e010889708d6131c3984a9d8ee22a74522825104a628142358af8953b096412d825513aa11ac51445fd863a009400981a9004217f454e8e35142a1f6c52686ab160e28b271ac25516521aac3ed8b3496532a8c0098021161a2c1e07480cf1edd2a7628090090dee1ba436886a50d46405c3c9901d0ade1f6c58945fd8a02402437b86e91472095459186d10d4a1a8c80b8793160e15bc80e431d8dee1ba4009802126f6088c71a85fd14722a7412a8b230d4a1a8c3c98b29160e03a418e4e358446004c28080211f3203a435186ab1c6a09549bb8a38a6f7004c280802115d617f49bd8223031a3e644ea80e304b21a8c522537b95d606349c68a2904b64dec522538d88d61dc49bdc6a526ef1f6c5264aeb9472094c128824115d627f42358a729d83033c50a4e35964606345224487a37a121c10e87710cae1404760821d004a004c0d48e350bfa29cc1208a38890f46f42408487043a4ddc9bd821709de19741af537b8a023b04240848b043a141c1f88e350c4211742fe8aeb048a29ca9bbd1bd090221142808ec10a0e4ddc71a86210bfa2ca4563c7dd158d4dde01280130cb606ba193c6f70dd2141428085990b360c9c3c6536582323e0a51fc253147d4d76122824114514cee35285050a0e4cea9adc6a525d14b3600d8013259a022a9aad355026e050c7c553559e7204f478351ef872e47ba9a3c00723792b96572825314654cee10e933a824b3ea40928fcea6871dd43bb8a96a6830eb4739531f898e4c7a99fc257048a276a99dc6c10d111dc694e877086d3133c1b453398d861a22568cb290fbe2b42996cb0d0eea2cd2991c6f10df6075470253218baa282a98ec4d123254c66351940ca41b1a7c9068e20a62f268c3dc5313874609ec19a53098a0a3b944fc930913f94c363ed91fca6131f6c35991fca60f1b4c36791bca5fb12942c452ed894e13c2582c5cb0ba22c12974c6bf23794b6e38392e926ed376e38380312516291c6ed52058dc648126edc055025e0212106c20d1bb541b63f6906c92af128c3bb8691106115b638692da8a3b255c366435f8ada0d7a0a3c737028e147201dc03b12254bae06e8162a5d3291c0944f778c463dda973ca0b0eea27d2736d2d31e0639b45a552e5a4aa476c5a58253175d4abe3839376a35f46bc957413b805604ec04252e3a38e42945b08245175d4256909909525bb09041298c86a5b70bf494252c983524ef40d752c58ef21ddc5dc52c38e721d1416b5239a47218821efc4cb07bd4afe36084c7047925fe25691ad12fd4aee0178084a5734eec31952af8e6e4aba95bc7d90f454ad68c58e20a5671a9c2d052ad8956210a8fec69f0d9a47f43b552ab89562194278506d875e114c8364dc3a522370a954c3a109520c6a953c4d10d8e3e0c11e81cb11f54a864d189888ecf1df43b347e98f061fa4424529fa06e1f849a04ccd892e33328bac4bf22e93a8e22c8ea29b6b117c6da458f85de163a235c4a908d517c61dc85f0891b1234002876909020cda09cce41027142e625690b8867701c419d49a180ce2682764c21f1d914a761238255142149fe93f80e8a53309545e9527f803a06a293bc6c924ed33362508ccca44f096c913527b802a002c07452778ada096c53347298b2a1ca293ac4af109149ce3ea8e5aa4d709a493545198ab2140428c86fea4df129c95c4ccd894a33321c5c21d071549ae13683329e0b1da40024f03848e1b249698255166d37c62568df08fcf12bca04884882933c143f3813f02923c0a931c6ab0b3137761d883b31bb9493e98b83f2a42b09a490a524985020142922c0db004d48d61d784cf085548ce37586f90f25) (ReplayFast.packedGroup 6 0x52412a8ad91451085e59a91bd000e085c553885f06bd085e59a85050a02166436a835e8013045c37b86e90f1a294c59a878f037a0d7c9ad93d10bba00220dec1170dee1ba410b81bd158e0bc44f7878d09562114594913093df0bc410b89f9158e06f49df89ef0d861d6432f42f1822e0bc4529c6f70dd23dbc3c742f18cf619dc56381bd042e13244f784ab06223f7c95682f107b244c24f7c21713f2040456384ed037a045c4f785db0cd645a24fccac7037a045c5838a530dee1afc4fc4b078dee1bc47ef87a2958f06f410b81170dee1ba428285011cae2b1c58382ab240e1e3a583c1bd022e085c563810109921bec4ed83110d8e4dac11e82a9055d2b1e37b86e90f1a395c26480250026141428092c91d5e040435f8ac7237a16845538006958f1bdc374878d1cae1a8c3688a77954e3e74111901094a71bdc374878d0d461b4451fcaa722d106f608b8217109e218c43089ef037a045c37b86e910c21e3410b884f10c627bc72b8f47020127be37b86e90f1a1ab45539346837b13b44318101253a045c10b84ed02421bdc37488610f1a218c08084c9004a004c28085db01460e9c8c48461051606bc0e3866b2256404489f81bd1ea519ae1238a530eee2a1210bc4c9022e1bdc37485050a0227bc51f884b10c621843c6866b09da29dc8de8481000e2a9c2cc85a102b605442758b07042e2b1a53bc6a7020229dc1238a8494ef04043b882470c9e294c53591ab14ed19ae08b86f70dd21e3408087971cae3b0455380030cd609644ef466b8d2637e44ab84a3138e27242c189a312b20e3c3dc86cd13ea204433580cf23452a9e9a18aa70ef22c4a51fca3f1d5e195c0804ec18a0a14049594eaf8df6276c12a82a91eb928fe2768a3f0d42196c3b84a3f93de1bdc4fcc6f1237a1e8c24088d493df196c35f81010d8e4a723fbc39b0f4514ee9b586c71ba62a6218fceef091d045e08b86f70de20c7c1cc87a2863f045c37b86f11d5e0c7a276c6f70de23aba18fc31f09da040437b86f10f46134c93b82e7004a1bec254848f1dde13aa276c6f70de21e8c240821d020249dc8f28770863f045c37b86f11fb21e8c3ec831d8cba299a0a4c25904b627ba08bc6f70de21e8c009802113f2038c2768a3f1d823efc4fc86f70dd214ec3c586f10f46008400980e309da28fc269801b0df61afc98392e90da21a8418f908902923d943fb8117047a083c18e916a863f3ab418f4fbf93f21bdc37887a3072a4b3229dc6f70de21e8c4fc80210026038c2768a3f1f7e14ec9ad4fbf8dee1bc43d189f90042004c07184ed147e3b0612c810089db0b9c26986f70dd2009437d84a9072e4b3419b848f0f163bbc2764a3f93f21bdc37489ef147e4b9c3c5800704b6094c99f810113aa1b049838dd2947f27bc51f86a504b6040251fc9ef166a4cfa4fcc6f70de21e8c51f89f91d8227bc12d933f02021a8c59a4ec189520e5c77881010d663eac505930d13b63b044fe4fab90c204b251fc6f70de21e8c12c81010d464ba4240853b072e3bc2283c5050a02141c307860d147d13b6255886109d93e6637b86e90a0a140472b859b0b3a3dbe355878c93b7091c4ed4f5d84b227527a3c2592612282a760c6a716693abe3d18e9f821e3e0a178c6f7004213c424783a505e138de2e585d513f1276e12c89da9c6b382c4c186cc9c4b25443664df984b2282a6e9d36b13e346744f84b35843a37e2596c7970b7d2c8e3668f5d13092be626a86c700421cc2566c4cf0d8e08f49b5841d09e5291622784ee940b132424744db8b8e157426d4101940a040457c4a0589ae2b345228e25140a2b6637b86f10d8e13547c1919d047a043c3d19322959b135c1af4abb8f36160a522c25314892a8e34c8a7f8fbe46e23e4c3bb1d3d0f4e05e82258b8e4d4a080c6f10dee29fc21b8dd315760404566849d044a1f24551846108aa291456c83ad097a0f4c47e8901120a271444891c9165a2cd443086c321591f2601280130f912a8e28085070faa1f743ef8b35147e2c8a53fca7f166a2184551836b1c692a8e53f8b3510c213ca53fc1010dd21bec41487f1159a1f7434f8dd31576127411286f7125e272443f822d14fe131c71b84eb09522a8c3c683830eee446271bce3707422a8a71bc0c51c6b0e9c5024a7f94fe090c50283a714fe090c502877102022b3424e82250d3e24bc4e4887f045a02f46e9801b004202849ba4dd382022b3424e82250dee1ba400986fb1ba621843f88b350fba472434f89c910fe08b471a8a7f048628141cf8e37111a2a8c145878d0eee446417d90c09c6f374c4308b351c6a1dc40808acd044a10dc22b8e65075a2b6271ac101159a12741128dd310c22cd434f91c9139221fc11687dd0dd21bec3f884c500363e0c363810f047a281412880c5027a291455182a3233a22341cb8a231fed374e71a84f308c21dc47c1810f1ba538d61cf8dd386d6281229ac2e1070614d2080c10116370e9c9cb410188b6129c37b8021140a2c6c1218a4514fe479410e84c71d6a2aec1be83a115460bc425080c505c20c44114848f166a2b641d588230eee12f40804b1b84a22812583ce030ee108961128a4503162c1c58d8acc96530e9c22d84f2963729143b8825315f22c361d38dd2960f2814112825114892bc62278fbe95d71e8c31f42af804a006c20e9368844b)) (q (ReplayFast.packedGroup 6 0x1c5c4814a4d898a0e6c8c44a3f8362216251cc0fd1f950026083800886bf202440286f682030b9c080839906e647441af833094671afc43184c910b121563618854945b217c257884494531afc35288590362216a50ac7dd088e370a037c02f00b201bc1b1473b8e761f3c37b49b58e6e3bf44da8128942300c402c9438941702bc022800883631d04423875b036127fe26a91be93fb1a8c2ee86d693f307340eb850681a31d0449889912512034437a907493eb08a440740a98eba02cc2b34009801202a21efc00907bd27c600492a68e8700243a147e780121f9a4f7c0091b4527a60049066913f002444f49df80123b720efc00903bd144e00485128c4b002431248fb801223ea4edc0091b7521e60048878852f002414b496d801225b230dc0090c3504e6004813893ab002497041e1801207820d0c0090341263600494088f1f0024993433b80120cea3b8c009258d1cbe00492a48dff002493246fb801226320d8c00903611bde00486fe804f002401346f1897223cc49484de82df04bc0b746e98c32082c7dc46d18bca19ae34b929e8c27184c3bb87751969184e69b8779197904ee38a878c806700cc523813a8bef016495d4599803643522bac009066e0ccc05792248ae31324718453b894a033c9be452d891211fc1f642af855e50dc1228c528a0f002406a924486bf002438f92e0864f003c98743018012482c312407b98fe01ec64742af848e096c624401b848e09545e640138fbe14b2004c01300120abc00d835e855f1974009410185ce0e641bc40358d8a045a009c0350026040201ac2af001200d453342afa60e002410e8a668027002412d825514510026004801309520c041d284c909d60c9c00d863f0d8e0abc11e432780260c041d284a9099213ac23083270ee11416252822c8a071b1c2434301864e040428183008583130c1604503864e040400d89da8a0313141cb91de804b12a48f24013864e040400980250601121e4309258860309547ae4035801203aa012c013064e04040128255142a28cc01a8013064e040494e869304aa28cc1808a15004a170c24389851292176c51687792715121e00983270202095451c8a330d660094227c5c324bd00d608086b30d26170c072803486031aa459a42c1889e42f201dc105091d006e004863f0d8e27c2009c01300360c9c0808af913b5004e00985510049004e1cd84c508c21ba400980a705ba461c14540218fba47f200dc46101420e9c01286e90026006c9b0828b1585006e01285db01420e9c00d801300422b6401d4217937e2b7c24740e5a0be255a01dc0e926e9009601d80e50146195401280090dee1ba400d8021074e1d642308165042e1e34a0684c915b219dc275885d023e4dc48cd42178076039405183a702ca006c01084ab23ca3ad408f40e59f32009201dc3270202009494e84c700121b1c59a863f047a1a9c54c403584aa2932012c6f70dd2140c00985010042085c3c780350ab200940e380a505820394180803b0f4a1ea4881403b80123e7c88382ff00750c0600491630a76457a012c6f70dd21e3c10b848710c2009201dc0090a0245040098021152e15d405280e51f3d00962808503006a1bdc374878f042e0024012801b0a0a1bec5538507000e453c8b1913f22be1c4c2b891650fde17d432d86130c9a183401d8b35109a24c40f3800325120c048284571902e44ac274853b8f5a4412243c0130a0200848b480e90bee121c7d040358dee1ba43c78217001200d428393bf0cee4962283c6f70dd21e3c51f40358026008428380e50aae1bdc374878f042e0c9c08080090a0614044308aa7229e458c89f8f9d1ea61cbc01a813713ea277c505918f0d662652283c013004203a42ab84ed874e059a10bc327042d121e1818a96864f002492d431d81ba166a0c7c6970bca063c94f42f18fb63e920a4c4a715e1045e087931c801300242e186f70de2045c35f93d102924c64178821d166a4adc98386a11ba637bc18e82510ba628b218ed2e713fa27540c6901c85e3170c9e8814905e24c1c97486a10cba37bc2e1931927a20c745428a7314d628440c6877520390c7653385c326324f4437480130df600841218241149a28b44ea8a390eea3f643ed80e9142a033c3f78fa485e319ec854831c82931bdc37487690f161a8c193800525d1045e004811702920bc410e86c7166a135411e8507107614ea178c1011c6e49dc3b881bd90c21d620a4c1010b86141428092631609045e17881010292219c427884b10a200242e186e90a06141437d8501037a085c7008f990fde0484276877103e219ac2e5800301460e9c8c4811722ae4b047ad4217960a04020dec101160a04042e185050a02421470081bd04aa4c8411e8259036627f44ea821713590bc6080814910ce213c42880090dee1ba43b4878d0f1606f459a84ed047a1a9c12a932104b206cc71089fd13aa085e4df919d054625a44f489ff100210ca0dec5c30952040471b8771074a0374275821902cd05260a481bd09da1d643b841bd842e0d7a0a4c101042e276a004c1bd00120c741af4117890e2b42004cb350d8e052400481170dee1bc40098021042e4adc350933b1ba61a8c36880e31bde29da10bc4d50d8e08f459a821d0a0a14ec30785070d4e374c2b84149801206f408b884f042e1b4c080835f04b6) (ReplayFast.packedGroup 6 0x12cc524864b03ca0bc41688e3323a6133450643ed9502284c26b83ed143e0794a038a0c943f2a04256832314190fb651789e51502284c52483ed096a12dc1298a0d14ba078c50f4a498dd6004401186fd0fe2069c32582f1152928be54084d71cae29224f2ca811426135c37986eb0dfa09bc1298257141a29244e8821d280e00d42318a1f14323e0c26a84b70e8604f40768a2f15522792540c653142719745094a358de61bf4816880f26d5286e1358269072a406a509ca81141a0c8c1298a35088e286c2568a1304ae137426c8f8313a203b40878a19145e2aa6170879b25e625f251ac2531502283412b89d113ce1fec51d865714692836129824514192a961be8330952b0b448014a8d848a095c4eb4a818de61bf4129824504ae29245408a07205a203c4f34a8b9e0a49aa543c79b0ea9080e228820287db1a7c24b826d04de09a425683ef07da1f540c0882f0bfa27241be887f1e260cc252ec253048a283452cc6c10479290634b87db070e17f251dc6970fb6370a4f3c6f90de61f6457549e584a6284a343c25b1591155612b89e68a9f3abc12d8a40887f12dc25c843f06862aa225dc3ad1d890c8e10e8322887f12ec25b8a5c868709ac13684d11edd0c8e26a91d285a30b447608a3485a306340c58ac48427084c1c8838d13b9084e4f5838f151d079621f8abd15a6111450f413d827a2a1c1c68aaa827b0e0c1c38a8e81170b84949406189920184255808b08b613aa045c0610022007c00c826d04de12ac247808b01d219ec002876910923d7434386eb0dfa1fd42ed851724c5018637586fd027a01842a782d103ca129c27283230fe2084c1a18af12042062c5894343960a0bc43bb8a3b0d4209441208a0715020b2436081550dad0c8e230854e83cb0b442a78061027a09b4137848f08b6086413486eb0dfa1fc41098019043a008c4f2845503ca2c1419182fd1c3e07cc71c43239c4607cc71e42d18a9e09b413782d108ba129c191848e85a3153c030813d0dd609ac008826d00321bf413782d1091e022c7ae87f1029a0dcca0a8b071d3239ec1a18e16842700440118213034d0b4627286eb0dfa1fc458391210f660b448b9454f80c204f43b48011003e15545528eb90eea153c54a4a3b84aa2cc22aac061027a1ddc2aa48338892062c80145559d721da4008801f0ef22c3c2a7c0a50a9e1554070859c8f271e4c18182ff20f91e4e7c082fd1f1d018609e8793147613cc25386eb0022008c37e826900c24af43f88833160e2c1452c8fe505fa3fe252cca5905fa07fc7924a5983fe3cfa419c2692242432c419902094771e4c27849e5804600440d382691d3238cc731883385fa2be23c9c13d04da09bc3c9848f0f2613ac10e80110032008c0308455257a0c8c0f2928315e10bc656f87dd15b104f600291d3027a3d94178879389ca4852178c061094e3bfc0118011034e13cc21b8491003211547be82f1151a1e4c5248b05143e1a7c41983ad137e271448289011cea28d432581eb14764afc5428a0c8f271be4375878d03161bac37e87f10022007c80c8ff31dfa3e5417d8f9885e31bac37e87f10046004437c8019003e27945678a8b1436090452c92bf14e607ac3c980e91582192c06782f115893df60118011034e1be43758269003e3e941208fa114b227945458a730f2603a456080cf1ef93e9613486eb0dfa1fc458290ca9f431bac37e87f104d2062c7f18fe11dfa3e549194f6f821e0dca77fc4f3086e129c24886eb0dfa1fc422a8eff1ede1be4375878d22f13bfe5648a411e322cc456a818b0d3e0eb477f4f6f84aa2c127b2c00523a6129c09e8f65014a3dba546caa515f22a3434f83ad0fba3bfa7ccc0e91ed53e5612082551e3229cc3ee8a809edf1bac00880230dfa09a400f80e113ca277423092bd13a21fc477e818b1eda3f8c17d8ff69ed3422c87482fb1f293d962ab8eb880c309ac1348060827b00148e984a70dd61bf43f88011003e048407086f90f1a04f47c59119018a2c1a09ec6f90dd61e3437e87f1027a0e3c5838fa49ebb004400c801f01c2022a7a3c26d04de12a49358f05091d3c6656487dd16613bf650387dd13c93bbe3c484b124d53b7626384ab23a53b5691393109d83065450d4eaf84aa094c57a4e61938e272c473892d061611bc26f4e5784a62bf271bc25313d538c63608019003e482411e84d1023138061288257144937e60908b2504ae298a6f7cabf1d762b6a6e9c24315021ddc5274dbb9d3e1e8c0754a398f3628e26d1c0a124292dde25b84b915512cd6008801f01c204b47304b29832a3da2592c245048627aa21fc43f087610e4512443f943610fc55f4b138eee2b3a583ca8b0fba2a92582ca1b0fba292257cca8b0316284a578c77714912b7e56787df16492b663ed8ac495a30eb476a4ac78b8e4272561c09d04fa0b4a553c8fb1f051cf639e93ac84070a6491f41fda58a2db43ba8b7683ef172c2e88c2a83eb07d478c904304063f420fac1f51e1607f47fd41f583ee07d47a04a9992b224324eac37913aa0dca54bc3791c8223ea00ac0150016038a155c4c70d82378c95f82c9043a12ac1558865255613bc18a803a950b070c21e8801097e468211dc015001608ea53bc8230d2e245a539c6c113f91d9e177876694d71344087823894cf0dfc94a423b8d82144c085823a94a7)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x49345708aab0f363e0c0a7815301da04841be86eb04d609a41d18a8f0f1a1ddc3308fa322aa3d6485f90d900ce17dc0198a81228a152c8b64b018eee2b7a56dcadb03522be608a8af18bbe4f4256dcadb1daa045437c86f30dfa4d3c74f84f703a61e8c7024adf8b961a442c14adb822a153c0d48a4f90be06bc5064a0781422832502c7770b052796348905f206d138e2568228822b138c071811513ca095c57e49e5822a038c27189e504b22cc24f2c39b0df21bcc3d1925a824b18e4344411589c6095c08a81251556281c2718019003e279450286d515c204647e04125872a0492503c11509c637e475680eb140b1be437987a28d0f134c34349dd888e1264161928108da3e9a092c11501c61bac37c878d09c6004400f80e1024a219c0d48a8f0eee031457085cf0daa3e72092c12512c706a44f241258dd61be43c68a8f0eee03147d441158032007c08a9365022a258c2738eac822b038c4b184a909ce138c1cd86eb0df21e34008801f01c21bcc37e81151ba604924b1ca0501c61be43758963000e0e843c64963843a258c3bb83a1149d258e12184e392c608344f584e313b90836071820c92c7038c10c896309ce27760718a070df21bac1d0878d13ba1ddc0038a0492c72b6c253896295b7038c50386f90dd60e843c689dd0eee1bac37e87f11dfa45e256cc4470bf92b562688eec93df09fc6fa48e18d562122212c28513dd107e212841f091d16be1b785ae816702cc2c088e0959f03b45964ac98d221f74948892e8c3b11243ee861d10592b160a280009583003c00581ea957b0e8c8fa4ab789522352152c21f0f1e1232080c4cb05ce0dcc15284b102021e3c10f8e78820312c426582e7091a49040804ab384a238da4ffc6c713fd14ee34e853a954706545514a95843a3732524c38314911cee137873a951b12bc83647e98d561fa238bc71725dd25b6242896c8153161c05445b78f0216da545c4bd1b890f1e24d83c686ef0c0c740428f89420dda133c267051d23e66f188f8950301647d74a7b88da3a52207c4bd081d29562698e428917122c6ee482d893620b2448c443112129262518b00947f09648524a29896236da50dc45f1b592866361924b0ece0d7a500c6c306be21624f0c6c313a312ac26489cd90c228fc243459790ce1c0a004d34d00123e0a1e2c85f145104f6258878920b100a61be813d05e200a210cc9eb041b06a44e84151941a153c7008343035227aa014c219027a0df40a88029041a165c4f082510486286475a8a54841b0c8c125415186fa1be4375826b04da11ec25484ad06820dcc0a1834302a23b54506832f0f16177405081668287050c4f28a0104b627aa0a1c24b269a079437986eb00461bf40d489eb15fa1fc40a18e010fba40b49ff8a1b15a62bb4407820d10023d8a0a8c269066a079437586fd01ba0d0c0a88ed503522bf456d8ae10fe21dd42e387dd22c90d06555825b03522ada10cc13d04d609a41be8a4914f627341c382f100522bf424884ad10461a7c0f28219066a02f406e8adb1bde1dd44df89c921be431443f833f068208b41e2891484330bc401486f90dd60cbc3c58219035e3b5210cc5dd14e6287c0b3821914190bc62588a8b05e1273652489cc94f7292453d89cd867a0e1c4e689ea8497092c59281a914c529ee5248a7b141a3b541be8a8124d600a43b4800505e12a061be8491096212b40d481e515fa47244e28a1f120210dc22c8ad3075a195c73a8ae694f70df4524833d0df21bcc375826b0dfa0874178802908f6124425681e50f4629ec0d486c115fa2b8411e87f110461e6c8e487dd13ce43844df833f0682287c48a841d075a2b4a53dc37d043a0bc40148a491dd50bc6136826f05e23bb252ec4c713ad2926254837d145f49ac3b48005140b09b41378a04827b0df4030813d06fa01845478a2f048a293a517c37d00c20d0c10940298df21bac1368269066200a493542f1945e0bc426a885f1da928d63898a10945f28bc1788a34941b283465f4a35946a135465f4a3589aa2832517c47b09aa0bc407186eb0dfa3b5435288451b46117c32c87f48a9f153c7578a2485e321841784a1f814a48524ebcf4700c10bc625580e309924d8a0d7c6f90de636ea071c05f05e2038c4f58a8d064612c425781af10be274612d8a00835f004400f80e11f0627ac01180eb1d423e4c1118e3704b63fe44e88a010cb206ba178c05f05e2275c50f82471401287e02f82f113ae44d4559424f88720eb47dd405f80be093c4f24a13872a0cc24f2ce4b024209849fc405f80be165c1cd80608b2f13141cb8f4680bf132443084ab23a619ec09082f11dc22cd49df84f109de165c3b482cb00bd27361c8838915551fde13784b709722b540ba8ab68d0f1afc42d460b8c1618e2071c011003e0df44e682131dde038a1f6cad3097a2aaa127c24f0df21bcc35f83ed090e1fdc34343ed87da37e24e6c26d04d20df4343821309620cc2343c26d04d212ac198806087db4f4417881211c621b549b58641146a3802178c21d1db9093e090885f1669092e1258a6313ae098453d424b8496093c12689ea84972bd41258a0083cb079455f42d1951e2aac9fc922707320d0a0f2c68703532a0450989e503ca192c375801100461bf413481a9139907961f689e51502284c26b86eb0022008c37e87f1034e) (q (ReplayFast.packedGroup 6 0x13f42fb8823093218243318b15156a2c7c51b84b9070e1adc22593d909bd1bae3cd902a8bef094c525457783aa19742bb825313a516ce1d7845307fd15de12b81d58dd617dc15581d50aee282432b85b313f5198e34f8699164d18be2a7896b0c5515de37985df0cc61a7c41185f70dd6195c95f81b309fe13ec58a8a330ca21fec58f862f0d6e15da379c5df0b66198e33186ea8bef15d43798a830cae19445388a750bee1adc53746f380be1bae0ea89ed0bbe1bac9e88afe8dd71bac32e8a268dd7195c574818d0d3213e427f89ad10f618020eac1d50dd619741288a268dd7198c51987fb0aea195c328865d0dd606cc9a78251141d1bae37986eb04a228da379c4ff09f625844b4862f04a228f2375c69f09f213fc3ed85fe8cc728cc3fd805f0aea13e427f84fb15064afc854865703661a2c59386510cba2cbc525862f031a25ac29986008b671a7c27c84ff135a1f6c44e45778a9e25aa155c8650956131c95f84ef0422194415541d58bb2170c2ba84f909fa15dc0ea85b3163a186c58145b3a4b61e5c2ec85c30aea13ec27e85b314d22c44164882301da1a7c2de89530a9e1adc58482a304a228aa2d9d25b0f2e170c2ba84f909f613f434e80c70af2251c4a59201138e16f407682c91506129499a41d58aee1afc57f8add15c6299426a88230cc6094435b823d144e075457745778d7e13e427d84fd0d4a217c02f8add15c6299426a80eb14521e5c548869d0ef215dc4a392010b6616f2008c3990021198e27c84ff09fa1a74063891b128e174c2bc41b789fe13f435c891712d606da312c91b1c25186e3ba920c8c1313e427f87db0d2e227409a45758ca2195c32e82410ae917de34b85f68c0b133c19145f789f213fc27e88230fb624fc4ba41b789fe13ec0db862a8aeb13fc27d84fd147a28dc35c857512d618a48d887fb144207b4519885f144e292c41181350d2e4c0a2bac69909fa13fc53b8a4b0d4a14cc27c85ff0faa1f7c5168a1c8aab1814331860884df0834137454f89fa13fc48b451989964f72289c441088610f46044507872a060a25ac6c103be08f21f6c4c909561aac1f6443f89a60e648ef4101a62e271a008c01102010a9600882a487db00444e643df802227421e2c01113c10d7e0088a008687004450c4009802200221a0c011141508ee008823a867700444fc432580220d7a0d8c01103610c8e00883c4860700445534301802215d2178c0110a0d0b46008830084df00441ef426d802227c2135c0110fcd09a6008851884c700444f4424b80220c9210cc01113bd077e00881de84270044289420d802218920f2c01111f50786008861a835300440f041a1802206820a8c0111319050e008878e822b004419d40e3802226aa030c0110dfd017e00886fa8053004437b40278022009a011c2231f0d007e433911c8033176c0b34011822a038c00882f100c2006432e8ed5022a0bc4030805f028627aa00cc05f022a0bc403089eb149e153a008c0e30022006408a826b04d22acc512901b27f22bd400f8ad31566289422f8abf075a2bf422f8abf086e39cc32c8ae68023038c08a826b04d2004400c8a631daa281c50681e505a6117c56984370bbe2afc0b283ad01da23043298aec8033045403084a9145d004608a8a5d01c62bf425280110032008c0d48029144a05445698443269e279c0f587fb0c961c9457340298d922bf441184a5022a0d0c555822f02421bac37e81f11b460284816845f04c610dc5698abf0fe2232446585df075a1f74916888902ce02f41068213122a0b8401442138d3e129445888fd137e08b41e88ef9032215b2106c11504d609a479e907d219e00bc02c8080835304542a781439b46117c22c814281c7004408a84d701c608340d4825b1daa153c59883431b46117c34f83411e3210dc2fe837f0051083607184d7041a05440f2c11504d609a40f2420d81c6135c1068af11da9083607184d7064612bc0a1c6c709aa04541a186f90de61bf450f87a308c6273c42e40e3841a135c10c4011822a050c03080110426007c071821980be258a071c0e30431084e0a18011022a0184135826902a2079650393571419054608a86c7269e46742a789e7083a287a00fcb2527f227ac5318af5205a3802008c11500c212d43758011003e054472081e5151e2b4c25f8a631d3e27ac07080e323ce084c0628afd0eee3e2a0f2c115096e10fc2aa415196ee0fb20a1c143022a12d44eb41438606045417882f3096a1bcc375801100461bf41378afd05a2050c7008a0d02a2289410c821d0d822aac11e84bd15a6279c3a187f1083a07940d387dd1065050e179830305a20454178826b04d2050c81684590496281c169414385e60c0c168811505e22bf425a86f30dd6004413680230dfa09bc56984bd097e2aac53187d9152e08749ff897f02862bb40f287f1101e20043ee911e85a3045457a854f27f20b446d184bd08b22b4a181c11505e2135c0d48ed50a9e096c3fb41af82a63e0a08ac115074e045437c86f30dd6006400f8adb15c206bc531830315fa0e8c1ce8a8f0f1a1e8c555811f0eee28e2181caf91daa06be56d8ae1022a1be4379826906463e0c0d78e9f02ae053c3d18aab0f3617dc57a85cb038e3e7c1d18a8f0606219c41e91628bef2b6c08a81af10be2bf4411934f0df21bcc74f87a30c7e) (ReplayFast.packedGroup 6 0x9141088b5e8c3f25f444193d28c0f15f45d685c184a62d222ddc4cd096a02bc857457d89fe218c279846109fe3bc42538b9310c613cc8318b7300be2f2492d8a330e82132435f8b490482062c5af87dd05924afc6f19243083a1d5c5608a2323ce0a2c9788793203115e673e90ec89ff2f1c27f854f84b62eb227fd3c9179213245e382551692461c5c987dd177a1acc2e591fc89fb187c1b644fb80be2eb227cc4b106450f7e3a0804112fe0ebc724421183ea2e14363919d174212dc1078bc9088219645208bc2841f1b1c8ce84d51bc63e0c10e805f0d4a0c8c42f8bad12664dac0fa87411c921d5c08c80b7049507d69a784d503ea2f2412d8bc70d4a0c8c42f86591452082c2578ead17862dcc5c98195071a3fe20fad34f04221b1c7c1934f092e46745d084b704da07d40d983df105e26fc4e28905120213e42fe837d041e13ec5c983ad07a210241388dfe89f73f6c6da8415026618fa27cc6c7233a11045d043df8fb62f0c32c825b178d07d63498699178e19645e141d58e824e8a0dbc747036d02ae0ea80ab048e22c40fa80ab048e096c0ea8a65099209644ec8255141e1a4c27f84fd123a19d448c88e713920f7c54184a523921dac50b8a5b0faa29c422e9361230e36f452b83a504e2292452843df83ea02ac123825b03aa2994264825913b20954507886109564ef47ef84f1059e296c52b83a514be12741d68a51097a0b8448f41f58156091c12d81d514ca09644ec8255141e208c0de8a8283ab02ac12a825b0d2613fc27e934f1f0603b40ea8a2714621acc0fa8a3d07be254c48b8823149621843fb41f5815609540ea8a310d66096c5138f8301da4d3c0d9854f0c5e218452541d58156096c34984f703aa2b8c57786b30af2260c3f341d589ee3e0c076934f01561a4c27f84fd03ea2c5c35983df12a6245c41181d5165d0f7e05585cb0b7507d69a781b301561a4c27f84fb0d6218ac31791f7130e1b340ea85cb163907561088310836f4844926815980ea486a055c1d5036e2ccc1ef8b2103ea2bdc25584c910c213bc0558a4308ba115c565815915ad02ae0ea83df16421a640558b2b09f213fc120818d163229f4300857912c107d60ea893f048a094c53e8a4303a62c6456b844103e9153e35b84ff09f613f49b580eb0ff61e5c37586328a7f1e3c8c943df83aa06dc59986a901562cac58c86b70a7e2bdc25583df10c21b1c9388a7d1596153c56b82cf0482290a2a7c4ff09f620040e191f9150914fe0ea8b19036e2ccc29f857d15ae07d60ea80ab165620040fa824514fa1b1c2a785c11245153e24b81d5038a095c55c854f232517060ea80ab16561adc27f84fb12d21bec319457d83aa094c52189f70d5d15e635b84ff09f613f490089690c5606cc90d862901da1fec36d85c08a7f0754223844108962b2c56b8a8d148507d60ea84d50d5d056e267880710b902ae0ea81b7166602ac0ad886115ee07d431f86ae89eb033c9af43d98bda23420fac1d5036e2ccc0ad886115ee091453e885111f5056e0ea80ab0d8621642648af726d61aba055c64103aa203456b8805101206dc59984f909fa25d45908699131a212c055832502b22b2c2578ded02a206c455088430d5612843b48b0b06d6033c501857d129e23ac9af893f15723f7c57b41598d3212741d687df087a065495186068157212c0ea8b210d3206dc59986e50eb602ac3fa92ad12c502ae0ea836b14061e7c55c8b190ec61d6c42981b7166613e427e84af0362210c27a867b1616123c2e380ab02b22a8425080cf0ef215e429f935e82b30f6c1ec81d5067237c40ac815b03ea086c521498d83aa1b0c0db8b33090e258a49fc1d5127d25d60ea81b716661b0c37f896395ee24fe9a786af848a29f22a7c10f140506de0ea81b715ee1abc26a854f165623ee9ff82531485153e0ea8b190a9e1abe0ea8a7d03aa06dc1228af685831e6c26093b6836f1a7c41181d511f62cac1608a43036e29f458c854f8d6e1bec31742c183aa23ec595893f15ae0b0435786b9233a29f2160c69f104613fc27e891b137e18bc0d9854f0d3e0754160892f159518be34f88230c5d24fe0ea880112c629f435c81c3127d258e0ea934f163206cc35b893f8d3e208c27f84fb09fa4ae247dc1d511f62c62303c4f909fe065430348fb8d8613240ea88fb148609041288a7d1406378c08b9407269e2ae456b81dd088612f434f81d5127e3f1c565493f9f06041c01380ed03aa13ec27e879b127e26fc90085bd0b86171c585809b05e2059c1be83a515522a8249fc4a50d3e075450b876b106225f459087d50ed22a840d283a5050a3c5a47dc4c90d3e208c0ea84ff09fa0a8c53e82430d76280c48d89bf125e4ea456548cb831611248dd48c990ce0daa0d8c84b0361002626a800891631acc537489d89aa20346e54833a6b20dfc84d45bb89f613f435985ba8fef19049b547e78b961b323c7c10b020e009a3a1c213269d0c3e085830e8dff1aa41ef46fd8d8e0fb237dc1b3269d153e3fd84ff09f6153a29dc7db0a751be695f86f78c8228ca379c6a3215118be27f84fb0c5d1bae4b785c08cc703743c493128a9f153c97c46098ed24c4a2fbc4d3064515de1c384990aeb171c37541d58aee177c0ea857527a2195c2fb8a830c1229c22fbc5770bbe1afc32b93d1022e194432e81d509fe))) (q (ReplayFast.packedGroup 6 0xb841c1875494af30843598c1f0aba1a3c7c180ed14a338942df4a4f87120e3c6534a4b88822fda323c4b7097233da321c6c50a62190c32386890c7e1d843d14a0394064ce2522c4c314890cfe71f833e94870e84520c4a91d7926964d287a2944b3b3c11f8a24947b00c496d4a39813e28de28d8558934b0bac4d24a3189523aa21bdc04106f528be23082da9457212c324456b90761dfc2b54a278fbe3272512c1d5066d288638a8e768cef19dc99e49d9a46e276250fc6c31b8114b629691c293b327643d1482f84f620ba50ec3370e3e1e2a50cc71b08f1284e3718fac8d0b1a145014a0fa5be28348af87ad22c528363d487b322c111e623c8334941709ec49a91c294131a443478c3281e303c407a8bd88e3f0cdc38f8330940f49043c04a039da2123a4c7d1e31df12206440898e940303f45d449fb8a3647c24fcc6c30efe1e144ed8325249527864f0936a885b0ebc228842c90ab0c9442a49eb909627aa4f8c1a9269d27b6355826a93d716dc19249e9841a0d0a4f3c2e715a92786320934e8187030c5a3818b1721277e2e585d117652766175833681130b9c04449d7a3662d024e9c44b23511b9e3598ac68b231b8c37386e5077616424e8cf511eaa1e947a949cf93b604e24dbc761135702dc2b34513936e144c4d549cd8082216a4e0ccf1087a338a4dbc5130896111c60349ab982a1124690498da5fe34c43ed8d2a8f0f2ed42e28bba8f031e1c3c0802892ef0b9c50949638fb6180a4a8c5ed0fa524ce13e83348127117c1ca827b01264fa2468c3b51dd922c62428de30ee1079636284d1232608f40ee81e48fff12fc11944bb8b962d6a06fc0df0d924b8c202d0c31cd909265a1824916b10cfe3b8848e85cb1acc2e289e485c70b5c19883350e2a10120c8c6690cd5061621d84ba81bf1b140c284d1056e4ffc8c9823d022207740d482590d924b9412a8b45072e12a41738a4d060209f459e8769066202f406f8b4306da252c4e391c927922d320c2d4070d8a22c415184a9263e131c1d08de3047a462427581b303ba10dc12c83a10952095459e8b3f16764f245a683ad1cca06140c88823097a12748e489bf138e241448a89a3081a102416f82e305ca0d2c19f87ff0602099c3b4874f0f7522c627b91da905f14b485a83f28ff31f5c43081128faf23440fa865d04ae094461246e18532116476745e790be04b21a6c187105e1b843eb85e70ffe0d323e6c951158d0b3e3cd92fa84c31f340bd85f283ab1e143bf802882971e6c56341139266052c0fa811304220e3c66d411383aa052c08981f504220e240128d1a83ab052c0fa83910ff1052e0a581f5131a052c0fa811303aa337416788b11b0e09844b18d1c84c303141308977131b090c6504977a79a350c51987fb24b61e5c95f902d036627046b442cf829608446d0426181da03c47c18ca083ab044c13089770952496c4318a33112e0b3c0ea4977829622c46c34261829636840fa8261049a3282130c14b022607d449f8da104c2361a4bac6e71e41258e36084c510c63ab46d384f2927f12a41d08eb48297052c499c65d02252466252869f0eea26dc2c448a3925a21be22081c48297044c0fa88d109ae21bc1088243193e36642e784a50d3e3e0c4fb80ed1ace29346a087dd125e0eb421e89c5138e437448088a304460f440a5827100fe009466d877721761d34230839b05b923ee3ee87db1a7923463fc88b184ae07d2441c51b0b3919d625c867490df07d43fc82111a36090c64f886f19b60b84062887592fa21ce98089ba90df12a426384a50d3e346c0fa86c71f06366453687310f36173c05a85830ed20e8419b47f983ea09646c246eb8dd61fe2429c6b31af11bd637786f515d5044e08981f504a23102089c1f504ae044a055c0ab1d05099e0558266905f02ac43a47f9815625da370c0ab0dc11bae05588728c2b02ac437454f81ea1e6c23241138a9e07d43758c250ff21854351811317de0e3c41741138226090c5ee411385ce12a4262821d05924afc089803b111918563758c2f0d3607d43ba80c71c42271c4a5861518691fe637581f50a9e309460087f90d460e24417d25b10c642a43cb85c31fba4b545f747f9980207d4617824317ba0b24076938708c91fde22a8ea908fa0972379c5d90de51e4e26284a905ce4e4444647478eea3792232c7750ba60e2481587bd08d211948cc46eb84a207d236dc5090bfd1abe3cd80f525e90f1e8c58823078e4a3233ac4b719e518be29c8de70ff1181e55888a903d515f611487268a9f07d41088251187d13fe3598c3489f7128c580421184b207d2107c7c313e907d62be821109f62d241078bc703ea153a27dc21104aa094c27d8bc683eb181c12a8b490afa3e0c10884ff0b822eb40fa83a88b83135410e84ab0a0621841548e91270a4daa108c57d0b822eb4108854f0b83181c2be862f175a096c108cbc704221702319c7dd15b118be5e4862f10c619745a48b730afa0b2407684ff06fa18cc5c9818b089239941cd846d0cea2e12319c57d098e41a2317cb73179215f427f8bc71f0618bc273863313ee2e848f28b8501da13fc1be84bd0ceb2aa45de4633978e09545a4462f8afa2f245b984a30eee13fc1be80eb0f2e2b7c5de4607874213fa2bec57d16be091c32e8bc68afb2d7c1208b4889ff181c2be8bad09fe) (q (ReplayFast.packedGroup 6 0x26bc54e88e9935e185c6188c37037e310c264869b0eea0e9425484eb086e3af48c48c1b18223aec3ee89c7232a252c11182248c2f26bc6188bf111d22d2c1b588610c2d23a647489af073e30c45f887792792310c34d80cf186e08944a589c712f923a65f88c0318621de434e84a1019e4d7c474892115bd2afe07685c71c0d29be2e386bb157d26be9728aef25ca309c601838715da30c44d78c43093215d461b49af984e42546018c370f36171c7c180ed09aa1b1c6f1934f043a125c25884b9070e26bc3de8a6f0ed230441d18447038a248c8cb835705be3bb40bc8300935f26744d39201125a052c0e286b71b9226ba576caed25c9185e61b861718852bb65768aef9d3e4252576cc0317e230c45768bdf184e12e41c682e11f0630dc076879b23322972576c22f21292a7654e8b4a87bf1354075936b043a37b44ed83db07bd29be601917b0e9a29ba575c39923a1060e1ce818295d3252c1128c2093df0e341c88b3891a312c43c289ee89970b9c26588d095cf308c0ca8c0895c730642208c209497292c5fc4ae195c22fe41c88b3a95c30e1c1c48b4095bf089461b40c7818e033c59c492b9256052a56ece9f17bd2b6e3288c24959330fc3ec8c0088f312b423c454990022b2221ac4cf10ba152421a4abba79627244ac87e69573011493f4a75a32e4bea52bc46b0075293e5279430941711446f449f989aa0874373c4b10dcd0d66199835910911b9e1d786e693e70e8c50549cf8d8e13544f944e38e620ba4271872680771b1c26a8de3269e3e0c10e84ab0a060c44748803a92ef48ac31f4361875e133c1b0478b875e1fb41fa819d834a06740ef878f24351b9e5b7836188a20d840a8880b054248fa27ec143054a0ed4044424d899e093223cc27b12ed09260dc88010c5900d612a847904921b9c01a8259168511e63c5825508f21b1412484d12326273c4ef84fd0c2e1b249728365155113f623c82550f16277c12489cf23b61b14268919306ca13f45a649df84b22d124e7c0df155526566108b410c2e30a227ec4fd26b10db6067836c86cb140c1b293c885df26dc17785668f1711e43628117049111e623c92128a0302940b34479848e095412486c90f16037c59b8bcd0a0211e23c5c24704aa0924364878b08f311e45f0478b848e09543c58bcd0ef217444ab80cf157227223c5c249132a091c12a824917b20e7c5f087751c42271c4a5836d017a0ab2280c61717b111e6255886111aa39b2156c88d09520b9c38f91ef08f21e2c156875b0a01265643083c485df0bbc1ba44878212043401343c589a61b0c9ea879f06be216440287a1096207544f742e38962134c1cc82e715620b8c33d8005091a1da406c9185109204e414387e504190b8e269839905ce27e4844918501b20a1c4e7425f8ba22652124ca57090e0b8c06f8249063e097c5fd8b4318662fa43578c2a84bf037c18f825f16fe29d41e28bb9094607f41c189df15762eca56cc7dd26612b5e3cd838309f50b8e2438a570dce501c98f80ed154e0b8c12a8bfb182e30ac6198be915a712f453e46e784aa091c5eb448794ae1b9c06f86c91cda0c7c243876384aa096459d448781be0954555876315510c7e26486c3047a077498f821d09562184188848710b23a44402831e8ec71a3c251877b1062270c4e3894b019e0db45a246e78dce295c5698aa705c609546028bfd0ec62f8c27ec77509f91b9e52b8aa70dcd26f695086cc8dcf295c5699407263e03b4171825503ee1b9c60e8c39137a2fca373c7750dce13d62518957138e239c27a46e797d61b9c97e4a5b8ba226f625e86b30aba1e6c52d46e78f361b9c4df42e3a63e1324361823d03ba1e3ca038de3137a12a41d289f1013209f41714ad395a62b5612a928695a7295c5538ad295971284067877915952b4e12a8a5709922b4c1238bd317c2174497e877513920e9c8c48bd1075a10f4732822315712b4e34784c90d92287c3cb824717c212942e887750b06298c1be8eb30b312b2e2e88ab911d24d7a126c4a9074a4cca124c249049a097c5eb4abf87060b84260855d0f364e7a55cc68f12b224849bc4ab584b22cf2559c24717a12aae12c8b38955309645a644fd819e13f2553c3a727912a8612c8b62878b1a2c1e2922e952f172c6454a198f36260c373d2010dcd1d963b28566941709ec0a193131432282a548c7750ef22fca547c7750ef231523b8c3a723110a260a181d5066e0cd41758771051200a2546c3b703a92a2e0638e188ecb1d9424741bf90c206fa52ec5c714b91d1e34d8746949f0e445274a0d8f6a2832465c49d1195277e2ea89de8dc3132c3704a83895a4cba25ac4cd0969141e17385068407132c1014a8189aa2a2a53ec38315510dde411837694ef12547304a7581be2db252bc25b14ad173661585cd1685295e52b86eb8b9617446b6450d8eea3c02285c50d0a161baa421c2e905d6159a404c6b30d6a32023b1d2fd18090f6e9b58805101203ac26a821d096227c451481d510860dec3548763046e2dbc1ed833894bb1e6c52e49f181b2034c4f84a71831a34aa537c3a3014a18ba52ec77914b929a60d4823c94cf12545334a658fba1f6c6074a5784b6295a419c4991065298e25183832055297e0a191c294af095452b47cd8d9a1e6c3e64a5d87061ef252bcbf918421e6c52b921294b7) (ReplayFast.packedGroup 6 0xdca1dac39905ce22dc55880938126297a064c3a301910ab61d182ac86c30c941ec42ad84f6117c2964231901a076422c83ff08620ed414f8143101a133c25883a308b228941ff829f076e0a22079c0cf199503261b083af05d642e2063c2ad019208c423286f9018e2d0c1218bd6818f017c43189030eea4b5406340f181e22ff40798bce88cb195c2328c2d00be30cc08984c91466218c3fd84a5142e1f6c4e2938910e210dc55184ef094e302a232c65708c905b635b816c88cb017c43181131056131c16492bf01da06cc089925b14661e5c3fd89630d361dd42328897018f1e4407380c71f51258e61e8c3911ab1adc563896f236920ae46a869512c5119692d8a330f2e1fec4158b4708ca2ffa415c7750fb620aa4b1c8d51206496c2648a330fb61dd43cb87fb105720ac4e28871251e46e49a4843709e613bc1be8491094e41940614903969a090c5f048d597b6090c5a348659546459c41c437b8d4a219436b42318462032415686f91fb2240c5f4805f24b6132451988630f2230cc402864b0eee30b43ed91790f2a1fbc25386e511aa0dea481c05f0f22240c1cf8a9110c63bc432584a70f2a269c3ca8a91187230f460985c70bbe1f7c8b2490380be258c548879124b628cc43180410c961b9448183a71de2129c4d3ca6522f1258e61c8bf317c229bc602455584461552362c0cf0d8908c606482ad1fb20324156823110b71f6492d8a3310c61d0415a880f074e2b32118c0c9055a08c46178be900be1324519886318661fec4be869f138a21c42ef90a912c61a84111885b1859258e02f8c3321521a843128c2c846308c443189a70bbe28cc3fd8863099220a43c890a90d42258c46a84a70f2a292c6078a9127dd292e414885a934f20a43c88a91134e27ce2e385df22d1269e0678bea8463017c92d8a3318822fcc5f08c390f2e1fec548869d019e1ae41128947240225a45638231236a265632b8c3c92c7258c5f68bff15224bf4252936692c728cc3fd88630992216e3ed8791271226b421b89c909de21fc253881d0f2a184c8bc46c5a6b21a6c26d46258bca258a303c5e50c4904d609a91fb236907961228bcc833b12e431940c9855a032436281e5183e216c3ec8bfb18561e6c25c83870d8208747c1934f09aa03b4085810709f230cc34f8633181612b40ce8c17088217f430387db0c9630b2303cc17088212b46178ac103d6200444f817b1476210c34486a11859067625c83870d3e18cc605849707160b7c1ab88ef11e6462c49489ad0ed6071461687d5086e067498d41e5855a03240f286070d8a2d0426a84f918522464610460783ca0ab406486c50d3a1f645fc8f8309aa03b427c8c2118521dd42528831137e48040a586b715b50b0e94a8923232e24145404285924a14cc55141e5855a032416186c509aa13e43a38af503ca0a14303864b0fad181e24c8589137e48042bb8f8301da1a6c9a7807109aa087431186b7158e1e5c31f87fb04ae2cec3038a1516790a1612b8b4683cb1dd434d84990b12271c4a58225017a272c49689c5120226fc2bb88230fb626543eb940704ae088c59d8b3f049e0b9c0f284b708822cf426f84ad050a2a924cac55d065518be4db863e86571adc9f042c3855a032436285df0cae0cac24c8589139624b44e3894b138a21c43ba869b1f06041c3ec84d509f24d3c03882c30aee08945ff80bd04461f6c8dc8ac9280e06a45fb8a4b013612dc2fe837d02cd0b0e24c8bfd070e12e40e282c3086e2b8c60681db095a27ca195c4d509f230e42e387d909aa13e4602879b070e3e0c24b80ed0bbe195c4ca917b0f7a1d343b483a3014a283c886862f10961e5419549958b8e15743cd8387133a269c8cb9201125a0d540a585bd038a1adc22091ae8d8b06244ca8bd50d8a307c3ba869b104638844df8c210aba1aec48d86571846179456d49958d8a29a424c8589138e252c3ba869b048a2f642bb82250a1a02f41cc85df0a0114361228bce81930ab42868a5d01922afc5f38995183d2afe42d80c9093216244e3894b0eea1a6c063822515e92976156850d0fb2032452e8c1f17ce2fe449087d917f23e0c55f8c2094bb0ab428680c914ba2fa43ec8bfb09723e0c6158ae981da29f252ec2ad0a1a032415687d914ba2f8c2bb8bea94bb0ab43ec84990b12271c4a587750d3629745fe80cf0449297624c8589138e239c3ba80cf27c5032652e80c9183e216e12b8b42819329740648c290e8f095c5a640c995d22f9c5a080c9071e1b047c184d510be1d1c42d865701ce30240d58ea11652308a574cae915d92bd612b8b4495d3217c7568ae895db0ea4574c9ef10be039c0638f9294bb29745788c3295bf11049e94a5d94ba2bc46144a878d6e15742e38a8694bb1f645788bf3180a0e3425c8c390f3629744ce8a9da32e26be7c180ed25f523a6474935e932b20a44ca450d953a26bc2868be7019e20a4548869b12fa2ba44e3450d935e20a4548869b0a1a271c4a58245179a033c1128bd8953b307c534c24517ad26be0c486c5055924861c3838317cd23a66528a668c6f216c42c82b50e8201044078637281d1d1e25783228d8b2bc4614831f848a2f8201dc31f0075185e3628a688a9f377c11642ad8c2e26bc61888e9169630dc4908c430a9e300c1cb855d149a30441568ebb017a271c4a587469243)))) (q (q (ReplayFast.packedGroup 6 0x34041da82090772321c22f86bb1a5e0ab60a5921d1d750a1e05083a31af627dc2968459190e340435d83b90982052c4a9895b129214cc4638225046602f40d98167043606042a886550cb614e46c28d8114fe34ba10cc0c701920864079413989620b9c19991d109a62ac414381390f421e7c4ed867b04d508661568d7b0b8e08646a784b107460f4c17384d31bea4744468827b017a34bc45b83ad0616360435488490fc6083421f93cf0562283a1e9cd7b0b8e157410c8d4f1a02082421b845f0c2a34ba1dcc0ed01fa3e0c64342ad8ed235ec2e3855d0432353c34e84b1074600141dc843708be34bc1d6842b0c2a34041738e9f09a6022413a8c8703aa1f441e982ad1b090f4e1d68a851182241c076894907a61be230ac3ad0f3610c46c284f7190e1aec07e85bf12a623fc1868e6e88632004218442b8f0a1dfc25887fb064a3614218842b1a0110c635b84bd0f364e0c6438f83269e03b40d985bf078b47cc20643b98ed20e8c00287850efe35ec2e3855d0432353c258843104120b9c74f84d3011209d41d581d510f20ee43e888b70c2a0ab636183c5249620ec1569023140518566438d4f1b0a20040e188c1209203b45aa81ee841335ec2e3855d041211a632a8d8488631da41d180050f0a1dfc25883251b0a0824215c08904ea1f3c0ea42098d6e3404104879b190e03f42df88c322e90c3624e8ea68617127440e87df1ccd086634e84b1099e27dc0088c871a0213046bd879b0d7603f4563895312b622cc46388f7046606cc10c8d01190e35ec07e84c10746028422c821b03020c2c05e822d08d212741ad8d2f051a282a185c33702ba122417488db08550866267821908b210c421782a115190b8e40e9167154503ce1718e9f190e0c2c6a78ccb0ef203cc34e8d7b044a251c4b4865b0c290c2e66587791af603cc34e84a1044a253c47584d301420e7414c941108b20b4c1388719061a0b4416f837485c7332c68082e107060c2c6a784bd05c6321c27b8f831b0a03b45438d7a85c7332c1718d008c2b360432a91b11b090c2e6658d0113ee321c171ca6f1af5032606380c905c60c2c3ba86151d3e162230ac775076a16261228ca28a8f29ac08781cb03a2050c37c452d81420e8c29643b590ce0eda185c30b09a63a7c17380a1074614b41da824518f6328c64b869d25fa271c4a58225017a088c8e190b318e114b622c829928223b2c3a982d086170914185420987463e0c9a789f71332042c08381cb04110c2e43383b718c60e1c651869b09320c2c3e2897924a10c2e4fb830a86b314b488e42e381920d64171452d89ba44da265c5c723b10d6674f886711561e44157838d073a4472171c0c911561e4417180c68617318c6518577192d0b8e4338ef5048a0d64171830b08be44dc4bc83b78d8e135474542e38f8a0ef445b82e3195e187c68f4359848a27dc1578615192d0c2e6a28cbb116e20cc67642e389260e1c94a89252316162466f90b11ad50326064830a84132b0c01340c9818e03240088e9f09a60ed41228209193e3a7c1718c71002212c417384d30d0a0f143618c7b055a02f42a3824f23da2072156c39909620eda104c4d304120ab46384209992e171c2ae84970d3a004463d839905ce12c41d684cb19361aa410488fd128e0d643b48225017a088c7d9833086b312c41ac44cb9002427c9a2824e876f4744246856b02121be2156cab1012508269008905076d024e1cc82e701250046269839905ce12c4008810d054a132c9208289054e1e8421f40c9818e0324104852d19da09141568c628a5b082424b84b1048a20ac27b852d18e120ae415852d055b1b1c7c1934f09aa378c08381cb0816050c156452d870e31ec64b84410f3614b2415cd3918e222dc6a08f83038a1adc076892a84131f1424b869d077a22dc1048d1119ea171c1228c630d8e13dc7c1934f09aa378c68d80ed020e06cc0e5821302861adc40080971302241c485890911fe252443e8927049e2b1c26f8d170f5206848ec827d0a120142104c2450411151e3278c9a84130e8c050882b0d8e3e0c9a784d51332378c08381cb0426050c561827d02ce082416b854700a120ae24b84ef124a23fc63d8231849e1b9a064c0c713ee08c44158387048a31c422984cf019108c60638231105709146314231892e091464b84ef1252268c8bd874d0746028422c82db10560a84118482b892e13bc4928533193e1f0655186e78cb6326a127c195049d14b61d180a104f6117c44d90eb0e8a269223bc6bb01fa052a064c3a30dce032474e430b818e14b423b830b1d3e0aba185c69d019e0e343bc85c70aba15ec4a788eb061611bc18482711292267c4968779071a4f4c3e084370e9a028c1ce82dc8df302841ce815c8c77111c9e944778c761b1c27b8f83233a03b4083849708ee32bc66d8cc10d6e052c451895a88ef125c34e8f8301da135427b86c7043a1574067838d0ef208944a3894f12964804475935f0616346c23b86b7065624745638d170bc61e5c35486890c7e460c2b3463b855e185624b869d019e1de41128245129e318c475935e8a5b185474f852c8c2b031c29686c7233a33546888d5d0f8a033c3bc93e311ca249456f452d848a325a277c4470389119630a863a881706640cf8026849f1f7c12743b787320b9c26986b71002102c146843f159e) (q (ReplayFast.packedGroup 6 0x1d3428d86430ab10cee25093b884df12bc0768d01199636140f58ac10d6e05ec44f834d0e0a3a446b9875f0ac21aac8be417180a20a4401f8d7b1f0603b474f8d01199609bca038d731b0a1adc1a6403f9d3e34046bd879b19960b841c184a1269e06cc7c180ed184e34bc0c5803f1a9e12f421d83ad25f6396447788f10cce19c44128827116623fc4848171045a232c1e78409019602fc3888266807f34bc74f8d011af61e6c66583831f06041c07684d50d8e378c9a78c27280e077c6c284490d6e0cec6c0834d1ae6036c28f85db0b3a225c9b58769107a041c0ef80db199634040768d2f1b0a309c224833b1b021aa40ed818b09aa08741b48e911096123c20f8105007e0f640ab90e8807f257441a803f200a3ff44089002807f012c01f82d886d318fc44b842322650d362508779019e052c901935e86772a8c0e6896108da29d2153c38327290a4602892dd184d06e61d681b8834b3954713857f034906e640081b91122241c486889912e219c4316426f8d56135436384af043a0e2c436934f11461a240f181db0be639543f4877d112e00a431f8745085909762e08f8284630e9c75e42038bb616720ebc1f101921164426405180a23a7c118405180a2080c0eb8231133213543638051198232bc1c384b91056334424b84f71f064d3c6f18cdb19aa03b408381b303961e6c10982f1012e200412e8cbb0eda469212eccdb100210e44c08909124e0712118c0510413135c15741d780a2075c101c25317e1075e26b89f7055d069635587ed034a147c91c405184a601420afc0a30bb6057a028c24509ae032435581d71d3e325c5ef8051100631ec4bc93d312462494493896911fe4a3c1018343193e1adc40080a30cb6176c64d85e51dbe18a440f87d50a461d3493a85590b2a4f5a101ce9f18f608c46384051848a075c74f84d701922f7c0d0876700a1068635584530342080c93a41a1895e134c3f582a680a3075c74f8245193e135c0648bdf071a31c422380510c7611b40e68c9b06d2042408681a1073a097422c8fe90676008a0e6caa312ce0c32028c1d71d3e09146388c9f17be135c06486ab124a14cc5518c9b04120424086825d03420cec0e68027012e147c02885190b1e1684728867f0fc61c8c1374209848a230c0ebc4d701920e3424b81d71f0603b414887c5069a13dc104434d89ae03241a6934f1f06041c109809709aa1b1c6f181cb05e226643e281b301da0f4c3b693d31246249c8cb8969251e196c45a476d886e1b868c882810a9647c21e9c7c5071a135c45b93d31246465c48283d3059e346c67a92f719d90f4e6cc8d5d25ee34e21a6c7c51f0603b41c68209980630dc1048c1a85233e0c08380ed269e1b1c10e86ab071a501c4fb81df180630dc25c82cf11e624a426f8437113612bc1d782810716396c3c5886d084d075e12284d701920e3424b8bdf14f2318c25c82e103ae1b8463d87c1095e193c4bc8c97193621bc3cd8699124624948cb88b3059e0d4c2ed80ed01f603e414880a108be057c05e87cf07a608b43b6877308ea064c1a647c1848a125c1c68bdf18c60b840eb86e118f631c41d6843910de249447f830d0dcd1b8636184b903b220342d9864f18e2326c22384ef124624948cb88ff086a0eac18641d7848a318c17084b917be135c06486ab071a125c64f81d718f61b844bc880110de248c4928927232e239494780a30bb63b7c40f87d50e9a49d43b4845f0f9e397405e827102be36bc16c46e1848a075c631824518f6327c5ef84b918e210e49e989250a661f020ebc24517be135c06486e1095e0ebc2ed80a11436066419d81cd03ae057c0138221016a08a20ccc453095e0662463c4cf232e25a41a9828d246a36e491f46e1848a31c463184b90c76091464f8bdf124a14cc3e08c708a331e0c44b86e1073a1164106851891872b7474f838d18e2111c1b448b58f8a22d468d8d1119ea46dc68b48b5871a0b3c6cc8d5d08823b7c3ea8db491470ad40ad47a18f3626ba1ecc59d0b3e147c2b1802686870d0c3be878313d20c943f283d886871aac93a858f13da1fac3d083428ecf076412e474981fa1e6c8ba88c525f50a9e3f28749041a48fc3b382a702a1097622c825c86d30e7422c836921e106660cc821a909b028414c839d24160b6c1698719041a1d9c0f0851884bb097423e80a105320e749ef82db05a61c643a448478d721aec6cc47498d5606c43b381e084d702f437c4203912e080a0ccc4cf0d56068c0cc84531bd242f43a488070362225c2f9884704d621342b0917c9137111c60848978efa1e0c0f048338f0627b2415c4d70ad2094c06447cf892a23a2342c1b110b10f761ee82e9081519068d8925722e9120e241861589120ecc4ea454f9072065445a442b8c82086a1e9c923124a245445988e50756153a143c1070142102c10d42198a8e0ed2079c49908720f1c9f640c9819235cc06380f3191e086424b85471a160e1c25c84f71f064d3c4fb8d9101da06cc6c58d570f3611048d3421999a20e3424a8e9f1f0627dc68580ed1b161f146ab820985c21e6c1ab88f3125221ba079c0c9045e01ea049c45f0126066454140c9819235ec10c8d890eea1a6c06380f3050e08241738d4f074636243ba869b1c42271c4a58225017a088c8e18d2f116e42ca104cd890d361dd41438d4f1af6) (ReplayFast.packedGroup 6 0x2c0f741a19e8607fc7ff40c982ae3e0a056ce911285023e1d3803f019207c43cc80ad10ce023c1669137074622aa065c0712476040a047c3a3007e22ac06481f1015a023c4338799226d023e01f88ab019207c405682b3057e0b2c4338463218a45c486f8f5f07f21c0c396805903fe07e41b1901d20b6236432f86e923fe17d404791488123026c0488026815b0e8c01f879080c33b4c89d403f807e032c7d5803f019603743c49313007e032c28a80dd0f12068419a8723027a0bac0d486c709aa12c457580ad03e206fc0308df71d6e22c49a781db08c6266405282da837f50143fa89d90f8e18fa0a0c14f1f05032e0658141007e0f7c0df4141807e02b40f880cb037e27e426a86c7074609ec2588f83269e378c0e2931302820ccc1a0814310860fd441b89fe838b3e0c08386c7074609ec3bf8785106a20ec2b389ff11f21e3c1b0832501320754961863e837f06a40df803e83831d0401441a9815a06960f89094833319ec340868513c505c656087f2819700fc0df80cb015a3a7c96e40cb819605c46808d73015a00fc6a781f125ba0874697818b075a10ec2588f83269e13543638d7b020e15742e384311b0a27c41ed81dd03321aa42f481a10d1215ac79441999a0235ec3cd84631a5e06ac6c090010fbe0ad42c887f52005032e05681f1007e1e6406581711a0234bc6b98d7b190e1e6c36388a30316501c187934f1f060ee46c281b303b61adc3c78ac712aa22bc103807f099e12c41d1827d051237dc9f5417184a602b2065c241015b05c4056803f01ba1e240968861184e4c4c01f84b10f120374575812d10c234040cc8d4f097a35ec3cd85150faa22dc69780cb093a0eb464393830d7603f46c286c3034204f419a82df090a0bac13887231d9a229c19288fd0ce6217445e9197240216fc3d1823306ae0d6c3db8df7080e3b9a0ccc03f0f120374989803f09621e2406e8aeb025a218468089f7190e13046bd80fd0a2a06644238d85099e34bc0d0813d066a122417582710e4607840d28d81035201820d2c49d154606944b08437117a104a0d4c459054208fa0d0c3a3007d05c601f81bf019102b60d080ad02e206a401f878901ba4c4c065cf83269e072c3c786c7007e13546f184f709621e2406e8aeb0d56145410e87cb16de06eca0280cb02ae3ada0ddc7a312ed06a624b803f025a135c36385150faa12c43c480dd15d61aac6018c1b1bb20714492892711fe4a3c2ed90850b3e1c8428d85170d06158c2b08c3b1dbe093c61f8c1113d606a4324853113d906860568171007e12c406e878915d614543ea8497048a2f7c63d897918c621bc493928f1dbe195464f40ad834205c401f878901ba135c4fb80111806125c05681c526261e62056c03f13ee0044601838709721aac3c480dd0d8e228c28a84cd043a248c8cb85db210a167c39085170a36158c2b087f5015a077c0f083af05be10d20d0c03f034205c428a84d7007e004484a8199943e16cc3278198834305c401f878901ba00441228c9f18c606849898c708343125c27789250a662a8c2ed8c9b0a2e42120ccd405046e1e8a0b8c4d70191032e17883d8817f116c18840518bb6485a01fcaa701963a7c06580bf007e07c40648051190e06846a783431b0a06640768170833319040ec41718bb6442a065c051199600fc68080cb1a9e05c425e838309ee3e0c9a78d7b1b0a03b40d982cf0d6e200447891f7236a07620b8c051190e032c6a78ccb1a0200fc32a8d85097a0e0c3a48d7a819700fc02880cb13ee321a065c051017e00fc0f880c9014234042608ccb070616cc0cc88471af606cc07e9381059d02fe0b88e9f00a2321c0b88d2f199600fc2508af309a635ec0eb8d4f116e12fc1d6826b0f2e0a446c286c30c9e21746c087fb032a1f7c186830b11fa23fc06580bf120a26cc2068819038206ec3d6826e85230eb435d81c310022a14460890d0b7225c4318426b80a234bc0eb8d4f075a321c25f8171007e07c406488b71af61aec66584a104d60df405082911b0a193c6c0830d061623f405e82f724021be40b3891501da170c33985be85230eb446080ed0bb60592135c0511a5e075c6a783ad190e12fc0b8803f116e35ec35d8ccb09422bcc13580ed118236143278d81032a1f7c186830b11fa032c05f88bd046607040dd826f83e20484050839d08ca38447848f3d05f20fac78f426b80a234bc0eb8d4f075a05c401f88b704de36143278d8104d60c2a137cd2f1a9e0eb445b81cd03b3196c6c041d782e2075c01f41a5832a1f7c8b78aa282e30144665803f1a0205c41c18d2f09ee27dc7c1934f1af636146a780ed036622dc25e83ad059e20048f088f082e301446808c870982332c1c18d2f007e05c46a78d7b0e9211a20b8c0511a02321c2608ccb070600fc267817103b2193c4068d81032a1a643ef8d7b01fa0b3c477853308b210bc1d58efb0ce2180a0b8c0511a02321c2608ccb070600fc6c28d7b0f3603f497d88ef0a66196c5518d80807f0a4410e8051184e332c36384d51d3e3e0c9a78de31a0203b408381b31af60e0c170879b007e12bc0b88d4f097a4bec47788f1232e239429988af251e267413781a91bb20cec6b986ab01b606946c0818d0d32081c03f83690ed223843ea8603104219bc3d886690ea90da66808d7b0f3608743de87bb0b86))) (q (ReplayFast.packedGroup 6 0x1026170838310e6255a203c255185d0fd601d825b07ea091c642440181ba0cd21fac65524250fb61c3838318910fae2e58c8087bf00ec8e343db924603b453a43d98baa12ea1e9c2b30076091c62b4019814600621e3c0a126490ace01d82b316360f1a1e7c3a526290f1e123825916a10ace01d824704b631620ddc38d17c500ee0dd82b3269e096c01d83c719c60a8c67589f719c220040d98ce70d660edc2e5886119de1a44366898312d246d432d8ce8878f2c3427b8cff050e33c440086b1269e06cc67d86930b961b344c1896908660be632d8cfc8567096c01d81bb056609645bc42b385f20aca1e1d32925f90be626393bd05461fe422e89f7269e0c440d9825917122dec40083c30cb62e0a159c25916f906ee01d825b03760acc12a8bf485672c3412a8bf883771d8c01dc25b007606ec15982f9076e218449f8f8301da27dc1e383cf1a6e349c52d8cbc879f172c359869115ae1f3465a43c78c2632dc69d84f51a650be69a781b31f0603b44fb84f705f10b3e1c182ce856706ec159934f1f0606cc07689f709ee00ec12d82f907734d3c0e58f83020e084c04b83338d8e13546f182f10bb613b217ccd2d1a4234a435888010f36172c3498e3483770acc01d82f91f0603b40dd803506660ee44308a56866700d43488255181a0d6c60581f70f9906ee15982f90d8e00ec1f68333074a12a41dd8255181a304c1ad85cb261a303c75e81ba877703741d28f83020e135430b8099003106ee353934f0d8e13540b888f9057e15840dd86ef1ce10cce01d82f90d8e0fb412a8c0d18262b5c5f242bf8d8e135435382bf11f10be601d825b04aa3022159c03b04b60be41598259127e2e2a159c2f90076096c12c8b8b16ce09741598b9686431f441dd42f98076083a159cad7171d083e12a8ab4807700ec159820e836f06dc077863e8567117c1438f8313324d3c0838213012e3f6c0a086e084533e0c36384d50e0a3a448c1863e841f13541148dd70452096c107803a834749c40d184ad0641083e25682b3034613dc364820f05f20c8622f8321105d0be62568867041d0ace27b87d70d6212b417c825917322ea45d588010b96497c4c189690df610ca114c03b09ee135411493bd0ff213548c3934f03660df412e89f70cb61a4c3588259056620041e786cd0b962eec1e18bc0845300ec12d8a4f09ee1f5c35883c7095e0be41148e550ed21a4c12c8333175108a63eb82290d261ac412c8b6b17322ea425e88010b961b344c1919712d20b3c54491b4878f09641e38ba8845309645d5403b89aa096c01d877104510da63cd8e34845308a41b484ad269e06cc7c180ed0d9209541ad8c21184a083c3cd85cb10ce1a4c36689f9130630544008e0a878745dc4d6436989aa1dc41b4422989aa1dc41e9825506b64d3c0d98f83020e03b436384d5043a30845f38c250d2624841a6879b0b960f0c60f86cd095e0f644c182291c163a446d443d384aa13543b883431f0603b46108be7182a1acc49084bd0f36172c1e943d98d5612bc6f1821d158223e4436889e87a70b3c1df88f486d31b2401a866310ce0da215fc68307a500ee8ed86c709aa087401d80df057d0f4e35385170c4100ee01d825904aa2d3459c8ad716890ace5d28b6905662e721e7c983130a25a48c5843316e225f45e2420f89aa0874075936b00821d04175820e878f2ec41598b6a878730a41598be6877f25644a686650d990c863f68e55064236f2166c44105990ee612a8c1286ef172c34787cc86d303749b580eb0e8220143c09312861f02640b34287a806114c0e9830f050d0d8e2e286cc86c3176c085878f05e2220a1adc6b109fd0d0e228889c8667172c3cd89bd0f790be61d784530716074c2c5840124350bd676d921a859b200451d42cb8b961e6c4008e34858b1f5436d42bf89c64d3a159c79b09f50a9e263821d08221074272848f1d2218fa0e2c49b09820712150c79120f10a46822902f058e4152056c21d09aa03ac9b58f83015a4d3a147c2f505f23e1a0eec69f1046126c06781dd26b226fc4e4891510fe4dfa144c7dd103626c44d9896923163932137c4c1228d09ae4b6837483bb1dec0678e2d26b1008e0118fe8811f0e9c04741d9898229f20a9d2370dc6479a047c3a303ba07640478ccb04de03b4087810702ae054c0a7803f269e35ec1be8d891a021e6c3bb897d04d6271c25e89a31a9e1eec0ef874d0a3616742ac82c5042909be7c181dd87460e740ec837d190e34042608ccb007e3624697877705c2077424f88231de509ae6c48a7d1af5077647781dd1af507661d1826b1d3e076465d826b19da12e401f8d451f062ba469c426b83b208fe1228c7083b3111c1d1823f1d3e00fc0ec8cdf047e124c1be8d1f09724a5449191970f42366a11fc03f03b216220eec0fd059d07661d181d91d3e07641be81dd0872111411f8bf113ee330211fc4d9088a124c0e2826a83bb00fc0ee8caf0972488c31941dd892608fc25c929503ba249211fc61f04a608fc3e2426b9ef208fe4fb8c0283b30df41d1839d03b107161708777104607120eec77705c20f1a0ecc9a909260abc0ec8777048a07720e2c1c5077e0ddc15341dd9046318c170869f051e0ddc0e241d99352187a0e2c82322b20f0c0e241d78d2e181a0e2ce3b060d06fe1e38924835311f4930400b801e) (q (ReplayFast.packedGroup 6 0x6421fec777192106460c889e487d7091c5504297848e09645a9425f8caa06f41f581dd0266102c123825f0d62326445d8ca084bf1a3c2b4825f052e0ff464e440b848e31bc358825f18e506f60de801287fb147441c43eb82660e4c00981dd07d6091c1fe8c9d19321f74358835323fa31dc3ac83a70462118405085c326e2059c2168c5e87fb06541fe8ca1279619ac4e4866910fe25641d380a1103a113c9b943fd832a0b8c36880bd19220e9c00c43eb848e31cc6378c6d0d624c342e58c6a872737ec009436d917218ea009c1dd048e0f7c36482af0d26004c63f80cf0ef208944a48985077d004e12d81dd1012091c1f583df02660b94349839301da0ee44c18985240214cc1b68c590f36196c2df8c830cde0654009436d83ba091c12d8693238e0ee44c288b302660b941ce8019017a196c1b6408d873a3a8c046439383ba0e4c8e340ab815624e21c9c65b07250efe35987e68727096c1c9869303ba04cc36482af05ca31fc123843b077e20e21b1c6b306c50efe459898507710e4e12381dd04b61a4c1c983b990120fac366439383ba04cc172898511660db40afc0bd02bd0db640e843a85cb096c1238c668473091c11c42c594da3b9212ec1d31cd1077632d81dc83fb171459141dd83ba0b942c582c501ce1b2412c825b176a1e1c5d580cf04ba17843c881fd1f390b969a781b31f0603b427b89f703ba0b14349825904b607d41b686b1174e0e4c5d441dd858a1a4c74f89f709ee00ec172825b07720efc6b08cd71afe345425e825d05c207746ce43bf80760ee49a781b313ee1ac41df825d07fa1ac420583531ab5102e2e2802087fb1ac46cb8d651a3217141d684bd087a20041f6c6cd153210321dfcf8301da331c67e834d1aed0ee64fb8d6f1b1a354c12e83531b1d0b967c180ed1d3e00ec27b89f7058a1a4c12d83b9077e0fb412e83fd11760b9466943fd99ba35a41f8c0cf075a10f418543ed999233fc6bc86b306990efe4fb8d711aaa09741d68d93087a39ca1dcce9f007606549a78f83036603b44fb86b10bca19ac1dc8393077e09740e68d5e877f07346a443b9807606542f2866b13ee0ee412e81cd1ab10ee601d81cd1a8d0e4e2e2855d0d9a260c90089690b7e36ac21942c58d2604cc162825904b627dc27b81f507262e445d58b9f04ba0d4c5e24393858a096412d84f703ea27dc09983b906db09742f286b106da065433581cd09f50db6099836d0726417a1dcc1f5171607345cc43938b962e3a1b6cb9712fa2d9a072c5d501c90b161dc82c486a710f42a442cb856a1f22162ce9f007604cc12d8f83269e27dc27b80ed03660b1416586b110a50b2e1b683531aee0b2c6a5436d9a9a35e425e879b0b960efc47a82cf19910d4e0e68aa310e2261c3f38d48839b0eb421e81cc858b33c467e8cff13820eb40e641338d26145c09991db077a04cc113851705671b24577428184aa172c6104133850204cc1de829d9d3e00ea14bc5d119210a0628b82470d920abc1de829705660a741408ad707bd0a761de82970422091c28b8133053a114c32d843b0bca1b2415782b307da2b2c63f85db0d620b8425783df0f36172c3668983130a26244638533134611c43de891b0ed2156c47082c524c50a7609982470a2e0ef414b82b307da0a7410886c9055e0b844008acb18fe176c22f865b087617941ef84bd0d621e6c2e586cd1306465c4b483530c5a0a341fe81b3153644bc425912c853b096c63a42978d92145c1578133048e134c32d8655087608e4358836d18fe0f7c2e5925f130a462c4ab828108d212bc2ed84f50146117c1ce829d072613b4205821f07620fc43f2829686db17443bc925f130a25241b683de8877096c64143df84b63202005c00b24f64884074428184b6322211cc25b1909054611e843b047104ce28b83bd07be145c36491c713ee09b426993ff1b6a04cc4338a9f01d61f1c7e6413384da027422f82811b6a067c9a786c709a61f943f5820d0c7e460c0a8813305b114c627a84ec8a2f0ef429885168ac709545ec4531894e0ef42b185308b1709645b84531963614c22bfc4a3140914c612385670a620ef44ab89c510e2293415982110812196c28f82230c49159e12c8b4e8a63129c1de85310ac7479401d45319636117412383111541147e12c8b5c8a33172c6264517949a089a046c4f5011a04341789337004d0bb61de831110c211741138fdf1e05060e1ce845f075e0a647518df31fb6009c08482ed0305134602d932b0805054625786c709a237dc39d815089ff0a044fd44fb84b22e9225dc4d3156212b41cc80dd0976123404444bb895a0b9c1cc80dd09ea10bc19b871f0976009a27ac2ed0212158c06a80ba89db176c048816502ce043417844e38bb649a225dc10d0c2911a637186e5106511163ba8224847308e411e92f1199d10ee66780490ced00a63a88753005110e62e885cc886b1fec9c4415189a2087494b815107e10a7614e875105b510be1cc82e7095a505a209c079036d089e01d8413242503c6078822687eb129c52243cf848e09545ee4211885e0fd41e9803b048e084412a8bdd079e314472f8ca115ae3252217c247085d02360b28163011a0bc2218c38125f510be1fa83d300762c6c06f80bf154209645a78ad716b510b605e8408883f09545f0441396363c0a208cad717b1) (ReplayFast.packedGroup 6 0x12a426482e7091e0eac1988271066e1da47d58e9f00221a4c24e80d7053a1f7421e898e815b1324056401b811200841cf93c9026602240108e9f0022006c01ac2551565006e04480211d3e004400d8255006a172c1238562806b00840448e9f0022009406b8957139221fc1cf80a50bb6059c05e8035079e091c40e864d17b5022610780df00420acc254821d01121b1c264934f1bc60c54446420f802604cc107802109920acc10e86c7269e378c17684a901be22340448315927e0412176c25504b2004c01082b306ca2aa49e589c912b21a4c1df8b448567008436482b3111a118473642b380263c0a056c27501590a5e1cd845526e23af20ccc29905a102b61738397095247bc2468a06804302b4010801105650086056803b00420bb414b40ad80422184264819909560ef40568021062a07c49e483a71e050c5601093c9074e008443086c9064a0c541ec85e1023603c47e4431580263b6401040ad8a061bf49b580250e820c449e4934f1f0602b420e83cb01be48ac776831525590c9601088610d9204b40098e6c8043095401040358d2210e2010c325006a00ec1b1833f004a07dc1dd8c4106b6008461a433f84b20d8c01a803b064a2d3406f811309520d4c75f8b3e84bb4d3c0e586c71bc63e0c10e89cf001a123c19f86f504b900d61bb83630d2600d49e589c912b2091c1df856286ef035c1b1d0c3064b0d8c7c180ed00261a4c192837717c6255c4e48959077e2ff21bbc01306c63e0c0768325094a00ec1c0837717d61acc010c5cb00410dde0fb882312ae0b8456b837687030d8c7c180ed064a004c5558ad70026277a1afc35f23910c9601d801317e63014554849b05c20e0c0fb8c411872501c35985cb0f360c9460e4377937e21a461a940718310d8e009801b01ae091c2088ad486bf21a44df433387024e52192c3ad097a1d543398e5885f31e0c3be832483fb12fc0fe42b384aa00d214ec2472531035e123841e818317942ae80d7158e149c2928953116614cc44a8917045a180441288270182142a12fcae7031629c211cc25515cd07f61c1874883ef0a7412d81f7002207f4610823906a6306211cd34f1f06041c012821383b6084a0fec1fd03ed084e048833283fb1a443588aba83ef02ac0088693004a06f47c1934f1d3e03b40d98c0518721e6c2e583bf1306382c4008c1d014a076c19941dd93fe17ca055c011004a1bf474f82111f0603b436384d51bc61aac358825b18420a04349879b077e260c4c292010a6616fc551855b184627fc17884e2806b091c0554025848e00941d38034837b096c614403580221b2484a8e9f042500960088255006a06f40ee8e9f17ba1ac45eb93c9004a2f820eec1bd00220aca0dec011006a095405581bd17ae2f7434786b10ba207dc9e481dc83ef004490981bd802209540558011006a0954109835b27923e0c07681bd03ee310420382ad186907de9e480110d2600d412a835b03ee07f45918c3283fb004412a81f7006a0d6c34993c9037a4d3c0d98f8301da131c0fe84a909d610dc5208b23187230740a583ad097a20041e241fd806a09541ad81fd019e0d342048c38837b4f240088693006a09541ad81f70379084e0088f8301da09541088255006a084c1ad825b06ee3082112c25b1849084e12d8c1e83fb00d412a835b04be2fa45f581fd17e5084612d8bf883bb2c8c5f041bd84aa2c8c60240ab842200ec5e840258d260f0a008c247002602ac01280130156151c008825b0126319a008c0130156151c349825b002232248e489c912b20ee209ec0bd01f3170c0b3401184b6004c055854705ce0e6409e80110dd6202463a843d075a03ec32d8c8281cb168c3cf835e8157091c00990c300260e8c05583d30026039417281dd002612b412d880907be028c349865b1906179423483b9037a1e6c4c283c704f6117c29c855d122e1cfc4d285511dad02ae1238013218602ac07c8655047103ee92f8881061903e67c184f701da096c0de8cff1af228641b140ab80260e8c35880a30d26004c10984690d9a260c4c29201116625242998aa3093a028c349825b07be06f45308c59029603b407d80f902ba02f44c5822d044a00e438580ab1225084e35880a30d26004c7c1934f020e03b410980d902ce170c3668983130a48042998aa305f2196c12d81bd029635da17cc6b10d261b344c285331546096c17c44698b8617440b380dd152d113e1d18166887715ac42444398d622c8a0cec387033910ce24c9266885f0e8c050845f0a7104e61cc84d307262ac409c84870ed21e142418005235910b604f84fe88571a5c312440b8fba27721b1c68f06c5101e01a8406878f117c1e343eb892613ba1b2c3651f050f6621c80c683ef07dc063439381b210ba0ccc48103310da635a8846864308744f3425f9412031a113c3d319d908461de822683bb0ef4108417d82fa0c820dec0130d921a4c12d81bd00f6151c67c84f713ee3e0c9a78d711ada1bac6a380ed036620043588368837b004c05081918bb62af2072c5470075004e32d801301ca07741238c4e81cb091c0ee80130ace07740098133188e06540de8c550a320642009c1dd04be004c123851e8027091c1c9868d04be004c0ee813307b20a5c1f585d5071e15fc3cb80e50322118405386b10302044c215857087b32d8c5a9819507b2))))) (q (q (q (ReplayFast.packedGroup 6 0x4440d381230bc101be94d806e834f043c2ef909481870054765839504f612a428380c304fe09f4280810d25ca048c088c1110969048e14c86510f3e07844b28eb103510436053941081870054765839504f612a417391c30a0e0a6419a82d708421c6c38e80a505320b5422c82d725ca030c088809f0969030e97292d112ca0f8c0d386572536030c7f18f6d1fee401c557901480df030c810403d8cae40ca00ac5071d960e5414c8015095212b4194803d05ae0b4c22c806f021a050c3a9810f0f3e08340f085f10f2a195c84a406f80220bcc2838ecb002a12a4256832f06520e5414c803d05ae0b4c037845904a6031a037c0ad259e01140248459007a12044db82990ea60fe435f879f041a078403786a10bd501be12f898d0f2a048c7f390191e1e3f8c80f870b0e6a01ba01ec0af029a00f2140c253018100561ca8ecb0a0e0a641738015021a13f200ac0af002a3b1c967803d060209f4210871505ad09ee1738ee323a109761d1830e849336941164123835626343ca9006818300446c4865104ba30a40608241191103060088d871b12195c6c185e504ba30a42ef8afb0d821f646818699031a09ec7c184d5269e03b40d98d7d0d6e03046ba80ff1aa223e425e82490ab625ac4b98917121e11d444840ff820e104c10e88a303b6077c2f9809106c228dc344875d005103063cd86b70d3217942e3855d029621f409180ff018109ee0088d891b0e195c6c186a30da635d47c1934f26d603ac07681b31afa1fec3cb88d484bb004432e8d8884b71c54210425989a61ff2127c27b095a470c1ee8f7a83a3004412b8d4e834700448618a3f269e07447c1824f095a09ec090836b10ce068c41a8df525b1068e0d186c71f0612b413d845f0a2a36d41f78935259e1d0c19c80b71076122a12ac011211d093e27b8a3e848f0df47b482fd05fe3dd2094c0310252221c8ff89b50d6e28f430886950bca05ae2ae816b158d00660088097047600646658c871a02130401f8d891af608fe07e8a7c803300446808c870022361435c803f1b12023c6978d7b01fa0ab46b980dd003108ee74f8011007e0ed211ccd050fb2322a04bc011012e197401f81f7002200fc11282190b110896008823e842332341088c928433111c1c6882d0eee102c1118a7684230e3424a869d0b8e033c3bc855d0af6253c49688eb06d9078e03a80ee812f00440f18219012e07dc1228c9e812f086404b849303c6089481687d9042235a468e886f124a23fc127865b1b3908460f18097043208943ec902d0cea111c34f8633070e19641084225844a09146504225a392091462882250cb23262112c9cb125a09141f58c61138a2404127852d18f1086600881e3043208940fb8588844b086404b81e3044a40b43ec934f0366196411c83eb1a32073467b423992462494482853325ee2a8c6b242258432025c0f18659044a091462a8c9d039a14b463e4225848a319464e828507d5086604b81e30cba07dc8e489c510e22a8c00882450dcd07de74f83b4812f00440f180971a8a350c24b824518e640b43ec934f1f06349c3238cef1a7606cc0768801088221bc1c3879b11d9025e00880971a821a7c1228c6f205a1f64691867519d611041c385fd0cb223ea04bc01103c6025c65d8245043231c204bc1e303ee1f6404b86d5076d025e816823b0cb24d3c7c181cb0f1e025c1128cb9059a32ca112c143089d07de2ef81f70cb21a7c24c8823048a31b40ea85e5142e26fc4e288710bfe1424635832b0ab6157463486a30639084668a8d1d268233ca107c0a1157907de1228c4683c7004432e803e83ab075463687db18e507563ee8a26837b00446658e471b1106760088ccb1b1235cc4e18d0080c300443ca806082fb00441c241338022237a08bc01106d503ee00888c881bf1ae406bc82303ad02b6433803a815721ec21540898eee1dd4661403b80220dac5d74025802235ea00dd1811339004e3ea82be8023004c00d86c9015604cc008821d00762a5474f88a90766037c04480ab0266004400980250075004600d86c9015a004484a40ad8036471a055c013003602ac01d8e9f04b609645c540ab8026006c172402585ce12b426980248113219c54f8fcd01d5009610e87c3095a09ec13a81d51be900863e184ad04f609d43c08df48027095412d801b077a004c00886c9212a4d3c01080ab044a078c2898f8301da1b1c08b8211004a087460a828118421a4c1d686b30f3603ec6118e270ab62942009c25b00361b2497191db09ee1f5c358934f039606cc010801309623e0c26a86c713ee0ef48f483ad100210f404486a9145202b428a87cb06420972056d1e923b6004c25886c925c60a4c056811106421f2c0be843a815b1a4c12c8ba716fa174425e83ec811309640e68baa806b052c5be402184aa008401a869100361b248ed909503ee3a7c9a782250422078c0ce83bd0a26476c364909503ee08943488c150fba46543268238806b006c008803501be00843eb801b00221b2497189f704b60d4c8f440218042096c00d801104b22ec201ac01b0d92004c010803501122bbc009801b2796272c49683eb0421022601a801300361b2457780130042006c5f38bf915ae308201ac0130036476a010c1bd003700840448011004a3a7c00d84bb006a0084044802500360374056839f091a) (q (ReplayFast.packedGroup 6 0x34646028699031a218c3ec80d701fe344c539846b1a1a32c42e3855d0942033c3bc86ca81ff131c16486c12556055c1bd40d781ae1f6407f82530cae33f207fc0d70cba1f6432b8bfe81af11bc06b86510cba1f641298c0081af11bc32e80d70fb2094c5fe40d788de13649e8934f1f061b0426a86b70c4617d432e87d909061a8c07f88f90ab6035c1298c0481af126406b44d98cba1774241c253018d11be3ec848319f6501c67f86b708de1a2c35286a3018233e4411855d094a181a237c4830d82133411e81db280e17d43ec8cff19f6228c2f990af043a1a242678cf9136e03ac42f846f0181133e26690af0d8208f4a0387d90bba03fa241c48301821f64678865d17f2110c3ed93891002194467f448390be1a9436085df0dad11be3ba86971046179423789bf206111be35b855d1235112e16a803f05d910c632d8794885b090c1bb43af84860afa105c97d03c104968c68e2080830df41cd83a1074e0104215811709c213a427381250856095420f840909461ddc215821d269e06cc062869f04a225f420589bf138e272415189f704522414473887f02260f7c4cc848f13760c241168801075611bc1388181081a029c21e82d90cb6089c3a9924e824b01041d3839b0856046e43081168083017c020842d073631941d383a10236082c263899b24b6054c092420b875e131c95f8b891a1a1e4407385d30ef23e741288c050daa082c32c90691ed634640ca8cee885b0e6c02083a700be090c5c4411b80820e841cd805f196101061cd83a102360e9c431925b09921ff402087611052054c5b28cab123232a409282431889049635186bf099229b485485450b41046e43183a707420e6c1be8431024a046c3bb8829085a1a8c92d84c90ffa1afc3cb81530082001c7e7940f0bc6112c121908318b9112e3bb882317062e045a886970d7638847ee89bf0b4e246a092c829043a4afc36082c9098e29b43988edb001a02dc964844b0f2225d4351812488971ddc7d48223203910c61be8430885b1ddc414879101ce3ea4545842d16fd10c6350925b21521e5c2e18fdc885b090c62d44278dc638aa1fec7770eea32a21d7cb89018a32c202ac05500b63f121d4ca8f07fa312a199c777231a25f2181c3ad137e479448a82e1085507467f981ff1e7104fe2468791024217847c4813f026e3e720dec7db05a904fe783813f1ea506860d0820504023c320d8c3ad03163b0a0d1c40b01fa113a0cfc483034a0d8c223832f075e05f401f82ff09b2425410e84cd0246219c7c18e9f0e020854076840b0dda25fc53e843a82fb4b940be819d93ee4b8a0bec48309160744971803b87a6087436384d5269e13dc6f181cb033a05f418181b7013a36d4056803b0d561fb43f28835084e163c216851b005216042ac417d87a606741f681a3133205f41d48fda82fb0fb40d1829309ee0e6406283d310023e0c978802507da05f40cc80ad07521e6c25786ab1f2206c47c6419d87da4d3c0e581a3033a0c0c0cf83ed269e072c0d1819d060602740de419d87da0d4c0738293018a128426a821d033206740be8229097a12bc24783a907561de46f58332837b0fb427b839906a61a740d180e70526031425088011f0603b49a781b309aa08740de8199033a05f411484bd05c212bc24783ab08961e5c2188e5911e219b43388e148897135410e87c306a60a4c1f6863f13ea0ea4902877926a906f61a984f707324d3c0e581b303460c0c6da9249004a06f43ea87ed0a121adc2e483b91b9e25ac8da41d18882074421c41a5834a07c4241844b08920c7427e84fb007e219c9b5880b007e085410e80c1099e0ebc102934f1f063a7c4bf81db246e0a4c3c7877701323d7a27ec1f124a913ee22583ec89db00fc43344078b5a101a212c4ad091e227c21280d909d913d603c824506b50186433848b00c113be5068a0f0f5e1edc8b644ed88fa3782271c0110932494225ac6bf13f9004600889a8811f0044047403f802200fa063c011018d06d600881b489270044769448d802222aa245c011116d120e0088dd888eb0044401447180221f12234c0111acd113e0088bde887700445f8443980222e8a215c011170d107e0088cae88230044631440b8022300a204c0111a3d101e00885d687df00446ca43ed80222eba1f1c011176d0f7e0088cf487bb004469243d98022355a1e9c0111a9d0f3e0088d6a878b004464d43c3802230ea1dfc0111ac50ee60088d80876f004468b43b58022367a1d9c01119b50e660088d84872f00446d043858022323a1c0c01118f50dde0088c7086db0044643436b80222d821b1c011184d0d6e0088d8886a700446b9433f802232ea19cc0111a690cde0088b94865f00446084329802234fa192c0111a810c760088d2e862b00446a2430f802230fa180c01118350bfe0088c4285db00445ba42e58022330216ac01119bd0afe0088c528567004466a429d80223342149c01119950a160088cd884ff00446cd427d8022357213dc011177d096e0088b4a83c300445e541a98022346a0d3c0111a2106660088d008247004461b41118022325a086c0111a7101e60088ca280d701e4035855881871b542ac403d807a156200ac0151d960e540618a2104b60cd4163819881870e5414c80c32856030c2838ecb002a0e5413d84a9021a069c2f0827f04fa) (ReplayFast.packedGroup 6 0x54e25c82e1037e299a00fc04b02aa1ddc0098e9f02960e9401f821502a6007a0aac01302960a4c04b814f84a610ea00fc08f007e007a0a5c129002600fc0a581f7018d052e129814b002600fc10a8129007e284c74f92368297004c0a580bd02520d4c025869b0026136c012414ba626004c74f8199029e0d8c0a5879b0049053e27b80188297012c009831d093e0e8c19a827102520d4c0a583d3036224044e292fc8297012c009812906a63aec4df920100263e0ca03802501da08e41cc40f98bb61402025ce9f007e004c43380eb26d61d040fb819f0d8e1354025821d07fa43c407c926d0f4648dc21182eb0dbd03e6009803f03ee067c43383fd06b6102425c80eb0f2e0b5407c8a668097004c01f835b06fa0e8c16a849500960f3c43381f7033e3a7c161840881f32a74491404b807e27dc00983f480471a7c06784da8027131c01f821d0d8e3a7c9a78f830096004c4cc8429280e27dc451823108aa21743b883a70952265c39785af0fe21d8401180f9067e0ecc21d87dd031e11240c582850c1e400a07cc7770706000c87488132231008e0098f83098e1b1c9a78e9f133210a442e85af046212a40ed9407009603b401f827f072e0b541b086b7069a0fba009c03f004603e40d3801305aa04a605281908027008c07c81a7098e1dc402586c71bc64d3c10e84a5025212a490782a70776041421b8171091e0b7c0a5832507ba2004392938900260ca20a5d34f0366129441191c9137e271443488af0602062c103807f032104a6263877105ca0cfc1d691c90fba2714480843d119639cc21d81018cb60a1207ccf83020e084c9a740cd8d6e0a22011c4c70ee24d3c07c863f07961fec1d3804b1f0603b40d9803f043a052c080848d0f22008c3cd80cd222e4bbc38b84ef0e46055416b402380460aca080c21d098e3e0c9a781b3009603e431f87fb0ee20f2c0a584a510460e9c07684a90462123c16f812925fa26fc080827d10d20432080c79b020104a634f84a51046142c4df85068203208c090877525fa171c2ae89bf0202186c900874d0b7a029416b83191eb204a486c414b8ee203b401f827f07de0c543cd849d029e12a49078231091e031c1e782df097a0eb456889071216226443e866d0295053e01f83ef0f22053c16a40f9874e131c3b8804b1f0603b474f803f0f2e265c15a84210fe203e4066827f05aa0fbc0d3834d280e1adc1cb40cd807e123471089c711ce05ac19d80cd056505ae14e833907061f7488c40cd8aba171c34f81211c42298c26d89bf067e033490087dd055a16f486d86b7014a26d47ad40f98952131c10e803f1d3e265c210816b054e4d3c3638de3241e041424782df018e08c43b8804b01f209fc1e78397062a12f435b849d037103e625288230d8e131c74f84a9043a00fc4cb842102d60a9c9a78de3241e04145b787a31bee3e0c4db823111f21ab42fa848f05be1a2c51180c708d6212c1798771056a1fc43cb83a7009603b428389bf138a271c90089011296142c3ba8003014a0b5c28a831701f114563ba84a50202204428a90190316043228ac14b23b21adc1a7832526de11a2285c3d910d20ce2283d2fd125e0ce2080c1011c410a9e1d191d68097012c3a68e9f007e10242638771044e0a9c4fb8231081612a430e841e80973a7c020803f08123e0c083934f0d8e131c3b882270fba0a9c4fb88a303be1154205809905ba062c2248fbd0096400a153ce9f034e107c2638041095213ac21b83df007e10241d68e6503163ad420541a79d3e00fc153840907be25f40d389c5075a24043ee843d061a232c1db865b08150a9e2638771054e00fc13f8f8301da0f3c25e82cf11de239419d83ef0bb61e6c1c182f31d3e26649a786c7024208740478315075a3bec7358e9702a602941b08e9302ce371c0bd87730b26284474442a79f0603b458680230f36023c3bb84a3070619842e1897d138e239c052937326bd069e5868f8301da3a7c01183dd15a6089a011c1a7004609f20d3c4c7094a208c74f81a720c20b8443487710219008e0118e9f034d008e4be89c711ce1ddc17984a507064d7c05e83a7280e27dc0918f83269e425c566810d054e1f7422490ed248e008a144c801051113fe6148c090fc2308a27ec17b03cd136e3ba84db25f913ee122807885d319e492e40bb85d2034c05d85651439121635f848505ce0bac4e687fc835b17a42f781ac89b3218c38144998d4a28b21d2c3a505260e1c20f415582aa3e0a0b5cf83020e135430b89f102d5119e23984670de20d5a237c40b070610ea1fec35b070e10221fac35b04a60bfa1f2c25308150e961c1838d03310dee88e8e8722290b2602d808084731adc563422fa57e1bdc42d416b874a24ca0a7c7790706033c88b814f1f45055e06b886301fe035c35082c90d82192c36b81570fb22b3426c40ff81ae1f641bd846f14e611ac1fe80ff1a1e341c3628cac81ff05ac06b80ff08de29cc23587910fb20dec1fe865d018e4afc11789f30dee3422117c7d9045e08e4655818d0a7505ae3ec837b08de29cc06b846b07fa1974063862307ca05ac1fa8ce682d70dec3ec846f14e6035c23583fd0cba031c1f282c901da1adc2f286230d2e208c24c925b0f2e05aa26cd25b12f628ca24ccce507eb496c51983f512f511be43180d686f7035c07f865d0fb2))) (q (ReplayFast.packedGroup 6 0xba672f92e2831f0afc1bb8449031d092647288b30491057e208837f05c200fc03c8011022215dc53e8875070a03b40af416d8bca05b2161c289018d0ab643190928297052c19781950785052e0c5814a8553090464242898d461774854427b898e1b0410e86a310c6393c31b402185ce12b401042758f6e45c2131d2e5003e425212dc21d00ee11842728e03020a487a12ac5e5137e2714985832a842f01040cc801f042b091420841e1835206641f281a9077a07840cc8097048a13dc20841e1835220a407d842a835306a421581e10816430c20f83bd042a0a2402087dd1052082e23082068353078420581a90eb10786105801303c108560208215081606a486b421583c227dc205801304170944215420785e61ddc1c78e9a8353218420480412186118420f877712fa271c47381a9017e0e3c12a80c5061227dc1388999203506a626488610812430c20f897d138a24044df890500261dc42088227040e0f7c1448a85075a0c340d4864f076d081e430840909921dc4113804108c213ac23e90c3083e25f44e2887107fe06a4551865b076d078612084108363048420283ae833b218403c417d89920a9a069c3a302ce059406988da817f02fc9718e6d02fa37ec0f0417d817e05f421c8e6d25c60674252882308c2375427982ed00820b844be89bf10d2424c19b419d817e39b49718461017e4b8c26484a506d605f421c84bf1cda06c4275837d0082081c19b8dd7033a0bb2103c4c9094a208c21c84bf23920c0c90782ec836320a441184a9094e139c176833704161ddc1d6843d0fba27144e5891f120214ac74d417d817e39b49718457036202fc9718e6d06d605f421582ed08ae081c18881e0840f0e0c0cec97d137e465c160827a82fb02fc97192a91cd902fe03f80bf01d7067497240bf80fe4b9405f807f087213dc0fa8801269e072c0d98f8309aa1b1c1f684b702fa0874075863f26d6105443382071246249c482928f25ee103419b83ab095e123c7488edf1b6222c2103c3ed087212dc24b84df10de4f4c1be842b05da2b0c13640eb887213dc0fa8801269e072c7c184d50d8e0fb425b817d23061d5c10381e110ce187c07582ed0e82098c40787c7042a2ab419b4207887213dc0fa8801269e072c0d98f8309aa0fb425b821d040e248c4938905251e4bdc2068337075612bc24780b51dbe49cc3a1420789aa0fb421c84b7092e087443793d308560bb4190827510f238fa05fc07f0d8e13546d392e480ff01fc05f81e100fe293403f845b00fe129c10e82071b7e10e2103c07f094e131c2758f8301da10ac25e83a105da29f413d407f842e096c19b849d0316112415481e10d3e47243ee8e65137e27148ca847308da465c4578901251e4d3c7c1843907aa06cc076810f04e210ac9c48821040e1fec3a6807f08aa18fc16e879706fa0d5a154c21704b60cdc0c586c70dfa218437f83e3035609ec2f085c7202d085e10b81e106ca218428182b50551085e363919d08720a8c0fa84c702720cdc2538dfd008212f449f833d094a208c10e82ed04520b8410b897c8273200421e83c0817712b41d1839309a612ec17381391562121c1b980bb05360a82152c69f09b50a861528424853b4d3c0388f8285130f7c21e8226850f095c1a9426b848601e2123c1c3072d02e605c848e84731234150420d89a60834135423189120d9a0d8c33d008206c2087c10f067a08c402089f7052e045c0a4936b03c2096c19b87fb08920f02118c10f13ee4b9210ac69f1429084e266838b047a076c45841f78fb64e220efcff10f623fca0bfc8630165042604c874a81670e7c2798461098a0e7c278847d0fb206e4059834503be042435185dd13fa1af4174867d03d2166c0bf82f0821306e41cf84c501664bb455b92ab0fb2031c05285df0ca205940b381e90cae04243ca80e9001e011c3c881f703e607fc1098f1b1e2a0bf478842138316090462341df898a0e7c27881b9068a02cc23e8ab70fb202942ef865102ca059c0f481090092009c074817f0cfa27f2059c4c5073e4bb40d586a109e2120423f84f30d0e1afc85489fd03be26dc1b98379057202cc0ae41f7842602440fb4213848207520fbcfd503f23c3a0f3c1f91e19077e30781aa837f3ed483b416b82d60cfa0dcc455073e06c675e937109e5069e88787a72221067e116818b02a9063e1238e2e82e325442f881e682d71ddc18a415584820dda0a7c01f00f104c616b82dd083604c2037c795035601ba0a5c18d0651012e025801f25c9012e00f84f70fae27dc1e9804b063a0734079c65b0771012e01d801f9f06004c00f802501da03cc0098e9f003e06640a582930096501c56983d281e74d3c00f8013004a0e6435b810b036e03b474f819902960a4c1a68353020e03b40098e9f003e06643cd804b02960a4c3bb83a50cc225f453e85c3138e12f44d183d30f76077c3a68099146d007e025801f097203cc129814f1f062ba4091414f802608ea079c14b002600fc0fb814e803f3a7c0a5841f0096007c07982530c3e102c143844107bd03ce74f801f08e20a1c1f2401f8026052c0aa801f0876094c149401f8026007c74f804b1046128c3bb80f303320c741708e21137e21a4a0383d281e7094c025877702aa004c00f8e9f02960e941b1840b065e501c25c82e101e60c020aac4f7003d) (q (ReplayFast.packedGroup 6 0x16bc4d0905c80bb071c0268f1f0072078483b81bf0ca2197429b81e320e23ec46ed8569018e07e4812806b01dd013601c865100ba01a42a190730a9a41c402681c703c241dc72981bf0f62420483c86cf0da6029404f82b90ff241740328f73015e009c425907f0c4e40940bd86890b0e26da032d19f126203444c8806d20fd01360f082588073013401c907303c241dc0e3806520fe18f40f18fb480cb078483b81c7102206fc3d88f84809b00e483985431e3e071c7d8812f068900e60e3804d20e207842918559007201740f09077014e029405f813103c241dc39581bf0b9e4ac40328067204a417415c836f20de0c4c0fd41318e0e24f48ff85d30cbe17d42874039809a0784291855920e2071c83b8623014a025404f80bf0262058449e91ff233e3dcc057802724a600e20b0c72b0b9e14a201cc5ef03c241dc291893d23fe06fc2e981170c2200e47eb8173145504c684380be809b07842a682dd0716153478f853720e6016c0f090770e560e7c311864d0a5e25041fb83a102c20b5c1b7841502620fe420c845120fe409440881c920fa3f5c3ca804d247a06b401f92530c91058678f81c71f6204bc05f832302c10e860f090771f6a071a1cfc38b0a9a3c7c29b81e10cbe21ac30c80c703fe3f5a1c5c54d1e3e078483b81c70cb6051405f816706471ca43d8907884b322b40e341e1825a155c78f412d825a15440e3412d8a8241cc02d854b20e200c40f0865d025a1b6439b905d057641bc12c928b1272223c9a542598ad20814063412d8a8241cc0f087530a9641c4018805b064604b49588259128904b6018805b0b5641ec2e3812d251624e412cc88f028a0212096c70b0e1e41e483e875b12ba04b412c43238a8241cc0f086570ea6152c838803100b605140428709110e221483d91ff2512100c19185c725150c8e729870b0e1e41e483e875b12ba20d472289db0f2907860a28322810f00c402d81e1010e1b644504323a102150483987530a9641c4018805b010a1c2405f8887110a41ec01f828723fe4a24425907f0e6614bc95886230b8e4a2c288870b0bea41e432f90c323cd0be67eb834120490a1e01f8867210108ee108823784a6085e32e80c68423084426b8217017e094c03d823b018d085e26b882901f5084626b83ef02c60a1c05f418b83160b02103c18d0155075610b8c8303aa313c88d83c483ab054c5ae81d5040e32743578c92840f085c1088c8283ab085c64183c518be010426281d5255632720eac77702a62d741c784a31052085c6418c5f098a010434f897d018a09444e389c917b6239c43f918708c20c241168c6d03aa0f2410342198bb21b5a108c05f0789054e17c8c4f046e31b41e2821118be0e0c10c885f10c632746418777088e054a10cc3c50d7e0be4627823713fa32343bc82191906017c0ea87952789086617c8c4f0ef2084462f823718da111c06787ce84230be4627823718da0f14108885f10c6327410c8c8284230f1435f823718da0be462780b313fa084464142f9878a3f64641823704a60e2c5ed4237842e2c6c6414217878a094c32e8bda829f00fc0a740ab8156285a0e0c01f074e00fc0e084fb018107061ce821707460e9c0e0801f046e0db44be89bf232e0b04012423787460e741d381c1003e098c122815e8383007c157412d8f8e0702071c0bf10be0e7c0898323174e04b45b580e31c3617dc3028b5716fa2e640fe8ba881c70c8c5d380bf073e044c17c885f0bea1afc23d84af107e21645c58237280a0b8c07180bd26090c8e05f839f02260c8c25784b1171621945b54323817e0e7c08983230bee181426a8b7d17322d5c5008640873f02fc42f865313c249e21abc241018d0be605f885f0d4a1afc4208357108a2e2c23d84b110b22dac1cf87d70e060be45cc83f1174d0e7e05f86a510be21142588b6b0d7e11ec42c83571716210417181cd019e2e6444b8ba687271f543ef87db17160d5c1b2438b8ca6025a056c69b0865022604480c0807700ec056437fa186472419f4303a4520c0a0dfd0b7037d093e22f824e86f31a6c22241b1836228fa1b5c12f080d025e26b809684bb036412e42c187060b0206bc0d7003d03fe07f801e86cf0e8c200436581822ec2130c64504c100ee01f803a845f08bc00f435789320c5a0abc157003d07161c181c4869b127c4c742fb8936153a177c0b705dd078601884d082271f5c02f8112833f0c741e993410771063e0f0822683172314137408b894a208c045897c811f113c15f807904a202fc4be89c51202272443f808f0ee20dda047c0790d3e0afc25183bd0fba11240c5819f011e0f5446580bd05f609c41c084550af2063a173c5db0bb202fa09fc2e70952131424741198eca1a22073c12101ce0464053813e837724840dd434582ca02fa0d3c4ef141e069c50787ab0f62445a19bd2d104a60c961208b5682c72bc401f41438746050c2438162823f02dc0b14017803a005c08f43219eaa07fc809431983a20c643d38f3503fe3fba18ccf3b03fe3fd218bc03f02310c460f481b520790c0e07b93ad06e50bb60e18398835306a420442e990c20c52118c18b031a32e2070c727158203820e9c9d313ad046605f803b016b046c92a403b895e0ba401d8453099a0e2ca0181d3016a4754118811880770ba417580bf04ae00ea175c11b017d) (ReplayFast.packedGroup 6 0x53e22883f281931c9c56080e8811313540e083a70112032432e814f0d4619443608657099e23e42ad83a3092e3e0c07693d102ae094c03f882302b22fbc5f58bed0d6e075a0acc4b90c3e29f4571414f8382197406382530113032404441418d821334857823d03b60d82044c1c127a205040d783a3029e022490393050ca215844ba8427024604ec13440898382195c1d393d101820e8c6668f8301da06bc0ab837d02421e440448e2102b226fc4e3919711ce268c0af8cc31ade35b452487db0f3629f4138871306aa1eec25e8a11051a1d346a38f5b05b211443ca415f867615d4662414f8382195c1d393d101823e0c0768509029e02240acc69f03821b041d383a31c4227144e3887111ce252c0ac8cc3099633120acc157067635bc6b687db14fa382425e80c7233a351a0a7c5090382195c1d380c1074633347c180ed02ae1a8c328865d099e0524034897d138a21c40a787db0aa9053e6a58ad31aed05266638be7040e3322044c3a7074602220a2c14503fe07cc78d414583ce3f4a09fd2d1064904e6120815282230e9c81440f382924252075c18f081100fe09f8263027202fc4fb803f01d603cc27a824500f604442bb8410827f03cc09c80bf007e04fc131413984ae03ca075c0eb01e6098c01f8139027f165c0c180968273098c0e0803f01e604e406e8597049e025a09cc0f304c627dc122815f055d03f62468791074a4472079c0eb01fa0c74131803f0b2e0e641ad91c9138a21c455180f281fb098c0c18263027200944fb836d0332130401f835b01fa04fc53e8292827f070406e824e827300fc1ad84a504c616cc1cc89f706da0d4c012855d01be03ca098c03f06b64bf44df920108ee0092095c03f017d024e0498096825305f405f4111848a0442087c117057e01049b6819c816b043c01f80b5017d043e0948301021e0bfa094c12b029604a424983b5077e0ca434f8443232904ae0aa825101e104a61288241017e007c0a781850701048e2098159036d044e32b80fb803e02fc07d80130c9a01fc00f80bf01f6004c26a94070602043c5268dd70255043e1e187db0d3e0cbc0a5933081e3007c05f407f80fe194417f407f81e201ac03f8c2881e303c460980c705fe0a2474f80c1187230142238f8309720fac1c3879b01da249423388ff061a2652078c0c705fe1a8c0878b4d01e2195c267410f821e01ac614812100fd043e17f80c7068603c45a6810f094e09ea078cc1d05fe03c45f984a1018e0a2474f80c11872301432383871f0621bc3cd83da81e30bfc32880f0821f095c61440f180d630a43a38129018d034606e80f880ff01ac06392e50e8e17649e8406b802601fc95f810f002601fc95f806b0226048c9c380f1027204c40684139966e2cec2608a7d01a1048e00980c70d46048c2e190a88247048c0358113002601fc95f925b0f2e04c44be89c71346218c3bb80c70f7a0df42ec87f724fa414a098c5cf071e3f72091c013022601fc95f80d082270b0c009406b8026031c144801300fe4afc431806b1672090c5e640d180be240a009c0130602044c17f80d10876048c187807f0eee04c4205934f089e38844df8905150a2934197413183fa1abc227822f017d004e09180d10876044c17f8131081604ac009844f03460762095c40b024604ac21d4131837202fc14b8116825f0e3c2da412b8d5e02fa089c03f05d5034606380d11f560bfa068c07f01a24d3c73640d182460c3c00f844f049a0c040da80d1065e472407aca931509034600f844f018e037405d840b04de22fc8c586091c4101fe03f830f01ea048a03fc07f018e0a24089407f81a2218c03f80c681a30344087c2c3168a090c5ec40cb8bba032c0b240d181a2218c07ac0d110c2034409580bf0b9e39b407a821d0d8e043c09f8179056e1e4c0f5410f8d8e0bfc19e8041098e02fc21d838f0eee3f74062897d0f2e21d44e38f8305be239c08783750612293418080e104b60a3c21e832e81eb04ac73680bf018e102c07a843b0d5e1bf417f40f5818e3eac254812b1cda131c17f821d0d8e03d41978731139e15f207ac0bf0b9e102c1c480f50d8e1a7c3cd84a50b061da435b80c7239226fc4e2920110e23a94551855b058a0f0a095c1b3018e007c1d385db03d2113c0dc80cb0816062c975843a81a306cc063807f03d203442278117017e0b9c1d381b9007e032c20581a305fe09bc7e18fc9117e1ed495a40d18de6031a03fc22f00fe1a8c360821880ff045c03f40a78f6a09d2036c92103762fe2035d2d5031101a6170838310e901961088352809b27bc5a0838f17cd00e601c838f036100e632e8039009a430c1c883890331013601c804c80bb06a4113404d87120e3c20f403986fa19741c783910096430c1518dfd00720cfc8f2847d095605d416a813905c900e6090837d0fae1fe477b402b83c241dc01585530a7a151478f907320e2016c3838031007207c432e8635110e47fc94585690bc20a1c01f90c3047100e60f090770056154c78f854520e214f4839805b009a00c43958039010a221c44291ff25124204957852f0daa3dda026c0310e0e18d406388870ad2235a01cc02b0aa63c7c09b812b03fe07e47b982f91f6100ae0268f1f0072195c0f09077038e1ec483c805d0ab21ca47b9802b210241cc3958145037e05bc7d8884b20fe)))) (q (q (ReplayFast.packedGroup 6 0x1600f80bf01121ddc00284a30ea6012c032874d0072134c27681b908c213943a8820d010e3b241ba8373091e14c42438e0f0f2e213c3e882ef018e1a240a2868b008a20c40b389c70b864c5a043c753003e02fc276875101120834526812b0912021c2f688050fa619343ca40878ea6012c032801f017e13b42308751011208340dc84370e9a00e418881b503d201ac78d9039052205140178ee90cbe491c82b884b2595019638a801f017e02240958087087e0344210404b80961c54032808d010f007c0958427010d0236032801f017e0224169804b0e2a04ac196843f01f21082043c01f017e022409589750419019600f80bf01120b4c0258065065a0d22032c065003e04ac05f808905a609c401c84f5055e14d40c74065803e02fc04482d3009604ac07d879101e2049c07c404b803e02fc04482d3003e02fc044804b00ca0374173816680cb007c05f804b00ca15a41388039011204ac2ed80510a96150407680f109da098c0f884f5055e25f429a8777137e063c89b90df223a3d7c8a4835922d2456c45e808d010e0db41e981470b521ffa078c01f163602fa032c04b0e32007c05f808905160b9c084404b8e32007c05f808900ca012c26484eb094e0a2c2a88108809701943a6801f0256123405f808909da012c86f911d1ebe0d640d2836506a60a4c34d9359138e252c4d18025003e132c2e38031274a1ee2032c0fb00ca007c05f84ed007204ac992803f091603c489b40fb803e04a2078c77509e9039e7248856819b1a7c01c824102aa3f1c1c040c5894a208c1af409d836e1daa04cc01f017e0224052805102ba0d4c05e83788097007c0958791091a44da020c01f017e022409590f108be04ca01dc089013206b201cc0f1003f007c969801f0076094408b886101f5007e01d811710c200ec00f89f7218606bc121803b003e27dc1fc90c30382033415f401f81ce007c01d90c300720104025843d01ce045c01d90c300720e6c02084e909ce138400f83bd0242090c04e810f018a4db410e86c71f06072413f8a6d05961e6c7cb40e7823600ea01cc03b022e218401d8039003e045c090809d018a03341e7827f04d610f42e782a30ff2200436382a3043a13242308eb521ca3e1c877847f0bc216342c08a6d1c921d5c6d9824a819b031401d8039003e0ef434f897d0eee271c4e488e710fe0c2428283c9079a082a04ec03b022e430c00f812105aa0b9415981b1087a0a8c9a787f903660332025c3cf26da0b9201dc12125c6095c025401f84ae0944090809d003e00ec1b1401f84a2007c0c38829024203ec736401f813a061c41481212186039c121812f067a4db415f84c71336064c3b4801f138e1dac3ea8f831b6a06f49788ee50509007e04e90c3048604bc0c3936d1052007c4df876b0cb606f4142401f91e602748618243025e061c9b682bf003e0b9425e811702420a8c3fc84c7043a0cf42528039094e208c4828f83269e08a424780ed03660eac400840f122a0d2c0b58e0b056505ae861816a832702748618243025e061c9b682bf003e0b9425e811702420a8c3fc84c7043a0cf42528039094e208c71089bf138e465c48289a31f064d3c114848f01da06cc1d58801081e24541a587bd02d7173c159412f88ba01046fe926f082102760c3882904ae094408b831d065e00e4861833f02d610b49b6897d018a131c15182270082271c43a88e713460b7c08683090b9e04bc13881250f2e4d3c363826d0e9a0dd404e825b05b9061e12b8251022e048412181cb062e0d6c0e082ff04d6129c01c90c308ba039c10e84c7054637f416a81a30ff20104250833d097a0b844cd8f830d8e08a4076848f075620040c381931132199c30682488327430c6fe8041062e064c16a41879bfa010419e83f9133212f4861831705aa0a8c22e83b5030e064e47782cf04fd061e34c82e1097a12841fc88b311ca092444c822d26be47ac3398825104e061c0c987731cfe224c13341cb84ae045c174831c8393072c17a41c180f2007c1e741bf8892110c1ee4185805206120ddc377032a07520dbd1dd0a0906be121810e835306a45ac81af171a06dc5d380bf279a0d5a0dbc4d7037506be0d48b59035e09145d341af835e031c0d4824116b106be05f81af0cb22ed20d7c0bf035e2e6c9e18bb9093e285c4e28871154613640fa41af817e194c0e681f4835306fc5c681b7018e02fc0d78ba705562ee422487dd035106fe05f81af055a2e9a0ddc23b174d06de32e80be835f08dc05f41ad8092059a0d4c4351465068e06280be833b0cdc06340cf857e033c1c2418f842a066200fc9f704c6007c05f8251280e27dc035418b872e0ed41718314830b156416c8269206504661dc83d3073220040fb40b9817204620c1c183040a080478441839e5e07fc7f4417d8112059a0bac241057d05be3ee844a82bf00bc9cd91ca82a700bc9cd856c81570c843d4831881130224055815302be0e9c0b0c2530551057e32881c082a705840558089074e0704090816f02be0d9425282070cae054a0b7c2410155058657881c082bf094c055c1c10cba0e741d3808901562f541d18be70382057c2ee8bf909824f44060823f184102ae12283a301122f340e0816110be2f8424a839d179e01a411186570ca22f6c0558bdc82c3070425a815f842e070205cc0b90d11) (q (ReplayFast.packedGroup 6 0x122c00f812b0c3e13d2020c01f02560d94327819e804b004401c801f017e025c025806506da0f4c18e839901ea25f2008c041002202ec002801f017e0224050845f0ae500460088065018a196c08c4011803e02fc2768041000a00e40448437014215cc046801100960194220897d06da00941cc89bf138e12fc35d81c3117a252c11980ed0131010600f80bf09da0014044812b01fa0e9488a80a30cb60b9c099804106f6117c2b9881712ea1fbc890402d807e00e400f812b005a010c23a805301d613ec1c3869f0c660892029c03f003e02fc0168043012e1b0c27684d310b21fec01c812b09ea1a7c01c8245142a0dda021c02d0916007c01c812b06ca0db41e9831d033e47244df8905150a193c1cc402d803e02fc002842e802300e41c0824507a5002e002801f017e02240508a2e800b00440168005001600e400f812b008601ac0df8241019a01e2021c02d000a002c019c64d016900b60788010800b007c05f8089000a425c002800b0072007c05f8089021e03ca008c00b04c5001601f8a430022007c09584c3001600e404780050c9a024a002c0050aa215042a582b1057a002c00f812b0356052c24987951e1e403480a9007005a3f8c02d80328023007c095800b0072034403c400b800a002c14c800b003e02fc04480110222195400282b1015a010c015801f0256195405f811108ae022414f8043218607c407b8053091a1e448748f3921fa016c0af84312231014e01c801f017e022407c8051002e0bc2021c01f02560174861807b070600661d9833f06fe27144388aa30201004600280ad00220e942a8801f017e00e40694011800a007c05f84ed056202b40f88089050e3cfc0178001110e47fc91680110a9643da008c01f017e022409587132516010c2b482f301f9002e00f80bf000a0af404483490022007c05f8019011213248c3865b2186195400f812b092602f40d98039017e0224005805101da014c3b5802d137e27140dd88bd10e20da411984bf08d20efc55183dc80a7007c095818a8023001400c801f017e04ac26482bb0112461c15e8655043606042a8865b07ce059c24980bd005a0f3c0088315087a411a016c69f0139006600282bd03e200e400f812b00c21d4c15d82b10caa006414d80530102043c02a80f71e4a40d484890a703de05a40b98fe5005a0b24443923109160ef41f9819700ca012c2fa87770fde25d4862405580c2195402980810032134c0028753057a07c400f812b01ee015478e904d00b6054c039905a810300e4040838d06da0bb41e9408180720afc17281c307650156002805300c20af400f812b017e01540408f5f091a1ed42ed8f568103006426986550ea6018400f812b00e501560028655003203dc02984d305761d4c03081f1003e04ac02a912900b6054c039913680ab00e40028019053619540f7817302d2014c269875300c207c400f812b00aa016c0408153203a01ce85580e70f1901560028655003203dc029806103e201cc02a836f22ba1ebc2a8915080e7001400f812b02a601cc8ad4081879200bc13281f10072007c095805b059211944439231245a065c1158ccd071a01941b68399004a157c06f4053800a006432a8061057a07c400f80bf0112043c07b91011e7e019400f80bf01120014158802b005e0b244438081245a014c88e4081800a007c0958073a15625d452a40538ede1ddc94240198caa00141588061057a07c439f874d003e02fc04486dd24320e94029807700e600ac00c83bd09da0e9400f80bf011204ac07e8f3f220241047e18569005e02040088887111248b44af827306d60cca062c03908ea187c1574061800a0aec03040bb803e02fc276808c80c3007c05f806105ce083a030c061000a031414d801f017e02ec15e8551003e02fc044812b02ce09740a180bd039e025c1b28025054a0d4a030c005057a086c062829b003e02fc05d812b0aa209740a1819b00c1031600f80bf000a0af401c855101a50016002801f014a02fa056c01f014202fa049c24100d5012e01c82ae802300e400f812b00f2091c1e740058022012c00280932186115422d80b501ca10dc06690c30c9a004a049c0930e9a0314056810901cb00e400f812b01ca01e2084c01f017e02243bb8069027a0492056c0390159031601c8383015b11842cc4093803e04ac22d80ea80f7007c095844b07061022008c005009610dc01c8011074a019413182af0d3e063c22c845f0eee138c17083d3018a0c72032c039003e04ac27a40118072007c09584f50096043c002843700221da4032803906da066438a801f017e098c1e380190262257442a85b706a5019634f803909c60e1c0c74011886e007c05f8011058e0d9a008c03900ca004403d818f070e02b2032c039003e02fc0cc836d02620d4a002c04b0072007c05f8089025601943a982c7000a0d9c19a8df5017a12a4087808d09ea098c03d8093054a0092002c039003e04ac002810909e9043e00f84ed017d042601c801f0256001403c804b01cb1184068c24105fd00160258039003e02fc00282bf01a213b423082410875034601c82bf0ea610dc3a6801f010e10ec22c845f05ca0cfc0b7808d0766200454289b91031023626980e4810f00e40ba400580960b1c0328777000a43147af90df067a016400f92bb110a264408e854122b5) (ReplayFast.packedGroup 6 0x2940b380dd02ca15642ca81a71d22005c298836f06e2087c16b82db07ae013a00bc005018e177404480a502ce00642ac8595034e002c328806b02ca000400986bf056a3a344fe859310a2182c2f98a59002d006600280c70ca202242ee80a502ca1cf400280c7014a1774328808902ca078c0d3807502ce037400c4003871a0792000c0050ca200140638001014a1774044816701ba0594001855900ea078c0d38019a4224f442134003800a031c2ee8089014a059c2c280db02ca1a8c00189ff0f1d000e00280c700d6177404480a502ce165400c89fd02ca00040d381e3005a212c01c80030f6243ec74791130b26189c01f903a8007165403e90fd0006164c313903d007f01c427e4039818e165406e80db0f6e1ed4036807d22a6000c24385930c4e05ec82a4019800a031c00085dd01121b3c053837a8003031c0008018805b01ac612824517b900060028089018e17742ab816501ba036c328806b005a121c0008e9106de0dc435f93d10f3e27f442580291d9217c425983e907c20b4a000c005005a3a7c19e80c70aae0094328806b0a82152c32b80890bba059407680dd01b615a409080390f5e1ed401f8041058e4f6c1de80430002221c442888b23fe2644488804b21a64344018851109ba11345ea86411849012e02c8295023a1b64508913c808701ac7968f4f1e8a019c39b829509ba23745ea8c2518462444320844c808301047968f4b1e9e3c8c0338737068e473c14a4041808244f484c90d300b64aec39b90a28083010449c888f158900fe00280c701ba155c012802d00721ed43d780890bba059406d848702420ac4002821f018e194403585410a96195c351856905760a6401f80431eb23d847a285871f6e1b3c28981770d11010e000805b110e47fc020914d2132448c8a2815f1f6e452a020c031068e4a2c86490bf0e1e3edc863403fa27a3d3c8508ac5148e0d1a01cc005067a150406386510bba022401c85ab0f4e440487e86cf0e2a4f4492589750276109c10682991c9100e62a0854b0ad2022409090ff1e7643d402d80310106221c44291ff13220d1c945812d0db20ac414a90cc805b00140638557004a194403585410a96195c04485dd02ca035406e8569024201b4016810311b6007c031879b0066433487f8f3b21ea40fc39b8031146a020c0968885058e264484690ea80670014351873912ba45fc3d1402d800a031c328806b01ba01b404485dd02ca036c35185690242042c3c785bb01fe38343cd93d113fe01fc2b080a90ea24adc88b90cd1e7643d43b78a10804b001404480c70bba059407680dd01b600945f58bfd005a08bc2dd8c2102b24f4461c402d800a031c35190a920d500960028e9f02fe41aa00fc50d17f1006600285dd0112155c0b34013818e03740364011827e0622005c657000b00140f88263001612a400f80bf01123af400281f104c6002c00f80bf09920a9c0728005002206fc066401181e20042005c0050072007c05f812b001600440dc84c5048201e41c084430ee20332008c00503e2098a005c00b0072104412080048017002c00f80bf01120044009802d00d1004e0028039003e04ac0094011800a00e400f812b0022004e12080788023002c002803900d20904067400b810e001600c800b01e200e4002844f003e04ac00880130982017200cc005001603c41978039089e007c09582ff017e10dc21e80fb060210ec0dc81c500b9004e005801f0256132400280f10026004402e80250602287c40687970032290c00f812b001603c402e800505fe0cbc8e489bf232e11bc22a8a7a8033007c095800505fe002c078832f2392271448089bf0fba129441180c7017e022448a801907a1009600f812b000a0bfc00580f1065e47244e28901137e1f742528823018e02fc04483ad10d24dbc00cc08b05be09c421d84a901ba0cc2008c0050016004c00f80f1017e06e4019400b84c6001600f80bf0112004498a80390022007c05f90c30256002c0dc800505aa0afc172833f06fe0eb421e89bf1ce624141428a850c9e0eca002c0110016006400f80bf02560c5486180050112028423091e505ba11fc027810d00460ce42628005003e02fc044865505ce0c0c2ac401989420044005801f017e06e4044812b00320f3c34f897d139221fc13e802307b20094116802d817a03e2012c1950cb60efa00cc011000a007c05f8089075a10f400c869f0eee1f741a682710142118416e401980220064002801f017e022407293e480330044861804f04e200e400f812b00f212fc05f80a108c20064012865b0769009621e83ad094217d43ef830b0f2a3aac17b88a6803310f41d68005003e02fc0448f2f21ce438c3a780310002221c8ff92af05f64a2a005c0390022007c05f8005011204ac02e80190142118400582dd051a09c426484eb0922009417083830a6a01e41e78315075a10f474288a4804b430c00f812b05aa0b9419f837f075a05bc21e91e28033004400f812b0caa0174861802500320b52012c0112186007c05f8089000a115c05082dd009e09c4005828d0636124401c812b0a6a0b841c18079098200943b4848d005a03b41a888ef11ca0c1405e8202805b007c05f808900a1009601c801f025601e41c182e104e20c1c4719197058209fa008c03f005a00e4008848b004a0104104803908ea))) (q (q (ReplayFast.packedGroup 6 0x20542d287be802f00044e2928f0086002c5a3802700562d343ed8823004a2d146e187fb26d6208400f874d00a207d409182cd000e005c0368b3e805700b402f40278002010c01284d7011d0096028800103ea00940218b4100162eac071801b06c900960018013007200b4012402180162eaa00ec001168e26b45a6401b894a081a00cc4d30041005e0168a38801f00e484940098b3a031a003c01304a9001604f8095004d00060218001011200c428080050062001c02f800b0272001402a805102c201141034007800a010c018808900be00e4034806300fa002c3c880a509e61e740508ab902890016003800f00560194056805100263a7c005803f043a010c018800900be0a7401c934f09aa3e0c09181eb02f623e400280c101ae005c06e814d0b26011403a803300320e0c0a44017800e022407c4005800e004c007802b007e014402184d511f23e0c0328039001202b40448017000a03e400cc031011205340548318800b001c032805102464d3c74f800b0086022400c80a501f2001403a4017870e035a007c0310112026c06d8166800f003c00b8031011202940b3801d005603643c88089006202940b3801d0056011c0b2934f0682001c0a7801d001e002c00b80890062006c0528165005600ec02891c1275a15645298060803b0224018800f003602940b28167269e08d4085810700a2010c74f821d019207ac0bc801d000e01e4150401d816209e2007c00f00ae001a007c05b13fe016c007801d011200c4052816701d212b41d8803f043a1a0c26a80b880b700c4028800b0086022402d8163053a4d3c7c1802903d6041c3c789ab083a201c04886e50fde38a40b3405b80a23a7c005803f043a010c14e934f15ca18e445181ea80af00c4028800b012e058c10e809315c900de3ca9014800b00dc002405582420d940218281063d013e021806a8093000c344402b807e00aa022c4a5092e030201ec003004900de0058728800b0144003803701120124290805d0b0a00140f4845105b60a6404140058062022401f800502ca08d447c403781121b8c141857305ae114403b81e91d3e4862017c257184100ae2668099047900a63178f82800f029400580430356010c0058051000e00a401e808900620594076800100563cd46e881c701563c2c017804f0f521c3401b82fd03c6152c15d856d1e9a3d2479588cd11a61cdc1a78067251224dc2fd92b10a5e4a2c2ae816c80570224018816501da01443da87a70f6200ac7848dc706323cdc0c1870d006e0aec0f1854b1e4e3ccc798856f068e24c449c899110ee264c08e9285127609da01ec031000206ac01e8045009f1ecc3da8f50808b00c40448f350f623cda01ec03101120b1c01787b5030500be04e8f408053010c0008007001600c401481ab005e00f416387b5009d00f6014803101120594022803d0ab1011602880310112078c0d3402f8052010c0008031011207fc0c18fef058e077a014c0430002001c0448045005600a4386802f011200c40b2805102420c640f1807100b6021444391ff245a4a143bc928b03fe00c40448fef1fd6152c0ef4045811200c40b2817d000e0144021812100f6011408a87b50f66071c02a805700b6413c2a0904a80f7010c000800700a207fc044803102ca04843da81c7015601540f1805b201501c60ff8fec80ab00bc2b688cf257500f6018803c809f07fc1028ffa807b00f40c8804e800f002c02180a5000e00040188089014605f2003c0070053010c00581aa800f02b4052803102fa029c03d800b02c61e54052800700a2010c018808902ca06840a280af08c6108c0388105004e105c036817102f602cc00d80550d1221743b080ef136e00a42c9855881673d7c0ff901c80f7029402880430062022401c822f02ca051403d8083015e07a451880e8814f036405280510086029c11780b2814f002c0b18795014a014402180a7203226341c3815701670c9c0a240a39e7207e40e880a3207902b60218000814f097c1c68230814701147b340a184820ea204ec2011e15026626681db0a7d025e04480a9023e4fd2049c68307f60772047c3370311023600982212399022e04581a90b9e35b2045c5d30b8e2ea2043c00310b900160a080048107032c00240818bce001203ec289000901ee059800480f3121400240758186001201ec03d000901ce27c800480db16ec002406994660012032ca730009018e831800480c307b4002405fa7a2001202ed2d70009016602f800480ab1b3c00240538c960012028c6510009012e350800480871974002404190be001201fc6c1000900e643180048063177c002402d8bb20012012c6d70009007e36a800480371b4c00240178d4a0012009c6a30009000e35f80048003001406385dd0112000405281670ca201ac00b80030026006488380250f36055c00f4019800a17742a580328007001400c87970112031c2ee80a502ca03b40b380bd01ba002c00b8e9f0ca201ac8358003005a1adc3a6800127a242ac2a58f710f7e156c00d4019800a006406385dd00020224052816501da059c05e80dd0016005c74f800321f23cd402d856902421afc9e8924b14a6152c88490f30e1e00c4a1e4003800a1944016806b00062f5461187510ea60b8c3208c09182a114414c86bf041a0b440ad4017800a006406385dd0112) (ReplayFast.packedGroup 4 0x362668f7f095a0874454800d005d000e001808c800300040c4403580022b82019c00101c100c6000804c805f000c109402980020542013c0011db50036000800c804b00043eb402380023872007cf9b001d008609b800e803b0944007401b84ae003a00bc391001d00562e7800e802300bc007c0110016003c000801100b200e4021806e8023000400e801703522ea42ae802106ca208c34d801103ea1adc02180c7004e0094011801b12362dac5d585e30006000400b804b043a1a2426a8f83005226ac05b8e49002a1cc2013c001002e06a400e8365137e4bf2008c001002e06a400e802106ca1a6c4118ba90aba022c97e861b137e00c40138b8b15b22e64a038043002100c600080170352157400e8053175606342fc8b41123613dc35d8b56804f000400e802106ca005c0d492fd137e48045d482a5017a008c5b58027168213dc5ab847708f22df2013c053000207c400e802106ca005c0d492fd138a21c44df920117520a9405e802316d61a6c5d58393031a180c0ce86691f0611e407680348043000400e80e30041009600080170086067200fc4d500e500760218483002f00941298001004e4d3c0d98043004a135c5a2800b168e1a640158b4d003a208c4df89c712d2268c00b84dd03a6501c0fa86b70bca0cac09a862b0b62)) (q (ReplayFast.packedGroup 3 0x76c20e8429000601242b08005030900260178001003a004c02184d500a2001c3ab8e490f1a0044014803d002a00cc42580090a9a152c4e88021001e3e7c3d28f9c800f00bc00e80010086001c0188037002a4dac26a8041010e01fc3cb8f8301da198400d8be6800f00d4000802f003a010c01b801500160144012936b09aa0104043801700fe4d3c7c1829d001a1e542528019104600543ed86972212285c8138006801b0004021800d03d62ac40134037805e00740218010806b087400040198036308a00bc01d005e031c01a8031002e020400c811309fe097c0d58036800300bc00e8043000100be00e8051009d) (ReplayFast.packedGroup 2 0x43000200740634001805a007401a8001005e010c003800b00a2001400484d500fe4d3c7c1829d04c20034001879514ca008c0088015002e0e5488440098002007c002c02b000200241ae8001006a001c403880b00a2048c005801304c2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok44194 : (runProg 6 (evenMask 217) (s44194,get4 s44194 0) p44194).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1.H4 := by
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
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
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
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
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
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
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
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
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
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
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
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
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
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
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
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
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1479 := (m.upC 28 0 [24, 60] (by decide))
  have Z1481 := (m.upC 28 0 [20, 60] (by decide))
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
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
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
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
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
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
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
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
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
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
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
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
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
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3365 := (m.bitC 4 2 (by decide))
  have Z3368 := (m.bitC 4 4 (by decide))
  have Z3370 := (m.bitC 4 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3954 := (m.poolC true [47] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4113 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4209 := (m.poolC true [14, 31] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4233 := (m.poolC true [14, 47] [16] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [12, 60] 1 0 (by decide))
  have Z5879 := (m.poolC false [5] [12, 60] 1 0 (by decide))
  have Z5883 := (m.poolC false [6] [12, 60] 1 0 (by decide))
  have Z5899 := (m.poolC false [17] [12, 60] 1 0 (by decide))
  have Z5903 := (m.poolC false [18] [12, 60] 1 0 (by decide))
  have Z5907 := (m.poolC false [23] [12, 60] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [12, 60] 1 0 (by decide))
  have Z5923 := (m.poolC false [39] [12, 60] 1 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5939 := (m.poolC false [54] [12, 60] 1 0 (by decide))
  have Z5947 := (m.poolC false [58] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 23] [60] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 39] [60] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6231 := (m.poolC false [9, 63] [60] 0 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6403 := (m.poolC false [18, 23] [60] 0 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6443 := (m.poolC false [18, 58] [60] 0 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6455 := (m.poolC false [23, 33] [60] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6475 := (m.poolC false [23, 53] [60] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6479 := (m.poolC false [23, 54] [60] 0 0 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6523 := (m.poolC false [27, 57] [60] 0 0 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6527 := (m.poolC false [27, 58] [60] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6615 := (m.poolC false [39, 54] [60] 0 0 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6667 := (m.poolC false [51, 58] [60] 0 0 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6686 := (m.poolC false [53, 63] [12] 1 0 (by decide))
  have Z6687 := (m.poolC false [53, 63] [60] 0 0 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6702 := (m.poolC false [57, 58] [12] 1 0 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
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
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h14 h16 h56 h60 h64 h78 h80 h84 h100 h103 h108 h120 h124 h127
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u36 := (R u100 Z1818 100)
  have u44 := (R u108 Z2242 108)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have good : Claims4 f s44194 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u60 Z3009 60),Z7244,(R u1 Z3 1)⟩,⟨(R u16 Z577 16),Z4030,(R u16 Z577 16),(R u16 Z577 16)⟩,⟨Z1370,Z4973,Z1370,Z1370⟩,⟨(R Z2158 u44 44),Z6106,(R Z2158 u44 44),(R Z2158 u44 44)⟩⟩,⟨⟨(R Z162 u20 20),Z3339,(R Z7511 u64 64),(R Z162 u20 20)⟩,⟨(R u84 Z923 84),Z4246,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R u93 Z1487 93),(R Z5260 u103 103),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2321 109),(R Z6446 u64 64),(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨Z322,Z3566,(R Z7659 u64 64),Z322⟩,⟨Z1112,(R Z4590 u103 103),Z1112,Z1112⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5537,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2522,(R Z6710 u64 64),Z2522,Z2522⟩⟩,⟨⟨Z459,Z3756,Z459,Z459⟩,⟨Z1204,(R Z4818 u103 103),Z1204,Z1204⟩,⟨Z1954,Z5733,Z1954,Z1954⟩,⟨Z2770,Z6956,Z2770,Z2770⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R u60 (R Z3078 u44 44) 60) u64 64),(R Z7291 u64 64),(R u65 Z30 65)⟩,⟨(R u109 (R u93 Z664 93) 109),Z4075,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1401,(R Z5004 u103 103),Z1401,Z1401⟩,⟨Z2187,Z6182,Z2187,Z2187⟩⟩,⟨⟨(R u84 Z184 84),Z3385,Z7535,(R u84 Z184 84)⟩,⟨(R u84 Z971 84),Z4351,(R u84 Z971 84),(R u84 Z971 84)⟩,⟨(R u29 (R u14 Z1508 14) 29),Z5301,(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨(R u109 Z2356 109),Z6498,(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨Z353,Z3613,(R Z7686 u64 64),Z353⟩,⟨Z1134,Z4655,Z1134,Z1134⟩,⟨Z1763,Z5587,Z1763,Z1763⟩,⟨(R u113 Z2556 113),Z6798,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z500,Z3828,Z500,Z500⟩,⟨(R u84 Z1238 84),Z4843,(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨Z1975,Z5855,Z1975,Z1975⟩,⟨(R u127 Z2831 127),(R Z7015 u64 64),(R u127 Z2831 127),(R u127 Z2831 127)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z3205 u125 125),(R Z7342 u64 64),(R u65 Z64 65)⟩,⟨(R u16 (R u14 Z778 14) 16),Z4102,(R u16 (R u14 Z778 14) 16),(R u16 (R u14 Z778 14) 16)⟩,⟨(R u60 Z1420 60),Z5045,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u108 Z2225 108),Z6254,(R u108 Z2225 108),(R u108 Z2225 108)⟩⟩,⟨⟨(R u14 Z256 14),Z3463,Z7558,(R u14 Z256 14)⟩,⟨(R u84 Z1027 84),Z4434,(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨(R u29 Z1567 29),Z5449,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u109 Z2412 109),(R Z6566 u64 64),(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨Z369,Z3647,Z7744,Z369⟩,⟨Z1153,Z4740,Z1153,Z1153⟩,⟨(R u108 (R u100 Z1852 100) 108),Z5638,(R u108 (R u100 Z1852 100) 108),(R u108 (R u100 Z1852 100) 108)⟩,⟨(R u113 Z2612 113),Z6831,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z529,Z3874,Z529,Z529⟩,⟨Z1310,(R Z4881 u103 103),Z1310,Z1310⟩,⟨Z2003,Z5974,Z2003,Z2003⟩,⟨(R (R u56 Z2866 56) u64 64),Z7110,(R (R u56 Z2866 56) u64 64),(R (R u56 Z2866 56) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u127 Z3294 127),Z7491,(R u1 Z101 1)⟩,⟨(R u16 Z797 16),Z4209,(R u16 Z797 16),(R u16 Z797 16)⟩,⟨(R u84 Z1456 84),Z5229,(R u84 Z1456 84),(R u84 Z1456 84)⟩,⟨(R u45 Z2297 45),Z6386,(R u45 Z2297 45),(R u45 Z2297 45)⟩⟩,⟨⟨(R Z294 u78 78),Z3506,Z7627,(R Z294 u78 78)⟩,⟨(R u29 Z1044 29),(R Z4522 u103 103),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1641,Z5509,Z1641,Z1641⟩,⟨(R u49 Z2505 49),Z6658,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z402,Z3707,Z7804,Z402⟩,⟨Z1181,Z4779,Z1181,Z1181⟩,⟨(R u109 Z1905 109),Z5687,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2719 113),(R Z6880 u64 64),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z556,Z3994,Z556,Z556⟩,⟨Z1346,Z4935,Z1346,Z1346⟩,⟨(R (R Z2080 u103 103) u120 120),Z6034,(R (R Z2080 u103 103) u120 120),(R (R Z2080 u103 103) u120 120)⟩,⟨Z2965,Z7210,Z2965,Z2965⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u127 Z3042 127),(R Z7256 u64 64),(R u1 Z18 1)⟩,⟨Z594,Z4043,Z594,Z594⟩,⟨Z1381,Z4980,Z1381,Z1381⟩,⟨(R Z2162 u44 44),Z6126,(R Z2162 u44 44),(R Z2162 u44 44)⟩⟩,⟨⟨(R (R Z166 u20 20) u36 36),Z3353,Z7516,(R (R Z166 u20 20) u36 36)⟩,⟨Z928,Z4316,Z928,Z928⟩,⟨(R u93 Z1493 93),Z5266,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R (R u109 Z2328 109) u125 125),Z6455,(R (R u109 Z2328 109) u125 125),(R (R u109 Z2328 109) u125 125)⟩⟩,⟨⟨Z329,Z3575,Z7664,Z329⟩,⟨Z1118,Z4599,Z1118,Z1118⟩,⟨Z1712,Z5553,Z1712,Z1712⟩,⟨(R u49 Z2526 49),Z6752,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z469,Z3761,Z469,Z469⟩,⟨(R u56 Z1211 56),Z4824,(R u56 Z1211 56),(R u56 Z1211 56)⟩,⟨Z1962,Z5745,Z1962,Z1962⟩,⟨Z2780,Z6974,Z2780,Z2780⟩⟩⟩,⟨⟨⟨Z35,Z3158,Z7311,Z35⟩,⟨(R u16 (R u14 Z686 14) 16),Z4080,(R u16 (R u14 Z686 14) 16),(R u16 (R u14 Z686 14) 16)⟩,⟨Z1406,Z5010,Z1406,Z1406⟩,⟨(R Z2210 u44 44),Z6198,(R Z2210 u44 44),(R Z2210 u44 44)⟩⟩,⟨⟨Z194,Z3413,Z7540,Z194⟩,⟨Z988,Z4374,Z988,Z988⟩,⟨(R u93 Z1528 93),Z5422,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2361 109),Z6518,(R u109 Z2361 109),(R u109 Z2361 109)⟩⟩,⟨⟨Z357,Z3617,(R Z7704 u64 64),Z357⟩,⟨Z1138,Z4668,Z1138,Z1138⟩,⟨(R Z1786 u36 36),(R Z5600 u103 103),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u49 Z2576 49),Z6809,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R Z507 u78 78),Z3833,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R Z1251 u120 120),(R Z4851 u103 103),(R Z1251 u120 120),(R Z1251 u120 120)⟩,⟨Z1982,Z5899,Z1982,Z1982⟩,⟨(R u56 Z2844 56),(R Z7030 u64 64),(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z3209 u125 125),Z7351,(R u65 Z68 65)⟩,⟨(R u16 Z784 16),Z4114,(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R u60 Z1429 60),Z5211,(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨Z2241,Z6274,Z2241,Z2241⟩⟩,⟨⟨Z263,Z3470,(R Z7563 u64 64),Z263⟩,⟨(R u84 Z1031 84),Z4450,(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨(R u127 (R u93 Z1583 93) 127),Z5458,(R u127 (R u93 Z1583 93) 127),(R u127 (R u93 Z1583 93) 127)⟩,⟨Z2435,Z6586,Z2435,Z2435⟩⟩,⟨⟨(R u16 Z373 16),Z3672,(R Z7762 u64 64),(R u16 Z373 16)⟩,⟨Z1160,Z4745,Z1160,Z1160⟩,⟨(R u100 Z1857 100),(R Z5655 u103 103),(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨(R u113 Z2616 113),Z6840,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z536,Z3878,Z536,Z536⟩,⟨Z1321,Z4892,Z1321,Z1321⟩,⟨Z2034,Z5986,Z2034,Z2034⟩,⟨(R u113 Z2927 113),(R Z7151 u64 64),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3317,Z7497,(R u65 Z115 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4219,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1470 29),Z5238,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2302 45),Z6402,(R u45 Z2302 45),(R u45 Z2302 45)⟩⟩,⟨⟨(R Z298 u78 78),Z3533,Z7638,(R Z298 u78 78)⟩,⟨(R u93 Z1076 93),Z4527,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1650,Z5514,Z1650,Z1650⟩,⟨(R u113 Z2509 113),(R Z6670 u64 64),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z406,Z3716,(R Z7811 u64 64),Z406⟩,⟨Z1187,Z4801,Z1187,Z1187⟩,⟨Z1924,Z5696,Z1924,Z1924⟩,⟨Z2734,Z6905,Z2734,Z2734⟩⟩,⟨⟨Z561,Z4004,Z561,Z561⟩,⟨Z1351,Z4957,Z1351,Z1351⟩,⟨(R u109 Z2110 109),Z6054,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2989,Z7227,Z2989,Z2989⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u60 Z3054 60),Z7267,(R u65 Z22 65)⟩,⟨(R u108 Z601 108),Z4056,(R u108 Z601 108),(R u108 Z601 108)⟩,⟨Z1389,Z4986,Z1389,Z1389⟩,⟨Z2170,Z6146,Z2170,Z2170⟩⟩,⟨⟨(R u100 Z174 100),Z3361,(R Z7521 u64 64),(R u100 Z174 100)⟩,⟨Z954,Z4327,Z954,Z954⟩,⟨Z1500,Z5283,Z1500,Z1500⟩,⟨(R u45 Z2332 45),Z6474,(R u45 Z2332 45),(R u45 Z2332 45)⟩⟩,⟨⟨Z340,Z3585,Z7674,Z340⟩,⟨Z1122,Z4615,Z1122,Z1122⟩,⟨(R Z1734 u36 36),(R Z5561 u103 103),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u49 Z2531 49),Z6765,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u14 Z476 14),Z3765,(R u14 Z476 14),(R u14 Z476 14)⟩,⟨(R u56 Z1221 56),Z4831,(R u56 Z1221 56),(R u56 Z1221 56)⟩,⟨Z1967,Z5802,Z1967,Z1967⟩,⟨(R Z2784 u120 120),Z6980,(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z3182 u64 64),Z7316,(R u1 Z39 1)⟩,⟨(R u16 Z729 16),(R Z4091 u103 103),(R u16 Z729 16),(R u16 Z729 16)⟩,⟨Z1410,Z5024,Z1410,Z1410⟩,⟨(R Z2214 u44 44),Z6218,(R Z2214 u44 44),(R Z2214 u44 44)⟩⟩,⟨⟨(R u65 Z226 65),Z3451,Z7544,(R u65 Z226 65)⟩,⟨(R u84 Z1019 84),(R Z4390 u103 103),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R u93 Z1535 93),Z5429,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u45 Z2383 45),(R Z6530 u64 64),(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨(R u16 Z361 16),Z3632,(R Z7711 u64 64),(R u16 Z361 16)⟩,⟨Z1142,Z4702,Z1142,Z1142⟩,⟨(R u100 Z1799 100),Z5606,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u49 Z2588 49),Z6819,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R Z511 u78 78),Z3858,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R u93 Z1286 93),Z4857,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1989,Z5923,Z1989,Z1989⟩,⟨(R u56 Z2852 56),Z7083,(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩⟩,⟨⟨⟨Z87,(R u127 Z3246 127),Z7372,Z87⟩,⟨(R u16 (R u14 Z788 14) 16),Z4195,(R u16 (R u14 Z788 14) 16),(R u16 (R u14 Z788 14) 16)⟩,⟨(R u84 Z1441 84),Z5216,(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R u108 (R u100 Z2273 100) 108),Z6350,(R u108 (R u100 Z2273 100) 108),(R u108 (R u100 Z2273 100) 108)⟩⟩,⟨⟨Z270,Z3491,Z7584,Z270⟩,⟨(R u84 Z1035 84),Z4464,(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨(R u93 Z1593 93),Z5476,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u108 Z2472 108),Z6606,(R u108 Z2472 108),(R u108 Z2472 108)⟩⟩,⟨⟨Z383,Z3680,(R Z7775 u64 64),Z383⟩,⟨Z1169,Z4770,Z1169,Z1169⟩,⟨(R u108 (R u100 Z1861 100) 108),Z5661,(R u108 (R u100 Z1861 100) 108),(R u108 (R u100 Z1861 100) 108)⟩,⟨(R u100 (R u84 Z2664 84) 100),Z6857,(R u100 (R u84 Z2664 84) 100),(R u100 (R u84 Z2664 84) 100)⟩⟩,⟨⟨Z543,Z3974,Z543,Z543⟩,⟨Z1329,Z4924,Z1329,Z1329⟩,⟨(R u56 Z2044 56),Z5999,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u113 Z2939 113),Z7180,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3322,Z7502,(R u65 Z125 65)⟩,⟨Z883,Z4227,Z883,Z883⟩,⟨(R u29 Z1476 29),Z5242,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u45 Z2307 45),Z6414,(R u45 Z2307 45),(R u45 Z2307 45)⟩⟩,⟨⟨Z308,Z3539,(R Z7642 u64 64),Z308⟩,⟨Z1091,Z4532,Z1091,Z1091⟩,⟨(R Z1656 u80 80),Z5521,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u113 Z2513 113),Z6683,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R Z429 u13 13),Z3722,(R Z7836 u64 64),(R Z429 u13 13)⟩,⟨Z1194,Z4806,Z1194,Z1194⟩,⟨Z1937,Z5719,Z1937,Z1937⟩,⟨(R u56 Z2746 56),Z6946,(R u56 Z2746 56),(R u56 Z2746 56)⟩⟩,⟨⟨Z565,Z4013,Z565,Z565⟩,⟨Z1356,Z4961,Z1356,Z1356⟩,⟨(R u109 Z2128 109),Z6066,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R Z2994 u124 124),Z7232,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R u60 Z3074 60) u64 64),Z7284,(R u65 Z26 65)⟩,⟨(R u108 Z611 108),Z4066,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨Z1394,(R Z4994 u103 103),Z1394,Z1394⟩,⟨(R u108 Z2177 108),Z6162,(R u108 Z2177 108),(R u108 Z2177 108)⟩⟩,⟨⟨(R u84 Z179 84),Z3370,Z7527,(R u84 Z179 84)⟩,⟨(R u84 Z967 84),(R Z4338 u103 103),(R u84 Z967 84),(R u84 Z967 84)⟩,⟨(R u29 Z1504 29),Z5292,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u45 (R u14 Z2336 14) 45),Z6482,(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩⟩,⟨⟨(R Z349 u103 103),Z3593,Z7679,(R Z349 u103 103)⟩,⟨Z1128,(R Z4631 u103 103),Z1128,Z1128⟩,⟨(R u100 Z1750 100),Z5570,(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R u113 Z2552 113),Z6771,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z488,Z3801,Z488,Z488⟩,⟨Z1230,Z4838,Z1230,Z1230⟩,⟨Z1971,(R Z5823 u103 103),Z1971,Z1971⟩,⟨(R u56 Z2791 56),(R Z7000 u64 64),(R u56 Z2791 56),(R u56 Z2791 56)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3197,Z7327,(R u1 Z44 1)⟩,⟨(R Z771 u80 80),Z4096,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1414,(R Z5034 u103 103),Z1414,Z1414⟩,⟨(R u108 Z2219 108),Z6238,(R u108 Z2219 108),(R u108 Z2219 108)⟩⟩,⟨⟨(R u65 Z239 65),Z3456,Z7554,(R u65 Z239 65)⟩,⟨(R u84 Z1023 84),Z4403,(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨(R u29 Z1555 29),Z5436,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 Z2395 45),Z6550,(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨Z365,Z3641,Z7730,Z365⟩,⟨Z1146,Z4736,Z1146,Z1146⟩,⟨(R u100 Z1847 100),(R Z5627 u103 103),(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R u113 Z2602 113),Z6824,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z522,Z3864,Z522,Z522⟩,⟨(R u93 Z1299 93),Z4874,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z1996,Z5954,Z1996,Z1996⟩,⟨(R (R u56 Z2861 56) u64 64),Z7089,(R (R u56 Z2861 56) u64 64),(R (R u56 Z2861 56) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R u127 (R Z3260 u125 125) 127),Z7390,(R u1 Z91 1)⟩,⟨(R u16 (R u14 Z792 14) 16),Z4202,(R u16 (R u14 Z792 14) 16),(R u16 (R u14 Z792 14) 16)⟩,⟨(R u84 Z1447 84),Z5224,(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨(R u108 Z2281 108),Z6370,(R u108 Z2281 108),(R u108 Z2281 108)⟩⟩,⟨⟨Z285,Z3500,Z7623,Z285⟩,⟨(R u84 Z1039 84),Z4496,(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨(R u16 Z1612 16),Z5489,(R u16 Z1612 16),(R u16 Z1612 16)⟩,⟨(R u49 Z2490 49),Z6618,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z391,Z3686,Z7789,Z391⟩,⟨Z1173,Z4775,Z1173,Z1173⟩,⟨(R u100 Z1867 100),Z5678,(R u100 Z1867 100),(R u100 Z1867 100)⟩,⟨Z2705,Z6874,Z2705,Z2705⟩⟩,⟨⟨Z548,Z3983,Z548,Z548⟩,⟨Z1337,(R Z4929 u103 103),Z1337,Z1337⟩,⟨(R u100 Z2067 100),Z6018,(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨Z2956,Z7204,Z2956,Z2956⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3331,Z7507,(R u65 Z129 65)⟩,⟨Z908,Z4233,Z908,Z908⟩,⟨(R u29 (R Z1483 u13 13) 29),Z5252,(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨(R u109 Z2315 109),Z6434,(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨Z316,Z3547,Z7652,Z316⟩,⟨Z1101,Z4536,Z1101,Z1101⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5533,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2517 113),Z6694,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u65 Z446 65),Z3737,(R Z7847 u64 64),(R u65 Z446 65)⟩,⟨Z1198,Z4813,Z1198,Z1198⟩,⟨Z1946,(R Z5726 u103 103),Z1946,Z1946⟩,⟨(R u56 Z2750 56),Z6951,(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨(R u16 Z570 16),(R Z4020 u103 103),(R u16 Z570 16),(R u16 Z570 16)⟩,⟨Z1360,Z4968,Z1360,Z1360⟩,⟨Z2145,Z6086,Z2145,Z2145⟩,⟨(R Z2998 u124 124),(R Z7237 u64 64),(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3015,Z7245,(R u1 Z4 1)⟩,⟨Z579,Z4031,Z579,Z579⟩,⟨Z1374,Z4974,Z1374,Z1374⟩,⟨(R Z2159 u44 44),Z6114,(R Z2159 u44 44),(R Z2159 u44 44)⟩⟩,⟨⟨(R Z163 u36 36),Z3341,Z7512,(R Z163 u36 36)⟩,⟨(R u84 Z924 84),Z4247,(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R u93 Z1489 93),Z5261,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2322 109),Z6450,(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨Z323,Z3570,Z7661,Z323⟩,⟨Z1114,(R Z4591 u103 103),Z1114,Z1114⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5540,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2523 49),Z6719,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u14 Z460 14),Z3758,(R u14 Z460 14),(R u14 Z460 14)⟩,⟨(R u56 Z1205 56),Z4819,(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨Z1956,Z5736,Z1956,Z1956⟩,⟨Z2777,Z6957,Z2777,Z2777⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u45 (R u29 Z3115 29) 45),Z7307,(R u65 Z31 65)⟩,⟨(R u16 (R u14 Z682 14) 16),Z4077,(R u16 (R u14 Z682 14) 16),(R u16 (R u14 Z682 14) 16)⟩,⟨Z1402,Z5005,Z1402,Z1402⟩,⟨Z2189,Z6186,Z2189,Z2189⟩⟩,⟨⟨(R u100 Z185 100),Z3395,Z7536,(R u100 Z185 100)⟩,⟨(R u84 Z972 84),Z4352,(R u84 Z972 84),(R u84 Z972 84)⟩,⟨(R u29 Z1509 29),Z5305,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2357 109),Z6502,(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨Z354,Z3614,Z7693,Z354⟩,⟨Z1135,Z4656,Z1135,Z1135⟩,⟨Z1765,Z5592,Z1765,Z1765⟩,⟨(R u113 Z2557 113),Z6802,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z501,Z3829,Z501,Z501⟩,⟨(R u84 Z1239 84),Z4844,(R u84 Z1239 84),(R u84 Z1239 84)⟩,⟨Z1976,Z5875,Z1976,Z1976⟩,⟨(R (R Z2836 u103 103) u120 120),Z7027,(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z3206 u125 125),Z7345,(R u65 Z65 65)⟩,⟨(R u16 (R u14 Z779 14) 16),Z4103,(R u16 (R u14 Z779 14) 16),(R u16 (R u14 Z779 14) 16)⟩,⟨(R u60 Z1423 60),Z5049,(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨Z2230,Z6258,Z2230,Z2230⟩⟩,⟨⟨Z257,Z3464,Z7559,Z257⟩,⟨(R u84 Z1028 84),Z4436,(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨(R u93 Z1580 93),Z5455,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u127 (R u109 Z2420 109) 127),Z6570,(R u127 (R u109 Z2420 109) 127),(R u127 (R u109 Z2420 109) 127)⟩⟩,⟨⟨(R u16 Z370 16),Z3649,(R Z7747 u64 64),(R u16 Z370 16)⟩,⟨Z1154,Z4742,Z1154,Z1154⟩,⟨(R u108 (R u100 Z1853 100) 108),Z5641,(R u108 (R u100 Z1853 100) 108),(R u108 (R u100 Z1853 100) 108)⟩,⟨(R u113 Z2613 113),Z6834,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z531,Z3875,Z531,Z531⟩,⟨Z1311,Z4883,Z1311,Z1311⟩,⟨Z2030,Z5978,Z2030,Z2030⟩,⟨Z2893,(R Z7117 u64 64),Z2893,Z2893⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u127 Z3300 127),Z7492,(R u1 Z102 1)⟩,⟨(R u16 Z802 16),Z4210,(R u16 Z802 16),(R u16 Z802 16)⟩,⟨(R Z1462 u124 124),Z5230,(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u45 Z2298 45),Z6390,(R u45 Z2298 45),(R u45 Z2298 45)⟩⟩,⟨⟨(R Z295 u78 78),Z3527,Z7633,(R Z295 u78 78)⟩,⟨(R u29 Z1056 29),(R Z4523 u103 103),(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1643,Z5510,Z1643,Z1643⟩,⟨(R u113 Z2506 113),Z6662,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R Z403 u80 80),Z3708,Z7808,(R Z403 u80 80)⟩,⟨Z1182,Z4782,Z1182,Z1182⟩,⟨(R u109 Z1906 109),Z5688,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2720 113),Z6881,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z557,Z3996,Z557,Z557⟩,⟨Z1347,Z4952,Z1347,Z1347⟩,⟨Z2083,Z6038,Z2083,Z2083⟩,⟨Z2978,Z7212,Z2978,Z2978⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u127 Z3043 127),Z7257,(R u65 Z19 65)⟩,⟨(R u108 Z595 108),Z4044,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨Z1382,Z4982,Z1382,Z1382⟩,⟨(R u108 Z2164 108),Z6130,(R u108 Z2164 108),(R u108 Z2164 108)⟩⟩,⟨⟨(R (R Z167 u20 20) u36 36),Z3355,Z7517,(R (R Z167 u20 20) u36 36)⟩,⟨Z934,Z4318,Z934,Z934⟩,⟨(R u93 Z1494 93),(R Z5277 u103 103),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨Z2329,Z6458,Z2329,Z2329⟩⟩,⟨⟨Z331,Z3577,Z7665,Z331⟩,⟨Z1119,Z4603,Z1119,Z1119⟩,⟨Z1729,Z5554,Z1729,Z1729⟩,⟨(R u49 Z2528 49),Z6756,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u14 Z471 14),Z3762,(R u14 Z471 14),(R u14 Z471 14)⟩,⟨Z1215,Z4827,Z1215,Z1215⟩,⟨Z1963,(R Z5791 u103 103),Z1963,Z1963⟩,⟨(R Z2781 u120 120),Z6977,(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z3179 u64 64),Z7312,(R u1 Z36 1)⟩,⟨(R u14 Z688 14),Z4087,(R u14 Z688 14),(R u14 Z688 14)⟩,⟨Z1407,(R Z5021 u103 103),Z1407,Z1407⟩,⟨(R Z2211 u44 44),Z6202,(R Z2211 u44 44),(R Z2211 u44 44)⟩⟩,⟨⟨(R u1 Z195 1),Z3422,Z7541,(R u1 Z195 1)⟩,⟨(R u84 Z1016 84),Z4378,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R u93 Z1530 93),(R Z5423 u103 103),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u109 Z2363 109),Z6523,(R u109 Z2363 109),(R u109 Z2363 109)⟩⟩,⟨⟨(R u16 Z358 16),Z3618,Z7707,(R u16 Z358 16)⟩,⟨Z1139,Z4675,Z1139,Z1139⟩,⟨(R Z1787 u36 36),Z5601,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u49 Z2578 49),Z6810,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R Z508 u78 78),Z3835,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1254,Z4852,Z1254,Z1254⟩,⟨Z1983,Z5903,Z1983,Z1983⟩,⟨(R u56 Z2846 56),Z7034,(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u127 Z3242 127),Z7362,(R u65 Z69 65)⟩,⟨(R u16 Z785 16),Z4115,(R u16 Z785 16),(R u16 Z785 16)⟩,⟨(R u60 Z1432 60),Z5213,(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u108 Z2269 108),Z6278,(R u108 Z2269 108),(R u108 Z2269 108)⟩⟩,⟨⟨(R u14 Z264 14),Z3471,(R Z7565 u64 64),(R u14 Z264 14)⟩,⟨(R u84 Z1032 84),Z4451,(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨(R u93 Z1590 93),Z5459,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u16 Z2450 16),Z6590,(R u16 Z2450 16),(R u16 Z2450 16)⟩⟩,⟨⟨Z376,Z3675,Z7763,Z376⟩,⟨Z1161,Z4746,Z1161,Z1161⟩,⟨(R u108 (R u100 Z1858 100) 108),Z5656,(R u108 (R u100 Z1858 100) 108),(R u108 (R u100 Z1858 100) 108)⟩,⟨(R u113 Z2617 113),Z6844,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z539,Z3879,Z539,Z539⟩,⟨Z1322,Z4896,Z1322,Z1322⟩,⟨(R u56 Z2038 56),Z5990,(R u56 Z2038 56),(R u56 Z2038 56)⟩,⟨(R u113 Z2928 113),Z7163,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3318,Z7499,(R u65 Z116 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4220,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1472 29),(R Z5239 u103 103),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u45 Z2303 45),Z6403,(R u45 Z2303 45),(R u45 Z2303 45)⟩⟩,⟨⟨(R Z299 u78 78),Z3534,Z7639,(R Z299 u78 78)⟩,⟨(R u93 Z1077 93),Z4528,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R Z1653 u80 80),Z5515,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u113 Z2510 113),Z6674,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u1 Z408 1),Z3718,(R Z7816 u64 64),(R u1 Z408 1)⟩,⟨Z1190,Z4802,Z1190,Z1190⟩,⟨Z1925,Z5700,Z1925,Z1925⟩,⟨(R u56 Z2737 56),Z6912,(R u56 Z2737 56),(R u56 Z2737 56)⟩⟩,⟨⟨Z562,Z4006,Z562,Z562⟩,⟨Z1353,(R Z4958 u103 103),Z1353,Z1353⟩,⟨(R u109 Z2115 109),Z6055,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2990,Z7228,Z2990,Z2990⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u60 Z3056 60),Z7268,(R u65 Z23 65)⟩,⟨Z605,Z4062,Z605,Z605⟩,⟨Z1390,Z4989,Z1390,Z1390⟩,⟨(R u108 Z2174 108),Z6150,(R u108 Z2174 108),(R u108 Z2174 108)⟩⟩,⟨⟨(R u84 Z175 84),Z3363,Z7522,(R u84 Z175 84)⟩,⟨(R Z957 u20 20),Z4328,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R u29 Z1501 29),(R Z5285 u103 103),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 (R u14 Z2333 14) 45),Z6475,(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩⟩,⟨⟨Z343,Z3586,Z7676,Z343⟩,⟨Z1124,Z4616,Z1124,Z1124⟩,⟨(R Z1735 u36 36),(R Z5564 u103 103),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u49 Z2532 49),Z6766,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u14 Z477 14),Z3767,(R u14 Z477 14),(R u14 Z477 14)⟩,⟨(R Z1222 u20 20),Z4832,(R Z1222 u20 20),(R Z1222 u20 20)⟩,⟨Z1968,Z5805,Z1968,Z1968⟩,⟨Z2785,(R Z6981 u64 64),Z2785,Z2785⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3183,Z7318,(R u1 Z41 1)⟩,⟨(R Z750 u13 13),(R Z4092 u103 103),(R Z750 u13 13),(R Z750 u13 13)⟩,⟨Z1411,Z5027,Z1411,Z1411⟩,⟨Z2215,Z6222,Z2215,Z2215⟩⟩,⟨⟨(R u65 Z227 65),Z3452,(R Z7545 u64 64),(R u65 Z227 65)⟩,⟨(R u84 Z1020 84),(R Z4392 u103 103),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R Z1552 u78 78),Z5431,(R Z1552 u78 78),(R Z1552 u78 78)⟩,⟨(R u45 Z2384 45),Z6534,(R u45 Z2384 45),(R u45 Z2384 45)⟩⟩,⟨⟨(R u16 Z362 16),Z3633,Z7723,(R u16 Z362 16)⟩,⟨Z1143,Z4703,Z1143,Z1143⟩,⟨(R Z1817 u103 103),(R Z5617 u103 103),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u49 Z2589 49),Z6820,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z512,Z3859,Z512,Z512⟩,⟨(R u93 Z1287 93),(R Z4868 u103 103),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z1990,Z5935,Z1990,Z1990⟩,⟨(R u56 Z2853 56),Z7084,(R u56 Z2853 56),(R u56 Z2853 56)⟩⟩⟩,⟨⟨⟨Z88,(R u127 Z3255 127),(R Z7376 u64 64),Z88⟩,⟨(R u16 (R u14 Z789 14) 16),Z4196,(R u16 (R u14 Z789 14) 16),(R u16 (R u14 Z789 14) 16)⟩,⟨Z1442,Z5217,Z1442,Z1442⟩,⟨(R u108 Z2275 108),Z6354,(R u108 Z2275 108),(R u108 Z2275 108)⟩⟩,⟨⟨Z276,Z3495,Z7593,Z276⟩,⟨(R u84 Z1036 84),Z4470,(R u84 Z1036 84),(R u84 Z1036 84)⟩,⟨(R u127 (R u93 Z1594 93) 127),(R Z5482 u103 103),(R u127 (R u93 Z1594 93) 127),(R u127 (R u93 Z1594 93) 127)⟩,⟨(R u108 Z2473 108),Z6610,(R u108 Z2473 108),(R u108 Z2473 108)⟩⟩,⟨⟨Z385,Z3682,Z7782,Z385⟩,⟨Z1170,Z4771,Z1170,Z1170⟩,⟨(R u108 (R u100 Z1862 100) 108),Z5673,(R u108 (R u100 Z1862 100) 108),(R u108 (R u100 Z1862 100) 108)⟩,⟨(R u100 (R u84 Z2670 84) 100),Z6858,(R u100 (R u84 Z2670 84) 100),(R u100 (R u84 Z2670 84) 100)⟩⟩,⟨⟨Z544,Z3975,Z544,Z544⟩,⟨Z1330,Z4925,Z1330,Z1330⟩,⟨(R u56 Z2046 56),Z6006,(R u56 Z2046 56),(R u56 Z2046 56)⟩,⟨(R Z2942 u125 125),Z7183,(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3325,Z7503,(R u65 Z126 65)⟩,⟨(R Z904 u20 20),Z4228,(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R u29 Z1477 29),Z5245,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2309 45),Z6418,(R u45 Z2309 45),(R u45 Z2309 45)⟩⟩,⟨⟨Z309,Z3540,Z7644,Z309⟩,⟨Z1095,Z4533,Z1095,Z1095⟩,⟨(R Z1657 u80 80),Z5526,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u113 Z2514 113),(R Z6686 u64 64),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3724,(R Z7841 u64 64),(R u65 Z434 65)⟩,⟨Z1195,Z4807,Z1195,Z1195⟩,⟨Z1940,Z5720,Z1940,Z1940⟩,⟨(R u56 Z2747 56),Z6947,(R u56 Z2747 56),(R u56 Z2747 56)⟩⟩,⟨⟨(R u16 Z566 16),Z4014,(R u16 Z566 16),(R u16 Z566 16)⟩,⟨Z1357,Z4964,Z1357,Z1357⟩,⟨Z2133,Z6070,Z2133,Z2133⟩,⟨(R Z2995 u124 124),Z7233,(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R u60 (R Z3075 u44 44) 60) u64 64),Z7285,(R u65 Z27 65)⟩,⟨(R Z612 u80 80),Z4070,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1395,Z4997,Z1395,Z1395⟩,⟨(R u108 Z2178 108),(R Z6166 u64 64),(R u108 Z2178 108),(R u108 Z2178 108)⟩⟩,⟨⟨(R u100 Z180 100),Z3373,Z7531,(R u100 Z180 100)⟩,⟨(R u84 Z968 84),(R Z4340 u103 103),(R u84 Z968 84),(R u84 Z968 84)⟩,⟨(R u29 Z1505 29),Z5293,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2337 45),Z6486,(R u45 Z2337 45),(R u45 Z2337 45)⟩⟩,⟨⟨(R Z350 u103 103),Z3594,Z7680,(R Z350 u103 103)⟩,⟨Z1131,(R Z4632 u103 103),Z1131,Z1131⟩,⟨(R u100 Z1751 100),Z5572,(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨(R u113 Z2553 113),Z6774,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z489,Z3823,Z489,Z489⟩,⟨(R u84 Z1232 84),Z4840,(R u84 Z1232 84),(R u84 Z1232 84)⟩,⟨Z1972,(R Z5830 u103 103),Z1972,Z1972⟩,⟨(R u56 Z2797 56),Z7010,(R u56 Z2797 56),(R u56 Z2797 56)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3198,Z7337,(R u1 Z45 1)⟩,⟨(R Z772 u80 80),Z4098,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1416,Z5037,Z1416,Z1416⟩,⟨(R u108 Z2220 108),Z6242,(R u108 Z2220 108),(R u108 Z2220 108)⟩⟩,⟨⟨Z244,Z3458,Z7555,Z244⟩,⟨(R u84 Z1024 84),Z4404,(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨(R u29 Z1556 29),Z5438,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u45 Z2397 45),Z6554,(R u45 Z2397 45),(R u45 Z2397 45)⟩⟩,⟨⟨Z366,Z3642,(R Z7731 u64 64),Z366⟩,⟨Z1147,Z4737,Z1147,Z1147⟩,⟨(R u100 Z1848 100),(R Z5630 u103 103),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u113 Z2603 113),Z6825,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z524,Z3866,Z524,Z524⟩,⟨Z1304,(R Z4876 u103 103),Z1304,Z1304⟩,⟨Z1999,Z5958,Z1999,Z1999⟩,⟨(R (R u56 Z2862 56) u64 64),Z7091,(R (R u56 Z2862 56) u64 64),(R (R u56 Z2862 56) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R u127 (R Z3261 u125 125) 127),(R Z7391 u64 64),(R u1 Z92 1)⟩,⟨(R u16 (R u14 Z793 14) 16),Z4203,(R u16 (R u14 Z793 14) 16),(R u16 (R u14 Z793 14) 16)⟩,⟨(R u84 Z1450 84),Z5226,(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R u108 (R u100 Z2283 100) 108),Z6371,(R u108 (R u100 Z2283 100) 108),(R u108 (R u100 Z2283 100) 108)⟩⟩,⟨⟨Z286,Z3501,Z7624,Z286⟩,⟨(R u84 Z1040 84),Z4518,(R u84 Z1040 84),(R u84 Z1040 84)⟩,⟨(R u16 Z1620 16),Z5494,(R u16 Z1620 16),(R u16 Z1620 16)⟩,⟨(R u49 Z2493 49),Z6622,(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨Z395,Z3688,(R Z7790 u64 64),Z395⟩,⟨Z1174,(R Z4776 u103 103),Z1174,Z1174⟩,⟨Z1871,(R Z5680 u103 103),Z1871,Z1871⟩,⟨(R u113 Z2708 113),Z6875,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z550,Z3984,Z550,Z550⟩,⟨Z1342,Z4930,Z1342,Z1342⟩,⟨(R u100 Z2069 100),Z6022,(R u100 Z2069 100),(R u100 Z2069 100)⟩,⟨(R u60 Z2958 60),Z7206,(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3333,Z7508,(R u65 Z130 65)⟩,⟨(R u84 Z920 84),Z4234,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R u93 Z1484 93),Z5253,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2317 109),Z6438,(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨Z319,Z3550,Z7654,Z319⟩,⟨Z1107,Z4545,Z1107,Z1107⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5534 u103 103),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2518 113),(R Z6698 u64 64),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u65 Z447 65),Z3738,(R Z7848 u64 64),(R u65 Z447 65)⟩,⟨Z1199,Z4814,Z1199,Z1199⟩,⟨Z1948,(R Z5727 u103 103),Z1948,Z1948⟩,⟨Z2754,Z6953,Z2754,Z2754⟩⟩,⟨⟨(R u16 Z571 16),Z4023,(R u16 Z571 16),(R u16 Z571 16)⟩,⟨Z1362,Z4970,Z1362,Z1362⟩,⟨Z2154,Z6094,Z2154,Z2154⟩,⟨Z2999,Z7240,Z2999,Z2999⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u127 Z3037 127),Z7246,(R u1 Z5 1)⟩,⟨(R u16 Z582 16),Z4032,(R u16 Z582 16),(R u16 Z582 16)⟩,⟨Z1377,Z4977,Z1377,Z1377⟩,⟨(R Z2160 u44 44),Z6118,(R Z2160 u44 44),(R Z2160 u44 44)⟩⟩,⟨⟨(R (R Z164 u20 20) u36 36),Z3351,Z7513,(R (R Z164 u20 20) u36 36)⟩,⟨Z926,Z4248,Z926,Z926⟩,⟨(R u93 Z1490 93),Z5262,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2324 109),Z6451,(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨Z325,Z3572,Z7662,Z325⟩,⟨Z1116,(R Z4592 u103 103),Z1116,Z1116⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5551 u103 103),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2524 49),Z6723,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u14 Z465 14),Z3759,(R u14 Z465 14),(R u14 Z465 14)⟩,⟨Z1209,Z4820,Z1209,Z1209⟩,⟨Z1957,Z5738,Z1957,Z1957⟩,⟨Z2778,(R Z6958 u64 64),Z2778,Z2778⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u45 (R u29 Z3124 29) 45),Z7308,(R u65 Z32 65)⟩,⟨(R u16 (R u14 Z684 14) 16),Z4078,(R u16 (R u14 Z684 14) 16),(R u16 (R u14 Z684 14) 16)⟩,⟨Z1403,Z5006,Z1403,Z1403⟩,⟨Z2204,Z6190,Z2204,Z2204⟩⟩,⟨⟨(R u100 (R u84 Z186 84) 100),Z3403,Z7537,(R u100 (R u84 Z186 84) 100)⟩,⟨Z979,Z4362,Z979,Z979⟩,⟨(R u29 (R u14 Z1510 14) 29),Z5419,(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,⟨(R u109 Z2358 109),Z6510,(R u109 Z2358 109),(R u109 Z2358 109)⟩⟩,⟨⟨(R u16 Z355 16),Z3615,Z7695,(R u16 Z355 16)⟩,⟨Z1136,Z4666,Z1136,Z1136⟩,⟨Z1782,Z5593,Z1782,Z1782⟩,⟨(R u113 Z2558 113),(R Z6805 u64 64),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z505,Z3830,Z505,Z505⟩,⟨Z1241,Z4847,Z1241,Z1241⟩,⟨Z1978,Z5879,Z1978,Z1978⟩,⟨(R u56 Z2841 56),Z7028,(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z3207 u125 125),Z7348,(R u65 Z66 65)⟩,⟨(R u16 (R u14 Z780 14) 16),Z4104,(R u16 (R u14 Z780 14) 16),(R u16 (R u14 Z780 14) 16)⟩,⟨Z1425,Z5208,Z1425,Z1425⟩,⟨Z2231,Z6262,Z2231,Z2231⟩⟩,⟨⟨(R u14 Z261 14),Z3465,(R Z7560 u64 64),(R u14 Z261 14)⟩,⟨(R u84 Z1029 84),Z4442,(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨(R u93 Z1581 93),(R Z5456 u103 103),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u109 Z2421 109),Z6578,(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨(R u16 Z371 16),Z3651,Z7759,(R u16 Z371 16)⟩,⟨Z1155,(R Z4743 u103 103),Z1155,Z1155⟩,⟨(R u108 (R u100 Z1855 100) 108),Z5645,(R u108 (R u100 Z1855 100) 108),(R u108 (R u100 Z1855 100) 108)⟩,⟨(R u113 Z2614 113),Z6835,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z533,Z3876,Z533,Z533⟩,⟨Z1315,Z4887,Z1315,Z1315⟩,⟨Z2032,Z5982,Z2032,Z2032⟩,⟨Z2916,(R Z7144 u64 64),Z2916,Z2916⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3306,Z7493,(R u1 Z103 1)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4211,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1468 29),Z5233,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2299 45),Z6394,(R u45 Z2299 45),(R u45 Z2299 45)⟩⟩,⟨⟨Z296,Z3528,Z7635,Z296⟩,⟨(R u29 Z1057 29),(R Z4524 u103 103),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1645,Z5512,Z1645,Z1645⟩,⟨(R u113 Z2507 113),Z6666,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R Z404 u80 80),Z3710,Z7809,(R Z404 u80 80)⟩,⟨Z1184,Z4799,Z1184,Z1184⟩,⟨(R u109 Z1917 109),Z5691,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u113 Z2726 113),Z6889,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z559,Z3998,Z559,Z559⟩,⟨Z1348,Z4953,Z1348,Z1348⟩,⟨(R u45 Z2084 45),Z6046,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2979,(R Z7214 u64 64),Z2979,Z2979⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u127 Z3044 127),Z7262,(R u65 Z20 65)⟩,⟨Z599,Z4054,Z599,Z599⟩,⟨Z1383,(R Z4983 u103 103),Z1383,Z1383⟩,⟨(R u108 Z2165 108),Z6134,(R u108 Z2165 108),(R u108 Z2165 108)⟩⟩,⟨⟨Z172,Z3357,Z7518,Z172⟩,⟨Z936,Z4322,Z936,Z936⟩,⟨(R u93 Z1496 93),Z5278,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2330 45),Z6462,(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨Z332,Z3578,(R Z7666 u64 64),Z332⟩,⟨Z1120,Z4604,Z1120,Z1120⟩,⟨Z1730,Z5557,Z1730,Z1730⟩,⟨(R u49 Z2529 49),Z6759,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u14 Z472 14),Z3763,(R u14 Z472 14),(R u14 Z472 14)⟩,⟨(R u56 Z1216 56),Z4829,(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨Z1965,Z5796,Z1965,Z1965⟩,⟨(R Z2782 u120 120),Z6978,(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z3180 u64 64),Z7314,(R u1 Z37 1)⟩,⟨(R u14 (R Z696 u13 13) 14),Z4088,(R u14 (R Z696 u13 13) 14),(R u14 (R Z696 u13 13) 14)⟩,⟨Z1408,Z5022,Z1408,Z1408⟩,⟨(R Z2212 u44 44),Z6210,(R Z2212 u44 44),(R Z2212 u44 44)⟩⟩,⟨⟨(R Z218 u13 13),Z3427,Z7542,(R Z218 u13 13)⟩,⟨(R u84 Z1017 84),Z4386,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u93 Z1531 93),Z5424,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R Z2381 u78 78),Z6526,(R Z2381 u78 78),(R Z2381 u78 78)⟩⟩,⟨⟨Z359,Z3619,Z7708,Z359⟩,⟨Z1140,Z4676,Z1140,Z1140⟩,⟨(R Z1788 u36 36),Z5602,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u49 Z2579 49),Z6814,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z509,Z3837,Z509,Z509⟩,⟨(R u29 Z1255 29),Z4853,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1984,Z5907,Z1984,Z1984⟩,⟨(R u56 Z2847 56),Z7054,(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R u127 Z3243 127),(R Z7369 u64 64),(R u65 Z70 65)⟩,⟨(R u16 Z786 16),Z4116,(R u16 Z786 16),(R u16 Z786 16)⟩,⟨(R Z1434 u20 20),(R Z5214 u103 103),(R Z1434 u20 20),(R Z1434 u20 20)⟩,⟨(R u108 (R u100 Z2270 100) 108),Z6282,(R u108 (R u100 Z2270 100) 108),(R u108 (R u100 Z2270 100) 108)⟩⟩,⟨⟨(R u14 Z265 14),Z3488,Z7574,(R u14 Z265 14)⟩,⟨(R u84 Z1033 84),Z4452,(R u84 Z1033 84),(R u84 Z1033 84)⟩,⟨(R u93 Z1591 93),Z5462,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R (R Z2456 u44 44) u64 64),Z6594,(R (R Z2456 u44 44) u64 64),(R (R Z2456 u44 44) u64 64)⟩⟩,⟨⟨Z380,Z3677,(R Z7765 u64 64),Z380⟩,⟨Z1165,Z4749,Z1165,Z1165⟩,⟨(R u108 (R u100 Z1859 100) 108),Z5657,(R u108 (R u100 Z1859 100) 108),(R u108 (R u100 Z1859 100) 108)⟩,⟨Z2628,Z6848,Z2628,Z2628⟩⟩,⟨⟨Z541,Z3881,Z541,Z541⟩,⟨Z1327,Z4922,Z1327,Z1327⟩,⟨Z2039,Z5994,Z2039,Z2039⟩,⟨(R u113 Z2933 113),Z7165,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3319,(R Z7500 u64 64),(R u65 Z117 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R Z4222 u103 103),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1473 29),Z5240,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2304 45),Z6406,(R u45 Z2304 45),(R u45 Z2304 45)⟩⟩,⟨⟨Z300,Z3536,Z7640,Z300⟩,⟨(R u93 Z1082 93),Z4530,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1654,Z5516,Z1654,Z1654⟩,⟨(R u113 Z2511 113),Z6678,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u1 Z414 1),Z3719,Z7833,(R u1 Z414 1)⟩,⟨Z1192,Z4804,Z1192,Z1192⟩,⟨Z1931,(R Z5717 u103 103),Z1931,Z1931⟩,⟨(R u56 Z2738 56),Z6914,(R u56 Z2738 56),(R u56 Z2738 56)⟩⟩,⟨⟨Z563,Z4007,Z563,Z563⟩,⟨Z1354,Z4959,Z1354,Z1354⟩,⟨(R u109 Z2121 109),Z6058,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2991,Z7229,Z2991,Z2991⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u60 Z3061 60),Z7269,(R u65 Z24 65)⟩,⟨(R u108 Z606 108),Z4064,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨Z1391,Z4991,Z1391,Z1391⟩,⟨(R u108 Z2175 108),Z6154,(R u108 Z2175 108),(R u108 Z2175 108)⟩⟩,⟨⟨(R u100 (R u84 Z177 84) 100),Z3365,Z7523,(R u100 (R u84 Z177 84) 100)⟩,⟨(R Z959 u20 20),Z4334,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R u29 Z1502 29),(R Z5286 u103 103),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2334 45),Z6478,(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨Z347,Z3589,(R Z7677 u64 64),Z347⟩,⟨Z1125,(R Z4623 u103 103),Z1125,Z1125⟩,⟨(R Z1736 u36 36),Z5566,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u113 Z2549 113),Z6767,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u14 Z478 14),Z3773,(R u14 Z478 14),(R u14 Z478 14)⟩,⟨(R u84 Z1228 84),Z4833,(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨Z1969,Z5809,Z1969,Z1969⟩,⟨(R Z2786 u120 120),Z6987,(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3195,(R Z7319 u64 64),(R u1 Z42 1)⟩,⟨Z767,Z4094,Z767,Z767⟩,⟨Z1412,(R Z5030 u103 103),Z1412,Z1412⟩,⟨(R u108 Z2217 108),(R Z6230 u64 64),(R u108 Z2217 108),(R u108 Z2217 108)⟩⟩,⟨⟨(R u65 Z232 65),Z3454,Z7552,(R u65 Z232 65)⟩,⟨(R u84 Z1021 84),Z4395,(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨Z1553,Z5434,Z1553,Z1553⟩,⟨(R u45 Z2386 45),Z6538,(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨Z363,Z3635,Z7725,Z363⟩,⟨Z1144,Z4704,Z1144,Z1144⟩,⟨(R u100 Z1845 100),Z5620,(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨(R u49 Z2590 49),Z6821,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z518,Z3860,Z518,Z518⟩,⟨(R u93 Z1292 93),Z4869,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z1994,Z5939,Z1994,Z1994⟩,⟨(R u56 Z2856 56),Z7086,(R u56 Z2856 56),(R u56 Z2856 56)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R u127 (R Z3258 u125 125) 127),Z7383,(R u1 Z89 1)⟩,⟨(R u16 (R u14 Z790 14) 16),Z4198,(R u16 (R u14 Z790 14) 16),(R u16 (R u14 Z790 14) 16)⟩,⟨(R u84 Z1444 84),Z5220,(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R u108 (R u100 Z2277 100) 108),Z6362,(R u108 (R u100 Z2277 100) 108),(R u108 (R u100 Z2277 100) 108)⟩⟩,⟨⟨Z277,Z3496,Z7599,Z277⟩,⟨(R u84 Z1037 84),Z4494,(R u84 Z1037 84),(R u84 Z1037 84)⟩,⟨(R u127 (R u93 Z1595 93) 127),(R Z5483 u103 103),(R u127 (R u93 Z1595 93) 127),(R u127 (R u93 Z1595 93) 127)⟩,⟨(R u108 Z2478 108),Z6614,(R u108 Z2478 108),(R u108 Z2478 108)⟩⟩,⟨⟨Z386,Z3683,Z7787,Z386⟩,⟨Z1171,Z4772,Z1171,Z1171⟩,⟨(R u100 Z1863 100),Z5674,(R u100 Z1863 100),(R u100 Z1863 100)⟩,⟨Z2681,Z6859,Z2681,Z2681⟩⟩,⟨⟨Z545,Z3976,Z545,Z545⟩,⟨Z1333,Z4926,Z1333,Z1333⟩,⟨(R u56 Z2050 56),Z6010,(R u56 Z2050 56),(R u56 Z2050 56)⟩,⟨Z2946,Z7185,Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3327,Z7504,(R u65 Z127 65)⟩,⟨(R Z906 u20 20),Z4231,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u29 Z1479 29),Z5247,(R u29 Z1479 29),(R u29 Z1479 29)⟩,⟨(R u45 (R Z2312 u13 13) 45),Z6426,(R u45 (R Z2312 u13 13) 45),(R u45 (R Z2312 u13 13) 45)⟩⟩,⟨⟨Z310,Z3542,Z7648,Z310⟩,⟨Z1096,Z4534,Z1096,Z1096⟩,⟨(R Z1658 u80 80),Z5527,(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u113 Z2515 113),(R Z6687 u64 64),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3733,Z7844,(R u65 Z440 65)⟩,⟨Z1196,Z4808,Z1196,Z1196⟩,⟨Z1943,Z5723,Z1943,Z1943⟩,⟨(R u56 Z2748 56),Z6948,(R u56 Z2748 56),(R u56 Z2748 56)⟩⟩,⟨⟨Z567,Z4016,Z567,Z567⟩,⟨Z1358,Z4966,Z1358,Z1358⟩,⟨Z2136,Z6078,Z2136,Z2136⟩,⟨(R Z2996 u124 124),Z7234,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u60 (R Z3076 u44 44) 60),(R Z7286 u64 64),(R u65 Z28 65)⟩,⟨(R u109 (R u93 Z660 93) 109),Z4071,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1396,Z5000,Z1396,Z1396⟩,⟨Z2181,Z6170,Z2181,Z2181⟩⟩,⟨⟨(R u84 Z181 84),Z3375,Z7533,(R u84 Z181 84)⟩,⟨(R u84 Z969 84),Z4344,(R u84 Z969 84),(R u84 Z969 84)⟩,⟨(R u29 (R u14 Z1506 14) 29),Z5296,(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨(R u45 (R u14 Z2338 14) 45),(R Z6490 u64 64),(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩⟩,⟨⟨(R Z351 u103 103),Z3595,(R Z7681 u64 64),(R Z351 u103 103)⟩,⟨Z1132,(R Z4643 u103 103),Z1132,Z1132⟩,⟨(R u100 Z1753 100),Z5575,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u113 Z2554 113),(R Z6778 u64 64),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z495,Z3826,Z495,Z495⟩,⟨(R u84 Z1233 84),(R Z4841 u103 103),(R u84 Z1233 84),(R u84 Z1233 84)⟩,⟨Z1973,Z5841,Z1973,Z1973⟩,⟨Z2803,Z7011,Z2803,Z2803⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3199,Z7338,(R u65 Z62 65)⟩,⟨(R Z773 u80 80),Z4099,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u60 Z1417 60),Z5040,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u108 Z2223 108),Z6246,(R u108 Z2223 108),(R u108 Z2223 108)⟩⟩,⟨⟨Z247,Z3460,(R Z7556 u64 64),Z247⟩,⟨(R u84 Z1025 84),Z4422,(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨(R u29 Z1564 29),Z5441,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2409 109),Z6558,(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨(R u16 Z367 16),Z3644,Z7737,(R u16 Z367 16)⟩,⟨Z1148,Z4738,Z1148,Z1148⟩,⟨(R u108 (R u100 Z1849 100) 108),Z5632,(R u108 (R u100 Z1849 100) 108),(R u108 (R u100 Z1849 100) 108)⟩,⟨(R u113 Z2604 113),Z6826,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z525,Z3868,Z525,Z525⟩,⟨Z1307,(R Z4877 u103 103),Z1307,Z1307⟩,⟨Z2000,Z5962,Z2000,Z2000⟩,⟨(R (R u56 Z2864 56) u64 64),Z7093,(R (R u56 Z2864 56) u64 64),(R (R u56 Z2864 56) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u127 (R Z3263 u125 125) 127),Z7489,(R u1 Z99 1)⟩,⟨(R u16 Z794 16),Z4206,(R u16 Z794 16),(R u16 Z794 16)⟩,⟨Z1451,(R Z5227 u103 103),Z1451,Z1451⟩,⟨(R u108 (R u100 Z2286 100) 108),Z6378,(R u108 (R u100 Z2286 100) 108),(R u108 (R u100 Z2286 100) 108)⟩⟩,⟨⟨Z289,Z3503,Z7625,Z289⟩,⟨(R u84 Z1041 84),Z4519,(R u84 Z1041 84),(R u84 Z1041 84)⟩,⟨(R u16 Z1623 16),Z5497,(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R u49 Z2494 49),(R Z6626 u64 64),(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨(R Z400 u80 80),Z3689,(R Z7793 u64 64),(R Z400 u80 80)⟩,⟨Z1177,Z4777,Z1177,Z1177⟩,⟨(R u45 Z1873 45),(R Z5682 u103 103),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u113 Z2713 113),Z6876,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z551,Z3990,Z551,Z551⟩,⟨Z1343,Z4931,Z1343,Z1343⟩,⟨Z2071,(R Z6026 u64 64),Z2071,Z2071⟩,⟨(R u60 Z2959 60),Z7207,(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩⟩,⟨⟨⟨Z139,Z3335,Z7509,Z139⟩,⟨(R u84 Z921 84),Z4235,(R u84 Z921 84),(R u84 Z921 84)⟩,⟨(R u93 Z1485 93),Z5256,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2318 109),Z6442,(R u109 Z2318 109),(R u109 Z2318 109)⟩⟩,⟨⟨Z320,Z3563,Z7655,Z320⟩,⟨Z1108,Z4546,Z1108,Z1108⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5535,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2519 113),Z6702,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u65 Z452 65),Z3739,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1201,Z4815,Z1201,Z1201⟩,⟨Z1949,(R Z5730 u103 103),Z1949,Z1949⟩,⟨Z2768,Z6954,Z2768,Z2768⟩⟩,⟨⟨Z573,Z4024,Z573,Z573⟩,⟨Z1368,(R Z4971 u103 103),Z1368,Z1368⟩,⟨Z2156,(R Z6098 u64 64),Z2156,Z2156⟩,⟨(R u60 Z3002 60),Z7242,(R u60 Z3002 60),(R u60 Z3002 60)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R u127 Z3038 127),Z7254,(R u1 Z8 1)⟩,⟨(R Z589 u44 44),Z4042,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1380,Z4979,Z1380,Z1380⟩,⟨Z2161,Z6122,Z2161,Z2161⟩⟩,⟨⟨(R (R Z165 u20 20) u36 36),Z3352,Z7514,(R (R Z165 u20 20) u36 36)⟩,⟨Z927,Z4314,Z927,Z927⟩,⟨(R u93 Z1491 93),Z5263,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2326 109),Z6454,(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨Z328,Z3574,Z7663,Z328⟩,⟨Z1117,Z4596,Z1117,Z1117⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5552,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2525 49),Z6726,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u14 Z466 14),Z3760,(R u14 Z466 14),(R u14 Z466 14)⟩,⟨(R u56 Z1210 56),Z4821,(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨Z1960,Z5741,Z1960,Z1960⟩,⟨Z2779,Z6971,Z2779,Z2779⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u45 (R u29 Z3125 29) 45),Z7309,(R u65 Z34 65)⟩,⟨(R u16 (R u14 Z685 14) 16),Z4079,(R u16 (R u14 Z685 14) 16),(R u16 (R u14 Z685 14) 16)⟩,⟨Z1404,Z5007,Z1404,Z1404⟩,⟨Z2209,Z6194,Z2209,Z2209⟩⟩,⟨⟨(R u100 (R u84 Z187 84) 100),Z3405,(R Z7538 u64 64),(R u100 (R u84 Z187 84) 100)⟩,⟨Z980,Z4364,Z980,Z980⟩,⟨(R u93 Z1527 93),Z5420,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2360 109),Z6514,(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨Z356,Z3616,Z7703,Z356⟩,⟨Z1137,Z4667,Z1137,Z1137⟩,⟨Z1783,Z5596,Z1783,Z1783⟩,⟨Z2575,Z6806,Z2575,Z2575⟩⟩,⟨⟨(R Z506 u78 78),Z3832,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R u84 Z1244 84),Z4850,(R u84 Z1244 84),(R u84 Z1244 84)⟩,⟨Z1981,Z5883,Z1981,Z1981⟩,⟨(R u56 Z2843 56),Z7029,(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z3208 u125 125),Z7350,(R u65 Z67 65)⟩,⟨(R u16 (R u14 Z781 14) 16),Z4113,(R u16 (R u14 Z781 14) 16),(R u16 (R u14 Z781 14) 16)⟩,⟨(R u60 Z1426 60),Z5209,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨Z2235,Z6270,Z2235,Z2235⟩⟩,⟨⟨(R u14 Z262 14),Z3467,Z7561,(R u14 Z262 14)⟩,⟨(R u84 Z1030 84),Z4444,(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨(R u93 Z1582 93),Z5457,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u127 (R u109 Z2424 109) 127),Z6582,(R u127 (R u109 Z2424 109) 127),(R u127 (R u109 Z2424 109) 127)⟩⟩,⟨⟨Z372,Z3671,Z7761,Z372⟩,⟨Z1158,Z4744,Z1158,Z1158⟩,⟨(R u100 Z1856 100),Z5654,(R u100 Z1856 100),(R u100 Z1856 100)⟩,⟨(R u113 Z2615 113),Z6837,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z534,Z3877,Z534,Z534⟩,⟨Z1316,Z4889,Z1316,Z1316⟩,⟨(R u56 Z2033 56),Z5983,(R u56 Z2033 56),(R u56 Z2033 56)⟩,⟨(R u113 Z2921 113),Z7148,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z3316 u120 120) u124 124),Z7495,(R u1 Z104 1)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4212,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1469 29),Z5236,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u45 Z2300 45),(R Z6398 u64 64),(R u45 Z2300 45),(R u45 Z2300 45)⟩⟩,⟨⟨(R Z297 u78 78),Z3531,Z7637,(R Z297 u78 78)⟩,⟨(R u93 Z1070 93),Z4526,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1647,(R Z5513 u103 103),Z1647,Z1647⟩,⟨(R u113 Z2508 113),Z6667,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R Z405 u80 80),Z3715,Z7810,(R Z405 u80 80)⟩,⟨Z1186,Z4800,Z1186,Z1186⟩,⟨(R Z1920 u103 103),Z5693,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R Z2731 u125 125),Z6893,(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨Z560,Z4002,Z560,Z560⟩,⟨Z1349,Z4955,Z1349,Z1349⟩,⟨(R u45 Z2089 45),Z6050,(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨Z2982,Z7224,Z2982,Z2982⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z3049 u124 124),(R Z7264 u64 64),(R u65 Z21 65)⟩,⟨(R u108 Z600 108),Z4055,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨Z1386,Z4984,Z1386,Z1386⟩,⟨(R u108 Z2166 108),Z6138,(R u108 Z2166 108),(R u108 Z2166 108)⟩⟩,⟨⟨(R u84 Z173 84),Z3359,Z7520,(R u84 Z173 84)⟩,⟨Z953,Z4326,Z953,Z953⟩,⟨(R (R u93 Z1499 93) u125 125),Z5280,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u45 Z2331 45),Z6470,(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨Z334,Z3579,Z7673,Z334⟩,⟨Z1121,Z4614,Z1121,Z1121⟩,⟨(R Z1733 u36 36),(R Z5559 u103 103),(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨(R u49 Z2530 49),Z6761,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z475,Z3764,Z475,Z475⟩,⟨(R u56 Z1217 56),(R Z4830 u103 103),(R u56 Z1217 56),(R u56 Z1217 56)⟩,⟨Z1966,Z5800,Z1966,Z1966⟩,⟨(R Z2783 u120 120),Z6979,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z3181 u64 64),Z7315,(R u1 Z38 1)⟩,⟨Z724,(R Z4090 u103 103),Z724,Z724⟩,⟨Z1409,Z5023,Z1409,Z1409⟩,⟨(R Z2213 u44 44),Z6214,(R Z2213 u44 44),(R Z2213 u44 44)⟩⟩,⟨⟨(R u65 Z221 65),Z3434,Z7543,(R u65 Z221 65)⟩,⟨(R u84 Z1018 84),Z4388,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R u93 Z1533 93),Z5426,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨Z2382,Z6527,Z2382,Z2382⟩⟩,⟨⟨Z360,Z3620,Z7710,Z360⟩,⟨Z1141,Z4687,Z1141,Z1141⟩,⟨(R Z1789 u36 36),Z5603,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u49 Z2587 49),Z6818,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R Z510 u78 78),Z3854,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u93 Z1281 93),Z4854,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1987,Z5915,Z1987,Z1987⟩,⟨(R u56 Z2850 56),Z7082,(R u56 Z2850 56),(R u56 Z2850 56)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R u127 Z3245 127),Z7371,(R u65 Z71 65)⟩,⟨(R u16 Z787 16),Z4194,(R u16 Z787 16),(R u16 Z787 16)⟩,⟨Z1440,Z5215,Z1440,Z1440⟩,⟨(R u108 Z2272 108),Z6286,(R u108 Z2272 108),(R u108 Z2272 108)⟩⟩,⟨⟨(R u14 Z267 14),Z3489,Z7575,(R u14 Z267 14)⟩,⟨(R u84 Z1034 84),Z4462,(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨(R u127 (R u93 Z1592 93) 127),Z5474,(R u127 (R u93 Z1592 93) 127),(R u127 (R u93 Z1592 93) 127)⟩,⟨(R u108 Z2467 108),(R Z6598 u64 64),(R u108 Z2467 108),(R u108 Z2467 108)⟩⟩,⟨⟨Z382,Z3679,Z7771,Z382⟩,⟨Z1167,Z4769,Z1167,Z1167⟩,⟨(R u100 Z1860 100),Z5658,(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R u60 (R u56 Z2639 56) 60),Z6852,(R u60 (R u56 Z2639 56) 60),(R u60 (R u56 Z2639 56) 60)⟩⟩,⟨⟨Z542,Z3954,Z542,Z542⟩,⟨Z1328,Z4923,Z1328,Z1328⟩,⟨(R u56 Z2040 56),Z5998,(R u56 Z2040 56),(R u56 Z2040 56)⟩,⟨(R u113 Z2934 113),(R Z7166 u64 64),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3320,Z7501,(R u65 Z118 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z4223 u103 103),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1474 29),Z5241,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2306 45),Z6410,(R u45 Z2306 45),(R u45 Z2306 45)⟩⟩,⟨⟨Z303,Z3538,Z7641,Z303⟩,⟨(R u93 Z1083 93),Z4531,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R Z1655 u80 80),Z5519,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2512 113),Z6682,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u1 Z415 1),Z3721,Z7835,(R u1 Z415 1)⟩,⟨Z1193,(R Z4805 u103 103),Z1193,Z1193⟩,⟨Z1936,Z5718,Z1936,Z1936⟩,⟨(R u56 Z2745 56),(R Z6916 u64 64),(R u56 Z2745 56),(R u56 Z2745 56)⟩⟩,⟨⟨Z564,Z4008,Z564,Z564⟩,⟨Z1355,Z4960,Z1355,Z1355⟩,⟨(R u109 Z2122 109),Z6062,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R Z2993 u124 124),Z7230,(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u60 Z3067 60),(R Z7271 u64 64),(R u65 Z25 65)⟩,⟨(R u108 Z607 108),Z4065,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨Z1392,Z4993,Z1392,Z1392⟩,⟨(R u108 Z2176 108),Z6158,(R u108 Z2176 108),(R u108 Z2176 108)⟩⟩,⟨⟨Z178,Z3368,Z7525,Z178⟩,⟨(R Z960 u20 20),Z4336,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R u29 (R u14 Z1503 14) 29),(R Z5287 u103 103),(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨(R u45 Z2335 45),Z6479,(R u45 Z2335 45),(R u45 Z2335 45)⟩⟩,⟨⟨(R Z348 u103 103),Z3591,Z7678,(R Z348 u103 103)⟩,⟨Z1127,(R Z4627 u103 103),Z1127,Z1127⟩,⟨(R u100 Z1749 100),Z5567,(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R u113 Z2550 113),Z6770,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z483,Z3774,Z483,Z483⟩,⟨Z1229,Z4836,Z1229,Z1229⟩,⟨Z1970,(R Z5821 u103 103),Z1970,Z1970⟩,⟨Z2787,Z6988,Z2787,Z2787⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3196,Z7323,(R u1 Z43 1)⟩,⟨Z768,Z4095,Z768,Z768⟩,⟨Z1413,(R Z5031 u103 103),Z1413,Z1413⟩,⟨(R u108 Z2218 108),(R Z6231 u64 64),(R u108 Z2218 108),(R u108 Z2218 108)⟩⟩,⟨⟨(R u65 Z233 65),Z3455,Z7553,(R u65 Z233 65)⟩,⟨(R u84 Z1022 84),Z4402,(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨(R u29 Z1554 29),(R Z5435 u103 103),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u45 Z2393 45),Z6546,(R u45 Z2393 45),(R u45 Z2393 45)⟩⟩,⟨⟨(R u16 Z364 16),Z3639,(R Z7726 u64 64),(R u16 Z364 16)⟩,⟨Z1145,Z4734,Z1145,Z1145⟩,⟨(R u108 (R u100 Z1846 100) 108),Z5623,(R u108 (R u100 Z1846 100) 108),(R u108 (R u100 Z1846 100) 108)⟩,⟨(R u49 Z2591 49),Z6823,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z519,Z3861,Z519,Z519⟩,⟨(R u93 Z1293 93),Z4871,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z1995,Z5947,Z1995,Z1995⟩,⟨(R u56 Z2859 56),Z7087,(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R u127 (R Z3259 u125 125) 127),Z7388,(R u1 Z90 1)⟩,⟨(R u16 (R u14 Z791 14) 16),Z4199,(R u16 (R u14 Z791 14) 16),(R u16 (R u14 Z791 14) 16)⟩,⟨Z1445,Z5222,Z1445,Z1445⟩,⟨(R u108 (R u100 Z2279 100) 108),Z6366,(R u108 (R u100 Z2279 100) 108),(R u108 (R u100 Z2279 100) 108)⟩⟩,⟨⟨Z283,Z3498,(R Z7611 u64 64),Z283⟩,⟨(R u84 Z1038 84),Z4495,(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨Z1606,Z5488,Z1606,Z1606⟩,⟨(R Z2485 u80 80),Z6615,(R Z2485 u80 80),(R Z2485 u80 80)⟩⟩,⟨⟨Z389,Z3684,Z7788,Z389⟩,⟨Z1172,Z4773,Z1172,Z1172⟩,⟨(R u108 (R u100 Z1864 100) 108),Z5675,(R u108 (R u100 Z1864 100) 108),(R u108 (R u100 Z1864 100) 108)⟩,⟨(R u49 Z2682 49),(R Z6862 u64 64),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z546,Z3982,Z546,Z546⟩,⟨Z1335,Z4928,Z1335,Z1335⟩,⟨(R Z2052 u36 36),Z6014,(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨(R u60 Z2949 60),Z7203,(R u60 Z2949 60),(R u60 Z2949 60)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3328,Z7506,(R u65 Z128 65)⟩,⟨(R Z907 u20 20),Z4232,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u29 Z1481 29),Z5251,(R u29 Z1481 29),(R u29 Z1481 29)⟩,⟨(R u109 Z2313 109),Z6430,(R u109 Z2313 109),(R u109 Z2313 109)⟩⟩,⟨⟨Z315,Z3543,(R Z7651 u64 64),Z315⟩,⟨Z1098,Z4535,Z1098,Z1098⟩,⟨Z1659,Z5530,Z1659,Z1659⟩,⟨(R u113 Z2516 113),Z6690,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u65 Z441 65),Z3735,Z7846,(R u65 Z441 65)⟩,⟨Z1197,Z4811,Z1197,Z1197⟩,⟨Z1945,(R Z5725 u103 103),Z1945,Z1945⟩,⟨(R u56 Z2749 56),Z6950,(R u56 Z2749 56),(R u56 Z2749 56)⟩⟩,⟨⟨Z568,(R Z4018 u103 103),Z568,Z568⟩,⟨Z1359,Z4967,Z1359,Z1359⟩,⟨Z2144,Z6082,Z2144,Z2144⟩,⟨Z2997,Z7235,Z2997,Z2997⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R u60 (R Z3077 u44 44) 60) u64 64),Z7290,(R u65 Z29 65)⟩,⟨(R u109 (R u93 Z663 93) 109),Z4074,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1400,Z5003,Z1400,Z1400⟩,⟨Z2182,Z6178,Z2182,Z2182⟩⟩,⟨⟨(R u100 (R u84 Z183 84) 100),Z3382,Z7534,(R u100 (R u84 Z183 84) 100)⟩,⟨(R u84 Z970 84),Z4350,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨(R u29 Z1507 29),Z5298,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 (R u14 Z2339 14) 45),Z6494,(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩⟩,⟨⟨(R Z352 u103 103),Z3596,Z7685,(R Z352 u103 103)⟩,⟨Z1133,Z4651,Z1133,Z1133⟩,⟨Z1756,Z5579,Z1756,Z1756⟩,⟨(R u113 Z2555 113),Z6794,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z499,Z3827,Z499,Z499⟩,⟨Z1235,Z4842,Z1235,Z1235⟩,⟨Z1974,Z5845,Z1974,Z1974⟩,⟨(R u127 Z2828 127),Z7012,(R u127 Z2828 127),(R u127 Z2828 127)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3202,Z7339,(R u65 Z63 65)⟩,⟨(R Z774 u80 80),Z4100,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1419,Z5042,Z1419,Z1419⟩,⟨(R u108 Z2224 108),Z6250,(R u108 Z2224 108),(R u108 Z2224 108)⟩⟩,⟨⟨(R u14 Z255 14),Z3462,Z7557,(R u14 Z255 14)⟩,⟨(R u84 Z1026 84),Z4426,(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨(R u29 Z1565 29),Z5443,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u127 (R u109 Z2411 109) 127),Z6562,(R u127 (R u109 Z2411 109) 127),(R u127 (R u109 Z2411 109) 127)⟩⟩,⟨⟨(R u16 Z368 16),Z3645,Z7743,(R u16 Z368 16)⟩,⟨Z1149,Z4739,Z1149,Z1149⟩,⟨(R u100 Z1850 100),Z5633,(R u100 Z1850 100),(R u100 Z1850 100)⟩,⟨(R u113 Z2605 113),(R Z6828 u64 64),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z528,Z3873,Z528,Z528⟩,⟨Z1309,(R Z4878 u103 103),Z1309,Z1309⟩,⟨Z2001,Z5966,Z2001,Z2001⟩,⟨(R (R u56 Z2865 56) u64 64),(R Z7094 u64 64),(R (R u56 Z2865 56) u64 64),(R (R u56 Z2865 56) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u127 Z3293 127),Z7490,(R u1 Z100 1)⟩,⟨(R u16 Z795 16),Z4207,(R u16 Z795 16),(R u16 Z795 16)⟩,⟨(R u84 Z1453 84),Z5228,(R u84 Z1453 84),(R u84 Z1453 84)⟩,⟨(R (R u108 Z2291 108) u124 124),Z6382,(R (R u108 Z2291 108) u124 124),(R (R u108 Z2291 108) u124 124)⟩⟩,⟨⟨Z292,Z3505,(R Z7626 u64 64),Z292⟩,⟨Z1042,Z4520,Z1042,Z1042⟩,⟨(R Z1628 u64 64),Z5501,(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u49 Z2497 49),Z6654,(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨(R Z401 u80 80),Z3691,Z7803,(R Z401 u80 80)⟩,⟨Z1180,Z4778,Z1180,Z1180⟩,⟨(R u45 Z1886 45),(R Z5685 u103 103),(R u45 Z1886 45),(R u45 Z1886 45)⟩,⟨(R u113 Z2714 113),(R Z6877 u64 64),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z555,Z3992,Z555,Z555⟩,⟨Z1344,Z4932,Z1344,Z1344⟩,⟨(R u100 Z2074 100),Z6030,(R u100 Z2074 100),(R u100 Z2074 100)⟩,⟨(R u60 Z2962 60),Z7209,(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩⟩,⟨⟨⟨Z141,Z3337,Z7510,Z141⟩,⟨(R u84 Z922 84),Z4236,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R u93 Z1486 93),Z5259,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2319 109),Z6443,(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨Z321,Z3564,Z7656,Z321⟩,⟨Z1111,Z4547,Z1111,Z1111⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5536,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2521 113),(R Z6706 u64 64),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z455,Z3741,Z455,Z455⟩,⟨Z1203,Z4817,Z1203,Z1203⟩,⟨Z1953,Z5732,Z1953,Z1953⟩,⟨Z2769,Z6955,Z2769,Z2769⟩⟩,⟨⟨(R u16 Z576 16),Z4028,(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1369,Z4972,Z1369,Z1369⟩,⟨(R Z2157 u44 44),Z6102,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R u60 Z3003 60),Z7243,(R u60 Z3003 60),(R u60 Z3003 60)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p44194 ok44194)
