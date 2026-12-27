import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s36196 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 134706416615604) (lf 1153056760107286632) (lf 57349)) (node (lf 101715094462601) (lf 810737553727979550) (lf 101715094462601) (lf 101715094462601)) (node (lf 135802505339063) (lf 756691604454309918) (lf 135802505339063) (lf 135802505339063)) (node (lf 1761367) (lf 82472499068936) (lf 1761367) (lf 1761367))) (node (node (lf 13745036271623) (lf 3358987) (lf 13745036271623) (lf 13745036271623)) (node (lf 125905692565637) (lf 13087801408) (lf 125905692565637) (lf 125905692565637)) (node (lf 1548467) (lf 109962437656616) (lf 1548467) (lf 1548467)) (node (lf 104576584825608356753915930) (lf 8707691942095406694412) (lf 104576584825608356753915930) (lf 104576584825608356753915930))) (node (node (lf 6346382602072256233604) (lf 3391803) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 15772016811) (lf 810727103401459728) (lf 15772016811) (lf 15772016811)) (node (lf 1026932878649893058) (lf 864790090139303988) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 15638241477) (lf 118758396592166) (lf 15638241477) (lf 15638241477))) (node (node (lf 99516339626131) (lf 3211631) (lf 99516339626131) (lf 99516339626131)) (node (lf 1080969475363537064) (lf 109961363914776) (lf 1080969475363537064) (lf 1080969475363537064)) (node (lf 59928551661581) (lf 131956428636256) (lf 59928551661581) (lf 59928551661581)) (node (lf 132507057873069) (lf 9003074047650059616292) (lf 132507057873069) (lf 132507057873069)))) (node (node (node (lf 1335443) (lf 7986913369) (lf 1335443) (lf 1335443)) (node (lf 1286299) (lf 13087522846) (lf 1286299) (lf 1286299)) (node (lf 1515577) (lf 8264952079822667284510) (lf 1515577) (lf 1515577)) (node (lf 135804116164807) (lf 8560027915313891016712) (lf 135804116164807) (lf 135804116164807))) (node (node (lf 110511187370119) (lf 3293463) (lf 110511187370119) (lf 110511187370119)) (node (lf 100617059360903) (lf 117660831105108) (lf 100617059360903) (lf 100617059360903)) (node (lf 12953559221) (lf 7084369473998944649260) (lf 12953559221) (lf 12953559221)) (node (lf 15101304989) (lf 129751902421006) (lf 15101304989) (lf 15101304989))) (node (node (lf 87420906365063) (lf 3342661) (lf 87420906365063) (lf 87420906365063)) (node (lf 12684992653) (lf 117657408552976) (lf 12684992653) (lf 12684992653)) (node (lf 8486466154191170060422) (lf 8265006136212335362102) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 6912794663) (lf 108864805060676) (lf 6912794663) (lf 6912794663))) (node (node (lf 30238650327059) (lf 3408249) (lf 30238650327059) (lf 30238650327059)) (node (lf 1482805) (lf 7526983236581629083676) (lf 1482805) (lf 1482805)) (node (lf 130305886822541) (lf 11141341222) (lf 130305886822541) (lf 130305886822541)) (node (lf 16175194343) (lf 9002902921859335503928) (lf 16175194343) (lf 16175194343)))) (node (node (node (lf 11074084997) (lf 17249001711) (lf 11074084997) (lf 11074084997)) (node (lf 990895282651873420) (lf 1008900885470511148) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 3825639449) (lf 1008893184392724510) (lf 3825639449) (lf 3825639449)) (node (lf 53332287348761) (lf 1153029265873731592) (lf 53332287348761) (lf 53332287348761))) (node (node (lf 9597722763) (lf 3195173) (lf 9597722763) (lf 9597722763)) (node (lf 57728185999369) (lf 16107724912) (lf 57728185999369) (lf 57728185999369)) (node (lf 1581247) (lf 8855446056262632734764) (lf 1581247) (lf 1581247)) (node (lf 17248821465) (lf 129752305074196) (lf 17248821465) (lf 17248821465))) (node (node (lf 149534722326536) (lf 3473749) (lf 149534722326536) (lf 149534722326536)) (node (lf 11745452175) (lf 6420223625954293252120) (lf 11745452175) (lf 11745452175)) (node (lf 119310502125765) (lf 7896125303430559924288) (lf 119310502125765) (lf 119310502125765)) (node (lf 7584161833) (lf 129756868477016) (lf 7584161833) (lf 7584161833))) (node (node (lf 118207768879239) (lf 13087408144) (lf 118207768879239) (lf 118207768879239)) (node (lf 103916265447589) (lf 7084333436405832597532) (lf 103916265447589) (lf 103916265447589)) (node (lf 1974473) (lf 16509747227) (lf 1974473) (lf 1974473)) (node (lf 141303419363561) (lf 1153056756886061112) (lf 141303419363561) (lf 141303419363561)))) (node (node (node (lf 4764852231) (lf 3195139) (lf 4764852231) (lf 4764852231)) (node (lf 1400995) (lf 864790095440904244) (lf 1400995) (lf 1400995)) (node (lf 864792845495992472) (lf 95668786282536) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 119311441666201) (lf 6789068428839538032652) (lf 119311441666201) (lf 119311441666201))) (node (node (lf 24740957888517) (lf 3506477) (lf 24740957888517) (lf 24740957888517)) (node (lf 15637749925) (lf 711647911599128592) (lf 15637749925) (lf 15637749925)) (node (lf 12953559225) (lf 8855337970971087274030) (lf 12953559225) (lf 12953559225)) (node (lf 1990851) (lf 17181098006) (lf 1990851) (lf 1990851))) (node (node (lf 7748434236364146507923) (lf 3490145) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11745435793) (lf 8264925054926368129048) (lf 11745435793) (lf 11745435793)) (node (lf 14564270217) (lf 8855446071655795523656) (lf 14564270217) (lf 14564270217)) (node (lf 16040960235) (lf 135256305746036) (lf 16040960235) (lf 16040960235))) (node (node (lf 13745439023113) (lf 783712100156727324) (lf 13745439023113) (lf 13745439023113)) (node (lf 31339772698647) (lf 900805693018800156) (lf 31339772698647) (lf 31339772698647)) (node (lf 5839167571) (lf 972885282054144068) (lf 5839167571) (lf 5839167571)) (node (lf 7986913395) (lf 9002983994349209714758) (lf 7986913395) (lf 7986913395))))) (node (node (node (node (lf 1106053) (lf 16443539636) (lf 1106053) (lf 1106053)) (node (lf 119307280490633) (lf 878307491057238046) (lf 119307280490633) (lf 119307280490633)) (node (lf 100617327796375) (lf 92369580261406) (lf 100617327796375) (lf 100617327796375)) (node (lf 65426781003847) (lf 101164197019656) (lf 65426781003847) (lf 65426781003847))) (node (node (lf 22541666230281) (lf 3375377) (lf 22541666230281) (lf 22541666230281)) (node (lf 8412526037914533249156) (lf 13423108168) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1564843) (lf 11274977320) (lf 1564843) (lf 1564843)) (node (lf 1728715) (lf 9003074034455920082956) (lf 1728715) (lf 1728715))) (node (node (lf 7527046286980775231620) (lf 3375425) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 59926403915789) (lf 8264961079325340647440) (lf 59926403915789) (lf 59926403915789)) (node (lf 1026932878448541828) (lf 900818887158333492) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 15906676901) (lf 134151559610406) (lf 15906676901) (lf 15906676901))) (node (node (lf 99516339626117) (lf 3342703) (lf 99516339626117) (lf 99516339626117)) (node (lf 1080969475229286544) (lf 963853888913047576) (lf 1080969475229286544) (lf 1080969475229286544)) (node (lf 12249124504285601153036) (lf 10403020812) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 1080994218402152652) (lf 8707691956389057855526) (lf 1080994218402152652) (lf 1080994218402152652)))) (node (node (node (lf 872488965) (lf 7986683961) (lf 872488965) (lf 872488965)) (node (lf 1286173) (lf 900812289283219496) (lf 1286173) (lf 1286173)) (node (lf 3825655861) (lf 8264961087021922041886) (lf 3825655861) (lf 3825655861)) (node (lf 1108004270019068102) (lf 8560036922513145774088) (lf 1108004270019068102) (lf 1108004270019068102))) (node (node (lf 92919001391241) (lf 3375389) (lf 92919001391241) (lf 92919001391241)) (node (lf 8486322021408760414342) (lf 1597524) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 12685058205) (lf 8265006130714777223212) (lf 12685058205) (lf 12685058205)) (node (lf 6510338079) (lf 1153011674090078222) (lf 6510338079) (lf 6510338079))) (node (node (lf 10671480971) (lf 3260743) (lf 10671480971) (lf 10671480971)) (node (lf 1433647) (lf 6420169582758764707864) (lf 1433647) (lf 1433647)) (node (lf 40136939708425) (lf 7896125297933001785398) (lf 40136939708425) (lf 40136939708425)) (node (lf 15638257831) (lf 130855037943876) (lf 15638257831) (lf 15638257831))) (node (node (lf 47830836371463) (lf 3539321) (lf 47830836371463) (lf 47830836371463)) (node (lf 31339638464533) (lf 6346436651858344083484) (lf 31339638464533) (lf 31339638464533)) (node (lf 1663119) (lf 13154345028) (lf 1663119) (lf 1663119)) (node (lf 1958123) (lf 9076770962947600744504) (lf 1958123) (lf 1958123)))) (node (node (node (lf 13221601413) (lf 17181884654) (lf 13221601413) (lf 13221601413)) (node (lf 10551960965571011592206) (lf 810743593928343587) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 3825541145) (lf 117658348077086) (lf 3825541145) (lf 3825541145)) (node (lf 6510288981) (lf 9002902895471056437256) (lf 6510288981) (lf 6510288981))) (node (node (lf 7453250302387237781643) (lf 3326245) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 11342766245) (lf 6715299469142098378768) (lf 11342766245) (lf 11342766245)) (node (lf 12819226783) (lf 810743596075876398) (lf 12819226783) (lf 12819226783)) (node (lf 1892581) (lf 8707691946493453205524) (lf 1892581) (lf 1892581))) (node (node (lf 1187983) (lf 3408215) (lf 1187983) (lf 1187983)) (node (lf 12819226767) (lf 756688305919426584) (lf 12819226767) (lf 12819226767)) (node (lf 15638012103) (lf 12885590080) (lf 15638012103) (lf 15638012103)) (node (lf 128108608430249) (lf 17181638744) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 118209782145171) (lf 810737553325326360) (lf 118209782145171) (lf 118209782145171)) (node (lf 134702591025317) (lf 95667980976156) (lf 134702591025317) (lf 134702591025317)) (node (lf 1974417) (lf 2097307) (lf 1974417) (lf 1974417)) (node (lf 1974511) (lf 9002902928456405270596) (lf 1974511) (lf 1974511)))) (node (node (node (lf 9597689991) (lf 3293443) (lf 9597689991) (lf 9597689991)) (node (lf 24741763391493) (lf 12080144436) (lf 24741763391493) (lf 24741763391493)) (node (lf 516157) (lf 8264952085320225423400) (lf 516157) (lf 516157)) (node (lf 119311374549144) (lf 90169349013516) (lf 119311374549144) (lf 119311374549144))) (node (node (lf 86321394720907) (lf 3457327) (lf 86321394720907) (lf 86321394720907)) (node (lf 15637881001) (lf 7084306408210998558736) (lf 15637881001) (lf 15637881001)) (node (lf 565315) (lf 963865983540953134) (lf 565315) (lf 565315)) (node (lf 7315726437) (lf 101166076067876) (lf 7315726437) (lf 7315726437))) (node (node (lf 46732801122323) (lf 3195235) (lf 46732801122323) (lf 46732801122323)) (node (lf 16174669969) (lf 7379508360984463310872) (lf 16174669969) (lf 16174669969)) (node (lf 1663051) (lf 13690896460) (lf 1663051) (lf 1663051)) (node (lf 1071986469458493610) (lf 8560036937906308562980) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 48929945346057) (lf 900809546141335580) (lf 48929945346057) (lf 48929945346057)) (node (lf 65424633159703) (lf 112160655638556) (lf 65424633159703) (lf 65424633159703)) (node (lf 16309215443) (lf 1044953871208480856) (lf 16309215443) (lf 16309215443)) (node (lf 16443662515) (lf 1153056757825585222) (lf 16443662515) (lf 16443662515))))) (node (node (node (node (lf 1597573) (lf 13798700558169410289718) (lf 1597573) (lf 1597573)) (node (lf 972861642219094152) (lf 89620801552414) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 135802505322663) (lf 6715398556030482104350) (lf 135802505322663) (lf 135802505322663)) (node (lf 103367511432038939215151126) (lf 127552476479496) (lf 103367511432038939215151126) (lf 103367511432038939215151126))) (node (node (lf 79790579942186610048679940) (lf 3490065) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 30239724199943) (lf 112155823800387) (lf 30239724199943) (lf 30239724199943)) (node (lf 855787295240175770) (lf 8855446054063609479208) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 1810525) (lf 1153003977508569102) (lf 1810525) (lf 1810525))) (node (node (lf 17043571204103) (lf 3506497) (lf 17043571204103) (lf 17043571204103)) (node (lf 11068532865973856059404) (lf 105562780467216) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 12027736542807803314182) (lf 1008905279020630068) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 9003074085041038983332) (lf 108863999754296) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 810733704834072708) (lf 3506545) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 3691405331) (lf 8855401009271242670104) (lf 3691405331) (lf 3691405331)) (node (lf 112713566560397) (lf 10403086356) (lf 112713566560397) (lf 112713566560397)) (node (lf 1080994217999302828) (lf 8560172046994641551398) (lf 1080994217999302828) (lf 1080994217999302828)))) (node (node (node (lf 1409392645) (lf 7047159865) (lf 1409392645) (lf 1409392645)) (node (lf 10478164998020038606868) (lf 11274616867) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 31339772715033) (lf 864777995511398430) (lf 31339772715033) (lf 31339772715033)) (node (lf 1108003719927611542) (lf 8707691939896383438856) (lf 1108003719927611542) (lf 1108003719927611542))) (node (node (lf 7379382255801213173892) (lf 3490077) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 22542605918217) (lf 14362001475) (lf 22542605918217) (lf 22542605918217)) (node (lf 4362592303) (lf 918828887621337132) (lf 4362592303) (lf 4362592303)) (node (lf 1585320401457348696) (lf 1153040261392826382) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 11745222791) (lf 3457353) (lf 11745222791) (lf 11745222791)) (node (lf 61027123585063) (lf 85772107743256) (lf 61027123585063) (lf 61027123585063)) (node (lf 57730333745221) (lf 8855401025763917086774) (lf 57730333745221) (lf 57730333745221)) (node (lf 16577781959) (lf 118760544075846) (lf 16577781959) (lf 16577781959))) (node (node (lf 84023517546404981246148614) (lf 3383707) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 93089501971846011145191444) (lf 7527028272577902870556) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 16040681615) (lf 14496784472) (lf 16040681615) (lf 16040681615)) (node (lf 1974385) (lf 9076843020541638803512) (lf 1974385) (lf 1974385)))) (node (node (node (lf 7231862348606289805445) (lf 16510730430) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 855771350710796430) (lf 900815587817930787) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 106115288719529) (lf 7527046293573482151976) (lf 106115288719529) (lf 106115288719529)) (node (lf 5973385241) (lf 9002983960264349253640) (lf 5973385241) (lf 5973385241))) (node (node (lf 24740957888523) (lf 3309863) (lf 24740957888523) (lf 24740957888523)) (node (lf 12416524455) (lf 5829873768000938803216) (lf 12416524455) (lf 12416524455)) (node (lf 1441187619047702584) (lf 7379517380278345973806) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1876131) (lf 107762206408726) (lf 1876131) (lf 1876131))) (node (node (lf 1187977) (lf 3359067) (lf 1187977) (lf 1187977)) (node (lf 131403384971407) (lf 92369177608216) (lf 131403384971407) (lf 131403384971407)) (node (lf 128106595147913) (lf 123158187999296) (lf 128106595147913) (lf 128106595147913)) (node (lf 1080992019110461640) (lf 17181769832) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 118209782145159) (lf 83568521404440) (lf 118209782145159) (lf 118209782145159)) (node (lf 6936804533563976614036) (lf 8855247889082935050268) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 16175079629) (lf 972867689868099620) (lf 16175079629) (lf 16175079629)) (node (lf 17248952557) (lf 9002983993249698086980) (lf 17248952557) (lf 17248952557)))) (node (node (node (lf 10134610055) (lf 3482023) (lf 10134610055) (lf 10134610055)) (node (lf 88255274414891845003001860) (lf 12215148598) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1007677) (lf 100066832859176) (lf 1007677) (lf 1007677)) (node (lf 761939) (lf 108861046964236) (lf 761939) (lf 761939))) (node (node (lf 112711552835723) (lf 3522869) (lf 112711552835723) (lf 112711552835723)) (node (lf 1400875) (lf 6715389541134645952528) (lf 1400875) (lf 1400875)) (node (lf 1614019) (lf 123156980039726) (lf 1614019) (lf 1614019)) (node (lf 7852630117) (lf 129753378816036) (lf 7852630117) (lf 7852630117))) (node (node (lf 46731190509573) (lf 3211625) (lf 46731190509573) (lf 46731190509573)) (node (lf 12953428113) (lf 8264961083723387158552) (lf 12953428113) (lf 12953428113)) (node (lf 1679563) (lf 1008923970718318676) (lf 1679563) (lf 1679563)) (node (lf 59930564993069) (lf 8707691955289546227748) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 48932092846101) (lf 963859940924637212) (lf 48932092846101) (lf 48932092846101)) (node (lf 93696104703966975552176150) (lf 8855446047466539712540) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 48933972254741) (lf 8707493781512778776584) (lf 48933972254741) (lf 48933972254741)) (node (lf 2007157) (lf 9003074076237361938520) (lf 2007157) (lf 2007157))))) (node (node (node (node (lf 1597575) (lf 16577781943) (lf 1597575) (lf 1597575)) (node (lf 972878684850651272) (lf 1080971123556745246) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 9076653869361651925142) (lf 8855220868584682405918) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 119311441748119) (lf 135249057988616) (lf 119311441748119) (lf 119311441748119))) (node (node (lf 79791760605869320014209030) (lf 3277077) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 88859811120682653817520134) (lf 13691543628) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 4362575901) (lf 95669054717996) (lf 4362575901) (lf 4362575901)) (node (lf 6241820749) (lf 107761669537806) (lf 6241820749) (lf 6241820749))) (node (node (lf 9961448974183116652550) (lf 3195205) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 15906218155) (lf 8265060158517142978576) (lf 15906218155) (lf 15906218155)) (node (lf 13490512007) (lf 131953475846196) (lf 13490512007) (lf 13490512007)) (node (lf 7449927751) (lf 130854232637496) (lf 7449927751) (lf 7449927751))) (node (node (lf 30238247673875) (lf 3539315) (lf 30238247673875) (lf 30238247673875)) (node (lf 16308936883) (lf 6198817663272125448220) (lf 16308936883) (lf 16308936883)) (node (lf 15906611405) (lf 1098963531162615828) (lf 15906611405) (lf 15906611405)) (node (lf 1648379043718709350) (lf 8707908129171172032550) (lf 1648379043718709350) (lf 1648379043718709350)))) (node (node (node (lf 4630683653) (lf 1693418338057388088) (lf 4630683653) (lf 4630683653)) (node (lf 121506572181645) (lf 810742501865848876) (lf 121506572181645) (lf 121506572181645)) (node (lf 35737953542169) (lf 900806792530427934) (lf 35737953542169) (lf 35737953542169)) (node (lf 5973401685) (lf 7969876220142187741192) (lf 5973401685) (lf 5973401685))) (node (node (lf 7379454317793767399556) (lf 3440927) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 57727112241161) (lf 15033172035) (lf 57727112241161) (lf 57727112241161)) (node (lf 4228243487) (lf 963864884029325356) (lf 4228243487) (lf 4228243487)) (node (lf 193520556802136) (lf 101165002326036) (lf 193520556802136) (lf 193520556802136))) (node (node (lf 9346855575561) (lf 3457357) (lf 9346855575561) (lf 9346855575561)) (node (lf 11142328842320922066958) (lf 7379409281792660979736) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 12101532535098123534404) (lf 900825484228100160) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 7584161895) (lf 134153707094086) (lf 7584161895) (lf 7584161895))) (node (node (lf 87421443301511) (lf 963877532305375248) (lf 87421443301511) (lf 87421443301511)) (node (lf 101716973740197) (lf 8264916049926136627228) (lf 101716973740197) (lf 101716973740197)) (node (lf 1843405) (lf 15838961772) (lf 1843405) (lf 1843405)) (node (lf 202317723697256) (lf 9003083065844430651448) (lf 202317723697256) (lf 202317723697256)))) (node (node (node (lf 2617319431) (lf 141303419248833) (lf 2617319431) (lf 2617319431)) (node (lf 303139) (lf 11678277678) (lf 303139) (lf 303139)) (node (lf 106115288703129) (lf 7084333443002902364200) (lf 106115288703129) (lf 106115288703129)) (node (lf 5973286937) (lf 1153052355618258952) (lf 5973286937) (lf 5973286937))) (node (node (lf 42332338626565) (lf 3375405) (lf 42332338626565) (lf 42332338626565)) (node (lf 128105521160359) (lf 702640712344371216) (lf 128105521160359) (lf 128105521160359)) (node (lf 175926223028280) (lf 7527136368864564609070) (lf 175926223028280) (lf 175926223028280)) (node (lf 1892515) (lf 129752439291926) (lf 1892515) (lf 1892515))) (node (node (lf 14161191059) (lf 3375457) (lf 14161191059) (lf 14161191059)) (node (lf 12953444525) (lf 8855211858086892765208) (lf 12953444525) (lf 12953444525)) (node (lf 128107668906181) (lf 1008916274136907848) (lf 128107668906181) (lf 128107668906181)) (node (lf 1080992019110232232) (lf 17181802604) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 7896026202252887867526) (lf 10201096216) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 9002857884217955877012) (lf 100066027552796) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 16174882961) (lf 972868789379727398) (lf 16174882961) (lf 16174882961)) (node (lf 17248952553) (lf 1153055658179723332) (lf 17248952553) (lf 17248952553)))) (node (node (node (lf 13355901063) (lf 3178761) (lf 13355901063) (lf 13355901063)) (node (lf 99517145063557) (lf 918839888039215168) (lf 99517145063557) (lf 99517145063557)) (node (lf 1007679) (lf 7527172394363048755240) (lf 1007679) (lf 1007679)) (node (lf 778315) (lf 134149814779916) (lf 778315) (lf 778315))) (node (node (lf 95118293049477) (lf 3473719) (lf 95118293049477) (lf 95118293049477)) (node (lf 11745468587) (lf 783705505637187600) (lf 11745468587) (lf 11745468587)) (node (lf 46734412161093) (lf 819754093865517108) (lf 46734412161093) (lf 46734412161093)) (node (lf 7852564517) (lf 17181212708) (lf 7852564517) (lf 7852564517))) (node (node (lf 83418980840614172431630340) (lf 3195245) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 16174817449) (lf 8265006119719660945432) (lf 16174817449) (lf 16174817449)) (node (lf 1663115) (lf 15033172052) (lf 1663115) (lf 1663115)) (node (lf 59930162339885) (lf 9002983975657512042532) (lf 59930162339885) (lf 59930162339885))) (node (node (lf 10330573028832560971784) (lf 13087506460) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 101717107957911) (lf 6641584558137745408030) (lf 101717107957911) (lf 101717107957911)) (node (lf 102762089264516544363790356) (lf 81372987424776) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 7852564565) (lf 1153056759033544792) (lf 7852564565) (lf 7852564565)))))) (node (node (node (node (node (lf 90117) (lf 16443654324) (lf 1153055660864077932) (lf 90117)) (node (lf 119307280507017) (lf 819744752982736926) (lf 119307280507017) (lf 119307280507017)) (node (lf 101717107859607) (lf 7895963155152276619294) (lf 101717107859607) (lf 101717107859607)) (node (lf 65426915254343) (lf 8707538817509052563464) (lf 65426915254343) (lf 65426915254343))) (node (node (lf 22541129293831) (lf 3178765) (lf 22541129293831) (lf 22541129293831)) (node (lf 6641602578041397330052) (lf 918844280247222339) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1548459) (lf 7896125290236420390952) (lf 1548459) (lf 1548459)) (node (lf 1810643) (lf 1153022669072302092) (lf 1810643) (lf 1810643))) (node (node (lf 7526974222789667537028) (lf 3473723) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 8633859947400709554314) (lf 98965710602256) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 918844288368394372) (lf 7896071253637961613364) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 15638241445) (lf 127554489745446) (lf 15638241445) (lf 15638241445))) (node (node (lf 86321931657349) (lf 3244399) (lf 86321931657349) (lf 86321931657349)) (node (lf 1080959579624636560) (lf 7896125281440327368728) (lf 1080959579624636560) (lf 1080959579624636560)) (node (lf 12249124504285601153092) (lf 10402988040) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 130307900154029) (lf 1153051257985663012) (lf 130307900154029) (lf 130307900154029)))) (node (node (node (lf 1597587) (lf 7986913337) (lf 1597587) (lf 1597587)) (node (lf 1302683) (lf 774711505823563816) (lf 1302683) (lf 1302683)) (node (lf 35737953558581) (lf 98966650126366) (lf 35737953558581) (lf 35737953558581)) (node (lf 118211661586583) (lf 8707601867903835865096) (lf 118211661586583) (lf 118211661586583))) (node (node (lf 84122371432581) (lf 3375385) (lf 84122371432581) (lf 84122371432581)) (node (lf 6715398561535624495238) (lf 123158389325908) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 12953559213) (lf 100067101294636) (lf 12953559213) (lf 12953559213)) (node (lf 14832738461) (lf 134149948997646) (lf 14832738461) (lf 14832738461))) (node (node (lf 96217938927759) (lf 3162439) (lf 96217938927759) (lf 96217938927759)) (node (lf 15906218125) (lf 123154966773776) (lf 15906218125) (lf 15906218125)) (node (lf 1646665) (lf 8855301946572114755638) (lf 1646665) (lf 1646665)) (node (lf 16040927463) (lf 118760409858116) (lf 16040927463) (lf 16040927463))) (node (node (lf 47830836371475) (lf 3424633) (lf 47830836371475) (lf 47830836371475)) (node (lf 31339638579237) (lf 8264852999531353325596) (lf 31339638579237) (lf 31339638579237)) (node (lf 8707854107422429315212) (lf 12349300792) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1974511) (lf 1153030368606601272) (lf 1974511) (lf 1974511)))) (node (node (node (lf 13221568645) (lf 17249001663) (lf 13221568645) (lf 13221568645)) (node (lf 8117414155484147122316) (lf 11544059948) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 35737953443865) (lf 10603888670) (lf 35737953443865) (lf 35737953443865)) (node (lf 5973401673) (lf 7969885227341442498568) (lf 5973401673) (lf 5973401673))) (node (node (lf 11476770955) (lf 3227941) (lf 11476770955) (lf 11476770955)) (node (lf 10920724715757726105608) (lf 5756068777307456864272) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 12819292335) (lf 123156845821996) (lf 12819292335) (lf 12819292335)) (node (lf 140752589652184) (lf 134150351650836) (lf 140752589652184) (lf 140752589652184))) (node (node (lf 79724190736521) (lf 3490133) (lf 79724190736521) (lf 79724190736521)) (node (lf 12819226791) (lf 6641584554839210524696) (lf 12819226791) (lf 12819226791)) (node (lf 128106595147973) (lf 112163071557696) (lf 128106595147973) (lf 128106595147973)) (node (lf 62129453998121) (lf 130856380121176) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 118209782161559) (lf 734172511369134104) (lf 118209782161559) (lf 118209782161559)) (node (lf 103916265447573) (lf 7379481341585722294300) (lf 103916265447573) (lf 103916265447573)) (node (lf 1646737) (lf 16510050422) (lf 1646737) (lf 1646737)) (node (lf 16175194345) (lf 7969885260326791331908) (lf 16175194345) (lf 16175194345)))) (node (node (node (lf 2617434119) (lf 3219847) (lf 2617434119) (lf 2617434119)) (node (lf 1466531) (lf 918833290969448500) (lf 1466531) (lf 1466531)) (node (lf 833265998702641304) (lf 6715425583125804515368) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 123709622395033) (lf 8559955859918876213260) (lf 123709622395033) (lf 123709622395033))) (node (node (lf 42333143932933) (lf 3359023) (lf 42333143932933) (lf 42333143932933)) (node (lf 101716168319113) (lf 8264852992934283558928) (lf 101716168319113) (lf 101716168319113)) (node (lf 17248559293) (lf 109962840309806) (lf 17248559293) (lf 17248559293)) (node (lf 1990819) (lf 1153030366324899862) (lf 1990819) (lf 1990819))) (node (node (lf 1220629) (lf 3514795) (lf 1220629) (lf 1220629)) (node (lf 16174669993) (lf 95667712540696) (lf 16174669993) (lf 16174669993)) (node (lf 15638012041) (lf 123158724870216) (lf 15638012041) (lf 15638012041)) (node (lf 15906726091) (lf 17181868148) (lf 15906726091) (lf 15906726091))) (node (node (lf 31337759301653) (lf 783715955829489692) (lf 31337759301653) (lf 31337759301653)) (node (lf 65424767508519) (lf 109961632350236) (lf 65424767508519) (lf 65424767508519)) (node (lf 7718215763) (lf 1044942876092203076) (lf 7718215763) (lf 7718215763)) (node (lf 7852679219) (lf 1153040265150922822) (lf 7852679219) (lf 7852679219))))) (node (node (node (node (lf 1138821) (lf 2023543) (lf 1138821) (lf 1138821)) (node (lf 119309428007061) (lf 900827138461597726) (lf 119309428007061) (lf 119309428007061)) (node (lf 135801968418983) (lf 7527046288075924013086) (lf 135801968418983) (lf 135801968418983)) (node (lf 65426780905495) (lf 107761266884616) (lf 65426780905495) (lf 65426780905495))) (node (node (lf 40133852274697) (lf 3408145) (lf 40133852274697) (lf 40133852274697)) (node (lf 8412526040113556504708) (lf 13422362691) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1564827) (lf 8265105207707556298792) (lf 1564827) (lf 1564827)) (node (lf 1728667) (lf 1153051256375050252) (lf 1728667) (lf 1728667))) (node (node (lf 7527046286980976582788) (lf 3408193) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 11068316684945203691532) (lf 100065222246416) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 1630279) (lf 109963242962996) (lf 1630279) (lf 1630279)) (node (lf 16443547845) (lf 135251071254566) (lf 16443547845) (lf 16443547845))) (node (node (lf 702645114753925252) (lf 3375473) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 1466419) (lf 1008889885857841176) (lf 1466419) (lf 1466419)) (node (lf 12249124504285601103884) (lf 9396248588) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 1080994218402152620) (lf 8781478932684030279718) (lf 1080994218402152620) (lf 1080994218402152620)))) (node (node (node (lf 1409359877) (lf 7852597337) (lf 1409359877) (lf 1409359877)) (node (lf 33537050976269) (lf 918826693899681832) (lf 33537050976269) (lf 33537050976269)) (node (lf 35737953558569) (lf 100066161770526) (lf 35737953558569) (lf 35737953558569)) (node (lf 972895731106496662) (lf 8707610875103090622472) (lf 972895731106496662) (lf 972895731106496662))) (node (node (lf 110511187435657) (lf 3391773) (lf 110511187435657) (lf 110511187435657)) (node (lf 8486322024707295297670) (lf 1008923975214694486) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12684992669) (lf 8855301941074556616748) (lf 12684992669) (lf 12684992669)) (node (lf 6376054815) (lf 1153022669206519822) (lf 6376054815) (lf 6376054815))) (node (node (lf 11745222795) (lf 3293511) (lf 11745222795) (lf 11745222795)) (node (lf 25841409253391) (lf 7379400274593406222360) (lf 25841409253391) (lf 25841409253391)) (node (lf 57730333745223) (lf 112162400469046) (lf 57730333745223) (lf 57730333745223)) (node (lf 16577847527) (lf 134153572876356) (lf 16577847527) (lf 16577847527))) (node (node (lf 47832447049751) (lf 3187075) (lf 47832447049751) (lf 47832447049751)) (node (lf 64325255864357) (lf 6420223628153316507676) (lf 64325255864357) (lf 64325255864357)) (node (lf 1958087) (lf 13288824902) (lf 1958087) (lf 1958087)) (node (lf 1958119) (lf 1153040264211398712) (lf 1958119) (lf 1958119)))) (node (node (node (lf 11074183301) (lf 140753999085758) (lf 11074183301) (lf 11074183301)) (node (lf 10551960982613777399830) (lf 810743601377476654) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 106115288719541) (lf 123155906297886) (lf 106115288719541) (lf 106115288719541)) (node (lf 53332287332377) (lf 1153030365385375752) (lf 53332287332377) (lf 53332287332377))) (node (node (lf 1155085) (lf 3162407) (lf 1155085) (lf 1155085)) (node (lf 101716168335525) (lf 7084234350616960499728) (lf 101716168335525) (lf 101716168335525)) (node (lf 1564847) (lf 8264952088618760306734) (lf 1564847) (lf 1564847)) (node (lf 1925349) (lf 9002839851673342902292) (lf 1925349) (lf 1925349))) (node (node (lf 9731940489) (lf 3424599) (lf 9731940489) (lf 9731940489)) (node (lf 16040583343) (lf 7895963151853741735960) (lf 16040583343) (lf 16040583343)) (node (lf 13490512009) (lf 8265105220901695832128) (lf 13490512009) (lf 13490512009)) (node (lf 132506789388457) (lf 129757942218856) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 100615985488007) (lf 878307490654584856) (lf 100615985488007) (lf 100615985488007)) (node (lf 134702591025301) (lf 6715425576528734748700) (lf 134702591025301) (lf 134702591025301)) (node (lf 15101173961) (lf 2097275) (lf 15101173961) (lf 15101173961)) (node (lf 141303419347177) (lf 1153030369411907652) (lf 141303419347177) (lf 141303419347177)))) (node (node (node (lf 10134560903) (lf 3326211) (lf 10134560903) (lf 10134560903)) (node (lf 88253503491431971867082756) (lf 13087703092) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 499763) (lf 98967321215016) (lf 499763) (lf 499763)) (node (lf 1008925627905540248) (lf 91268860657676) (lf 1008925627905540248) (lf 1008925627905540248))) (node (node (lf 95117487743115) (lf 3391797) (lf 95117487743115) (lf 95117487743115)) (node (lf 15637749897) (lf 8264898028930557345808) (lf 15637749897) (lf 15637749897)) (node (lf 581699) (lf 1080959575597416494) (lf 581699) (lf 581699)) (node (lf 7852597349) (lf 108862657576996) (lf 7852597349) (lf 7852597349))) (node (node (lf 29139004497941) (lf 3309923) (lf 29139004497941) (lf 29139004497941)) (node (lf 12953428137) (lf 8264952076524132401176) (lf 12953428137) (lf 12953428137)) (node (lf 7181279307) (lf 117661435084876) (lf 7181279307) (lf 7181279307)) (node (lf 1941613) (lf 8707610890496253411364) (lf 1941613) (lf 1941613))) (node (node (lf 48932092846103) (lf 900827138327379996) (lf 48932092846103) (lf 48932092846103)) (node (lf 93694038668630720082395158) (lf 1008892084881096732) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 14430134419) (lf 1099008059705819244) (lf 14430134419) (lf 14430134419)) (node (lf 16577880275) (lf 9003056061838852423768) (lf 16577880275) (lf 16577880275))))) (node (node (node (node (lf 1138823) (lf 16577880279) (lf 1138823) (lf 1138823)) (node (lf 972878684850667668) (lf 86867056287774) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 135801968320663) (lf 7379481342685233922078) (lf 135801968320663) (lf 135801968320663)) (node (lf 103367511432038939215052822) (lf 129751499767816) (lf 103367511432038939215052822) (lf 103367511432038939215052822))) (node (node (lf 79791760533807327459983364) (lf 3522833) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 88858040197222780681601030) (lf 112163272949836) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1548349) (lf 123156577386536) (lf 1548349) (lf 1548349)) (node (lf 6510321749) (lf 90169483231246) (lf 6510321749) (lf 6510321749))) (node (node (lf 25840603766799) (lf 3522881) (lf 25840603766799) (lf 25840603766799)) (node (lf 11068532865973856010252) (lf 900799095949033488) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 98531217821732469624815622) (lf 12080283700) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7449944167) (lf 118759604551736) (lf 7449944167) (lf 7449944167))) (node (node (lf 810733705035423876) (lf 3539313) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 7717969971) (lf 117657945423896) (lf 7717969971) (lf 7717969971)) (node (lf 14832738501) (lf 738675560972320788) (lf 14832738501) (lf 14832738501)) (node (lf 1957999) (lf 1153029267886997542) (lf 1957999) (lf 1957999)))) (node (node (node (lf 2483134469) (lf 1693418338862825560) (lf 2483134469) (lf 2483134469)) (node (lf 10478164998020038606860) (lf 11275624488) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 3825655849) (lf 7896071241543333707806) (lf 3825655849) (lf 3825655849)) (node (lf 1777753) (lf 9002839845076273135624) (lf 1777753) (lf 1777753))) (node (node (lf 7379454313395251101828) (lf 3522845) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 57727112241189) (lf 14362894422) (lf 57727112241189) (lf 57727112241189)) (node (lf 4362592287) (lf 7896125292435443646508) (lf 4362592287) (lf 4362592287)) (node (lf 1585320401457348696) (lf 9003074035555431710734) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 11745353871) (lf 3293515) (lf 11745353871) (lf 11745353871)) (node (lf 61026049777679) (lf 6198817661073102192664) (lf 61026049777679) (lf 61026049777679)) (node (lf 48933166948361) (lf 117659958689846) (lf 48933166948361) (lf 48933166948361)) (node (lf 16577781927) (lf 127556637229126) (lf 16577781927) (lf 16577781927))) (node (node (lf 87421443301523) (lf 819744752043212816) (lf 87421443301523) (lf 87421443301523)) (node (lf 93091568025198314593337380) (lf 8264898035527627112476) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 16040648847) (lf 14496522328) (lf 16040648847) (lf 16040648847)) (node (lf 62129856946281) (lf 1153049060304551992) (lf 62129856946281) (lf 62129856946281)))) (node (node (node (lf 1105927) (lf 17248952545) (lf 1105927) (lf 1105927)) (node (lf 87421510402190) (lf 918829992434565166) (lf 87421510402190) (lf 87421510402190)) (node (lf 106115288719513) (lf 7895981175048344272936) (lf 106115288719513) (lf 106115288719513)) (node (lf 6510288969) (lf 1153040260990173192) (lf 6510288969) (lf 6510288969))) (node (node (lf 42334217674763) (lf 3326247) (lf 42334217674763) (lf 42334217674763)) (node (lf 11342766217) (lf 6641530507245635469328) (lf 11342766217) (lf 11342766217)) (node (lf 1441187619047702584) (lf 8264961095818015064110) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1925351) (lf 108861718052886) (lf 1925351) (lf 1925351))) (node (node (lf 1543675923) (lf 3391835) (lf 1543675923) (lf 1543675923)) (node (lf 131403384938639) (lf 6641602569237720039448) (lf 131403384938639) (lf 131403384938639)) (node (lf 14564270277) (lf 131954281152576) (lf 14564270277) (lf 14564270277)) (node (lf 1080992019110461608) (lf 130857722298476) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 6715326495144419672198) (lf 107212584943640) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 9002857885867424759972) (lf 98966515908636) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 15101173905) (lf 1098968479434702884) (lf 15101173905) (lf 15101173905)) (node (lf 17248952557) (lf 1153040265016705092) (lf 17248952557) (lf 17248952557)))) (node (node (node (lf 11208351879) (lf 3514795) (lf 11208351879) (lf 11208351879)) (node (lf 88255274414894044026257412) (lf 12214362166) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 516147) (lf 7896071247040891846696) (lf 516147) (lf 516147)) (node (lf 761931) (lf 118756651761676) (lf 761931) (lf 761931))) (node (node (lf 86321394720901) (lf 3359031) (lf 86321394720901) (lf 86321394720901)) (node (lf 3154485291) (lf 774698306382430224) (lf 3154485291) (lf 3154485291)) (node (lf 1630403) (lf 131953073193006) (lf 1630403) (lf 1630403)) (node (lf 7315693637) (lf 130852890460196) (lf 7315693637) (lf 7315693637))) (node (node (lf 46732801187861) (lf 3309929) (lf 46732801187861) (lf 46732801187861)) (node (lf 16174817453) (lf 100065759117336) (lf 16174817453) (lf 16174817453)) (node (lf 15772262603) (lf 1080981565829988436) (lf 15772262603) (lf 15772262603)) (node (lf 62129722662989) (lf 9002839860469435924516) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 48932092846089) (lf 1080953531236483100) (lf 48932092846089) (lf 48932092846089)) (node (lf 93696104730989123407757334) (lf 123155772080156) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 64327403610133) (lf 78074452492296) (lf 64327403610133) (lf 64327403610133)) (node (lf 7852679253) (lf 1153051261475323992) (lf 7852679253) (lf 7852679253))))) (node (node (node (node (lf 1204363) (lf 16577650871) (lf 1204363) (lf 1204363)) (node (lf 237595) (lf 10603487262) (lf 237595) (lf 237595)) (node (lf 9076626847213796245654) (lf 95668115193886) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 135804250415303) (lf 17180983304) (lf 135804250415303) (lf 135804250415303))) (node (node (lf 79791760605869320014209028) (lf 3162391) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 88859811120685952352403462) (lf 13690830915) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 4094074925) (lf 7527082324569524437036) (lf 4094074925) (lf 4094074925)) (node (lf 6241820701) (lf 108861181181966) (lf 6241820701) (lf 6241820701))) (node (node (lf 87420906365067) (lf 3227973) (lf 87420906365067) (lf 87420906365067)) (node (lf 12684992677) (lf 112159850332176) (lf 12684992677) (lf 12684992677)) (node (lf 118210990497927) (lf 7379562420672666271798) (lf 118210990497927) (lf 118210990497927)) (node (lf 7449927719) (lf 134152767569976) (lf 7449927719) (lf 7449927719))) (node (node (lf 30238650343447) (lf 3252619) (lf 30238650343447) (lf 30238650343447)) (node (lf 12282388627) (lf 6346391615862070296604) (lf 12282388627) (lf 12282388627)) (node (lf 14832738445) (lf 10403102742) (lf 14832738445) (lf 14832738445)) (node (lf 13503521126143666995246) (lf 1153049059096592422) (lf 13503521126143666995246) (lf 13503521126143666995246)))) (node (node (node (lf 4630814725) (lf 1693417238545760312) (lf 4630814725) (lf 4630814725)) (node (lf 846763051944411276) (lf 864785690750451747) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 4362543157) (lf 109961766567966) (lf 4362543157) (lf 4362543157)) (node (lf 48934106603545) (lf 8560172030501967134728) (lf 48934106603545) (lf 48934106603545))) (node (node (lf 1138699) (lf 3473695) (lf 1138699) (lf 1138699)) (node (lf 31338833158153) (lf 15033983072) (lf 31338833158153) (lf 31338833158153)) (node (lf 12953575607) (lf 1008900880974118956) (lf 12953575607) (lf 12953575607)) (node (lf 15101305049) (lf 107762072190996) (lf 15101305049) (lf 15101305049))) (node (node (lf 1224988445433233416) (lf 3490125) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 11142328850567594852366) (lf 711652309645639704) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 12101460469257547055112) (lf 8265042170506912530496) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 7047274537) (lf 135253218738246) (lf 7047274537) (lf 7047274537))) (node (node (lf 100615985504407) (lf 9663963152) (lf 100615985504407) (lf 100615985504407)) (node (lf 101716973740181) (lf 8855211860285916020764) (lf 101716973740181) (lf 101716973740181)) (node (lf 1974477) (lf 15838699628) (lf 1974477) (lf 1974477)) (node (lf 132507192107241) (lf 1153052358839484472) (lf 132507192107241) (lf 132507192107241)))) (node (node (node (lf 4764803079) (lf 141303352131776) (lf 4764803079) (lf 4764803079)) (node (lf 319523) (lf 11677491246) (lf 319523) (lf 319523)) (node (lf 101716973658265) (lf 7379481348182792060968) (lf 101716973658265) (lf 101716973658265)) (node (lf 103971162662587912732344344) (lf 1153055654153191432) (lf 103971162662587912732344344) (lf 103971162662587912732344344))) (node (node (lf 24740957921293) (lf 3391789) (lf 24740957921293) (lf 24740957921293)) (node (lf 128104447402121) (lf 8264843985735028801552) (lf 128104447402121) (lf 128104447402121)) (node (lf 175926223011896) (lf 864786791604420654) (lf 175926223011896) (lf 175926223011896)) (node (lf 1990891) (lf 130851950936086) (lf 1990891) (lf 1990891))) (node (node (lf 12013723795) (lf 3408225) (lf 12013723795) (lf 12013723795)) (node (lf 11745468561) (lf 94568200896536) (lf 11745468561) (lf 11745468561)) (node (lf 119310502109321) (lf 1080973869248577608) (lf 119310502109321) (lf 119310502109321)) (node (lf 1080992018976014504) (lf 134156391448686) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 7896026205551489900678) (lf 13087473688) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 9002857885867424645268) (lf 864776895999770652) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 16175079569) (lf 1044926383417786406) (lf 16175079569) (lf 16175079569)) (node (lf 1974505) (lf 1153056757691367492) (lf 1974505) (lf 1974505)))) (node (node (node (lf 13356032135) (lf 3211529) (lf 13356032135) (lf 13356032135)) (node (lf 125906229469349) (lf 12885426211) (lf 125906229469349) (lf 125906229469349)) (node (lf 417835) (lf 900812290088566824) (lf 417835) (lf 417835)) (node (lf 1007711) (lf 135249326424076) (lf 1007711) (lf 1007711))) (node (node (lf 112710479093893) (lf 3506487) (lf 112710479093893) (lf 112710479093893)) (node (lf 11611234443) (lf 8264925050528321617936) (lf 11611234443) (lf 11611234443)) (node (lf 97926681079912863791333380) (lf 8264961099116549947444) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 6778560549) (lf 101166210285606) (lf 6778560549) (lf 6778560549))) (node (node (lf 83418980840616371656237060) (lf 3244397) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 16174620817) (lf 105563317338136) (lf 16174620817) (lf 16174620817)) (node (lf 1679437) (lf 16107044948) (lf 1679437) (lf 1679437)) (node (lf 13429734148749317144652) (lf 1153040262869221412) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 84122774184073) (lf 756694358199435294) (lf 84122774184073) (lf 84122774184073)) (node (lf 135802102669491) (lf 6715371534432717832222) (lf 135802102669491) (lf 135802102669491)) (node (lf 102762974726248130400632852) (lf 8559955857719852957704) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 7852564533) (lf 9003074085033454960744) (lf 7852564533) (lf 7852564533)))))) (node (node (node (node (node (lf 155653) (lf 134706416615604) (lf 1153056760912593012) (lf 155653)) (node (lf 119309428007063) (lf 878301993499017246) (lf 119309428007063) (lf 119309428007063)) (node (lf 135802102669479) (lf 8264898036627138740254) (lf 135802102669479) (lf 135802102669479)) (node (lf 48934106488855) (lf 90169080578056) (lf 48934106488855) (lf 48934106488855))) (node (node (lf 40133315338247) (lf 3244301) (lf 40133315338247) (lf 40133315338247)) (node (lf 8412526040113757855906) (lf 963880284506996808) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1548443) (lf 112161460944936) (lf 1548443) (lf 1548443)) (node (lf 1810635) (lf 1153040261258608652) (lf 1810635) (lf 1810635))) (node (node (lf 7527046280383705464964) (lf 3522875) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1417261) (lf 7084369458605781860368) (lf 1417261) (lf 1417261)) (node (lf 8412634141899923931268) (lf 8265006135112823734324) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16443613413) (lf 129753513033766) (lf 16443613413) (lf 16443613413))) (node (node (lf 99516339658901) (lf 3285391) (lf 99516339658901) (lf 99516339658901)) (node (lf 1080969475363537040) (lf 8855355973274968883224) (lf 1080969475363537040) (lf 1080969475363537040)) (node (lf 12249052438445024641036) (lf 828747552714588168) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 132507057823917) (lf 1153055656032239652) (lf 132507057823917) (lf 132507057823917)))) (node (node (node (lf 7158066364012550996100) (lf 7986815065) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1269907) (lf 864783498371137576) (lf 1269907) (lf 1269907)) (node (lf 31339772813353) (lf 7084369466302363254814) (lf 31339772813353) (lf 31339772813353)) (node (lf 135804116164759) (lf 1153011673687425032) (lf 135804116164759) (lf 135804116164759))) (node (node (lf 92919001325701) (lf 3424537) (lf 92919001325701) (lf 92919001325701)) (node (lf 8486322024707362447522) (lf 1335380) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 12953559197) (lf 7527136367765052981292) (lf 12953559197) (lf 12953559197)) (node (lf 123160135041180) (lf 135249460641806) (lf 123160135041180) (lf 123160135041180))) (node (node (lf 10671497359) (lf 3211591) (lf 10671497359) (lf 10671497359)) (node (lf 130303739076749) (lf 131951059927056) (lf 130303739076749) (lf 130303739076749)) (node (lf 48933166964805) (lf 105565330604086) (lf 48933166964805) (lf 48933166964805)) (node (lf 16577798375) (lf 127556503011396) (lf 16577798375) (lf 16577798375))) (node (node (lf 47832446984211) (lf 3449251) (lf 47832446984211) (lf 47832446984211)) (node (lf 29140480991253) (lf 8855148809891132719132) (lf 29140480991253) (lf 29140480991253)) (node (lf 1663175) (lf 12349038648) (lf 1663175) (lf 1663175)) (node (lf 16175194287) (lf 8560262128882793775160) (lf 16175194287) (lf 16175194287)))) (node (node (node (lf 10000375941) (lf 17248936127) (lf 10000375941) (lf 10000375941)) (node (lf 1302559) (lf 11543273516) (lf 1302559) (lf 1302559)) (node (lf 4362543145) (lf 8265105202209998159902) (lf 4362543145) (lf 4362543145)) (node (lf 5973401625) (lf 8560181037701221892104) (lf 5973401625) (lf 5973401625))) (node (node (lf 13624254603) (lf 3260709) (lf 13624254603) (lf 13624254603)) (node (lf 10920940896786378440712) (lf 6198790635077291409424) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 12819292319) (lf 131952938975276) (lf 12819292319) (lf 12819292319)) (node (lf 843877) (lf 135249863294996) (lf 843877) (lf 843877))) (node (node (lf 9731956877) (lf 3539285) (lf 9731956877) (lf 9731956877)) (node (lf 11745419407) (lf 7084306412609045069848) (lf 11745419407) (lf 11745419407)) (node (lf 110514274869385) (lf 963875879145603136) (lf 110514274869385) (lf 110514274869385)) (node (lf 7047028777) (lf 134154915053656) (lf 7047028777) (lf 7047028777))) (node (node (lf 100615985488019) (lf 774708756306296856) (lf 100615985488019) (lf 100615985488019)) (node (lf 134702859493557) (lf 7527055294175667142684) (lf 134702859493557) (lf 134702859493557)) (node (lf 1974497) (lf 16509788278) (lf 1974497) (lf 1974497)) (node (lf 17248952559) (lf 8560181070686570725444) (lf 17248952559) (lf 17248952559)))) (node (node (node (lf 4764917767) (lf 3227907) (lf 4764917767) (lf 4764917767)) (node (lf 1351717) (lf 98966985932852) (lf 1351717) (lf 1351717)) (node (lf 864792845495894168) (lf 7084360464600666636328) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 123159866687688) (lf 82472767504396) (lf 123159866687688) (lf 123159866687688))) (node (node (lf 42334217805837) (lf 3408175) (lf 42334217805837) (lf 42334217805837)) (node (lf 128105521160357) (lf 86871082516496) (lf 128105521160357) (lf 128105521160357)) (node (lf 17248559289) (lf 918829987132964910) (lf 17248559289) (lf 17248559289)) (node (lf 8929278100447367282850) (lf 1153040261929697302) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 29139004465171) (lf 3539297) (lf 29139004465171) (lf 29139004465171)) (node (lf 12953444497) (lf 6715425574329711493144) (lf 12953444497) (lf 12953444497)) (node (lf 128107668906121) (lf 131954818023496) (lf 128107668906121) (lf 128107668906121)) (node (lf 15906726059) (lf 17181884534) (lf 15906726059) (lf 15906726059))) (node (node (lf 48929945346069) (lf 810737553593761820) (lf 48929945346069) (lf 48929945346069)) (node (lf 65424767508503) (lf 8265060165114212745244) (lf 65424767508503) (lf 65424767508503)) (node (lf 5704933395) (lf 972886381565771846) (lf 5704933395) (lf 5704933395)) (node (lf 111830139851395719213236274) (lf 1153049061244076102) (lf 111830139851395719213236274) (lf 111830139851395719213236274))))) (node (node (node (node (lf 1204357) (lf 7986896951) (lf 1204357) (lf 1204357)) (node (lf 119309428007049) (lf 918823944785068062) (lf 119309428007049) (lf 119309428007049)) (node (lf 135801968418967) (lf 8855211861385427648542) (lf 135801968418967) (lf 135801968418967)) (node (lf 103367511432038939215151174) (lf 108860778528776) (lf 103367511432038939215151174) (lf 103367511432038939215151174))) (node (node (lf 40134926016521) (lf 3440913) (lf 40134926016521) (lf 40134926016521)) (node (lf 1368103) (lf 13423370312) (lf 1368103) (lf 1368103)) (node (lf 1466539) (lf 8855401018067335692328) (lf 1466539) (lf 1466539)) (node (lf 1663131) (lf 81373390077966) (lf 1663131) (lf 1663131))) (node (node (lf 1171471) (lf 3440961) (lf 1171471) (lf 1171471)) (node (lf 11068532865973856059428) (lf 864770298930003984) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 12027736550504451858498) (lf 8265060178308352278580) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 16443547813) (lf 17181229094) (lf 16443547813) (lf 16443547813))) (node (node (lf 810733705035423890) (lf 3457393) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 3691421747) (lf 10201235480) (lf 3691421747) (lf 3691421747)) (node (lf 13758980293) (lf 1062926486128656396) (lf 13758980293) (lf 13758980293)) (node (lf 8855504637150434525356) (lf 9002839861568947552294) (lf 8855504637150434525356) (lf 8855504637150434525356)))) (node (node (node (lf 2483101701) (lf 7852597305) (lf 2483101701) (lf 2483101701)) (node (lf 10478020865789331144716) (lf 1008898686447255592) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 35737953558553) (lf 7379562407478526738462) (lf 35737953558553) (lf 35737953558553)) (node (lf 1108004270019068054) (lf 1153012773199069192) (lf 1108004270019068054) (lf 1108004270019068054))) (node (node (lf 110512261243017) (lf 3440925) (lf 110512261243017) (lf 110512261243017)) (node (lf 1384489) (lf 14362001443) (lf 1384489) (lf 1384489)) (node (lf 1564735) (lf 105564659515436) (lf 1564735) (lf 1564735)) (node (lf 1843297) (lf 9002893891570336563214) (lf 1843297) (lf 1843297))) (node (node (lf 96217938911367) (lf 3342663) (lf 96217938911367) (lf 96217938911367)) (node (lf 61026049810471) (lf 8264843990133075312664) (lf 61026049810471) (lf 61026049810471)) (node (lf 48933166964745) (lf 12214501430) (lf 48933166964745) (lf 48933166964745)) (node (lf 16040911047) (lf 135253084520516) (lf 16040911047) (lf 16040911047))) (node (node (lf 47832446984199) (lf 3219847) (lf 47832446984199) (lf 47832446984199)) (node (lf 64325255864341) (lf 6641584557038233780252) (lf 64325255864341) (lf 64325255864341)) (node (lf 1630351) (lf 13288562758) (lf 1630351) (lf 1630351)) (node (lf 16040911023) (lf 8707908139066776682552) (lf 16040911023) (lf 16040911023)))) (node (node (node (lf 13221666949) (lf 17181884606) (lf 13221666949) (lf 13221666949)) (node (lf 10551960982613777399822) (lf 878301994572759086) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 101717107974313) (lf 131951999451166) (lf 101717107974313) (lf 101717107974313)) (node (lf 5973385289) (lf 8560262102494514708488) (lf 5973385289) (lf 5973385289))) (node (node (lf 15944059559947) (lf 3211559) (lf 15944059559947) (lf 15944059559947)) (node (lf 92919941079177) (lf 684626313834856464) (lf 92919941079177) (lf 92919941079177)) (node (lf 1564831) (lf 98967723868206) (lf 1564831) (lf 1564831)) (node (lf 1990885) (lf 1153055654958497812) (lf 1990885) (lf 1990885))) (node (node (lf 9731940489) (lf 3539287) (lf 9731940489) (lf 9731940489)) (node (lf 16040452239) (lf 8264898033328603856920) (lf 16040452239) (lf 16040452239)) (node (lf 128107668906183) (lf 8855401031261475225664) (lf 128107668906183) (lf 128107668906183)) (node (lf 128108474212521) (lf 134155988795496) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 118208171532423) (lf 918823944382414872) (lf 118208171532423) (lf 118208171532423)) (node (lf 103915996881045) (lf 7379508363183486566428) (lf 103915996881045) (lf 103915996881045)) (node (lf 16174915785) (lf 882795697320525860) (lf 16174915785) (lf 16174915785)) (node (lf 16175177961) (lf 8560262135479863541828) (lf 16175177961) (lf 16175177961)))) (node (node (node (lf 11208302727) (lf 3350935) (lf 11208302727) (lf 11208302727)) (node (lf 88255274414894044227608610) (lf 878307492667850806) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 499755) (lf 7084369471799921393704) (lf 499755) (lf 499755)) (node (lf 123159866572952) (lf 101164465455116) (lf 123159866572952) (lf 123159866572952))) (node (node (lf 95118293049483) (lf 3424565) (lf 95118293049483) (lf 95118293049483)) (node (lf 128105521160329) (lf 8855193839290336739344) (lf 128105521160329) (lf 128105521160329)) (node (lf 614467) (lf 11677630510) (lf 614467) (lf 614467)) (node (lf 7047258181) (lf 118758262374436) (lf 7047258181) (lf 7047258181))) (node (node (lf 46731190542357) (lf 3342691) (lf 46731190542357) (lf 46731190542357)) (node (lf 11611218065) (lf 98966247473176) (lf 11611218065) (lf 11611218065)) (node (lf 5167996939) (lf 123158993305676) (lf 5167996939) (lf 5167996939)) (node (lf 62129722712141) (lf 1153012775078117412) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 31337759285257) (lf 918823944650850332) (lf 31337759285257) (lf 31337759285257)) (node (lf 93696104730989123407855654) (lf 10469670940) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1089988771729391762) (lf 5460866824533992112136) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16577880243) (lf 9076843038133824847960) (lf 16577880243) (lf 16577880243))))) (node (node (node (node (lf 1204359) (lf 16577880247) (lf 1204359) (lf 1204359)) (node (lf 7969822186296669536392) (lf 107212987596830) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 7010591510958326464662) (lf 783713202218582046) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 119311441748167) (lf 130851011411976) (lf 119311441748167) (lf 119311441748167))) (node (node (lf 79791760605864921497911300) (lf 3178773) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 88859811120685952419553314) (lf 963882481382768716) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 4362575925) (lf 131952670539816) (lf 4362575925) (lf 4362575925)) (node (lf 6510321741) (lf 91268994875406) (lf 6510321741) (lf 6510321741))) (node (node (lf 25840603750411) (lf 3547567) (lf 25840603750411) (lf 25840603750411)) (node (lf 11611234469) (lf 8855337954478412857360) (lf 11611234469) (lf 11611234469)) (node (lf 12027736550504384708614) (lf 117659824472116) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7047274567) (lf 127555697705016) (lf 7047274567) (lf 7047274567))) (node (node (lf 1237015) (lf 3391859) (lf 1237015) (lf 1237015)) (node (lf 12282405043) (lf 123155503644696) (lf 12282405043) (lf 12282405043)) (node (lf 15906480325) (lf 747682760227078164) (lf 15906480325) (lf 15906480325)) (node (lf 62129856929839) (lf 1153030367398641702) (lf 62129856929839) (lf 62129856929839)))) (node (node (node (lf 4630618117) (lf 1693418338862825528) (lf 4630618117) (lf 4630618117)) (node (lf 85837127663780156267462668) (lf 13087604776) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 3825655833) (lf 8265006123018195828766) (lf 3825655833) (lf 3825655833)) (node (lf 53332287348821) (lf 1153022668803866632) (lf 53332287348821) (lf 53332287348821))) (node (node (lf 7379454317793297612932) (lf 3359007) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 31338833174537) (lf 15033172003) (lf 31338833174537) (lf 31338833174537)) (node (lf 4228309039) (lf 8265060173910305767468) (lf 4228309039) (lf 4228309039)) (node (lf 193520556818524) (lf 82473304375316) (lf 193520556818524) (lf 193520556818524))) (node (node (lf 6420178585566483398790) (lf 3391821) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 11142112669538808283150) (lf 6420178589958019465240) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 57729259970569) (lf 123157516910646) (lf 57729259970569) (lf 57729259970569)) (node (lf 15503777959) (lf 129755660517446) (lf 15503777959) (lf 15503777959))) (node (node (lf 100615582834835) (lf 79170474631184) (lf 100615582834835) (lf 100615582834835)) (node (lf 93091568025198314593337364) (lf 92369446043676) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 130855441318030) (lf 15570526312) (lf 130855441318030) (lf 130855441318030)) (node (lf 202317723713644) (lf 9003074058645175894072) (lf 202317723713644) (lf 202317723713644)))) (node (node (node (lf 1006706695) (lf 17248952513) (lf 1006706695) (lf 1006706695)) (node (lf 104464276209814) (lf 95668451049518) (lf 104464276209814) (lf 104464276209814)) (node (lf 101717107875993) (lf 94569274638376) (lf 101717107875993) (lf 101717107875993)) (node (lf 53332287234073) (lf 8707908112678497615880) (lf 53332287234073) (lf 53332287234073))) (node (node (lf 15944059559941) (lf 3375401) (lf 15944059559941) (lf 15944059559941)) (node (lf 15637749927) (lf 6715317483540607893520) (lf 15637749927) (lf 15637749927)) (node (lf 1441187619047702584) (lf 8855256906177794457646) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1990887) (lf 118757322850326) (lf 1990887) (lf 1990887))) (node (node (lf 10134659219) (lf 3440987) (lf 10134659219) (lf 10134659219)) (node (lf 8781505959233624260750) (lf 774702704428941336) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 15638012101) (lf 918844280784126024) (lf 15638012101) (lf 15638012101)) (node (lf 8855486620552901755048) (lf 134156257230956) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 7895918115861830975622) (lf 10200834072) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 9002857885867424759956) (lf 7527091322972686172188) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 16174915729) (lf 882796796832153638) (lf 16174915729) (lf 16174915729)) (node (lf 1974509) (lf 1153049061109858372) (lf 1974509) (lf 1974509)))) (node (node (node (lf 13355835527) (lf 3547567) (lf 13355835527) (lf 13355835527)) (node (lf 99517413531813) (lf 13087719478) (lf 99517413531813) (lf 99517413531813)) (node (lf 516139) (lf 8265006128515753967656) (lf 516139) (lf 516139)) (node (lf 1007709) (lf 127552744914956) (lf 1007709) (lf 1007709))) (node (node (lf 95118293082253) (lf 3408183) (lf 95118293082253) (lf 95118293082253)) (node (lf 3154468875) (lf 94567664025616) (lf 3154468875) (lf 3154468875)) (node (lf 1663171) (lf 7084369478396991160372) (lf 1663171) (lf 1663171)) (node (lf 7315693605) (lf 134151425392676) (lf 7315693605) (lf 7315693605))) (node (node (lf 83417800140907063963435012) (lf 3359083) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 16174653585) (lf 864774696976515096) (lf 16174653585) (lf 16174653585)) (node (lf 13758980235) (lf 14362001492) (lf 13758980235) (lf 13758980235)) (node (lf 62129722662957) (lf 1153022670682914852) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 10330573028832560988180) (lf 10940022812) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 93696104730988573316399126) (lf 131951865233436) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 64327135043605) (lf 9002650693891923230728) (lf 64327135043605) (lf 64327135043605)) (node (lf 7852679221) (lf 9076897081329353392216) (lf 7852679221) (lf 7852679221))))) (node (node (node (node (lf 1335435) (lf 1112522164304265398) (lf 1335435) (lf 1335435)) (node (lf 253979) (lf 10940039198) (lf 253979) (lf 253979)) (node (lf 9076653869361651826838) (lf 7084360459103108497438) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 119311441649815) (lf 6125057697579801018376) (lf 119311441649815) (lf 119311441649815))) (node (node (lf 84122371432583) (lf 3211543) (lf 84122371432583) (lf 84122371432583)) (node (lf 100617059377319) (lf 13691805772) (lf 100617059377319) (lf 100617059377319)) (node (lf 4094074909) (lf 8264952087519248678956) (lf 4094074909) (lf 4094074909)) (node (lf 6241755165) (lf 118756785979406) (lf 6241755165) (lf 6241755165))) (node (node (lf 96216999387275) (lf 3260741) (lf 96216999387275) (lf 96216999387275)) (node (lf 11611185293) (lf 1008885487811330064) (lf 11611185293) (lf 11611185293)) (node (lf 15503909063) (lf 7527136373262611120182) (lf 15503909063) (lf 15503909063)) (node (lf 7986798663) (lf 135252279214136) (lf 7986798663) (lf 7986798663))) (node (node (lf 47830836387863) (lf 3309943) (lf 47830836387863) (lf 47830836387863)) (node (lf 16308953267) (lf 6641539521041959993372) (lf 16308953267) (lf 16308953267)) (node (lf 15906480269) (lf 11007123492) (lf 15906480269) (lf 15906480269)) (node (lf 1648378493627318318) (lf 1153051258119880742) (lf 1648378493627318318) (lf 1648378493627318318)))) (node (node (node (lf 9463472261) (lf 1007731) (lf 9463472261) (lf 9463472261)) (node (lf 990878240020267148) (lf 864785697394393132) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 31339638497305) (lf 7896125284738862252062) (lf 31339638497305) (lf 31339638497305)) (node (lf 53332287348809) (lf 8707745983091911983112) (lf 53332287348809) (lf 53332287348809))) (node (node (lf 1006739467) (lf 3522847) (lf 1006739467) (lf 1006739467)) (node (lf 57728185999397) (lf 16107462768) (lf 57728185999397) (lf 57728185999397)) (node (lf 12953575599) (lf 11543412780) (lf 12953575599) (lf 12953575599)) (node (lf 141302345474265) (lf 118757188632596) (lf 141302345474265) (lf 141302345474265))) (node (node (lf 149534722342924) (lf 3391829) (lf 149534722342924) (lf 149534722342924)) (node (lf 11142328850567594819598) (lf 8264852997332330070040) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 12101532535098123517960) (lf 109964048269376) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 7584161893) (lf 17181491270) (lf 7584161893) (lf 7584161893))) (node (node (lf 118208171548823) (lf 10939924496) (lf 118208171548823) (lf 118208171548823)) (node (lf 134702591025331) (lf 94568469331996) (lf 134702591025331) (lf 134702591025331)) (node (lf 1679505) (lf 16375832692) (lf 1679505) (lf 1679505)) (node (lf 141303419363565) (lf 9076897063737167347768) (lf 141303419363565) (lf 141303419363565)))) (node (node (node (lf 1543626759) (lf 3162371) (lf 1543626759) (lf 1543626759)) (node (lf 1351843) (lf 13087653934) (lf 1351843) (lf 1351843)) (node (lf 106115288604825) (lf 7527055300772736909352) (lf 106115288604825) (lf 106115288604825)) (node (lf 123709622509769) (lf 1153056753664835592) (lf 123709622509769) (lf 123709622509769))) (node (node (lf 42333143965709) (lf 3440941) (lf 42333143965709) (lf 42333143965709)) (node (lf 12416524453) (lf 85771570872336) (lf 12416524453) (lf 12416524453)) (node (lf 12953575609) (lf 105564793733166) (lf 12953575609) (lf 12953575609)) (node (lf 1925315) (lf 134150485868566) (lf 1925315) (lf 1925315))) (node (node (lf 14161207443) (lf 3440993) (lf 14161207443) (lf 14161207443)) (node (lf 16174669997) (lf 783709903683698712) (lf 16174669997) (lf 16174669997)) (node (lf 128106595131529) (lf 13422461000) (lf 128106595131529) (lf 128106595131529)) (node (lf 7449976939) (lf 135255903092846) (lf 7449976939) (lf 7449976939))) (node (node (lf 7896026205551422750854) (lf 734173611149213724) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1499191) (lf 8265006121918684200988) (lf 1499191) (lf 1499191)) (node (lf 1080987069563076752) (lf 1098979474550980664) (lf 1080987069563076752) (lf 1080987069563076752)) (node (lf 2105585) (lf 8560262136579375169606) (lf 2105585) (lf 2105585)))) (node (node (node (lf 7305658333200028598407) (lf 3293449) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 99517413499013) (lf 12886237248) (lf 99517413499013) (lf 99517413499013)) (node (lf 94905178124558540946620442) (lf 8265042157312772997160) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 680011) (lf 17181016076) (lf 680011) (lf 680011))) (node (node (lf 112711552835717) (lf 3522871) (lf 112711552835717) (lf 112711552835717)) (node (lf 15772000427) (lf 95667175669776) (lf 15772000427) (lf 15772000427)) (node (lf 97926681115941660810297348) (lf 100067638165556) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15906709733) (lf 107763280150566) (lf 15906709733) (lf 15906709733))) (node (node (lf 86321931657363) (lf 3260781) (lf 86321931657363) (lf 86321931657363)) (node (lf 16174817425) (lf 900803493995544600) (lf 16174817425) (lf 16174817425)) (node (lf 59928551710789) (lf 123159664394326) (lf 59928551710789) (lf 59928551710789)) (node (lf 13429734148749317144620) (lf 8707908128071660404772) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 101715094462613) (lf 774708756708950046) (lf 101715094462613) (lf 101715094462613)) (node (lf 105015777091751) (lf 7084306415907579953182) (lf 105015777091751) (lf 105015777091751)) (node (lf 102762974708232082422267924) (lf 8707529810309797806088) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 7852433461) (lf 9076897090125446414440) (lf 7852433461) (lf 7852433461)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 134706416615604) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 101715094446217) (lf 864780749256523806) (lf 101715094446217) (lf 101715094446217)) (node (lf 135802102669463) (lf 8855193846986918133790) (lf 135802102669463) (lf 135802102669463)) (node (lf 65426915254295) (lf 91268592222216) (lf 65426915254295) (lf 65426915254295))) (node (node (lf 13745036271621) (lf 3244303) (lf 13745036271621) (lf 13745036271621)) (node (lf 8412490009117514285188) (lf 1080973869248479267) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1564851) (lf 1008898681950863400) (lf 1564851) (lf 1564851)) (node (lf 1810587) (lf 1153049057351761932) (lf 1810587) (lf 1810587))) (node (node (lf 7527046286980976582794) (lf 3350935) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 59926403964965) (lf 819734302656217104) (lf 59926403964965) (lf 59926403964965)) (node (lf 1026930679425286276) (lf 105565196386356) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 15906676933) (lf 130853024677926) (lf 15906676933) (lf 15906676933))) (node (node (lf 99516071190661) (lf 3309935) (lf 99516071190661) (lf 99516071190661)) (node (lf 1080969475363504272) (lf 112160387203096) (lf 1080969475363504272) (lf 1080969475363504272)) (node (lf 12249124496039062568972) (lf 140747891343368) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 130307497500845) (lf 8560118003799113007142) (lf 130307497500845) (lf 130307497500845)))) (node (node (node (lf 1089541) (lf 7986815033) (lf 1089541) (lf 1089541)) (node (lf 1269899) (lf 900812295390167080) (lf 1269899) (lf 1269899)) (node (lf 31339772813337) (lf 7527091324072197799966) (lf 31339772813337) (lf 31339772813337)) (node (lf 135804116066455) (lf 6789149491433807593480) (lf 135804116066455) (lf 135804116066455))) (node (node (lf 110511187370117) (lf 3490073) (lf 110511187370117) (lf 110511187370117)) (node (lf 8486285992611741450374) (lf 688195) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 12685058221) (lf 864785692092792876) (lf 12685058221) (lf 12685058221)) (node (lf 6510338135) (lf 17181032462) (lf 6510338135) (lf 6510338135))) (node (node (lf 96217938911371) (lf 3227975) (lf 96217938911371) (lf 96217938911371)) (node (lf 8707709974640019669132) (lf 5829873772398985314328) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 57729259987013) (lf 109963377180726) (lf 57729259987013) (lf 57729259987013)) (node (lf 15638257863) (lf 129755526299716) (lf 15638257863) (lf 15638257863))) (node (node (lf 30238650327047) (lf 3506553) (lf 30238650327047) (lf 30238650327047)) (node (lf 33538930286629) (lf 86871887822876) (lf 33538930286629) (lf 33538930286629)) (node (lf 1958091) (lf 13154607172) (lf 1958091) (lf 1958091)) (node (lf 16175194287) (lf 9002983986652628320312) (lf 16175194287) (lf 16175194287)))) (node (node (node (lf 11074117765) (lf 16577847487) (lf 11074117765) (lf 11074117765)) (node (lf 10551816850382935736334) (lf 13087637548) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 4362543129) (lf 8855401012569777553438) (lf 4362543129) (lf 4362543129)) (node (lf 53332287332425) (lf 8707754990291166740488) (lf 53332287332425) (lf 53332287332425))) (node (node (lf 11476787339) (lf 3309861) (lf 11476787339) (lf 11476787339)) (node (lf 10920940896786378424328) (lf 6641512492847125954576) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 1564855) (lf 7084360467899201519662) (lf 1564855) (lf 1564855)) (node (lf 106994141370981130044981282) (lf 17181081620) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 9731956873) (lf 3359063) (lf 9731956873) (lf 9731956873)) (node (lf 16040452263) (lf 7379454317788934766616) (lf 16040452263) (lf 16040452263)) (node (lf 14564270279) (lf 1008911876090396736) (lf 14564270279) (lf 14564270279)) (node (lf 108807456308923179341512744) (lf 135254426697816) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 118208171532435) (lf 878297595049787416) (lf 118208171532435) (lf 118208171532435)) (node (lf 101716973625493) (lf 8264925057125391384604) (lf 101716973625493) (lf 101716973625493)) (node (lf 1843345) (lf 2097179) (lf 1843345) (lf 1843345)) (node (lf 17248952559) (lf 8707755023276515573828) (lf 17248952559) (lf 17248952559)))) (node (node (node (lf 4765048839) (lf 3260675) (lf 4765048839) (lf 4765048839)) (node (lf 29140078370853) (lf 12080930868) (lf 29140078370853) (lf 29140078370853)) (node (lf 864792845361676440) (lf 810740297540993064) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 123159866687640) (lf 8707538819708075819020) (lf 123159866687640) (lf 123159866687640))) (node (node (lf 81000834017446539126980612) (lf 3440943) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12416524425) (lf 6715371526736136437776) (lf 12416524425) (lf 12416524425)) (node (lf 1153027620231151800) (lf 112161863598126) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1876069) (lf 91270471270436) (lf 1876069) (lf 1876069))) (node (node (lf 46731190509587) (lf 3162467) (lf 46731190509587) (lf 46731190509587)) (node (lf 16174817455) (lf 7084360455804573614104) (lf 16174817455) (lf 16174817455)) (node (lf 8560262138234951729288) (lf 963882476215369804) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16040943787) (lf 6789149506826970382372) (lf 16040943787) (lf 16040943787))) (node (node (lf 31337759301641) (lf 864780749122306076) (lf 31337759301641) (lf 31337759301641)) (node (lf 30239992635415) (lf 8855355975473992138780) (lf 30239992635415) (lf 30239992635415)) (node (lf 7718232147) (lf 1044943975603830854) (lf 7718232147) (lf 7718232147)) (node (lf 16577896691) (lf 1153055658313941062) (lf 16577896691) (lf 16577896691))))) (node (node (node (node (lf 1335429) (lf 7986667575) (lf 1335429) (lf 1335429)) (node (lf 828746454143238280) (lf 918841536971112478) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 105015642742935) (lf 94568603549726) (lf 105015642742935) (lf 105015642742935)) (node (lf 103366625961301253300994070) (lf 118756383326216) (lf 103366625961301253300994070) (lf 103366625961301253300994070))) (node (node (lf 40134926082057) (lf 3457297) (lf 40134926082057) (lf 40134926082057)) (node (lf 30239724216359) (lf 112161125466188) (lf 30239724216359) (lf 30239724216359)) (node (lf 1466523) (lf 117659019165736) (lf 1466523) (lf 1466523)) (node (lf 120960373571738) (lf 82472901722126) (lf 120960373571738) (lf 120960373571738))) (node (node (lf 17043571204107) (lf 3473729) (lf 17043571204107) (lf 17043571204107)) (node (lf 11068532857727317475340) (lf 8265006115321614434320) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 12027664485213765386246) (lf 112162266251316) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 15369543845) (lf 107764488110136) (lf 15369543845) (lf 15369543845))) (node (node (lf 810731505810817156) (lf 3482023) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 7717953587) (lf 8265105198911463276568) (lf 7717953587) (lf 7717953587)) (node (lf 13758980237) (lf 10403037198) (lf 13758980237) (lf 13758980237)) (node (lf 1080994218401956012) (lf 1153022670817132582) (lf 1080994218401956012) (lf 1080994218401956012)))) (node (node (node (lf 4630585349) (lf 7852466233) (lf 4630585349) (lf 4630585349)) (node (lf 10478164980977407000588) (lf 1080956280485314600) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 4362543159) (lf 7527136360068471586846) (lf 4362543159) (lf 4362543159)) (node (lf 1108004270018969750) (lf 8560117987306438590472) (lf 1108004270018969750) (lf 1108004270018969750))) (node (node (lf 6198790635083801870468) (lf 3473693) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 31338833174565) (lf 14362632278) (lf 31338833174565) (lf 31338833174565)) (node (lf 4362592311) (lf 109962706092076) (lf 4362592311) (lf 4362592311)) (node (lf 1585320401457348696) (lf 9002983963562884136974) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 10671480967) (lf 3424585) (lf 10671480967) (lf 10671480967)) (node (lf 34637770711055) (lf 8855139800492854706200) (lf 34637770711055) (lf 34637770711055)) (node (lf 57729259986953) (lf 8265105215404137693238) (lf 57729259986953) (lf 57729259986953)) (node (lf 16040911015) (lf 17181474884) (lf 16040911015) (lf 16040911015))) (node (node (lf 84023517438318590189256710) (lf 3416479) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 64324987297813) (lf 7379454319987958022172) (lf 64324987297813) (lf 64324987297813)) (node (lf 1958031) (lf 14496235547) (lf 1958031) (lf 1958031)) (node (lf 1958063) (lf 9003056044246666379320) (lf 1958063) (lf 1958063)))) (node (node (node (lf 13221798021) (lf 17181819070) (lf 13221798021) (lf 13221798021)) (node (lf 86441664369572064459407374) (lf 864786796906020910) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 101717107974297) (lf 6420241649148895789096) (lf 101717107974297) (lf 101717107974297)) (node (lf 48933972287513) (lf 8707836055084459556872) (lf 48933972287513) (lf 48933972287513))) (node (node (lf 42332338626571) (lf 3227943) (lf 42332338626571) (lf 42332338626571)) (node (lf 128104447402149) (lf 83572547584016) (lf 128104447402149) (lf 128104447402149)) (node (lf 1581121) (lf 7084369475098456277038) (lf 1581121) (lf 1581121)) (node (lf 1876163) (lf 101165136543766) (lf 1876163) (lf 1876163))) (node (node (lf 1187981) (lf 3211609) (lf 1187981) (lf 1187981)) (node (lf 131403384971431) (lf 8855193843688383250456) (lf 131403384971431) (lf 131403384971431)) (node (lf 119310502125705) (lf 117660629778496) (lf 119310502125705) (lf 119310502125705)) (node (lf 132506789159081) (lf 135255500439656) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 118209782210711) (lf 89620398899224) (lf 118209782210711) (lf 118209782210711)) (node (lf 134702322458773) (lf 8264952078723155656732) (lf 134702322458773) (lf 134702322458773)) (node (lf 13758963857) (lf 891802896575283236) (lf 13758963857) (lf 13758963857)) (node (lf 16175177961) (lf 8707836088069808390212) (lf 16175177961) (lf 16175177961)))) (node (node (node (lf 13355786375) (lf 3449251) (lf 13355786375) (lf 13355786375)) (node (lf 88255274378863047984037892) (lf 100061195821110) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 499739) (lf 8264961092519480180776) (lf 499739) (lf 499739)) (node (lf 778333) (lf 107761535320076) (lf 778333) (lf 778333))) (node (node (lf 112710479093899) (lf 3506485) (lf 112710479093899) (lf 112710479093899)) (node (lf 8560118005452542083208) (lf 92368640737296) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 680003) (lf 117659421818926) (lf 680003) (lf 680003)) (node (lf 7047258149) (lf 127554355527716) (lf 7047258149) (lf 7047258149))) (node (node (lf 46732801155093) (lf 3178857) (lf 46732801155093) (lf 46732801155093)) (node (lf 16174653609) (lf 7084369463003828371480) (lf 16174653609) (lf 16174653609)) (node (lf 12175328511995280900106) (lf 131955086458956) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 62129722712109) (lf 8560118002699601379364) (lf 62129722712109) (lf 62129722712109))) (node (node (lf 48929945329673) (lf 89620667334684) (lf 48929945329673) (lf 48929945329673)) (node (lf 93696104730989123407855638) (lf 117658213859356) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 64327403610181) (lf 76974940848136) (lf 64327403610181) (lf 64327403610181)) (node (lf 16309182643) (lf 1153049062452035672) (lf 16309182643) (lf 16309182643))))) (node (node (node (node (lf 1335431) (lf 16577781975) (lf 1335431) (lf 1335431)) (node (lf 972878684850667656) (lf 963877533244899358) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 9076653869361651925158) (lf 8264925058224903012382) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 135804250415315) (lf 134149546344456) (lf 135804250415315) (lf 135804250415315))) (node (node (lf 79791760605869319544422404) (lf 3195157) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 88859811084653856798556166) (lf 1080976068271767619) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 4362575917) (lf 7084333445201925619756) (lf 4362575917) (lf 4362575917)) (node (lf 6510321693) (lf 101164599672846) (lf 6510321693) (lf 6510321693))) (node (node (lf 25840603750407) (lf 3178821) (lf 25840603750407) (lf 25840603750407)) (node (lf 11611234445) (lf 109960827043856) (lf 11611234445) (lf 11611234445)) (node (lf 14430052551) (lf 123157382692916) (lf 14430052551) (lf 14430052551)) (node (lf 7047274535) (lf 129754720993336) (lf 7047274535) (lf 7047274535))) (node (node (lf 17044108140563) (lf 3506547) (lf 17044108140563) (lf 17044108140563)) (node (lf 12148170899) (lf 131951596797976) (lf 12148170899) (lf 12148170899)) (node (lf 13758931085) (lf 1044920335634071572) (lf 13758931085) (lf 13758931085)) (node (lf 62129856897071) (lf 1153040263003439142) (lf 62129856897071) (lf 62129856897071)))) (node (node (node (lf 2483200005) (lf 1693418338862694456) (lf 2483200005) (lf 2483200005)) (node (lf 103914386137229) (lf 783720904101576748) (lf 103914386137229) (lf 103914386137229)) (node (lf 35737953542185) (lf 105563719991326) (lf 35737953542185) (lf 35737953542185)) (node (lf 48934106603593) (lf 7305793433487435923464) (lf 48934106603593) (lf 48934106603593))) (node (node (lf 7379454317793767399558) (lf 3408159) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 57728185999399) (lf 15033720928) (lf 57728185999399) (lf 57728185999399)) (node (lf 4228309023) (lf 112161729380396) (lf 4228309023) (lf 4228309023)) (node (lf 193520556818520) (lf 90169885884436) (lf 193520556818520) (lf 193520556818520))) (node (node (lf 1187857) (lf 3440973) (lf 1187857) (lf 1187857)) (node (lf 11142328850567594852390) (lf 6641539518842936737816) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 57730333745161) (lf 131953610063926) (lf 57730333745161) (lf 57730333745161)) (node (lf 1908841) (lf 130855172161606) (lf 1908841) (lf 1908841))) (node (node (lf 118207768879251) (lf 79170474893328) (lf 118207768879251) (lf 118207768879251)) (node (lf 93091568025198314593222676) (lf 774704903452196892) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 1679561) (lf 15570264168) (lf 1679561) (lf 1679561)) (node (lf 202317723713640) (lf 1153051259327840312) (lf 202317723713640) (lf 202317723713640)))) (node (node (node (lf 1543577607) (lf 17248821441) (lf 1543577607) (lf 1543577607)) (node (lf 104464276209806) (lf 963877534318641198) (lf 104464276209806) (lf 104464276209806)) (node (lf 106115288703145) (lf 6715398561528040243240) (lf 106115288703145) (lf 106115288703145)) (node (lf 6510288921) (lf 1153049057083326472) (lf 6510288921) (lf 6510288921))) (node (node (lf 24740152582149) (lf 3457321) (lf 24740152582149) (lf 24740152582149)) (node (lf 101716168335497) (lf 7084252365015470014480) (lf 101716168335497) (lf 101716168335497)) (node (lf 175926223028284) (lf 100067235512366) (lf 175926223028284) (lf 175926223028284)) (node (lf 1892547) (lf 127553416003606) (lf 1892547) (lf 1892547))) (node (node (lf 12013707411) (lf 3318163) (lf 12013707411) (lf 12013707411)) (node (lf 11745468585) (lf 7895981166252251250712) (lf 11745468585) (lf 11745468585)) (node (lf 13490495625) (lf 112163608428616) (lf 13490495625) (lf 13490495625)) (node (lf 1049465172316979368) (lf 135255768875116) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 7896026205551489900690) (lf 10939990040) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 9002839869819446395028) (lf 819740899725983772) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 15101141137) (lf 891803996086911014) (lf 15101141137) (lf 15101141137)) (node (lf 17248952553) (lf 1153052359644790852) (lf 17248952553) (lf 17248952553)))) (node (node (node (lf 11208417415) (lf 3383707) (lf 11208417415) (lf 11208417415)) (node (lf 125905692598437) (lf 900827140743299136) (lf 125905692598437) (lf 125905692598437)) (node (lf 516123) (lf 105564391079976) (lf 516123) (lf 516123)) (node (lf 778323) (lf 129751768203276) (lf 778323) (lf 778323))) (node (node (lf 112710479126669) (lf 3424567) (lf 112710479126669) (lf 112710479126669)) (node (lf 7181033515) (lf 7084333429808762830864) (lf 7181033515) (lf 7181033515)) (node (lf 1728707) (lf 7379517383576880857140) (lf 1728707) (lf 1728707)) (node (lf 7852564549) (lf 135250937036836) (lf 7852564549) (lf 7852564549))) (node (node (lf 83418980840616371656237074) (lf 3178861) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 12953395345) (lf 7896071238244798824472) (lf 12953395345) (lf 12953395345)) (node (lf 1925323) (lf 1080987063388209236) (lf 1925323) (lf 1925323)) (node (lf 62129722466349) (lf 1153029267752779812) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 10330573028832560988168) (lf 10469531676) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 101717107957927) (lf 6420223629252828135454) (lf 101717107957927) (lf 101717107957927)) (node (lf 102762974726248130400632900) (lf 1152999579059339272) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 64329148440629) (lf 1153055659521900632) (lf 64329148440629) (lf 64329148440629))))) (node (node (node (node (lf 1597579) (lf 7986913385) (lf 1597579) (lf 1597579)) (node (lf 221195) (lf 10603749406) (lf 221195) (lf 221195)) (node (lf 9076653868811560468630) (lf 7379508364282998194206) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 135804250415255) (lf 6789140484234552836104) (lf 135804250415255) (lf 135804250415255))) (node (node (lf 92919001325703) (lf 3277079) (lf 92919001325703) (lf 92919001325703)) (node (lf 100616656707719) (lf 117653516222531) (lf 100616656707719) (lf 100616656707719)) (node (lf 4094009373) (lf 98967589650476) (lf 4094009373) (lf 4094009373)) (node (lf 15101305037) (lf 127552879132686) (lf 15101305037) (lf 15101305037))) (node (node (lf 9731956875) (lf 3293509) (lf 9731956875) (lf 9731956875)) (node (lf 15906218149) (lf 9664364560) (lf 15906218149) (lf 15906218149)) (node (lf 14430036103) (lf 7896071254737473241142) (lf 14430036103) (lf 14430036103)) (node (lf 7986798631) (lf 17181376568) (lf 7986798631) (lf 7986798631))) (node (node (lf 47832447000599) (lf 3375481) (lf 47832447000599) (lf 47832447000599)) (node (lf 8929043885775664726162) (lf 6715326497336932417564) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 121509793800333) (lf 11006861348) (lf 121509793800333) (lf 121509793800333)) (node (lf 16175194347) (lf 1153029269094957112) (lf 16175194347) (lf 16175194347)))) (node (node (node (lf 10000343173) (lf 1007723) (lf 10000343173) (lf 10000343173)) (node (lf 990895282651873428) (lf 963864889196724268) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 3825639465) (lf 112160789856286) (lf 3825639465) (lf 3825639465)) (node (lf 6510288983) (lf 9002893888271801679880) (lf 6510288983) (lf 6510288983))) (node (node (lf 80396297311661228071944203) (lf 3178789) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 57727112224777) (lf 16107044931) (lf 57727112224777) (lf 57727112224777)) (node (lf 12953575583) (lf 117659287601196) (lf 12953575583) (lf 12953575583)) (node (lf 17248821469) (lf 127553281785876) (lf 17248821469) (lf 17248821469))) (node (node (lf 149534722342920) (lf 3424597) (lf 149534722342920) (lf 149534722342920)) (node (lf 11745452199) (lf 86871619387416) (lf 11745452199) (lf 11745452199)) (node (lf 13490512069) (lf 918839882737614912) (lf 13490512069) (lf 13490512069)) (node (lf 7584161865) (lf 127557845188696) (lf 7584161865) (lf 7584161865))) (node (node (lf 100615582834823) (lf 9664225296) (lf 100615582834823) (lf 100615582834823)) (node (lf 99517816152213) (lf 6715398554930970476572) (lf 99517816152213) (lf 99517816152213)) (node (lf 1843401) (lf 16375570548) (lf 1843401) (lf 1843401)) (node (lf 16175194349) (lf 1153055657374416952) (lf 16175194349) (lf 16175194349)))) (node (node (node (lf 2617368583) (lf 3187075) (lf 2617368583) (lf 2617368583)) (node (lf 1368227) (lf 819754099167117364) (lf 1368227) (lf 1368227)) (node (lf 864792845495992488) (lf 8855220874082240544808) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 123709622509721) (lf 81373255860236) (lf 123709622509721) (lf 123709622509721))) (node (node (lf 42334217707533) (lf 3457325) (lf 42334217707533) (lf 42334217707533)) (node (lf 11342749833) (lf 7084261372214724771856) (lf 11342749833) (lf 11342749833)) (node (lf 17248559295) (lf 900815588623450158) (lf 17248559295) (lf 17248559295)) (node (lf 1925283) (lf 135249997512726) (lf 1925283) (lf 1925283))) (node (node (lf 14161436819) (lf 3473761) (lf 14161436819) (lf 14161436819)) (node (lf 12953444521) (lf 7895990173451506008088) (lf 12953444521) (lf 12953444521)) (node (lf 15638143177) (lf 117661166649416) (lf 15638143177) (lf 15638143177)) (node (lf 109412288176133265261412394) (lf 17181818990) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 1253401) (lf 756694358065217564) (lf 1253401) (lf 1253401)) (node (lf 31339772796967) (lf 105563585773596) (lf 31339772796967) (lf 31339772796967)) (node (lf 1728595) (lf 891820488761327684) (lf 1728595) (lf 1728595)) (node (lf 1990771) (lf 8707836089169320017990) (lf 1990771) (lf 1990771)))) (node (node (node (lf 1122313) (lf 3326217) (lf 1122313) (lf 1122313)) (node (lf 125906229502117) (lf 12885450816) (lf 125906229502117) (lf 125906229502117)) (node (lf 1564861) (lf 8855337967672552390696) (lf 1564861) (lf 1564861)) (node (lf 1007699) (lf 8560036924712169029644) (lf 1007699) (lf 1007699))) (node (node (lf 112711552966797) (lf 3359035) (lf 112711552966797) (lf 112711552966797)) (node (lf 11745452171) (lf 7084360451406527102992) (lf 11745452171) (lf 11745452171)) (node (lf 125907840344261) (lf 7379562419573154644020) (lf 125907840344261) (lf 125907840344261)) (node (lf 16443580645) (lf 108862791794726) (lf 16443580645) (lf 16443580645))) (node (node (lf 99516071190675) (lf 3162479) (lf 99516071190675) (lf 99516071190675)) (node (lf 864786797510852752) (lf 8265042148516679974936) (lf 864786797510852752) (lf 864786797510852752)) (node (lf 42336231399437) (lf 131955757547606) (lf 42336231399437) (lf 42336231399437)) (node (lf 13429734148749316948012) (lf 1153049058962374692) (lf 13429734148749316948012) (lf 13429734148749316948012))) (node (node (lf 119307280507029) (lf 878297595452440606) (lf 119307280507029) (lf 119307280507029)) (node (lf 105015777091735) (lf 7379454321087469649950) (lf 105015777091735) (lf 105015777091735)) (node (lf 102762974726248130400518164) (lf 9002677715489687502856) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 16443654372) (lf 1153055660595642472) (lf 16443654372) (lf 16443654372)))))))
set_option maxRecDepth 524288 in
private def p36196 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x26161f48984a2771c743058512a273025c43ec95710f944de101806b01691076398806f0a41106e20d84870839050e01e8143220142fe12c90be930b096c4c25135919e221e4cd8886a2671b8436a91318c3a1482897c00d0012074a896c00903a944ae12d82b5052e43a404b49858e2e018c14c489f930a227a1edc565016d0f5e1ed848107ad44a628b8628a0eb01ec83a51278f462122841c4cb210544966839123892a125c64f41db83b63ae40f78f1283b707b40f98ebc83af076c00a81d6a24344848918eef05763c52891c2bf05823ba2890ce111c120af4702511f84ba011c141511d89661aa43394809889211145b3480390121b344014791803603bc81a478f8f221b2c3c7511b8ac21b0a46fc98f11bd44663fe8d48a22f0bcc19d51158e1e0a2a889c0c1020144463f38800a21f1c2c400510d82520092155c4c509920aaa885c4c3082944260aa81d4a20f037c5f2426f84b200cc184826ea20b05540c75103818204d2880c0c1020943fe82e84910fda0e7a826c223209a1a3a87ec25f21f71ccc155490588fa245448248f7934a23da12bc4c904ad09061108240a1f3089c1108102a1ef098417d8024a1bb016c86e492387c60a6242fc87910be248c2884ff5802e1b927dec7210a2313ac288450189e214027d4cfbd105a20ac7d44fbd9f7a20c47fa50f5840e119a879c4eb00ce144a878c395092143be41188211f4943b6026818aa1d7097c39786e4a1d3232c43c50e782ba18642f650e596061ff458f50e3812a230646090e1935a21ea86fc8cb12dd43762758511012a436e49189ab10f124fe4d2893ea1b313c42ad90d78086141a86ac6e50fd61a3a869c6ad10b5434612c80330dde09ca867c7230ea51fa63f487fea19b001c45f89ab10b9432e25884d2a193126426a49a3906e21be43789a289f713a427d450d89d61432863c8bf218b26ac49150c384b209ba860c06b0161230e6e18db1104a36d2442c885118542fe1d486ef006e09c285ec2f9018e04d285dc1550315042e266884e820f041c005810aa05f131481746738ce61aca85cc81b109942de10e84b70336092a85ac6b50ce7135c2c5c96112c6244212ac22304a9161e2c386730b1542ce34986470d5d42c642b90af8982213a856c61105c7252c45c41938aee1ea442784890ed106360c6800d032502e612e80410e1a0f241718288816f02e400480b6a15701ac05b50a5809a140a431c87b10c3001c43188608b1f03142c78104914b2694452509d8996214284dc7010a013bfe12f840305b20aa2041c05700b2016c02a805301063a6c7698eff068a097c8538f3321361ccc79d88271e220b4420182a2a137429c799825f214a0aac7888413104e3cea042c6ef04dd020e02b8055010616b4747408381060204042805900aa014c84d87351192429484e85ad214e42ac74f509d8e6a42944648345213a42ae74e88311d2d429612f90aa919313cc464509d84be1cd41a28e9f0a920b5484e90a4a1570b4420182a8a13b427415450a98c361482853c25f0e520b5415350a589e615243938520a1470e5420b50a1809a063a84fc15503b142760e18b46a13716b474a50998b261a3a44bc9ad112d25fe4d5897ea12f1694311868ea12b1c3c0278504923f255c48f502d8fb640b2849c9ad118142461b185dc919318742a3852090db21b446440c9844e0322842c343067e124263cc58118f121d645e86b510ea259245ad0851169423e155872f0e662142846c7330551422e12f82aaa113056c0e9508782aa074a80bc6a1202d42164d8895884af088c0998256a0e3088483850838f5e213a840c25f0e6a0aaa83fc8551aa122164cd8884a0fb1bb437987b8a0df0884837507b9ada214c6b74899930a22624bdc99b12f541e63f387fe91e321d44785077935a246283ac7350551251e4d88946a0e722ac4ad48db935e236a4a5c86f129541c6351906f894a0902836c91f12ae231a4a7c919135a253a80cc6a3203141ae47689a5115941a648c89ad12e1419e3928750a0cb1bfc40086d50ea11d6e3ad882b105a3c4a3adcf15105e3cfa3acc7590d921d6a4c6cf1b1e8a20c47a6487190e22632831c46b07dd41862468354a0bf03ec120505d84c2098c248505b821a0d5282cc7410f6d415e410881f1e7d41561598ef6a0a712bc818505190e2223c09e504f921622ae4d788aa9123244409e887390e62242826c15d04a9412e48588eb935e23aa824c4f509ee1a3a823c6390bc217ea822c5e10c21410e07e827d064d410601f8e0ea07f0e5481d503d89322f8a81dc2f9094e124281cc16303e940de2548185047d21de43b89470c2140d6120823d0952063a668c4b1095e3342819c33b08f60fba818c38d07dd40be11181bb04a940b61748386a0571c2c2835029917e232e4d588ca922721d4489496790be259c36348e9931e23a2471c9b111c5409e0aa8024a04b088c12b502384f20bba810c21d0966135c126901f921240764d888b4a0371b1c4b789ab12cd406611080ff202f12ac12050158962404e24c821b09ae036c4888233116321cc45850118436036c119900f827a403645589af1115136e36d86d3044609540de81bb103908fe110823e89b3136c23484d8a017086c34b84990461402610e86a90966092a35cc0ad04311ade35c866f0d6d401e21684af09b1) (ReplayFast.packedGroup 6 0xf4a8ecc4a5047d475e25f8250a3ab0e5c0b047c18f821d428e9c2db00da02ca443c6a3047921964438864a3a3454c28951cf85a601b482f51cb8fb21d628dfc06f1355465e3809182a3171314128517d8aea03228b0c6ed0e8d1cb63968520a2571c1c28250ef81d200924d8c15513624422847c6a1047941fe3e08758a0bf0d1c829c72f054d40d62669024a02307544d8c1d9098a40924d7c7350a4126ae3938520934b019c8b049998e0a1e224cbc1e522f90aa616882a8932b0164895498f844240d24c6c49f20212046032881092eb097c847475b8eb626324b6c03d239525ae391919692c7019c8c54961903e43ba042c2590109255e429907e8463086c1184247843a091a126c21d04992556351905e84db0964136427384b209ca135c25904d509c612c82708467086c1194235843608d2116c21b045908be10d822e92a7108c829424f843a093a125c21d0495092610e82488537096c14d429384b60a4a289c4eb0a250a5e12d8296852b096c14a451589d6145248ac531237d23f648a88fc917b245445e48b3922a22ca449c9151125250e4b189609277258c4a1490792c624ea453c963114d21ae483886a90ff241c43f456f92ae15ba434c95710d124ae4ab892a9143255c4504939931e24e2498c98f1261235e4c788d6911f263c447492f934a24ba476c9a511d924ce4d78932910326bc4404867935e219a49ac9af12691d7e4d8875e920326c448040bf936202fa479c9b111e521764d5885c8fcb26643f24951932e1f92499c9950fc91d7e4ba875e8d8f25b4363490392d61b1a340c9550d0124064a886809103254c340456f926615ba23ec90308f9219e480847c817f220405f400790ce001a432c865000d217642e800690d321a4003486b90d6001a8a4c705229144ee030913aa26701e4899516580ce459220ec4f308390aae12f82aaa22b097488a426f8dea09ba873c4f721cd3ef60338fbca17f0af485f50a589e2429284dc4f12135232603c88c8a02f088480b4161844a0582181c26106050a9e12f82a6854b097c152423b844208ea11ec2210479090e110824285170974145428984ba0a22142c25d05090a1e12e82868547097c151450389e2140a284c4f10a1114862798520873f098c1cf45ed89ee17b2141c25d0505094e111825284a3088c128450589e21412209c0770825466639891989dff01dc77f431984c20c62853c073214d42e626390b8a10301ec840509589e24252855c2d3028e42aa8e6c1b30049472e17391c9829602ba8e3c11b0049468616b91a0a38b01b412f82d3068a0a9a8e1c70b21ad450e2989142a383051c8ab51bf8072450a2a7c54f09e6186c20e459f8e0e167a81fc4c3207d46f61d0818e91a7241c4694765856e1d9289bc3f70921437e86f8746a11b010c2ad91368827097c209908ca297452c3a351bb90c224928dcc6890c61101612f84050e660a92154c25f05520a9c1fb90848f231a8c3c8517384be45ca8dbc5f7236b256c49ec9af1279450e27486ed228546ce16891a0a363413c26851a389d6468a83ac1590d1d0f1612f807b0e6a0b4483a82a707ee42141e28802a2f7096c199829689fb13a427e429984b60a623b2c25b0e2e45ea18cc765063146be168840308c9217e38a885ea35b04e404a50fb80ee097c20990faa3571c1483c51a98e2a14428d0c25f2341469e01581ef012d46960958024a347181428951a1880641d28b9c73322e5467e3d7909ca33b246404b519b82a607940d85193840e464a2a6c0790a99466627980790c4e14828cbc2eb135b1f0c3aa4979935a25e24cdc5710d1d260e4cd8982a32b08248c9c03f0169458e38091628a0f13c4024850691ff26c447f847ca323077c33451758e4e45d28c7c4a707b146368bf913a8a1f13ac287518b87c245928c4c209007e02c28adc06722b645928c3c25f20e946160fd80b4a2b7456c469518389e2141a8c0c51122ff0464443892692471ca416d855d124545f601c85f102a613f40d88917113726ac44d517b87c20a622cfc4f10092167a8aec3c3077612428a7c05b22ba025a04dc25b013510061fd8401064144c60a981b08a9b1c9c279854d2261429e1a290a68b43453c495459f8b4214122c8c59f0b221a3a8bac70122e945e6310868ea15313cc392854d215144ee38c851086330d0418c80c7060510460e182168817102c2088490933b150c3aa4969935a25a436348118e3a13ac89d860b125620444ab899ca2ef097c15449238e021d5a402c3cb10091e3612d805901371c7c49140998ec21e32000c0990002026a8bac5430ea145ce20282a8a2e313a401784fca13f07f484f516389e2458a8a3d1470f1145be45588b6a1c30c042484919a1c224628b6c237032145ae0179144a2d3096c38f83e90531458e0269162a2cf1ca416a87d90ea5459612d872105313bfe3948efea2c71564283516189d6096c39082990a26457e1ee86011039457643f915b920e24b47de515989d61c743018512a2af083417380b6a2ab133412a502b80120064815432186420c5c2485153a0ee24928a8c81d0e5642c28a7c95711a1453630c868e9313234c3ae87b3120e26243cd514ba18a25ba8a4c78b228f1b6c3ff514589d21bdc2f784fca1af13cc2a290d6a28717c427e51418cda145c333513f8e16436289ec4f12055)) (q (ReplayFast.packedGroup 6 0x4e4e26281cf04a94e4626281bb04a14e3e0de8254a71b13140e58250a7171a5c9bb53898d2e4ddc9c3d0730d654e1634b9377270741cc35a53818d6e04f49bfc89312c94df60468140a6f70934189c8b50d650c3e189846d061d4de608685b4a37346e42da5377893e036c11947bf8ae2168a04cc7bf01314dd614f841aa037406c3a353738c2e1a3a9b8c5e10c7617ea986c43b26194dbe0c283d6a6db125c988536b8e1a0a2a9b4c51f0b694cd62549334a6cf0a7c2f687eb08354d9614e841aa6c7214c9aec7a526b94cf640d933c99ef10ec2178cf6a6c3070410b535f88764b629aec4cb109d4d6e405909ca6b31a8481b535781ee08f29aac2d106a94d4e2608857268d4d4639982a4a69f17ac0b0534d807e02ca9a5c74119014d26341862ca5e31a84252823f0982215c97884e6a68f128422c84e6a68b01cc151534385e61ddc0728310a6830a3c19b533fa33226bc20b533d8386106299dc3a311fd4ce6478883a876f126c133843f076d4cde2bc80c8a66b061411d53338e120a1a998c159265f1fac2f6532d8c922df2843c40300ee421a995c7ed252d4ca625084e6a64f032c3488240a64b1c241425323851e0cd2990c5890cf21aba98fc47b07654c764058838a6370e3421483b2916323844588234a6331a4c32486aea62f03dc83853158f26142c2da53138c9217ea988c2f306214c363fe8497261a242c269847508e60c441da88ed11b94c3646d88eb26194c3e2f086390c214c36188847b076923c647889a8a617203c1f75309832a184208fc579023d4c1e150910aa60b21a448153038f0a1e043725301933e20e24d3c943134d4bfe3d1884ea5fb10dc2694fa58e823e9297dc27507a1047e08f80c8a5f31c1c8c152f791e6203c4a952f5853e1052979c6a1202e08fc02280ed02fa0092978c20b0d854bbe47b88b8a5db1cbc15252e789564b9a975c8b312894ba648989a8a5cf1a8495552e58c922f82971c70905114b863a087b8a5bf117404f8216a5bb06141ea52db84ea0f4a96cc7fd106d4b5e14783eca5ab03d411d52d38cbe1b0a968c7fd1ab94b3e32f851f038218ba966c43f0ffa1d047d752cb91d223e2964c3cb1005048e2648122a58f18fc35b52c582d608c2961c6790b1133ae67584f919c14b0635091d8a57f0c1c43352bd833e0fba95dc38d11fd4ac69588584a573126c34c80e5256f05cc11a41238246409295ac6a1094a053c12052b38e520a92958c939115d4abe3868284a55b21bc41d52ab81ea0902954c04b05054a9e3818284a54b1a8483752a38d420902950c4bb08a6139a94fc88f11754a7602c852d0e42025c86d8512a53707ec88451bf8aa246fa4cec701133908e60228191044208e4347502780e2409a94cc721052d4a5e0ab839ea52b1d9c248435380e60d4a000c0970106000223ec33b11d211f28cec02f03e645168ce9144a5271c0c3a951438056469c48c9142a52315648c151df8bea477a947c13721b9414e0399052a2db01148b6819120ba43ba913c02b0a66489a946c047050d48162a99204a4db012c936516d808a45b290fc70f009e487a945c04b0e1a0f3c14452898092140a943c5410a054a16387804f0a114a0e48584d4a5030c0c24847678ece0c0a93fc02f012d46b6014805523590f1e0aa83c7031d49f62a99182a4f718742a089aea4f30b741e48288a4ef1c3c0279182a4eb1694939c6150d1d481e0249206a4df139493752718666480a937c2d10711141e38085550a0d0b3e02782cea443013489e42cf859e4882936c2e50e0649ae1e38288a4cb0eac93252698dfe1d42933c6fb09f543a638d8029027243a2932c6f904e1498e3ed85550ea949863ed8758a4bf15cc3b4525d872a106292dc5230eb149660aa8254a4af1c6c14b5255a3c221e2929c07b055143a6199809521d20a5a928c14f0fb60e22927c55f0eb1046605e83330231493692582a90d920a2414383b9062a421424883fd0545492e18d83c10505492639a82a6a48f0c542485245869213748165243805204e4920c0552276436c049523f80da02d2441c88301cd48f610190c0a0d313ec8348746a47700e41d48270a473018c1f08298a46f24fc34052358e1a0a22919c39509861062918c6c9050d48be0db8160a45b01ac10080b4a4571c0c14350d78e02435a914c92110da09c2913c5f109f948968f088be8f831c8c3e052238df6430c83684fca4431ca4381921fa2ee0a9c144903f050d48763878288a4371f6c3aa52198086140a90bc31d050d46ee27591bb234548560208282a42721ac4968514a423424c2148270a41f424c138520d80861574059520b830a12a4904c6a3047d481e2cb8502a40b165c2ee52038e2e0ae414b43a590f621e484988cb04e2430c14b829909360e9417984b510ce23d41f7520180b20ae48d3435386a61cbc84551c782aa471c884505386a6414a8ffc025038a04d28d1c065234547f6359888112b547ee0aa90a0a3f30e541e851f78e660a9a180c3010dc9454e8a9913aa3eb1b4c3c451f38ece47c60618302a3df12fc81247bb8e461bf43dd8752a3db1a8c8ec47c38f86433a8f5c329070547a637e8752a3cf131c24851e5a07e11928f1c8ab20150fe61fc81d88ecb018c3b251c9807a47228f0d0c51f79477e37b84fc90cb219408c51dd80861c0428251db872a) (q (ReplayFast.packedGroup 6 0xc042485461871612341f6828d06a9517e023922a99a712c4669545d808a0412a2dc241047e01148805459a09e1362669c4af19a5515e1cc8490a8ab06ac12354538d9a1b2440e5451a84a0f62a27c49120ba0bf4372544da53a42da4bfc97f0f31491e25383b9248d512e00d81d8a89301b41515447a1060e1aa22c47b066d510e0638302a8831e4ca1fc4cd10a150f640a86e4a4bf0bf492f543b84e240a414c54398d560932a1bc4b3049950d60869024a867044ca18c19b048d50be2628490a61706549855217808e485aa16c1ab28571aac125542992265002a13c793066d50962468326a8470c9c17c83868f430e2c1ea479f8f3e1e8437253f5895208fa9eec0df27294f1628b862ea49b0b2c92643f38a4e0fca9dec037278917562b185d4a77701649de53b78a5a4eea9d8c03327614c4e3499312a28714c48a152538e6a494a8c6c061231943a602f90e88f23002c3c853a58d4e4fd2914c6f924514cf602d93dca5bb131c99e52db8d564e92962c02b276d49c625492dca4c71274962400180520002911c4a725b5480629b920092a31c04931493380b249c241fc03b24450fe60ad83f88ebf20fc3af483d907a25423f2c83d0fc9087e41e8932817f087c05f456f89da15baa10c49f27454efe03793bea4cf00ec933529980ce4a629e0c07927812676393899ca2d714cc8b551df8072477a843c1fd210d4a6e035929aa55712ac955524b85ba492a93dc07924f53ea67d4881f104e20947d3495584422552999c70b266547762ae91dc935f01ec4d75115809e4452a0fc4bf271d4c7e98f830aa7471a749d1541d8d3a135482793a2a8371a5c24e86570d6641cc9ce5419853a442aa0bc49709a1406e3bb901aa82b1a6c9bb53e78d3a4f9aa09c4c902660942a08c7310c421482979c4ab25e5503e07a9334a81b2564359540b90aa42baa04c85b2105501e0cd9008a80b1a9ca01c6970d65500622384d8a317073c8c550ada15a092a9ffc42b09b14ff612693fba53e04fa9fcc6ab033a092a831d01d121222e447b842d20c613429fbc12520494fd631a9044a7e7133442653f18376131420a53ef8f46042a961c13d1112222c80e89352586093287ec07321f94fb62608d3ca7d71a8c12053e990ea09329f3c0dd046534e63248d38a7cb1a5435a43df88f612bc26883df06694f2e03682d30165474602082df1ba913f62b8909887e700bc376871507e6025c43d887920ee431427e86390a250fce38a802f0dda194432291d109f90fc61f9847307e10aae1558254a78b17cc1d78178a407016490153bf8a960532999c04d0a114be601d86fb09f9175639482db23a617543aa51478e0a451a91dcd890272363a914c3af04e145ce38393caa1bf437c14b513980e207726f1c6fb1bc541b637d803b20d9378e01d8de2a0db477c1d792289feb00ec933857b228d37a601d86fb2185379e00c8ff49bc713ec83690c29bb3375c0f69139118d375e37d923a95872b0c563816d15a52b0e0b9816f1585374645f889b0361373e0b782709b9b1bb427d4dab903618c26d0c53f25f10c9602383248f971bf43e54d97809a4f126cac81b083d364e6d182c11b69230e38385008f9b07ec05743258e120c94143468d9b2a1a341568da31b6a0af46d0468d855a364c106868d1b2e45cc46186fd0e521f343a94d979b2e365615685631b291a36156806900da01bc3468d97855a365c6d0cdab1b391a3634687bb0b69364e1568dab1b2608941118d9b00d607540e98407080636746cb87cf1b4136ae0208dd49b431d6434585510aca18a26cac7cf0eb1364e0a882ad016e364c01f80430ac2152c34581950c5636ac6ca8db09b2f36841598db49b2705446c94d959b224f946d34d93a77e0ab405b80af0ac2158c2a5806d278a36546ea868b032a18ac6c98d971b9a4f946e882b31bd137366f382b31b9d365e6e682b31bc5364e6cb82b31b25375618f93329b2b1a2c0ca862b1bb2375c6ea8d9527cb18142f881e51711246648c91a6a4f31c3493c53e38e061f6c1708754a7c3230485f53d38e164f4a9efd02921854f762948510a7b71f6c174924e829b053401e80b2a1c7438c86153d988060a8a9ebc4990d2e447294ed01f09a9492603d92489bcb237c487457f8afe24026f0c1e90c0a4a726efcddf27ae149c2988de49bbf377c6f1852b1bc14f5e9eb8de6a77f1c1c0218557277d4ed69da8da6a7af14946f447cb8f961d4a9eac7290ea54f4e2a9850085b31ca416c53d18abe177216cc2d90ea54f3e11382230b8604d2442c6d30ea1039e44280e6a6d7012c9b553c38e0e4f0a9e6c87b01214f2638393c8a797154c9e1518180c246029e4c5950131144e02d8512879f0f3c0c850eb8ec243aa9e3c4f109e6159a9e2c2250442062a9e1c5950a014f0611282230c3a07529dfc5950a094eee02d82bb27754ef615a93bb83e6025a9dcd16511a224ac28a53b1a76209ba9dbc05703c202429dacdab0a4e36d29d9c5810a6a13ea9d8c8c710fa00024c3c92b130d4ebe354937aa26318041ee805703c244c29d6c729054d4eae30d8418a75313cc2da53a7896613529d2c19d0491487e39a807b243d4e8e0728232a74313549cfc8f712194e7634b92c4a737071c0e68024a73319b4317536b879e4daa9cbc80d0fe620da9cac0890281406e3bc87712035) (ReplayFast.packedGroup 6 0x40943c9880b032a04348194b6190b637242538f1f29322d841ca84c509621244178948d296f135c24c8bf2a91b2424471810b204a1e4c4bfc10d067525e61b78111296e0c14a46897f182e25e423284c70f46214440d94a4a9bf206c42854a5921240745ca8d7d27f2312a4bcc7b11e3e1f4c3ec87c71e2e3c5478c86e90e261df63ae8799130225e43be497f822225fc23284c504aa101ca49c7a310a125fe1118111291a52dc48588ab094e0c141d094a51e3e524c3e984c509220c8418a87b11e3e3ba478b8e6d0fb21f1c37a80331e2a3c6413987130eba25faa49c111292552de26c84471729529648588ab02220e54a49d49929263c7aa45c90909b1519623684d0a84b52dc1855305894e50941e85271a82a35e23bcc0cb01be090c3518d6c8a3706cc886434f82c608c434d8d7884d315c42d185b724ed044628d811104d20e5411084a9098612440c2844f07a249c43868abb28c6105c1a7946484d3044428d844f072a5294661849729bd044628d948b2812061425482211a6a2ad455c84cb0f4a12bc21784d91212242c487890d11e6236c447886f06ba330c24b82571896467c2dd880b1ada037c09e810d0222043ca30849105e20c4418587710ef209941e883d908b61fc4649883504d21cec15983ed07220e4c98252c38d324b0aa57c80b10a11da62bb87a90ed1522ea57948aa9c7042c26685af204952bea57851aa9a737949b654af99a634d4678842f0fba4fbc62594af1986125c179941707ce2422a57ccd31a6a10bc67893ef1896044ca57845b030a12a4a6994f0a95f33c44bb8c93295e2424268846d08d60cd447388f729c60fb2a78cd35085e0f4413a89771d564d147c754d3890e4bfa985c38b090e4e3c12a930b1af90f9e80e811307ce19ec126451b8a365024a6954e5a92a4f9a984c80b2611534e28d94e5089e0e545f98cf110b6131c96e8499096235f46e494df09ae129c4848491203a238c17894d2a9df09e41e854ed84f20f5a811c0a5204553ae13283d2a9d3058c118822d0d36036c65d54e58a365024a7254e79016467aa43c4cd25da521ca1f54e58a36522e09b948b29c3116c1c3548b90b6522a807c0dd201d522ea458d34a0f70bdc3ca833a8eff044c810451b8efe113c28d477f8efe53841ae908308421ec45f984991a6a330c257941d20f553863bf845b29c21084a72497f92fe22faa72ccd31a6a2fcc6788c9327de126462584d102262424a57d4af29c7202c89354e18842136448588ab29272fcc24c93e70f6241eaa42c195041d146e3bf8bf3290a1264a498c4b0966135c48588ab0a3552165f98499072a5214a6fccf119864b7425882f31afa135c484901d11c6534ea1c94d3189552165f98499072a33c496e84b11afa135c484901d2872312c3d194848eff34d43bf9083095e1ec45f98499085e135448588ab27ce41ee2dd907aa96b061c1e8534191e62fcc6788c4b09320cb408983e6918b33c46258977022652d23bfcd3519a6077c217877f09b2242448588ab11b623124bec49927cd231647187b107422fcc10d849927ce33c466182f3202a505406d830b0cea08b418886f511fe00dc1c88179113225f4462877b04e21d749a0477f885e1dfc78f497799260a3c678477f97e6126421784d9121622ac9f383050f621f4c3e387d91e2e3c6478a875d0efe1c4c4bf89768a374f9c2dd8d6c82f7070428d862e82ef13e42c3400582f600140bb54dd8d061a242d154db8616536613283d6a9af111426c54d584c651baa39c7af28e5534e26293f103760a3419a810d04a153463489036a99f0bf424843e7843a407447183e711fd53362ba813ea39b06e48e654cb80d202caa64d10d204951b607f946ca98f1334a1a54c5894e12441e8827d21ed521625384c7072a088ca1f81bb20ba206440a8253290a09d491183d102fe061c88686cf0ffd414682888baa987094c886c12f221952be47988e3051e10aca57432d88f60cb41f654c1897209328d2c131234952fe112839720750fd63308216825b0cd423d83f4824f04b409354bd84fa061c1eb54bb8c3e199aa5cc431296551961ca82210952061493883d10e1a5192a5bc26507a150e608984b9287152169f881bb290a0a9aa5ace97268a3beaa59c28f1df552c646f88aea92f1114a4b54afa5ae11ec19a54ada9323c7aa55d10300124402a54c7ff07a5529e253878504fe0c9aa52c4a7098e0e540c2927107a209d413f87ff0daa205420b8419294701dc15354a18ffe0f52a4fc18103120092a4ec7ff07ad526e80f8246a933111c2178b70a92f10bc6375495a09e135aa49c1bb282552462598447253a4fe2a47d01f0499523622284471699305e25884b3182d522e2178f1e96c3111c5b05489830217b2a43d0fb12ea52160398252a90725d40399024a903131c428547f8bda266aa3ec2f1092151ee5c781ab16794ea6246848307a5049e09380249a5f13d49d44c2996e234bc0ce8c28a8f30f4c1ea947780960a1a453c8a7122151d6086813ea8e7132ca1f82f90266504c1ab841306a951c62bb8768a8df0e5c01243e7866a0f9c123546d8d46090aa35c7f107b150f640c943ca8d30604012457590e624422b9c5730aea0c0a310d09d0d1e1cc43f586211039519e17f8354a8cb4274a31c4cb10322054180545d847e51741204301a0ba)))) (q (q (ReplayFast.packedGroup 6 0x66455a955701b6440c5ca84471aa1440e7368e972047440c0049112956b0434089903518950d3e0888d50817f0e54a43408197e633c4a419023069e555c5ca8d81286a49c455c8ab505e61fc41d08d7901b6127c34d816d282a194445788ad111e237c49f813b06220c2c2fd802d011202043ba82710cfa179445f80bf10b950d625f9434aab70e5469a55598e7e1ee2a41d023097e5542a12c44903ed408e1a78cf10982312caab8bf305e612e40899271203a238c5b08247066a0654146952691ab12e447188d5067538a640785e10c7206ac308434f894238a41a78223097e507c678955705e64174817948304aa40940d9810d15762fcc69a9271096a238c19d8793287e1f9c40e910d2a2a408a45bc39525b9218e4318096869f066467884a1189655641ca92dd2aae0bcc5f98e271afa127ca1c88b71156236c1a79424aab333c462584b92aae0bcc5f98d35093e0f9c938c8a924e1555e0cc8cc2aaab52c41854e29826e0664aaa83829c4f330c06d8bf29c3b389c70e82bd1c515556260955389422154273555190aa4bfaaa7d4fb1c123bec15c8f14aa2b1c8ca8a554d88421362aa5c935111e162409e856926f1268e4d1890caa93203c2f090ad8d5642b2806d00d028154fe34d953eaa8f06e41295545906a17cc41c55438a2e18aaaa0c69b093254fe0b68230aa7b0acc77d553b837e4c1aa9cc16d26e154de25f84e6aa6b213c42687a9287954ce24384e6aa630374117552f81da0322981d30328e351c4372552d8bc242b2a95c7af06a954a678683e31e3d549e1ca8414aa4b09540389024aa47129c0c480f904755486057951d007e08eaa8fc925212609caa8ec03d015d546e34285b4aa23129ca8855198ae216d2a8bd0cf0ea654563928850aa2700f4058551184fe1bfc1e94d939b26360aa87d2ed26a22142a86c753219e1c94425550b80d202cca84c00b0269541e2b18758a95f1e4ca5755058e7e1edaa81c43103363b3c7049501a25e01ac05754ff8bda1a3aa7ed4fd05760ad477354fd9c0e0abc70254fba9f60adc15a8e10a9f73c0c1608e06a9f33d047a187b31e7d53de392881d0d9a1d4aa7ac3bf09214e5e1cb84908ff30a3c3fc41bb872a06ec9cb93f0a9e73e3c71682bb1ed9146e12a851b2049531615e8ee6a72f106439982a700e60942819c4a704fa06241e84de380e601dc74748d58f26213a17ac06b03b106660cc8d5105ea116422b844b19262e540448d35084213941ac837309ba33c44bb8d81096a1d0416288d5203a238c479903316c1231626084e6877701dc82f42f59bc6312c0cc8d5106b233c41b98d810226231425d839505ea324c25381370e820eec9cb84150832206415380731b1e3a7c2489167062a1bfc9d45397872a2aec253939708922e540da81bf298a089c09a8d8ea98b129c24894c5030e43da9cbcda3272e3a5a1ddc1991aa2231425d83baa72f124403890bc918b378c69a82f5192606646a88359086623129a0c00d03b1410603691f69bc7378c0cc8d5105ea4e4c6be8395097e088c6498abb156e129c248902f04aa409418a8b95038a44341e88667011219148204de383320bd46f152f580da45da6f1cd5119260d644bb8d35182e1fe62198efa8777129c27342f583320dac6a842c38116378a0ccc4cf02220eec97a8421089a34d426c84af121240740cc835716c106661dd8357099e04445ca9341010e020416183bb25ea216c085879327e6202c26684211b021364486886f114a242447988e3089a34d4257827515722ad42538cf11af219449cb883710721fc43fc873903320fbc0fa838b02c60f620ccc19503320944086907b06761b1c17a886aa6834bd421084cf09b22434452890f111e04445ca813f021a094c6bc81950ca207da97ac4cf02222e5422384cf05864d028f2c1cb25e90eee26782c3077604dc26783868777479426783baa3cb133c08882c3172a324c221934087770eec110811123c9221637e88850f1153c6264903a85870d7416150458c764112a43c1cf083151ae0cd83ee8efb1e4c19d42c386de04445ca8c930112111c26c890d10de22941dd8221094e0c141618395098e124417e877d1f1719446bc477d898e0e5455d8ab7094e07e40b187a310a2202ca1e883704fe51aa161cb9519260224678844709b2243c46b8909203a12c43d8897708ca2d8416282c3290e1bbc39d8f8f0fa61f1c7c4877d1f1552de263881b2925529603b91b8a9334d4484082a300ee18baa19c4af085a1352831c33508f60faa669c19b20c525e64bc81d887770eec6699408a683216c78f4cd386ba0eea60bc4cd29052d865ca8cf1189650cc69a4979872e05541e8497792ee34d21ddc13702220c141d0897910b637241c382ad04ea3be45b08c1719a6108416882e9089a0b9c26c8f0d1ea2386c48486ef0e2e016447188f304da22fc46590c5052e0a641dd9341108e3d944c28ee103ae180428a948d8b563cf29a0c4d91212305c6e588491ebe202c9a043bb894e213c426879310160eec248832105e239f409c833a877710841c583bb07de3b1c0f08b9499a7305c78f9499296e42e4a524b6192f2216c09b8111070e09d477c82ad060a0e845b0842105a20ba422682e709b23c347a88cd31c362424377871700b2238c479826d117e232c14b8299099a40ce08593f304aa) (ReplayFast.packedGroup 6 0x374ab2558d8f265412ac5c42707dd4aee25a92baa0d741ac93155898ffa35e2ac3c7ef0bd60e7aab3c4232aa9348669095671a09348621d84291a4156161ce8416ab070e341d955818a9602c2abfc01b001a040aabec01b020555ee24c84d6a9cb1264a72557982de2faaabbc5af04a14f2e0b993caaaeb06340b68eb8aae70e6c20c55719036467aab7c19d03e9224644884d8932b14b43908994a9bf10ec2208b788ff7131ca6f47f58fea1fec363556d8ffa0ed2ab5cd05088e2daaab4c63926bd559e2178cfaaacb531c09e53a3a62252c49d1556390aa420aab0c4b30ef152eea5d88acaabf10ec26a555d873650623b3c34d07090d461a88766a6774cec185433d8e060a2219cc33d08ea0ce2aadc6ff0ea61b54400553d887e11245b553a1a742254aa7dc49d0d3605cc118542d896e50b2a5ac8ab0461521e15f8fb2a43b013c90e52ef83561aac1f792ef0495518ea318cfb086e3482a31c425085634129e5d06b07694d060068015015d48d60239234a51b54f478a5271808e01141e84f8ba33e202c1f7430d892e0c32713c819268204126dfc5b50a2e17726c4c49706211d8e3b185b49ab300240c54bb987aa012c1e948198026002408242a1803e0044080426584f252d2088c03d279502060408257022106662548d58822302040cc8cc3189609946a88111092e2e5415094090966111c2688909203a4fe4a4342a184ca35440888b95189612cc0cc8cc3092e08740408d35085a066c26889091216243480e88f3115621bc85b866f0cf6467ca0493770b76202c5f98d6d07de12a47c580df08f649c41b1846484cb020409b84a1097a2ee4225836706be3604649874104ca2e546df84491c123c542b180b684cb324c6c08741072a06646618abb156e02046ac8e2717e609941509085044e08946c48025030e4a32132c3952a4e105c40c955b29f6368c78a82650dfe518aa7dd4fd252653eaaadc1fb2a0753a402083d097730204aad8d3501020664661836706be3604649950308662ee49058d6d0f1e1ddc78b4bb99a6a324c2198d810e823c543ac81990b6e2ee2a81cc931a6a312c09b8b951b7e540a6acc185251a4cd25bfcb7f0cb219446ac4b7f971619345bf555b89ca420a5dcc137020e2ee4736555783363b62a09c2b71c5904ce09994130f5e467ca8c85b72331555625784d0aaa31c0c37f83d6988b067c0cd8c44a53f4a7c123552d8db61b4c40e54ef914a22e24d4c7050f1523f647e89a8a9db1ccc40e54eb85fe4cdaa74c3d10e1a0a1aa6dc1cb038a00925b0c045008e0f5a040c199010204dc5b0844b089a0dfa883c7dd27dd334e7088e07056638125b0c199026e441c1c287dd026e441c0cc838527de441c09b8199070a536c97f9127095a202c69a8b9518962d846698d50a20f0664040813708ae130427292ff07052ee68838bb901ba32d23b3c0c70ecd36fe6df8b94a9b702040cc813708b60dfaa69c6511ae15326a698778a20f036c88352c396f219146a552bd901e4af26d2c5eb0d1d1f1e254818929dd1e4682494c88ef3125c26b4081a5861f1c42d81990f8e02042548221026e130482e8383055a2aec6618d810ef240d4a92810d28d21e3c6b680df0eee520c73b8f171116050c88085dd0b5a236c49a8e13004e06242918f35061e161c02d8dd91d811de66bc87c71b0206646618cf1189612e43bc8d6d01be36923bcc0811af233c40cc87c71b02312c3bc8b950ca212e455d8137098212a41c1822120ba1a8c4aa87910ae24fd4347816303020094a6d8395053e105c40a881b0bd9536e5ca8c4b1a6a2d8421a819b29b322e4a5dc8a503e91de625c8d790332330c254818524161de46b68da58eee3692a34c4a904421a8c90589550f2251a2a56c6cb0ffd1f1e961819910aa33c46618957022212c424b8b9509ae111c484901d295a133412a8d790f8e1944a1f94bb1e253e2e40587f11f1620daa56cc4b16c250e4a43d4b71af951a6a3493f4a907037c09e547d8fe2058c9b8528d8e1a4a341e852c383324b0ca3e94828e1b0f4438683d4a8fb4b0ca3e811125fe131ca565483826e0e12a3ed2c31aa1479626291e4a85f0e54a17527191b649c443352c3810212a446251138d5618eca964dbf8112324a2b9c5730921369608992c284cb51f41324ab5a9620c42040c08117e50f9e0c394ec8103066409b83e7099e0e1404081991986389c1f38cf105e636fc471901d099e04445ca84b1026e2ad419a828d2226312c5b08247098e520a1f3cd5107ce086c0408199094236946785483832a549a881c07103a536966618e27172a127c1798265071636fcaad8cc305e612d421a8da511fd36fe24f88a911b208b46df830a84cb127c1e983d504ca058c881530b89825542938c38b29d60c2a881d555045936fe0b194d887cf354410d8081094213046789557093e0bcc881927107160e54479894707ce507c12a81951a6a35f425a880f11fe4c2c33d867f1b7e20bc30843e785e6127c62584b907ce34d2a1ac4c110aa4d1a938c0db093e066445488d929d2536a881c0db093e06641e983d504ca5554a74408181022fca1a7c4d7209e54fa040c081033204dc1c2813701020d3c0cc955701b6440c5ca8d512227133412a903527de1e8ca1f844721f639b4889837f0fb209e401e82eea20702041a7813719e2)) (q (ReplayFast.packedGroup 6 0x1264b3356718c3a597ab37c3d324420f42b36c01b031559ae24f8232acd3127c6565667a36208ca917c17f245d30960898c24accb12cc9fc566380ee4422864c4b32191530608994c0acc34ccc9d4565f80f21482b2ec013001204027b4cf690d6951c6676863519dd2ba61319470958b2ba42238ac4a8e312341cc9470acb7104c314560fac1e140a981c6e505fa4c0ab2ccfc31c8738e47218e4cacaf127c118565584ae0dfa5d7c8ab045e2ebab29c48708fe0f4ab28c6b72c9f162c26c564d80360034082564b82b2062ab24c08b03ed50be111942e9f9b12641194fc39f863f342948fdcac8f3f0c71c8e438a4e390a7e1c52f0a6a3f0a672c6950d263392b22c69315512d865b09100a45f17ac91755278386549ab1ad5512c69425684a8501214a1c2c1eb56438dfe1c0c1e956418d263522b1fd01f0ef12dd6b1f8b750c823512b1fc64b0c6a2ddab1ec93b122158ee0b681f4ac1f013cb074a938d2a1a4c549541d893e5072b1ac2872c6958e634b869315b10e5e1cb839929fd58de25494d507aa0f4c12e949eac6b53a43f483d6ac670654189563189720c4aae8c4cd2ba2095287dc25d04be0bba399c4af0ce50aae39990fb05552e6e06e8b9aac3f1aa443a8248aba31334a1f938f205e587cae8562f8ca6357ab16c3952c57131c20a522f872e48bab14c2b92c21589e34b869517d1589634a8b1aa51b4a3477456238016002409a5621a87e13348cc8254ac3f1b8c36c881ca89f129ca27561d927a17dab0dc6970d262fb2972c65325c958663248d74ac2f1264b0ac63f17dd579e79f8f01056e3c4aac2c8ab2841523e25c8cd897fb3ba41848f1697f72ff4222842f17f5479e26388152b09261e4c387989f0f12c48274e218cae38827b7c06f008202ca7b4c8b504950c4e354831304952e8606f80db17413d9e259948e9c5f50f44284e218c7e579a70fc39523cd38767108e2f1c3e0acc15f8e1c9c5f388416082b71c39387e70f82b91ecd38867108e2f055e0aec70e4e2f9f0e0ac47174e219ede3da415a8e20ac27061c0bf910cac23195c3298b46ac1f129c024804d28a1522e80e948aa6f74dec582560d82fe061c8d2560b837a19843154a4f8226293ab04c695187d581e34a8d42ac0b1a9c62449a393461362b01c4a9044251be82e946f092155364b289132a992c4e32486531625580636a86c90ffd52a612e826329512cee32b8649167557fe3248c42abeb57d426c55fd81ee4faaa54c6e30da252a2afdc63f18912d263248b48abf31aa425993e895c3192457055f78952088436d944328ad57d62228c0887db12bc1f655ef8cae57ba612c4b9275d2ff65fe843318494dee354937aabe712c43bc8c0e9a73194c69c52d7896a4b5aaf8c6950d2635a29bdc4b726f557be3248b74abdb1aa4259937aabd71a242da4ae7888610b457355e987aa1f9ca5055e78c922e22af2c6571071578e26c891112865762af0c6a70ce5577622395dcabbf10bc56455dd885e2dcaaedc49715e9576632b86b6a99b533426c54a18e1a5282aebc6a70c19575621a8b04aba720dc4d386b6a897004ca2555d1837a146cae7c6e10dae20729d1c01500120642195c4b9043a0caa827d421209e1de2965c125206923fe072877727450fee68b88ff06e2420c67883fb2ba2420c260884d215e1e4c47f83eb192610fc4058c4b097234d46618977071a0bcc19b92cb07d9311623184e687f7420c85787a911fe13044268c450442129495084e706e20fec94a849123e60c0c11d800b031d311647f83712ba2324c21f8d812ba2420c47f83eb192642e4622874108a6330c1338ee9254e3c52622cc451896573c25c8cf0ab9f2fccae78b94aba30ddc47f55938ffa564aae7cd7d02d65736322819d29b24fe247fd5c516450fae25f93f68657407447988ff048e0cac1f555cb880a4bb442455c9a23e4aa411d553da6561242622d53d18d211045a64c29988a30a2a35c4b728d5571e21a81f6ab8b02044018f632b13562468b55c38cca1d6a6ecc02f1bb154262288457073d379eac88de70dc951ee03495090161518e2068490a27356dc89c5103ab6e440a622cc4528f54a5600d839b252931bea318c6f18d2108c63a55c181f256fe0c1823aab7b118478f556b8a46456a472c40708c1103620688e4a9bf537cab553a1895e4e82a86c7032a190bd69a082f4ab77010405755b98cc2550aadbc01b002a04d26f3cde7003e04d2473c68d064d23960ad86758fda0e7a23ec38d093a086c17984b5067611f447288e70cea22ac46d88f7046a0c2c1d483eea5df12dc97752b7893a4adaadac26718e94ade34d92b6a88b0a3c219944525ad56ce151944900ee083a11ec6a3030608f2aaec1b52ab94ca622b9328ab6307040348216a8db12aca3654efa9de091aad7c4bf04a956b608993fcaaf305acabc55ab884a52caad4c4950769569e0868dbe847b03ec11e5547839a147c03e50d5a21a551c01247318e624352ad2c8031ec5568e2f084f90bed56860b79370a8d722e447b946a90cf0bcc24d8866a8d70e34213946aab3f109c1da559d8016006c0c7559b9ada330c3bb8d80a09b088482e86a312aa15c48268790ab33108c94e559782e63b0a9d0c4232741565621d9458ab2712749e594faab23007400b81348f2f1e5c39c87b6ab1f203c31c8836aacb) (q (ReplayFast.packedGroup 6 0x126426b84b114b9283e3c9857d15822aec31986b712be21c43db874106d628d24ffc4572445271eb3e86b693731b5c36784f309e21d449da48ff893e23fa3abcab328722972304d051049915f63ab8a8d0b6e16bc2be8fc315761d5c81a8609141618fc3248aa08c131ebc7e18abb152615f481a86090eae1aa425c89c70d6a256480e824d022618fc4dc49c78f5e40d430484b91f862aec35484f309ee18ac0ca8f688c133f0c55d84f309ee27fc31f865714ae271c6d5862b149a0654b70457d9f862aec54987af0f2613cc2788daf1e623c8c6d985af206a3a747a488412dce3d1c52e8fc315761adc4af887112b240745428a19141e285c353860923fa15f43da4a859f862aec3ab86a90972044c125860b13732a142e189b8aaf712ccabd56e9add2402ab91d665203e4e9ab90c69709325a6ab8fc93912bd5c56b8a970915265c7ab7ec5232df95c7eb8f87a30b821ab400895d12d2b19b4b4a571f9442502c27984f50f4616d408695f8ae3b162c26a571b93824e2c523571593f2502c24c971512ca244caaa8a752e33131cb8bc7dd25fd5c5634b96730d6a1adc35486530c922a845465585ab0a256ab89c4b109ad36ae27984f71b555c4621784d89b57070c6d5570f8cce3d224e9c6570c92274aa05c7a328162a02b86c69713195c2e358907327395c2611086a320915c1e22584e6916b22d4aec55ad897256b2b82c7fd208d5c0e3fe8ec2ae0353ecb7fd2eb0bf55bf63368756adf710ec26c56f9855a1b5c367801900220d94153837d06e21d4c1438e1cadef058c8ec56f189425bc2b7ac4cd271d4d5e3519356a5df0e34214880f25dd5bce250845906ee4d1c243837129d10a6e38f829aade30e5422583d4addf0e5422584bb08295bb613a83d6add741cc35b56e9955205b44ed56e587b2082c1e956e39c360ac478656d79e8a3c4c1d58eecadab53f4b4756cd92b61abab4ac7571519393627a84f71c99591e3bb8e769ff70884b6b4fc59b7241227e1c7570b7e2a32726c2230d1d377e7da8ffb10623fc2551d0cd1da91d5e72684f309e22a8c6ef87569547148cb668e4c8eaf5b543ab86530c9a2a8a726c75709e613c479e85251e5d38e635086c28eaf1d5c71c82eb1e7e393429384f11e4539362798f308eaf13cc79885230dae1b3c3ab84f11e7e149c7914e3989e213cc71c8e430a461b5c367875109e213cc71c8e430fae5a52721cfc30a5a14dc2998fc49c7338e4b2387d71c9a390ab23c4f109e65a52726c4f309e25b9471dc5250a5638ea535caa90ffa29aa721c4f309e2390a71cc6cf0dae148c71c84f109e6591c3a88e4c9c731b3c36b852309e638e429296e29c7313c427985230dae1b3c71b8e390a561d4471d56e789e613dc31456e59c6e39162988e44adc714c43a88e44adc31aa425b8f68adbf115c78b56dd8d9e1b843ff56db89924092b6cc69f02055b5e3509048adab13d427b96d38d7e1a3a814d02924c95b3636b86cf0fae1d42b05c395094e4bea550c4f309ee2854550960b2d994ac606e92b0ada31b047ec56cf8c9218fc55056cd8cae274ab65c6c11b921aec82456c98ac6498289bc3fd226d5b1e29186fd20cd464e0369192812304e404856c380ae5b0a871c05b005a438ab62c6ef0e8d5b0e01681e70576025a8c6c0bd02724632b60c043227913ee37984faad7f1d1439f8c06a19b433476986071e75433630286031dbd3aee8668ebb0bde3b0a866c5f30be23caa6b0c153219932462ae870112d531f66b08c910e7e31f26b0c7410e8a3582b5ec55924ed1f3603587ccad77152c0a88f6e89f700d427d56b992de4314b5bc71526795ad602d802b03da025a935c04b24d55ace2b0820901695ac62b082092d5f054405b478d856a1e32b56c72313595aae469829aa757461c9d589aea2e3015c0f3927e878f012c1e34d1b8dda14d48b8411980b204e408c4cff99ee346c2148cfead53011c18e8145828a4402398c4f30e610f3e02783cea76700a437493b289f7160427d56a78a4649da93fc53524fd0b360368041059a02ca939c6bb24e55a96592877716355a8e252823aad431c0c170831f0509437e38b90dead3f334c15f82b91dcd5a760b694bb2a7d5a6e25986a9216938be2618e2eaaab10bcaaa5699806e1be413956978ac2053291ac3c924694616035803f23095a56b4a96971c9523064609264a9e753cc15a82af1c495a5e7e585331fc55a56b4a8e530a523f4ab4ac5250a5a3902b49c033075609caa2fc2e1063a517ab48c60121e5486e2b1921aa1e71c84879521b85d6486ab47cee91df60ac4704568d807609cab45d49520155a264d78414aca7594c7118e31055e38aab29d65305760ad47b556539ee20ac47c44d59802a3562576caed18fd2d3e250965309cd2bb65a7808b15d95a1e3bb8c54ad0b1a4c35393712d0746d43585681833612dc1895451894e09d4a28567f8e8210cc41d567d8f6a59ee438895eacf3162c35b5677ac9e4b1ab3ac4952abd59ce353863f0d6538a63558e28aa631a74a9843f380b60fca9dbc02d276d59a624c9668a8ab12dca2a555d88aa5572088c14b02210f9e22d83e6a45300dc91442d98dfe0b629cec49d273953ae09594ea874b00dc1d2531f89364c7a7fac7051fe946ee03291baa38f01c48e351ff80e247fa4cbc4e9132d4cfe03c933eaccf) (ReplayFast.packedGroup 6 0x5832961c01128dd487e0089602a4230044a4f51ff8022536a86ac01121a9473600891cca3f70044a6151e3802251a23cfc0110f3d146e008851aa38f0044a9a51a580224692886c0112219049e00881268603004418051b9802250f28c0c01125e545b6008939aa29b00448b6512d8022471a87bc01123fd43be00890f68dcb0044372402580220092875c71700b20aec01690eb053243bc21a8096a1df1bbc908887aa1d7016437782bb005a2334468909310fa09c42208096a1bf1f6c3a84c798a6a31e2845c7172d894126164921e9ff70b7cb5d49199232489a102c2050aa64f4c33485930b1a45327e2c1ff23f53f0e03682d323293f068fb841905453da60168057012d3cd616083f29c9b1ba45a24e1d86ae0d6c0594dd99a1e327c3bb8d1885b701b416d91949b5f0b4c91f4dab816200fc1214d2f8d8219b2632c34527b12d16199805f21bd2d0e0a5915695831ff41384abb8e42019c9dc4ab385ce5aba554c7352ce12a869688d0a953b52541194a9388725c8a540c16d045d28d628e91b8942b123424183d09413004407990ee940b28145a2843b16852816220844718c9274e5ba92c28d9f004438490ea8007460400190dc89ef003489644f59e4e17d47aa44f3886e1362278c18525f5006634b84990ce5004627984f115765c54008801910b628d2279c4f709e22aec4e9801909e613d450a86cf26f257b2367c6cf1b5613dc2788abb1412274c502842f2ca128562789645157513de2788abb141213dc3248a1489ef13c455d96cf09e22aec354863313a613cc27b862b032a402480e895909e22aecb2286b494eb182c7984a6d892a4bf2505c4992aa9282650586ce93b724fc49b46cf8d9e29d24e9c01115011b3e4e986ce939724249d346cf93b6502c00889db0d6e256480e86ad0d9e282435489cb216e29b4263801910b6213a4edc6b712ca244ca0089da951b111caf14a85a3c6256a53bc4950872135253ac4f1157529ae24a93a68d9f2aec00c97150d9e042a52ec2bb1bb128d64278849098e573a4e0c4c7109d1b3e42d801180220dc436746d792b259ca367c9c10d9e40d42788abb0dae276c32b810d0d6e257c4478a5d027e022451a4a5d86d6004252bc80b0db9007e25d801e948f112c85146e18cae042236ec4c110a11b5e50586cf80220d6436e86d70d9e1b846f380191a5d27e67858f5d06663a92425c19b2dc10046425801109e22aec4e0801909e613d44fc8a470d2e4de44c649b99156256caec484b8b86212c27896948517127ca9f401f88964972008c84b09e25bf400885c115190046b8489b90022007c082828b0dba1b3c3c58e771382291c06f8a9c93734c5c2e184f1003213cc2ee8149029e26e2526d6e31df1288616082bd1c4928667388eeb06123cd250bc7dd1ec5283e22c936e93d7036c73e484b80221b3c5078287109613c455d86dd2e2a282c3c589eb2dba285c9b79709051629ac7aa4a1789e22aec4259715141627ac50b86d70d9e283c3a98011003e114c8cf95cf2e1204142ee96a30cc2081c9e34a1789e22aecb8a8a0f10960e0a507c84b0dba1b5c36786e106be283c2528a0b1bce5c2400c84f3003e546ca2e4a0f909613c455d8a0b13d7288435489eb13f1282e00c80112ba127ae34b93832e35212e1bb884b09ca0544b7c8a349373546c837484b803242ba3abc4c110951af632b86b28afb1f543c544f1ad963f0a00cc7a300310426b75939c8047203c9d24019941e15f4008801f00323fec27881010ba6042200cc0230032283c2be863315761adc4b2891315022884ab08a4685430a8435e900110463eca35ec81f105a3f02150cfbf200a209c7ff402380460a8400c8a0f0afa18cc35e8abb0eae5c241458f588eaf1adc4b2891312b622ac52389f91502125cb749555205e29d235ec4cd1c9a283c2be8011003e3fec9fb96d909e1008e1508019141e15f401186bd10b5008e8248db90516088472680230d822aec4dc87568543283c150475794ee27acb908a0a85431b74367878a8033006450b82a1141e16f43ab4a178b8e0a8600c8a0f0afa0a8431984f1142e2aea278c6bb0dba1b3c3c584f509e241242d1828b1b71285e55486b712b622ac4e08a47282a27e23abc6dd0d9e1e2c3528fc505172b0452387771539008e00884f509e2007c2d185cf0201006625282210982283c2be86dd003e1ebcb8483030922006401185c30705008e7fd80230dc2177433686651b56053c99a839e80335c247fd801906ee177200cc2210982129400f86dd141e1ebc18184910dc2008ca8485af206a5c247fd8abb152615f436784f30032004427b85c30ac2157c50c88410eae198431890891c3e102414582ee941f285c2d7903506e215f45078ffb2e12177455d8a930f5e285c25584f309ee286442087570c62065452e8a211382044cb0f4757957618cc55986a70d5e256480e875694335c247fd8abb15261304319884d1432199c85c89db14ea5a045104a198cc24a84ae74a17941e3fec55d857d0c661b3c370885b2e121ffc50b85dd0d6e157c4b2891314311d5e5108757138128667b18f51105a13645404a179ff61ebc42d84ab0afa1b5c3678019002203d42e187510cda1994a0790b906da08ec845845f05125acc70e8a34941f15f4b6587af0afa27e45078abb0c661adc4b289131502))))) (q (q (q (ReplayFast.packedGroup 6 0x1ebcab88355021a26a41af84e313e126a612b80db01be008437189c5139627744d48a0c939715f435486ab155616e454a49c580421b8c4f38a7913530884351947e8afb3d9c26c429593ba27a450641ff81ae2a3c51181ff089a11542288a39138a28f424a829504ae27f44e5901d2cca55c451f429581ae2a3c51181ff08a228f4263844d1472125422a89c5146e12c42688909203a0a5481a8255080e16bc4284295946e04dc4fe811325b628fca5b838483ff035c09b81ff146e0a5426289fd2b22044c74b429583fe097c06b8efb04ba3ba46d18a8f144604dc368826307ba105c20a905d052a22fc84988cb12e2459478891990afa0e142718f1e8afb148c3d8874f21163c5214ac03304d6430c1d086f922223c6a0ffc25d01ae3ba412f8efb151e288c36f86d104c60f7419484c32832105c14a88cd212609bc0ff8f16852b459414a82931e221c5c04191991e2a154470441ff86c61e2a06bca4308422a3c12f826304ba0f7406f80db03fe26a420b84150afa27cc06b89ed04c2098c24885cd139927b612e80cb026e003c00b80b1233228644f683091c261f6c53149ed84ba38143ed90fb144e3bba06bc25d01ae032c09b800f002e27b4058919914322d141848e0513ae022c5444b4588421b6412f825d1de23c147099165119a424c9328f5524d2298e87d8f4b144f14bc51349ed84c2098c12e89f313da12424f9cd9d061236e24f6c0db01be16dc4e649e9801e00844f449cd93da273425484a514c610e453c49e98d46263a2bec6df0da215f24d4c0df151e04dc23f84bb098626a409c89f1070a097c007801704ba1ec44f48ee71c0a0bac05887d50f923bbc2918ef11c9a3bca4f4c30913d127c6065970b27d628aa4f4c25f001e005c12e89f1016227a417749f18f62097c291874f0faa3c147a586ef168a1f247a949a9898a130cac884bb04ba265674983091d421f541c241ff8842097cb8a81ff2c5a2a3cb8580db04be098c9f889dd026e09740ca81c313e21aac4d483d103f627bc1778995061227a409c82491172252c4f9841710164c3a4f9c4bb098656441c287cf1d4127a66c18e1320ba1f3c25d84c3070926a606d84a113ce12ccb1f824a83ff2a3cb8a970b01b609744f281ff015a27a44d481fb0386080c4f886431dda0ea475e49a98842097c131962a83ff5c54210800f004207fc0c8820e83ff035c54797152e16036c4f281ff04ba097c21082ef04c64fc44ee86df032a070c4f886ab132a0c244f98e171c261f3c4d449f38e6e277409c8249117621c43ed87b913e5265606d89dd026e005c12e801d1c0a04e47498249026a40741af89092ac2279a0ffc25d04be108413193f103be04dc00b801d07560eb47738e051d6e04e474981350b5a0ca4a0c8eeb03fe2654776571581964cd4b8a971b94ce1ff4552488784be098c3518887048207ec23f8414ae2b032c99a86d10dc6201c36f825d1dea0c242be8f54951f5c94547568f8976129482e4a8f94861b7c368825f04ba2a3c774928d06123c5c3e7878a951f037c156813704be0974b47844f08a60e2454787db0faa5a7c7a5970186123bba547c2ad026e003c00b80b3040e08342e686d1001e1b8c12e8a6304ce201c54785091d763bb2b47c0df055a04dc0078017015e5a3c52084bb09c25c040448d8320b95c06065970120e22732b47c0db01965a3c22597152e36279a520c2ad08cd1e9e09b825f04c2113c2298a3906fe0e2451e84c3096612542688909203a1e9c1aa810d049a1aa48418853148159562628223055a04dc82e84e12ca95c961568137001e005c12e825f29fa02ccb928ee7056e158c7775725855a003c00b825d04be53f405982af057a158c7815715899e5a3c1568137001e005c0579714ae370ab409b801709524cd4a909715ae2a386ab47c0cb04be097403f808929fa5a3c2279701138a12a412080df0d462732b8ac25f04ba334c3ec8388ae17288c06d89deae130ac451957019386036c4e2558b871a562ab7fc81710911e963d28850ad4b5a9457a48fb928623eab7ec13f26fe1ad271bce3b1c6d5be60098009020540c60d58429101e12dc81855498c725522b74d29d0495195635486970caa5c2a1eac395089e0f52b73cf1d1e26209478a5429a8522592b71c19d0c820c4ab6ec12504a55b664b289130ef15b3e34a969aad971324a6156bb8dfe41e2b59c66d1e915a569bf813eacfb1904359564582360042b01c4a50d424a8cb01823eac6f1a9c9c145fb8ffa17eab09c81710261b92b06c6412809580ead793d923dd574635494c0ab9f12fc826493fa6e224fc9fc55358c6a178435891b50bf5542617c80ed02564cdaa6dc85709822132453c1f9114e1352a6cd01d201153560659016a98740940088254a93f5364125546fadfe08c21a7c499069d51a68d8953ea89f1a6c0b99700a2270674889493f927e22e2a1ec7ab0f521b929efc02d056201649ef8298a19f0bac36890cea817029c0508024a7b303040228010a78f409423f8240a77351649bb53b582d610e4a2c822ca73707847b453838d261aca3fbc6f709d237a413887f7203541a63978347226e0a92813c6ed0e261ecc2c09068903b387c40e40118022409a717c0111c5d4de60089636a6df0044a27530380224c0a574c01115d14bf600894d4a5f70044b0952f38022) (ReplayFast.packedGroup 6 0x29c23ecc98915490a5655286d10dc61ffc4f1829513ea27b422787d90842126434d84d5121622ac118816313d2277452190130ba626f23ecc4ad271e1f624f6c421154a126453394fb13cb564c455847325050a564f1829513ca27b414a89e30cbe003c01089ef05d6064410c49ef8cbe1b4437188010eb527b632f86d10dc6200436c87530eb5279614a89e304c6214c96e8f1f087610bc52f429593c627d412f94a908fe129ca93938f0fb20a545388a43085e50742e88a98852b27d4a54847f094e097c4f195270dbe1b443c5800f04ba00745388a43085e27945fe85d3052927a6131825d231d279e34386c293c72abc4fa89e3154a18e4533971b154a1784a2749e393ce129c1808a1d09662abc4fa849904c2005c01089e313ae0754b32819d203a366c4848e1f09a210b453849e38602287455786ab096652a4210844f13c65ba24f3c9f5148616e44f2c49915325084072904f1f0e22bc23a8a5911be0c449b183aa93c706ac53849dd9486507454c49cf90a64fba4e5d64f2ce52726a948f6493871aa485b49a98c8a203c41b430184460c024cac1ab2a91262624c946892db131412f8263039e3652443c6a90d2e135448889430d691f6625984af14050d3632593828603133482e40af815e0d344e740af815e0c0453247a789aa4ba441c474f8756290a2c8c2ad0db21b443a943ab957a1ddc54c434d939205cc4e1430182d627ba0ffd69f19a63c0c1588eee826b1b64368825f04ba3be478682b305623d4490d8e1a81af16ac31740af82da05bc4f24087826e003c00b801d01ae02bc04381ff0fe204d41809379020239b4175882d1ce90c06533813503fe1fc404380af01ae04dc007802104ba00741d08301015a0eac08081050e9e1e9cb6b859108fe063c1a645918442097c1318417082a417431282210fe208dc2c88ebb15491e9e12f800f0042098c0c7834d08fe105c30f84148e9f04dc12e80d7010e07fc1d5801d001e04142b881010d46088401086e329fd0eae73483ab1cd90c0609b8135001e0c0491e8087026a07fc3f880af05d61d6a180c135026e003c00b80b104ba021c0ff825f04c64fc409b910b2b220c043fe8a5502262842180ce9707563a4a14ac1011cd904d6043825f04c658ac12e80af04be021c17781ff055a035c00b83dd026a39a47358e6d1bde1be41d5802d04e222fc46388cb10fa45943c68e711cf642a48cc8e730a464eea09ac137015e021c0ff87f1001e005c00e810126f21d3c533800f003a0404180813505290c0611086d90da21b8c131825d09860d7c53e843b1dd20c041d782371d711d3e12e825f05de1b6436890de8b9b208c78f434d801e0074080920902090a5612f825d05de1d3c1c241ff83fe1b4437187fe83ff00740078087002e04dc06b8e7902024de409a8f1b03fe0a5426195911d460d3421d8a4f140d0d36500811314950a5600e800f002e4de412e8ef51e3636f41308263092208dc76183a914cd07fe00e800f002e4de409a825d1dea3c6c6de825f04c2098c26293f1092208dc76183a914c2111c4e44087815e1b44371844d100207fc09b800f003a0f7406b845108aa021c08285cd09860a54194825f1e121b7c36882e905ce0d8c1a68f4d1c2e1e2c7ad8717240626247aa429584ba3bd409b800f003a0404130822104c6124411b8ec3006e0ca412f8f09020a0ab4751805f05d20b9c1498f4d1c2e233437790772126275c6e782948b9b04dc2dd8384852b0ba42cb8f4d1a363caa0ffc0af089a5c6a043c6d10dc6200473c89d7052a07fc04382e71bdd0a5612e8e69001e00841d7818f1cbd07fe12f8e6b04ba39a415682e905ce39d46f786ef0e2e0164a1d40af81ae04dc12f800f002e097400e81ff14460a5421085cd020239a473582b12caa37bc4fe87a7015d173609b80d703fe0a542108a23001e098400b801d026a59541bf89fd09861e9c90f8a40852b288c12f800f04ba007414a81010b9a4a3409a92508b9b003c00e8101020a288c12f801704ba53f409a951d147a482c21b8a3883ff28cc0ff80d7026e003c00e829502020884b47800f003a041412f801704c609741bf83890986442c20b87d91dd253f42e680b28fb30e24007801d0202041435186d104be005c12e888729fa0abc15e91c904063c0c81b8f010fb244444178f62910f097c12e928d0fb23c7a14ac25f04ba39a473582af1cd907fe06b86d90da2097c12e81ff1cd239ac51982b3056239d490d8dee83ff28cc09b800f003a04040ff84a9046e04d436880170dc609741c482951d6e221c702896d041a3bb44008ef50be62a92443c25d04be3b9c15c8eef0fb23be214ac137001e007408081ff0952099c53341ff826e003c00e8101026a088436c86d10dc6098c1bf84c3060104d6110968e81af2a3c51989a903fe036c06f80d7019600843718263139604d452989e30d4615c44f4868f08aa4b742f641358196035c4d481ff01b6037c09b825d026a40d4443845108aa26540898294932b04dc4ca4887a06a131c065825f002e00841318417082a3a5c40d81390226075470489dd110e283209ac4c70dbe1b4412e813517fa1e2c4e6c7d325fd04d62638017003a04d412a8451080e50fc3d18384939704dc11195911b4648ec1738d82938b3a4c1848ea09353130c0ff80df01ae2a3c12f82612106)) (q (ReplayFast.packedGroup 6 0x3b147a381751c3202447a7853700b60b8478e82c10d8b217cb5a42e181223d3c7628f4702ea386417085d59dee013c93c82ce85c3108402d87150a1607bc29b802b1b82371437782bf012e21ec43c8f652126431427282710a26468c1d090cd074a3c2c168840308bd05d67a380911e9e3b1402185d51dee1bbc36282e11e761c544188f1d1eca0b9c37a84e5124a24a449688972126227c469895102ea3b7c10091af08ca3c2c1ee82b322c905d601b825902a601940f28605233646ec1ee80bb08ca117c05583a104e605d418280d10452040473d49519e8e02447a7882b2d823d8237ac0911e9e1c5402191a31dbe155c91642e19e8e02441708f4e8d8b010c0488f4f0a4614ac79d806f02a2366c05945d581223d3c7a38d9501720b3a283cfbd1e150b868e182cf90563d82048c2cf1d8a02442ea4119a4823d72048c5591d4a141c9ed8e7b1e3a00c45448e191d76046415682e105aa024208cc5071cf61f6c38089512d5a26743948f5d1e763c2c15a81188bab0b3c75287011d8a3d1c3628e1921ae010c2ae82eb23ba25ac79d8f5d09d6018438c85070baa054473d8f0b016600c405e825b00d63b7c866815324251b167a382cf1d8a00ac0f786f5055a0ba417082d51e3a024677b83a91e163a9402a85071cf6024443d88792126232c135827104de0c143628f57052e4f244fc46f59d4a1c043ed85070aaa5ab44ce8e7b1eba3cec2969242859f3b14167800900e201a403a80731dbe386479d8f0b03c200ac7738ef705c248ac19e86f51e8e360c2968ef521b643ca37ac2e10ab2150e8e58f64859f1bd477b82cf2d7a3d1a167cdc30dea3bdc2a18f3b059e3c2c0278ec51de6386401581ef0a5a0b84915833d24aa3bd602c8dc32776024c78e8137248a491a2a1c54324ed3bce2ae92768deb3b1437a90a71e151bd671d8e931c320ac401b82590e02370c27587210a0e155473d85af1eba3bcc77a852d1e8e4f6c78e8f091eae1bd4184826f0eba4f7c45f896707c21f7c76f85a90a02439c84c4f098aaa165484d4ef58562453a779c1ed03de3c74775d3db1e8d3b9e7498e19056200b4380800900e201d476f8f3b1bc24a447a34edba3c23cea75dc1f303da3d1c8b18ec49d6f48a47b04e9380d2051c175920c9cd344fc726c82d1ec138ee2d68f3a9c4f16ac7ae4e05a2e63d5a6f7c2c11c31373e78e85611b7b20c47a34da380da010492643c59e8e0ab46e1883110563d9478e8f6101723bdc1598f0b078a0d1627283451d4a473c7ae8f2d1e8e148c79d913b02a21f74492926f20ee424c182891514f23b141d090f4868b051c1a287dd070d367641f8de91e1618e445f90c521e5366e1738d9590623c726c1c07100ea4332669c02f0a6645125a2c53323390766006800903b12abe360855f0cd526b6391870305c226b208cc333023244d494c4aaba73a41ccb064aa588761c7a54cc4991212242c80e88ab201207941184995896e2652549c49515252a0634d8a80952b088ca784a8f8a5a38ea523c2c122e11be637c96928f9b00fc3e647a589961e922b2c4bb148d0b6e2b282da85af0b5c8c943c783fa0f1a544c2eb2d9129e637d968c94cb0ebcb4c4a638f06497a530c4b528891e46111879094bf121ca30412d896a04b21efc46b07bd2956112929494a7512c7134a4f89625322525c8c32c1d1e7e3cf9302872f123c1cb4a41892a4e8251fc43525790cb625a832c947b04bcaa3426588b6099251cc4c7238d275eb09884c939310ecb3b49b38d2632224c2c2552c8a40d238fd71d0d650f8e23f93f68697098413184c1092100861a58f5f09be0d2c12f8f0708fe005c01084cd098e210c7ae871f14e20f8c1f48f191db6074c0fe823f0d42216a38fc9d710b50d2e422825f130a3d441a584c1098e211c38f838105d228e238fc25f1e1a0d2c4238f650e3e131c26684c1130a3d4412e8ef908fe098418289b31eb20c9c37a8a3d070e433c1748e1b13924f7a51ec25d1df2097c786814b06da5c2470d49b3826a0c8c73e8a3d1c3626cc516c36d146526ce12f83872b220ba475389c9027226ca4c2c25d1df2097c78682b30696130426684c7108e3d9451e8e1b005a28b44c28137070a0c1404288bf23c2523251ec25f14660b9c51cc9c914e128de4138f1e930b097477c871f002e008402c802d145a025486e88791e7a232c4c288251dc23d2430e81dc945b14bca4640e78066039c8614a278d3a599a512c4b32b3250b250cd0551e1528463c9935a941b1aa443ac8752ba127a609b959104c2098c35481130efe363c753849313d21242503c4cb0921280e24c968a9403125c3bf49fd893a4f9a4fdc65d278927ce807897c93e3439c34749ef89324ed24f6c4b329c91e9e39f87a693d3137c42d49e3aba2277e08990508f971b6426f847f0da2097c130825d06da1f2c19380f50296275c26689df0ea607fa4ebc0af14f91f2e266836d09be171c0a889d70f96277e51289fb13be5c8451649dd89321a7411849d78dbe1b4480c87888f971b6412f825d0f9607fa4b6c0af156d201e2728f0c8fb318f4a02429594ce0084007819113ea5c6c36886e3100e565c55240af801e008414a818b0fb202bcb8d86d10dc61ffc76147d9852a278c4b684210fb125b6368800f00421b8c12e818b29391f664fa89d70fb212cc2578a1d12da) (q (ReplayFast.packedGroup 6 0x493c7a3853303d2024c09b8f6509ca467c81640918092013e3eb8f6480930004796924f05b23d1c8b58f608057150c01585491e7500de6e182bb1dee012c915833d06860efc81d402b8056386402d85231e3a0004796855f1e8e143c492892d20ee21fc8b593b71ec24a2c77b402b84be01b401f93ad065200ac8c281550f9a148c2a88025026e047479d80bb1d4a01848bf850e805701b49d6872925ea130c91984190ac600fc12f806d0e524bd41cd8025091a4eb42618dc323a6453408f4001806e38640158f4f0002248c7854001800200ac7a791631e8e00dc70c855d00923cec14680670e42013c8c28edf219a3a4c64889f92d5e081c28a8f1d125a0f84b55404f80563d3c01b82eb1c3100ae01b8e190aae00aa024c0371c32435c2a2802b1e9d00de00080371e9e1c040268555230500de000802b009200ac29180010aa6165c2ca8f471cf63d5c01b8ef7057e4ec40ef81e902ea3b7a01bc5930b2e00ac2a984ff009e3c2c03f8001009a00dc048801500ee085c4c7818a809f00ac29180010e2e0ae405a804f10f621e484990c50232154c29f85970b2a3d1c79d8e7b1eae468c1378edf078e3bda08cc02b000201269998f6110560122027c059057200ac291800102323bdc016809703be154c7a381e91dbe013c0bac155009a165c2c9898f2175046605a80010e1e0b7493540b58056148c0008f1d21d63bdc08c80b51cf60c749b58e4c8233000443c88cb0eca20b476f8f6102aa4ccc9b59019079d02d6014852327760122048c2cb24d500de000804d1b8600dc16082bf1e3a493477b4037805600dc7ae885f1e3a20c4024c5531e8d00de01b8f3b0e2a00ac2918001009a370c0248f4710623c74168924d1dee024473d80b51dbe07a48d190db1ed102d612f8001009a0554843840305460ca4093918d1d4902460248f470002165c027d333059d01262a9802a806f14fc015c00124423d844168f1d000248847b0802b041620ac7a3402b800242946e1802b0b1a164c83a402b809a4284852818b0786165c2c98240800302447a780011e3a012401582bd006d00ae0008f1d01223d3c726804900563cec0008f1d02ea02447a78ec5227e386493b852f2d6a4f8477b404980563cec0008f1d02ea02447a78ec50a46156c70c82c100b61b12015c1750a8200ac01bd2771ded00ae0ba80011e3a02447a7802b1cd23862015c02b00023c740488f4f006e3c2c1ff90ea806f000478e8ec503da02447a790bf118e21f445f889b057a05d42a08dc324f626bc76f86010c2a015c0a992c5036204dc1ee85a524e6461c84084fd212100ae0008f1d02ea02447a78ec51b861c5438b87131e763c2c7ae8541209249ec4d791cf068e3bdc76f86011c32420485f805703c2054c1ee8dd0800302447a780010e2a24a479d400182ea02447a78ec51b86012478582d1040a3864000802b1dee013c387924b2092493490b82871e7601cc03b8e7b062a14bc7528edf20d204e40f08118800305d40248f0b05a2081470c80911e9e0afc0008e7b016a154c01b40b581223d3c0ba82d1040a386415f8ec5016a2274849859724524f4c7b0403780923c2c1688175040a3864144905f1eba02447a782bf000239ec2cf8f570eba1ecc3778ec5006e096451496c512e2424c4b4922904e21f7c7b083a1221d0a260488f4f057e3b140ba807b00ee3cec76f852f273621ec2a9909320563ada102c0430ab6083491f400180923c2c16881751d8a00047b0913f1c3208143a3939b235a3b7c7528de318c908160488f4f1d8a02d444e90930dd500060248f0b05a205d40488f4f1d8a48a445f889b000202d41708e18816b148c168852f1e7646cc8c389af22623b7a000cec52452231c43e825900923c2c05a8e19273600047b28edf03be13948d7404981223d3c762825b05123bdc1598845016a38642ea80491cf608147b09229117e231c43e91ad1d4a478471d42058baa012473d825b05123bdc0488f4f0566211405a8e1902ea3b146e187472736081476f474781223d3c3778ec5006e21ec43e909312e602141378747060a3d5c3d891488bab096c1448ef701223d3c1598845016a38640ba85d51ec21c2c93e45d580b202447a782b31d8a05d491488bf0aa6175476d40b59d8a00dc0ba80430ab644fc17391c1041a423405a8b4314523d847528edf00a639ec91480bd1ac121161448ef702ea0ffc70c86f585ce0b821ffc52301223d3c159828d00b214bc79d85d5009216ac73d86eb117e232c1ff82968dd705d41378e048bab36847ab85d50612481c73d45d581223d3c1598ec5006e0a3404288bf11960a5c2d583ff8b5a27e2144d6a705110b8629183a485131c3c0ba80911e9e0a2415c90d91c310a26027870f05ba0a1c6e18289248e13746ea8f57242e39ec93c8f6102ea02447a78ec505c238642ad83a5841a5aba170c6eb1eca0b84000887d12e61d1c3d988451eb90b860ef81e108ca0ffc76f417581223d3c7a386f51e3a17540488f4f05c23cec37a8f1d12523d1c0ba8e191d8a00ac6e08dc50dde0afc4a88f0b00b248041d2887b10f2065484988cb042209c414c83a107ba11842728f6492a302447a781751c320afc1708f3b0dea3c747628f4703de14dc8d982d1042214fc5a349298e2e1c4c7858f5d00f6217e168905e8deb02446de8f4e85c3) (ReplayFast.packedGroup 6 0x3b148e78f5d009e3cec38a80011e5a245448b90c5234644ec76f8ea5040242aa04cc0371e16024e0a882cc809f00dc78589af0c021cd4036825f00023cb40028f4f0dda0b4c08891c5230e492475283dd29d600e47a3804f1d8a2454490886d0126010477b90bf1e3a468476f805d132d024e036825f1b5e00940e1839b269d013e01f9185004a0564316403982220b4c92494eb06860ca48c383dd0e6a471475289af0c0201b412f80051e9e3f0c30e8ec51dbe054c02e80391e3a4eac0f1839b0362009444e8041212642fc77b4039822239ec05e80011e5a00d42748dc31b46455c77b813704b2219201bc0371dee00e48e88f56807300dc77b8041000a3d3c0008f2d05be3fec0a896af1e7602cc01c907709f639ec18e88192cba482c141403980ce24948d44037800a3d3c38b80011e5a0acc01b8f3b007225c48b0804f1eae1ecc713404f800a3d3c159804f190102460028f4f00023cb485f88c7123e3fd2027c0051e9e1c5c15980371e7601bc01c8971009e3d8438280011e5a45843d888cd05ce366c78e8f470eca3b7c30e82032ce219ac36985b90f11013e0008f2d000a3d3c415906d105a3d1c7628f1d05ce465201cc0011e5a00ec0028f4f056641dc8498dcd010a15ec1828039009e1e3c7ab404f807200147a782b300023cb4376803b212609c4042907725f2373438b825b00fe13a480d85810eee1fdc2f1838f0fca05444498141162900e60028f4f05660004796803b21260214376827120ee4be46e6871704b601fc27487d51eae406c2c087f70bc60e3c3f281511126050458b403780023cb401d80051e9e0acc376803705ce3c7401c8925125a424c46982710852459201cc0051e9e019c8d4403780ce000479680051e9e05448d4803b05661c5c492892d1256424c4698973010a4a648b0830506521ec41c1402ba2a63d72002c00515123862002c0011e5a00dc78e80050a663baa002c0371e3a00ac78580011e5a00e4002804f1d8a024477b870305ca1f0a048c0590df60ac448c404f800a00e401b8f1d00563c2c9368ef705d2024402787bb1ead024617486ff0f85013e15880011e5a1bec02c802f1ec217bc8b58cd3107e24840ef81e9061221b476f8e7b04e2055402291bc800b00e401b8f1d00563c2c02c80011e5a00147ab8091012649b436886ff1dee3d8415885ef22d6334c41f891703d20c244658edf1cf64f6402740939eba00147ab875d00023cb4379802b1e161c6c01c80371e3a0164017825b09d237046e2809124da3bdc15880931ec217bc8b58cd3107e245c49081e91196259c436829705321f8c138833110ce23d4ac54093806e3c7404882e9100a1b543ed8752812300ac785803900023cb40028f570de63b149138917218a016448c82b11dee517c73d802f03de248443f8093027202d47524005807200dc78e802b1e1601640008f2d005e024415682b11dee49b419287cf2d420c7c7628e7b07420f242f881ef1ec2477c48e8921113221fc002809301b604dc5aa84590711024601c80371e3a00ac785805900023cb40488ef724da3b1448c86f71ec20f24b50409180563c2c7ae871b007200dc78e805900023cb40178dc30df6246417487cf1d8a024473d90e91d4a16b418c81491e76378476f81fd01320c1491290c2813301c41c1838906520d242708297092223441fc892b2d2102463e78323008a49440a7859d0706051425e94670209012648d897b0ef500e67a3803727b63c7201bc02b1e1601640008f2d005e0ad401c803711a221f449593bb012e3d1c0f38edf0a9a026201cc0391dee000479685230a523cec39393e2806f00dc79d802b1e160ad402c80490b56013a024ce3b006f00e477b825d00563c2c15a805900023cb401789632532459476f832907ba0124496887f277600dc04b80951e8e3b140ef813700960554048910d2205024601c8ef700563c2c15a8059009e157c4d640498056141a01cc02b1e160ad402c80011e5a00bc37d8039009221ec43c9077212643146f4827124ca0e8c1d38091016b16b404ccfbd1e7502467b086ff060a000479692670af64be486288cb00563c2c37d825b09d237046e28ea5009e02647ab83070ee216ac79d8721253243cc4b3832f0bc224143f2404f9e163d744fc9256809300ac78580011e5a00e415a802f27765b0c7a38edf0a9a3cec0158f0b00023cb437d87db0abe48941389265074241947b0403980563c2c15a805900023cb401785230a5214cc79d8f470e4e15342d687db1dbe49a41f08f6124ca22fc46582930b5627e2015c2d5005500de29496b480570004796802b1d8a2a2470c80391dee429c3ed8ea500aa00dc78e925b14b900de3ed80391dee00dc5448e1900563b1477f809127b60b6476f891d1e8e3d840a98899277900e601c8a891c32429ca2f8ea5027239ea01cc037151238640008f2d00563b1401c8729214e1f6c7528055009e21ec83b909300923c7405a92931ded02d615d8dd6809f1f6c92d8092806f2a2470c802b1d8a07b40f08f1d1dfe3b7a015c02b0e52000479680b51c32150c2af85491e8e3cec866805b1dfe528c78e8037168a3d8437f804f0ea502eeb6182bb118102d6015860105b6158c8df8f47230a4332015c02b24da3bdc05a8e190ac60b5a05ac0011e5a00ec77f8edf00ae0244490887f009e)))) (q (q (ReplayFast.packedGroup 6 0x1a5cb4d8072801f011c53e8021099626f436f86d1001e098400b825d003a088490f905d14ce124c255878b148601ec0438a71095e0e3421184d31216216c042407b8042132c110905d0956098400e8017001e487c36886e31002290c36f878b00f616e41d540859b8e3be46e592bf1eb100860238385137a1b6436886e304c600840428223099a0c049b784ab0529021655b8a5914fa27a450e4021808e0e1452c8a7d137a1b7c36c86d10dc6098c0579017044212ac19183210602008450e8de702263a843d985bf0ea23a7a039c2571439011e4de86df0db21b4437184c1008e128c1ac830114b2379c0398a1c808f13040488a33137a011c55b825f04ba290c1c18085143a1aa40438a71096e024c08693fd210601fc27296d48127097c130952a812326f40238ab70dbe1b6436886e304ba0d7c1b58a590f16290c0428de7143a278c08989c4810b088c1a59035094a0434b8689f4808f011c4de88571b920214251834a810b27d4007801d148604044f5407bae363d52039c1131b1e417202bc85b1eb1013e6dc905c809336e41a54047894a08841a5403983d6079c7074037a30e596a015c40f08121242005c8210001001602e80bd10c900060008f2d000a3d3c00585230a4e14d42988f3b1c323d1c01580391ff62862015c0051e9e0004796800b0a6a38642938f3b00563fec77b402b80563c74005852300023cb40028f4f0a4e3cec02b85311e8e14d470c80370406082476f8ec5217e22fc465923900723c2a01bc02b1e3a002c29180011e5a00147a785271e76015c29a8e1900de14c47a3803902a23c2c8c480b11d8a003485f88bf119648e476f861d0b5a4042015c0051e9e0004796800b0a6a386429886f51e8d002e0158e19001600dc0008f2d000a3d3c2df804710f621e483b88cb218a346cb5b8f3b0a8e16ac2d685171e8e3d7475289331e1620c432486391e3a0b446454047805638640058037000a3d3c0008f2d008e151c2d685170a323d1c7528055228649fc76281df03d226c476f4047806e170c2e080011e5a00ac70c802f001600147a78f3b00b61c5493f91a9124a24b449590772126234c4b98dcd22c2011c75291ad1cf6012402780730eee021477b831d07060b741648f1d1e1610d48ad4073806e17042db802b01223862024c0051e9e3cec38a800b00023cb40158e1900b646a4495897322c2249484980370b8216dc04940478056386401b85b72126002c0028f4f00023cb48b085c10b5e024a015c00b006e00147a780011e5a15840a8854b1e8e3cec6cd883110563c747b08f6509ca02e43ee83891dee0c141a28d9c801700ac7ab800b008e3862005c0491e160ab40028f4f1b860b0415f8f1d00163bda023c037000a3d3c0008046809300147a782b9056638648e88ef6805700dc00080051e9e00ac78582b9009100ae01b8001000a3d3c0158ef7057e012670c80478ac20f12015c03700e60ab40008f2d000a3d3c3768dc30056417c7ae87b30eba49340238e7b09f616040244073800a3d3c78e8dcf1bdd00ae15680051e9e00047968dc300260024039806d00f63a9470c8f3b05823c749258099063a0c5473d9069005613ea04cd24b05060a1c1dc86c90d9642141528303226d002e384831f1baa0a14005800907820ee415490850da60c0c89b82a2806f00dc04c8d6480b31f448a34057800a3d3c3898e26806f00147a787b100b23cec0008f2d006e3864017805720ee37342bd90930b56024e7ae87b3012302d47ab4059800a3d3c0008f2d006e3864017805720ee37342bd871500b23c2c15c83f31e8e02448b087b11eca1b0494785dc81231c5402d896f12e6431443e851324fe18048c84059800a3d3c38a80011e5a00dc70c802f00ae41dc6e6857b01223c7479a882d05823d1cb5c8f611eca45843d891471eae1b0427d80590bb902460488f5d05a200147a7871500023cb401b8e19005e015c83b8dcd0af6424c04987d5016b1e3c0028f4f00023cb4182831f1dee0afc6f44093800a3d3c0008f2d00ae41dc7ab87b30eba13ec73d809301331f747b24093800a3d3c01b8e1900023cb402b90771a361bb42748c7f150e0afc4b48ef70fe648d47b0409185a200dc70c80051e9e0004796802f00ae41dc6e6857b1a36424c6e1872f10be0d1c152801300120fdc1fe87c901223d5c27d8e7b029e0c84082409180023cb401780051e9e1bb43b08dd513323bdc7b082bf158101660a78e7a80af00dc70c80051e9e000479689251302015c15682c105720afc3a0873b1e3a3c2c77b80911b8649249298329068e0c6c1e08f5d264a1e6c3ae8f5680af233443d80371c32000479680051e9e1bb40498f4707e620ac4188f3b1ec23c747b2892909ca015c93f891903be07a47628edf079646cc2308f0b07ba0a6202bc05900ae3c2c8d98ede812721ec0008f2d006e38640178f651a5e077c04b805900ae016c7858edf15523cea048d33d1e75013e0028f4f06520d1c9018f0a806f00147a780371e160b4c8e7804f1e8e20c478e8851213a0ff4a24404f80023cb40028f4f006e3c2c8e78f5d009e044473d8035204e3d5c0498ef705a601b48ca8ec520da3d8404c8f1d01221f4c7b24099806e3c2c16983a4809f00147a782ad01323bdc15e8f1d009e0e947a3404f806e3c2c0028f4f01323bdc15e8f1d05ae) (ReplayFast.packedGroup 6 0x4866d48dad250e36ca07bc3c5078e1a8c1ea80f7206e09049ab823d090211fc55c85810ba9046e090811b004917561728a1e8b031a9c0b1860109d213ac10e8aa70a3636a46d68db30b0215047e2820b2d1229ca1eac3c50a7e1a9c1ea8a1f154e482c349901914d2291424d902f14e617543998a7e8bab08f4283c4bf04bd0f5629f86a709d213bc2758aa7137e1a4c2c08a730baa17bc4058a692bae12a40c283d50a0e25222c0c4ef09d616022f7c69309d213bc27585d51016575c4a4893d0ffa17da2eac6930d4e1acc4ac901d2ba2467c52d453f878e2ae228dc4e909de13b4349853e8a0f1fc4b0e43c5878a276223bc121271911be27784ed0d6611dc4ac847108de240223bc4ef09da1c7c23b847923f90fde357971f0b090f7e1ef83ee878b2a9c1e283c709de13ac55c8a1f0d4e4e0c4ac89470c1e06548aa43c5878e13bc276821d0d5606741e2894d129622f412584790d021a4c55c43c787ee146c2df8507078e4bc433443c793ee0f1c28d8ab0878f17542f786ab154e1a6c1fb84e909de13aca6d880b0c1a252449e83c713b217e49a9817314d117be31c8aa68bab287c1fb85d3a3de16bc85845b38b5e47ba28dc3f70b660fac28d45b38baa141c32f85d30b6617ba2e9c5d30bdf284c283865f13a20fdc27594db10ae42e430f861b14de066c76945d38baa174c34e85070cbe18cc27484ef0bf2251445989d907ee146c2ea828b06e2291228dc51b137d174e28d89bf0ba62a6a2eac5d513ee146c1fb85070c6613a427784ed0d424a948ec80cb02c6171c4db86990b0a276c2fc45d593ee0fdc28d8a9b262e26fa28dc51b154d14ee05b87591c21146e28d85d5128224c4283865f0c6616fc545853b13b1175634d85070cbe18cc27484ef0bf216ce0b689d88a3727dc1fb92a50196141c32f86330b7e2a2c28d89d88b3b147c058454d822604f228cc4b50336044c2a545078a0e0fde1fb8a7e8a0f13a42df85070af6146442b8f491e5e426c2818f51008614dc70d45078a0e16fc2748f491e5e1b0c2c98501214a2a443858ec70be63d8a283c8590a9a16e442c85bf15061cfc28385bf0b3a2a0a283c4e909d6141a1c7c4ef09d60e3a27fc4e909d613fa2cfd63d07810fde1fb85b9153516763268a908b2b54543a84591a06a16ccb104581835650b4171860e8abb08f42a8c4cd04bd15362dc8a968a974a7c09f42d98956405c076823f01f20b622a1c7fd1e8914ee27484eb011614ea1fbc5c507ee2afa29fd2370bf1146e04584e909d6050429d892f1119141e7918f3f22ea3cc21fbc51907ee2a9c39f84e909d61a6432685070a7224bc49b45198b7e2a2a16bc6a10956405c076823f01f2133416b450789d213b42c185850eee032c80b8a4489ff36a46d691751b6d0fde4fb83f70b8e26fa27ec19f148113ee35084ab202e0b8411f44e18ffa513a207c46b147d10261ca844f25b90ffe341862a871f0e3c4a4860e87fb4baca9f43f789d213b44be869d25610f862f482dc879f206c31743cb821a40821e4c8570d850f1e35583c5129a22f410e838f08f24fe21e2c4ef09d6067430743c3894243c21e0c5fd0ce217fa1dfc08116450ee635b937f27290eae7d98e57056a3e6a1d3c3a71faa14a47f243a78a6a14bc7e543a581ba277ca6043a39906314c3bb8c8c873712d4991438f89da13bc440434b9512383a1a4c42f086a10a45b3409b855e026a1a2c0430aba465a0c5c0452afa062a1a1c29304a90cf643888d7111e1d04044939508924b8418482c686631294ae7432f89560902192c48720c10c661578f7a860f0c1c18c8b2b02e62df218cc16b02de2f82183cbcd16d205b468443018ec21d8a007c00f13ad0b96007898485c3003c9ec42df801e502a16ec00f28790b6e007961285b3003cb6542d7801e530a167c00f2c050b360078a088023003c00842cb801e38ba158c00f0f3d0aa600792fa8533003c9794297801e484214ac00f0e610a4e00791fe8513003c86a4287801e4732131c00f23f5098600791e284bf003c28d425d801e1e42102c00f147106c600791a482eb003c8864127801e049a0a3c00f23710516007916c826b003c8c0411d801e44b208cc00f21ed044600786e4804b003c01240b980c645a205ac267263d02be24c86970c7e578204cc80f0001024e32b867280f712a4afe4073a16e407c8034049892a2892010c48b109d003e01085bd001d0086024802100f6003c36f86d10f123d64516874e809f19249d74049801e16f4010807b001e01cc049837706e2138c0278048812701ec42d85c7001d01ce36f86d10f11013e5178a2b0eee288a010c07b001e1b7c368813500420dc427184df0f1616f43a7804e8043003c04c814b0042024c057402180f604d404c800f028e0ab40108072815f003c04c8147055a01ec039c0730701008600787cb04c6051c15686d90da21b8c010936f0529024e130825d090a239a010c073012600841c04093801e137c049409980f6097c12e859103fd024e3e58380812353cc7c78f75056238d2043c2af1f3502167d98f8f05663dd203dc5c9001d01ce12f8261099654aa023d0070336526a010c2210956417200ed01d2ba1003e00787dd04be3c3400787c9026a3d7c519836314b20ccc753810b2b21005e2538e1e801f2af40238a7d0042003c4fa896d0932)) (q (ReplayFast.packedGroup 6 0x2196265971690c71d0421f883a90c31394ae5880690bf3bec9598f148eaf48742d1412d851e0ce4096879310161d5a42ed16f271521661609412908b5b54422954e86370c5418d8490907f12fc41f80c0908b1c0ca8b483f8ec2097a40ec18504251d860c180f92d45030637285b901810f7e1ef8247101622ec80e884911d224243c9876087bf12cc216819b048e22ec45c901d11d223dc48483de900b130429f82d917dd03060608d4f100a31245c98b211ad61b9440e84b31ad653945f7883f197e037cab0890f111e1ecc2df8d5e907f132c11084b309560be4248838b107e34cc81f8d1514ee243c44787af233e0d5c2058c8f06aa0224a3a483f896610b4803819b121223cc7c5481d989233bc08984b3088e1364487888f027a207406f8cbe903b53945f7844709b2243c447879f8d421e7c09e40478966011a402cb210dca35ac0608d4f08021cea400c777149d10063408bef206a455427d8cbf01be293c3bb89cf1afd03066b580c108011fde083878f2c8d100662486e51642130442b853f17de0b648418cee85b30374089813d0226222444588d5115611b49f340c19ad61b945908223059e12fc8f795af17de037442b94db1cfa041c06081030946076420084e681ef1a8416c400581ee00123fac0f710c51f9607b87f4800f03dc00347e381ee21aa3efc0f710b91f4607b89028f9f03dc4b446c781ee1b1a3e5c0f710d11f2607b88608f7712ac14347b3811605023d2c4c710a64bfa3cfc0cb065d1e6e27c87890f234a24852908e8f133cbc3bdc6c11e45146604585188dcb1b946be47718c8e2e223b2d473026632ca372cb930dca2a346a747638af254ba3b0d46506751d3e25887788dcb1b946be474790063d12399d45710391b9659086e5172612fc32b95d912b6257c455888f206a5494086813d027e0224647873306d632fc9c580df17de09846b5473b84ae33ba39acd15191e129465f95c904ce1bec77c47339a2a200c6ba86670a851cc634b8bee8dcb1b946be470f885a5132372c6e50e1e31246a794090e2e0d7465f4717892e5b3c2dd8d6a8e1f2c846248d4f19de1aa425995d1203a24244ac8779197e1dfc24c8bef20323884af886b08e13192c67446e58dca35f237dc4e51dd11b963728c4906b22c843848b93197e0d7c64786fb111e257caec470986b21bd635486f48df74e549ee80cb0def41c46b546f597de4e1465f46e58dca2c82379d67b25c11baeaf4801e8dcb2e4c6248cef0dc722d4ae846d58c9635ca2ffd345054601dc8eb459f8e820edc21f93388a7f4b0435082212162536c2d393310d1d131600f96630ac90d0eb6d82550366049a143c6a1254608fc02284c5068603048124161aa4640dc99a81850d0603b41438255090e058414444ffa8d642da277d04f0eee0394a10847529623622276d4bd260a0f443c387e889d7128c70f844b028e09fc9d44479896242d2237c85721050f8eac293e4878f23cc47184af051e418a1c7c2cd2b7d03de1c7853f0bfe03da1c7c53f01ee0f8c266859e81ef0e3c53f80f7093214fc23786a7078e0e3c1f184cd0b022ac440d8a732cf25552237c3c7071e0f8c2668581101603dc29f8697043613bc27584ed23fa1acc23c847112b229fc38f894708de1b521f1c3e3143d13a6263881b0b010e3e1f18a1f09d214fca0f85ff09d245540ca941f01ee14fc34b821b156213fc353838e89d314fc4ec86570a7e03dc35b895b127a13a4553460f9036007a1f1c0f70a7e1a5c30783e308e21aa423c867301ee14fc34b860f07c613fc53f460f8c1e14fa36fc70b0a011b663d4800e8dab575c558459fa71e167a274c16d09d11b4e24c81ab0d565ba2368c4c7102a2142362c81b0f491a0625894e481ef0f1c07b8ab88c3b216cae246158e16159a128c14504a103de30780f681f703bc07d80248c1f1924553459f8cae167a172c4cd05c917fe31f8649153d17f60c2922f266a0b340e0809d0421167e32489d08a8312ac96a44e989d213bc34985f881ef0f1c07b8ab8824312543fe859f09a903de07b8693154d03de09080f688df1084217843b088e29cc53488b713b104862a08a7f078e048450f86a907c611bc6e5842f10b652dc53941218a8229fc1e384eb099a5bd48aa89d90242111c42d846f0cf617f430f94928a8313ac27f83e3143e5bd49c9915513b229cc09084350a8217f61f18a1f09d63cc428b85908a8313ac30e84e51e2113fe27484eb1b9636cc6d48dad10aa150455f84ff0e7e2a2a07bc0f7156117be3ee885a8bab548c0ba40bf899a206c05f4581909a21443d1885a87ef1e9442d43e389de13b410e86a923f90f562f581c703024752090d3f30c3e189c7f140f793ee03dc09083c709d213bc4df8a9b15721a9c34a83d502c62a9cb4185f887ab0f1c55c86950d4e13a427683d50d62256c49a858501be2914255823a87ab0f1c55c86950d4e13a427680cb07ed0f160da81bf059904861e2812107aa060c0be83e3143d146e08d825287c7046c81a43d5943e0f8c07980e907a90f8e1f1823a87ab0a1cb6e412181ee0f1429f85810d56087427484eb07aa291425580f504762a9c0b181830242146a2c0c6930d2a2a421eac0f70a7e1aaca0686ab043a13bc276890107aa13a42758da91b5a36cc6c592850a82367c46183091b750f5627484eb01e6) (q (ReplayFast.packedGroup 6 0x3cbc70d8f3d0dda0b0438a914b0a25277e356885b1e9219b4291885b0c0245042af85530ac23cf47a88f2f1c361c54286892d10fe209c52389db8002187c77043a7aca20e9a4ecd0b92b790e9e1d388030d5a0f547b1885b1e3652dc38bc36f08bd0e9eb288717245e061480c84ab13ae1f743d19717224e5bfc243848910260ac413f94a707b2032c44f96bb0e16147c2e08985074e4fb24ebc6ad13a3216c4e2c9231e911c5e38b87818fba52dc78f836f08c91c5e1d086ad060a216c85c8f1f1e92119433691410ac2157c2a982751e7a386c7a88f2f1df21c5499e802d0dda547a128c6ad099a5bd412887170f020d242c0881b0f7b111c21d8b648e2f0944b7a87172bba1e06b2882508e2f133425587fb1036462c38b81cf083f414c20f4251adea1334356825107aa160440d87810f0b0d243de4781a8e613342c0881b182e118440186010f0a3e9c7c6885b108219b48a087b10f023ee42918fa11f6a1d7438d898721e51ef65b7844119e91e1685c84611f7d0f5688c8d0684a35bd426686ad07aa160440d82510f0a349421a8b7a84a303b407c817504a11e1626697170d5a216c2c096f516f6204c08582dd04fe51cc40d8c1710161334b8b86b712ba229443788370fe21e143838387055a55dc0ca861f2c9207d47e9906d1ef51e162559423064e514417d93a905ce28f414b4781899a1e043c282db001e1ef4a1f49bf8c922c1a4dec42b159126e63248b1e936f200c4db4969895606149178968936f43947fb49b18c92195c56649ad900643947b1441f872a107a3c1c7870f0604424b9c973004926763498b1e8eaf4b8c3ab485990b20eaa4ccd6950d6d25c60768970932f428401f8566930b1adc9bf814092f7191c35b4973a1de45f24b8c0f9028925be34280c892db57ac315496b892a559a48ec1c1123925a6121889f81da227a4b3c4ab0d0617ac197823f01f2063a4b1c06f2b01254666b8ccd084629aa4a4c495184525163248c3082f719840bd49378c922b62499c43325ad24ae0e092de92534bb49a886dc924719842ee49219036070c00f491f8f26295a48ec1b70049246e21f8741255924660db817d0425098e3308262922f43bc2484263804a0b7c9b041cd87aa548c1318175039a051487787628bab0f542ea49058c923522278c4ab09e1013e25c8113009d240e00a8009031d1b5636a8b9082af006c0ab928092033884a698b8e84bb496412e48f788762794a0a48e7888e2356a2c9540918f19343fe883a91831f2c4684121887219440b7812091733884b8748b789322a72459c4d9088e2d5a44fc0f9004921d634986951acd20163248cb8800f227c00347ed82de07d23f5c9b927151f0e3fe816f26251d9606f877706211cf63f5815d0bd91cee044843d03ed1cd68638a788e2f088c2268275072a387c50a91e520660bec0c08024852b514ca9682948deb1cf43b987b88aeb0e3421495928aa3102c3f694ec88fb0614b764343899221f41a1440183660952060c0c10b8a15d2060c4011a9e154465f8b210dea2fbc2ba80c108fa11bc677447d90ae036c3b2847d1892201439d447da6a63454a6d880b21621e4cad7902f032a11f4699440196421bd45f78551197e15d4200887519dd100624f840118924054337877e8deb15d406092f10de91bde2728f848deb353c060857526b234546bf8551197e10ec26c890f10e216fc2dc8d5f1ad61ddcaac45758aea4c2c6be8b210aa232fc37b8bef0d2e263437a810d0e2d1bde59080c10aa235f42ba8d7f0dee0d7c6478d750c9232fc35b895f10e24b843bb8d6b2416345421f87348def32fc67787652e1a1bdc5f74765821a044c38bd03518911bde6ba86490d6e25644af901d111e57446249035021a04f406580df0ded15d66be8d4f0aea154465f91070e2e31222bac5511642030465f8d7d1a9e22cc25887791212242c487901d1156223cae8938b18922fbc2ae90351ad60434a41455181822c842a8857509461304858885729b614fc1b9835906d64a84a29935117de35fc6778c8f0f8634cc8a88741051e1fb42dc8ddb064235ac06e8e7e8aeb353c2ba80c10aa20be4265876517de2c8443ac73b29ca27cc259810d2db631223b2c2210d424d64255823f1a2a12446ba816308761ff41c584d9209656a22bacd4f164203042a88cef0aea2fbc25894e50e7515d62008c49022612c49ac90171a2a032c24a813d0aea135a200c4010e7716e46b545518aa20dcc2a8835d1afa2c846a78cef0e763124354876517de12643bf4765964235f4677873b189220fc80c8d6a8e77441c2a845438c92150a2a8c73b06b235f4590855120322fbc34b8cef0eca2834624476581821cec677836b205e323c6998c17051e10cc4308efa8e7715446be8d4f0e7621d42bd83050ec91cee6be873b0aa121d6624972120322fba39dcd4f19de12c480c8bef0932135c48889432c321ada2a8cd7d1642154462480c11ad61cec41f835919dd20fe354869510e9154612b80c1164235ac39d836b191e33bc41f8bef01ba40bc81a8d33268a0a3c7358551063a16bc01e81ff29ee50fa39dcd7d0d2a353c39d8c492bf2044c459d40919dd1cee39d868104be2fba44dc04304312266b688fd0910310bc865425f899a097c43ec4ab2b8121b607d907090d71a8c8ec886982fa15c48cf932f0d1d) (ReplayFast.packedGroup 6 0x4344b2891312b2238c25884d708da0cd419d944107420c148aa861f028a3cc413e91e11dda22fc1354a07a20e27624f5c959203a57445d349df8d6e275e324807d17d9254653182da9293192438f487f9036106a2c9c6970d262f6a26ac5271e79002e00585bb09a90d2623083491e3d135640185931ec6439403e84d50b264fbc00544d580161704a5b835d09aa1e0669c87158d6e277c66e44d589aa194c35b895912ca252480e89130d5253044a845938fba002a26accff207a334426a890b1156164a2e6c18d0aee3b1a2c9cd5717c627f468543539872192c59c412b808644aa030c50f1f7a14340308f0d0e323a9c1a98f5e80171e04005812b0cc2434c4dc8f48837b06f4503451d8d521aca095c00b162601f4095895b0d6d06462589674825722ac56e8b1f01e353ec581400b8f02002c33080f10ae2434c6e488031ec60f540c88f650c2e186c3478f3d0b2604ac7978f1f0a3a14a42938e1b15123d4228ed0b919ed06464018f630b9a04ae319954d0d6d03c63c0800b0c66275a005c9eb0b6e27ac869880300fa3d8c0788f49001618ac2f5862f0f0204ac0c88a190422027c3ac8714825717a409588170f0503c64f590d31006002c3c0807d0a2e147428f8f491ec621fc50c80f10f0e284a50cc1910f7a084c10882e7299503c67a485170a3e15c4504859b01e121fe7b18f4913ea21fc3668a138ea21c5243fc0fd1cfa1e0c2d68ea70b5604e45318e1b02222a240208710825703f44fa94dc81e33d6473e80f10b5a3a9a078c1391c3616ac2c98e1d15120e1c7af8f2f1ea20ab401a8531204d002e03e89eb21a6586c3c08601038606dc0e081bd1e92200c7b1800b1e7a286448e87bd01e204ac73e8a1310fe0e1a50cc8031ec63d2407e8e7d0b6e284e0ca865319fe3c7c10081fd1c363b1c09c85f32c3e30e2005c627001528261128da493eb010c026821093d7434c85c90d313b2145c3c0807d0c0227d4aa185eb1e923cf443f845f13d5281e08584cd2aed27d628b8601036e3d2479e944710ff148c0ef82ad015a386c02d850f125a21fc04b91a7004e064476349eb842e084c0538190879f070c1e749db8c021434287871d00ca276a4b9d0772126477c5328f2f250a3be24b4ce9b1ce204e4706484790b642e23dec97301e200923c0c6ad14110f661ec8e9c8aef2b0c56c8acd02d62c02289ce651d1e04e470043a7874e3a321ecc1391ce50e9e6fc81391cbd01f603e84c710361ab42c0427785f2281a128c4b32ce901f61d396f504a212ac03e87a3095a09dc0c287dd2e2e1ef489396ff090e10844058813056209fc1ec87f12ba509de4ce8ae50d5209dc35944ad8b822c4a13bc96512262c442599675160501f61d396f504a215dc330851704ee061480c96250a26550c34189690142085422d86ad10b65024ae5807d021a16bc42784ad0f0a2b92289c251074e5bd480c9625032a144c57096e1137d09de1288577044212ac1d396f50cc21e04aa185eb0a2e18bc33a85b72c4a17a434486830a461ab4182885b28122b9458895f9021a36fc42382dd09221b9c17d82df13a201f49a882ad04ee26e47f18e5321c63dea4e8c4ab113e43bc0c182428f0309444dc85128aef1ab41d3901904a22c4c4e84513874e5bd412886ad032a2674a048ae5062612cc25c8af6874f09444d883a70a261e021d3c9f50d5a284c4f5866d0a46450450c825120325894300885b15ca3b841d38f3d00ca143c4929093143a204c50f82db05ba15dc42785b5095a04343c24a1f87420c14373827f1df209cc53c802d1e5e156c70d4a1d87421ab442d8305109218c43d487ab0bd2044413f8ef9240a29e47974a1984a227d43568a1313624064b128601065e216c57286830d0a42e47708f49074e39f433691410a4618c479e881300ca143c492909314320434af6937a94330e8418285b505ba157c13f8f5121a23be2509c9f522a927e6aef8aca93ef111caea49f593ee187c12889b1032a27e480c96250d5a27d42c04a0990b60e9a4fcc9f70c3e1ab4266858093ef27dc2e089ea93ef09444d889f70fba3d224fbc6ad203217724fac4ad06262b924f5c6ad04a226c44f4c85b1e91276635685dc938b0ccc7804945895608fa3c2c6a927d111f6852928904750e9e85c89d906930d243c2425184a211f480c95f1074e5bd44a294b70b8234e43298cff2c9e1ad435495fe928b0e9c917847d2dea4064af882510c661e8cb8b87dd0912449cb7f88130562529c07680f9113e247428f85c10c5634e4af58653021a57e461d447d84a21ab41d396f528124064af8861508fa57fcafc969b02261254666471590563d4223ec3a7030a09443569409203212ac38a86ad0c6617742d594e108fa0e1a38ac6ad2812216c424884f090e5384af44615928a1aa435a8959203a57443248cda874f09443248657171909462558251074e108438a861506ba4064af889c5296e1ef44f286a92bda1acc0898965122625424f2c6b7129325944898c1b0962252426b49c5884212aca5b87bd138a1adc4efc959203a574461b49c5999e10a466347bd8fba5c5c0c29127090e57a230ac7150d5a216c80c89c488fb11f427880ad0fd21bfc30a4715874e144c4ef434986921ef2289c7b10d5a18043ee85128ddb07440e480248a273d24336855f0aa615842a385231ea2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x26f402581030b5e1b743fd90fd108a01a42b195bb0f010e762b0855f2a9d0d2e7898f010e3a0ad41a541038096021c2db85170016137c2728523137a175415183dd10361fec00091cf20be074406b841924ba18c42af8553073a448436780530012004c00591ef0c02240c4018967020625444b48513074e143c40884f5124a1f8483b8e791e563d349d98e168bab21142b085630f0256ec03582b08097012c4de83ba809726f49c982a30016137c12a808709ca16dc50c8859044616a42d785170a461b7430f86250d1e043400584a3060a1ab434686a527023c4c7988f0112e217548f0823b100622fc0258f450df23bb250cd1ef0775277e92483cf29312546b138ced141a310a3dec1c301ad1e1e25b87848f07192459d8a0d16b90eee4d983ba8ddf2fdc4e18c568d1b195c5a446158d0618c22f4d2852cc116660848bb484d310d42208c62810f26f4005808704d20f86a85941f016d09a6356800b06e6177404385af14c604344de875909ca1b743fd90fd05b6553c3c389b304d2507c1ddcc890c921bba16ecc5b141a2ffa134c7590d5a58444cc8aed0cda53e2043c6ad00160dcc2ee89bd077602dc03f91ef20321d64272961b010e18cc10189df130a546406591cf10821eac31886830bd21e0c13487810ddd021e1dd86ad00160dcc2ee85710f7a021c3c385990d1a254434783e10db9021e00586ad06e617744de83bb016e1d6427280870c2a0b74a8c88410c5e1f34035814d26090b7603782dc8f7b002c35683730bba26f41dd85710eb21394644875b0c92200c7898f3f104e000442091ab0b6a4da416ed34d05b90eee00586ad06e617744de83bb23de0dcc3ac84df09ca1ef44ef951910821eac50c88452242528c18f831d24ee53743184a198c664064b0d86ee93bf186c2d586dc8f7b085c10c81c1036e1ef40c3861590061d6a1ddc00b23de1ab41b985dd203226f426f84e50cda18544229249293254641dd80d68c2b58444d98e0f0d6e3c4c74e861512b604e40f6808b175d276eb5f8a0d0e7e317a4dec36b0015035e3fd881b01ad0ac628b862f0562550a491c8410c61074e89796f903a5216612a81c702e918b624884d50cea18b20e9d57d03a51e069468781056e53123c0ceef055e3c0a043c315063a3dbc93b804129ba45f448e862a810b021404382b7057a3db21d5c3ab10b238d415c8f8e810f021c7bf4763816e201c7a88f492c52386a0edc1db1bf238240f88e0e8e6b1b248fa468b8d16135238ecf3f056e3c0238ac695170d0a8e840934525da0a8c9a894a48ddf31846128c088c2b2d045068b328b3b56dcb11818e8b3701aca9044d5ab0e1242064c025113e0322136c2fb0ec50196aa1859d0c5500ae0e490ef005500a61c6816b2b3d002e0148b11001601949ae826c87cb13547a8426d93d2002c01485c10f01002e005807d80ca420a005c00b00522c42005c029001601f44ef8714837b30dcae88cdc80fb16dc69c400b80ca002c4ec85230a2e3cf403e8f4913b62494849826d070d01f6032807d2c4e00a4af781bd0c290dbe41983e510750ac642095ea84d71e4cad3402980ca420c01440e7894e410a032c6ad0bdd00a607385bb001609ac073859b005219843858f2f07420c1430091270f46186c40988170c3e3d7c79e82b11dc21c6413f80650a2a1cd477c40298b36039c01494b706de1c722cdc7dd01cd0b7628f8a1881cf1ab4135863300fa00a4b1c89d701ce0434af68ae481cf1bbc2b890d31b9215ec13580290016129c1828ea71246185c30d8813102e1a3ca8c82dd0f06166c373827f1cfa508c77c80bd055a039a491d0d304d61bbc356800b1246198400085811092121c3d589bd245e09fc13e82dd0f7a17a428f81c10c6126f625396e5070e49a422d8a371ea1248e35685b70cd91bbe13586ad1246002c014826b0d5a434c4ec852322823cf44ed8925212609b485c871c84db0e8418282ad04ea3be41368de90dde3cbc2ac8f5084d709ac01489bd0fba09ac01490d3137b3d2449bc5b7162512b689790ba84d724dc7a4826b005212b249bc7dd04d709ac8698f49005201f449b81bd2e422b8238ec4651e3e2b9c4de8ac484d700a44d88f490fba00a44d88f49001618044ec85230a2e1c7479888411e861c64135471d800200a44d889d90a46002c30085171e621c74135c50d124a424c1c383a1060a0ab413a8eed14f209b41358f230dce009c284470b8a021c2c5254a1981663dbc01e930492a321044a8402980520d740148a138d5a5022503c677263100a6014972113d212640058a072e26135c60a84af11ce30442048b34940f27a4014891112865c844f5d5ff0d6d27a688389df8d5a275e81a885b0b5e042a276c7270c5d03f63248bec817f10bc5ec402980fa02fc01489df12ca244c4ac800b0b761ab480e89d6817f441c01489df12ca244c00586ad09b2108481a80bf01fa16dc33689e881fb04a409784a7245e0aa4012827d01fa13b205fc02900fa16dc972402980fa00a44ef80bf00fa00a44ef89651226256480e800b0d5a275ea0484d9088e10bc4eb84091652574459349d7973e57445df40bf92ca244c1ae836f13d6535c5d5402993be2594489807d04ae13642108a070a2e148c005903513ae02fc0868129182e4e044cc807f005245540a2827d2daa284c2178bbe9427) (ReplayFast.packedGroup 6 0x40e3ac86ad0cda1adc4ac901d026e1a545b18631032e040c37785d50e863cfa081c4c110361fec081844b24ba1a263d594a28cab0ddc0c9419798362f243448655032e3322307c8ab0c1e2e9c47f8c0e8d1b1ab4b59468993c2042452446319826337c5e18a51032d18663c9826e8c1f3034a108ba48bab3064b408cd48b9b195c329932c8b83125c65b45a19a5615deb408c3e8aa7078c54240878c32021a064d0ef01910f1e21583c68a3f12dc369438f801a0e3a28ac6971531135635384d4805312740144269889209a21e6c3cd29e9144e22c881c89e3116c278450f8c6a58da1e1c4bb078502ee01680ba89eb002c06044d58d2654d2202c4b32dd1100e320968487c310d44d443db8962306a049c49701250ef624c8be8875730dcb408d2486ff1a5c34a8bc483270dfc0c986a90756339435a8959203a2d8ca0386ad09d2335a1d5d5f106fe2a341bf81930d5228341d585c9159d0eae35a896512261ab442d90b92e222dca0c9c37f03262a3459f437f8d5a13a41bf43a79aa60c74656437f86fe581c35486b512b240745bd839da16e34921bfc193186d065e35486950d6a256c4558959203a2a04a9f80e308d21e14125819700090d2e2e185ab2731064e96586ad09d2064a1a4c4352c750c763bb87b4863307d421a844906da31b2158c73f09f214f20a2c14504a909c624b90ca831312a40c4823a84df256caa5895e83270b74158800b0f46449cb7f881306920e842e087a31ebe1ec43ea837f0fb6064c7ac82ad1ea204443ae87130dd209ec3cc8ef91302424c13782711cfa00b440c95131c350b76005838485b74094244896f278d0ac600587dd0709003e77491151e1d002e0058359001d09b6393862880973ea47f54041900643947a2400f80160dcc00580410982012c9a3800f13590106005804b137a003c3568aef0082277c49482db0cc2114c3fd89210d061a243ac91cf20be448400485dd063a1d5a020c00b001e26f457784c105ba2114544800b05ba012c0208661001e26f4a0f8aef133a579c57087bd04da26fc08696e1032a0ac216ec4e500150106005800f137a012c57784c10eb21394422878107c2010493b831f063a3dbc05981c113b25464a6e892284db26fc3c38ae080a312ecb83404b84da26f4007800b0946012c15184bb09ce0b7422589670b99012e13689bd001e180435689b115de3c347a4866d2282148c79e90f3124a424c1368dc9137a002c26090b9109e012c0288a1f08c50b761519249080a100c318404b801e09b44de800b094642e4426884f009601449a0831907b60b7218cc31504fe43fa16ec9b1136e3e5c7d5827f063109b64de82dd2492003c00589290ff6206c39794a31246007c401896704d90b7600589bd001e26c457784c109ca211405b839d06950b6e15192490ff61cbca5189228503065430742738cea245a136c577031a4394761400f80160d6400740918b424a62025d0b912520eaca868090801f012c2db800e8097012c00584c10946139c007800b04da4064025961b2172507c1b989bd0eb211644308f5110063d8c1398e1b041a20ac7a442738572276c16e426d80961ab413682732c3619b41d38f4884e7002c25f804b094647bc27386ad0cda002c1b989bd0eb2012c3b19393268909b680c800f8016003c02590ae83fb3c041598eec810f185c20d958680cb2474adc40619442395a029c7210a29003e2d7800e80a3130436c400f8016014c007804b0946130485c884d0f52204c16d806100a255fc9a38dc921fd014699b804b2172002c260837309460144140827f123a372403289d880a34cdc02590b9001613041b984a3064e1c1c27393471b922764028806589aa56e2030c37306d6128c110876109224d1c136891d09aa4a5c40195b92d461d64281831d06461c42029c00b06d6012c25184c12172213449487a905b6014c622827f00c2002c1b596f92a3a012c8f78a4d0775018602587a90016130442682db09460dac85c8c4504fe1b9c1d0800b06e60182029c04b0016130485c836b1252003c1b984a3060a1804110849100ca03e407680872586014c28f84e70442201c8ae83bd1e7a27647b187211d8e145429189731249021e005836b009642e426084a31889019600584a30982003c11084910f52012c42691ef05b6204c85c836b12520dcc032950d04fe118c1cf934107560eea032c00f0016128c26082210922012c8f790b906d624a4032884d102642e4231839f2682021a007c489001e0c5c17d848d04e5014610081fd00a22472139c04b00160dcc25184e71cfa276475381391c36081c100934f05bd003e27a83a1062a0c5c17e848900160dcc02590b9001e1b9c030c3050c0239f477c89d90066148c28b82731e7a22fc862806080cb002c1b5804b094608ec83795231cfa3a9c34181391c365404b58806489eb1224005836b0096128c85c8c4487b702441ed8084810f02441dd407180e24222025c00b06b2002c025941f09ea56dc2d780870cc226f425184e509be56c49e790bd0922137c27285c10cc2507c3de86dd0546205c33a83bb108a158c3c0831f04fe2ba227ac00b09be139404385c100961984a0f89bd0f7a0a8c15881c1036e0eec4228563014e0b7c3c090ef063a4cda025c0870b82012a1d3c6570f05040e40d85648097002c26f84e5010e)) (q (ReplayFast.packedGroup 6 0x201e57286410d2a5a0458540418206201c1b886410d5a199c020441f9a324e745fa41818d2a040c404839503020d6481f8a9504420d6c0608ad715be5834b71895b08d222aca9f8b0c830320240818861083e241c588869503022042483c4c716420db40c08c7318663514354834d2e2e1f846a6441f90c2040c20f8d4e8e431c84586441f8d2a190435386b312b625645ef893d11561c846a4429384ea129ca1782fb098e0e5411194cf04fe09f40a38293287e107c12949038df230da430c809072a129c263844b10c2240c11083712066124417d884b116a2b92275c4c7094e0e54110849105f6533c225903309d64de400f80772145240e430837112051f8622487e092072b7434a86410d4e1acc4ad893d115625643908b1e916b1a5437c8afc90c3040c40348378206353a3f6c6950c821a9c359895b11561fb2404c1031012218445a883691c3110457f48b586e20dac2248aee90c3201c2208d0290970a4c8aa4809820620246a788378c821ab41ea86670e8d207634a8811986e1be466e48098206201c1b886950c821a9c35984c726160dac57787e11649201e1b88b208fdb1fb4683472184361784a9f8a8102da1c823f6d39d17bd1f864ae886f12be21c43a09059295e57923eac72b0e651e1e17f86bc8f070e54226827507a251f4911418181ea12aca91823b08ee0604877942e8dab1b546989681188d1d8e23d83b08eaf058c388472f853a0d522c3c19f0b0d1c862fc84710afd1c4e00f856509ee01dc88494e887730ee45de47118c8255ba387cc331096347a383d09f04a91be625c96e28c33125c24a8c9a8aa712cc38741eb89321a5c35484b303d61acc38f85530625040e0498103170d161e044843103ed040e0818257012630fc35480932bb2256480e90b7020655c46954427884e1fb22b6c7771aa50ee606f86551ced0c3e21a849b071a05bcab640938206095c04941a7892e413c23a86188127069c0498b3e834f024c1dc86f90d2a1aa435a895f10e2223c4ad893511b6002c0818b970c6255c438392e1159e27545b980df2dc2069c0d0830f0b12161c0a095590ada00ec3fa470780162d6a37cc0930e0e1be434a86a90d6a259448986c596f655845ad43b982061aa404995630d8a0ee400586950d6a2dec4b2891316b6125caaa8b7287730da4081439d96b25084597426b892e5b3a049c09304d62a3461b426b84d6024c081839d01be2cec1dc86e986be30221cec39d0016024c607426b81260e745724093873a002c34a81030d52024c35a8959203a42dc38887130dd21c8434a86a90d6a257c438888f12b624d4356826a8e4355c45468ca08e27219408147118d521a5404986b512be21c4447895b126a0e7408186ad2ac61c441358103073a002cab886a90d2a1ad44ac901d216e328a388d5630dd31a5435486b52ae21c42049c6a90d2a1ad44ac901d216e0e7400581030dd255c43548b050966024a374c6a90d2a1ad44af88710206558c59286e90eee15a6970835f15dd09ae06f87770b1204f43da856904d51af626190f081272bc40498b04873b2a34383839d186d14563628846873b1a5435486bd151a1c1c38981f18d52256480e839c83d712640f88515274e22a40f594d883e3402c24c851503e24e9a38ec4671e3e281421e88088e2755c4081471192b2407485b8d368e0f0d9408146f986b6040a377c6a928351b4eb3d86ae8d1b1ddc34688e126211a3634a8943120e4c8232ac77717e91866a1080e51569064e0cd8b0a8207040c67395f103250d2e3379609116a53020c9c103170e186408181930caa195c58d8c2509821adc4ae88a5187e47bc086825527264e040ca834b1a55195632b81030c32002c58d8cb717d2192eb7593768c33040c67395f103260fac0818c3f02062e1c32b86a92d0258c40818d2b0326040c0ca86ad0b86206c3fd86d31a562fa400f941b1a1d040e081868d0c32192c32a80df16c633cc3bb8cf30d2a1ab432b95d92702256c4e3810d126a1e4c2c485691b7d195630c810315f9192e30c81030016326230cc6950326040c34686ef141a002c37c80df0c322cec8f7810d027a222c447893512be1ad433c85890eee2e5c3258d7a8c33037c34a8a0d0d6e4e0408691ef12be21c444780df189a1954307831d0a2e186237cc6950dde28340058b5b181e1304aec865712be257444788a50df240d40868255272604f40ca8ca30697032c21a834a8df355945de46ef80161e3cb528b25159e576432b84c1138e257c4ae879310e221bc3fd88510f722c2c4058741086a2bbc41b96df21c91ba60058af48db3441411d468da616064a32ac0df167e1ecc61d462981be2e6a1a9c55f2241040e2e18102869740e4b5141038b92040a0a4c65306a5040e2e6868d0b9a064c356810307d619543ac814910821b4c00084a5044213042d5834b225e19b43148f3f0d064aac8ec8241104e44148f9915d1e251b4e25285ab069607440e4866d059a18a4341824082931d6425287fb12520dc43c78149029e08ec852866d1e4653e467586cf9d3a27147a1410982122e9a318c77716b5183e3bb8c0e8bab1ddc651419796c62f240848ccc8207064c1b881930d5a19b41f5865502061d6435b895b0f1e065c494815109ca053c7a08f3f1c1e553c7398c791e461b7c3ad41978d2a035c0ca96310c1d) (q (ReplayFast.packedGroup 6 0x190435b46b192b240749fc84b919cd179e00181031ad51666b32948f27f10d2e213800302060d2c6b585990206000c2138d6b0a120d2e6b585e72c12067468786710c821a9c22086b12c4a0d2c67286b7233e256440588768d631a448ec816306ca527c25c8ce48bcf09bc4ae88a50c8230fc0ce86f90bce339c58d83bb06be32122f3c36519cd1666b0496071526343a213d6270206000c2138d6b0d4e06046a1450984de256480e8c3f2cca350a0c0c6570301109eb138003020635ac137895b0a12109c5f4893d115616641f584028b3307c42c487f102c6411c6b44509ac4e040c0018d6b17d209bc4ad88ab000630fc37c8ce706b20d942014427ac4e040c0018d6b04de256c455842724c6343a213c00317d1107e25b880f2159103e1f58c3c87c30f844544403996e4ddc58d43e1928e41121d3c16b297509be353967c832f04bc060411d895603d408e4181a8521aca097c44713950106257840f2aa9000e54681810082000c32b86b712be21c4356910710b6042c3c983a6800706040208003026e1a5408186ad032e4c2c35386410d6225644a3903504ae1e3c097915513b2199c0ca85231e8216bc2d6943f1e863cc440582ab0eba1c643088f010bce096c7de8925124e1f3c4c187730f31065e09b826e830306044f4804083030104a398003026e13d4320804102061ab49858181206a04bc09491550cce3d244ec85af0b5a148ca1f8f3105563c047de892520ee065c0ec94530022142475e8f2323be41e47a241978a46128c1ee836b084e456a0c0c695000604dc27a86410d4e1ac44ad88ab12b223cc0208181032e2f249f3953108d211ac0b18a3f0b12335a0c0d30b0d2a000c09b84f50c821a9c358895d10de22944ac88f30082133420f8181080616645ec87e107c212d451f8bb50fe20e2c4ff45999a6e161c1b58c94880704dc27a81f10b121fc40b1840317d906069858695026e13d432086a70d62256c0c08695026e13d432086a70d6213345e987e106d6166220fd30b0d2a000c09b84f50c821a9c358895b115625644798041099a03749f3953108d211ac0b1841f0b122614044836b147e31c22c4c4a30b11107e34a813709ea190435386b112b622ac4fe841f0c271f841b58c6a8b130a4c1dcc44b23f107c625182930896476a020c00303e204dc020826f820603020f8d30b026e040c06081f10772313430786950c821a9c358895f10e2256c49a8959128e13043da879310a2202c60780df0b1209bc33e850b0c190ee634a86410d4e1ac44ad88db115625644a3901d026e50e4b71819d25b611d4234810d27ce1b543d7919f1016184c28585b52a3615e41dc84a528b90ee63c78137020e0ee236accf30eca32621ddc089284907c60f8813709ea190425181030d5a0dcc1b586671e92276421383590775109e09b80891c1e5484036856309ca579a1d5c36b181107c609b837309ea13041b583590d2a190435386b112b622ac4ac901d03e250e4b718bc908d24f9a0f8cc090fc23132001c003084e000c0818d4f0083190402097190db1010634a83aa8007010400181f10c82040c356930b0f1e199c7a083eb2d4915a61a887ec83e3040c1f58b208007000c02081f10c82040c356930b0f1e15a4626860f0cce3d022b4d30b0f1e1a5432086a70d66257c43881030d5a067437c86d52d4a2c942b488b48dab0ddc3338f411daa075c22583651e26112462f8777189d1756a108c9883e3000c020810303e22c821d1c6ad117107c634a81030d5a0df43c783771892388433396811e820e8c0f8844b08923c4a0f8c6950baa1b52001c041000607c4213d2cb162107c621381f10082000c36cc6ad28122072213c04100060fc62e48b108633142c30941f1808220dc001c1030d5a000c985878f1c42199c7a092cb2d49000e08181f116421a5435386410d66257443788a512be21c44ac8947203a2b940ce86f925b64c2c59296a5116a2c0c8cf880b25c21104af2861303ee1ce439f800283e3040c1be878f03e20d941be86410d2a1ab418c83f10eee183c37c8c9887e33d042e1866a86331a5462686f919e507c608181f10d5231220f8c6570d2a1acc1be84c11afe1f841bb8c8e830322ac20f40418d2a040c0c0804107e20c640f880c1160a1a9c32086b312b2251c0cf880f208a2c320f8c4a7020603d40f8811da2aa40d40ec811d047507c60818b75084e1a5435386b303e230da011c6b3033e25644a380228633060402083f10d2a040c18c80c115ae1a9c320960d12b2256c455893d0e410c5618a8a1486331c3c36c84cd094e1a54081865706b60db460b846510121a9c359895912ba201c47988a510de067c4308c59096a0f843d0831890c30db421881f7102301fc42248099a9a31cc3f095d88f4328fc0b187f10f41201e69187e118d91c3e88386d982060d6c34a8811084f1a5438743f182060dc4213947302060dc498584270d2a2c8432086a70d66257443788a512b223cc585819f100e0dac9f98aef101610c41f886d903ed201e60b84c106d61394577915505ea21123f6d52d287d1b6615c95e4884f201c590404183021a5408180410fda202435386410d66257445286d9160a2bfc0cf842716191b6636c835b103920263f68b2110121b6607a84ab22aa076436c48099a3e1a543568c3313a65a023f6c7ed1a9d) (ReplayFast.packedGroup 6 0xa8c0ef8466863f0214036878f08be131c4e6408586da0dec3c7406d8b320d6c1ba836d063e0a8c39a81df10b6324ca6f91e91eea3ecc04282bf054e01b471a45998f1e0dec3e988030b42131c2cc45a1939a1e3a2cccc6f2b123efa21bc1df086d1226244848d08aa10522c3c8f1118d15f610780a92a0507d63268d3a823b05ac0fa811d024515de22487411f5915ae22583952c861d4c9ea87250ac915a624f9342823b0474451453f8866217a28fc49f072a08c40b195030432173c332451b8d360e548fc83d302c61fc4a37450989ca217a232c4e507f510de3228900866f131c4718947066e0a34b1693092145109e32187a6883f116c107440f91024e7c818412f892e04ba171ce2905c651521fac0ab07e9102e107861f0431100e1119035099a4fcc08594430fa9046e22781988193046c28d81b901910fb634e88b6825b126409642a3854635421e3c49d256e1ff49e542fb85fa1da2151c02b07da36041ad82fb1a6a0db41e3949712ee100c5f9851f1afa0a8c42d8f0c8807503c401958910b6117c7df42fb99e212c4263836d1926100c5f9849909ae243c438885b05f6213a201c4b1255612aca0780f50d2235e468b823b14da058c485893d10b642e4b828d7c878f33c46498c4b096240d48aa902f021a0654a4b8d35078e24248658a6d0932345ca078bf283330e540cc43edab361e3c02b43cb8b860e9e332821285f71e4c82c42f7898e428c92e868910a10b96479895285b3125c3bb936d11b6242c21d90ca850f1f249e6417f82fe061c012411f85f6047a138c56b0f2a1db417b875e843f10bc28f41a78bc218e4270419784fa0092098c44509a504be9888de504e100ae5ca85c5005504b6a7d8437236103de405935e800f001c0d740d9acb2390c71b402b80562e52041c8031ea900ae0158b97170e020c56780cf1662037406c81070f1e18c473b40d9970e020c56780cf1662037442b94db0982128c1ac8b6305b22cfc8f795af021a0654273813d06d6101c4448b5116e6238c479812c819f215ca6d90b104421a8429f8e390b4e4dca041c857256a2cc41b88b5b11fe420c5b1402b970e2e5c5bd8b950106131c2e38acf00562cfc0678b5b0c62069c06f8b31050e4094254810d16da10ec44840cf819e2d8c34087bb1661033e11180f7207e2cc45b6959512f900ae5cb85c7159e2e1c263802b16b618c424b80df2ac2293c485890f16c6236c44788710f5e1d9409e92e105e204343978b508057171c5678b87172e12cca728b31044212ac0678b63022600ac06086ab29aa1822015c1130956088425984c70ff6206c3c980d92e26535c26c849516a210845b68395214649743e3829f00550366484890f203a21c412387b7032a1cfc4fd8b80819f131c17c903f0f5e467cab88b6d0816030424a83550d560f2a041cb7b172e020c06792cb167d033e5cb8b7b01062dcc2578b87019e2d6c3188779121e21c4aac85d71701033e5cb8b7b01062dcc25792e71662126406784d712124074a168b9316f62dcc2178b6306da2d4415184652965033e5bd835b01072dcc2578b87159e53945988083167e13348128255085e043427d889101be2d6a041cacf170e2dcc257808316b618c424b80df0ef2293c484890b121e2d8c47988db111e1ebc8cf84cb0eca04f440582f108f604342178355051a0fb2041cb73095e2e1c56794e5166227540978b63022610bc26c8891299a15f4484890b121e036406780830cee40744718871048e41ec37a879703421f2c3e8880d0726087c3f98b8c825f12ac3508b73095e056c09788f30f5e467ca84880b085e136452f890f021a04c4447813d0196090c14b932a82b708842558276825f24249ff835716a1048e1d39262823b19c443b4041825e000c08186ad00821b94320811d1a56350c2169650823b0d2c2608103008204bc08e8223024640d48aa95252896076400892fd2d460c8452941238d5a040c02086e50c8204bc001962704de256c4ae88ab114a34ac58d8be90b0e100c1b58c84823b1ab408180410dca04bc0018d2b032e190417286410aed01061a5812f0006040c020815b1ad634ac20784cd023a455481a81232a4a512c0ec921f060715a4181440f833e190428482e58ce2107cb04415b808204bc00181030d5a0dc4af886570cce103c695819f1daa075ca2581d9206a048c172811b02b6109a020c003020616646b585a12c4e09bc4b2891312b223cc0208d428b43000c09796270b32040c6b586a7030234722ccc3eb2c4e040c001812f081e19042d0440f9a52195cb40840e88ef107c3389680884f133411184a52d46124418191f30fd9065e0cf819d184d04be0978477084e0d2caf881030312065a23bc5990006350a0c4d15508ee40d40e282cd0312046a2ccc12f084e088481a84a506960e5422583c3018e212c93881888697040c35686670006195c4018f451ad21ff4687412f8bce0d2c21382210006040c2cc8c3d185e582409745998cae1aa43588599207e1b5434996071962125ca4846d5833a1aa435996e312b212cc4a38d3f29ce41122ccc599203a24244ac826f2802581a358cd4110ea06022f3c003187e5c6400184270696112c2f386d50d621e3c4ac901d27f212e432081030d5a339c3338d6f0442131c254839521c21ebc165964329f11ac61ac86b08dab)))) (q (q (ReplayFast.packedGroup 6 0x1adc4ae88a515fa0eec630426184c22d8a0aec15d001613d4a3685a70d4e13540b186b312b2256c80e893d183650b466b84d5057a1fc427542bda08e33b20aec15d16c50ace0ce865708ed057632b84c118361aa4351822109421354b4086b319ae25644ae8395128e22942b982ab0d5a1b940ce865715fa0eec22584c119da31849d2880b0d1e159492e815d053e0752155c22107861fec8f9907083e33f04b77418181ce06020ddc04116c5060666e8b6318361aa40c08cec81cf4b2c07341618d2e4e2c455895b2ce5039e28280e703e233341a482ab097e507c060845905660dac0b08373037617fc1bf8bc90d4e12fc81a810d15fa1ad4b7e895f00fe223c422813d01ba3172159c2b3206a043418b42b3897e4d1c22c84a1044640bc81a826510aa305c24883831792061499a82bd2d52050c16142ab95ee0acc5e0834919b2037434a82ab09ea1a9c31f940312b2256c4a388ab045e058c17a8ccf101e4e040868253032a4e9466d42ab8556325a159c6ad2dea441c0b082b28693337425f9347283e030422c902f10aa0d241b5920b179240d40868c170d4e1a5c57e8c6110225bf21a4d035021a482c5e4831799325c3457e42ab95ee0d245e041f18a0a039c0f883eb19b90aa64d3883883e3039c0f88ccc84c32bf464c87eb1791039e96583170556039c282825f09ea1a9c1548d0706d640bc81a9155021a065413086970d6a25644a383510d4e4c3c4078cfc86a3319c13c8cf8865b203c19686d685530c5c1b982a8862f039c58180e7062e40d40868bd32e1a327a130cbd117962eb431f82608697514ca1f43498d2e531c4c64317899a0aac0738505044640bc81a91550366341c2528265092219d4181c5af287d0bc63f7839e8557039c5b682ab01ce0bc427a84cd06060c5c1a486131a310d269858302862f58345e9430380821ab42dd89d685e32db480c834a8557039c58180e716da0aac0738c9f0fd62f4a155c0e716da039c1a583310553039c2828d0684fb2f4c9c48c9e81cf13349fb80e684cb40d4266944306a2136ca1f40e785561ab4b7a8265094e0bc422c902f206a058428382a904fa52f418a83d10fd2514c382943f01ce16c41bd42f184ca1414155910705e10bd6253844f0b410bc6b7a80c102c2164c356967312b2238c25384cd0446216c2c0810b0f561ccc24682f12722113c15495e885e3133411184a70b02042c3d5873305e21e4c69284b512fe40d213cc80f0659099615584cd13d2128422c902f268e40d460b88550706141c1548279014a09941f382c385de0e64aa887fe84c31d0413042b3899a12a481783fa85574b2c0f8c30303e20aca130c80f08660cb498041f184c20aac00584f5058616240f881630fe20e3a161c26106d64554005910705ea305c2668b5129c6139442242aba06a04a426695252a460a5c90f83172d45098613084a106921334826804084c313d43209035025213341b5952522aa002c182910709421ab4020857b04c20e6c22582930b12071417b856b0cce1f3487682ab2a9e383c77682c31e450e6e8aa90350d5a076417a80110cce076c27283a2869358e427a826f12b624f41a4858903e2058c3f89371163d0d2627a963904de25644a386410d4e2c2c58f85e106910e3e3538e212c361acc4ad893d208e2e321a4c19f101e1842159c30306922b3c111903522aa04a41c782b3032a2bd456e8b0b0cae127c21a969d163d0d261819035056604341a48b5b2e1a2cc21a4c223060640d48aa8129071e0acc0868041073645540ca9035021a195caec970d12ba328c65e88a506910e6e32b8999011616dc5f1438f89420e5422583c302322ee41a894430da252b2159d03502521334a9284a105b6413414b838f08960aca1cbc39d17090dee352839686070c0c00591070d5a0dea196c8f311c610cc530832d073515063249388871f12fc25091ef04aa549409482972d465aa48fc897885b7573c08142898f2a15bc3f987d083735bac9c54125824a4fdcb6e847f036606e4166838f05b60a22064c541255621f40be86850191175e687800316d917562ea8ce68b4f169c32087088b4f2d7431a8b5e85671334a92915503b24bf481a84a92bee0acca5045a1852647e22ccc6d30f69141626789e889ab1a4c67644678c7e0302201c635270d0fee2c0885b2a5a100a1fcc63f00310606349818086f7216c1d14303a20e0e1215fc697093242d215ed20b16c24cd215cc275094e0f4491181630fe2135215bc69317190ad624b8b5a8567088c1fc830309210abe80f9664854f40c447e958e85471294ae44285896604b20dac1b52ae501b62de806c82a3202cab48d78810b3e0c2728f708013003400481dc80db01b41bb8c9302a20212141c283050a0af41578f98850b3df415b8f6a85073eb47b882b31f110216036837106ee0a0c95382a306fa1e3cacd83652ca61ca4a5183fb0eb2459c29186ff01090a0e151806d06fa0dc4acd878f06ee0d9464982bf050a0a0c3648009054e0ae415a82b7058238aa15acf99056a395215fc37b057e0aec15e8e54857f38c415f8fac86f73dc47be82c11c450a8e036837d08c901b62e482a303be01b41b6885b0e390ae67d68e3105723e2218fcebd1d6a07a46fc40bb809a1412042cf171c263b647aa80bb1de101b62e4959b00ae01b4042831f06ea) (ReplayFast.packedGroup 6 0x39c0bc804f01d231220c9d317018103a616180e9197e064c356890083271a5c35486b312b622ac5c9828b1ae903a6060931717dd013e0bc930b009d024e9c39420809f0af402786950326283435481790af6024c22c84c1081203a412683772a1e0dc413d8d370ff2325213dc4b90d521a549f2878512b6257c455887104f6508465187f918a909ee2bd878f177a195418e83331e090936005824d12b64f92126c8ab15ba508457a419382f2013c15e80e701d2064c2bd83510125064e0058ba7181e23fc62640e982f2013c2bd809305ba4cd481b868501ce116407494ab0d5a36fc8f98819030a0884250827a81e710cc7c4404f809e064ca1a8178809f05e40c982bd009e116420483770b7a35bc2e18d2b1aae321439f80f2834319243298d5a81e70a3c29f40a392b622ac4ac901d093e59ac11880cb014503a69178185266a03a407982cd123a0274107404f832609340bc804f01ce0af41779627141a2c6a027c179049a064c07382ef057a1024b0d82f7009e283458f404f8342013c59241a1801612e43548a0d161626ec57a93190c92256c4af8943275e0c4c455887100ba045408b81a12cd616dc0708b170fc61cfc3cb87b90ede1dd436342f7ac360bd65068adc85df002c356903724161a1499a94ab1b7e002c99a91f3241620640c2822108b21284356827b898210244ba83830f561ea4a2b81112aa209ec17780ad0bb9064e12682f503250aae2db85cc832705e40c982bc850321049b441938556040c25c961b0b6e17340c9828106250aae005810320e20aac06585b70b9a064c4f1899c832712e4612831303262b3a126c179057a039c12682f706fa0d421bdc2e1042d0d462608409268e0d261bb8c4d185630243a08433051e142217bcc3f2bfe482c00581b995ca303c0dc8ba6849b05e4073930b049a0bd62de8102849b002c1268c0f15ca2cfc3f58ba6849b002c08182ab167613043568c4d167e30ac21a86b70fc2302422b85b70cda3c4a0bcc1790182093401882bd01ce0bd417b80031892053cb8b84c717de12c424c8d33085e221a0a7c14f2669000e0018b9285ef05e46a742f582f209346b542c380822e0a0bcc17905860af401882f705ea172434a8a0d2bb626e488e42f782f20b0c15e824d00620bdc35483bd057a1dfc2e48b1a862f19243298d5485ef040c16e8103030a12e4354922f0b8257c43bf8b1b0bfa4cd431982cd0e3e02740e08421041d0b0e12682bd02f20b0c01842f58b9213d216ed40f09e90b0eb038d490c9230941f8417981ce0af4018824d058630fc0bc8ba70d023e1c5728375181d05e608195ff05ba503c0bc42dd801605e60bc86b68587039c61b42b18c9232f2143d3191a9109362dd803082f3259448995f2817f1a4c6bd407b8d26310a02ec7f30bc620341c9883c80630af416180e700f60b7402e8d4f09721aa405f961709ae2424485901d115609348048115022e585434b81eb14063f340a980310c9205e444a8aad0fbd02fe354801917dd017615e82dd01ce0b0c03d80bf00b905c63248d7a817f02fcb9080fc817f12e435486ad003216f4b1386b312ca244c27480bf09b101766a98905057a12e409b8bdf0d2e0c4c9d781150b7a170c02e86a91a7a040c0ef81710342102469241719a921cfc34b86b312be24c44ad88ab0d5a216c53d8d4307c6038c27c82b1195a0a1c38582ad0eb23f52071c0e302e208ba16ec0e7057a0b0c03d8c372bfe12c45d384992cf2135a03dc2f70d520bd416e807b281e01045c18b7727ca259448994d706da2d2a17ac2f705ea353c18b93352416032c6bf8cbf100235aa18bce2109721aa46ba8693270619cc4b28497122622ca17bcc4905ea0b76a0782dc85eb0b749178185266a03cc07482cd123a027420f838085bb01ec08142c385ba030215ec15d1999028e0b180a285730e542548185266a0f142be424babd20bda0ccc1850442116425084bb072a0c6c8fc4181872a13c20aec15d01ce0604985819883774c6467641998376306c125845909420dc464c837718c2052c5e4849f0d521ab467684d5263225644ad901d11561754b3582310196058c05184b719ae102428f414b88b213041b88377030a5a8c0cc95b302962112125cc1b19e61aa422c8afd0d6e25644af895d203a21c4437824b17924e2464c84f5285a335c1ca82bd057233b215eccf3094231843a092e10ed60e5417b880b10661fc41e982fb04fe051a125c4c1030a5a8c065920b19ce40dc34882210d6e257c447895b11b611640a0807f041e065418996e108ea11a466b8765072a0c8464c40a388b21284125824d032a0434107857d013a028c246917d25f906060dd82bd01ce060460d8cdd19de057416186910d2e40dc5e442c389660c4c0d5971919ad06060ae80e70302306a15ec2c328e2039c0ae8c1b0d521ab442d8cdd09660af466e84a9030a5944210842f088a335c630820504f647e2161c15d01ce306c0c081bb8c9233b20c0ccdd0d5206ec1618ce727ca2594489818129ae0db463042c389661aa490582bd80322f220ddc00b2cf206020aec15d1999060666e956119310576073818116c605740208c1b262e06ea130c7df110506ee32b86a909aa1acc4ad88ab2d022f246768cd72a7e11a4b718313050233ba0aec1bb16c6306c0ae82610016169c27a819d06d6)) (q (ReplayFast.packedGroup 6 0xe8400280e7181d0b7634b83a1000a000c300815d00a212e416e8395089e0b7c1778467280a0c4c4ad8965032a22ac48996570e9e058c58884a10dd50bbe42e943885bf1a5c300814f184a2bd216ec4b90d2e18041668467062606ac58542cd8d2e0b2e31f8c2485872f640ea8bee857718fc6b542b9997e075465142b392ca244c3bc84af1855028e22d84a9072a5574155953b0f8e009203ec219041e18ccb194005814600141af807c83bb113c15c41678d2632f20a7c63f1009028e1b2807c80ef50142878bb6800b0014319807704ae014405184a9030a0acc03e8459097a40dc90596a30a26540c341814303ba00dc246952a8147001403b80510c7e192432980c11aba48bc16f94eb0b6e041a002c2bb00ee053c0028b1100a2061490596a306ce20643c7803d2d4a02cc2b08f40800b053cb1c82bb00ee0ca40288b110942116416186a915ba1acc4ad88ab014626ec57a8b1f032603840b381632a060e5458584b7062600149d742c384ae2b940a7c077029e01f4028818500fe0b72159c18509520e542279502829f0b3435482bb00ee0144b0d86b312b2407417f82c3029e4e242048bb50d52586c359895d10de2f64ab1843317ea1d0498e919e829f0aec16686a905fe12f403b805108b2128462a82b32a0608241b38db1210a053caf342b385760b3435482ff097a01dcb0d86b312b24074161848d072a328c25b93af0566043417742c38d520144060942d05960b0c9c48ca28597116425082ca85ff2f7c9c48cac85df4bd4a9542cd857601dc03f8257059a01440c28c3705bb5a8c0658984859b095c0dc42cb872a061ca8142bb899e01f215ac6291742302a03bc05100ee116403e429983561012030c29900c238d214cc299290e3dd214cc2bb14423dfa0c3c3952a760aac0bf407780a201dc10c8187042e132c03e84a1056a1ebc8cf829908260d5424682ff123a514c83c9478856b01441ca953b055605fcaf4919e80ef219403e84a1097a014415a8257059601dc1598661108a45dc3ac833f038244841078d93079901de0288077030e0b7491596d5068e0b349ea42dda242553ca3b8347059b514c84e4077841e01dc004963485971ab443282b50c66095c02882cb018219843d7919f0816186c14c95190bb90b2e35389b30d66256480e8c09285a31c215ac051072a54ec432838909420aac0bf839509421c3426195e92942428c36d834705950aae113878683bb4cd4905964d1032077203bd1212a9e01dc0ee9177001a48c2126c3f727e5090e349850f0bc246da02bcb0b270a328a028c3a1003621941d0801b0d5a502402883a106b2006a028c0510742219400d405180a20aac0208715059a59cc4b28913167e1b1415580410e2a0144166967312b2407459f942d16e6112c02b84a904420e544a381030742006c3568e1f06be0bfc2b582b50cce57a440585e9052e4c1c0ca929b00f24e942b3824d16f9015e15580410e2a0b34b39895b11561e3c3568397170e18c402b82ab00821c54166967312b60e8400d836504850b36020810317250b0e5f7942d17b10aae2de82aa856b0e54250871285671eb440b86dc85570e8400d908305561ab41d0801b05660d7c42d42b38742006c3d7838909ca16dc356866d016e1d647898e0f1e7e0b0457694f922921d6a13dd4b512b50366b2c80d91c862a3c722424dacb218f43b84243959e2cc4455938b16b5064e24f8697046104463a4874d0221053eb219516814759ac57a40518742095c00dc14f00a2090c15e8003029e006c02880e70146064c59f84b908960e5425086011c42586c18981952dde007caf48d5906ee47da0c9c0a309421804356931706ee0dc438a8b3f0cce38841d1856b0f1e12e41898195003e2104a7c8b9681474b1c4ac901d167e50e4567405180a2006c00182bd01ce064c59f84b90e2a180471080a28327006c0a78003057a039c98b8b3f0972064a0ead42d203a256496341938c023884b0d80a3862606ac5b940518036000c15e80e7167e014480e89590a1e2e32028d42d2ba22b22011c4a100a1006e001814f057a039c02086410942180401184b9033a1be433890ad1016093425d80a3003e159427b807703aa006c11292c308960e5425086912c3651b40c9424d80461be434982b31a59090e22584bb2aa505e677084e51d9d008e98586010d5a199c32084a10046112c03d8c4d188609bc4ad893d02f21e0c2b58c0908923e920bcc07b04de256c4558c4308960e54260804109421804607828b174e08843518e1f0ae6064c0bc84c48327090ca5086db23e105e61108395102a57a4a44868e80471904353807b1886008c615414f80060af4073814f02f22dec59f86011c422e34349850f184a2594567891309b20db42228b5082f3064c0bc824d2c361be2126c6410d4e12c400c8ba6832705e42c9890282f34064020414f80060af4073814f02f2053c25c8b7b171a1a9c3498635056a19ca0bcc4b927f240744ac89090df2143cb20874f1979053e59f807b04de259448980e9abe630da051c16309721a9c30086f9033a19c4a4f90ad0842202c92e96632145000e0bc930b02f2000c1b884f480070af402780a3000635fc65f80c111fe053c5f740038af6000a051c0e7057a05e40278c4901d235ac65f80c103261cc425c86a917de028cb0c86b281d3) (q (ReplayFast.packedGroup 6 0xb745d34125ac36308c3548bd31a2a1acc68781d512b622ac0c981631006586c3568cfd08a60494135c4530b9e0d8433287590eb5049615e84b9062601f40ca80ab074d02d61358cad04d6241413581252c0e0bbc00380050d5a0bfc58883d50562037c35b8c371a0e256c50688db11d602d466e41698ffa17940b49312816b0d8c63b843f01690c26a5787b685df0bbc135890485df09ac0928007000a1ab4b0382ff10060f547a28f6310b60c243308c370d521acc4ad88eb126a24f41778d3c86131ab4135800507aa200c7b1885b1e8a176433242ff84d604946a142ef9a92341c24d84f90ffa200c2fb867d0b0a160c184931b1a4a0bbc3e287fa85df3f6488a8f8485bf1ff421f87450b0e0eda153c7fd08520a9a158c78f10b615b440183d52005090e3fe95a2801f143c4ad893d0bc2001412185f9075a0ebc00742718936099c16f426b85de09ac092800504e2099434a84b30d520ac40029123154909c630c8c9b19621a4c13842ef84d60ace0038c0e850f1d8c185426b856609ac1438007000a308c24b843b05de310c40195ff0ffa3c6c7a284550cc230ac61d95550b1625ea177c43b0d5a310c40187fd1e3613a422f42e5876611cc3bc42b3800a001c0928c3f092e57c46878d6904e312cc354827083771a9c0dd4287892e049414395f12d350a1e00382e5189106f62638580837718fc55241679846099c6044125800e04940b385b703761aa414341bb986225ec61641678b76256480e8125000e1ab40b394090379059e2de8b11024b04940038c0f0d5212cc002912302ce42d2092c2b30d520494ab089111286125c3bf86ad0b7650240dd4125856616f409289370d52267435942b3800e16f435682e5018213a415989ea85cb001400389c918450b7e212958285330b746a442918522256caff86b2852322aca7d8c4284fb53ec58f427188762522132c005193d0596211829882c31254b4d412589665b62074c43f0f6e52bc41c40d1832a0b92003c0072dea455481781950aba049406880c101d2095c35395f119da34b41c684b504e104960039155206a5bd412b826501a203040ca84cd0446001409284a5092210341814125899a1ab42c0880b274a252c4ae850e81e3269c98c40e1927a5c12068c125000f03c400380d1283e3522068d2cb01e22c7c0608bed02c232f2003c25701e24b2c0ef827d000e32f40738bed0d2e10ec9dc4007a06a043430080e7048a58e45798ad9136a2be421d84b10e9e0bccb338a0312120384068816511c60cec19a8793287e1fec4058b0714820a44003427d84ae4b2c06086a701ce09f431f961b0d6503c6078825701ce0b76a7d88ab12b6192450384e081e303c4a0f8bdf01e2507c266825701ce1ab42c0880b08761364486886f01fa4d7a13ec43b2c9d03c6965800501e20b7406086a70c6a143c4ad88ab29f609f216ec25701ce4b2c81780c10a1e25744378bd902971ff40a540f1a5960014590850f12b622ac0788adc857311549b242718c7e10a440786af11f60fba0a7d2f71211052e214958e81d3095c073407b972e2d6c5a88077170d007e00f931880ef1ddc37986ae803f59ec3dc40058742001400186a70c02039c0ae801f2bf601ec3598965122603a41d0800501ce01dc00f8ba700a2053c1be814b06ee30220a7c3a1000a039c02880030d4e01dc00f8ba7030a5a8c90594ab206e01ec30095fb0d66257c43886ad187e50d4626878f0c1e3d043da86650a8e1e4ca8d401f874200140018051057218fc0a7801f074200140ae84b900ee000c35380510d660c4c4b281ab122609c40ee8d250e9e328a138cbbd0e9e2f7a0a7c01f0742001400186a70c0205741388467029d09c60b39641140226720a7c3a1000a0574001801f0d4e1acc61289651622244c3a78af4803f0e8400280030c7e053c1d08051057200140ae84b900ee000c30086ad062606540d582df030a2f6435683a10006180422c801f2dde0ddc8fb809d042e170c332414f8742014415c8005000609c40a742b9a9a2586a138c60108cd053e1d0805108b200140ae84b900ee000c30086ad184a0c4c56e8195030a482cb518513103201f433280ad2d2d01de1d0800500061804073815d00ee57eca0289651226303c3a78c3707420014001860101ce01dcafd940512b622ac34b8c0f2cae058c16e80510d5a128422c82df029e0e5425d96f106ee57a4b0094a3082d053e35683a100a20014001860105ba039c03b95fb280a256c4558697181e595c0b182df02ba0024b798855069101de1d08005000618fc03b83a1000a057417984b905ba1a5c001860100a21ab4a02831312b2256c4b281950356238c45589132cae1d3c0b182df1a4a113c263962d2e2e0a3442d9427109d01de1d0800502ba0b74001860100a201dc15c8395089e5c6430084b90d2e053c18982b9034606549d78117022a09c203bc229074200140018601029e01dc4ad893d02ba12e434b8313032a0b7402886ad0942116416f8163057232f49508377208e170c3ee856b0fe2570a16fc459079509c62638419101618040a786a7003208a403b895f10e2256c4558959147632ac65380e30b7a3292071c9470d4e1784306869701c609c43e487e3124a1bd43cb86c70a221fcc27c824285bb0e8400280030d4e180407382dd2bf60b7c9c48ae485bf) (ReplayFast.packedGroup 6 0x1e3c007835f19ce1ff43bb8f54801f1e3c2878959203a50b431a86a9016a129434980052b92003c2298242801f143c4af888f12b624f431a8693016a077c007805501be2ff421f8c8480ab148c0a0813d00fe00bc02a810f015228c40b487f481c318d425286a3047e058c07041718d52129411082bd06be064c3518869047d007e002880300fa021403b80b5160626e459290e5003e19840b8878f2d4a3fc20b8c4a50d4608f4838823f01de058c0be8025123a167c96f8aee803f01dc00290e5164a26e4581880302ce1aa405a807d010a03041538b0b08a605c43c796a51f6a3fc498c801f01c22564413856102c6251ca42930e82e3114c25282210d4608f4838823f01de058c0be80250b3e06fc57793671335059e0028803016a01f40428077000e2b946268c232bfe1ff40b3845d06be306c1798171018219847d384290f7a30aa0b8c49b0d261a9c07086af02c6256c8ec88db0d461d9461f416798461294ae48c0902ce1bdc17740fd847a41c4077826280fb01f43548171043a0b7403b807d0d5205c410e8693016a2fd417a80fd0d6a2f243fe895d10de218c0d0421d800a15045e94171800a01dc58182dd15b901f603b8007000a308c24d8ba72bfe01f2054c2671dda3be42728352810b1a4c05a8007000a05c40428803043a19240548c2506ce338a054c0a9183d0876349864918761aa461293191a164b446b28ce306be4d2c135408582e202d4042869300ee00143238803043a1aa4612827104f61ff450b427b86ce0af2138c6930c8e1abc4ad893d016a129411086ad04e21ff42ee85710d461a3c11f85df02c64c4a138c0b5094a001415e835f2b921d6434986470d5e257c4478d1918d61cfc00f970126f9087605a930b000a02d40428077000e1ab4611821d02c6476435185dc843b1ff43238c4d0e7e09ac85986772626250449e887113420872135c95f12ba21c4437821d8f6e247c41940e18d261a9c07096cc82e301dc58b80b52616001403b8649016a021400386ad15ca2c0c2ee8b25094a1a8c11f816305be41c4065849b0d520874349873f0d5e2bbc4ac895b12ba0d7c46d893d10de2bf42fd88c705e612e433f933a810b1924003808502e230ec354938917c505c604281250d26192c05a8007000a05c43548c2517a61abc5e48bf512ba1cfc43788c7087e06861af8bb482e3192c5d3408580ee001c0028add093e2b940428b02824b4c2c05a40858d2605cc13d407d8d2605cc13d81b880ef02142ec807d016a0214002880300ee09ac32980a9a5a221547b1409386f60862042c07702e2024c00280b5015211741518421262e01dc3c786491a26322413380850eee35a2054c07702e201dc31980b5015202ac0498365262e00143c7807d06ee0a8c31f8d7513be32240928d68815302d4049931700ee001418b81a10eee1e3c324826b04e2108422e82a30152099c042427180ee001405a8093262e0c5c0d087770f1e192431f962f0c660d941bb82a30eb2277c14180a884d7194c68441258eee594a049c077012601f407e86a907c616f46b440a98ca631ea049c007188601f63248077816a4c2c0028007016a01f419d880301264c5c1bb95f10f1e0a8c05486a900ee1ff409286611fe23de41338c950eee321203bd5f1191235ec03b8d68824b02d400287fd024a090c22981c30ff6206c135879308360ac48e78d65192a083c0b182de848734dc695807718e104963fe86b30852256c4ae88eb10de09c441d8c950e7e3202054cc4d188630fc0b387fd0eee3e02049c07d016a0014049845303861fec40d841b06ee417c8e78334812702d41bb8007016a01f40028803067602a409286610b7a3d143fe8bed012635a2092d61b0eb214744ad824306ca0492121c8ab17b253ec6964125843a12dc1c681251912357467687451b6e219a092c7fd115623aca7d8271176902a66268ba7188602a4615845303860fd461d8377024902a63fe8173093610a41c68243076a0f1c60488ef11d6039422e80a91276268461f85cf1c660f0441d853518750cee611930b0d520cfc19d8bd2867f4c5c1bb81928677024c2de8d0e84f71aa413d86b2824b2e9c62181251811064e68c81931a1d0cd69d1820e85631ddc2cc424384e223c4b3f412582e60b7a03ec0b5261602d4002812504860ac41bb8803054601f417f431d84ce3e0217fcd7f1af632543fe82a7087e099c69b84531ee501f600280b510060ddc15886a9048601f434a831d05fe01dc644431d8d2a01dc64742ff8d521a54357895b127a25643bb821d093615ec3c780b50bc20d9403b87fd18c237ac2fb857f0d190ac603e80b5000e0ddcb028c4d0d2a01dc604424380fa02d4003800518461aa41bb8d1903271a5403b8c6a824b01f434a8007000a064c09286a901262fb43578bef12b624f412185c317c50496b028ba70d2a0494621419398462f4c049c6a90d2a024a092d387257101f605a837d016a01f498b81251ad602d498b80050326200c6b480b5262e00143fe82a706ee34ac229826b9ade0bbc6424193a62e343a092c0b500fa4c5c0038c3e80fb02d498580051006586c05a80070d5a049415886a905fe1acc16e895b1156064c0b18d691aea4bbc696845304d633b425c807d015202ac90a86652dad0bfe2de8be885df10fc13387411ee64a9c7d742b19886))))) (q (q (q (ReplayFast.packedGroup 6 0x576437081b912b200745e4405d95ca1bbc56e4035806a0fac02e803501ce02d4985800b01821a9c0669019023e3884357895d10de2e5c5c687fd10c60dac5a840cd80ba00d403280e680bb00d405a825f261602d401a80e7003e40bca0f80c106d601746308cf319ae18fc9638741087e203c154405d806a4c2c05a801f205e0daca0f80c1206a043402e9035021a039c31f92c712b2257443780cd10c609e43fe8d2c819b2ed416e8c8880bb2fd464a8d370d2e0cb201ac03516c601740d08035040a2cfa02ec035003606aa01ac0b52616007c00580c10d4e00d480c836b2be2017415e8ced0c6a1abc6308cf312ba1ff448d405da03257c4260836b003e002c06086a7261601740668a0d0d6a57ec604895f12ba1d04438886f20b21e4c428880b107220cc21f84330fe2308c2758c2a819b313441f8d6e80bb4064af8801f001603043538ae5164a119c57786b303aa2574585886f03322c0c8728862806b007c05a800b018200d415e8bc90d2e05a46764035816a00d400f800b01821a9c0ab81150d2e1ad44ad88ab12b223cc0718a0d18461164251863f1886178402e8233045e11b4234846b02c60334615880f12660eaa066c395066e52843c986d080bb1a5c5068c430bc21a9c35a895f10e21e5c31f895d10de25644a389431436037406a80cd028e30ac407805d261e575c0d681a50fc624b428895050e7e1e543dc836f0de21b1a0a3c5e10d4e1a5c35a895f10e21e5c31f895b127a22ac4ac821b028e11b4234847104560cdc8fe85f9208e41f41444147872a08c428d816304ea092a08ac2f7174d038e00f800b01821a9c34b8a0d052100d605a801f001603040ab8add15ca58e400f80b5039e2c0c22c84b91376002c06084a3060a1304b3981d50c7e25644ad895f16164ebc18988ab127a21c41ca810d022a045c0ca81a308321054405814702c608bc58f85e10bf2038c01a8260828f0e541e8870d04ea051c924830105f5073e00f82dd163d055e00f930b17ea31341668b24816b07740738007000a1ab40e781570cce200c71080b51e89073e00381dd01ce2d6c5b18b31039e0fac56741cf84360bcc24d970d270a4e2c086867b0d4e22a41298b932576073c5b941dd800e0774112821d16c508960038b3e843b06840038205959e0adc50641dd800e00140d5c06516d9068698b806080ef01dc19241938e52106a0c3c08b2b5905c611184ab2a4a21f4200827282d31a9c20194fa82c310a478d413182e63af207ac5bd00c1038662180c98d4e0d3434987fd236a5682057c5bb00c3007c02081031726007c028804116da02bc030406596620b745c64061803e010408f806500c21aa45cb863f0d5e2574437837716a2218c05ac7fd171902be9858065803e01040328b7a813b01445b64065803e040c0208b93003e01440208b6d003e010408f8061096612540dd4061803e4b2c0208b3e809f006c0738b36803f170c00f4031896206ea00fc00706b6007c0278065000e0dc40188d3d27ae18fc0018d0a80630b746ae401f800e0dc40308065009e001c04e801f057a307c61684b1015e00c204ec065009e0b749658c3880cb001c1ad800706e2013c00386ad0ca6172403283a1006203843ec89651226216c04e81d5016a354c692873f040a0e5422795111ea1027600383a1003e027402740b5a7ae013a032c653009e4b2c03293d71a0e0a64027409d986e1264098836d1811019661b865313c901861ba8006809f17240038371000e013c06492ab06b64064342869100c230dc6a986a9000e350c66e84b90f0a04342e1836d02e234f2030c04f000e03d4255823b25561a4480c940f00c201940b08d1880cb058400385c306da42946878d131a1631ac27c87431e4a472c7974061809e001c95586910d0621f41ad940f0192308c24a8c1b096211e426b86a71222310c6248943016a25ec0328c3a809f2f7c02780612c3605a4354849508f22f22030d2cb174d013e5e981870d5a05a4001804f10b6586c00380b5094e064c1ca844f040a09fca88870d02fe02740df80612c5a0a7c5da419389662f640d596150625061e003801f174d05c66a48c772166191c27c874312be24c44388539262a1eda0b4c35b000d059e227818682bf12842b54131896204c20aec69b2a71055e25282da828317345bf4125a81e0772027c601009d047e38a802a821f0af466540f183be014200dc3a10035000e1d0800281d7057c17840e18742057205ac0eb023d01060ef80408153126447b4085932e063a03bc48d0aa101561128156803f0d6c073400f83aa2c2a003c007197a04940038cc50c9201540078007003e2bd43fe86a90d2602d45069319193225741af886f10c6315202ac007198a007c00786a9000e192405a83770ffa31540788862803f001c132400f8566001e002800f00aa001c05a8077094a310c689801f06be33b4506932713c5007e25295c91912007c77c807d84ce10fc37d4077800e003c62180550d524e145f6405580ee003c58f401f9a26099c644400f824a00144018167016a01f4042801f001e19842a186610d521a4c3248a0d1e920af4272835f123203f40c9400f82ce007c0028803016a01f4252869300ee030431a8c2502e2003c679835f2b920bfa007c005016a01f40b3801f00ee030431a8693184a05c4401808501c2) (ReplayFast.packedGroup 6 0x12540208035a8724074484955e803f003c24a801915ca133c00f90170709007e24a840f1616131c0c8890d10de2c9426783a121ca2c7c31c935f10c6202c5778061070900660018b2318961aac3bf400f803200d483886a323b205f407d9019094a1804110800f003e114c950885507060a7c8f3947e806b000c00c80318b72354200fc003019e312c6788d791a6a044c171401d80065714587401980324c2c00dc0030b8a354200cc01900360e8400780030f1e033cacd8d6d189633c466188032b12044c06f8e8929563aca00dc3850033000c00c8d49019e35e200cc0190036033c0018d35054e312a00dc45306d6033c00183a11b02324c40195890c7210fc3a08fa727a23eba00cc00309560e846a88d43254616fc69e928907aa200c27c86371131003e00180cf1645002e8178b0a800f199c75e400584421af2001c0030062001c002800b06ba039a005c00310ca002c2dd80028017006c02e8007000a0074028801f09ea1a9c01882bd096218fc00780190016000cb8b8487006a13c403b8bfb2ced01de41f81d51a55003e003800500a2007c27a801b001e2b9202ec031057a001c002801d00a2007c05f401bae32000a003c01b000e00c407381330bad006e01880070036039a003c003015e00c461180d500ee001c001807b018216ec02e407b806203842598c9f16da0abc3bc40778062007415e807700f64494066971312124074ae88c2280f700c415e8077000e2c0c064807a80ef001c018801d183a2d9c05a86a9203a25641a68d00800f01dc00380e186ba000a06ac031003a341a064c03101a901de01882bd000e13d406484b10d4e038403b83f91739038601882bd000e033406ad019184620fc68740cd80622c0a064c031003a2bfcb2082cb183902d6018801d15fe574460e409d894e113c1558167072a47e4a9d8196809f06c4027407b96da308c0f58bd280ef5c845e9400380060074509404fa33e1ebc03b401ba8e6001a001c0f500062a3401882bd000612c4073801b009e027400384f50d4e01ecb3b8445085e30240c08c2a813b039c611401b80620af400180e70036027480c97210229027615e801b09ea002c04e96730d2a0aec35b409d857a006c27a80b5013a25644b2901d122650e4a1684b109b2135c585844509320e5457784f115b902d605a86951a1d02d65068b0280371aa4002800716a62804563400380620af4073801d0d5a000c00f801b183a2d9c32b80b50df25a0468184e919e902d6018801d0d263402001c031057a039c00e800301e230743718afe800700c415e80e7003a02d4018801d000613d40038b66817f13d405ad64116220b2c61b407b857e2e9a032cc3716f633740c38d3c80c311540da889f037e4dd202ec1030016001a020c4b307b500c602080310882578a020c01d0062195c02e84410082077c1d086ad10060f5427485b708c219b47d3405d806200746a780c91a9100c602e807b00622d8c1ad805d00f6007405a8b7a8063017403d801d16f600c4030901900c900c624a84f5056e00c203dc07b003e02d600589c9018101ee00e807b19ba1ab404cc35d281101ee00e9641003e002c060863f16220e846128c37099a01ec81781710132349203dc01d05322f7a02ec05d003a001c5bd843b09b224444a1807b16c604cc081811f2ce62e4a03dc01d000e2dec02e8495096201ec081811f03762e4a03dc01d16f610ec26c890d10de133435685b70b022e342e680f680bb001c59f801d16f609443548911128602d200ec0f5003900d61618ba6803b017401a807b017e001400e930b1a32327caec895f067a0d7c63540bf800a2c0a03dc007000a2db202bd057000100d601a8257003900d602e8057018200d400e807b181e57644ad88eb2ae230ac1878c4280f7007432b84412bb225644ae901d10de270c03d919f10164b64696407baae2007202bc07b017e00d432086b712ba22944af8057003a0334607833d0dd1033601a844100821a8cb7b8710817f01ec01a801d0982195caec895f12ba21c4437835f15de1d04074407b806a00749858b2500f6030462686a9233e55c440584ff1a6d01ee985807b017e09ba03dd30b189a0674320801d12ba22941af873b1929015e01a804103be007403d80c1233e55c440585b700ae052408440578d5213fc02b8bd880f700d4020801d0d4e2aac32086b712b240744a38ba7033a4b6c086919f0f5e15c440583190b6900d601a805d86b2007201ac01d006a001c08f930b02060304353835f1c4201ea01ac03520324c2c0038b97003a2cfc354835f00b902d615b86b480bb001c5a88741056e2e3435a86490ffa09aa01ac01d06b200d459f80350d522b3c598938516b500d600e8359000d007601a801d0b7a010200ec0350082007419880e703be006c3708441031a200c5f6816f0ffa3b2c2728ecc803b007415e803503be006c58186e31845007600e803500160304320804100ba1adc4ac895d203a22940708aab2ba22f24220875728d9017600580c115562b9457e8add097251b422081632b99007600e805d006a010435182212bb2256c49e80b51336177c3e18cec816b00d4aec895b127a256480e80410d460884ae8899b0bbe1f0c621405d806a010400e86a304422b94354899b0bbe01741a68b1e80bb256c49e87c3163d007601a805d0cae)) (q (ReplayFast.packedGroup 6 0x52408f8b1116f6022c6a9852306ae1cfc29d40f19a92000c08f8d5101e22dec0a48bdf0b8a051a0a4c6a1206e00520a3c003195a047c5888d510d364ddc06d88af127216e46a1804f02ed03c6656811f1622022c0788bdf0516036c80640f18006193c2918d5101e217443cd8d4281e3000c2918d510b7203c209acd2511261fec4c9958c81e3000c6a8879101e104ce2dc90a4823f000c2e38d508237000c2df8d50822b1aac0ce863b222624fc411949e821713ec8aa410982122ea406f8bb08213036c06e8c5082071a849fa40fb8006035407b81a71af103de0018bf281eb433453a800081e31e3c6a18d49009e34f427c8f2681d3000c661401581ce0014060865f002a1ef454488030eb60b9c22f401581ce171407385b9000a0304073865f002a1a8403d800f0442516c23f85af0b52214434786250422060c0d88384802b039c2dc80e7000a030432f86a10d86003c00a87d701d21d64174800501821f5c11082170432425c0c1891d0af216d43d78384802b039c2e280e701d2001406087911006197c350800f04421ef43ad845f055a03c407a8015212e03645508e171e723d347a283f31e55005600280c10cbe003c1088183002903d6951838509061ebc9aa4015844208dc00a40f189960e12025c0f100963ea47d788291ff903c63f889611f523fb44178fb081933d140648f4c81d316fc073c0032b12200c2f78f6281c7210c40d953c8193209400040c5800607d46a340af8006358a051c003195256d46824015ac9a0414061862c801f003c0678014810332243fe8c6a80f705f40db8210802b000c04080a3002a003c3b08005018213041b9881b00f6119425582211232098c00982728147003c00280c10cc2020403dc00306e6200cac4807a81030dac0074051838208240378615047d0056001800f000a03042608373100656241b5805100f619840bd8015225101ee0018c7d0eb23d32028c003000a0304260884d10a2114c0e1841b20be05ec8e58c7d1e99005625586830bd62744345400f801e0014060865f026a0054350865f0d8612ac11f9017026a0884967884326560c8200ac1c101ad003e00280c10032000c02e88032b1252dc69087171e3500160078257000600549ac8081002a4d64002800f00a2028c08d4005800600549ac84a9001e0be41a18005010201461d080af0191005603d85b900f6003c9b180e300f6003c00a90830d8237643c78f410c72344a027cd53195a1ddc6a14015802a033c03d4015801e01ec9b18015009e1254007843b018a039c6968c43101e0142073c00f01ce095c61540e782964ba44b540c5892a1aac06281651a59031621d87fd0c72539c4d1404f801e34946a482a704ae30da00ac00f210601ec401804f08761a8400a823f01ce35ec3fe86391e36082c7a24015809e01ec8178601001e10ec00a880301d2031462140e9809e01ec300800f0876005424a86ab01d20e22073c07b205e013c300800f002a200c07886a1254608fc065816301ce310c986860f0b7230fa073c04f00f61804007843b002a12543559021080a04340ca838909860a7415c848901cd03c621d8cbd018b1ff478d84550711013e007908300f6003c027902f186e3524062848109060e24355800f09860a7422a8415082e06544058841261e0d544a6810d117a0922062c07b1a9218e41ea800f1aa6013c65686a10c024a8c11f8163030605f42cf8c77053a11548f385ed047203142dc810481d3120c24084b3253a130c14e8455082a105c0ca884120b6093a073c84106a9038e03d800f009f180400ac221095604d443e8277002a013a03dc00300f6345a06ac0031a2d01ee03d800f06ce0354007807b06be1804110886b00061294ae48c9319861e3cacd958910060c7206ac00f06b201ea04cc43b04ce0b9200ec85b003901ee001800f00f63544126902f22aa202c69a8195148101ee03d8003001e312c6a88cc3096610eca0b890d10de05448cf407b8132003e007807b01aa4d6466640d580f6033c03d80d5139e097c1c240d581aa01ec9ac800f184650e445d901d111e24249ac8c231a0e038cab08c9e81c74d6461181130f3d0386065813c81ab01ec9ac800f160503460018d78819b000c04040c980062c7205fc0031a8d02d60018d10815f02bc001808115c6265458440af800633ec4ca8c2080f7003c03bc0031a2e018600183be8093000c6a8403584a6095423f945a801f003c02482cf205e00d466b8cdd101e12542118051895e134c48480d122a901260018cf1006b014400789cf006a003c02880610aba455481a84fb0366065481781750306423c06580491a6e328c16c8d2a80c3455481a84fb021a0654167902f1a4a32b425a838d0852203c24d82f307de23d447c88db11d2445c3c9810b10a6354c3b2855d1a850176001861c80a3003c001902f22aa34d40ca84b5071a10a440783ef1af223cc4cf814a806b00d4007902f22aa2c2c0ca8049829e25aa01ac00f00320b3c588401980062c8a007c0190006003c678401f89624a74a1c400f801e00662e28018801f000c00784b1092a2c8c01a8c4a8033000c00c800f183633cc0248cd719e2010424a84c708765bec48788710b7e338c39f8309084d006600784950032007c626843b032224344378c430ffa18e441d873f0b7e30ea00fc01f001e) (q (ReplayFast.packedGroup 6 0x5404c81a50222055a04cc099026e005407380a30222050204cc137002a039c05181110296126c0a788dd11b623b44858098829f04dc00a80e7014604440a582670936037c185847514da242c475931f02831ff40a841118d3a4ee2051c305026e005407380df0146059c34e811102e602fa088c49b022208d2073c13701cd043e087820901ca053a087c0df01b6059205ac71b22f5007600e80112dea09ac10281f30c0213a402e8249100611843d893ef0f463ee405a85230a2e3e843e98fb50eba1c644c3850c816b19b40a08fa6803b03dc087801d040a07ccb7a835906d601f412684e5272617fc0c681a1035607ac05a81770862097a0d0c1ad034256ac0bd41ad82d609a475c410fadea4e4c12b81f3035a06ac08781eb034a12c4216820a835b127412b96f5032e0344024822b02d607ba00ec205003a036c074401d81d208bc102813703e65bd4116824d04ee00ac0d6810713de007422084e51cd909de10296f5032e0344a0a88af111e1ecc12ac5b7015d094e0b680b4845b5bd40cb822503e6035424f816b045a22ac485930b272607744b580488467037406f8bbc845f0814b7a822f272615ec01581dd01ee12744fe80dd115e22ac447890b286601248f7810d027908be0f980d48417262405a4205a59600620f9d2cb00c107be34d820a83db17c4102401d8f624b2c00e41e5889a582a0e6c08f0e860b1a0e5cf431e3207cc70a41c7805616e40cb41b18b860dd41b683710b8e094a0c3c1f31da9060618f818103c207bc76a41819c1e07947004123935e58b200bd0ef002d047608e866f0245050e2f5818e820712a49518103206a0b848aa40f19e36556c78a407d81f208ac1ac8143030203a4066824d01e201f406a418181f205a20a1c1430455051e24f88b1062103c61b280f1028b139408dc24d003103c61b38359028a447c95392a9242a050c12684e32b9205a40c081870236346406d814702e603c20c0d2af02d24a9c0e381b1259a06020e3c169242a4aa4953911f01aa03dc06d80d102e6051e7318e61058237b2093c22306824e5c0934145819a050e1b28018822322bc45688df11da0a1a07cc35f04560d7c1bb814302220dac1bc80cf0b7203e43fb8ce682870dac1af8c988253384c73b81391d4104461bc835f19e503e657e8bc901b63262071c0e31d92078471840e383ce078c6fe40858c1e30fa041cbbb0caa2f9a008c011059e0fac00c401180224c2c1678083049a129425f825512e208ec09b81c7283e0cc401591ef272608840e68249100617742d685af0dba204c071861f05fa021408884e504d23c6a041c2cf049a0cc4167930b04861e3c008941f066200ac25f952523de0b3c094885901f2050c14b82490105050e27281ec81f300fc01e96a280230fac0608005028656bca2580f904ee12941988a53002208ea07cc14307d6030400284bf03960fac0608005203200ac12b8143059e05141b585ff2b5e512c07c8233045e52e40a340f980220b3c07c96a2828b129425f8143028a0fac16780f9003109de0a183eb0182001425f81cb83b209520e2c639039d0516a928144828712fc12a83eb018200140e281cb20220fac0608005038a072c436802b059e09dcb51889f028609e20f6cf171c2607b476042798cce076c225827284ef072c1f580c1000a0714436802b059e04a414b8272828b1c1c11d4011897e47bc008825481f303fc07684bf01f2051409b80c1000a00ac06682738cce10dc138c2490e8d09ae135819681cf0184073843b01a9082e25894950461039e10580e684df069c05f420b819a082a135c447009109960bd819d02e9098e2e4825390b6094a130c5c906e2216c1b685c304a71d641298f50840b14c448a894f0409097e0ef82292ae9000e001957880db000c036402b800600aa129c00318f9093e0018c28849b000cae2424980065622121c0032b3508fe0018976847b000c4ab423780062cf2119c003161108be0018afa8457000c67842258006360210ec0031ad9082e0018b0e8413000c58c42058006196a0fac0031ae107ae0018cfa83bb000c69a41d5800631020e7c003171506fe0018d4a8377000c6be41b980062e8a0dbc003184106d60018c348367000c5bc41b1800632720d6c0031a1906ae0018b6a834b000c68241a180062dc20ccc0031659065e0018b948323000c65a4187800633020c0c003197505ee0018b4c82ef000c6344175800630120b8c00318e905a60018c9282cf000c5ee416580062f920abc003179d05460018bea829f000c56d414d8006321a0a5c0031765051e0018aea826b000c5e3411b80062fc2078c0031aed03260018c4a80cb10b40cd84b302260f7a02bc9f50a05013e02b80c88063386c0f08ec68037000c6a8801b1a9e046c2dc8d43006230dc355811f162233741d28065000a2f7a018c0031aa217146a985b91a7a353c8cf90830d82190c39f8f3f0eb25b1c7a08357009d006e0018d51003616fc69e401b986e051c00d803101e204d45ef811f1622350c06e85231aa61cfc1ab8c770eb2023473a8e112df20532018c0030061051e0018c37003604d45ef8d5119ba051c2dc8d42828f047c588869d01ba0e942a68679111624d42c284f91a9104d60018d5301e2047c5888d5102922dec045814719ba044c28c8135027d051e0018d51023e) (ReplayFast.packedGroup 6 0x36d40f68db0826b3d2479782791ea104c6098825504f23c82098cf31046a3c8a087c5c5002902ae79f86071dad02a62df8014814708441058c06803f08048aa401584c640bc131844f01aa098c2278453015202ac00a801f02ce028c13780c081470834062401f815202ac10682630262031406081a703aa113c2298015021e0064210801f014608aa098c0a901560064210820d04c6113c2298015021e06e406280c1003e028c09a40c58a2e0f3a054c26308a6113c2108285002a043c1389393015205c40a58175096646c40bb94fb029902a6131844f08a60a1400a820d040e02a40d28167018a04c405f40a984c6113c2298285002a03dc131844f04e2081c9c9820d015206dc0ea817304ee3af2054c263089e02a406a41fd935e3dbc0fe427184c60a14060844f041a099c138428582d2098c22984e90516098c227820d0422200c12482891fd5098e142801904c61164036428b84ee099c0fa42898b921d62131c285003202ac13142878f6201da142c28509ca0932142c0cd08bd02562918094804714f401142818a66008a13fc743004509ee29a802284f314c4011408d811a008a13bc64d004509a632c802284cf190c01142618a5e008a12fc52d00450956295802284a714a401142358a4e008a117c525004508b629b802284231d14011420b8e7e008a104c011019101a62258068840b004402e40b58ab2426a02fc05f016907ce2a4859083e3047c58841ef8c4a1cf20e5c05f016a233c4c183330e361d743ce40978d42423c01f898e80b7016c70a852d0a663cdc79487db22e9016e70a82ad0046157c2a485550e923d0c0e58f371e52016c669802f1eb6025c43c88cb218a456400087e7134a0b54783408f832e023c0b441eb870206c41c340f581ea2a8a0ecc2f9094612f4248408b8116008a042c0851899073e22388e0833308640ed802a82af08440ab415b80460f94797412d849204b2085c0cd01a903ee25988a681bf27dc4fc40d981b2008a057c4f900450276a5f809c80cb0f84a9f402380ca34f405785c7004602bc08580df17c62e0458b8d5d02da54c407d4023815e215c0e7819902b622b445284c11a16357425080230ca2139c693842101be2f8c61d8d5d033658ea0e7c5d3015d06660858b8082b702bc42b83a10216037c0c680af03323b1a085c0af26a6042c4018aa11ec5042e42b80ae81bf037c06780ae81bf34f4032c0af0b8e037c258806517c640f426b890b1156076405780fb8b72355a032c0af0b72133c0578065039e1ec407d8c3b206a042c1c240fb82b6019206fc1cf19c5019605780650ba23592032cd65015e01944e78c3a80cb07c426780af03d607bc5f181490056111c0e780df01f603044298ce32cca22ec47484b30226019400f8d2708da1df44e040fb8056073c057885301f6338a06fc1f1039e037c6b741ef83de07c60f58b1683df07bc69381cf015e07c434087a519c107c60f78d27015e1e946b741ef885e12bc24c84d1121622ac4be8d5683d702bc2ed8d64839f02bc0f585b9015e4d8c6b281cf02b7355c0ad8b1683d7171c05741cf84ae30ea0d5c1cf1ffe06ac80241cf839e207c4158ff8839f40044108fee835720947fb419982c64b041834157830200aa001c003033206ac0b981ce8007000c129815682b71ec406f81371aca177425994e517c6133c09b81490056111c26c89091216407447988db27f20304ab8919f1a4e202c0cd83ef08f60e2c235876502b632ba06fc9ed17c6133c02e84cf026e1a840a4802b19c6111c08988910196037c1978cae83b34f9c58b4127824e0d04a1781d8839b49dcb3741ad89ca569207dd0b900ca349a078c7fb0cbe16ac1e740eda03a2424abd4051835a03b4028826101e21fec07d80c0830b03540d380d081e30734076818508a6210442a822503d61cdc15680d5087e092407841eb80021d0478a882310063d320d6c05101da07740d680d4830b0dac0b440ed84c20182034c395097607c2028c2610ec20734251800f000a061499a903708b203040768685245e24740128513041e01440348280839b09341308018834312841dc415182a234620c8c65f0421043e08781a50932055a087c495093a059a073c137021d01de0c881370342065c0738077026e07741d08015035b03dc2ba80d081cf039c1bc822481cf08940c881a1032e4c2c0b481dd026e012425780cd01aa005407380f6832306b400c410f8466043c0c841a183d607340ee8049019207cc03080d5034207ba0f9c1cd013107be00e81ba805341ac01441eba61608920e6c225261606b40ee819b096e0124030842d01aa0e3424a8a770aa6242433d88f306560fbca73822a835b172411241a1901e13f20b2c7fd17d905463fe8d7a829f053c220843f02f5053e0bb8449035505060db8175087a08da096c18d1006000c7614111992a5a1c6424099a5960322047d409055a0e1c0d8804901d2125c112844301324b2c06493a7121e235cb9181bb055a170c057808f0e860b14a048847047d02660748049044a110c156801909b2033404c890f01aa087446b8267039a0952073c12d01a1028ea04835d014502a614280d0814704dc066801501ee03a402480d50152034204cc49701be15ec0668099005603540b4843909e6099c48588db11d60c2c23d83b102de034204cc0e7026e)))) (q (q (ReplayFast.packedGroup 6 0x7d42d685ab05aa0ab402d80550126072c04340939d320a046f9408783fa381a02ac2ad1d3a0b540e58f00803b025400c874b003a0dac02e401d8e96025400c874d0bba015402e84c10d4603dc3488687010e1c0437f86cb0d920bac1af84e301d607cc00e9035036e16bca2182490e66214202ac74b012a1d342ee808705d21c0c38086fd0dfe1b2c42d84c10ae2168c06a804500320bac07c835f09c6097402a80c9022603340228249031e024c0f640d587ae092417581e8810f02540dd82e90e061c0437e86ff0e961d342ee80ff0f7e021c113848f044212141e9836b01aa040402282491bba36641d48dd281ff177434886a301ee0dac332801d01d7006407c80c90226263407440878e961d342ee81bb09820ba438187010dfa1bfc365899b0f7e03ac07f84a506be47c4248813d0cda283c16a8086827b045c33540eb83760d7c3a5874d0bba1c0437e87bf03760dacb2e899b0ae203ac42090a90c2e059c2da866b205e408a075c0190e961bf40dd874d0bba1c043df80cb0982089439b88510f2616bc3db899110e603ac115813d003a4e44335413d827a080608980c881d706ec26088510e961d342ee87010dfa1efc1b591f3133600642718491019a03aa0ddc74b10b506960dd81a50f1106fe0df8e5a83fb0a0477e41f79f2a094c71641f5828e383c3c482531e61051e0a3828104be3c820f6ceaf1d5a0bac1408df483d33cac70b82811e8906e67898e0905023c3a02dc05b1e8506de0dc81b683ab09a470741bf9fb2094c7f341bd9c6a396472d8e411c4a017c01d9028837706ec12f82811f9506ee725822f1c8106e60dc8e3f045e39220dcc25f05023f220dbcfd11fc2094c728405380ce014a0dad2750cd106ce36081308363111ca459664835f07fc0404099883a026201bc2d1006d05960b28bd2806f461c01b862a8353386c79781a584a63cf20d1c1a31c8e393c1178e3c8347068c7e7825f1f8d068e14082531fbd020e0418bbd0eee2fa20c4c16d02de2e720c2cbed02d605ee689816d17a5053670782551c1904d6708814d1c1d04761348f4881a31afc09a40a99ce639bc13c8e74806700cc054408d811a3842054c06101ee06f440d8185018101260688257009209ac05480d101ee04740bd823711aa310a0bdc26b21922424486901d10de55c406096650056467c2dd880b044a16dc0bbc20b04ce20e208ec26b036606d40d2811d2ae206fa08ec645033a539c08e404980920342054c0d100c2012628a835b032e095c07b804904d659a446a80a881a3012411580f7032e12c41a780d082eb050c4cd41738192066c0ee417184161eda0b3c61728a5057e0c796a282a7395c13c8e40829b09e4705414b9ca6395c12a8e4a828f38341178e0a825f0004b738829104e3cfa08bc0050181034e0698116824b514c833411f9d36098474f41179c16384411a8e0c821f3cac79c82351e9903ce26695150b7e16bc1a5875081af04c4026889a81a7034c79282531e65034e130827b1e4102e673882611ce9027612c871b00be1d7446688d30fca483a04cc9af083502562e38032811f382478981e91d9d01ce046808b02f501b6350800525a60302023c4c3013900ce03685bd0066011c26780f3043a01cc1b4808f044a04940a640738b7a087402384cf006601b40d88073031202e2039c047045612c407985bd043a133c019806d0192413c3a780f71212049480e802b2cca13a40dd4047836203a40d885bd008e090c3c7806d0066034410e811f0d320d941bb807d00e603dc092802b02d2112c112815f0aed01ce179844b09420e54072814702c6092a023c13706fa07c2019c09901ae16f4068806d036204dc079814b09720bcc143822504861e3c08782ad023e125c0a99417025e2424485890d0196236c452830d04b200cc10e81dd029a034c99a802b00e6066c023867b022e0cac1c8885b0f92194443d8ff303ee0254336415381ae047c21781dc829b13bc07b414b850e043c1b0822a821f035c09b81f1036216f4121822501e612cc0ee81690856505c487887125c103ce0d880e881af06c42de836506ee0df4121878f0982077411f81692a1e3e7427280f2811f0da41b0808e817f1b6ca2140bd84161ee205cc11f045603a47c380f6815302fc0ea972303e9018e25192a0802b00542df8027841a080400a802700c642c41e485ab07fd018e00a85b9004e005442b80628147082c5924063841a009c087845924321d6409888030eb210740d54027802a171400fc01f0152541c0138201041a081c21081df01463afc79f8ed702a6028c03f80b918623004a6b890f121a235c43781eb058e0b141948063017a099c0d740bd80c6054c44e88a1112e23449de883507d20a6a05cc5f30be23d34b608f2481574d2496940278152009c00a85b92431009e054820d015604c49df80268157043c0548758804f035c0548015040208342e38131083a000406080ab0b5a009c30382791da1009e03780b3004e107400089af1daa3a7478081fd1ce6068c0d480bd04b6230405c413182623ccc79f822f1e49035e08780a90eb2005410685b9243204d400a80a9041a16e490c810f0eb2052c79f8f25045e035c799414b802a02a410685b92432043c3ac813101af077c103820d0c02052c00a820101ae1afc2d285ab0c4207aa0a5cd911b4e) (ReplayFast.packedGroup 6 0xa070c46f00050366a6d800281ab4b0400140cfa6a6000a066d08f0005032688d8002818f42c400140c58cbe000a061c65d0005023e331800280ff215c001407d8b96000a03dc6c3000501e6360800280eb1afc00140738d76000a036c6a10005018634f800280bb16e400140518b7e000a024c56701b100663bd80028023033c001400f8eb200743a84005828e383c79882531e45000e00180950031000e002805d0022003c02e801100a204dc001810701ce1e3c1218e768007000c0ee810b0742200c124805d049a13940b0400380ba004409b8003019201f402480c501810126355805d00a204dc25c811301d201243044011838e017400881df019a04b40854011819e0042007c01125824a940228137094a0884007806d26b2045c0be858f0b7e139426f865f2da603c4903868b01862474012821700de2a240d9401180c20dac039813700fa082425c801101fa4c2c08d84df0652051403c8247032a01d203cc07127f501ce008806106d603f403e832900e204dc06680731176223c09d80cb20e25a8c2ce80c680e70184104807d0972004407e81370236091c0ca80e080c304dc08d80e301aa014409b806100fa051403884a5002206542cd8e090282044c25c854a80e304dc008807f019e01c408b81c70112022c039807b00fa05140ed810f02aa13dc066815f0412075c1ee811300f101ee03980cf026e01c408b81c70112030403f8011032a079c127826508a2023a03cd10905c2378c03c8e952ad63a6a039c0cf026e01c408b866680e304dc06780611006033c124807100fa08240898ea280e301ec03880730cc2033c0b48089032d01ce067807300a20352038c10d019e04dc25280cd00e201441af845d0492200c985811b01ca137c07c807480e3033c06680ef026e1294008822101fe00ac1248803023208ec76181e11dba44bc881807103b2440208cc0cf019a04dc008835f0b3903fe06780cd094a088435191ed12aa05d2077c13706be0dac06280610022588cadb815f295616748f6407b819e01fc09b801100f603bc07f81df02460d7c228962303b6043c08c80cd2b39048e07f8089019e05a207fc0ef00f6033c03f8137002203fc01591ed00fa0ca4066859c81df01ec067807f026e129409180ff00564064838895501de1bb406a80e10235048e06781370236022c0ef807b019e04dc2528011028a043c06681c903a221b40638967113e145c89482411082546a063d30b04861e3c07e8ea080f701ec063807b0ae21a8c110868e818f048c252895523da033c09b8061028501ee09b80cf00f600ac03f8011028a06640878155225e03340c7407b819e01fc09b84a504420144066807b0076046c2ee82430f1e03540a284df0d72085c0c1891d0af204f412081290d06031ca319128827b030c3458238824747b480c80cf02fa21b449580d4821f01fc04781e7030d03fe08b8453082103f6100807c81f341c48f6895501de055488280250382045a03ac11722aa0064066880304923a8cadb80e520e203f4436807700ea4b7c902810e81cb1e3c1218f5481c74554272807d06524c2c04a80190706018480c8051029e00ac0bc81730192044c0ce8e97018221fc82987fa81c3138c1b5820901c2065c04a8019019a088498580e323da1a8c4aa899b028609ca071c78f0486555c0ee40e1812a006403e820902260dac8aa84e50652138c26f930b038e0334070819d0182039443f87fb053e2954436878f0486038c2ce8ea081c3025400c80cd00fa082408984b906523a3c12395b72c4622ec0af888f01c103160788661018903c60788095003213a422996f5038601f498580c9022608943fd887f0f260a3419c88e3131605c207bc08104fe054206fc75908aa007406f40f3845a0a047ea40eb82a6394a072c0d505a621fa06fc09b03261d4206ac09500fa4c2c8f5409d88aa005204dc7590127007483340879dc6181c7f440778b2a019e00e875880bf12dca18405596362b740728af48093006406580db20e203da01dc5c5000900ce0cd82692b8d003e9ac800e800f544c6d54003800a4b2c00c8205205e012481792cb00c200440c68003272600cc00340398bea008a019c437038a2402002c7b100ee131c2e48005047a4bfa002c7b100ee00ec267803301820014030803880771ec4a5b8076807309cc0e34035a0fe00743e0402f90ae2312016c6a10069007601c801d05d21c0c38086ff0e9a0ab404a82eb05aa00bc7208fd91f263ddc0169265117e232c862878d1fb600ec7e585ad0b56466402a8fd680771b24366916522be014a017c6ff0e061c0401781f7037e021c7128e4b00764994033805e810f069408d405f917e232c862809b22ca014c72e83dd0c02514a017c6ff0e061c042d685ab013a00bc1408f5f0b5a1bfc38186c9010e017c78640879d623aa4464809280bf017c0438ef8813b37dc0de8e2c8127021c02a8f0c810f233484992651ec5015638d805f24723a4201cc74d003a0ba438187010dfa1bfc37382ad1f7e3dd47cf8fb700760bac16a8e351f1e094c7d185ad0b563aac04e8fba803b007436082eb0e9a0ba438081b9003a171c2dc86bf10ae1d3417487010dfa1b2402a8db9034616ac0438217005600e4701808b01be073c3fd8122810f425cb2f405badea40bc079903480ab1d3438082e9003a)) (q (ReplayFast.packedGroup 6 0x2da031c13100c300843344057802200140c68b6d0206015a02cc005002206340b2816b00af01fc763404f83f60002010c08f004200ec027805d2136016403c81a88043015c06285ab00f2008202bc07900b2023c02b8e1a80b3080c02c4021938201e403985a50b56008202bcf5104c23cf2010c84900420a52000c0510001007e06e900d2a61000602b850b014226bc20e80610076016402e801f001201bc39689ab0002467c0318ed529f23c042d683e90d9e3352031c0570a16028404a82670181018604e841a80af00ec02b809b012a016431780f50181015e00f805900ba015c07e405980f2007a026c0871fc5007e8418095009a018401d805900c60304039801f0b5603d4033805101a1007e02c9155009a01cc002803b003e084c028934d2a1601bca8d404d80760164031807b0192541c02688491382153ca298074809b16ac02640678ac61c94033875480eb4364047815a80b30164031c0c5014203a428583fe80b302b403184550132018c01d80ad01be016422a8213026248843ad406380b20304056803b00f6018490c8063024a10740984063909216ac07a4059815a01642d5841d109101660568037009b01640ad40378076005604d802710910016002807f002a023c01b8a8900ea056a01bc037002a023c002807501a500de00a800500fe023c01d800f801e1c9c0d44005802a02d400a808f000a088cad7806323dd001600a808f010201fc01b80ab10060254046920724ee0014242804d041e027c052806380ba03aa002c015011e020403f80370156200c04a808d240e49dc031800509ce4a84245804d041e44e404f80a4815712840e640a59c3602ac5a780b9023e04e4872408d802a016602e80588103116400a88030076117404a84e5011e029404080f71ec502064018759019e020404690e4819f1d647ff40ab9e9a3ce41308e1a80c7005403c9082806f1204a99401580c6001401b8095022e005403f80c701f2033c01791cf0b562a2403084a30156034690c813081570254083803b0f1e02b490a80ab0506042408d40ab8f020442031c063000a00dc04a80150076017406380d9019e00bc3d48a8928a6128c3c596a501a1018e0028095164200ec03f80f9019e018c030880321ca1e3cb5280aa806f014401b80758b56031a01bc00500ba00dc02480f900ea1b7c28080e50432114ca2981aa806f00dc06c40ab81e63fc201bc03b00a2026a002c03b018a00dc0288119021e003c3118004806f014401b80ab0142142c06b40ab80ba155c90c401588ba005201bc0db08b21174055921d08a6031427280e90d0600dc0d780db08b206b2055c0db021603fc96480ab09ca3d8a055c0db08ba1164040810b01fe036c229845d018a01248c3845903fe139426e92a901de02ac995831a82170314024862701b1036e08580db00c204a407440db818a086410b81c1021605fc1138051212a036c012410b818a085c10c805d10060144852810b009104a602e80c50432085c0e0817f044e014406dd09502520122059c0b31c223cfc12f8f3280ab015409a823301b62fa209ac055046632da082c19f033a30aa066c945020a0332097cd97009904ae04a82eb016d03ae2d480ea82474f0404f410382f60e840b7818481e718e458f40bb80f2386a026c073214a01342cb858d24fa1a3c36680bb02b203142f640b580ba02d2075c0730d1e439c3668500817701340ac898f2c9502a602e86de814701748cc90a502ad027e03991330b4a27c202cc55b2431013e393800e804f1c8c007402581d603cc7f7827b1fa5006679e8019046a098472040199cae094c7ea400980f200ec44280090056230c1348019004a3cfc13d8e0e804b009401d85a51186009c081914700de504402740279b4e36c413c8db4804b230c0984009918604c400488c3004d0026461803b0a160024012809f0e6a1482025c4f72181009e01380bb0269009e03c81230269002604a878f0eb2002403c93c3009216b41918759026a02a409b80bb0272028a004c0950eb201e4004812f016e009c02c81ef00950026097807902561d6409880b7004e142c2d280250206088c247848b267e0022097c0b7004e04ac3ac807904264d340378130824708b413d801881773cfc1408f248167053411682611e6100163ed80050eb1002603580090165001605d82eb000902ee3ed86c90eb20ba4175821900ba02ea068c80321ca377a052c45d004d028601280a1015a0294053c05d0a05009605380a102460b9c06280ad013e029406885a5141200941139179025d04de74c8e9d04f23a7a094c075212d048e05380a1015a035e0628130814f0bac050c0a702460314035806f014218ac341807b239604c2053c0c5002a04a401f8213014e035c313812f02671c9c096c03b001d035e0539261002a029c06280d68253025402880b2824704a404a8123002a3c42094c345012a048c7998831068a031404a812300863f742ab913d105a3f82091c04300de1514059411b9d0a3a0c4188e868233003c04d826c821f003c04d84ec8217189c025400385ae000a017c02f0005040eb698002805b00b4001405b80b6000a07fc191000503f60d9800281a3034400140ab8156000a07cc3c9000503c60a48002812f025c00140ef93ce000a074d2d30005039e081800281cb04cc00140e38f12) (q (ReplayFast.packedGroup 6 0x4e10580131ea100260ef802f00ba022c134820b0036002404183570026009c3fd8bc90126025c444888d203a24bc02f802317aa02bc5eb4013841601e479f4011800a0004598805100ba082c0108bed04ee2fa479f80af2136038a002c001000a02f40278030800b0004018801100a200b404580050101003603c8e0e800b022c036802d03be003404c801300ba011c02980c1088e058c07d8493002e021a000c00100a201740028229011e01fc00d820b00a6024473e401b806e3d42002c245003612cc0548cb71ad21a6c053400180a201740008005048a006a002c0050056022c014836b24c2384401ac20b04220162014c00506d65aba000c0ed0966014400080ad04ce00a40108095233e026c79f820b013d000602880ed006a420c17c919f2ae21ebc2658001021a0d5c1aa8413230e01e44b64001896650dc123866f032a1264abd890b121e22ac4478231012e058c0458001005500d602880ed0092019c0ca806b012602c4029820b001e3a7c01a809b146a04b204fc0a900a5019e25982470126019a024c4b3048a04341238195009200ac04f8269013b022c040c0bb1c1d01260518503004202042d680d100910256076809d00d712cc033c0a919cd007e0338e0e800f01ac003400b803e002a033c3d9001500e601c800a808b0254022403b8076019a025c0950095030604a80cc804f00ec013407180e2002a003c095000d02f601d8b9680ef00ec03b408b8116002a041c03b0105021601d8084817356b400540b7856a002a05ac09503a502c64f9800a815b025406040ab812a062a04dc03b013502a6a72800a814f404c00540a592fa002a051c0952c45028604a9102813f0254a3d409da872002a04cc0950161025e09f800a8127044c005409181ba002a047c095020d023601d878e811302240054087807635ea03dc03b1899018e01d8ba480ab00ec04a838480a700ec6b740478076354a018c03b17e9005e23e8016805f002c04a808b016e386c03c81d4802b01e47984009801201e47a0400b812a017400580050056036400a881b1642004402384a315ba2c7c0188ae52b5e101c01740478016004403f809500760174083878f2d4a01547454015812a00ec0058011098201fc02e8b1b164a005457a96a50f1e041c0708add15fa2c2c02a821b093e15a41798d8d11b24aec1c1932900ad005601d809500160384251807f215e0364395805d000a2c6c5928b0b06d600bc02882a50416118c00a870b163e2bf457780af051e3e42005c00b03e100b60288268802f02bc13480e28017025458f802d008e02540058016808f025400b96f51642095c01d8095101e10bc0238499164a2bf4440890d10de01440bb4047812a133c0788adc802f025426780f115ba00ec04a805d16362c942778af5002e2b940438047018210245858a0b1216243c48688ab10e221bc4ee816300f6014c58f404780760254259805d16362c942778af50932087c5858395089e131c02384d71212242c80e88ab285627740ca8163082a106403181e52081021e04a8ae51606094448588ab04f9005e04a805d01962c6c00b808d07da025426780f115a240bc0474017812a017426780f1020e021c253957f2df202441ca844f24e243e400b4091812a024425984cf01e2032c047cad5085e023a048c0950966017406583ed1635021e04a805d01962c6c04384b307da025404384b3099e03c40658ad30876023a043c0cb011a025426780f1011e10bc043408f812a017458d8a2715b902362578087812a002c572407b8076129c22d827507ae0c548a3832680a700ec04a8b25099e2bbc02984450e82551450887b6805b025401d8b2500ba2c6c01584470ca200b425984d9121e21c402880af017a0484b528b030e16038a016c09515ca025402e802b005a239c56e402d812a00b40018af4805b00ec04a805d0056111c2678b1b164a0c143bb807b005a1e3c0739035100643947da876711ca5204230407b80760254592805d163613bc56e405b8076016a039c03b2ab501be01081228003000407f406580422aba031c0210429016601d8c9480a700ec0f5404f812a0014078404d8992049a014d3f90055007e00f83a10206200c002818d2e05007e1d08103100600140c68d6917da110434e801f191201340148ecb08a234b2026c3a100b1007e044801e80870414770403f883a018a01cc44709b2243c4868931114a21bc328808b041607e401c883a807b467c5e040318d560674322816d0d360454234806f2d3a208c03240258122014a007c043001e077c55981df007a0254012800f006200fc4b1815a806300c4770403d812a003c770803d0086077c05b82ed0061010e0078001038d00f6007804f025500c678f81e31d8d00960078043014d003e0128021006200ec01e800f1ea100f60128073004218cc39b803d0032361c0da403d84f6038a018c12f038e00c47704025807a009403d8fef009a394c13080a31fc501ee01e807b010e052c116825f1fc9021e051802480f700f4012804d815206aa01ec04d0076025403d8081018200f404d8ff8810300ec087407b809a00ec04a8ee10c0a043c060404d80760254099810f0182026c0264075800a071a022c0452cda040201ec60b0c063b92006c00d007a025a037c3fd02b9019e04a804b018203d403180950126) (ReplayFast.packedGroup 5 0x1400096f500050016000800300ba0014003800928a640d4028805b0b5a140401f80b2801300041819034800f000c8178000800b0084001c003038d00060008005186e000c0008007009e2cfa003c001174e001c02e8001187e13bc05280a9181e22ac020890b06ae57d2002c075000701440018633001a0272001c0010012000c00780d5001a077c0c0800500ba02d46218651001602dc739400b800200146218651001a003c004818103be000c06a805d016a0d64050801e80130044001800f01aa017400580088023000c00893932b5e47bc111800f03be128422581a1072a0f0c0268293017e5282008c0010022310c001800f01aa00340098015002e114400c8063173a2e643a087fd011237fc0398dfa8033000400a8651001e003475e8df9011602240618bf9034e300a00bc001188600540078eb8802b0004001800f01aa0622009c011000612ec007800d09425bc422581a1072a5804af484190aca0b2400994a301123614842401188421124008801380020e5400184a1001e47e4af4856505923022008c4410011003e001807f03be003c0c6800d0022000a007c00d0006003c008c0711c35003e0078011015a000c22581df1ab2427cad780428023003c008807d03be000c2509537001e00546ac910900260d6403480430159004e00781df0156000c25095371ab24424009401580061284a9b800f0022077c1b58d59008a442403e80138002003405b8085011a399c6f881e71d010046030811c801f00440289221023a0034b00812d003201bc007401180a2047400184a103be0044a9b8013013604b43948565095a003a009c2a10c3e003a008c00300a2022c006845724c200d472b400d80a2077cb5782eb04d2004c000800500f5002602b8002800b000c2d980c680070004001807b00a20012003c00100f5000e0018006800b022c13481df002604ac0404003800a000c004803117da014401c4009800a000c5ef400784ae0152002c00500fa001c22384d9121622ac05288d51ad100160008005000e111c46a82690026009c04d943f1885001e0288001186e001413484cd00ee004a002c04711ce021a000c0510002013c0e380050002013c12282690116004c099805d000e1804004800d23ba019401d4009801e012c70d4007800a09a4009805d24c20ab400e80010a020024008800708fe01da008c08b157600940cd84b70066024ca77400982663cf40998014800f04b4394800700f23c02003c12d0e523e4c09687290266013c036800f000e07da000c005000200440048051015a09a4009809b004e022c35581b10172031c01e400980a2004400280010011)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36196 : (runProg 6 (evenMask 217) (s36196,get4 s36196 0) p36196).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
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
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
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
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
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
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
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
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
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
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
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
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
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
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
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
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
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
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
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
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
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
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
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
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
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
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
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
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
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
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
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
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4021 := (m.poolC true [7, 41] [16] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4041 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4113 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4133 := (m.poolC true [13, 22] [16] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4245 := (m.poolC true [14, 61] [16] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4305 := (m.poolC true [19, 61] [16] 0 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4325 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4369 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4545 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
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
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 53] [60] 0 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6295 := (m.poolC false [15, 17] [60] 0 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6307 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [60] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6315 := (m.poolC false [15, 34] [60] 0 0 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6323 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6327 := (m.poolC false [15, 51] [60] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6331 := (m.poolC false [15, 53] [60] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6339 := (m.poolC false [15, 57] [60] 0 0 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 58] [60] 0 0 (by decide))
  have Z6345 := (m.poolC false [15, 63] [12] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6347 := (m.poolC false [15, 63] [60] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6679 := (m.poolC false [53, 57] [60] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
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
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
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
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h16 h24 h60 h62 h64 h80 h88 h103 h104 h106 h124 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u40 := (R u104 Z2030 104)
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u127 (R u109 (R u103 Z2422 103) 109) 127)
  have u49 := Z2488
  have u113 := Z2489
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have u63 := (R u127 Z3211 127)
  have good : Claims4 f s36196 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z2994 u124 124) u126 126),(R Z7842 u64 64),(R u1 Z3 1)⟩,⟨Z599,Z4202,Z599,Z599⟩,⟨Z1393,(R Z5201 u106 106),Z1393,Z1393⟩,⟨Z2189,(R (R Z6764 u16 16) u80 80),Z2189,Z2189⟩⟩,⟨⟨Z146,Z3361,Z146,Z146⟩,⟨Z928,(R (R Z4548 u62 62) u126 126),Z928,Z928⟩,⟨(R u93 Z1485 93),(R (R Z5380 u62 62) u126 126),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2312 45),Z6987,(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨Z294,Z3591,Z294,Z294⟩,⟨(R u93 Z1083 93),(R Z4831 u106 106),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R Z1759 u106 106),(R Z5601 u106 106),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u113 Z2551 113),(R (R Z7416 u16 16) u80 80),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z491,Z3820,Z491,Z491⟩,⟨(R u88 Z1249 88),(R (R Z5019 u62 62) u126 126),(R u88 Z1249 88),(R u88 Z1249 88)⟩,⟨Z1943,(R (R Z5864 u62 62) u126 126),Z1943,Z1943⟩,⟨Z2764,Z7558,Z2764,Z2764⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u60 Z3055 60),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u109 (R u93 Z654 93) 109),(R (R Z4248 u62 62) u126 126),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1413,Z5242,Z1413,Z1413⟩,⟨Z2229,Z6800,Z2229,Z2229⟩⟩,⟨⟨Z176,Z3428,Z176,Z176⟩,⟨Z979,(R Z4652 u106 106),Z979,Z979⟩,⟨(R u93 Z1527 93),Z5443,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2359 109),(R (R Z7077 u16 16) u80 80),(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨Z331,Z3641,Z331,Z331⟩,⟨(R u88 Z1135 88),(R (R Z4892 u62 62) u126 126),(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨Z1815,Z5658,Z1815,Z1815⟩,⟨(R u49 Z2591 49),(R (R Z7444 u16 16) u80 80),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z524,Z3859,Z524,Z524⟩,⟨Z1307,Z5064,Z1307,Z1307⟩,⟨Z1969,(R (R Z6298 u16 16) u80 80),Z1969,Z1969⟩,⟨(R u103 Z2819 103),Z7702,(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u127 Z3242 127),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z721 u80 80),Z4350,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u60 Z1429 60),(R Z5293 u106 106),(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨Z2249,(R Z6847 u64 64),Z2249,Z2249⟩⟩,⟨⟨(R u65 Z221 65),Z3489,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1009,(R (R Z4716 u62 62) u126 126),Z1009,Z1009⟩,⟨(R u127 (R u93 Z1583 93) 127),Z5499,(R u127 (R u93 Z1583 93) 127),(R u127 (R u93 Z1583 93) 127)⟩,⟨(R u104 Z2478 104),(R (R Z7197 u16 16) u80 80),(R u104 Z2478 104),(R u104 Z2478 104)⟩⟩,⟨⟨(R (R (R Z379 u16 16) u24 24) u40 40),Z3712,(R (R (R Z379 u16 16) u24 24) u40 40),(R (R (R Z379 u16 16) u24 24) u40 40)⟩,⟨(R u88 Z1177 88),Z4938,(R u88 Z1177 88),(R u88 Z1177 88)⟩,⟨Z1846,Z5719,Z1846,Z1846⟩,⟨(R u60 Z2646 60),(R (R Z7469 u16 16) u80 80),(R u60 Z2646 60),(R u60 Z2646 60)⟩⟩,⟨⟨Z547,(R (R Z4044 u62 62) u126 126),Z547,Z547⟩,⟨Z1344,Z5104,Z1344,Z1344⟩,⟨(R u104 (R u103 Z2062 103) 104),(R (R Z6341 u16 16) u80 80),(R u104 (R u103 Z2062 103) 104),(R u104 (R u103 Z2062 103) 104)⟩,⟨Z2871,(R Z7732 u64 64),Z2871,Z2871⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3319,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4426,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1462 u124 124),(R (R Z5338 u62 62) u126 126),(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨Z2277,Z6906,Z2277,Z2277⟩⟩,⟨⟨Z264,Z3533,Z264,Z264⟩,⟨(R u88 Z1028 88),(R Z4777 u106 106),(R u88 Z1028 88),(R u88 Z1028 88)⟩,⟨(R u88 Z1643 88),Z5547,(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨(R u113 Z2518 113),(R (R (R Z7306 u16 16) u64 64) u80 80),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z455,Z3762,Z455,Z455⟩,⟨(R u88 Z1233 88),Z4974,(R u88 Z1233 88),(R u88 Z1233 88)⟩,⟨(R u104 Z1862 104),Z5779,(R u104 Z1862 104),(R u104 Z1862 104)⟩,⟨(R u113 Z2708 113),(R (R Z7486 u16 16) u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z567,Z4133,Z567,Z567⟩,⟨Z1368,(R Z5150 u106 106),Z1368,Z1368⟩,⟨(R u45 Z2084 45),Z6542,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u49 Z2895 49),Z7779,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R (R Z2998 u106 106) u124 124) u126 126),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z606,Z4212,Z606,Z606⟩,⟨Z1400,(R (R Z5206 u62 62) u126 126),Z1400,Z1400⟩,⟨Z2203,(R (R Z6782 u16 16) u80 80),Z2203,Z2203⟩⟩,⟨⟨Z158,Z3392,Z158,Z158⟩,⟨Z933,(R (R Z4582 u62 62) u126 126),Z933,Z933⟩,⟨(R u93 Z1490 93),(R (R (R Z5401 u62 62) u106 106) u126 126),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2322 109),Z7028,(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨Z298,Z3614,Z298,Z298⟩,⟨Z1114,Z4844,Z1114,Z1114⟩,⟨(R Z1763 u106 106),(R Z5610 u106 106),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u113 Z2555 113),(R (R Z7420 u16 16) u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z502,Z3825,Z502,Z502⟩,⟨(R u88 Z1253 88),(R Z5036 u106 106),(R u88 Z1253 88),(R u88 Z1253 88)⟩,⟨(R Z1948 u40 40),(R (R Z6042 u16 16) u80 80),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R Z2781 u126 126),Z7583,(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u60 Z3062 60),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z671,Z4275,Z671,Z671⟩,⟨(R u60 Z1417 60),Z5253,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R Z2236 u111 111),Z6812,(R Z2236 u111 111),(R Z2236 u111 111)⟩⟩,⟨⟨Z184,Z3451,Z184,Z184⟩,⟨Z986,(R (R (R Z4668 u62 62) u106 106) u126 126),Z986,Z986⟩,⟨(R u93 Z1532 93),Z5459,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u45 Z2386 45),(R Z7094 u64 64),(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨(R u103 Z341 103),Z3647,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1148,Z4907,Z1148,Z1148⟩,⟨Z1822,Z5674,Z1822,Z1822⟩,⟨(R u113 Z2605 113),(R (R Z7449 u16 16) u80 80),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z530,Z3864,Z530,Z530⟩,⟨Z1321,Z5073,Z1321,Z1321⟩,⟨(R u104 (R u103 Z2007 103) 104),(R (R Z6311 u16 16) u80 80),(R u104 (R u103 Z2007 103) 104),(R u104 (R u103 Z2007 103) 104)⟩,⟨(R u127 (R u103 Z2827 103) 127),Z7716,(R u127 (R u103 Z2827 103) 127),(R u127 (R u103 Z2827 103) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u127 (R (R Z3258 u111 111) u125 125) 127),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z746 u16 16),Z4369,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u60 Z1433 60),(R (R Z5301 u62 62) u126 126),(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨(R u60 Z2254 60),Z6853,(R u60 Z2254 60),(R u60 Z2254 60)⟩⟩,⟨⟨Z244,Z3496,Z244,Z244⟩,⟨(R u88 Z1016 88),Z4739,(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨(R u93 Z1593 93),(R Z5514 u106 106),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2506 113),Z7243,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),Z3718,(R u104 (R u88 Z389 88) 104),(R u104 (R u88 Z389 88) 104)⟩,⟨(R u88 Z1182 88),(R Z4945 u106 106),(R u88 Z1182 88),(R u88 Z1182 88)⟩,⟨(R u104 Z1850 104),(R (R (R Z5736 u62 62) u106 106) u126 126),(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨Z2664,(R (R (R Z7473 u16 16) u64 64) u80 80),Z2664,Z2664⟩⟩,⟨⟨Z554,Z4070,Z554,Z554⟩,⟨Z1348,(R (R Z5113 u62 62) u126 126),Z1348,Z1348⟩,⟨(R u104 (R u103 Z2066 103) 104),(R (R (R Z6346 u16 16) u64 64) u80 80),(R u104 (R u103 Z2066 103) 104),(R u104 (R u103 Z2066 103) 104)⟩,⟨(R u104 (R u88 Z2876 88) 104),Z7738,(R u104 (R u88 Z2876 88) 104),(R u104 (R u88 Z2876 88) 104)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3325,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z895,(R (R Z4463 u62 62) u126 126),Z895,Z895⟩,⟨(R u29 Z1468 29),Z5347,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R (R Z2292 u106 106) u124 124),(R (R Z6932 u16 16) u80 80),(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩⟩,⟨⟨Z275,Z3540,Z275,Z275⟩,⟨(R u88 Z1033 88),Z4788,(R u88 Z1033 88),(R u88 Z1033 88)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5566 u106 106),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2523 49),(R (R Z7400 u16 16) u80 80),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z469,Z3767,Z469,Z469⟩,⟨(R u88 Z1237 88),Z4981,(R u88 Z1237 88),(R u88 Z1237 88)⟩,⟨Z1871,(R (R (R Z5800 u62 62) u106 106) u126 126),Z1871,Z1871⟩,⟨(R Z2731 u125 125),Z7495,(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨Z574,Z4150,Z574,Z574⟩,⟨Z1380,(R (R Z5163 u62 62) u126 126),Z1380,Z1380⟩,⟨(R u109 Z2121 109),Z6630,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u113 Z2928 113),(R Z7796 u64 64),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z3025 u63 63),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z613 u80 80),(R Z4226 u106 106),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1404,Z5223,Z1404,Z1404⟩,⟨Z2212,(R (R Z6787 u16 16) u80 80),Z2212,Z2212⟩⟩,⟨⟨Z162,Z3397,Z162,Z162⟩,⟨Z953,(R Z4595 u106 106),Z953,Z953⟩,⟨(R (R u93 Z1499 93) u125 125),Z5408,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨Z2329,(R Z7067 u64 64),Z2329,Z2329⟩⟩,⟨⟨Z305,Z3618,Z305,Z305⟩,⟨(R Z1119 u24 24),(R (R Z4857 u62 62) u126 126),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨(R Z1788 u39 39),(R Z5633 u106 106),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2574,(R (R Z7435 u16 16) u80 80),Z2574,Z2574⟩⟩,⟨⟨(R Z510 u106 106),Z3831,(R Z510 u106 106),(R Z510 u106 106)⟩,⟨(R u29 Z1266 29),Z5043,(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨Z1957,(R (R Z6174 u16 16) u80 80),Z1957,Z1957⟩,⟨(R Z2786 u126 126),Z7591,(R Z2786 u126 126),(R Z2786 u126 126)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u60 Z3072 60),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z694 u16 16),(R (R Z4305 u62 62) u126 126),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1421,(R Z5261 u106 106),Z1421,Z1421⟩,⟨(R Z2241 u111 111),Z6834,(R Z2241 u111 111),(R Z2241 u111 111)⟩⟩,⟨⟨Z189,Z3456,Z189,Z189⟩,⟨Z992,(R (R Z4687 u62 62) u126 126),Z992,Z992⟩,⟨(R u29 Z1555 29),(R Z5474 u106 106),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R (R Z2457 u16 16) u40 40),(R Z7157 u64 64),(R (R Z2457 u16 16) u40 40),(R (R Z2457 u16 16) u40 40)⟩⟩,⟨⟨(R u103 Z345 103),Z3656,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1166,(R (R Z4919 u62 62) u126 126),Z1166,Z1166⟩,⟨Z1832,Z5694,Z1832,Z1832⟩,⟨(R u113 Z2615 113),(R (R Z7454 u16 16) u80 80),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z536,Z3881,Z536,Z536⟩,⟨Z1328,Z5079,Z1328,Z1328⟩,⟨(R u103 Z2019 103),(R (R Z6322 u16 16) u80 80),(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨Z2840,Z7721,Z2840,Z2840⟩⟩⟩,⟨⟨⟨Z87,(R u127 (R (R Z3263 u111 111) u125 125) 127),Z87,Z87⟩,⟨(R Z771 u80 80),Z4381,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1444,Z5318,Z1444,Z1444⟩,⟨(R u60 Z2258 60),Z6866,(R u60 Z2258 60),(R u60 Z2258 60)⟩⟩,⟨⟨Z255,Z3505,Z255,Z255⟩,⟨(R u88 Z1020 88),Z4751,(R u88 Z1020 88),(R u88 Z1020 88)⟩,⟨(R (R Z1627 u16 16) u24 24),Z5522,(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u113 Z2510 113),(R (R Z7297 u16 16) u80 80),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u104 (R u88 Z398 88) 104),Z3733,(R u104 (R u88 Z398 88) 104),(R u104 (R u88 Z398 88) 104)⟩,⟨Z1190,(R (R Z4950 u62 62) u126 126),Z1190,Z1190⟩,⟨Z1854,(R (R Z5745 u62 62) u126 126),Z1854,Z1854⟩,⟨(R Z2675 u124 124),(R (R (R Z7478 u16 16) u64 64) u80 80),(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨Z558,(R Z4095 u106 106),Z558,Z558⟩,⟨Z1354,Z5123,Z1354,Z1354⟩,⟨(R u104 Z2070 104),Z6374,(R u104 Z2070 104),(R u104 Z2070 104)⟩,⟨(R u104 Z2880 104),Z7751,(R u104 Z2880 104),(R u104 Z2880 104)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3335,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z907,(R (R Z4506 u62 62) u126 126),Z907,Z907⟩,⟨(R u29 Z1472 29),(R (R Z5361 u62 62) u126 126),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u45 Z2298 45),(R (R Z6937 u16 16) u80 80),(R u45 Z2298 45),(R u45 Z2298 45)⟩⟩,⟨⟨Z283,Z3570,Z283,Z283⟩,⟨Z1042,Z4801,Z1042,Z1042⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5579 u62 62) u126 126),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2527 49),(R (R Z7406 u16 16) u80 80),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z477,Z3794,Z477,Z477⟩,⟨(R u88 Z1241 88),Z4997,(R u88 Z1241 88),(R u88 Z1241 88)⟩,⟨(R u109 (R u103 Z1899 103) 109),(R Z5838 u106 106),(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨Z2744,Z7517,Z2744,Z2744⟩⟩,⟨⟨Z581,Z4166,Z581,Z581⟩,⟨Z1384,Z5183,Z1384,Z1384⟩,⟨Z2151,Z6726,Z2151,Z2151⟩,⟨Z2946,Z7824,Z2946,Z2946⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u127 Z3043 127),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z617 u80 80),Z4240,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨Z1409,Z5231,Z1409,Z1409⟩,⟨Z2219,(R (R Z6791 u16 16) u80 80),Z2219,Z2219⟩⟩,⟨⟨Z166,Z3417,Z166,Z166⟩,⟨Z960,(R (R Z4614 u62 62) u126 126),Z960,Z960⟩,⟨(R u29 Z1503 29),(R (R Z5429 u62 62) u126 126),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u45 Z2334 45),(R (R Z7072 u16 16) u80 80),(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨(R Z323 u39 39),Z3633,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨(R u88 Z1125 88),Z4871,(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨(R u103 Z1798 103),(R (R Z5648 u62 62) u126 126),(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u49 Z2587 49),(R (R Z7440 u16 16) u80 80),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z515,Z3841,Z515,Z515⟩,⟨(R u93 Z1287 93),Z5057,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u104 Z1964 104),Z6222,(R u104 Z1964 104),(R u104 Z1964 104)⟩,⟨(R (R Z2808 u39 39) u63 63),Z7618,(R (R Z2808 u39 39) u63 63),(R (R Z2808 u39 39) u63 63)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R u60 Z3077 60) u64 64),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z715,Z4318,Z715,Z715⟩,⟨Z1425,(R Z5270 u106 106),Z1425,Z1425⟩,⟨(R u60 Z2245 60),Z6841,(R u60 Z2245 60),(R u60 Z2245 60)⟩⟩,⟨⟨Z193,Z3463,Z193,Z193⟩,⟨Z999,(R (R Z4703 u62 62) u126 126),Z999,Z999⟩,⟨(R u29 Z1567 29),(R Z5488 u106 106),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R (R (R Z2461 u16 16) u40 40) u64 64),(R (R Z7191 u16 16) u80 80),(R (R (R Z2461 u16 16) u40 40) u64 64),(R (R (R Z2461 u16 16) u40 40) u64 64)⟩⟩,⟨⟨Z354,Z3675,Z354,Z354⟩,⟨(R Z1171 u24 24),Z4927,(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨(R Z1839 u40 40),(R Z5710 u106 106),(R Z1839 u40 40),(R Z1839 u40 40)⟩,⟨(R u60 Z2633 60),(R (R Z7458 u16 16) u80 80),(R u60 Z2633 60),(R u60 Z2633 60)⟩⟩,⟨⟨Z543,Z4028,Z543,Z543⟩,⟨Z1335,Z5097,Z1335,Z1335⟩,⟨(R u104 (R u103 Z2058 103) 104),(R (R Z6330 u16 16) u80 80),(R u104 (R u103 Z2058 103) 104),(R u104 (R u103 Z2058 103) 104)⟩,⟨(R (R (R Z2866 u24 24) u40 40) u64 64),Z7727,(R (R (R Z2866 u24 24) u40 40) u64 64),(R (R (R Z2866 u24 24) u40 40) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3310,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u49 (R u1 Z840 1) 49),(R (R Z4414 u62 62) u126 126),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1451,Z5329,Z1451,Z1451⟩,⟨(R u60 Z2262 60),(R Z6880 u64 64),(R u60 Z2262 60),(R u60 Z2262 60)⟩⟩,⟨⟨Z260,Z3527,Z260,Z260⟩,⟨Z1024,(R Z4761 u106 106),Z1024,Z1024⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),Z5533,(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2514 113),(R (R Z7302 u16 16) u80 80),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u65 Z441 65),Z3758,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u88 Z1229 88),Z4962,(R u88 Z1229 88),(R u88 Z1229 88)⟩,⟨Z1858,(R Z5769 u106 106),Z1858,Z1858⟩,⟨(R Z2679 u124 124),(R (R (R Z7482 u16 16) u64 64) u80 80),(R Z2679 u124 124),(R Z2679 u124 124)⟩⟩,⟨⟨Z562,(R (R Z4115 u62 62) u126 126),Z562,Z562⟩,⟨Z1358,(R (R Z5136 u62 62) u126 126),Z1358,Z1358⟩,⟨(R u104 Z2075 104),Z6422,(R u104 Z2075 104),(R u104 Z2075 104)⟩,⟨(R u88 Z2884 88),(R Z7767 u64 64),(R u88 Z2884 88),(R u88 Z2884 88)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3351,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z923,Z4518,Z923,Z923⟩,⟨(R u29 Z1476 29),Z5373,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u45 Z2303 45),(R (R Z6943 u16 16) u80 80),(R u45 Z2303 45),(R u45 Z2303 45)⟩⟩,⟨⟨Z290,Z3577,Z290,Z290⟩,⟨(R u93 Z1070 93),(R Z4819 u106 106),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1723,(R Z5591 u106 106),Z1723,Z1723⟩,⟨(R u49 Z2531 49),(R (R (R Z7410 u16 16) u64 64) u80 80),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z483,Z3811,Z483,Z483⟩,⟨(R u88 Z1245 88),Z5007,(R u88 Z1245 88),(R u88 Z1245 88)⟩,⟨(R u109 (R u103 Z1912 103) 109),(R (R (R Z5845 u62 62) u106 106) u126 126),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2753,Z7549,Z2753,Z2753⟩⟩,⟨⟨(R Z591 u16 16),(R (R Z4184 u62 62) u126 126),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1389,Z5195,Z1389,Z1389⟩,⟨Z2158,(R (R Z6749 u16 16) u80 80),Z2158,Z2158⟩,⟨(R u60 Z2960 60),(R Z7832 u64 64),(R u60 Z2960 60),(R u60 Z2960 60)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R (R Z2995 u106 106) u124 124) u126 126),(R Z7847 u64 64),(R u1 Z4 1)⟩,⟨Z600,Z4206,Z600,Z600⟩,⟨Z1394,Z5202,Z1394,Z1394⟩,⟨Z2197,Z6774,Z2197,Z2197⟩⟩,⟨⟨Z147,Z3372,Z147,Z147⟩,⟨Z930,Z4555,Z930,Z930⟩,⟨(R u93 Z1486 93),Z5384,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2314 109),(R Z6991 u64 64),(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨Z295,Z3594,Z295,Z295⟩,⟨Z1091,(R (R Z4836 u62 62) u126 126),Z1091,Z1091⟩,⟨(R Z1760 u106 106),Z5602,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u113 Z2552 113),(R (R Z7417 u16 16) u80 80),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z496,Z3821,Z496,Z496⟩,⟨(R u88 Z1250 88),Z5023,(R u88 Z1250 88),(R u88 Z1250 88)⟩,⟨(R Z1945 u40 40),(R (R Z5970 u16 16) u80 80),(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨Z2770,(R Z7560 u64 64),Z2770,Z2770⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u60 Z3056 60),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u109 (R u93 Z660 93) 109),Z4254,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1414,(R (R Z5245 u62 62) u126 126),Z1414,Z1414⟩,⟨Z2230,Z6801,Z2230,Z2230⟩⟩,⟨⟨Z178,Z3432,Z178,Z178⟩,⟨Z983,(R Z4656 u106 106),Z983,Z983⟩,⟨(R u93 Z1528 93),(R (R Z5452 u62 62) u126 126),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2364 109),(R (R Z7079 u16 16) u80 80),(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨Z334,Z3642,Z334,Z334⟩,⟨(R u88 Z1137 88),(R (R Z4896 u62 62) u126 126),(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨Z1818,Z5659,Z1818,Z1818⟩,⟨(R u113 Z2602 113),(R (R Z7446 u16 16) u80 80),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z525,Z3860,Z525,Z525⟩,⟨Z1309,Z5068,Z1309,Z1309⟩,⟨Z1975,(R (R Z6306 u16 16) u80 80),Z1975,Z1975⟩,⟨(R u127 (R u103 Z2821 103) 127),(R Z7704 u64 64),(R u127 (R u103 Z2821 103) 127),(R u127 (R u103 Z2821 103) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u127 Z3244 127),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z722,(R (R Z4362 u62 62) u126 126),Z722,Z722⟩,⟨Z1430,(R (R (R Z5296 u62 62) u106 106) u126 126),Z1430,Z1430⟩,⟨(R u60 Z2250 60),Z6849,(R u60 Z2250 60),(R u60 Z2250 60)⟩⟩,⟨⟨(R u65 Z226 65),Z3491,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1010 u24 24),Z4733,(R Z1010 u24 24),(R Z1010 u24 24)⟩,⟨(R u93 Z1590 93),(R (R Z5501 u62 62) u126 126),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R (R Z2484 u80 80) u111 111),(R (R Z7199 u16 16) u80 80),(R (R Z2484 u80 80) u111 111),(R (R Z2484 u80 80) u111 111)⟩⟩,⟨⟨Z380,Z3713,Z380,Z380⟩,⟨(R u88 Z1179 88),Z4939,(R u88 Z1179 88),(R u88 Z1179 88)⟩,⟨Z1847,(R (R Z5723 u62 62) u126 126),Z1847,Z1847⟩,⟨Z2647,(R (R Z7470 u16 16) u80 80),Z2647,Z2647⟩⟩,⟨⟨Z548,Z4050,Z548,Z548⟩,⟨Z1345,Z5105,Z1345,Z1345⟩,⟨(R u104 (R u103 Z2063 103) 104),(R (R Z6342 u16 16) u80 80),(R u104 (R u103 Z2063 103) 104),(R u104 (R u103 Z2063 103) 104)⟩,⟨(R u88 Z2873 88),Z7734,(R u88 Z2873 88),(R u88 Z2873 88)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3320,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4434,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1463 u124 124),Z5340,(R Z1463 u124 124),(R Z1463 u124 124)⟩,⟨Z2286,Z6911,Z2286,Z2286⟩⟩,⟨⟨Z265,Z3536,Z265,Z265⟩,⟨Z1029,Z4779,Z1029,Z1029⟩,⟨(R u88 Z1647 88),(R (R Z5549 u62 62) u126 126),(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R u113 Z2519 113),(R Z7369 u64 64),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z459,Z3763,Z459,Z459⟩,⟨(R u88 Z1234 88),(R (R Z4977 u62 62) u126 126),(R u88 Z1234 88),(R u88 Z1234 88)⟩,⟨(R u104 Z1863 104),(R (R Z5781 u62 62) u126 126),(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨(R u113 Z2713 113),(R (R (R Z7487 u16 16) u64 64) u80 80),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z568,Z4134,Z568,Z568⟩,⟨Z1369,(R (R Z5155 u62 62) u126 126),Z1369,Z1369⟩,⟨(R u45 Z2089 45),Z6546,(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨(R u49 Z2902 49),(R Z7781 u64 64),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z2999,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z607,Z4216,Z607,Z607⟩,⟨Z1401,Z5213,Z1401,Z1401⟩,⟨Z2209,(R (R Z6783 u16 16) u80 80),Z2209,Z2209⟩⟩,⟨⟨Z159,Z3393,Z159,Z159⟩,⟨Z934,(R (R Z4583 u62 62) u126 126),Z934,Z934⟩,⟨(R u93 Z1491 93),Z5403,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2324 109),(R Z7030 u64 64),(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨Z299,Z3615,Z299,Z299⟩,⟨(R Z1116 u24 24),(R (R Z4847 u62 62) u126 126),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1765,(R (R Z5615 u62 62) u126 126),Z1765,Z1765⟩,⟨(R u113 Z2556 113),(R (R Z7421 u16 16) u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R Z507 u106 106),Z3826,(R Z507 u106 106),(R Z507 u106 106)⟩,⟨Z1254,(R Z5037 u106 106),Z1254,Z1254⟩,⟨(R Z1950 u40 40),(R (R Z6043 u16 16) u80 80),(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R Z2782 u126 126),Z7584,(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u60 Z3066 60),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z688,Z4278,Z688,Z688⟩,⟨Z1418,(R (R Z5256 u62 62) u126 126),Z1418,Z1418⟩,⟨(R Z2237 u111 111),Z6813,(R Z2237 u111 111),(R Z2237 u111 111)⟩⟩,⟨⟨Z185,Z3452,Z185,Z185⟩,⟨Z988,Z4674,Z988,Z988⟩,⟨(R u93 Z1534 93),Z5460,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u45 Z2395 45),(R Z7127 u64 64),(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨(R u103 Z342 103),Z3649,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1160,Z4911,Z1160,Z1160⟩,⟨Z1826,(R (R Z5678 u62 62) u126 126),Z1826,Z1826⟩,⟨(R u113 Z2612 113),(R (R Z7450 u16 16) u80 80),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z531,Z3866,Z531,Z531⟩,⟨Z1322,Z5074,Z1322,Z1322⟩,⟨(R u104 (R u103 Z2009 103) 104),(R (R Z6314 u16 16) u80 80),(R u104 (R u103 Z2009 103) 104),(R u104 (R u103 Z2009 103) 104)⟩,⟨(R u127 (R u103 Z2830 103) 127),(R Z7717 u64 64),(R u127 (R u103 Z2830 103) 127),(R u127 (R u103 Z2830 103) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u127 (R Z3259 u125 125) 127),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z747 u16 16),Z4370,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1440,(R (R Z5305 u62 62) u126 126),Z1440,Z1440⟩,⟨Z2255,(R Z6855 u64 64),Z2255,Z2255⟩⟩,⟨⟨Z247,Z3498,Z247,Z247⟩,⟨Z1017,Z4740,Z1017,Z1017⟩,⟨(R u127 (R u93 Z1594 93) 127),Z5516,(R u127 (R u93 Z1594 93) 127),(R u127 (R u93 Z1594 93) 127)⟩,⟨(R u113 Z2507 113),Z7245,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u88 Z391 88),Z3719,(R u88 Z391 88),(R u88 Z391 88)⟩,⟨(R u88 Z1183 88),Z4946,(R u88 Z1183 88),(R u88 Z1183 88)⟩,⟨(R u104 Z1851 104),Z5738,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨Z2667,(R (R Z7474 u16 16) u80 80),Z2667,Z2667⟩⟩,⟨⟨Z555,Z4080,Z555,Z555⟩,⟨Z1349,Z5115,Z1349,Z1349⟩,⟨(R u104 Z2067 104),(R (R (R Z6347 u16 16) u64 64) u80 80),(R u104 Z2067 104),(R u104 Z2067 104)⟩,⟨Z2877,(R Z7740 u64 64),Z2877,Z2877⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3327,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z904,(R (R Z4464 u62 62) u126 126),Z904,Z904⟩,⟨(R u29 Z1469 29),(R (R Z5350 u62 62) u126 126),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R Z2293 u124 124),(R (R Z6933 u16 16) u80 80),(R Z2293 u124 124),(R Z2293 u124 124)⟩⟩,⟨⟨Z276,Z3564,Z276,Z276⟩,⟨(R u88 Z1034 88),Z4794,(R u88 Z1034 88),(R u88 Z1034 88)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5568 u106 106),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2524 49),(R (R Z7402 u16 16) u80 80),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z471,Z3773,Z471,Z471⟩,⟨(R u88 Z1238 88),Z4986,(R u88 Z1238 88),(R u88 Z1238 88)⟩,⟨(R u45 Z1879 45),(R (R Z5805 u62 62) u126 126),(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨Z2734,Z7496,Z2734,Z2734⟩⟩,⟨⟨Z575,Z4152,Z575,Z575⟩,⟨Z1381,(R Z5173 u106 106),Z1381,Z1381⟩,⟨(R u109 Z2122 109),Z6679,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u113 Z2933 113),Z7820,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u127 Z3037 127),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z614 u80 80),(R Z4227 u106 106),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1406,Z5225,Z1406,Z1406⟩,⟨Z2214,(R (R Z6788 u16 16) u80 80),Z2214,Z2214⟩⟩,⟨⟨Z163,Z3399,Z163,Z163⟩,⟨Z957,(R Z4596 u106 106),Z957,Z957⟩,⟨Z1500,(R (R Z5410 u62 62) u126 126),Z1500,Z1500⟩,⟨(R u45 Z2330 45),(R (R Z7068 u16 16) u80 80),(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨Z308,Z3619,Z308,Z308⟩,⟨(R Z1121 u24 24),(R Z4861 u106 106),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1789,(R (R (R Z5636 u62 62) u106 106) u126 126),Z1789,Z1789⟩,⟨(R u49 Z2576 49),(R (R Z7437 u16 16) u80 80),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R Z511 u106 106),Z3832,(R Z511 u106 106),(R Z511 u106 106)⟩,⟨(R u29 Z1267 29),(R (R Z5045 u62 62) u126 126),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R u104 Z1961 104),Z6178,(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨Z2787,(R Z7596 u64 64),Z2787,Z2787⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R u60 Z3073 60) u64 64),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z695 u16 16),(R (R Z4306 u62 62) u126 126),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u60 Z1422 60),Z5262,(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨Z2242,Z6836,Z2242,Z2242⟩⟩,⟨⟨Z190,Z3458,Z190,Z190⟩,⟨Z993,(R (R Z4688 u62 62) u126 126),Z993,Z993⟩,⟨(R u29 Z1556 29),Z5475,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R (R Z2458 u16 16) u64 64),Z7164,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩⟩,⟨⟨(R u103 Z346 103),Z3668,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1167,Z4921,Z1167,Z1167⟩,⟨Z1833,(R (R Z5696 u62 62) u126 126),Z1833,Z1833⟩,⟨(R u113 Z2616 113),(R (R Z7455 u16 16) u80 80),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z539,Z4002,Z539,Z539⟩,⟨Z1329,Z5083,Z1329,Z1329⟩,⟨(R u103 Z2022 103),(R (R Z6323 u16 16) u80 80),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2841,(R Z7722 u64 64),Z2841,Z2841⟩⟩⟩,⟨⟨⟨Z88,(R u127 Z3298 127),Z88,Z88⟩,⟨(R (R Z772 u80 80) u111 111),Z4386,(R (R Z772 u80 80) u111 111),(R (R Z772 u80 80) u111 111)⟩,⟨Z1445,Z5321,Z1445,Z1445⟩,⟨(R u60 Z2259 60),(R Z6868 u64 64),(R u60 Z2259 60),(R u60 Z2259 60)⟩⟩,⟨⟨Z257,Z3506,Z257,Z257⟩,⟨(R u88 Z1021 88),Z4755,(R u88 Z1021 88),(R u88 Z1021 88)⟩,⟨(R (R Z1628 u24 24) u64 64),Z5527,(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u113 Z2511 113),(R (R Z7298 u16 16) u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u1 Z408 1),Z3735,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1193,Z4953,Z1193,Z1193⟩,⟨(R u104 Z1855 104),(R (R Z5748 u62 62) u126 126),(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨(R Z2676 u124 124),(R (R Z7479 u16 16) u80 80),(R Z2676 u124 124),(R Z2676 u124 124)⟩⟩,⟨⟨Z559,(R Z4096 u106 106),Z559,Z559⟩,⟨Z1355,(R (R Z5125 u62 62) u126 126),Z1355,Z1355⟩,⟨(R u104 Z2071 104),Z6390,(R u104 Z2071 104),(R u104 Z2071 104)⟩,⟨(R u88 Z2881 88),(R Z7753 u64 64),(R u88 Z2881 88),(R u88 Z2881 88)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3337,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z908,(R (R Z4507 u62 62) u126 126),Z908,Z908⟩,⟨(R u29 Z1473 29),Z5367,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2299 45),(R (R Z6939 u16 16) u80 80),(R u45 Z2299 45),(R u45 Z2299 45)⟩⟩,⟨⟨Z284,Z3572,Z284,Z284⟩,⟨(R u29 Z1044 29),(R Z4806 u106 106),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5582 u62 62) u126 126),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2528 49),(R (R Z7407 u16 16) u80 80),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z478,Z3799,Z478,Z478⟩,⟨(R u88 Z1242 88),(R (R Z5000 u62 62) u126 126),(R u88 Z1242 88),(R u88 Z1242 88)⟩,⟨(R u109 Z1905 109),(R Z5839 u106 106),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2746,Z7519,Z2746,Z2746⟩⟩,⟨⟨Z585,Z4174,Z585,Z585⟩,⟨Z1385,(R (R Z5185 u62 62) u126 126),Z1385,Z1385⟩,⟨Z2152,(R (R Z6733 u16 16) u80 80),Z2152,Z2152⟩,⟨(R u60 Z2949 60),(R Z7826 u64 64),(R u60 Z2949 60),(R u60 Z2949 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u127 Z3044 127),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u45 (R u29 Z628 29) 45),(R (R Z4245 u62 62) u126 126),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1410,(R (R Z5233 u62 62) u126 126),Z1410,Z1410⟩,⟨Z2223,(R (R (R Z6792 u16 16) u64 64) u80 80),Z2223,Z2223⟩⟩,⟨⟨Z167,Z3422,Z167,Z167⟩,⟨Z962,(R (R Z4615 u62 62) u126 126),Z962,Z962⟩,⟨(R u29 Z1505 29),Z5434,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2336 45),(R (R Z7073 u16 16) u80 80),(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨Z328,Z3635,Z328,Z328⟩,⟨(R u88 Z1132 88),(R (R Z4874 u62 62) u126 126),(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨Z1800,Z5653,Z1800,Z1800⟩,⟨(R u49 Z2588 49),(R (R Z7441 u16 16) u80 80),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z518,Z3854,Z518,Z518⟩,⟨(R u93 Z1292 93),Z5058,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u104 Z1965 104),(R (R Z6234 u16 16) u80 80),(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨(R Z2810 u39 39),(R Z7622 u64 64),(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R u60 Z3078 60) u64 64),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z718 u80 80),Z4325,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u60 Z1426 60),(R (R Z5275 u62 62) u126 126),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨Z2246,Z6842,Z2246,Z2246⟩⟩,⟨⟨Z194,Z3464,Z194,Z194⟩,⟨Z1003,(R (R Z4704 u62 62) u126 126),Z1003,Z1003⟩,⟨(R u93 Z1580 93),(R Z5489 u106 106),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u104 Z2472 104),(R (R Z7192 u16 16) u80 80),(R u104 Z2472 104),(R u104 Z2472 104)⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z3677,(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨(R Z1172 u24 24),(R Z4930 u106 106),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R Z1840 u40 40),Z5712,(R Z1840 u40 40),(R Z1840 u40 40)⟩,⟨(R u60 Z2637 60),(R (R Z7459 u16 16) u80 80),(R u60 Z2637 60),(R u60 Z2637 60)⟩⟩,⟨⟨Z544,(R (R Z4041 u62 62) u126 126),Z544,Z544⟩,⟨Z1336,Z5098,Z1336,Z1336⟩,⟨(R u104 (R u103 Z2059 103) 104),(R (R Z6331 u16 16) u80 80),(R u104 (R u103 Z2059 103) 104),(R u104 (R u103 Z2059 103) 104)⟩,⟨Z2867,(R Z7729 u64 64),Z2867,Z2867⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z3316 u124 124) u126 126),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u49 (R u1 Z846 1) 49),(R (R Z4415 u62 62) u126 126),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1453,Z5330,Z1453,Z1453⟩,⟨Z2264,(R Z6882 u64 64),Z2264,Z2264⟩⟩,⟨⟨Z261,Z3528,Z261,Z261⟩,⟨Z1025,Z4763,Z1025,Z1025⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),(R Z5535 u106 106),(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2515 113),(R (R Z7303 u16 16) u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u65 Z446 65),Z3759,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u88 Z1230 88),(R (R Z4964 u62 62) u126 126),(R u88 Z1230 88),(R u88 Z1230 88)⟩,⟨Z1859,(R Z5770 u106 106),Z1859,Z1859⟩,⟨(R Z2680 u124 124),(R (R Z7483 u16 16) u80 80),(R Z2680 u124 124),(R Z2680 u124 124)⟩⟩,⟨⟨Z563,(R (R Z4116 u62 62) u126 126),Z563,Z563⟩,⟨Z1359,(R Z5141 u106 106),Z1359,Z1359⟩,⟨(R u104 Z2076 104),Z6426,(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R u104 (R u88 Z2885 88) 104),(R Z7768 u64 64),(R u104 (R u88 Z2885 88) 104),(R u104 (R u88 Z2885 88) 104)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3352,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z924,(R (R Z4545 u62 62) u126 126),Z924,Z924⟩,⟨(R u29 Z1477 29),(R Z5375 u106 106),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2304 45),(R (R Z6944 u16 16) u80 80),(R u45 Z2304 45),(R u45 Z2304 45)⟩⟩,⟨⟨Z291,Z3578,Z291,Z291⟩,⟨(R u93 Z1076 93),Z4821,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1735,Z5593,Z1735,Z1735⟩,⟨(R u49 Z2532 49),(R (R Z7412 u16 16) u80 80),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z485,Z3813,Z485,Z485⟩,⟨(R u88 Z1246 88),(R (R Z5010 u62 62) u126 126),(R u88 Z1246 88),(R u88 Z1246 88)⟩,⟨Z1924,(R (R (R Z5848 u62 62) u106 106) u126 126),Z1924,Z1924⟩,⟨(R Z2755 u62 62),(R Z7551 u64 64),(R Z2755 u62 62),(R Z2755 u62 62)⟩⟩,⟨⟨Z593,Z4190,Z593,Z593⟩,⟨Z1390,Z5196,Z1390,Z1390⟩,⟨Z2159,Z6758,Z2159,Z2159⟩,⟨(R u60 Z2961 60),Z7834,(R u60 Z2961 60),(R u60 Z2961 60)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z2996 u106 106) u124 124),(R Z7852 u64 64),(R u1 Z5 1)⟩,⟨Z601,Z4208,Z601,Z601⟩,⟨Z1395,Z5203,Z1395,Z1395⟩,⟨Z2198,(R (R Z6779 u16 16) u80 80),Z2198,Z2198⟩⟩,⟨⟨Z148,Z3375,Z148,Z148⟩,⟨Z931,Z4568,Z931,Z931⟩,⟨(R u93 Z1487 93),(R (R Z5388 u62 62) u126 126),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2315 109),(R Z7021 u64 64),(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨Z296,Z3596,Z296,Z296⟩,⟨Z1095,Z4838,Z1095,Z1095⟩,⟨Z1761,Z5603,Z1761,Z1761⟩,⟨(R u113 Z2553 113),(R (R Z7418 u16 16) u80 80),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z497,Z3823,Z497,Z497⟩,⟨(R u88 Z1251 88),Z5025,(R u88 Z1251 88),(R u88 Z1251 88)⟩,⟨(R Z1946 u40 40),Z5986,(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨Z2773,(R Z7565 u64 64),Z2773,Z2773⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u60 Z3060 60),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u109 (R u93 Z663 93) 109),Z4270,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1415,Z5247,Z1415,Z1415⟩,⟨Z2231,(R Z6805 u64 64),Z2231,Z2231⟩⟩,⟨⟨Z181,Z3434,Z181,Z181⟩,⟨Z984,(R (R (R Z4666 u62 62) u106 106) u126 126),Z984,Z984⟩,⟨(R u93 Z1529 93),Z5455,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R (R Z2381 u106 106) u126 126),(R (R Z7080 u16 16) u80 80),(R (R Z2381 u106 106) u126 126),(R (R Z2381 u106 106) u126 126)⟩⟩,⟨⟨(R u103 Z335 103),Z3644,(R u103 Z335 103),(R u103 Z335 103)⟩,⟨Z1140,(R (R Z4899 u62 62) u126 126),Z1140,Z1140⟩,⟨Z1820,(R (R Z5661 u62 62) u126 126),Z1820,Z1820⟩,⟨(R u113 Z2603 113),(R (R Z7447 u16 16) u80 80),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z528,Z3861,Z528,Z528⟩,⟨Z1315,Z5069,Z1315,Z1315⟩,⟨(R u104 (R u103 Z2004 103) 104),(R (R Z6307 u16 16) u80 80),(R u104 (R u103 Z2004 103) 104),(R u104 (R u103 Z2004 103) 104)⟩,⟨(R u127 Z2822 127),Z7712,(R u127 Z2822 127),(R u127 Z2822 127)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R u127 Z3246 127),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z724,(R (R Z4363 u62 62) u126 126),Z724,Z724⟩,⟨(R u60 Z1431 60),Z5298,(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R u60 Z2252 60),Z6850,(R u60 Z2252 60),(R u60 Z2252 60)⟩⟩,⟨⟨(R u65 Z227 65),Z3493,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1014 u24 24),Z4735,(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨(R u93 Z1591 93),(R (R Z5504 u62 62) u126 126),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2490 49),(R (R Z7200 u16 16) u80 80),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R u88 Z382 88),Z3715,(R u88 Z382 88),(R u88 Z382 88)⟩,⟨(R u88 Z1180 88),Z4941,(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨Z1848,(R Z5732 u106 106),Z1848,Z1848⟩,⟨(R u60 Z2648 60),(R (R Z7471 u16 16) u80 80),(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨Z550,Z4062,Z550,Z550⟩,⟨Z1346,Z5106,Z1346,Z1346⟩,⟨(R u104 (R u103 Z2064 103) 104),(R (R Z6343 u16 16) u80 80),(R u104 (R u103 Z2064 103) 104),(R u104 (R u103 Z2064 103) 104)⟩,⟨(R u104 Z2874 104),Z7735,(R u104 Z2874 104),(R u104 Z2874 104)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3321,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z883,(R Z4442 u106 106),Z883,Z883⟩,⟨(R Z1464 u124 124),Z5341,(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨(R (R Z2289 u106 106) u124 124),(R (R Z6917 u16 16) u80 80),(R (R Z2289 u106 106) u124 124),(R (R Z2289 u106 106) u124 124)⟩⟩,⟨⟨Z267,Z3538,Z267,Z267⟩,⟨Z1030,(R (R Z4782 u62 62) u126 126),Z1030,Z1030⟩,⟨(R u88 Z1650 88),(R Z5552 u106 106),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u113 Z2521 113),(R Z7382 u64 64),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z465,Z3764,Z465,Z465⟩,⟨(R u88 Z1235 88),Z4979,(R u88 Z1235 88),(R u88 Z1235 88)⟩,⟨Z1864,(R (R Z5784 u62 62) u126 126),Z1864,Z1864⟩,⟨(R u113 Z2714 113),(R (R (R Z7488 u16 16) u64 64) u80 80),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z569,Z4138,Z569,Z569⟩,⟨Z1370,Z5160,Z1370,Z1370⟩,⟨(R u45 Z2090 45),Z6574,(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨Z2916,(R Z7786 u64 64),Z2916,Z2916⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u60 Z3003 60),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z611,Z4218,Z611,Z611⟩,⟨Z1402,Z5218,Z1402,Z1402⟩,⟨Z2210,(R (R Z6784 u16 16) u80 80),Z2210,Z2210⟩⟩,⟨⟨Z160,Z3394,Z160,Z160⟩,⟨Z936,(R (R Z4584 u62 62) u126 126),Z936,Z936⟩,⟨(R u93 Z1493 93),Z5404,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2326 109),(R (R Z7038 u16 16) u80 80),(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨Z300,Z3616,Z300,Z300⟩,⟨(R Z1117 u24 24),(R Z4852 u106 106),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨(R Z1786 u39 39),Z5620,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u113 Z2557 113),(R (R (R Z7422 u16 16) u64 64) u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R Z508 u106 106),Z3829,(R Z508 u106 106),(R Z508 u106 106)⟩,⟨(R u29 Z1255 29),(R (R (R Z5040 u62 62) u106 106) u126 126),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u104 Z1951 104),Z6083,(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨Z2783,Z7585,Z2783,Z2783⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u60 Z3067 60),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z692 u16 16),Z4294,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨Z1419,Z5258,Z1419,Z1419⟩,⟨(R Z2238 u111 111),(R Z6817 u64 64),(R Z2238 u111 111),(R Z2238 u111 111)⟩⟩,⟨⟨Z187,Z3454,Z187,Z187⟩,⟨Z989,(R (R Z4685 u62 62) u126 126),Z989,Z989⟩,⟨Z1553,(R (R Z5462 u62 62) u126 126),Z1553,Z1553⟩,⟨Z2435,Z7134,Z2435,Z2435⟩⟩,⟨⟨Z343,Z3651,Z343,Z343⟩,⟨Z1161,Z4916,Z1161,Z1161⟩,⟨Z1827,(R (R (R Z5691 u62 62) u106 106) u126 126),Z1827,Z1827⟩,⟨(R u113 Z2613 113),(R (R Z7451 u16 16) u80 80),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z532,Z3868,Z532,Z532⟩,⟨Z1323,Z5075,Z1323,Z1323⟩,⟨(R u104 (R u103 Z2010 103) 104),(R (R Z6315 u16 16) u80 80),(R u104 (R u103 Z2010 103) 104),(R u104 (R u103 Z2010 103) 104)⟩,⟨(R u127 Z2831 127),Z7718,(R u127 Z2831 127),(R u127 Z2831 127)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R u127 (R (R Z3260 u111 111) u125 125) 127),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z748 u16 16),Z4376,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1441,(R (R Z5308 u62 62) u126 126),Z1441,Z1441⟩,⟨(R u60 Z2256 60),Z6863,(R u60 Z2256 60),(R u60 Z2256 60)⟩⟩,⟨⟨Z249,Z3500,Z249,Z249⟩,⟨Z1018,(R Z4744 u106 106),Z1018,Z1018⟩,⟨(R u127 (R u93 Z1595 93) 127),(R (R Z5519 u62 62) u126 126),(R u127 (R u93 Z1595 93) 127),(R u127 (R u93 Z1595 93) 127)⟩,⟨(R u113 Z2508 113),(R Z7291 u64 64),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u104 Z392 104),Z3724,(R u104 Z392 104),(R u104 Z392 104)⟩,⟨(R u88 Z1184 88),Z4947,(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨Z1852,Z5739,Z1852,Z1852⟩,⟨Z2670,(R (R Z7476 u16 16) u80 80),Z2670,Z2670⟩⟩,⟨⟨Z556,Z4086,Z556,Z556⟩,⟨Z1350,Z5117,Z1350,Z1350⟩,⟨(R u104 Z2068 104),Z6362,(R u104 Z2068 104),(R u104 Z2068 104)⟩,⟨(R u104 Z2878 104),Z7748,(R u104 Z2878 104),(R u104 Z2878 104)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3328,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z905,Z4472,Z905,Z905⟩,⟨(R u29 Z1470 29),Z5352,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R (R Z2294 u106 106) u124 124),(R (R Z6935 u16 16) u80 80),(R (R Z2294 u106 106) u124 124),(R (R Z2294 u106 106) u124 124)⟩⟩,⟨⟨Z281,Z3566,Z281,Z281⟩,⟨Z1035,Z4795,Z1035,Z1035⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R (R Z5570 u62 62) u106 106) u126 126),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2525 49),(R (R Z7404 u16 16) u80 80),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z472,Z3774,Z472,Z472⟩,⟨(R u88 Z1239 88),(R (R Z4989 u62 62) u126 126),(R u88 Z1239 88),(R u88 Z1239 88)⟩,⟨(R u45 Z1880 45),(R (R Z5809 u62 62) u126 126),(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨Z2737,(R Z7500 u64 64),Z2737,Z2737⟩⟩,⟨⟨Z579,Z4154,Z579,Z579⟩,⟨Z1382,(R (R (R Z5176 u62 62) u106 106) u126 126),Z1382,Z1382⟩,⟨(R Z2133 u106 106),Z6714,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u113 Z2934 113),Z7821,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u127 Z3038 127),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z615,(R Z4228 u106 106),Z615,Z615⟩,⟨Z1407,(R Z5228 u106 106),Z1407,Z1407⟩,⟨Z2217,(R (R Z6789 u16 16) u80 80),Z2217,Z2217⟩⟩,⟨⟨Z164,Z3412,Z164,Z164⟩,⟨Z958,Z4598,Z958,Z958⟩,⟨(R u29 Z1501 29),(R (R Z5413 u62 62) u126 126),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2331 45),(R (R Z7069 u16 16) u80 80),(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨Z314,Z3620,Z314,Z314⟩,⟨(R u88 Z1122 88),Z4864,(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨(R Z1791 u39 39),(R (R Z5641 u62 62) u126 126),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u49 Z2578 49),(R (R Z7438 u16 16) u80 80),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z512,Z3835,Z512,Z512⟩,⟨(R u93 Z1281 93),(R (R Z5049 u62 62) u126 126),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u104 Z1962 104),Z6182,(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨Z2791,(R Z7604 u64 64),Z2791,Z2791⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R u60 Z3074 60) u64 64),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z696,(R (R Z4308 u62 62) u126 126),Z696,Z696⟩,⟨(R u60 Z1423 60),Z5263,(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨Z2243,(R Z6838 u64 64),Z2243,Z2243⟩⟩,⟨⟨Z191,Z3460,Z191,Z191⟩,⟨Z997,(R (R Z4701 u62 62) u126 126),Z997,Z997⟩,⟨(R u29 Z1564 29),Z5476,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R (R (R Z2459 u16 16) u40 40) u64 64),(R (R Z7173 u16 16) u80 80),(R (R (R Z2459 u16 16) u40 40) u64 64),(R (R (R Z2459 u16 16) u40 40) u64 64)⟩⟩,⟨⟨Z347,Z3672,Z347,Z347⟩,⟨(R Z1169 u24 24),Z4923,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z1834,(R (R Z5700 u62 62) u126 126),Z1834,Z1834⟩,⟨(R u113 Z2617 113),(R (R Z7456 u16 16) u80 80),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z541,(R Z4021 u106 106),Z541,Z541⟩,⟨Z1330,(R (R Z5086 u62 62) u126 126),Z1330,Z1330⟩,⟨(R (R u103 Z2029 103) u111 111),(R (R Z6326 u16 16) u80 80),(R (R u103 Z2029 103) u111 111),(R (R u103 Z2029 103) u111 111)⟩,⟨(R (R (R Z2864 u24 24) u40 40) u64 64),Z7724,(R (R (R Z2864 u24 24) u40 40) u64 64),(R (R (R Z2864 u24 24) u40 40) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R u127 Z3299 127),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R (R Z773 u80 80) u111 111),(R Z4394 u106 106),(R (R Z773 u80 80) u111 111),(R (R Z773 u80 80) u111 111)⟩,⟨Z1447,(R (R Z5325 u62 62) u126 126),Z1447,Z1447⟩,⟨Z2260,Z6869,Z2260,Z2260⟩⟩,⟨⟨Z258,Z3508,Z258,Z258⟩,⟨(R u88 Z1022 88),Z4756,(R u88 Z1022 88),(R u88 Z1022 88)⟩,⟨(R (R Z1629 u16 16) u64 64),Z5528,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u113 Z2512 113),(R (R Z7300 u16 16) u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3737,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1200,(R Z4959 u106 106),Z1200,Z1200⟩,⟨(R u104 Z1856 104),(R Z5754 u106 106),(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨Z2677,(R (R Z7480 u16 16) u80 80),Z2677,Z2677⟩⟩,⟨⟨Z560,(R (R Z4113 u62 62) u126 126),Z560,Z560⟩,⟨Z1356,Z5129,Z1356,Z1356⟩,⟨(R u104 Z2072 104),Z6410,(R u104 Z2072 104),(R u104 Z2072 104)⟩,⟨(R u104 (R u88 Z2882 88) 104),(R Z7758 u64 64),(R u104 (R u88 Z2882 88) 104),(R u104 (R u88 Z2882 88) 104)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3339,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z920,(R (R Z4508 u62 62) u126 126),Z920,Z920⟩,⟨(R u29 Z1474 29),Z5368,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2300 45),(R (R Z6940 u16 16) u80 80),(R u45 Z2300 45),(R u45 Z2300 45)⟩⟩,⟨⟨Z287,Z3574,Z287,Z287⟩,⟨(R u29 Z1056 29),(R (R Z4811 u62 62) u126 126),(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5587,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2529 49),(R (R Z7408 u16 16) u80 80),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z480,Z3801,Z480,Z480⟩,⟨(R u88 Z1243 88),(R Z5005 u106 106),(R u88 Z1243 88),(R u88 Z1243 88)⟩,⟨(R u109 Z1906 109),(R (R (R Z5841 u62 62) u106 106) u126 126),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2747,(R Z7521 u64 64),Z2747,Z2747⟩⟩,⟨⟨(R Z588 u16 16),(R (R Z4182 u62 62) u126 126),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1386,(R (R Z5188 u62 62) u126 126),Z1386,Z1386⟩,⟨Z2156,Z6745,Z2156,Z2156⟩,⟨(R u60 Z2950 60),Z7830,(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z3049 u124 124),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u45 (R u29 Z634 29) 45),(R (R Z4246 u62 62) u126 126),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1411,Z5236,Z1411,Z1411⟩,⟨Z2224,Z6793,Z2224,Z2224⟩⟩,⟨⟨Z172,Z3424,Z172,Z172⟩,⟨Z967,(R (R Z4616 u62 62) u126 126),Z967,Z967⟩,⟨(R u29 Z1506 29),Z5438,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 Z2338 45),(R (R Z7075 u16 16) u80 80),(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨Z329,Z3637,Z329,Z329⟩,⟨(R u88 Z1133 88),(R Z4884 u106 106),(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨(R u103 Z1808 103),Z5654,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u49 Z2589 49),(R (R Z7442 u16 16) u80 80),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z519,Z3856,Z519,Z519⟩,⟨(R u93 Z1293 93),Z5060,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u104 Z1966 104),(R (R Z6294 u16 16) u80 80),(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R (R Z2813 u39 39) u63 63),(R Z7626 u64 64),(R (R Z2813 u39 39) u63 63),(R (R Z2813 u39 39) u63 63)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u45 (R u29 Z3124 29) 45),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z719 u80 80),Z4326,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨Z1427,Z5279,Z1427,Z1427⟩,⟨Z2247,Z6843,Z2247,Z2247⟩⟩,⟨⟨(R u1 Z195 1),Z3467,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1004,(R (R Z4714 u62 62) u126 126),Z1004,Z1004⟩,⟨(R u93 Z1581 93),(R (R (R Z5492 u62 62) u106 106) u126 126),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2473,(R (R Z7195 u16 16) u80 80),Z2473,Z2473⟩⟩,⟨⟨(R (R (R Z377 u16 16) u24 24) u40 40),Z3708,(R (R (R Z377 u16 16) u24 24) u40 40),(R (R (R Z377 u16 16) u24 24) u40 40)⟩,⟨(R Z1173 u24 24),Z4932,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R Z1844 u40 40),(R (R Z5715 u62 62) u126 126),(R Z1844 u40 40),(R Z1844 u40 40)⟩,⟨(R u60 Z2639 60),(R (R (R Z7460 u16 16) u64 64) u80 80),(R u60 Z2639 60),(R u60 Z2639 60)⟩⟩,⟨⟨Z545,(R (R Z4042 u62 62) u126 126),Z545,Z545⟩,⟨Z1337,(R (R Z5100 u62 62) u126 126),Z1337,Z1337⟩,⟨(R u104 (R u103 Z2060 103) 104),(R (R Z6338 u16 16) u80 80),(R u104 (R u103 Z2060 103) 104),(R u104 (R u103 Z2060 103) 104)⟩,⟨Z2868,Z7730,Z2868,Z2868⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3317,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u113 (R u65 Z866 65) 113),(R (R Z4416 u62 62) u126 126),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1456,Z5331,Z1456,Z1456⟩,⟨Z2273,(R Z6883 u64 64),Z2273,Z2273⟩⟩,⟨⟨Z262,Z3530,Z262,Z262⟩,⟨(R u88 Z1026 88),(R (R Z4766 u62 62) u126 126),(R u88 Z1026 88),(R u88 Z1026 88)⟩,⟨(R u88 Z1637 88),(R (R Z5540 u62 62) u126 126),(R u88 Z1637 88),(R u88 Z1637 88)⟩,⟨(R u113 Z2516 113),(R (R Z7304 u16 16) u80 80),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u65 Z447 65),Z3760,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u88 Z1231 88),(R Z4972 u106 106),(R u88 Z1231 88),(R u88 Z1231 88)⟩,⟨Z1860,(R (R (R Z5772 u62 62) u106 106) u126 126),Z1860,Z1860⟩,⟨(R u49 Z2682 49),(R (R Z7484 u16 16) u80 80),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z564,Z4122,Z564,Z564⟩,⟨Z1360,Z5143,Z1360,Z1360⟩,⟨(R u104 Z2082 104),Z6522,(R u104 Z2082 104),(R u104 Z2082 104)⟩,⟨(R u104 (R u88 Z2886 88) 104),Z7776,(R u104 (R u88 Z2886 88) 104),(R u104 (R u88 Z2886 88) 104)⟩⟩⟩,⟨⟨⟨Z139,Z3357,Z139,Z139⟩,⟨Z926,(R (R Z4546 u62 62) u126 126),Z926,Z926⟩,⟨(R u29 Z1483 29),Z5377,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2306 45),(R (R (R Z6945 u16 16) u64 64) u80 80),(R u45 Z2306 45),(R u45 Z2306 45)⟩⟩,⟨⟨Z292,Z3579,Z292,Z292⟩,⟨(R u93 Z1077 93),(R (R Z4824 u62 62) u126 126),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1736,(R (R Z5596 u62 62) u126 126),Z1736,Z1736⟩,⟨(R u113 Z2549 113),(R (R Z7413 u16 16) u80 80),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z486,Z3814,Z486,Z486⟩,⟨(R u88 Z1247 88),(R Z5014 u106 106),(R u88 Z1247 88),(R u88 Z1247 88)⟩,⟨Z1930,(R (R Z5855 u62 62) u126 126),Z1930,Z1930⟩,⟨(R Z2756 u62 62),Z7552,(R Z2756 u62 62),(R Z2756 u62 62)⟩⟩,⟨⟨Z594,Z4194,Z594,Z594⟩,⟨Z1391,Z5197,Z1391,Z1391⟩,⟨Z2160,Z6759,Z2160,Z2160⟩,⟨(R u60 Z2962 60),Z7840,(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R Z2997 u106 106) u126 126),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z605,Z4210,Z605,Z605⟩,⟨Z1396,Z5204,Z1396,Z1396⟩,⟨Z2199,(R (R Z6780 u16 16) u80 80),Z2199,Z2199⟩⟩,⟨⟨Z152,Z3385,Z152,Z152⟩,⟨Z932,Z4573,Z932,Z932⟩,⟨(R u93 Z1489 93),(R Z5398 u106 106),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2317 109),(R Z7026 u64 64),(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨Z297,Z3613,Z297,Z297⟩,⟨Z1102,(R Z4842 u106 106),Z1102,Z1102⟩,⟨(R Z1762 u106 106),(R (R Z5606 u62 62) u126 126),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u113 Z2554 113),(R (R Z7419 u16 16) u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z499,Z3824,Z499,Z499⟩,⟨(R u88 Z1252 88),(R (R Z5027 u62 62) u126 126),(R u88 Z1252 88),(R u88 Z1252 88)⟩,⟨(R Z1947 u40 40),(R Z6026 u64 64),(R Z1947 u40 40),(R Z1947 u40 40)⟩,⟨Z2779,Z7582,Z2779,Z2779⟩⟩⟩,⟨⟨⟨Z35,(R u60 Z3061 60),Z35,Z35⟩,⟨(R u109 (R u93 Z664 93) 109),Z4274,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1416,Z5249,Z1416,Z1416⟩,⟨Z2235,Z6807,Z2235,Z2235⟩⟩,⟨⟨Z182,Z3437,Z182,Z182⟩,⟨Z985,(R (R (R Z4667 u62 62) u106 106) u126 126),Z985,Z985⟩,⟨(R u93 Z1531 93),(R Z5457 u106 106),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2383 45),(R (R (R Z7081 u16 16) u64 64) u80 80),(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨Z340,Z3645,Z340,Z340⟩,⟨Z1146,Z4904,Z1146,Z1146⟩,⟨Z1821,(R (R Z5670 u62 62) u126 126),Z1821,Z1821⟩,⟨(R u113 Z2604 113),(R (R Z7448 u16 16) u80 80),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z529,Z3863,Z529,Z529⟩,⟨Z1318,(R (R Z5071 u62 62) u126 126),Z1318,Z1318⟩,⟨(R u104 (R u103 Z2006 103) 104),(R (R Z6310 u16 16) u80 80),(R u104 (R u103 Z2006 103) 104),(R u104 (R u103 Z2006 103) 104)⟩,⟨(R u103 Z2823 103),Z7715,(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u127 Z3255 127),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z745 u16 16),(R (R Z4364 u62 62) u126 126),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u60 Z1432 60),Z5299,(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨Z2253,Z6851,Z2253,Z2253⟩⟩,⟨⟨(R u65 Z232 65),Z3495,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1015 u24 24),Z4738,(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨(R u127 (R u93 Z1592 93) 127),Z5510,(R u127 (R u93 Z1592 93) 127),(R u127 (R u93 Z1592 93) 127)⟩,⟨(R u49 Z2505 49),(R (R (R Z7201 u16 16) u64 64) u80 80),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u88 Z385 88),Z3716,(R u88 Z385 88),(R u88 Z385 88)⟩,⟨(R u88 Z1181 88),Z4942,(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨(R u104 Z1849 104),(R Z5733 u106 106),(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨Z2651,(R (R Z7472 u16 16) u80 80),Z2651,Z2651⟩⟩,⟨⟨Z551,Z4068,Z551,Z551⟩,⟨Z1347,Z5110,Z1347,Z1347⟩,⟨(R u104 (R u103 Z2065 103) 104),(R (R (R Z6345 u16 16) u64 64) u80 80),(R u104 (R u103 Z2065 103) 104),(R u104 (R u103 Z2065 103) 104)⟩,⟨(R u88 Z2875 88),Z7736,(R u88 Z2875 88),(R u88 Z2875 88)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3323,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z894,(R (R Z4462 u62 62) u126 126),Z894,Z894⟩,⟨(R Z1465 u124 124),(R Z5345 u106 106),(R Z1465 u124 124),(R Z1465 u124 124)⟩,⟨(R (R Z2291 u106 106) u124 124),Z6927,(R (R Z2291 u106 106) u124 124),(R (R Z2291 u106 106) u124 124)⟩⟩,⟨⟨Z270,Z3539,Z270,Z270⟩,⟨(R u88 Z1032 88),Z4787,(R u88 Z1032 88),(R u88 Z1032 88)⟩,⟨(R Z1655 u80 80),(R (R Z5557 u62 62) u126 126),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨Z2522,(R (R Z7398 u16 16) u80 80),Z2522,Z2522⟩⟩,⟨⟨Z466,Z3765,Z466,Z466⟩,⟨(R u88 Z1236 88),Z4980,(R u88 Z1236 88),(R u88 Z1236 88)⟩,⟨Z1868,(R Z5796 u106 106),Z1868,Z1868⟩,⟨(R u113 Z2720 113),Z7490,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z573,Z4146,Z573,Z573⟩,⟨Z1374,Z5161,Z1374,Z1374⟩,⟨(R u45 Z2095 45),Z6578,(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨(R u113 Z2921 113),(R Z7795 u64 64),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u60 Z3009 60),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z612 u80 80),Z4220,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1403,(R (R Z5220 u62 62) u126 126),Z1403,Z1403⟩,⟨Z2211,(R (R Z6786 u16 16) u80 80),Z2211,Z2211⟩⟩,⟨⟨Z161,Z3395,Z161,Z161⟩,⟨Z941,(R Z4594 u106 106),Z941,Z941⟩,⟨(R u93 Z1494 93),(R (R Z5406 u62 62) u126 126),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R (R (R u109 Z2328 109) u111 111) u125 125),(R (R Z7053 u16 16) u80 80),(R (R (R u109 Z2328 109) u111 111) u125 125),(R (R (R u109 Z2328 109) u111 111) u125 125)⟩⟩,⟨⟨Z302,Z3617,Z302,Z302⟩,⟨(R Z1118 u24 24),Z4854,(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨(R Z1787 u39 39),(R (R Z5623 u62 62) u126 126),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u113 Z2558 113),(R (R Z7434 u16 16) u80 80),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R Z509 u106 106),Z3830,(R Z509 u106 106),(R Z509 u106 106)⟩,⟨(R u29 Z1261 29),Z5042,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R u104 Z1954 104),(R (R Z6110 u16 16) u80 80),(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R Z2784 u126 126),(R Z7587 u64 64),(R Z2784 u126 126),(R Z2784 u126 126)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u60 Z3068 60),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z693 u16 16),Z4298,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u60 Z1420 60),Z5259,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R Z2240 u111 111),Z6833,(R Z2240 u111 111),(R Z2240 u111 111)⟩⟩,⟨⟨Z188,Z3455,Z188,Z188⟩,⟨Z991,(R (R Z4686 u62 62) u126 126),Z991,Z991⟩,⟨(R u29 Z1554 29),(R (R Z5471 u62 62) u126 126),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R (R Z2456 u40 40) u64 64),Z7155,(R (R Z2456 u40 40) u64 64),(R (R Z2456 u40 40) u64 64)⟩⟩,⟨⟨(R u103 Z344 103),Z3654,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1165,Z4917,Z1165,Z1165⟩,⟨Z1828,Z5693,Z1828,Z1828⟩,⟨(R u113 Z2614 113),(R (R (R Z7452 u16 16) u64 64) u80 80),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z534,Z3875,Z534,Z534⟩,⟨Z1327,Z5078,Z1327,Z1327⟩,⟨(R u104 (R u103 Z2013 103) 104),(R (R Z6321 u16 16) u80 80),(R u104 (R u103 Z2013 103) 104),(R u104 (R u103 Z2013 103) 104)⟩,⟨(R u127 (R u103 Z2833 103) 127),Z7720,(R u127 (R u103 Z2833 103) 127),(R u127 (R u103 Z2833 103) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R u127 (R (R Z3261 u111 111) u125 125) 127),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z750,Z4378,Z750,Z750⟩,⟨Z1442,Z5313,Z1442,Z1442⟩,⟨Z2257,Z6864,Z2257,Z2257⟩⟩,⟨⟨Z251,Z3501,Z251,Z251⟩,⟨Z1019,(R (R Z4749 u62 62) u126 126),Z1019,Z1019⟩,⟨Z1606,Z5521,Z1606,Z1606⟩,⟨(R u113 Z2509 113),(R (R Z7296 u16 16) u80 80),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u104 (R u88 Z395 88) 104),Z3726,(R u104 (R u88 Z395 88) 104),(R u104 (R u88 Z395 88) 104)⟩,⟨Z1187,Z4948,Z1187,Z1187⟩,⟨Z1853,(R (R Z5741 u62 62) u126 126),Z1853,Z1853⟩,⟨Z2673,(R (R Z7477 u16 16) u80 80),Z2673,Z2673⟩⟩,⟨⟨Z557,(R Z4094 u106 106),Z557,Z557⟩,⟨Z1353,Z5122,Z1353,Z1353⟩,⟨(R u104 Z2069 104),Z6366,(R u104 Z2069 104),(R u104 Z2069 104)⟩,⟨(R u88 Z2879 88),Z7749,(R u88 Z2879 88),(R u88 Z2879 88)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3333,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z906,(R Z4487 u106 106),Z906,Z906⟩,⟨(R u29 Z1471 29),Z5358,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u45 Z2297 45),(R (R Z6936 u16 16) u80 80),(R u45 Z2297 45),(R u45 Z2297 45)⟩⟩,⟨⟨Z282,Z3569,Z282,Z282⟩,⟨Z1039,(R (R Z4797 u62 62) u126 126),Z1039,Z1039⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5575 u62 62) u126 126),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2526 49),(R (R Z7405 u16 16) u80 80),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z475,Z3793,Z475,Z475⟩,⟨(R u88 Z1240 88),Z4991,(R u88 Z1240 88),(R u88 Z1240 88)⟩,⟨(R Z1894 u39 39),(R (R Z5812 u62 62) u126 126),(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨Z2738,Z7516,Z2738,Z2738⟩⟩,⟨⟨Z580,(R Z4162 u106 106),Z580,Z580⟩,⟨Z1383,(R (R Z5181 u62 62) u126 126),Z1383,Z1383⟩,⟨Z2150,(R (R Z6716 u16 16) u80 80),Z2150,Z2150⟩,⟨(R u113 Z2939 113),(R Z7822 u64 64),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u127 Z3042 127),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z616 u80 80),Z4232,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨Z1408,Z5230,Z1408,Z1408⟩,⟨Z2218,(R (R Z6790 u16 16) u80 80),Z2218,Z2218⟩⟩,⟨⟨Z165,Z3413,Z165,Z165⟩,⟨Z959,Z4607,Z959,Z959⟩,⟨(R u29 Z1502 29),Z5420,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2333 45),(R (R Z7071 u16 16) u80 80),(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨Z317,Z3632,Z317,Z317⟩,⟨(R u88 Z1124 88),(R (R Z4866 u62 62) u126 126),(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨(R u103 Z1796 103),(R (R Z5645 u62 62) u126 126),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u49 Z2579 49),(R (R Z7439 u16 16) u80 80),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z513,Z3840,Z513,Z513⟩,⟨(R u93 Z1286 93),(R (R Z5052 u62 62) u126 126),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u104 Z1963 104),Z6210,(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨Z2794,(R Z7617 u64 64),Z2794,Z2794⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R u60 Z3075 60) u64 64),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z714,Z4314,Z714,Z714⟩,⟨Z1424,(R (R Z5266 u62 62) u126 126),Z1424,Z1424⟩,⟨Z2244,Z6839,Z2244,Z2244⟩⟩,⟨⟨Z192,Z3462,Z192,Z192⟩,⟨Z998,(R (R Z4702 u62 62) u126 126),Z998,Z998⟩,⟨(R u29 Z1565 29),(R (R Z5479 u62 62) u126 126),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R (R (R Z2460 u16 16) u40 40) u64 64),(R (R Z7188 u16 16) u80 80),(R (R (R Z2460 u16 16) u40 40) u64 64),(R (R (R Z2460 u16 16) u40 40) u64 64)⟩⟩,⟨⟨Z353,Z3674,Z353,Z353⟩,⟨(R Z1170 u24 24),Z4924,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z1838,(R (R Z5703 u62 62) u126 126),Z1838,Z1838⟩,⟨Z2628,(R (R Z7457 u16 16) u80 80),Z2628,Z2628⟩⟩,⟨⟨Z542,(R Z4023 u106 106),Z542,Z542⟩,⟨Z1333,(R Z5095 u106 106),Z1333,Z1333⟩,⟨(R u104 (R u103 Z2057 103) 104),(R (R Z6327 u16 16) u80 80),(R u104 (R u103 Z2057 103) 104),(R u104 (R u103 Z2057 103) 104)⟩,⟨(R (R (R Z2865 u24 24) u40 40) u64 64),(R Z7726 u64 64),(R (R (R Z2865 u24 24) u40 40) u64 64),(R (R (R Z2865 u24 24) u40 40) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R u127 Z3300 127),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R (R Z774 u80 80) u111 111),Z4400,(R (R Z774 u80 80) u111 111),(R (R Z774 u80 80) u111 111)⟩,⟨Z1450,Z5328,Z1450,Z1450⟩,⟨(R u60 Z2261 60),(R Z6873 u64 64),(R u60 Z2261 60),(R u60 Z2261 60)⟩⟩,⟨⟨Z259,Z3512,Z259,Z259⟩,⟨Z1023,Z4757,Z1023,Z1023⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R Z5530 u62 62) u126 126),(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2513 113),(R (R Z7301 u16 16) u80 80),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3756,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u88 Z1228 88),Z4960,(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨(R u104 Z1857 104),(R (R Z5759 u62 62) u126 126),(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R Z2678 u124 124),(R (R Z7481 u16 16) u80 80),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨Z561,(R (R Z4114 u62 62) u126 126),Z561,Z561⟩,⟨Z1357,(R Z5131 u106 106),Z1357,Z1357⟩,⟨(R u104 Z2074 104),Z6414,(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨(R u104 Z2883 104),(R Z7765 u64 64),(R u104 Z2883 104),(R u104 Z2883 104)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3341,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z922,Z4516,Z922,Z922⟩,⟨(R u29 Z1475 29),(R (R Z5371 u62 62) u126 126),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u45 Z2302 45),(R (R Z6941 u16 16) u80 80),(R u45 Z2302 45),(R u45 Z2302 45)⟩⟩,⟨⟨Z288,Z3575,Z288,Z288⟩,⟨(R u29 Z1057 29),Z4815,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5588,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2530 49),(R (R Z7409 u16 16) u80 80),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z482,Z3810,Z482,Z482⟩,⟨(R u88 Z1244 88),Z5006,(R u88 Z1244 88),(R u88 Z1244 88)⟩,⟨(R u109 (R u103 Z1911 103) 109),(R Z5843 u106 106),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2750,(R Z7530 u64 64),Z2750,Z2750⟩⟩,⟨⟨(R Z590 u16 16),(R (R Z4183 u62 62) u126 126),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1388,Z5194,Z1388,Z1388⟩,⟨Z2157,(R Z6747 u64 64),Z2157,Z2157⟩,⟨Z2956,(R Z7831 u64 64),Z2956,Z2956⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R u60 Z3054 60),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u45 (R u29 Z638 29) 45),(R (R Z4247 u62 62) u126 126),(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨Z1412,Z5237,Z1412,Z1412⟩,⟨Z2225,Z6795,Z2225,Z2225⟩⟩,⟨⟨Z175,Z3427,Z175,Z175⟩,⟨Z970,(R Z4651 u106 106),Z970,Z970⟩,⟨(R u29 Z1508 29),(R (R Z5441 u62 62) u126 126),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2357 109),(R (R Z7076 u16 16) u80 80),(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨(R u103 Z330 103),Z3639,(R u103 Z330 103),(R u103 Z330 103)⟩,⟨(R u88 Z1134 88),(R (R (R Z4887 u62 62) u106 106) u126 126),(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨(R u103 Z1809 103),Z5657,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u49 Z2590 49),(R (R (R Z7443 u16 16) u64 64) u80 80),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z522,Z3858,Z522,Z522⟩,⟨Z1304,Z5061,Z1304,Z1304⟩,⟨Z1968,(R (R Z6295 u16 16) u80 80),Z1968,Z1968⟩,⟨(R u103 Z2816 103),(R Z7696 u64 64),(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u45 (R u29 Z3125 29) 45),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z720 u80 80),Z4346,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u60 Z1428 60),(R (R Z5283 u62 62) u126 126),(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R u60 Z2248 60),Z6845,(R u60 Z2248 60),(R u60 Z2248 60)⟩⟩,⟨⟨Z218,Z3488,Z218,Z218⟩,⟨Z1005,(R (R Z4715 u62 62) u126 126),Z1005,Z1005⟩,⟨(R u93 Z1582 93),(R (R Z5497 u62 62) u126 126),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u104 Z2475 104),(R (R Z7196 u16 16) u80 80),(R u104 Z2475 104),(R u104 Z2475 104)⟩⟩,⟨⟨(R (R (R Z378 u16 16) u24 24) u40 40),Z3710,(R (R (R Z378 u16 16) u24 24) u40 40),(R (R (R Z378 u16 16) u24 24) u40 40)⟩,⟨(R u88 Z1175 88),(R (R Z4935 u62 62) u126 126),(R u88 Z1175 88),(R u88 Z1175 88)⟩,⟨(R u104 Z1845 104),(R Z5718 u106 106),(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u60 Z2645 60),(R (R Z7468 u16 16) u80 80),(R u60 Z2645 60),(R u60 Z2645 60)⟩⟩,⟨⟨Z546,(R (R Z4043 u62 62) u126 126),Z546,Z546⟩,⟨Z1341,Z5103,Z1341,Z1341⟩,⟨(R u104 (R u103 Z2061 103) 104),(R (R Z6339 u16 16) u80 80),(R u104 (R u103 Z2061 103) 104),(R u104 (R u103 Z2061 103) 104)⟩,⟨(R u104 Z2869 104),(R Z7731 u64 64),(R u104 Z2869 104),(R u104 Z2869 104)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3318,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4422,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1461 u124 124),Z5336,(R Z1461 u124 124),(R Z1461 u124 124)⟩,⟨Z2275,(R (R Z6902 u16 16) u80 80),Z2275,Z2275⟩⟩,⟨⟨Z263,Z3531,Z263,Z263⟩,⟨(R u88 Z1027 88),Z4773,(R u88 Z1027 88),(R u88 Z1027 88)⟩,⟨(R u88 Z1641 88),(R Z5544 u106 106),(R u88 Z1641 88),(R u88 Z1641 88)⟩,⟨(R u113 Z2517 113),(R (R Z7305 u16 16) u80 80),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u65 Z452 65),Z3761,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u88 Z1232 88),Z4973,(R u88 Z1232 88),(R u88 Z1232 88)⟩,⟨(R u104 Z1861 104),(R (R Z5777 u62 62) u126 126),(R u104 Z1861 104),(R u104 Z1861 104)⟩,⟨Z2705,(R (R (R Z7485 u16 16) u64 64) u80 80),Z2705,Z2705⟩⟩,⟨⟨Z565,Z4126,Z565,Z565⟩,⟨Z1362,(R (R Z5146 u62 62) u126 126),Z1362,Z1362⟩,⟨Z2083,Z6534,Z2083,Z2083⟩,⟨Z2893,Z7777,Z2893,Z2893⟩⟩⟩,⟨⟨⟨Z141,Z3359,Z141,Z141⟩,⟨Z927,(R (R Z4547 u62 62) u126 126),Z927,Z927⟩,⟨(R u93 Z1484 93),Z5378,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2307 45),Z6965,(R u45 Z2307 45),(R u45 Z2307 45)⟩⟩,⟨⟨Z293,Z3589,Z293,Z293⟩,⟨(R u93 Z1082 93),Z4827,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1750,Z5598,Z1750,Z1750⟩,⟨(R u113 Z2550 113),(R (R Z7414 u16 16) u80 80),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z488,Z3818,Z488,Z488⟩,⟨(R u88 Z1248 88),Z5016,(R u88 Z1248 88),(R u88 Z1248 88)⟩,⟨Z1931,(R (R Z5858 u62 62) u126 126),Z1931,Z1931⟩,⟨(R Z2758 u62 62),(R Z7556 u64 64),(R Z2758 u62 62),(R Z2758 u62 62)⟩⟩,⟨⟨Z595,Z4200,Z595,Z595⟩,⟨Z1392,Z5198,Z1392,Z1392⟩,⟨Z2162,Z6761,Z2162,Z2162⟩,⟨(R (R (R Z2993 u106 106) u124 124) u126 126),(R Z7841 u64 64),(R (R (R Z2993 u106 106) u124 124) u126 126),(R (R (R Z2993 u106 106) u124 124) u126 126)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36196 ok36196)
