import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1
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
private def s12163 : Store4 := (node (node (node (node (node (lf 77978150488493595035746308) (lf 864795044384964764) (lf 3539297) (lf 918839885421969472)) (node (lf 11879456905) (lf 1712209) (lf 123156242071648) (lf 882786897804951572)) (node (lf 53328528744465) (lf 14832804045) (lf 8264843990133075312664) (lf 53328528744465)) (node (lf 3288702993) (lf 3457297) (lf 85770229170204) (lf 3288702993))) (node (node (lf 13221601413) (lf 1630403) (lf 864770297789153296) (lf 96765278027808)) (node (lf 99516339626131) (lf 123709085556881) (lf 702640715028725776) (lf 107759119400992)) (node (lf 99517413499013) (lf 128658162860194) (lf 864774695634255896) (lf 99517413499013)) (node (lf 31339638464533) (lf 3457325) (lf 864785691287486508) (lf 31339638464533))) (node (node (lf 1155085) (lf 57729259987013) (lf 1008892084880957468) (lf 792708308187611144)) (node (lf 1253523) (lf 1540282755446358086) (lf 7527082309176361648144) (lf 96764003024944)) (node (lf 8633859947400709554314) (lf 130307833233612) (lf 918817895189413912) (lf 8633859947400709554314)) (node (lf 35737953542169) (lf 3506491) (lf 8265006131814288850990) (lf 35737953542169))) (node (node (lf 7527046280383705464964) (lf 100344827939109294114947140) (lf 1008911876090257472) (lf 7674638245168773726220)) (node (lf 85835946946058649289785356) (lf 104576584825608356753915930) (lf 1008885487811231760) (lf 129749620686904)) (node (lf 8707655931444491223180) (lf 8389566573) (lf 85767678771228) (lf 8707655931444491223180)) (node (lf 1548349) (lf 3424597) (lf 1008905280899776564) (lf 1548349)))) (node (node (node (lf 1204363) (lf 1581121) (lf 3482023) (lf 105561438470208)) (node (lf 114910844559501) (lf 663625) (lf 6346364587667236257808) (lf 8707800032884510294036)) (node (lf 1351843) (lf 794719) (lf 7527046284777389129752) (lf 1351843)) (node (lf 12953460911) (lf 3424537) (lf 783720897994670124) (lf 12953460911))) (node (node (lf 1122313) (lf 46734412128261) (lf 1008885487811190800) (lf 936857582399258694)) (node (lf 99516339658901) (lf 123159329734800) (lf 774698306516647952) (lf 114356189265952)) (node (lf 11678310562) (lf 15369543845) (lf 83571205652504) (lf 11678310562)) (node (lf 93091568025198314593337364) (lf 3440943) (lf 94566322077740) (lf 93091568025198314593337364))) (node (node (lf 42334217707533) (lf 57729259986953) (lf 94566322036780) (lf 1062924286098341896)) (node (lf 31338296188949) (lf 1843413) (lf 79169669480464) (lf 891809490222497840)) (node (lf 90673421238059478307651620) (lf 1925295) (lf 6420241642551826022428) (lf 90673421238059478307651620)) (node (lf 499755) (lf 3547567) (lf 954858786836348974) (lf 499755))) (node (node (lf 1433745) (lf 100344827939109294114897932) (lf 5771952195) (lf 8707800028486463782924)) (node (lf 85837127663780156267462668) (lf 6510321741) (lf 918813497142902800) (lf 936857581124190278)) (node (lf 11879702695) (lf 8389402689) (lf 7822284264148849655836) (lf 11879702695)) (node (lf 4094074925) (lf 3424599) (lf 123151745351734) (lf 4094074925)))) (node (node (node (lf 873787397950750852) (lf 1581244) (lf 3219847) (lf 8322203720)) (node (lf 1466515) (lf 663569) (lf 684626313969074192) (lf 936839987327189024)) (node (lf 1351717) (lf 12986944728738600452128) (lf 7084333434206809341976) (lf 1351717)) (node (lf 106114751766673) (lf 3440925) (lf 783720901484331052) (lf 106114751766673))) (node (node (lf 9731907717) (lf 954875284410613892) (lf 918817891968114712) (lf 666607518621007880)) (node (lf 117108525670533) (lf 14295916691) (lf 783705504831881232) (lf 936838887815708708)) (node (lf 11141415048) (lf 1941739) (lf 864774697110732824) (lf 11141415048)) (node (lf 99517749035156) (lf 3522869) (lf 8265096202707324796972) (lf 99517749035156))) (node (node (lf 112710479093899) (lf 57729796874249) (lf 1008905279020490804) (lf 1062924286098735112)) (node (lf 1261038684137005064) (lf 15034122392) (lf 79173159141392) (lf 936856480001851448)) (node (lf 97318390292645) (lf 860241) (lf 7822203199355556839452) (lf 97318390292645)) (node (lf 417835) (lf 3457357) (lf 864790089333997620) (lf 417835))) (node (node (lf 18143082815497) (lf 121510062301381) (lf 112155958018115) (lf 81371645345812)) (node (lf 120958896808076) (lf 8389369941) (lf 1008885489690476560) (lf 120958896808076)) (node (lf 1450033) (lf 3293443) (lf 954848888547246108) (lf 1450033)) (node (lf 8389107757) (lf 3391835) (lf 123153624596534) (lf 8389107757)))) (node (node (node (lf 11074084997) (lf 581699) (lf 3441021) (lf 1008918475039309900)) (node (lf 46731190542357) (lf 53331750395921) (lf 702640711539064848) (lf 1062946276330831904)) (node (lf 15369347237) (lf 1925349) (lf 810731500642664472) (lf 15369347237)) (node (lf 12148170899) (lf 3178789) (lf 810742499248603180) (lf 12148170899))) (node (node (lf 1155211) (lf 6912925767) (lf 918820090991370268) (lf 74773770272776)) (node (lf 7822230220957885309074) (lf 12544200348022960848916) (lf 8264925050528321617936) (lf 936838890231824420)) (node (lf 3154485291) (lf 8389500973) (lf 83568655663128) (lf 3154485291)) (node (lf 1396149973103861810) (lf 3277113) (lf 810743598760230958) (lf 1396149973103861810))) (node (node (lf 95118293049477) (lf 13758980235) (lf 918839882200670272) (lf 1062926485121400844)) (node (lf 237595) (lf 1007709) (lf 864770299064221712) (lf 108858631045176)) (node (lf 130304812916909) (lf 68727329169461) (lf 810733700605444124) (lf 130304812916909)) (node (lf 1548467) (lf 3457359) (lf 954862082686779444) (lf 1548467))) (node (node (lf 10035389090458612408332) (lf 183623811153990) (lf 1008922871206674499) (lf 936830091722686484)) (node (lf 53328528777241) (lf 8389369885) (lf 7084252369413516525592) (lf 53328528777241)) (node (lf 4362477615) (lf 3211529) (lf 918820091662532636) (lf 4362477615)) (node (lf 12953559197) (lf 3375457) (lf 1008911876090298432) (lf 12953559197))))) (node (node (node (node (lf 1138821) (lf 4362592311) (lf 3162467) (lf 8265096213702441074752)) (node (lf 14026940553) (lf 6510223437) (lf 123153624596547) (lf 7674737328758622568468)) (node (lf 53330676293649) (lf 14832803997) (lf 702645113075236888) (lf 53330676293649)) (node (lf 4362477585) (lf 3522833) (lf 1008892086760243228) (lf 4362477585))) (node (node (lf 13221798021) (lf 1663171) (lf 79169669586960) (lf 3758358555)) (node (lf 117108525670547) (lf 14027423888) (lf 6420241635954756255760) (lf 936857579513495584)) (node (lf 125906229502117) (lf 7047258181) (lf 83567715991576) (lf 125906229502117)) (node (lf 64325255864357) (lf 3506477) (lf 864785692227010604) (lf 64325255864357))) (node (node (lf 42333143932939) (lf 40136939708425) (lf 1008913529384468508) (lf 882780298319167496)) (node (lf 1245330) (lf 1540282755446358086) (lf 810727103535677456) (lf 1062946276330897456)) (node (lf 1417261) (lf 130307833233580) (lf 954846689658306584) (lf 1417261)) (node (lf 1405158271937314840) (lf 3375425) (lf 864786794288775214) (lf 1405158271937314840))) (node (node (lf 7527046286980976582794) (lf 100344237589254090412032012) (lf 1008913531800387648) (lf 8707655913298387664908)) (node (lf 85837127537679366701088780) (lf 14765670602) (lf 79173159288848) (lf 7674737355146901635140)) (node (lf 8707709974640019669132) (lf 114852565098911132447113276) (lf 1008892084880850972) (lf 8707709974640019669132)) (node (lf 4362575925) (lf 3539285) (lf 105557948629046) (lf 4362575925)))) (node (node (node (lf 1597579) (lf 4362543137) (lf 3539315) (lf 1008911877969543232)) (node (lf 936845489248239752) (lf 5436416017) (lf 7084234350616960499728) (lf 936830094138802196)) (node (lf 1368227) (lf 778327) (lf 774702704563159064) (lf 1368227)) (node (lf 11879702673) (lf 3522841) (lf 7527055302971760164908) (lf 11879702673))) (node (node (lf 40133852274697) (lf 97926681079912863791333380) (lf 89619862355984) (lf 7674476113383164837896)) (node (lf 117108525703317) (lf 1728595) (lf 8264916043329066860560) (lf 1062963868517138464)) (node (lf 96768164659336) (lf 129757741613220) (lf 864774696171208728) (lf 96768164659336)) (node (lf 846776247694688404) (lf 3457327) (lf 918828887755554860) (lf 846776247694688404))) (node (node (lf 42334217805837) (lf 57729796874309) (lf 95665833664558) (lf 7674728314962298044424)) (node (lf 31337759285257) (lf 15101239449) (lf 918813493921497104) (lf 8707800048277673082928)) (node (lf 90673421184014633310388236) (lf 1917102) (lf 8264916049926136627228) (lf 90673421184014633310388236)) (node (lf 499739) (lf 3195205) (lf 95665833820206) (lf 499739))) (node (node (lf 1433739) (lf 114912724082885) (lf 8322088995) (lf 1062926485658894348)) (node (lf 103364630315148) (lf 8389402717) (lf 954842291611795472) (lf 1062958370959196230)) (node (lf 1450159) (lf 794689) (lf 864776896133988380) (lf 1450159)) (node (lf 4094074909) (lf 3473751) (lf 8322089014) (lf 4094074909)))) (node (node (node (lf 4630585349) (lf 12953551024) (lf 3375485) (lf 123153624596552)) (node (lf 1728659) (lf 5436448841) (lf 8264825971336519286800) (lf 96760781733920)) (node (lf 10773348923200854310916) (lf 15101305041) (lf 783709903817916440) (lf 10773348923200854310916)) (node (lf 12953460881) (lf 3473693) (lf 810742495758942252) (lf 12953460881))) (node (node (lf 10268778629) (lf 1026932878448541828) (lf 83571205759000) (lf 882780298318970888)) (node (lf 117110136348821) (lf 116562394103954) (lf 7527055287578597376016) (lf 7674728330355460833316)) (node (lf 11812520072) (lf 1925323) (lf 8265006119719660945432) (lf 11812520072)) (node (lf 846776247694688404) (lf 3359031) (lf 94566322192428) (lf 846776247694688404))) (node (node (lf 86321394720901) (lf 1663051) (lf 98964368547892) (lf 666609712812425228)) (node (lf 1253525) (lf 778333) (lf 864770298124697616) (lf 107759119401016)) (node (lf 97318390292621) (lf 860209) (lf 8264925057125391384604) (lf 97318390292621)) (node (lf 417819) (lf 3490125) (lf 864790090273521716) (lf 417819))) (node (node (lf 26940249612301) (lf 8707854109071898132620) (lf 1008918473160097859) (lf 7674584206371291693076)) (node (lf 990895282651824268) (lf 6241820701) (lf 6346382606463792283672) (lf 990895282651824268)) (node (lf 26941189365777) (lf 3482023) (lf 85767678918684) (lf 26941189365777)) (node (lf 8389107741) (lf 3440987) (lf 918839882200711232) (lf 8389107741)))) (node (node (node (lf 13221568645) (lf 614467) (lf 3506557) (lf 1008922873085821012)) (node (lf 46732801155093) (lf 5436448785) (lf 7526974222785304559632) (lf 114354578456608)) (node (lf 12148056197) (lf 1876163) (lf 810731501582188568) (lf 12148056197)) (node (lf 98968060313746) (lf 3260711) (lf 94562832269356) (lf 98968060313746))) (node (node (lf 13624254603) (lf 5839052807) (lf 954848888547205148) (lf 7231916385199915925512)) (node (lf 7822230218758660702340) (lf 12544308438262509879316) (lf 783705508321542160) (lf 8707655927592038826022)) (node (lf 11745468587) (lf 7315497005) (lf 1008889885857742872) (lf 11745468587)) (node (lf 35737953558581) (lf 3359035) (lf 95662343897134) (lf 35737953558581))) (node (node (lf 112710479093893) (lf 1053954476615417994) (lf 954868679756505152) (lf 7674584201973245181964)) (node (lf 221203) (lf 761883) (lf 8265006115321614434320) (lf 1062958370958917688)) (node (lf 103915460010125) (lf 1024123) (lf 8264952078723155656732) (lf 103915460010125)) (node (lf 1548459) (lf 3539279) (lf 98964368588852) (lf 1548459))) (node (node (lf 10035389090458612408328) (lf 183624750727242) (lf 116556554731587) (lf 1062930883168108564)) (node (lf 35736342732817) (lf 15101305045) (lf 702645109585575960) (lf 35736342732817)) (node (lf 3288719377) (lf 3375377) (lf 8265060165114212745244) (lf 3288719377)) (node (lf 12685058221) (lf 3408225) (lf 105561438355520) (lf 12685058221))))) (node (node (node (node (lf 1204357) (lf 4362592303) (lf 3309923) (lf 954868682440998976)) (node (lf 14027202705) (lf 663629) (lf 123158389555296) (lf 891794097059708948)) (node (lf 303139) (lf 14832738461) (lf 6420241640352802766872) (lf 303139)) (node (lf 11879702701) (lf 3391763) (lf 6641611587432091074604) (lf 11879702701))) (node (node (lf 2617319431) (lf 1728707) (lf 79170609111056) (lf 8254849056)) (node (lf 117110136283283) (lf 123159329734800) (lf 774698305577123856) (lf 108858631045152)) (node (lf 8412526040113556504708) (lf 7315693605) (lf 83568655515672) (lf 8412526040113556504708)) (node (lf 64325255864341) (lf 3359023) (lf 8265006130714777223212) (lf 64325255864341))) (node (node (lf 24740957921293) (lf 57729796874311) (lf 85770229014556) (lf 891787497708126216)) (node (lf 1253401) (lf 188022797295698) (lf 8264952072126085890064) (lf 7305793455477668479024)) (node (lf 59926403915789) (lf 130307833036972) (lf 83571205914648) (lf 59926403915789)) (node (lf 516157) (lf 3408193) (lf 95665833705518) (lf 516157))) (node (node (lf 7527046286980976582788) (lf 100344827885064449117683724) (lf 105564056027200) (lf 1062926485121597452)) (node (lf 85837127663781805736280084) (lf 1810525) (lf 7822338300747308433424) (lf 936856481612562500)) (node (lf 8707709976289488437388) (lf 1024097) (lf 85770228908060) (lf 8707709976289488437388)) (node (lf 4362575917) (lf 3359063) (lf 1008911876090232886) (lf 4362575917)))) (node (node (node (lf 1335443) (lf 96716463925156082222497824) (lf 3449251) (lf 112158508154952)) (node (lf 10109185075051814354963) (lf 794705) (lf 684626313029550096) (lf 1062930883705405460)) (node (lf 1400995) (lf 1843297) (lf 8264916047727113371672) (lf 1400995)) (node (lf 12953460909) (lf 3375389) (lf 7822203208151649861676) (lf 12953460909))) (node (node (lf 9740205138888510980100) (lf 125908377247941) (lf 79173159247888) (lf 7231790284410349322248)) (node (lf 99516071190661) (lf 5839167571) (lf 774698309066784784) (lf 7785480224)) (node (lf 11812520100) (lf 6912794663) (lf 7527136356769936703512) (lf 11812520100)) (node (lf 103366241173668) (lf 3522863) (lf 8265060173910305767468) (lf 103366241173668))) (node (node (lf 86321394720907) (lf 44535120437257) (lf 864790088998453300) (lf 7674737322161552801800)) (node (lf 31338296188937) (lf 1745049) (lf 79170609004560) (lf 936845487301591088)) (node (lf 90673421238059478307651596) (lf 893033) (lf 774704906136551452) (lf 90673421238059478307651596)) (node (lf 1007677) (lf 3375437) (lf 1008901982364893230) (lf 1007677))) (node (node (lf 11678122122) (lf 130306155323595) (lf 8322089027) (lf 81367618813972)) (node (lf 120956816359564) (lf 6510321693) (lf 1008885487811346448) (lf 120956816359564)) (node (lf 1433771) (lf 3162371) (lf 8265006121918684200988) (lf 1433771)) (node (lf 8389107765) (lf 3539287) (lf 112158508154934) (lf 8389107765)))) (node (node (node (lf 2483134469) (lf 1581232) (lf 3391869) (lf 954875279510765644)) (node (lf 1220629) (lf 44535388905489) (lf 684626316519211024) (lf 891809487940616224)) (node (lf 12148121765) (lf 15101296848) (lf 8264925054926368129048) (lf 12148121765)) (node (lf 864788446912544912) (lf 3490077) (lf 7527082324569524437036) (lf 864788446912544912))) (node (node (lf 83572548509828) (lf 1026937276495052932) (lf 864776894858919964) (lf 891787497707929608)) (node (lf 6641530511650192507012) (lf 1744981) (lf 7822203192758487072784) (lf 7674737337554715590692)) (node (lf 11812503688) (lf 1925291) (lf 864774699660869656) (lf 11812503688)) (node (lf 103366241058964) (lf 3424567) (lf 1008900882853265452) (lf 103366241058964))) (node (node (lf 95118293082253) (lf 630859) (lf 8322048054) (lf 8707529812508821061644)) (node (lf 1253513) (lf 761939) (lf 7527136352371890192400) (lf 1062957271447273528)) (node (lf 103915728511141) (lf 663601) (lf 783712105391308828) (lf 103915728511141)) (node (lf 1007667) (lf 3359055) (lf 8265006135112823734324) (lf 1007667))) (node (node (lf 26940249612297) (lf 8707854107422429315212) (lf 112158508154947) (lf 8707601874500905631764)) (node (lf 18143888220177) (lf 8389369933) (lf 6420169582758764707864) (lf 18143888220177)) (node (lf 3288719405) (lf 3514795) (lf 1008892084880998428) (lf 3288719405)) (node (lf 12953559221) (lf 3473755) (lf 954868679756546112) (lf 12953559221)))) (node (node (node (lf 10000375941) (lf 680003) (lf 3539325) (lf 123153624596566)) (node (lf 46732801187861) (lf 5436416017) (lf 702640712478588944) (lf 891820483057057824)) (node (lf 15369412773) (lf 1925315) (lf 8264952076524132401176) (lf 15369412773)) (node (lf 1482805) (lf 3375405) (lf 1008900880973873196) (lf 1482805))) (node (node (lf 1400971) (lf 1630402) (lf 85767678877724) (lf 7305703361494888349704)) (node (lf 7822230220957683957892) (lf 14295916741) (lf 7084360451406527102992) (lf 1062940778772758566)) (node (lf 11611234443) (lf 68726792233005) (lf 83571205799960) (lf 11611234443)) (node (lf 31339772813337) (lf 3391803) (lf 1008901980485500974) (lf 31339772813337))) (node (node (lf 112711552835717) (lf 1679437) (lf 105558888177728) (lf 8707601870102859120652)) (node (lf 1286173) (lf 778323) (lf 864770301614358544) (lf 114356189265976)) (node (lf 6936768500368374268044) (lf 1007731) (lf 810733703155580956) (lf 6936768500368374268044)) (node (lf 1466539) (lf 3375445) (lf 918833288352202804) (lf 1466539))) (node (node (lf 82209907429036952849055752) (lf 183624750727238) (lf 123151745466435) (lf 7305793440084505690132)) (node (lf 53328528777233) (lf 15101305037) (lf 7526974227183351070744) (lf 53328528777233)) (node (lf 35737416605713) (lf 3408145) (lf 918820094212669468) (lf 35737416605713)) (node (lf 12685058205) (lf 3473761) (lf 918839882871832640) (lf 12685058205))))) (node (node (node (node (lf 1335429) (lf 4228309039) (lf 3285391) (lf 1008911876090413120)) (node (lf 97316510998665) (lf 5436448785) (lf 5756068777307456864272) (lf 936830093333495828)) (node (lf 319523) (lf 6510338135) (lf 7084324427007554584600) (lf 319523)) (node (lf 106114751783085) (lf 3522835) (lf 7084333445201925619756) (lf 106114751783085))) (node (node (lf 4765048839) (lf 55531042086981) (lf 1008895936393117712) (lf 1062946276330831899)) (node (lf 86321931657349) (lf 15034097808) (lf 7527046280379342618640) (lf 1062958370958917664)) (node (lf 10847144907794593103878) (lf 15906676901) (lf 1008889885857595416) (lf 10847144907794593103878)) (node (lf 64324987297813) (lf 3408175) (lf 864785694777147436) (lf 64324987297813))) (node (node (lf 42333143965709) (lf 44535120453641) (lf 1008900880973979692) (lf 936823494652919816)) (node (lf 18143619751945) (lf 188022797295686) (lf 810727106085814288) (lf 882802290967740464)) (node (lf 90671650296583557193433100) (lf 130307430383788) (lf 1008889887736987672) (lf 90671650296583557193433100)) (node (lf 499763) (lf 3473729) (lf 918829989817319470) (lf 499763))) (node (node (lf 1187979) (lf 100344827939109294114947084) (lf 105561438314560) (lf 8707754992490189996044)) (node (lf 85837127663781805736280076) (lf 6510321749) (lf 918813494592765968) (lf 1062957271447568452)) (node (lf 1360121175547961386) (lf 1024065) (lf 864776895194464284) (lf 1360121175547961386)) (node (lf 4362575901) (lf 3408215) (lf 105561438289974) (lf 4362575901)))) (node (node (node (lf 1597587) (lf 12953551024) (lf 3187075) (lf 116556554731592)) (node (lf 1220755) (lf 6510223377) (lf 7526956208386795044880) (lf 936838887815544864)) (node (lf 1466531) (lf 6510223393) (lf 774702707113295896) (lf 1466531)) (node (lf 11879686289) (lf 3391773) (lf 8264925065921484406828) (lf 11879686289))) (node (node (lf 84122371432581) (lf 1026937276964839618) (lf 864774695835664408) (lf 7674512142180183867400)) (node (lf 99516339626117) (lf 5839151123) (lf 6641611572038928285712) (lf 7674638258362913259556)) (node (lf 96768164659336) (lf 1925227) (lf 7822284261949826400280) (lf 96768164659336)) (node (lf 103366241173652) (lf 3424565) (lf 918828890305691692) (lf 103366241173652))) (node (node (lf 95118293049483) (lf 57729259970569) (lf 98961818411060) (lf 936823496263729160)) (node (lf 1261038684137005076) (lf 1843353) (lf 1008885487811084304) (lf 891820483057057848)) (node (lf 90673421238059478307602444) (lf 892977) (lf 6641611578635998052380) (lf 90673421238059478307602444)) (node (lf 516139) (lf 3391821) (lf 1008905279020384308) (lf 516139))) (node (node (lf 1187857) (lf 114912724082829) (lf 954875276826345539) (lf 936830091722489876)) (node (lf 120958896808084) (lf 6241820749) (lf 79173159403536) (lf 120958896808084)) (node (lf 1433767) (lf 3187075) (lf 864776898684125212) (lf 1433767)) (node (lf 4094009373) (lf 3359067) (lf 8322203702) (lf 4094009373)))) (node (node (node (lf 10000343173) (lf 565315) (lf 3416479) (lf 112158508236876)) (node (lf 29139004497941) (lf 6510223437) (lf 6420169578360718196752) (lf 936845484885409824)) (node (lf 11611185285) (lf 106994141370981130044981282) (lf 783709906368053272) (lf 11611185285)) (node (lf 3691421747) (lf 3522845) (lf 8264952087519248678956) (lf 3691421747))) (node (node (lf 1138699) (lf 5839069255) (lf 85766739353628) (lf 936823494652723208)) (node (lf 7822122132367603810436) (lf 12544308438262509879364) (lf 783705505771405328) (lf 936838889426518052)) (node (lf 1400875) (lf 8389501005) (lf 954846689523990552) (lf 1400875)) (node (lf 31339772796967) (lf 3473719) (lf 8264952088618760306734) (lf 31339772796967))) (node (node (lf 112710479126669) (lf 15772262603) (lf 105557948629027) (lf 936825693675978764)) (node (lf 10268876937) (lf 761931) (lf 7822284257551779889168) (lf 936857579513495608)) (node (lf 103915728511117) (lf 13651140117478999998514) (lf 810733699665920028) (lf 103915728511117)) (node (lf 94905178124558540946620442) (lf 3408207) (lf 864790092823658548) (lf 94905178124558540946620442))) (node (node (lf 44532435656713) (lf 1504253957957566534) (lf 116554004594755) (lf 7674638249566820237332)) (node (lf 35736342732825) (lf 6241755165) (lf 6641530511643681980440) (lf 35736342732825)) (node (lf 35737416622097) (lf 3547567) (lf 85770229055516) (lf 35737416622097)) (node (lf 12953559213) (lf 3318163) (lf 105558888218688) (lf 12953559213)))) (node (node (node (lf 11074117765) (lf 1614019) (lf 3383707) (lf 96760244731931)) (node (lf 86321931657363) (lf 6510223377) (lf 8264843985735028801552) (lf 936856480001851424)) (node (lf 15369281669) (lf 1925283) (lf 810731504132325400) (lf 15369281669)) (node (lf 31339638579237) (lf 3391789) (lf 94566321930284) (lf 31339638579237))) (node (node (lf 1663115) (lf 44535120453701) (lf 1008895937198424092) (lf 7674638242969750470664)) (node (lf 7822230220957885309060) (lf 990909030104334484) (lf 810727102596153360) (lf 936845484885475376)) (node (lf 15772000427) (lf 130307497500845) (lf 918817892639277080) (lf 15772000427)) (node (lf 35737953558553) (lf 3473723) (lf 864786791738638382) (lf 35737953558553))) (node (node (lf 112711552966797) (lf 44535388872717) (lf 1008911880586788928) (lf 8707610877302113878028)) (node (lf 18143888187405) (lf 680011) (lf 954842291477479440) (lf 1062963868517138488)) (node (lf 8707709976289488486564) (lf 1007723) (lf 85766739247132) (lf 8707709976289488486564)) (node (lf 12617924778) (lf 3391829) (lf 98964368703540) (lf 12617924778))) (node (node (lf 11879456909) (lf 183624750678086) (lf 8322203715) (lf 7674728321559367811092)) (node (lf 35736342700049) (lf 15101304989) (lf 702645110525100056) (lf 35736342700049)) (node (lf 4362477613) (lf 3440913) (lf 954848888681562140) (lf 4362477613)) (node (lf 12684992669) (lf 3514795) (lf 8265060184905422045248) (lf 12684992669))))))
set_option maxRecDepth 524288 in
private def p12163 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xf3e1e780ef068e0284008474582ee05f42c741b3840a06ca078c0f101de007437841b3840616f20b1c16303651d0e00480c28e6b0c0c39a4213850e084a3a0c3670bc11ce619e87388e7f178439ec3670ba902ce0fe80b28e77047409a46e585f21b920b1c1dd02c51ce6024814c8e6f07f4077434780060d1a357c3070e0506d60f681b4880303e420043ff83d61aba06dc08507fd023606d808c86af0d741ab425b81b6096a38dc1ef0dd10e160f98384824f009c093414583e21c6a059c3030165008e01181448dd30bdc374473581de03c401c80a28e6707940be820c8e630bcc37241d385ee074a0ecc18107a5057e0ee81d9022a057a1c2c2f901cd075614d807883a7011c07341cd83aa074c1c241cb839a072c1c2472f86160ab4395c277058506d604d872a80eb012c251402d80ea06d401646e98096039a200c2ed0d5d0e0e17680fd0dc909de13b81c986e60faa0a7c3830801052e0a781c902951b960f7804501cd193e372864f04861ba2322c23f049a1912396c3670a791cae178835906c602dc383471781561c5a054c1fd01511ca617f86fa8e4f015c076472586b206a21cec71f02ce0e941ce40a9815203aa391c167075a09ea339c1ef0ce60d641cb841d0e35022617f8089062907d60fa82108e430eec1ce814886eb0dd4074471f827205d40a6471b867a0bd41b1421384aa099a0c8c19104251c660d4870f86ee0f8a380c2cf0d711bbe16485f48d7317e435bc3650bf5196e0ff865a8d6b0e5c1f1465b85fe196a359c25504f514ee29d83650a791ac615183148d5f025c07240b3816603ba347c077056d0fce17f83f28ce707a4177804b013a03a2044c2ff03f203c4044821287b7064c10a43ad875a0f6a32dc05501e1107e17f8712882f0bfc07843ab811e034c0614127865a049a0ebc1670756075a207c20702720acc1d3817502cd10361b98384881707e4108440987760e740a643298652102219ac3e705810086010821e821b0cd40864409804608d2203c267077a0e12202c2bb00ee0b82201c0a903fa0c1407743ff82d601b21fbc16b07950fd60b7812882cb023c0b243f383f203ba1f8c0d500690fbe17f80ec87a707bc37743d183e21c02072c0d901c90f3e182870e86c70d6c1b140e781b2039a074c0d901d1038606c80e081c7036407143c98376100a093c107024d02361e4808c872f0f241cb438b87920e2a1c1c3c907050efe1ff83d284470fdc11143bd88120f421c0c40907010ebe20683ae86db105c1b642b3882e0aca12dc41704b50ece20b83ce86e3107c1b84387883e0eca000c40f00010d5e2058356862f101418b42e187e60b821c2c3f505c10dc61f782e086db0fc417041d7877e075a159c3bd03ad02361c3808c84b70e14046400186da0002111c371000105160848144820b0c9408241418446101a086c10d028108c6111825a824b0424092421f843e08c20cdc10f0335089611282b28467087c119422f843e08ba043c221010d13de060801082cb019c008416182c2076c0b243c186620d021cac39503ae0ffc1e040878cb619cc04380c509ed196e04387190d61021e043871f01af035c27bc08f0185069606180df801201b2043c71f0e36035433986b10e3e1adc35a82410d661ae40d281b10036087c357812d006a021c32d868f01be13dc38b80ed060a08c21f4c30b04aa0b841f482c48e371c7c06a871a868f0c141a343df882e0f7a385c70b04191c7e09886af8e3e1abc0b4c16902510fa61f4840d07e51c7e1a986b68777107c1dd81d68e3b035c00b80348e3719cc35886b90362069428c4235843e08d238cc0c90d1d1c5e18180ec8e2b0c641a546f983f203aa1e5c03900fe01b2115c331069506d611583ca82a7055c0a981de836306d40ec81b0816b023c05a43478012014437c4345868e0c641a243a188120e82388c0ed011e1be22bdc13902cd05161948124822701242bd4105820a00540a281128177023c05d46f180720182330c70d0336077a208c09305c504f6036813d0072058a1f0c18d04290ed61b2853486f310341da40bf817e040c08080fd09f109a6086813d002108ae2088378816f106403bc40d07c101d610b822a80e301c403b80750cc1019604780b680c7018c001806484cb099416b82688a67151c1b38532817f02fc28080fb0a6502fe07a80ff0ad902e605c8005017d101e199825a830f061c3884389881a0e221dcc407077104a60858128847b0bfc37840a38162028c0084221844208f21eac1f904250ec620f83d486ef0ddc1d843e5883e0f921ecc38f07f50dce1b983d8873f105c1cf471383f203c202fc30500bd12c60c181790961083e0c4820e88370ebc206841886eb0dd420d471183ee083a387c05b01e11c36086810f03bd100e10184028e170f141c7c417071d1c2608a81fb02b91c1e15682ba8e0b07c417c86ee8e070ab416247018672053237fc13b03f6077a37ec0d905f20392252c17f0306129237dc1fd015203ba24cc1fb022a058a246c48d01ee03fc24c448d891a03ec27d46f981e203b40fe80ba83a3059c0e881b88807065c0dc43ad86ee0eb21b7c36f08060c5a1d5c40907550e9620f83a48def023c00846f5823604c220ac41708291bce0fa820e80bf017c378c1ff01e10dd61ba83948ddf036402280e70ddb01e41c7841706f9) (ReplayFast.packedGroup 6 0x55c2408349030a121409f415786ce01ac19380e108c6117c1a48185027f0c8408c816f025901ae193806b0ee904de0c1817b0b8101ae193806b0e7e055c09b80e1064e078409f818302b104fe09f815b0bfd075603781a482b707840e983930702011c0ea85c0827f04a42e0817b0c1604fc115860b08be118c037816102320c8412b829102ee180c1ac82a70d9904fe020815b070a04ac1c98381027d055e193806b0e7e04dc0b881e1064e09640ab82b284b305c40acc1b3079d055e09b80e102b2055c193806b00de069430580c100da000c12c81770c0602f41ac809d0ce109ce12b834a82ef0c041538272826f0c9c3ba813702ee01ac3a04177864e05dc1a185cc82ef04dc19381770366079c1e7c3cf083b10741e1838707910f3e1e785f0826f0c9c305835b0b821794103806b0baa065c0f580d902f60f4409b81d6883b06ec10643d183be0f16048819a875f06f40dc432787c203820eac17b03a906de0f381b6856701ac2b685d50bfe07ac0dbc04703a60a6c376413f805206da079c71f0eaa1ba2067c0cf0721038607985b5027e182c2c1877103de01ac2f085f103760e5c1e2838f0c36038404b82cd0a8d052e0de81c10bc903ce09f80f30c4904860b5819481e703cc035873c81e70acc19381ab079e06ec2d280f302960482193c3cf064e065c0f986e507220e3c1d783c5078e0e5c1668602872f080c399434386ce1702159c06b04020666061809103be00f60b6803c827f04fc3b885f10332073e20485cc833316d40c08139040e1d8a09fc409027e16742c7820700d6165c2a581eb05f20664159806b0b2e0e5c20e81cf06c60d3435641cf86b2073a159c0e5039f0b342d8419980d6165c0cb854b0a1a0d0c0de838d070e06e209fc40900d604fc0f8840906b616b40cb821502e206642a98139040e0ce40b383a7073e1054159862302920b6c0d183628333065c02286e503320e341c9875b070e0e841e8814b039e06e22d6c5bd0ac61d440b98139008a1dca204c1890429052e0d1814a878f027439243958d860d34360434385f20d0a09fc13f0b9d03960f582f3013a03921a1c3ff0dca14320a5c0450dca0d840a54121867204820ccc13903e21b94103835b072904fe03585e10ab616dc3ab859682430be40f9876d070903ce2d280450ad902be1a4832080d701ac2f8806b024216d40fa860b02fa0a4409f8547090a12040378203037e1ccc34d83c7054a0e04088877100f101ae1b380f30b5a07f4386834300de04840fa806b08c610240cc811106720124057834500c219622d6c34303ea04840d583670ada0a44382440988c6117c08885fe8333117c23181990efa1d2a1e7c3670bc90d0e0fa8121064f0d9c2d241b7852201f20d5c18303021692089c3270685007e00e801f03610436089854b008e16b201ec03d0219044e0228112815f07f405781aa819f0e240674111816607f41828403079d03ce39881210f021d142fc806f0c1616940ca83390f0606542d281fd060a08ac305833903e2170409c835b0c4e1b0c09486bb0bca081c0db872108120444020812b01ae03ca3c1c3450d311df60fe80af0362007c07547458e8a1df42e047818bf207f4108477f85ea0cdc1b1477d82ee05cc2d2469380c619620a6c755029917e62fc858303ea18961b3856c8bf3048403785f9041204fc3a2877d0a8e065431286928efb0d9c2fc477b86ce17322fcc12103ea17e23bcc30b07620f9413d877785be0b123bac56d06ce160a3aec3670b69186e372861a8bf3182c2e085a505f205cc3ae85f8853b0a7403e476382ce0e943b14287850e0f4a3b1c37b0ec51dce1c983a107a11d6e2e685530b1e1d6c17c81f306721db61cb876c8ee316d40228582872b03641ca414b87260e840a5476985e61da23b7c2f303ce1da604c80e48ecb0a9434b46fd81321c1a1d1c04701c505760f981d2824707cc37e41218ed204ec3b887650ede117c23181fb00d60e8c3ac81230e96057400e81208ee306143b4464d848219323b7c1870ed11db620e8362835f07ec057805901d504860fd81b1035e04841df476b822a04b23b4c11503f601bc09ec22b02791d9e145807a8ecb04fc398875901851d1e0df83670be11cc6037813f034918960df85f08c371cc430d44998e8e0e4a09fc36700de126409f82910b6a100c30c8345054a0cec355449986ce160c09f85b502fa011424c837d0ec512662da838f0e62189209fc367027e12142408759015a1d2a1d1c349074504fe09f806f0ea504fe1b38583027e16d402285cd02ee079c24c411d823a06c209fc3670b9a05dc2c181e7027e010424c85828c4b0b3430d44998c3a0a44185807906f60df41d8838f04f60b5c073413f86ce12142408715064204fc19884988c47189431182b28357046c0d54763852201e23b0c381078e0832087c10f077d1d7e09f81de82930ce409c81488ebb0a2c1e9475b8b1e1b942a947518ea216723acc1990dfd02b609080ad03611d5e103813902e61b941c683a502cd1d561d083928ea71d3c05447518dca158a3a7c03900d91d3601e806c81430284057801083bb096403641db83be04fc1a541ad83ba076c0d6474b80d600423a4c41101851ce619c85ac877f066400843a383f61c34190433d82e604e40f882f5067a012439c83a3077e084a3a3c3bd0425)) (q (ReplayFast.packedGroup 6 0x506167818301620d9c10b8219044211d417e83150e921d0c13580db0d8903b63a48743028102c61b3831d042e111423682ff052609e411e82ef08f60c7c224833b04ca010402480ed085a02c4038431f83fe04ea13cc36708da0a4c1e683b104c3086410d8278847b11b4149821704360984131833b008208f4224431d863a03dc10c821b06ce0a1421982cb08fe1cbc23d431d850a097410c82210d460a8c034808504561a541a786a681df0bfc0ff823d000e03ba0a5c217043a0bcc04c814b03c50c6e17c82f308f5057e0af833485c30f7c15c41d385fe0c520b2c68f05c1057e10d821d06d9002e005815f09f6027429b415f812e026c2b8400b8aae146404c85d8800f001c005413b800e0c72016c007005904b6003815e8143001c0504111800e0c9a057c007015d042e00381108213001c19040a3800e028a038c00702c90046003831a801b0044003c007021604240964007800e064c006813b00e2117a09dc36b06ca1192003c00703a611941b5813a83a7062418f834a800f074c00381d3057b0d9403541d3885600341b2842681ab074c1c185ae803304cc00c812c804b035401242bb855a1032138c2f3013a0aea01dc03b04de0502119c233046a09c413582bd05c5001600280c286eb0a3c1ba41cf8496073a0f1c0f70edd06460f3819083a3081c0e840a183fa0282039c1e300e50de60f983c686eb05cc15f413b801a1202095c67b0d1a068c33a400d859e0032003c2cf00de001c01a813a801b00340614117850a1aca019c033022e04aa1a1c35b05e20db2152c30b051609f611b827c829f06243794039829e01ea016c1f905fe105c00580ee804b030c00283f0803b0bcc04e82a48027004c12680250059002e01c801d00150d0617e82a10629002e00586f682bf002c0af40a180160282087c00b021d046e005811a864f002c27b40af801602ba088c00b02210c86005874a863b002c39a40a38016028a0b2c00b02c909a600582688637002c190401180160042173c48d0a56134c07a8566843f006c10f42b385660ce419b85948567177419d859882df06241ea40f381f21da2071c0950082038a007c1ef01e5002e005800f0185054e176815281cb059c072400b8566002c03680d502dd0b66124864a82df05ac0b7813282a703e40a942bf85da03f41e9415386220f640a942b3863a05b2152c0e50d6a0aea14ac3050e4d096607e831083e30cec32c41d582de01b20e7c24f0c99052e1c88077057101860a58060835f040418841ab83ea02f20ccc099019e1da20c8c0fb03a506160fd86ff03b505de03584f082db01a41a5416787b20c420b1c1fb022a058a0afc0c10e95052e0a5824f04921b120aac2f7074505260f3814882a707ac20040e783de039a0a4c1ef0291052e36382430d910186320863b048218f2004c009000a01820a4c1f30b4d034601580d081430284077401f803e1bc209ec2eb05ce181209dc109021604c2052c0a5057d04de17582ed05d215f208dc1fd0e1a0efc0ef411385d60ba4173861481e7012c19d80f2821b07dc0c8407186ce1202035c06b00e20f54086813703560d240b681ff00be1c340ef83c5012206bc0af814906360d02086c10d00e20fd4037811a821b01ac03780c3012204340ff81df02761d32086c06b00e20f541fa819903fa04340ea8349025a044c1ca410d817e14ca038c07100d601bc086812102d604a40ff814b02ce04f20a8c059014e03aa09ec16b02a204f41e2410d80d60434061814b83fe0244047815301d50436038806f024102fe0a587470ba901ce101841c80e3102c035c0bf00d605dc0e7818507ea043403781f10256046405782a705221d3c038862b00e618fa05fc06f02d6043405f813d83f6045409e40bf82ee01ac05f818501820fd408683c502a2055409881f180d605dc06a80be839f10fc07d845e82a31c343af81df029205440198130830b110c07d846282ef0f840864003800601b20b3c48506ce118a0a4c74b0695046e099803307e10436086818500d6030401e8167023605dc0a4858301f6182a0bbc5a501f6152a08dc06b01820fd40b5811b02ee03ec221843f0e9505de231845f0e95046e08d80330255052619c81f10356189407d80450bca05242e0416784021982086c1f5021a165c2f0855b03020ce40f880450b9e08540c485b7029304e4103839c821b04342c185b50ee206042f881cf028f065c0f580d90272081c0b381d7074e0ea416c838f073e0de40748147034206e2086c149030a08540c4806f018207d4036874f0522000c01f8259045605dc070810d054a19a212cc54b017a16c404e8359054e1a2a0a4c339042a06240b881f5052a0ce40f6835b0aa6158c09c8207032e09640b382db074e0ea41cf841506f205241b181a303710a560f6806f05f20114036834b04561d3c00183190cca049432e81a303420dd40ab4259840e0d0a0c2c185017e01aa0c2c06b052a0acc0fa8327030a102412c4185830207c41ad8139030a065c10381d702ce03641d4850106f20eba1a1c139032e07a40eb405b860a029c02d43278a3a03d42ad42b38a1a03d42a542958a8e03d42c142598aa603d428a41858ac603d4293405b80b603b20adc29500f9056604d870682af07b41b1413f837a06a2070c0e10c320cec2da40e1866e1ce2035c06b01c2) (ReplayFast.packedGroup 6 0xc2408b409b866600fc11840938c9e073c16c86e280fb09a40ef407b86ca137203cc0cb00f90176049822480a302d4336404180ae04b2015c02b059e010430e8051053e01e42d9805d0b020bb407e81d880bb102c02e407980560b3c03c405d8082017203cc04107c20176053861c80830104167802a80af07fc0a8405380f6026a020c2bd00a100ae02880410056060c0c0817b0c1216cc0c385ca8057010403c860900a2015c2a2805300ba027c30885ef005606fc1018760813f079c0f2858100be16ca03cc05100ae01040d2854500ba00b42c08291030e16cc30881d900560b5c169837b076209ea02ec0ff013e1822029c04100a202c430481830082151402880b10c1203fc30b80530b020644023839307020174308405380ae01042a280510162182407f861701de074c2d98053050201242ef807903820dfc1c480d10c2102c602880570082151404f80b102e20852058c0410c2e015c028802d0b020bdc0588187050e16ca058c0410c2e015c01685810b960f8400785b2813f03d40168580809b018c1a281f080830d9c0204001809a000204dc04d062d023e026836e80f70134111404180ae0104298809b008214fc03d853100ae05bc27f81f5030e0b2428d850b0ce6150a03dc04100ae14c404d851300a205ec01684ff0a7e011c0fa83e10a4a146c0a3850a8083023c020807b0136015a015c02b0ecd01ee0d2807b00ae01440fa82c9030e027c02380450b55027e05c80f507c20d1403186590ca6025c159407b80ae01ec2bc809b85fa1d0c18a80db042901ee2b081f5059215642bf81ed037a026c0cb83590352106c3bf405d8056056a020c08f0ad601ec028809f0bfa03d41a480110bee00ac05b8041070a0e4c1c080b1069e06041a985a3067e017401a8650816f014407a80b70b461b94022818107260e0405840b78692004419f816b0232058203dc07b0ad502c6015829c80f701442df817b01ea0be4115829103b2168c05880410bee00ac03d837d071e0ffc09185d3012a058a058c6ed0709027e07a82f902ba011c19b8498811f015c17f81d301860a8c208808f04de0fba02bc09f06ca029c04f836500ae01442a2829f0612053c2ef840b02a6160202bc40b07c2015c02840ab86ca029e1b58608813f01ac02840578b02172c1ba85b280a3014404f805709b2029c27682cf092203bc07b849c80af027c0c68056814f0d94277409f80ae027c0ca816b00ad027e27784a906ca13b401682c9093a07d427582f909860d6433984e705fa0c54140833902ae104c20c83b100ee09c416f82dd04f5015e277821506ce1362029c1fd05fe03c2028c05300a21362029c05308161272029c053081212da029c3e1099a081c27781f305f203641ad84a902720ce40ba81f50986065c1dd8721071a104c09181a706c501461b384ee809b01341b2814b08fd013602b848300ae11f4185804d05f20d6c06c8140809b013402b847f06ca11f2026c15f0276014402680530816027c058836908b20a6411e409f8816014c02b81f880a7015c10b821d043210b423a8483060e0ba40298095015611ec0e882b880a7015c24182e9060e0a6410b821b00a61be4233810306220fec1d98263009211240ff80ea80a7015c24182e9060e0a6410b821d0432086c020826303760f32026c13b00a6013438b40538276014402b805305ca0b4c16d81130df60594241405380a6027c053817c80a7015c029847908f6013437c836908b5014e02b8053090611cc0268057042e087405480eb08a207fc1ac8447056e02dc0a2405380a6099423a821904360a0c3974265860e087410c804d01520cd410b821d07be0adc1ac83690899014e37c804d80a60134088416580ae11e40b2845080a304ec0288261852a016c04f817d80ce0032028c051027502c61b4842080a30b34058817d060a098402d836900a2116a130c0b102fa0c14201805b06d20984028844c84c30bac1838217043a08641ac82b703a30f740ddc3e5058505f6216840300be016c229844908aa0984233810302fa06ec1cb83c3025a0e941c381d10895098602d830500a31c4c02881108163015c058416586b6085c10e821b05e20d640b2413b8276086410e830705860fac1b982608277099402b844108f2015c241813b03f30d9c230413b83f204ea132c2b500ae0b42130c21904360c1c13f415f888a015c1b284408297087410c821b06160b041f5837304fd02c6035842880af02c402b815f081610f202bc15f04c2052c1798217043a0b8402b42618162052c04e81f5089d015e02b83d704c1057e11e80578296057c17882f305de02c4222846d08ea107c02b828b0859057e144846905020c5423682ff06b610dc06c815e816302c413282cf085d0996058845d04ca10d406c814b05e6026410b821d05720f7410d846706b60c2c1b8426584ca052c058845d042e087410c846705e20ae41ee83e506160b0a132c2ff029602c404a809b0e6e11320a5c0b102960b24132423d843a086410d823c84cb11ec1ad840b08760c6c06c847702bf0c2c0a0414b8592116a0a0c21d0432057a051c06701460a52058c2cf0282099413580b1068210e4164814b08dd09ae0a080b1068210c2132c2ff0162086410d831506820b24140846f0e5e11c20a0c14108460a2410e82190436109411ec30b0e55))) (q (q (ReplayFast.packedGroup 6 0x96c1b680e905720d741af804300a500360148091001a016c025836b06ca03e41768039027e179a006c00d0052013a04fc36b01d502461b58144803b0ab400e4089860e0502027c023033a00fa014c04f014600a4027806900b60a5400280ba809f00a407b80548053098420582cd06d60354014804e80ff0d6c1ac840480670c2c019407b809614ca024c0b3009101e617986fc80df0bc40714011818a004202dc19d004500f6130803d00b604b2033c54d01fa12b202cc1ef029a039a024c305068e0282008c01100b1005e024811e80230044180819d004602bc002822d02120ac4052401180b2042c0ce802302d606740118349002e004202cc1f500ab01e40254017823a1cec00b8064809f0d94302404b86d60ed2011c36b0046012c1b285b8809707d4089404987b20e0a014c6af0392027a011c02307b600a2011c023008f0dac01cc3650bad00a6011836b005200e41f084bc807300e4014c023005e008c014817b061a0a3c15e802d057e1662014c36b061a102c014403980460dac1f0830d005100be1b284c6805b0d942ae4029857a175a00cc13300320fc2011c0390046019c088802f02521bd2011c1f500520dac01c82cd005a029c09e8129028a03f408a876b02e2008a014c1f500720dac3a9807b06ca00a201cc36b034a00e40fd8067000a043c0ed403983ea0ed40fa8055019e053c01c830104e61d2201cc14502920c1c0a283650c0a02d407940298ade0dd42d34023804600a40984023851e00e4011403f8402012a01ec0c1060a0b34036803f044a0b8a016c0a900b2013c088401f8806007c0544023851e0462009c193031e004c1e28069007a077c10083050696098402340138102064c0c780490316021403f8129005a03840378131004602fc32486e10cca1b7c35e86d50646097c009404b807a0f42024c18f0689011e12b874880670a2413e402d805a17fc1b38618805b00b4004803300d216942e0813902ea179410381370c0d00b6004802d006701a4006c18f0252019c060800c805b00b41a280e1031600cc34c820b0d8500ce0bf875c805b1dec1b38179036616d409c81370c390036019800c801300240168409034900b61ed8009801214b41b385408013012c004802d0092122c14d80ef059200ac27c85350a5e036417b804706b60cdc15682550616101a024c02d0096002432d84f905ee036416485310a6a14bc185825506b6046a016c009018602440c2804901120f241db836706e600b42a2408986ce147a024c3670a51003e17f86b08013012c007808901f604ec283848b030214b40248337068a040c288816b0cc60024061408980d2051c29685070a2204bc03485110272095414285210a62081c04441478096003c09dc36701f704ec29a849501f603b4281413b8a8214d4034850f0a2e05fc102813900d2145c2a28137861609541428722825f05e40ba85068097012c1ed8532803b0d6400e410d8686052a081c507067a122a044c30b0e45012e0358492805b0c2c08b400f801e040c03583db0925003e081800f07c20d1402585090672102c27e83db091e0114016404b82060f841a2800f066e0f6c20580630cb2012c024804709e5012e243804b091100b60168692801f150400784950816140c02383e100c60d1409d8658801f022428182f7021a003a081c53302060d9c29682f506b603b429884f90592036429782550616046e15d8116820714cc2a0853501da140c17b8103001f143c09d871b0096003c1c98517077a01a41098494820703b42818541020612540c1812e820714a4034851702f2030c0398091030a147a076c2ff01d901e606780790816035207bc19307a9033e03c80cf01f203da067c079019e03561b58102819f07d409b807901aa046c0de80ce8283050418840cf819e03da09fc1bd019d046e1b285ec81ef0d942be40d586ca1772067c0cf07fd015602a8743000a00f408d40b581aa0e3203cc36b016a01e40a78307051a0d942f3813f0202029c03480550b86169c10380f6827f01e40a78365016a0a3418382e906220fe41f28703058a1814155830301360b8a05ac07905d2053c183814501f202d409f80ea828b0d942b740b580f2053c18382e9016a029c14c81af02831de41fc40b580f2053c18382e9052e0d94188856f07f6054c1c780b50bad03561f2870280f3102c03c80f902020d942508069021a050203cc2e9052e0d941f08157060e0c441fc83fb07ca0e3c1d9815900f212842a680490676051a03cc2e9060e0c441fe838107f60e3c1fc83870e360514256859f0de603540aa804702e207140e3807882b30ba403481f5028a05060a0855482af00ac2d9858100d2003c2e5407980f206e20a8c3db005504fe09f871a829f0d94304414b87ce0b12067c097019d051e3bb826681c70d640ac405583fe015407140eb86ca169a071c00500e203aa05ac18f022a02d407181b0828b0ffc38d8598828315942a68297040e0c2407bc25501ed04fe141816682770cdc19d850e80eb01d402380490a9101d603a8496825f03ec0db40f1830603c2058c1eb0161047e176825882330c2418840538452089c029411386ca170a081c3650c0103de09c81750e4503c60bd81810b0d02de08f832b003604ba03ec19b00f902d608a81ad0e1102c60cb8097027d029e1b5807a813f) (ReplayFast.packedGroup 6 0xbec2fa82ad04aa0c2c086400b8026000435c825d013617dc007803d0bf60be41ad80d906260b8c15583e88007004c3808001801e00f40008003002e00a40158001001e00f406c81f50592002c00e80090a7a14dc28c82fd05f20ab4185807f04a61d2200ec003059207d4015800f007a03d426f84e3097e0d6403783e306ee02c401c40178a7603d400b40038046000c000800f007a07d400e82c9006d000e00e8001000607d428c4003804600741c8807707260e84007803d02a207d42ed81f30592176403c8361042208540fb8593001e00f41ed8003097e011438f401d80460004007803d005a14e429e82c9003a14da016c19d0002003c01e8039000a06f402840238022005a000c2cf000200b2007c40b00261ae4007802305420c1418a402380261ae42fd801f0a56003c02f80490b4217440158339036a1bba007c00f0026102c35c400f8052003a009c029005e00e41b3804b040a00fc258801305920b3c307853d037e008c01e804101d9012e026803f805e012c0a18069094a07940098367059e00ac01c8203007e0f0c18583e50e060b24307404b809e00f41b3802f03ce004c16480390c1e012c167853c809f00bc07783670b51004e014802f04120b3c1d582e70026030a016c011005900be1b3802e801702541f9800a809706fc0cc403b8076012c33f82510d01012e127824d0d0d01061b3803900be012425280730bb500fe10681bf0e5900f62bb803d007e13ec020855703da15cc16480390ae2002c0cb81bd00de0d6438c404186ce07d42b3403f859e00f201cc03f0072178a01fc3db0096132401c85e3007e102c2af80f5059e148a01fc5eb0072178c01f840b0abd00fe26482f9007e16ec020859b008a05cc09c833900b1010601c83e10bc500fe01c85e3007e061c2cd403f85f2132414881d880730d9c2f5403781ba002c09185da802f00a40164015881600541f0800c802b00e401f81ef01b2013c0298041032e005c01b835b081e005410a405383ea0032028c0c501ba025c02840478d7e1a5c064867680871b4436b82430c8d00ee316862f049618c2019c029007600cc021403b86ce00a40008047006708dc1858033058d00060fa8001042900a602982cf00a60d041ed80550be6014c1ed80550a56115c01d82c90ace17d401485f680ab015c02980550682002202bc0c500a600ec164834106ce11ac2bb860f0c221834014c099005101561678053805e0d9c1ed86b880670724019404d86ce1712024c729009203b201dc34101d900560c48193002a000e001818903260634029803b03ba0d2c115831900ad00ee2058555007612ec2e3834500c6013419d80f50a2e034c16581f50caa172404e85b8809b00ec02685c680a7000c0c681890b21000e029818d0312102c2a48193094608ac1a5831906661d3c02b82c903ea037c00180550b16163405e858500ea027432a405785fa1d3c0018315046609d2029c339032606340c4840b0e9e037c00181f5069608ac0948221063204940298497095e0b240d584b5013a04aa029c20900a61964332865f0cce1974335812703460e6c2a783b901ea070a02ac189031a064c02a83390a920b3c07a850480ab0fdc02a834d06c21ab202ac18900aa06240c680530b120884115802b046e1a9a02ac22b0cb1014e02282c9059e07d4015855109ea06d42a7403b89761554022859080270bfc0e9841100760fba000c001002500260008008809f0004267404b800217a2023c0010c0d010e000861c80830004262403f800212aa01ec0010ae900e6000849e806f0004278402f8002184a016c00109c100a618582f3055a0a1412a811706e607340e58028804f0a24049402383ce1c2c0f140178002136c1b384f0801b00341b38016803f007c1b382cf000201ac000840b09b5007e1678017800205da00ac00100d612e2008c00100d50036000806b09b500061b58011002e000400680470046042c02a8041003d004600a80170002011c04f802300221d640568108802b009c00b800d012200540154027802e0034053401783ea005c0fb8001041e008a00bc01700020034013840b005600b400ac28f0029009e00083650b31005e000800d005d00561838016800300040ce800d061a029c00a830f020203f40258091007a009c1fa812101aa0d1404f833b006e03c409680b7015d00de15486ca802b0dac1868001002a01ec006802b060e029c14783650bce06f404482d5058a0fb41c580d10d6d0056000819d002a009c048800d00560c1c053836b053e0d9416682ed0085009e0ff8057018201f200ac00d0002029c0ce830d013e0a7c0c0802700020dac1b285e7032e0034053809f030207a40ca8113040e04e43108014804f00fc01e816b0ec9005630f81d6800300340158001061e102c1868211081208540f081f702e20884153836500ce005407e85650aaa15dc103857b075a0a9200ac4a10976134427180d9040e04e40cb82370c52075a000c19d001a0c341088409005608540fb8129045608841e5800300da0d2c01b832f06320494153828d0d221aac043869b0d46195c0838325020a068400a8027065a0e64000808f033e068c157808d06ad00361ed800d01550046025801100710036034800c80870394302400d87b60032014c2ad04aa03643978117047608e41eb838f07be)) (q (ReplayFast.packedGroup 5 0xbc029803100e2001a006c71d000d000e11080270005002600f80290065000e00180110049001e00c80c90095000e0218009003600340018055000e008c00b80c90059000e02180290006001402780648037010c0108001006e006c01a403780520ca401b402180520ca40108025006f04c40b481348043014401480410041004e009821500a20092009c043081600dc014821503ea014405c8013000500de10a81890086007c000802703ba1d22013c0010545000e00480030047008c013403380ba0b8a00cc019009100be017804c805b00e4016803d0c6900be017802d00761b62017c6d3006e1b3a013c64700ae18da011c0230cf203343374023818e032c34d401d8dc21b5401786da8033006401b803b0cf90066342802d0d01004e00a80228023010c00c8011000300a4110803f0002009c00e822f0026020c1a786510dce00cc3754013804e007411780510106004a01fc01d007d0006013801d045e000201fc0270781000602880830442000200ec0690e2900061a980008023014411080c5005201040108069007e00440b680d7003a011c198804b01920d3c3444057819218ba024c6870d0600bc33f401180920042020c3410021009e150801080470c54008401f8626004200ac2fd0021000602b801500021b12001c0270046132c02c84c1003e00240de819700821354205849b000613a416484e5005601bc387837880b301040fa84d4803f010426a801f07c2129a00fc01f0936036427481f306b6132c02084d503ea13040cb8409081e12ca02bc63b0c7a00bc320405580a2022a01cc63300721a72029c011059e0062028c01100d20214028404984420122028c08104420b3c024c715000a0122027c1d300210086010821f0115012e025804f0d4200b4352404f807600dc34e404d8dba1b4401786d680971a8c34f802f0d510066008800905fa0c543a1834101b6075400c404980160b2411a4045808a18cc31c802f0c69011602286a100661a92022c01500021a72021c2cf002101061b384e88003093c000403f8512000201ec24d000100ee12580008073091c0004037848a0002019c243000100be1208000805b08fc000402985920042013c28b00010036006800080470a4c000401d803a0d4c1a886be803b1b741aa86c0802f00ec000401584920002009c0610001004600880330005003e11b8000801b010c3228643048e1b3a005c0270001000e00a800c8003000400985f70006004c000852b00260004185800b001e00f42fd81f30d721bbc05a87688017004c00086b9001e002c2f98341059e0b9a005c001002617dc35c85fb001e00f406c800b062a) (q (ReplayFast.packedGroup 2 0x10c014800904de0014388400b80a6002c07f80f5000e0004009802b050200a400685688017001c000801300560a04014800b09ae0036185800f055a0024161825304ed002e00380010056003c00180070442006c10586d9069a00741368008800f006c00382210015001e029801b044200bc006801b0442) (ReplayFast.packedGroup 0 0x6c00380010006088401280448007002c0038003002a)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok12163 : (runProg 5 (evenMask 217) (s12163,get4 s12163 0) p12163).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1.H2 := by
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
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1478 := (m.upC 28 0 [24, 12] (by decide))
  have Z1479 := (m.upC 28 0 [24, 60] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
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
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4581 := (m.poolC true [35, 61] [16] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [12] 0 0 (by decide))
  have Z6303 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6305 := (m.poolC false [15, 27] [12] 0 0 (by decide))
  have Z6307 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6473 := (m.poolC false [23, 53] [12] 0 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [60] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  intro h39 h56 h64 h79 h80 h84 h100 h103 h108 h120 h124 h126 h127
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u95 := (R u127 (R u93 (R u79 Z1595 79) 93) 127)
  have u44 := (R u108 Z2242 108)
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u127 (R u109 (R u79 Z2424 79) 109) 127)
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have u128 := (R u64 Z3264 64)
  have u77 := (R u109 (R u93 (R u79 Z660 79) 93) 109)
  have u75 := (R (R (R (R u79 (R Z773 u77 77) 79) u80 80) u95 95) u111 111)
  have u71 := (R (R (R (R u79 (R Z774 u77 77) 79) u80 80) u95 95) u111 111)
  have u123 := (R (R u127 (R (R (R Z3260 u95 95) u111 111) u125 125) 127) u128 128)
  have u119 := (R (R u127 (R (R (R Z3261 u95 95) u111 111) u125 125) 127) u128 128)
  have u67 := (R u75 (R u71 (R u65 Z125 65) 71) 75)
  have u7 := (R u71 Z300 71)
  have u11 := (R u75 Z512 75)
  have u107 := (R u123 (R u108 (R u75 Z2225 75) 108) 123)
  have u115 := (R u123 (R u119 (R u113 Z2612 113) 119) 123)
  have u55 := (R u119 Z2787 119)
  have u59 := (R u123 Z2999 123)
  have u121 := (R u127 (R u124 (R u123 Z3026 123) 124) 127)
  have u91 := (R u127 (R u124 (R u123 Z3032 123) 124) 127)
  have u122 := (R u124 (R u123 (R u108 Z3081 108) 123) 124)
  have u116 := (R u124 (R u123 (R u108 Z3086 108) 123) 124)
  have u92 := (R u124 (R u123 (R u108 Z3088 108) 123) 124)
  have good : Claims4 f s12163 := ⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z1552 u126 126),Z3764,(R Z5723 u126 126)⟩,⟨(R u71 Z385 71),Z2030,(R Z4702 u126 126),(R Z7251 u116 116)⟩,⟨Z795,(R u109 Z2360 109),Z4916,Z795⟩,⟨(R u56 Z1217 56),Z3395,(R (R Z5181 u107 107) u126 126),(R u56 Z1217 56)⟩⟩,⟨⟨(R u65 Z68 65),(R u113 (R u65 Z1701 65) 113),Z4007,(R Z6303 u80 80)⟩,⟨Z491,Z2071,(R Z4766 u126 126),(R (R Z7447 u80 80) u116 116)⟩,⟨Z926,(R (R (R u113 Z2521 113) u115 115) u121 121),(R Z4991 u91 91),Z926⟩,⟨Z1321,Z3531,(R Z5454 u100 100),Z1321⟩⟩,⟨⟨Z247,Z1821,Z4171,(R Z6823 u116 116)⟩,⟨(R u79 (R u75 Z539 75) 79),(R (R Z2210 u44 44) u59 59),Z4829,(R (R Z7637 u92 92) u116 116)⟩,⟨Z1091,(R (R Z2781 u120 120) u126 126),(R Z5027 u126 126),Z1091⟩,⟨Z1425,Z3595,Z5537,Z1425⟩⟩,⟨⟨Z296,Z1945,Z4535,Z6974⟩,⟨Z692,(R u45 Z2312 45),(R Z4863 u100 100),(R (R Z7718 u92 92) u116 116)⟩,⟨Z1144,(R u64 Z3169 64),(R (R Z5132 u91 91) u107 107),Z1144⟩,⟨Z1500,Z3710,(R Z5645 u126 126),Z1500⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1606,Z3830,(R (R Z5741 u107 107) u126 126)⟩,⟨Z395,(R u56 (R u39 Z2036 39) 56),Z4736,Z7267⟩,⟨(R u113 (R u65 Z866 65) 113),(R u45 (R u39 Z2384 39) 45),Z4957,(R u113 (R u65 Z866 65) 113)⟩,⟨(R u84 Z1232 84),Z3434,(R Z5421 u100 100),(R u84 Z1232 84)⟩⟩,⟨⟨Z141,Z1730,Z4031,Z6571⟩,⟨Z497,(R (R Z2082 u100 100) u120 120),(R Z4807 u107 107),(R (R Z7462 u80 80) u116 116)⟩,⟨(R (R (R Z988 u67 67) u91 91) u115 115),(R u113 Z2558 113),(R (R Z5000 u91 91) u126 126),(R (R (R Z988 u67 67) u91 91) u115 115)⟩,⟨Z1330,Z3539,(R (R Z5471 u100 100) u126 126),Z1330⟩⟩,⟨⟨Z263,Z1828,(R Z4363 u126 126),(R Z6834 u92 92)⟩,⟨Z577,(R u124 (R u108 Z2280 108) 124),(R (R Z4839 u91 91) u100 100),(R Z7654 u116 116)⟩,⟨Z1117,(R u127 (R u119 Z2828 119) 127),Z5088,Z1117⟩,⟨(R u29 Z1470 29),Z3620,(R Z5570 u126 126),(R u29 Z1470 29)⟩⟩,⟨⟨(R u79 (R u71 Z334 71) 79),Z1950,(R (R Z4567 u100 100) u107 107),Z7011⟩,⟨Z696,(R u45 Z2331 45),(R Z4874 u126 126),(R Z7770 u116 116)⟩,⟨(R u71 Z1180 71),(R u64 Z3280 64),Z5141,(R u71 Z1180 71)⟩,⟨(R u29 Z1505 29),Z3719,(R (R Z5667 u91 91) u100 100),(R u29 Z1505 29)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),(R (R (R (R Z1655 u80 80) u92 92) u95 95) u128 128),Z3868,(R (R (R Z5777 u100 100) u107 107) u126 126)⟩,⟨(R u75 (R u65 Z446 65) 75),(R u56 (R u39 Z2040 39) 56),(R Z4745 u107 107),(R Z7415 u80 80)⟩,⟨Z883,(R Z2457 u44 44),Z4968,Z883⟩,⟨Z1241,Z3454,(R Z5429 u126 126),Z1241⟩⟩,⟨⟨(R u84 Z179 84),(R Z1760 u100 100),Z4087,(R Z6758 u116 116)⟩,⟨Z503,(R u109 Z2116 109),(R Z4816 u100 100),(R Z7514 u92 92)⟩,⟨(R (R (R u84 Z1039 84) u92 92) u116 116),(R u119 (R u113 Z2708 113) 119),(R Z5006 u107 107),(R (R (R u84 Z1039 84) u92 92) u116 116)⟩,⟨(R (R Z1357 u92 92) u122 122),Z3570,Z5489,(R (R Z1357 u92 92) u122 122)⟩⟩,⟨⟨Z282,Z1837,Z4451,(R Z6869 u116 116)⟩,⟨(R (R Z590 u11 11) u44 44),(R u108 (R (R Z2290 u100 100) u107 107) 108),(R (R Z4847 u91 91) u126 126),(R Z7689 u92 92)⟩,⟨Z1122,(R u64 (R u56 Z2857 56) 64),Z5108,Z1122⟩,⟨(R u29 Z1477 29),Z3675,(R Z5598 u100 100),(R u29 Z1477 29)⟩⟩,⟨⟨Z364,Z1961,(R Z4599 u107 107),(R (R Z7199 u80 80) u122 122)⟩,⟨(R (R Z721 u77 77) u80 80),(R u45 Z2335 45),(R Z4896 u126 126),(R (R Z721 u77 77) u80 80)⟩,⟨Z1201,Z3325,(R Z5150 u100 100),Z1201⟩,⟨(R u29 Z1509 29),Z3735,(R (R Z5700 u91 91) u126 126),(R u29 Z1509 29)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u49 (R u1 Z1675 1) 49),Z3876,(R Z5809 u126 126)⟩,⟨Z472,Z2045,(R Z4758 u100 100),(R Z7429 u80 80)⟩,⟨(R u84 Z922 84),(R u113 Z2507 113),(R Z4981 u100 100),(R u84 Z922 84)⟩,⟨(R u93 Z1286 93),Z3488,(R Z5441 u126 126),(R u93 Z1286 93)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R u39 Z1782 39),Z4155,(R (R Z6787 u80 80) u116 116)⟩,⟨Z508,(R Z2158 u44 44),Z4821,(R Z7543 u122 122)⟩,⟨(R u29 Z1044 29),(R u56 Z2749 56),(R (R Z5015 u100 100) u107 107),(R u29 Z1044 29)⟩,⟨(R (R Z1383 u11 11) u59 59),Z3585,(R Z5519 u126 126),(R (R Z1383 u11 11) u59 59)⟩⟩,⟨⟨Z290,(R u109 Z1906 109),Z4519,(R Z6941 u80 80)⟩,⟨(R u45 (R u29 Z628 29) 45),(R u45 Z2300 45),(R Z4853 u107 107),(R (R Z7699 u92 92) u116 116)⟩,⟨Z1136,Z2965,(R Z5121 u107 107),Z1136⟩,⟨(R u93 Z1485 93),Z3684,(R Z5610 u100 100),(R u93 Z1485 93)⟩⟩,⟨⟨(R Z377 u7 7),(R (R u39 (R Z2000 u7 7) 39) u55 55),Z4655,(R Z7240 u92 92)⟩,⟨Z790,(R u45 Z2339 45),Z4910,Z790⟩,⟨(R u56 Z1210 56),Z3352,(R Z5159 u107 107),(R u56 Z1210 56)⟩,⟨(R u93 Z1529 93),Z3758,(R Z5712 u100 100),(R u93 Z1529 93)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u29 Z1554 29),Z3765,Z5733⟩,⟨(R u71 Z386 71),(R u39 Z2032 39),(R Z4703 u126 126),Z7257⟩,⟨Z797,(R u109 Z2362 109),(R Z4919 u126 126),Z797⟩,⟨(R u56 Z1221 56),Z3399,(R Z5185 u126 126),(R u56 Z1221 56)⟩⟩,⟨⟨(R u65 Z71 65),(R u113 (R u65 Z1704 65) 113),(R Z4011 u100 100),(R (R Z6305 u80 80) u92 92)⟩,⟨Z492,(R (R (R Z2079 u100 100) u103 103) u120 120),Z4799,(R Z7453 u80 80)⟩,⟨Z927,(R u49 Z2525 49),(R (R Z4992 u91 91) u100 100),Z927⟩,⟨Z1322,Z3533,(R Z5458 u107 107),Z1322⟩⟩,⟨⟨Z256,Z1822,Z4172,(R Z6829 u92 92)⟩,⟨(R (R (R u75 (R Z562 u67 67) 75) u91 91) u107 107),(R (R Z2211 u11 11) u44 44),(R Z4832 u107 107),(R Z7638 u92 92)⟩,⟨Z1095,(R (R Z2782 u120 120) u126 126),(R Z5036 u107 107),Z1095⟩,⟨(R (R Z1439 u20 20) u60 60),Z3614,(R Z5540 u126 126),(R (R Z1439 u20 20) u60 60)⟩⟩,⟨⟨Z297,Z1946,Z4536,Z6977⟩,⟨Z693,(R (R (R u109 (R Z2328 u77 77) 109) u111 111) u125 125),(R (R Z4866 u100 100) u126 126),Z7733⟩,⟨Z1146,Z3183,(R Z5133 u91 91),Z1146⟩,⟨(R u29 Z1501 29),Z3715,(R (R Z5653 u91 91) u100 100),(R u29 Z1501 29)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u64 Z1625 64),Z3841,(R Z5745 u126 126)⟩,⟨(R Z405 u80 80),(R u39 Z2037 39),Z4740,(R Z7269 u122 122)⟩,⟨(R u113 (R u65 Z872 65) 113),(R u45 (R u39 Z2393 39) 45),(R Z4960 u107 107),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u84 Z1233 84),Z3439,Z5422,(R u84 Z1233 84)⟩⟩,⟨⟨Z159,Z1735,(R Z4042 u126 126),Z6723⟩,⟨Z498,Z2083,Z4808,(R Z7463 u80 80)⟩,⟨(R (R u84 Z1036 84) u92 92),(R (R Z2574 u116 116) u122 122),(R Z5002 u100 100),(R (R u84 Z1036 84) u92 92)⟩,⟨(R Z1354 u92 92),Z3540,(R Z5475 u107 107),(R Z1354 u92 92)⟩⟩,⟨⟨Z267,Z1830,(R Z4415 u126 126),Z6840⟩,⟨Z579,(R u108 Z2281 108),(R Z4840 u91 91),Z7662⟩,⟨Z1118,(R (R u119 (R (R Z2836 u103 103) u115 115) 119) u120 120),Z5097,Z1118⟩,⟨(R u29 Z1471 29),Z3633,(R (R Z5575 u107 107) u126 126),(R u29 Z1471 29)⟩⟩,⟨⟨(R u79 (R u71 Z340 71) 79),Z1951,(R (R Z4581 u100 100) u126 126),(R Z7028 u122 122)⟩,⟨(R (R Z718 u77 77) u80 80),(R u45 Z2332 45),(R Z4883 u107 107),(R Z7782 u116 116)⟩,⟨(R u119 (R u71 Z1184 71) 119),(R u64 (R u56 Z3284 56) 64),(R Z5142 u107 107),(R u119 (R u71 Z1184 71) 119)⟩,⟨(R u29 Z1506 29),Z3721,(R (R (R Z5670 u91 91) u100 100) u126 126),(R u29 Z1506 29)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z1656 u80 80) u95 95) u128 128),Z3873,(R (R Z5781 u100 100) u126 126)⟩,⟨(R u75 (R u65 Z447 65) 75),(R u56 Z2042 56),Z4746,(R (R Z7423 u80 80) u92 92)⟩,⟨(R Z906 u20 20),(R u108 Z2472 108),(R Z4973 u107 107),(R Z906 u20 20)⟩,⟨(R u84 Z1244 84),Z3455,(R Z5433 u100 100),(R u84 Z1244 84)⟩⟩,⟨⟨(R u84 Z181 84),(R Z1761 u100 100),(R Z4115 u126 126),(R Z6783 u80 80)⟩,⟨Z504,(R (R Z2133 u107 107) u121 121),Z4817,Z7523⟩,⟨(R (R (R u84 Z1040 84) u92 92) u116 116),(R u119 (R u113 Z2719 113) 119),Z5007,(R (R (R u84 Z1040 84) u92 92) u116 116)⟩,⟨(R Z1358 u122 122),Z3572,(R (R Z5497 u107 107) u126 126),(R Z1358 u122 122)⟩⟩,⟨⟨Z284,Z1871,(R Z4463 u126 126),(R Z6902 u80 80)⟩,⟨(R u108 (R u75 Z595 75) 108),(R u45 Z2297 45),(R Z4849 u100 100),(R (R Z7691 u92 92) u116 116)⟩,⟨Z1124,(R u64 (R u56 Z2858 56) 64),Z5110,Z1124⟩,⟨(R u29 Z1478 29),Z3677,(R Z5602 u107 107),(R u29 Z1478 29)⟩⟩,⟨⟨Z367,Z1974,Z4603,Z7207⟩,⟨(R Z722 u77 77),(R u45 Z2336 45),Z4906,(R Z722 u77 77)⟩,⟨Z1204,Z3335,(R (R Z5151 u100 100) u107 107),Z1204⟩,⟨(R u29 Z1510 29),Z3737,(R Z5708 u100 100),(R u29 Z1510 29)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u49 (R u1 Z1678 1) 49),Z3878,(R Z5845 u126 126)⟩,⟨Z475,(R u56 Z2046 56),Z4759,(R (R Z7436 u80 80) u92 92)⟩,⟨(R u84 Z923 84),(R u113 Z2509 113),(R Z4985 u107 107),(R u84 Z923 84)⟩,⟨(R (R Z1304 u91 91) u121 121),Z3503,(R (R Z5444 u91 91) u100 100),(R (R Z1304 u91 91) u121 121)⟩⟩,⟨⟨(R u65 Z227 65),(R u39 Z1783 39),Z4163,Z6819⟩,⟨Z509,(R Z2159 u44 44),(R Z4824 u126 126),Z7573⟩,⟨(R u93 Z1070 93),(R u56 Z2750 56),(R Z5016 u100 100),(R u93 Z1070 93)⟩,⟨Z1414,Z3589,(R (R Z5522 u91 91) u100 100),Z1414⟩⟩,⟨⟨Z291,(R Z1920 u103 103),Z4527,Z6951⟩,⟨(R u45 (R u29 Z637 29) 45),(R u45 Z2301 45),Z4854,(R Z7700 u92 92)⟩,⟨Z1138,(R u45 (R u29 Z3115 29) 45),Z5122,Z1138⟩,⟨(R u93 Z1486 93),Z3688,(R (R Z5615 u100 100) u126 126),(R u93 Z1486 93)⟩⟩,⟨⟨(R Z378 u7 7),(R (R u39 (R Z2001 u7 7) 39) u55 55),(R Z4667 u126 126),(R Z7243 u92 92)⟩,⟨Z791,(R u109 Z2356 109),(R Z4911 u100 100),Z791⟩,⟨(R u56 Z1211 56),Z3392,Z5160,(R u56 Z1211 56)⟩,⟨(R u93 Z1531 93),Z3759,(R (R Z5715 u100 100) u126 126),(R u93 Z1531 93)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u29 Z1555 29),Z3773,(R Z5736 u126 126)⟩,⟨(R u71 Z389 71),(R u56 (R u39 Z2033 39) 56),(R Z4704 u126 126),(R Z7259 u116 116)⟩,⟨(R u49 (R u1 Z840 1) 49),(R u109 Z2364 109),Z4952,(R u49 (R u1 Z840 1) 49)⟩,⟨(R u84 Z1228 84),Z3403,Z5418,(R u84 Z1228 84)⟩⟩,⟨⟨(R u1 Z91 1),(R u113 (R u65 Z1705 65) 113),(R Z4027 u107 107),(R (R Z6307 u80 80) u92 92)⟩,⟨Z495,(R (R Z2080 u103 103) u120 120),(R Z4803 u100 100),(R (R Z7455 u80 80) u116 116)⟩,⟨Z934,(R u49 Z2529 49),(R (R Z4996 u91 91) u107 107),Z934⟩,⟨Z1323,Z3536,Z5459,Z1323⟩⟩,⟨⟨Z261,Z1824,(R Z4183 u126 126),(R Z6830 u92 92)⟩,⟨Z565,(R (R (R Z2212 u11 11) u44 44) u59 59),Z4833,Z7643⟩,⟨Z1114,(R (R Z2784 u120 120) u126 126),(R (R Z5045 u107 107) u126 126),Z1114⟩,⟨(R u29 Z1468 29),Z3615,(R (R Z5549 u100 100) u126 126),(R u29 Z1468 29)⟩⟩,⟨⟨Z299,Z1947,(R Z4546 u126 126),(R Z6987 u92 92)⟩,⟨Z694,Z2329,Z4869,(R Z7742 u116 116)⟩,⟨Z1147,(R u64 (R u56 Z3278 56) 64),(R (R Z5136 u91 91) u126 126),Z1147⟩,⟨(R u29 Z1502 29),Z3716,(R Z5658 u91 91),(R u29 Z1502 29)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1627,Z3861,(R (R Z5759 u100 100) u126 126)⟩,⟨(R Z429 u11 11),(R u56 (R u39 Z2038 39) 56),(R Z4741 u100 100),(R Z7284 u122 122)⟩,⟨(R u113 (R u65 Z875 65) 113),Z2435,Z4961,(R u113 (R u65 Z875 65) 113)⟩,⟨(R u84 Z1238 84),Z3451,Z5424,(R u84 Z1238 84)⟩⟩,⟨⟨(R Z164 u20 20),Z1755,(R Z4043 u126 126),Z6754⟩,⟨Z499,(R u45 Z2084 45),(R Z4811 u126 126),(R (R (R Z7476 u80 80) u116 116) u122 122)⟩,⟨(R (R (R u84 Z1037 84) u92 92) u116 116),(R u49 Z2591 49),Z5003,(R (R (R u84 Z1037 84) u92 92) u116 116)⟩,⟨(R (R Z1355 u92 92) u122 122),Z3543,Z5476,(R (R Z1355 u92 92) u122 122)⟩⟩,⟨⟨Z275,Z1831,Z4427,Z6848⟩,⟨Z582,(R u124 (R u108 Z2284 108) 124),(R (R Z4843 u91 91) u107 107),(R Z7664 u122 122)⟩,⟨Z1119,(R u64 (R u56 Z2851 56) 64),(R Z5100 u126 126),Z1119⟩,⟨(R u29 Z1472 29),Z3671,(R Z5579 u126 126),(R u29 Z1472 29)⟩⟩,⟨⟨(R (R u71 (R Z349 u67 67) 71) u103 103),Z1953,(R (R Z4583 u100 100) u126 126),(R (R Z7191 u80 80) u92 92)⟩,⟨(R (R Z719 u77 77) u80 80),(R u45 Z2333 45),(R Z4889 u107 107),(R (R Z719 u77 77) u80 80)⟩,⟨(R u119 (R u71 Z1190 71) 119),Z3317,Z5143,(R u119 (R u71 Z1190 71) 119)⟩,⟨(R u29 Z1507 29),Z3724,(R (R Z5678 u91 91) u126 126),(R u29 Z1507 29)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R (R Z1657 u80 80) u92 92) u95 95) u128 128),Z3874,(R Z5800 u126 126)⟩,⟨Z459,Z2043,(R Z4749 u126 126),(R Z7425 u80 80)⟩,⟨(R u84 Z920 84),(R (R (R Z2485 u80 80) u111 111) u128 128),Z4974,(R u84 Z920 84)⟩,⟨(R Z1251 u120 120),Z3456,Z5434,(R Z1251 u120 120)⟩⟩,⟨⟨(R (R Z189 u67 67) u100 100),(R Z1762 u100 100),Z4147,(R Z6784 u80 80)⟩,⟨Z506,Z2136,Z4819,Z7531⟩,⟨(R (R (R u84 Z1041 84) u92 92) u116 116),(R u119 (R u113 Z2720 113) 119),(R Z5010 u126 126),(R (R (R u84 Z1041 84) u92 92) u116 116)⟩,⟨(R (R Z1359 u92 92) u122 122),Z3575,(R Z5501 u126 126),(R (R Z1359 u92 92) u122 122)⟩⟩,⟨⟨Z287,(R u45 (R u39 Z1873 39) 45),(R (R Z4507 u91 91) u126 126),Z6912⟩,⟨(R u108 (R u75 Z600 75) 108),(R u45 Z2298 45),Z4850,(R Z7692 u92 92)⟩,⟨Z1132,(R u64 (R u56 Z2860 56) 64),(R Z5113 u126 126),Z1132⟩,⟨(R u29 Z1479 29),Z3680,Z5603,(R u29 Z1479 29)⟩⟩,⟨⟨Z370,Z1975,(R Z4615 u126 126),Z7210⟩,⟨Z788,(R u45 Z2337 45),Z4907,Z788⟩,⟨(R u56 Z1205 56),Z3337,(R Z5152 u100 100),(R u56 Z1205 56)⟩,⟨(R u93 Z1527 93),Z3738,(R Z5710 u100 100),(R u93 Z1527 93)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R u49 (R u1 Z1679 1) 49),Z3879,(R (R Z5855 u107 107) u126 126)⟩,⟨Z478,(R u56 Z2049 56),(R Z4762 u107 107),(R Z7444 u80 80)⟩,⟨(R u84 Z924 84),(R u113 Z2516 113),Z4986,(R u84 Z924 84)⟩,⟨Z1307,Z3527,(R Z5449 u91 91),Z1307⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R (R (R Z1817 u67 67) u103 103) u107 107) u115 115),(R Z4167 u107 107),Z6820⟩,⟨Z510,(R u108 Z2164 108),Z4827,(R Z7583 u92 92)⟩,⟨(R u93 Z1076 93),Z2754,(R (R Z5019 u100 100) u126 126),(R u93 Z1076 93)⟩,⟨Z1416,Z3591,(R Z5527 u91 91),Z1416⟩⟩,⟨⟨Z292,Z1924,(R Z4531 u107 107),Z6954⟩,⟨Z671,(R u45 Z2302 45),(R Z4857 u126 126),(R (R Z7706 u92 92) u116 116)⟩,⟨Z1142,(R u45 (R u29 Z3124 29) 45),(R Z5125 u126 126),Z1142⟩,⟨(R u93 Z1493 93),Z3707,(R Z5623 u126 126),(R u93 Z1493 93)⟩⟩,⟨⟨Z379,(R (R u39 (R Z2002 u7 7) 39) u55 55),(R Z4675 u107 107),Z7248⟩,⟨Z792,(R u109 Z2357 109),Z4912,Z792⟩,⟨Z1215,Z3393,(R Z5163 u126 126),Z1215⟩,⟨(R u93 Z1532 93),Z3761,(R Z5719 u107 107),(R u93 Z1532 93)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u29 Z1564 29),Z3823,(R Z5738 u107 107)⟩,⟨Z391,(R u39 Z2034 39),Z4733,(R Z7266 u116 116)⟩,⟨(R u49 (R u1 Z846 1) 49),(R u45 Z2383 45),Z4955,(R u49 (R u1 Z846 1) 49)⟩,⟨Z1229,Z3410,Z5420,Z1229⟩⟩,⟨⟨(R u1 Z104 1),Z1729,Z4030,Z6473⟩,⟨Z496,(R (R (R Z2081 u100 100) u103 103) u120 120),Z4804,(R Z7456 u80 80)⟩,⟨(R Z959 u20 20),(R u113 Z2555 113),(R Z4997 u91 91),(R Z959 u20 20)⟩,⟨Z1327,Z3538,(R Z5462 u126 126),Z1327⟩⟩,⟨⟨Z262,Z1825,Z4351,(R Z6831 u92 92)⟩,⟨Z576,(R (R (R Z2214 u11 11) u44 44) u59 59),(R Z4836 u126 126),(R Z7646 u116 116)⟩,⟨Z1116,(R (R Z2786 u120 120) u126 126),(R Z5049 u126 126),Z1116⟩,⟨(R u29 Z1469 29),Z3617,(R Z5557 u126 126),(R u29 Z1469 29)⟩⟩,⟨⟨(R u79 (R u71 Z328 71) 79),Z1948,(R Z4547 u126 126),Z7004⟩,⟨Z695,(R u45 Z2330 45),(R Z4870 u107 107),(R Z7754 u116 116)⟩,⟨(R (R Z1172 u7 7) u55 55),(R u64 (R u56 Z3279 56) 64),(R Z5138 u100 100),(R (R Z1172 u7 7) u55 55)⟩,⟨(R u29 Z1503 29),Z3718,(R (R Z5661 u91 91) u126 126),(R u29 Z1503 29)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z1653 u80 80) u92 92) u95 95),Z3866,(R (R Z5772 u100 100) u126 126)⟩,⟨(R u75 (R u65 Z434 65) 75),(R u39 Z2039 39),Z4742,(R Z7403 u80 80)⟩,⟨(R u113 (R u65 Z876 65) 113),(R u64 Z2455 64),(R Z4964 u126 126),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u84 Z1239 84),Z3452,Z5426,(R u84 Z1239 84)⟩⟩,⟨⟨Z178,(R Z1759 u100 100),Z4079,Z6756⟩,⟨Z502,(R u45 Z2096 45),Z4813,Z7504⟩,⟨(R (R u84 Z1038 84) u116 116),Z2681,Z5005,(R (R u84 Z1038 84) u116 116)⟩,⟨(R (R Z1356 u92 92) u122 122),Z3566,(R Z5479 u126 126),(R (R Z1356 u92 92) u122 122)⟩⟩,⟨⟨Z281,Z1834,(R Z4447 u107 107),(R Z6857 u116 116)⟩,⟨(R (R Z588 u11 11) u44 44),(R u124 (R u108 Z2287 108) 124),(R Z4844 u91 91),(R Z7688 u92 92)⟩,⟨Z1121,(R u64 (R u56 Z2855 56) 64),Z5102,Z1121⟩,⟨(R u29 Z1474 29),Z3672,(R Z5593 u91 91),(R u29 Z1474 29)⟩⟩,⟨⟨Z353,Z1954,Z4595,(R Z7194 u80 80)⟩,⟨(R (R Z720 u77 77) u80 80),(R u45 Z2334 45),(R (R Z4892 u107 107) u126 126),(R (R Z720 u77 77) u80 80)⟩,⟨(R u119 (R u71 Z1193 71) 119),Z3318,(R Z5146 u126 126),(R u119 (R u71 Z1193 71) 119)⟩,⟨(R u29 Z1508 29),Z3733,(R (R (R Z5696 u91 91) u107 107) u126 126),(R u29 Z1508 29)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u49 (R u1 Z1669 1) 49),Z3875,(R (R Z5805 u107 107) u126 126)⟩,⟨Z471,(R u56 Z2044 56),Z4754,(R Z7426 u80 80)⟩,⟨(R u84 Z921 84),(R u49 Z2505 49),(R Z4977 u126 126),(R u84 Z921 84)⟩,⟨(R u29 Z1255 29),Z3458,Z5438,(R u29 Z1255 29)⟩⟩,⟨⟨Z194,(R u39 Z1770 39),(R Z4151 u100 100),(R Z6785 u80 80)⟩,⟨Z507,(R Z2157 u44 44),(R Z4820 u107 107),(R Z7540 u116 116)⟩,⟨Z1042,(R u56 Z2748 56),(R Z5014 u100 100),Z1042⟩,⟨Z1362,Z3577,Z5516,Z1362⟩⟩,⟨⟨Z288,(R u109 Z1905 109),(R Z4513 u100 100),(R Z6938 u80 80)⟩,⟨(R u108 Z606 108),(R u45 Z2299 45),Z4852,(R Z7697 u92 92)⟩,⟨Z1135,(R Z2916 u59 59),(R Z5117 u100 100),Z1135⟩,⟨(R u29 Z1483 29),Z3682,(R Z5606 u126 126),(R u29 Z1483 29)⟩⟩,⟨⟨Z371,(R u39 (R Z1999 u7 7) 39),(R Z4651 u107 107),Z7230⟩,⟨Z789,(R u45 Z2338 45),Z4908,Z789⟩,⟨Z1209,Z3339,(R (R Z5155 u100 100) u126 126),Z1209⟩,⟨(R u93 Z1528 93),Z3756,(R (R Z5711 u100 100) u107 107),(R u93 Z1528 93)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u113 (R u65 Z1695 65) 113),Z3881,(R Z6301 u80 80)⟩,⟨Z486,(R u56 Z2050 56),Z4763,(R Z7445 u80 80)⟩,⟨(R u84 Z925 84),(R u113 Z2517 113),(R Z4989 u126 126),(R u84 Z925 84)⟩,⟨Z1309,Z3528,(R (R Z5452 u91 91) u126 126),Z1309⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z1819,Z4170,Z6821⟩,⟨Z511,(R Z2187 u122 122),(R Z4828 u100 100),(R Z7635 u92 92)⟩,⟨(R u93 Z1077 93),Z2779,(R Z5023 u107 107),(R u93 Z1077 93)⟩,⟨Z1419,Z3594,(R Z5536 u107 107),Z1419⟩⟩,⟨⟨Z293,Z1937,Z4534,Z6966⟩,⟨Z682,(R u45 Z2306 45),(R Z4861 u100 100),(R Z7707 u92 92)⟩,⟨Z1143,(R u45 (R u29 Z3125 29) 45),(R (R Z5128 u91 91) u100 100),Z1143⟩,⟨(R (R (R u93 (R Z1499 u77 77) 93) u95 95) u125 125),Z3708,(R (R Z5641 u107 107) u126 126),(R (R (R u93 (R Z1499 u77 77) 93) u95 95) u125 125)⟩⟩,⟨⟨(R u71 Z382 71),(R (R u39 (R Z2003 u7 7) 39) u55 55),(R (R Z4687 u107 107) u126 126),Z7249⟩,⟨Z794,(R u109 Z2359 109),(R Z4915 u107 107),Z794⟩,⟨(R u56 Z1216 56),Z3394,(R Z5172 u107 107),(R u56 Z1216 56)⟩,⟨(R u93 Z1534 93),Z3763,Z5720,(R u93 Z1534 93)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p12163 ok12163)
