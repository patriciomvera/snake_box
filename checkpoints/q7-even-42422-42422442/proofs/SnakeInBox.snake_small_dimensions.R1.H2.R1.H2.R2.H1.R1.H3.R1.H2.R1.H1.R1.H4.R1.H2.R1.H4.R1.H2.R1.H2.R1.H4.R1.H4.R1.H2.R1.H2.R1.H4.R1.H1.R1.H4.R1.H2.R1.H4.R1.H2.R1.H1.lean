import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1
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
private def s33964 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3391835) (lf 9076861041537218084932) (lf 57349)) (node (lf 1044936279962468516) (lf 7379454319987958022172) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 44535120453641) (lf 9298023804341949300790) (lf 44535120453641) (lf 44535120453641)) (node (lf 13282160193960348811304) (lf 7674593206973476683784) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 110512261111941) (lf 819740898585133084) (lf 110512261111941) (lf 110512261111941)) (node (lf 1466419) (lf 1134992876326748188) (lf 1466419) (lf 1466419)) (node (lf 8707854107422429315212) (lf 9372081019704308629600) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16443662547) (lf 1153030365653811212) (lf 16443662547) (lf 16443662547))) (node (node (lf 12147925139) (lf 107213927350316) (lf 12147925139) (lf 12147925139)) (node (lf 9076653868811560468630) (lf 7527055302971760164908) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 135254360342726) (lf 1130517865746268182) (lf 135254360342726) (lf 135254360342726)) (node (lf 140753999134952) (lf 8707908119275567382548) (lf 140753999134952) (lf 140753999134952))) (node (node (lf 99517413531813) (lf 1008911880586788928) (lf 99517413531813) (lf 99517413531813)) (node (lf 4228309039) (lf 9297978763947629002798) (lf 4228309039) (lf 4228309039)) (node (lf 942147) (lf 138002668650576) (lf 942147) (lf 942147)) (node (lf 3375385) (lf 7305793449980110340134) (lf 3375385) (lf 3375385)))) (node (node (node (lf 1597587) (lf 3342691) (lf 1153049061244076102) (lf 1597587)) (node (lf 3020251173) (lf 6641611578635998052380) (lf 3020251173) (lf 3020251173)) (node (lf 99135754527527676485861384) (lf 1135007169977909302) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 68727060930667) (lf 882780299661443080) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 1946263557) (lf 89620667564060) (lf 1946263557) (lf 1946263557)) (node (lf 93089501971846011145191444) (lf 7379481348182792060968) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 1712209) (lf 1130534357481406472) (lf 1712209) (lf 1712209)) (node (lf 16443662517) (lf 1153003977508569102) (lf 16443662517) (lf 16443662517))) (node (node (lf 3825393685) (lf 1135014320159031342) (lf 3825393685) (lf 3825393685)) (node (lf 106115288719529) (lf 7379517379178834346028) (lf 106115288719529) (lf 106115288719529)) (node (lf 614427) (lf 1130534359360454692) (lf 614427) (lf 614427)) (node (lf 14020088513050675216444) (lf 9076680872263355498518) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 88859811120685952419553314) (lf 109958679560227) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 17248559295) (lf 8265105211006091182126) (lf 17248559295) (lf 17248559295)) (node (lf 1876069) (lf 1130538761970434152) (lf 1876069) (lf 1876069)) (node (lf 3211559) (lf 1153055656166457382) (lf 3211559) (lf 3211559)))) (node (node (node (lf 11074117765) (lf 3195253) (lf 9003074071839315427408) (lf 11074117765)) (node (lf 1062952877763625100) (lf 9297969746852769595420) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1044949476249731208) (lf 9371909865326282195008) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 1135037413930598572) (lf 1044909887320686600) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 7527046286980775231620) (lf 878307491728326696) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 9002857885867424759956) (lf 819747498674798632) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1728595) (lf 1130485979371716622) (lf 1728595) (lf 1728595)) (node (lf 69826975162423) (lf 140747018534926) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 1286173) (lf 98963563241524) (lf 1286173) (lf 1286173)) (node (lf 1548459) (lf 9298059827641410191404) (lf 1548459) (lf 1548459)) (node (lf 1843421) (lf 1130511270958104632) (lf 1843421) (lf 1843421)) (node (lf 1153061709118619886) (lf 8560036937906308562980) (lf 1153061709118619886) (lf 1153061709118619886))) (node (node (lf 8486322024707295297670) (lf 1135019269370642508) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 11953940559313576148996) (lf 7379562419573154644020) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 15906676901) (lf 1152998479547695112) (lf 15906676901) (lf 15906676901)) (node (lf 3506491) (lf 9076734934150581715000) (lf 3506491) (lf 3506491)))) (node (node (node (lf 11208302727) (lf 3359103) (lf 1153055660595642472) (lf 11208302727)) (node (lf 7583686701) (lf 8265042150715703230492) (lf 7583686701) (lf 7583686701)) (node (lf 100344827885064449117683724) (lf 1144024264971518024) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 16040911023) (lf 6051198665889813790732) (lf 16040911023) (lf 16040911023))) (node (node (lf 663565) (lf 810742495423397932) (lf 663565) (lf 663565)) (node (lf 93696104730989123407757334) (lf 918826690477129768) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1098999269451923604) (lf 1130494775867523092) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 135805995245751) (lf 8707691946493453205524) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 1843393) (lf 100066497790006) (lf 1843393) (lf 1843393)) (node (lf 4094009373) (lf 9372080991117006307372) (lf 4094009373) (lf 4094009373)) (node (lf 1585320401457348696) (lf 1130533261996294212) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3293443) (lf 936838888352776228) (lf 3293443) (lf 3293443))) (node (node (lf 57728185999397) (lf 1135030264486920288) (lf 57728185999397) (lf 57728185999397)) (node (lf 12027736550504384708614) (lf 9371864822732938641460) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16577798375) (lf 6789077433839769534472) (lf 16577798375) (lf 16577798375)) (node (lf 3227975) (lf 9076689904751377694788) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 1138821) (lf 3318163) (lf 936857580050448454) (lf 1138821)) (node (lf 1044936279962452104) (lf 9297915703657241051164) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 48933703852101) (lf 900819988549009462) (lf 48933703852101) (lf 48933703852101)) (node (lf 15638241481) (lf 1153012773199069192) (lf 15638241481) (lf 15638241481))) (node (node (lf 900812293645844612) (lf 878307490923020316) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 16308936883) (lf 6641602578033813061672) (lf 16308936883) (lf 16308936883)) (node (lf 16040730823) (lf 1130481580922486792) (lf 16040730823) (lf 16040730823)) (node (lf 16309182643) (lf 1062926485121859596) (lf 16309182643) (lf 16309182643))) (node (node (lf 12147925125) (lf 864786796906020910) (lf 12147925125) (lf 12147925125)) (node (lf 3825655861) (lf 9297942734051098345516) (lf 3825655861) (lf 3825655861)) (node (lf 1108003719927611542) (lf 1130534358420930582) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 140753999036600) (lf 7674584207470803320854) (lf 140753999036600) (lf 140753999036600))) (node (node (lf 125906229469349) (lf 105560633008192) (lf 125906229469349) (lf 125906229469349)) (node (lf 12953575599) (lf 8265006131814288850990) (lf 12953575599) (lf 12953575599)) (node (lf 1990885) (lf 1130537660848177232) (lf 1990885) (lf 1990885)) (node (lf 3375389) (lf 891803991590617126) (lf 3375389) (lf 3375389)))) (node (node (node (lf 4630585349) (lf 3260777) (lf 1153052359779008582) (lf 4630585349)) (node (lf 7315234853) (lf 7895990175650529263644) (lf 7315234853) (lf 7315234853)) (node (lf 128107132035271) (lf 8265042170506912530496) (lf 128107132035271) (lf 128107132035271)) (node (lf 68727060930605) (lf 1153029265873731592) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 42334217805837) (lf 1134992876326379548) (lf 42334217805837) (lf 42334217805837)) (node (lf 101716973740197) (lf 6715425583125804515368) (lf 101716973740197) (lf 101716973740197)) (node (lf 62128917192781) (lf 1130493675819008012) (lf 62128917192781) (lf 62128917192781)) (node (lf 16980549813) (lf 1153011674090078222) (lf 16980549813) (lf 16980549813))) (node (node (lf 5973155863) (lf 864790095440904244) (lf 5973155863) (lf 5973155863)) (node (lf 12416622761) (lf 819749697698054188) (lf 12416622761) (lf 12416622761)) (node (lf 2056413) (lf 1130504672680280102) (lf 2056413) (lf 2056413)) (node (lf 141304224653501) (lf 936831191771381782) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 100617059377319) (lf 1135017065582231619) (lf 100617059377319) (lf 100617059377319)) (node (lf 1153027620231151800) (lf 1008901981559586862) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7047258149) (lf 140754334613612) (lf 7047258149) (lf 7047258149)) (node (lf 3244331) (lf 8707746009480191049784) (lf 3244331) (lf 3244331)))) (node (node (node (lf 13221798021) (lf 3252619) (lf 1062977062656868440) (lf 13221798021)) (node (lf 7449468967) (lf 7527091322972686172188) (lf 7449468967) (lf 7449468967)) (node (lf 15772262603) (lf 1135012667536048192) (lf 15772262603) (lf 15772262603)) (node (lf 1135037413527748780) (lf 140746615881736) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 1215997189164187654) (lf 1008898686447255592) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 1499191) (lf 8265006128515753967656) (lf 1499191) (lf 1499191)) (node (lf 16309215443) (lf 1130504671069667342) (lf 16309215443) (lf 16309215443)) (node (lf 13798700558169410289718) (lf 7674521155976508391444) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 10478164998020038606860) (lf 1135014320561684532) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 2056383) (lf 918828889500385324) (lf 2056383) (lf 2056383)) (node (lf 1810637) (lf 1130531062167699512) (lf 1810637) (lf 1810637)) (node (lf 17249067261) (lf 8560118002699601379364) (lf 17249067261) (lf 17249067261))) (node (node (lf 22542605918217) (lf 1008923977362178134) (lf 22542605918217) (lf 22542605918217)) (node (lf 15369576645) (lf 864790092018352180) (lf 15369576645) (lf 15369576645)) (node (lf 9003074085041038983332) (lf 7674485120582419595272) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3440961) (lf 140749837107256) (lf 3440961) (lf 3440961)))) (node (node (node (lf 13355835527) (lf 3506559) (lf 1153056760375722092) (lf 13355835527)) (node (lf 7583834159) (lf 7896125283639350624284) (lf 7583834159) (lf 7583834159)) (node (lf 130305886871749) (lf 9298167931624653324364) (lf 130305886871749) (lf 130305886871749)) (node (lf 62129856946257) (lf 1153002877862707212) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 12013707411) (lf 864785697394393132) (lf 12013707411) (lf 12013707411)) (node (lf 135802102669463) (lf 963862686750916648) (lf 135802102669463) (lf 135802102669463)) (node (lf 65426915254343) (lf 1130517865612050452) (lf 65426915254343) (lf 65426915254343)) (node (lf 135805189939383) (lf 882786896731209748) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 352291) (lf 1135007169977540662) (lf 352291) (lf 352291)) (node (lf 12953559213) (lf 7527082325669036064814) (lf 12953559213) (lf 12953559213)) (node (lf 15101305041) (lf 140750642249755) (lf 15101305041) (lf 15101305041)) (node (lf 3449251) (lf 9002947946860493013028) (lf 3449251) (lf 3449251))) (node (node (lf 7046766601) (lf 138551552344176) (lf 7046766601) (lf 7046766601)) (node (lf 127008023060679) (lf 9371909858729212428340) (lf 127008023060679) (lf 127008023060679)) (node (lf 16040911047) (lf 675614716802023432) (lf 16040911047) (lf 16040911047)) (node (lf 3457353) (lf 8707800059272789360708) (lf 3457353) (lf 3457353))))) (node (node (node (node (lf 1138823) (lf 3473761) (lf 9076734941847163109446) (lf 1138823)) (node (lf 90068884478223274941366282) (lf 6715389547731715719196) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 48933166948361) (lf 9298077847537477845046) (lf 48933166948361) (lf 48933166948361)) (node (lf 1049465172316979368) (lf 828737104132898824) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 1006739467) (lf 918820090991370268) (lf 1006739467) (lf 1006739467)) (node (lf 8929043885775664726162) (lf 7895981175048344272936) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 13624729743) (lf 1130494775062216712) (lf 13624729743) (lf 13624729743)) (node (lf 68727329300533) (lf 9076861010750892507148) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 5838921751) (lf 963865983540813870) (lf 5838921751) (lf 5838921751)) (node (lf 35737953542185) (lf 7379508371979579588652) (lf 35737953542185) (lf 35737953542185)) (node (lf 6510288969) (lf 1130494776941264932) (lf 6510288969) (lf 6510288969)) (node (lf 1040507) (lf 7231952421693516349462) (lf 1040507) (lf 1040507))) (node (node (lf 8412490009117514285188) (lf 1144019869408149568) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1564855) (lf 7527172397661583638574) (lf 1564855) (lf 1564855)) (node (lf 1990887) (lf 138004547862616) (lf 1990887) (lf 1990887)) (node (lf 3490077) (lf 1153035864956862502) (lf 3490077) (lf 3490077)))) (node (node (node (lf 2483200005) (lf 3244397) (lf 1071971067906162768) (lf 2483200005)) (node (lf 130303739125925) (lf 9371729701549977747484) (lf 130303739125925) (lf 130303739125925)) (node (lf 114912455598217) (lf 7896125303430559924288) (lf 114912455598217) (lf 114912455598217)) (node (lf 139104127639757) (lf 8707754990291166740488) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 95118293049477) (lf 1144021518205829148) (lf 95118293049477) (lf 95118293049477)) (node (lf 134702322573461) (lf 8264952085320225423400) (lf 134702322573461) (lf 134702322573461)) (node (lf 6510223433) (lf 1130517865075179532) (lf 6510223433) (lf 6510223433)) (node (lf 16980549861) (lf 8560172033800502018062) (lf 16980549861) (lf 16980549861))) (node (node (lf 5973155849) (lf 918833285130903604) (lf 5973155849) (lf 5973155849)) (node (lf 1007677) (lf 7896071249239915102252) (lf 1007677) (lf 1007677)) (node (lf 137453719142602) (lf 137999850078246) (lf 137453719142602) (lf 137453719142602)) (node (lf 9445872513899808129212) (lf 1107967979624792086) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 127005875314855) (lf 963882476215304259) (lf 127005875314855) (lf 127005875314855)) (node (lf 680003) (lf 1144009971320356910) (lf 680003) (lf 680003)) (node (lf 7852564517) (lf 1130538762775740532) (lf 7852564517) (lf 7852564517)) (node (lf 3424565) (lf 7674737348549831868472) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1543626759) (lf 3187075) (lf 1108015258624950360) (lf 1543626759)) (node (lf 131403384938639) (lf 9371765730346996776988) (lf 131403384938639) (lf 131403384938639)) (node (lf 15772246155) (lf 918844282663174216) (lf 15772246155) (lf 15772246155)) (node (lf 69826438291503) (lf 9003074032256896827400) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 11745222791) (lf 107213658914856) (lf 11745222791) (lf 11745222791)) (node (lf 65424767508503) (lf 7527172394363048755240) (lf 65424767508503) (lf 65424767508503)) (node (lf 14161584277) (lf 137998239465486) (lf 14161584277) (lf 14161584277)) (node (lf 17114783975) (lf 1153003977911222292) (lf 17114783975) (lf 17114783975))) (node (node (lf 121506572181645) (lf 864791188510081078) (lf 121506572181645) (lf 121506572181645)) (node (lf 1126004373065187498) (lf 963864885774172204) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 14832738461) (lf 1130538758749208632) (lf 14832738461) (lf 14832738461)) (node (lf 17249067201) (lf 882795692824231972) (lf 17249067201) (lf 17249067201))) (node (node (lf 7046766631) (lf 1135024766928781398) (lf 7046766631) (lf 7046766631)) (node (lf 13758931077) (lf 8265042163909842763828) (lf 13758931077) (lf 13758931077)) (node (lf 7047274567) (lf 6051198663690790535176) (lf 7047274567) (lf 7047274567)) (node (lf 3178821) (lf 1153051259327840312) (lf 3178821) (lf 3178821)))) (node (node (node (lf 7305658333200028598407) (lf 774708756574732316) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 7583670313) (lf 9371864809538799108124) (lf 7583670313) (lf 7583670313)) (node (lf 114912724033677) (lf 9372081008709192351820) (lf 114912724033677) (lf 114912724033677)) (node (lf 62129722695761) (lf 1153011673955860492) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 14161436819) (lf 963864884029186092) (lf 14161436819) (lf 14161436819)) (node (lf 105015642742935) (lf 9298167911833444024360) (lf 105015642742935) (lf 105015642742935)) (node (lf 103367511432038939215151174) (lf 1130538756333289492) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16577896633) (lf 1153030366190682132) (lf 16577896633) (lf 16577896633))) (node (node (lf 1400995) (lf 1144021519950659638) (lf 1400995) (lf 1400995)) (node (lf 12685058205) (lf 9297969756748374245422) (lf 12685058205) (lf 12685058205)) (node (lf 843877) (lf 108857557303323) (lf 843877) (lf 843877)) (node (lf 3383707) (lf 140748494929956) (lf 3383707) (lf 3383707))) (node (node (lf 101716168335497) (lf 1144052854756982908) (lf 101716168335497) (lf 101716168335497)) (node (lf 8486466154191170060422) (lf 1135006070466281524) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15503777959) (lf 6125057697579801018376) (lf 15503777959) (lf 15503777959)) (node (lf 3490125) (lf 1044942872669519940) (lf 3490125) (lf 3490125))))) (node (node (node (node (lf 1204363) (lf 3162467) (lf 1098987168514900038) (lf 1204363)) (node (lf 11745452171) (lf 8264916049926136627228) (lf 11745452171) (lf 11745452171)) (node (lf 57729796874249) (lf 9298122883533751631926) (lf 57729796874249) (lf 57729796874249)) (node (lf 15906726059) (lf 9076626821371245559816) (lf 15906726059) (lf 15906726059))) (node (node (lf 13624254603) (lf 1008895937198424092) (lf 13624254603) (lf 13624254603)) (node (lf 31339638464533) (lf 9371720700947792756776) (lf 31339638464533) (lf 31339638464533)) (node (lf 114362766901390) (lf 1130517864806744072) (lf 114362766901390) (lf 114362766901390)) (node (lf 1675403390463279156) (lf 9076464695083194810382) (lf 1675403390463279156) (lf 1675403390463279156))) (node (node (lf 14429642887) (lf 95665028186147) (lf 14429642887) (lf 14429642887)) (node (lf 11511056563710617616424) (lf 810742498443296812) (lf 11511056563710617616424) (lf 11511056563710617616424)) (node (lf 761883) (lf 1130517866685792292) (lf 761883) (lf 761883)) (node (lf 2056427) (lf 8707691947592964833302) (lf 2056427) (lf 2056427))) (node (node (lf 30239724216359) (lf 963880277192015939) (lf 30239724216359) (lf 30239724216359)) (node (lf 2089151) (lf 8265060175009817395246) (lf 2089151) (lf 2089151)) (node (lf 1925315) (lf 17181925464) (lf 1925315) (lf 1925315)) (node (lf 3260709) (lf 8707908129171172032550) (lf 3260709) (lf 3260709)))) (node (node (node (lf 10000343173) (lf 3342703) (lf 8707908152260916215888) (lf 10000343173)) (node (lf 1062952877763674276) (lf 7527082315773431414812) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 936859236700815496) (lf 9371864829330008408128) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 139104127590573) (lf 8560226073697495678984) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 774704907278172292) (lf 810740302842593320) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 103915996881045) (lf 7379517376979811090472) (lf 103915996881045) (lf 103915996881045)) (node (lf 15101206733) (lf 1130534357749841932) (lf 15101206733) (lf 15101206733)) (node (lf 69826975260759) (lf 1153030365788028942) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 1261056277933637640) (lf 1008905283517022260) (lf 1261056277933637640) (lf 1261056277933637640)) (node (lf 417835) (lf 9371810775139363586092) (lf 417835) (lf 417835)) (node (lf 6510321693) (lf 1130537658029604902) (lf 6510321693) (lf 6510321693)) (node (lf 14093884496544902529086) (lf 1153051257046138902) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 6715398561535624495238) (lf 1008918479804039244) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1728707) (lf 7527091336166825705524) (lf 1728707) (lf 1728707)) (node (lf 15638241477) (lf 5460866824533992112136) (lf 15638241477) (lf 15638241477)) (node (lf 3506487) (lf 1153030368606601272) (lf 3506487) (lf 3506487)))) (node (node (node (lf 4764917767) (lf 3416479) (lf 140753863868504) (lf 4764917767)) (node (lf 1071961176664260750) (lf 8265006121918684200988) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 59928820162573) (lf 1008916275210747976) (lf 59928820162573) (lf 59928820162573)) (node (lf 140203773485231) (lf 1153056753664835592) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 122893) (lf 783720896249823267) (lf 122893) (lf 122893)) (node (lf 93694038668630720082395158) (lf 9298059825442386935848) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 134155184259268) (lf 1130537656418992142) (lf 134155184259268) (lf 134155184259268)) (node (lf 16577781943) (lf 7231952420594004721684) (lf 16577781943) (lf 16577781943))) (node (node (lf 1564815) (lf 918834384642531382) (lf 1564815) (lf 1564815)) (node (lf 8389140541) (lf 9298167914032467279916) (lf 8389140541) (lf 8389140541)) (node (lf 8523604055) (lf 107758045659163) (lf 8523604055) (lf 8523604055)) (node (lf 17248821441) (lf 891802892078989348) (lf 17248821441) (lf 17248821441))) (node (node (lf 3825541157) (lf 123152819290179) (lf 3825541157) (lf 3825541157)) (node (lf 12027736550504451858498) (lf 7896125296833490157620) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 7986798663) (lf 666607517547266056) (lf 7986798663) (lf 7986798663)) (node (lf 3293509) (lf 891820484265033796) (lf 3293509) (lf 3293509)))) (node (node (node (lf 598025) (lf 783712101566103580) (lf 598025) (lf 598025)) (node (lf 532521) (lf 9371909845535072895004) (lf 532521) (lf 532521)) (node (lf 130305886822541) (lf 1144031961552912470) (lf 130305886822541) (lf 130305886822541)) (node (lf 13577312605488510992464) (lf 9002839847275296391180) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 3556941843) (lf 1008900880973979692) (lf 3556941843) (lf 3556941843)) (node (lf 9076653869361651925158) (lf 9372080988917983051816) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 135804116164807) (lf 1130504671606538262) (lf 135804116164807) (lf 135804116164807)) (node (lf 17248985321) (lf 1153035863748902932) (lf 17248985321) (lf 17248985321))) (node (node (lf 88255274414894044227608610) (lf 918839882200670272) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 16980091037) (lf 7527091332868290822190) (lf 16980091037) (lf 16980091037)) (node (lf 876647) (lf 1130534361642156102) (lf 876647) (lf 876647)) (node (lf 3244303) (lf 1153052357497307172) (lf 3244303) (lf 3244303))) (node (node (lf 128105521160357) (lf 6420223628153316507676) (lf 128105521160357) (lf 128105521160357)) (node (lf 57729259987013) (lf 7527136373262611120182) (lf 57729259987013) (lf 57729259987013)) (node (lf 13282160193960349040712) (lf 8560027915313891016712) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3424599) (lf 140750642413636) (lf 3424599) (lf 3424599)))))) (node (node (node (node (node (lf 548871) (lf 3473755) (lf 1153051260133146692) (lf 548871)) (node (lf 1044928033423917192) (lf 7527028272577902870556) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 57730333745223) (lf 9371810780636921724982) (lf 57730333745223) (lf 57730333745223)) (node (lf 13282160193960214593576) (lf 747672310840082440) (lf 13282160193960214593576) (lf 13282160193960214593576))) (node (node (lf 92368171745412) (lf 878301993364799516) (lf 92368171745412) (lf 92368171745412)) (node (lf 3691421747) (lf 1144000075715706908) (lf 3691421747) (lf 3691421747)) (node (lf 8707854109071898083468) (lf 1144052852273938544) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16443662515) (lf 936825694213242892) (lf 16443662515) (lf 16443662515))) (node (node (lf 99516339626117) (lf 1135014320024813612) (lf 99516339626117) (lf 99516339626117)) (node (lf 1515577) (lf 7895990184446622285868) (lf 1515577) (lf 1515577)) (node (lf 118211594469526) (lf 137998776336406) (lf 118211594469526) (lf 118211594469526)) (node (lf 1153056760913526968) (lf 9076843000750429503508) (lf 1153056760913526968) (lf 1153056760913526968))) (node (node (lf 95119098552453) (lf 1008911876090257472) (lf 95119098552453) (lf 95119098552453)) (node (lf 8523341879) (lf 7379562416274619760686) (lf 8523341879) (lf 8523341879)) (node (lf 106994141370981130044981282) (lf 1130531063778312272) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3408153) (lf 7674728331454972461094) (lf 3408153) (lf 3408153)))) (node (node (node (lf 7158066364012550996100) (lf 3178857) (lf 9076861042636729712710) (lf 7158066364012550996100)) (node (lf 7315234859) (lf 6715398554930970476572) (lf 7315234859) (lf 7315234859)) (node (lf 114912455614661) (lf 1144014369366868022) (lf 114912455614661) (lf 114912455614661)) (node (lf 68726792478797) (lf 8560172030501967134728) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 3020136461) (lf 85769423708188) (lf 3020136461) (lf 3020136461)) (node (lf 93091568025198314593337380) (lf 8264925063722461151272) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 53331750395977) (lf 1130537656016338952) (lf 53331750395977) (lf 53331750395977)) (node (lf 139104664576181) (lf 7305649321597894688782) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 5972877333) (lf 819754099167117364) (lf 5972877333) (lf 5972877333)) (node (lf 12953526455) (lf 7527091331768779194412) (lf 12953526455) (lf 12953526455)) (node (lf 104576584825608356753915930) (lf 1130537657895387172) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 14020088513050138345532) (lf 1153029266813255702) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 88859811084653856798556166) (lf 109962102440008) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12953559225) (lf 963865985285799982) (lf 12953559225) (lf 12953559225)) (node (lf 7315726437) (lf 140754334580840) (lf 7315726437) (lf 7315726437)) (node (lf 3260711) (lf 7305793459875714990136) (lf 3260711) (lf 3260711)))) (node (node (node (lf 13221601413) (lf 3277173) (lf 9076861048134287851600) (lf 13221601413)) (node (lf 1433647) (lf 9371756723147742019612) (lf 1433647) (lf 1433647)) (node (lf 1663051) (lf 1008911877164236864) (lf 1663051) (lf 1663051)) (node (lf 1067481769849749676) (lf 1062924286098604040) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 918828892453707908) (lf 900812295390167080) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 9002839869819446395028) (lf 7379562412976084877352) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1761491) (lf 1130493675953225742) (lf 1761491) (lf 1761491)) (node (lf 69826975031351) (lf 8707908115977032499214) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 10478020865789331144716) (lf 107214464221236) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 2056381) (lf 9371846803936382615596) (lf 2056381) (lf 2056381)) (node (lf 15101305037) (lf 1130512370469748792) (lf 15101305037) (lf 15101305037)) (node (lf 1153061709118619838) (lf 8707610890496253411364) (lf 1153061709118619838) (lf 1153061709118619838))) (node (node (lf 1384489) (lf 1144026463994478659) (lf 1384489) (lf 1384489)) (node (lf 11953940561512599404548) (lf 7527136372163099492404) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 16443547845) (lf 5460875831733246869512) (lf 16443547845) (lf 16443547845)) (node (lf 3350935) (lf 1153035866164822072) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13355786375) (lf 3383707) (lf 9076870070726705397868) (lf 13355786375)) (node (lf 385065) (lf 900805694897848348) (lf 385065) (lf 385065)) (node (lf 100344827939109294114947084) (lf 963882477960216652) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 17114718383) (lf 6789068428839538032652) (lf 17114718383) (lf 17114718383))) (node (node (lf 663561) (lf 878300894926897196) (lf 663561) (lf 663561)) (node (lf 93696104730988573316399126) (lf 9298077839840896450600) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 134155184144532) (lf 1130504671472320532) (lf 134155184144532) (lf 134155184144532)) (node (lf 140204310323415) (lf 8781478922788425629716) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 15033958556) (lf 100063074869302) (lf 15033958556) (lf 15033958556)) (node (lf 8389107757) (lf 6715425586424339398702) (lf 8389107757) (lf 8389107757)) (node (lf 1585320401457348688) (lf 1130534361507938372) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3318163) (lf 8560226089090658467876) (lf 3318163) (lf 3318163))) (node (node (lf 57727112224777) (lf 1144037459110920259) (lf 57727112224777) (lf 57727112224777)) (node (lf 14430052551) (lf 8265105214304626065460) (lf 14430052551) (lf 14430052551)) (node (lf 15638257863) (lf 7231799291609604079624) (lf 15638257863) (lf 15638257863)) (node (lf 3260743) (lf 1153030369411907652) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 1204357) (lf 3375457) (lf 8560226107782356140102) (lf 1204357)) (node (lf 1400875) (lf 9371702679952213475356) (lf 1400875) (lf 1400875)) (node (lf 57729796874309) (lf 9298059833138968330294) (lf 57729796874309) (lf 57729796874309)) (node (lf 15638241449) (lf 7231952413996934955016) (lf 15638241449) (lf 15638241449))) (node (node (lf 109962438189190) (lf 900805692213452828) (lf 109962438189190) (lf 109962438189190)) (node (lf 12282388627) (lf 7084324435803647606824) (lf 12282388627) (lf 12282388627)) (node (lf 14027382927) (lf 1130484879457419272) (lf 14027382927) (lf 14027382927)) (node (lf 9224480056519836713138) (lf 1107962482066653196) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 810733704834072708) (lf 864786790463569966) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 35737953558569) (lf 9371729710346070769708) (lf 35737953558569) (lf 35737953558569)) (node (lf 53332287348809) (lf 1130537656955863062) (lf 53332287348809) (lf 53332287348809)) (node (lf 140753864818872) (lf 1153011674626949142) (lf 140753864818872) (lf 140753864818872))) (node (node (lf 99517413499013) (lf 1135012670153392192) (lf 99517413499013) (lf 99517413499013)) (node (lf 1581247) (lf 864786793483468846) (lf 1581247) (lf 1581247)) (node (lf 1876163) (lf 1130538760359821392) (lf 1876163) (lf 1876163)) (node (lf 3391773) (lf 1153030367398641702) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1409392645) (lf 3309929) (lf 1153055658313941062) (lf 1409392645)) (node (lf 7315234829) (lf 8264925057125391384604) (lf 7315234829) (lf 7315234829)) (node (lf 114912455614601) (lf 900825486107148352) (lf 114912455614601) (lf 114912455614601)) (node (lf 62129722466349) (lf 7674737322161552801800) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 95118293049483) (lf 1135014318951071772) (lf 95118293049483) (lf 95118293049483)) (node (lf 101716973740181) (lf 7084360464600666636328) (lf 101716973740181) (lf 101716973740181)) (node (lf 6510223437) (lf 1130494775330652172) (lf 6510223437) (lf 6510223437)) (node (lf 2007269) (lf 7231952417295469838350) (lf 2007269) (lf 2007269))) (node (node (lf 3825377289) (lf 864790088998453300) (lf 3825377289) (lf 3825377289)) (node (lf 12953526441) (lf 9297978762848117375020) (lf 12953526441) (lf 12953526441)) (node (lf 1728715) (lf 1130511269750145062) (lf 1728715) (lf 1728715)) (node (lf 9445872513900345131228) (lf 9076734915458884042774) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 96218610196615) (lf 1135017070347386952) (lf 96218610196615) (lf 96218610196615)) (node (lf 565315) (lf 9298167915131978907694) (lf 565315) (lf 565315)) (node (lf 7852630117) (lf 1130537662861443182) (lf 7852630117) (lf 7852630117)) (node (lf 3326251) (lf 9002893914660080746552) (lf 3326251) (lf 3326251)))) (node (node (node (lf 1105927) (lf 3277175) (lf 1099005860212703320) (lf 1105927)) (node (lf 7449468943) (lf 8264961085922410414108) (lf 7449468943) (lf 7449468943)) (node (lf 13758980235) (lf 1144019866925006912) (lf 13758980235) (lf 13758980235)) (node (lf 1957999) (lf 8707908112678497615880) (lf 1957999) (lf 1957999))) (node (node (lf 11745222795) (lf 1008913530189774888) (lf 11745222795) (lf 11745222795)) (node (lf 65424767508531) (lf 864783494948585512) (lf 65424767508531) (lf 65424767508531)) (node (lf 14430134419) (lf 1130511268139532302) (lf 14430134419) (lf 14430134419)) (node (lf 17114783987) (lf 675621313871790100) (lf 17114783987) (lf 17114783987))) (node (node (lf 10537312397) (lf 1144013272338382900) (lf 10537312397) (lf 10537312397)) (node (lf 1466539) (lf 9298077842039919706156) (lf 1466539) (lf 1466539)) (node (lf 2072797) (lf 1130533261190987832) (lf 2072797) (lf 2072797)) (node (lf 141304359002337) (lf 1153022670682914852) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 57727112241189) (lf 117655261069379) (lf 57727112241189) (lf 57727112241189)) (node (lf 13490495621) (lf 9298023803242437673012) (lf 13490495621) (lf 13490495621)) (node (lf 1892455) (lf 639585919782993928) (lf 1892455) (lf 1892455)) (node (lf 3506497) (lf 1153049060304551992) (lf 3506497) (lf 3506497)))) (node (node (node (lf 11208417415) (lf 3539327) (lf 11208417415) (lf 11208417415)) (node (lf 925743) (lf 8265060165114212745244) (lf 925743) (lf 925743)) (node (lf 112713566560397) (lf 9371954907919625748556) (lf 112713566560397) (lf 112713566560397)) (node (lf 7584211053) (lf 1153003977374351372) (lf 7584211053) (lf 7584211053))) (node (node (lf 14161191059) (lf 864785690951942188) (lf 14161191059) (lf 14161191059)) (node (lf 100617327796375) (lf 9298122875837170237480) (lf 100617327796375) (lf 100617327796375)) (node (lf 48934106488855) (lf 137998642118676) (lf 48934106488855) (lf 48934106488855)) (node (lf 9372058511608756486326) (lf 9076680871163843870740) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 417827) (lf 1135014320695902262) (lf 417827) (lf 417827)) (node (lf 12953559197) (lf 7896017207143898185774) (lf 12953559197) (lf 12953559197)) (node (lf 17248821469) (lf 140750642700356) (lf 17248821469) (lf 17248821469)) (node (lf 3482023) (lf 9076734923155465437220) (lf 3482023) (lf 3482023))) (node (node (lf 101716168335525) (lf 139648916504688) (lf 101716168335525) (lf 101716168335525)) (node (lf 15503909063) (lf 1008905280094470196) (lf 15503909063) (lf 15503909063)) (node (lf 16040911015) (lf 8559964864919107715080) (lf 16040911015) (lf 16040911015)) (node (lf 3375437) (lf 9002947964452679057476) (lf 3375437) (lf 3375437))))) (node (node (node (node (lf 1204359) (lf 3490145) (lf 1153035867104346182) (lf 1204359)) (node (lf 11745468587) (lf 7084324429206577840156) (lf 11745468587) (lf 11745468587)) (node (lf 57729259970569) (lf 9371864823832450269238) (lf 57729259970569) (lf 57729259970569)) (node (lf 7449976939) (lf 8560117987306438590472) (lf 7449976939) (lf 7449976939))) (node (node (lf 80396297311661228071944203) (lf 918841536836894748) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 1482805) (lf 8264916056523206393896) (lf 1482805) (lf 1482805)) (node (lf 16040681615) (lf 1130504670667014152) (lf 16040681615) (lf 16040681615)) (node (lf 1675407238955417700) (lf 1153051256375050252) (lf 1675407238955417700) (lf 1675407238955417700))) (node (node (lf 12282159251) (lf 1008901984982138926) (lf 12282159251) (lf 12282159251)) (node (lf 4362543157) (lf 7527082324569524437036) (lf 4362543157) (lf 4362543157)) (node (lf 778333) (lf 1130504672546062372) (lf 778333) (lf 778333)) (node (lf 2072827) (lf 7674674279463350894614) (lf 2072827) (lf 2072827))) (node (node (lf 8412526037914533249156) (lf 1144019866924638272) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 17114325175) (lf 8265042160611307880494) (lf 17114325175) (lf 17114325175)) (node (lf 1892547) (lf 138004682096728) (lf 1892547) (lf 1892547)) (node (lf 3522845) (lf 1044926379995103270) (lf 3522845) (lf 3522845)))) (node (node (node (lf 4630683653) (lf 3162479) (lf 1098992666073038928) (lf 4630683653)) (node (lf 130304812884133) (lf 6715425576528734748700) (lf 130304812884133) (lf 130304812884133)) (node (lf 128106595131529) (lf 8265060184905422045248) (lf 128106595131529) (lf 128106595131529)) (node (lf 139104127639725) (lf 9076689871766028861448) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 112710479093893) (lf 774711505823563816) (lf 112710479093893) (lf 112710479093893)) (node (lf 103916265447573) (lf 810740299420041256) (lf 103916265447573) (lf 103916265447573)) (node (lf 7583965257) (lf 137998105247756) (lf 7583965257) (lf 7583965257)) (node (lf 139104664461493) (lf 1153029266276384782) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 1261038683465875464) (lf 963869287243235380) (lf 1261038683465875464) (lf 1261038683465875464)) (node (lf 516147) (lf 8265006130714777223212) (lf 516147) (lf 516147)) (node (lf 1810525) (lf 1130531060959739942) (lf 1810525) (lf 1810525)) (node (lf 9335178535360133824700) (lf 140747555405846) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 100617059360903) (lf 963882483530252364) (lf 100617059360903) (lf 100617059360903)) (node (lf 1614019) (lf 9372080992216517935150) (lf 1614019) (lf 1614019)) (node (lf 6778560549) (lf 140754334679156) (lf 6778560549) (lf 6778560549)) (node (lf 3359031) (lf 891813887195267128) (lf 3359031) (lf 3359031)))) (node (node (node (lf 2617368583) (lf 3219847) (lf 140753326932056) (lf 2617368583)) (node (lf 855780147877691534) (lf 7379562406379015110684) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1679437) (lf 8265105225299742343240) (lf 1679437) (lf 1679437)) (node (lf 13503521126143666995246) (lf 9076861008551869251592) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 1171591) (lf 1134999476013858856) (lf 1171591) (lf 1171591)) (node (lf 65424633258023) (lf 7896107275837910876200) (lf 65424633258023) (lf 65424633258023)) (node (lf 16443482309) (lf 1130531059349127182) (lf 16443482309) (lf 16443482309)) (node (lf 17114783959) (lf 6789140490831622602772) (lf 17114783959) (lf 17114783959))) (node (node (lf 990895282651824268) (lf 900819991971561526) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 1548349) (lf 9298122878036193493036) (lf 1548349) (lf 1548349)) (node (lf 16980353181) (lf 140754334187576) (lf 16980353181) (lf 16980353181)) (node (lf 17249050849) (lf 8560172045895129923620) (lf 17249050849) (lf 17249050849))) (node (node (lf 31338833174537) (lf 1144031961552699459) (lf 31338833174537) (lf 31338833174537)) (node (lf 125907840311429) (lf 900818889037381684) (lf 125907840311429) (lf 125907840311429)) (node (lf 7047274535) (lf 6124985639985762959368) (lf 7047274535) (lf 7047274535)) (node (lf 3195205) (lf 1153052358839484472) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1122313) (lf 774704902311346204) (lf 1122313) (lf 1122313)) (node (lf 532525) (lf 8265105201110486532124) (lf 532525) (lf 532525)) (node (lf 130306155323533) (lf 1008923971792142422) (lf 130306155323533) (lf 130306155323533)) (node (lf 7584194665) (lf 6789149493632830849036) (lf 7584194665) (lf 7584194665))) (node (node (lf 945853788350218387) (lf 963877534184423468) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 135802505322663) (lf 9371954888128416448552) (lf 135802505322663) (lf 135802505322663)) (node (lf 103366625961301253300994070) (lf 140754333892628) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 17249001705) (lf 936830092259754004) (lf 17249001705) (lf 17249001705))) (node (node (lf 1466531) (lf 900825489529700416) (lf 1466531) (lf 1466531)) (node (lf 16980091061) (lf 9371756733043346669614) (lf 16980091061) (lf 16980091061)) (node (lf 876645) (lf 138001997561926) (lf 876645) (lf 876645)) (node (lf 3522827) (lf 8707908128071660404772) (lf 3522827) (lf 3522827))) (node (node (lf 128105521160359) (lf 1144052852273938499) (lf 128105521160359) (lf 128105521160359)) (node (lf 1646665) (lf 1144013269855240244) (lf 1646665) (lf 1646665)) (node (lf 9076870068535266164902) (lf 6789140484234552836104) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3539277) (lf 1062957271447437380) (lf 3539277) (lf 3539277))))) (node (node (node (node (lf 1335435) (lf 3228003) (lf 1107994367903858758) (lf 1335435)) (node (lf 15772016811) (lf 774704905331245084) (lf 15772016811) (lf 15772016811)) (node (lf 57730333745161) (lf 1008906379606097974) (lf 57730333745161) (lf 57730333745161)) (node (lf 16040943819) (lf 1153022668803866632) (lf 16040943819) (lf 16040943819))) (node (node (lf 909820592747806859) (lf 1008892084880957468) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 64325255864357) (lf 6641611585233067819048) (lf 64325255864357) (lf 64325255864357)) (node (lf 130855844003982) (lf 137997836812296) (lf 130855844003982) (lf 130855844003982)) (node (lf 1675407238955302964) (lf 7305586271203111387150) (lf 1675407238955302964) (lf 1675407238955302964))) (node (node (lf 14429905047) (lf 95668451278894) (lf 14429905047) (lf 14429905047)) (node (lf 106115288719541) (lf 9297969755648862617644) (lf 106115288719541) (lf 106115288719541)) (node (lf 778315) (lf 137999715860516) (lf 778315) (lf 778315)) (node (lf 2072701) (lf 9076626829067826954262) (lf 2072701) (lf 2072701))) (node (node (lf 30239724199943) (lf 963880284506996808) (lf 30239724199943) (lf 30239724199943)) (node (lf 1581121) (lf 918829989012013102) (lf 1581121) (lf 1581121)) (node (lf 1925283) (lf 1130533264412213352) (lf 1925283) (lf 1925283)) (node (lf 3309861) (lf 1153049059096592422) (lf 3309861) (lf 3309861)))) (node (node (node (lf 11074084997) (lf 3457393) (lf 9003056057440805912656) (lf 11074084997)) (node (lf 1062944631225090188) (lf 7896017197248293535772) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 8560226109437932765320) (lf 8265105220901695832128) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 130307497500845) (lf 8707800026287440527368) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 918820095354028164) (lf 878300894658461736) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 134702322458773) (lf 7527091329569755938856) (lf 134702322458773) (lf 134702322458773)) (node (lf 15101206729) (lf 1130537656284774412) (lf 15101206729) (lf 15101206729)) (node (lf 69826975260727) (lf 936826793724870670) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 1261056277933621256) (lf 1008905279020490804) (lf 1261056277933621256) (lf 1261056277933621256)) (node (lf 94905178124558540946620442) (lf 7896107278036934131756) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 8389369933) (lf 1130538757541249062) (lf 8389369933) (lf 8389369933)) (node (lf 14093884496544902398014) (lf 1153055655092715542) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 8486322024707362447522) (lf 112157702848579) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 1613893) (lf 8264961099116549947444) (lf 1613893) (lf 1613893)) (node (lf 15638241445) (lf 6789032397843495747592) (lf 15638241445) (lf 15638241445)) (node (lf 3277113) (lf 936849883469054008) (lf 3277113) (lf 3277113)))) (node (node (node (lf 4765048839) (lf 3473789) (lf 8781713156148537688168) (lf 4765048839)) (node (lf 1071961176664227982) (lf 864776897878818844) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 59928551661581) (lf 9298167929425630068808) (lf 59928551661581) (lf 59928551661581)) (node (lf 16040943791) (lf 7674485122781442850828) (lf 16040943791) (lf 16040943791))) (node (node (lf 122889) (lf 783720904101576748) (lf 122889) (lf 122889)) (node (lf 93696104730989123407855654) (lf 9371846801737359360040) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 120960373522580) (lf 1130538755930636302) (lf 120960373522580) (lf 120960373522580)) (node (lf 16577650871) (lf 7674674278363839266836) (lf 16577650871) (lf 16577650871))) (node (node (lf 12751913102) (lf 1008906383028650038) (lf 12751913102) (lf 12751913102)) (node (lf 4094074925) (lf 9371954890327439704108) (lf 4094074925) (lf 4094074925)) (node (lf 1843297) (lf 107760394633284) (lf 1843297) (lf 1843297)) (node (lf 1157564759124213952) (lf 8560181053094384680996) (lf 1157564759124213952) (lf 1157564759124213952))) (node (node (lf 2751766537) (lf 123158389456992) (lf 2751766537) (lf 2751766537)) (node (lf 12027664485213765386246) (lf 8265060178308352278580) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 7986798631) (lf 8559955857719852957704) (lf 7986798631) (lf 7986798631)) (node (lf 3342661) (lf 8560181070686570725444) (lf 3342661) (lf 3342661)))) (node (node (node (lf 4899282953) (lf 878297595318222876) (lf 4899282953) (lf 4899282953)) (node (lf 7583834153) (lf 1008892085954936860) (lf 7583834153) (lf 7583834153)) (node (lf 8707854109071898132676) (lf 9372081014206750490710) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1990771) (lf 1153022669072302092) (lf 1990771) (lf 1990771))) (node (node (lf 3557007381) (lf 1008913530458210348) (lf 3557007381) (lf 3557007381)) (node (lf 9076653869361651925142) (lf 6641611587432091074604) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 118211661586583) (lf 882787998591647766) (lf 118211661586583) (lf 118211661586583)) (node (lf 17248985273) (lf 1044916484390453268) (lf 17248985273) (lf 17248985273))) (node (node (lf 88255274378863047984037892) (lf 963875884313002048) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 4362592311) (lf 7896026214343152943150) (lf 4362592311) (lf 4362592311)) (node (lf 942183) (lf 1130537660177088582) (lf 942183) (lf 942183)) (node (lf 3293455) (lf 7231952430489609371686) (lf 3293455) (lf 3293455))) (node (node (lf 128104447385737) (lf 6641584557038233780252) (lf 128104447385737) (lf 128104447385737)) (node (lf 40136939708425) (lf 7896071254737473241142) (lf 40136939708425) (lf 40136939708425)) (node (lf 13282160193960349040680) (lf 8707601867903835865096) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3490135) (lf 9003056050843736145988) (lf 3490135) (lf 3490135)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3490139) (lf 9076870048736472842308) (lf 77978150488493595035746308)) (node (lf 8560118005452542083208) (lf 8264898035527627112476) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 48933166964745) (lf 7527172402059630149686) (lf 48933166964745) (lf 48933166964745)) (node (lf 15638257865) (lf 8560036922513145774088) (lf 15638257865) (lf 15638257865))) (node (node (lf 109960357789828) (lf 864780749122306076) (lf 109960357789828) (lf 109960357789828)) (node (lf 12282405043) (lf 9372080982320913285148) (lf 12282405043) (lf 12282405043)) (node (lf 14027415751) (lf 17181925403) (lf 14027415751) (lf 14027415751)) (node (lf 16577880275) (lf 8707800028486463782924) (lf 16577880275) (lf 16577880275))) (node (node (lf 10537312389) (lf 878300895061114926) (lf 10537312389) (lf 10537312389)) (node (lf 35737953558581) (lf 8264925065921484406828) (lf 35737953558581) (lf 35737953558581)) (node (lf 135254360342678) (lf 1130531059885998102) (lf 135254360342678) (lf 135254360342678)) (node (lf 140753999134904) (lf 1153049057888632852) (lf 140753999134904) (lf 140753999134904))) (node (node (lf 125905692598437) (lf 1008913531800387648) (lf 125905692598437) (lf 125905692598437)) (node (lf 8523341871) (lf 7527136368864564609070) (lf 8523341871) (lf 8523341871)) (node (lf 1892581) (lf 1130533262801600592) (lf 1892581) (lf 1892581)) (node (lf 3424537) (lf 882796792335859750) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1089541) (lf 3211625) (lf 1153051260267364422) (lf 1089541)) (node (lf 59926403964965) (lf 7084333436405832597532) (lf 59926403964965) (lf 59926403964965)) (node (lf 128106595147973) (lf 7527172407557188288576) (lf 128106595147973) (lf 128106595147973)) (node (lf 68727060930661) (lf 8707745983091911983112) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 5167620109) (lf 107212853608476) (lf 5167620109) (lf 5167620109)) (node (lf 93091568025198314593337364) (lf 783718701655769128) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 62127843418185) (lf 1130538755527983112) (lf 62127843418185) (lf 62127843418185)) (node (lf 16980549861) (lf 7674584203072756809742) (lf 16980549861) (lf 16980549861))) (node (node (lf 3825393673) (lf 819754092724666420) (lf 3825393673) (lf 3825393673)) (node (lf 12416639145) (lf 7896026213243641315372) (lf 12416639145) (lf 12416639145)) (node (lf 1810643) (lf 1130538757407031332) (lf 1810643) (lf 1810643)) (node (lf 114852565098911132447113276) (lf 7674737329858134196246) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 88859811120682653817520134) (lf 109958679560259) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 17248559293) (lf 9298122879135705120814) (lf 17248559293) (lf 17248559293)) (node (lf 7852597349) (lf 1130534364192292972) (lf 7852597349) (lf 7852597349)) (node (lf 3309863) (lf 7674728341350577111096) (lf 3309863) (lf 3309863)))) (node (node (node (lf 11074183301) (lf 3309941) (lf 1153051260938453072) (lf 11074183301)) (node (lf 7449468971) (lf 7084369465202851627036) (lf 7449468971) (lf 7449468971)) (node (lf 5167996939) (lf 9298167925027583557696) (lf 5167996939) (lf 5167996939)) (node (lf 1135037413930401964) (lf 1098953083654438920) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 1171471) (lf 918841537642201128) (lf 1171471) (lf 1171471)) (node (lf 9002857884217955877012) (lf 7527136365566029725736) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1990867) (lf 1130494775464869902) (lf 1990867) (lf 1990867)) (node (lf 13798732086116386390102) (lf 9076861011850404134926) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 10478164980977407000588) (lf 1135006073083625524) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1564851) (lf 7896125292435443646508) (lf 1564851) (lf 1564851)) (node (lf 16980386013) (lf 1130517868027969592) (lf 16980386013) (lf 16980386013)) (node (lf 1153061709118554302) (lf 1153012775078117412) (lf 1153061709118554302) (lf 1153061709118554302))) (node (node (lf 2751782949) (lf 1144026468625399884) (lf 2751782949) (lf 2751782949)) (node (lf 13758963909) (lf 7896071253637961613364) (lf 13758963909) (lf 13758963909)) (node (lf 16443547813) (lf 5534662808028219293704) (lf 16443547813) (lf 16443547813)) (node (lf 3375425) (lf 1044936275599753272) (lf 3375425) (lf 3375425)))) (node (node (node (lf 10134610055) (lf 3408255) (lf 9076897092324469669996) (lf 10134610055)) (node (lf 7583686697) (lf 9298059818845317169180) (lf 7583686697) (lf 7583686697)) (node (lf 100344827939109294114897932) (lf 9371909871923351961676) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1144045712696983726) (lf 7674512144379207122956) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 1225023080049508360) (lf 819749701120606252) (lf 1225023080049508360) (lf 1225023080049508360)) (node (lf 101717107859607) (lf 9371864816135868874792) (lf 101717107859607) (lf 101717107859607)) (node (lf 1761367) (lf 1130511268542185492) (lf 1761367) (lf 1761367)) (node (lf 140204310323383) (lf 1153022669609173012) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 303139) (lf 107214598438966) (lf 303139) (lf 303139)) (node (lf 8389107741) (lf 7084360467899201519662) (lf 8389107741) (lf 8389107741)) (node (lf 1585320401457315920) (lf 1130537660042870852) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3350935) (lf 8707800041680603316260) (lf 3350935) (lf 3350935))) (node (node (lf 3825541129) (lf 138549404860528) (lf 3825541129) (lf 3825541129)) (node (lf 15503794375) (lf 963869283820683316) (lf 15503794375) (lf 15503794375)) (node (lf 15638257831) (lf 7305586267904576503816) (lf 15638257831) (lf 15638257831)) (node (lf 3293511) (lf 936856480538820676) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 1335429) (lf 3408225) (lf 8707800060372300988486) (lf 1335429)) (node (lf 3154485291) (lf 6420241642551826022428) (lf 3154485291) (lf 3154485291)) (node (lf 44535120437257) (lf 8265060179407863906358) (lf 44535120437257) (lf 44535120437257)) (node (lf 128108474212521) (lf 7305739390291907379208) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 109962438189188) (lf 900827138327379996) (lf 109962438189188) (lf 109962438189188)) (node (lf 16308953267) (lf 7379472340983537303592) (lf 16308953267) (lf 16308953267)) (node (lf 16040730767) (lf 1130485978969063432) (lf 16040730767) (lf 16040730767)) (node (lf 2007157) (lf 140746884317196) (lf 2007157) (lf 2007157))) (node (node (lf 1237015) (lf 900815593925050414) (lf 1237015) (lf 1237015)) (node (lf 4362543159) (lf 6715425585324827770924) (lf 4362543159) (lf 4362543159)) (node (lf 6510288983) (lf 1130538756467507222) (lf 6510288983) (lf 6510288983)) (node (lf 2056315) (lf 7674593214670058078230) (lf 2056315) (lf 2056315))) (node (node (lf 125906229502117) (lf 1135012667535679552) (lf 125906229502117) (lf 125906229502117)) (node (lf 17114341567) (lf 9298023799943902789678) (lf 17114341567) (lf 17114341567)) (node (lf 1876131) (lf 140754334384208) (lf 1876131) (lf 1876131)) (node (lf 3440925) (lf 8560226090190170095654) (lf 3440925) (lf 3440925)))) (node (node (node (lf 2483134469) (lf 3342697) (lf 1044949469739286608) (lf 2483134469)) (node (lf 59926403915789) (lf 783712104586002460) (lf 59926403915789) (lf 59926403915789)) (node (lf 128106595147913) (lf 9298059838636526469184) (lf 128106595147913) (lf 128106595147913)) (node (lf 68726792233005) (lf 891787498916200456) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 112710479093899) (lf 1144003926019784732) (lf 112710479093899) (lf 112710479093899)) (node (lf 99517816152213) (lf 7379508369780556333096) (lf 99517816152213) (lf 99517816152213)) (node (lf 7583965261) (lf 1130504670935449612) (lf 7583965261) (lf 7583965261)) (node (lf 16443547829) (lf 7674674275065304383502) (lf 16443547829) (lf 16443547829))) (node (node (lf 5972860937) (lf 878307492533633076) (lf 5972860937) (lf 5972860937)) (node (lf 516157) (lf 7379562415175108132908) (lf 516157) (lf 516157)) (node (lf 2056403) (lf 1130512369261789222) (lf 2056403) (lf 2056403)) (node (lf 9445872513900345131196) (lf 1153035863883120662) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 127005338443943) (lf 1144024264971190339) (lf 127005338443943) (lf 127005338443943)) (node (lf 581699) (lf 9371954891426951331886) (lf 581699) (lf 581699)) (node (lf 7315693605) (lf 1130538762373087342) (lf 7315693605) (lf 7315693605)) (node (lf 3375413) (lf 9076680890955053170744) (lf 3375413) (lf 3375413)))) (node (node (node (lf 2617319431) (lf 3342711) (lf 1108013059601662040) (lf 2617319431)) (node (lf 61026049777679) (lf 819740901605031964) (lf 61026049777679) (lf 61026049777679)) (node (lf 1925323) (lf 9372081002112122585152) (lf 1925323) (lf 1925323)) (node (lf 69826572574767) (lf 9076842994153359736840) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 1171595) (lf 92369916395560) (lf 1171595) (lf 1171595)) (node (lf 31339772698647) (lf 9298023796645367906344) (lf 31339772698647) (lf 31339772698647)) (node (lf 16309182611) (lf 1130512367651176462) (lf 16309182611) (lf 16309182611)) (node (lf 16577880279) (lf 8559964871516177481748) (lf 16577880279) (lf 16577880279))) (node (node (lf 12684861581) (lf 1144013269854871604) (lf 12684861581) (lf 12684861581)) (node (lf 2056371) (lf 9371864818334892130348) (lf 2056371) (lf 2056371)) (node (lf 1810589) (lf 1130534360702631992) (lf 1810589) (lf 1810589)) (node (lf 141304359002305) (lf 7305793448880598712356) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 3825541159) (lf 117660831318102) (lf 3825541159) (lf 3825541159)) (node (lf 125907571875973) (lf 9371810779537410097204) (lf 125907571875973) (lf 125907571875973)) (node (lf 7449944167) (lf 1152999579059339272) (lf 7449944167) (lf 7449944167)) (node (lf 3522881) (lf 9003074058645175894072) (lf 3522881) (lf 3522881)))) (node (node (node (lf 13355901063) (lf 756694358065217564) (lf 13355901063) (lf 13355901063)) (node (lf 4362444841) (lf 918820093407363100) (lf 4362444841) (lf 4362444841)) (node (lf 121510062301381) (lf 1135019264605814860) (lf 121510062301381) (lf 121510062301381)) (node (lf 62129856913489) (lf 7674584201973245181964) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 12013723795) (lf 900827139401121836) (lf 12013723795) (lf 12013723795)) (node (lf 135801968418983) (lf 9371909852132142661672) (lf 135801968418983) (lf 135801968418983)) (node (lf 65426915254295) (lf 1130531059751780372) (lf 65426915254295) (lf 65426915254295)) (node (lf 17249001717) (lf 1153029266679037972) (lf 17249001717) (lf 17249001717))) (node (node (lf 1351843) (lf 1144014371850010678) (lf 1351843) (lf 1351843)) (node (lf 16980123837) (lf 8264952088618760306734) (lf 16980123837) (lf 16980123837)) (node (lf 17248821457) (lf 140754334285892) (lf 17248821457) (lf 17248821457)) (node (lf 3514795) (lf 1153035864822644772) (lf 3514795) (lf 3514795))) (node (node (lf 92919941079177) (lf 139646433361987) (lf 92919941079177) (lf 92919941079177)) (node (lf 14430036103) (lf 9298167918430513791028) (lf 14430036103) (lf 14430036103)) (node (lf 16577781959) (lf 8707538817509052563464) (lf 16577781959) (lf 16577781959)) (node (lf 3391821) (lf 9076734940747651481668) (lf 3391821) (lf 3391821))))) (node (node (node (node (lf 1335431) (lf 3514795) (lf 1044943972181147718) (lf 1335431)) (node (lf 11611234443) (lf 7527046286976412385308) (lf 11611234443) (lf 11611234443)) (node (lf 57730333810761) (lf 8265105215404137693238) (lf 57730333810761) (lf 57730333810761)) (node (lf 16040960235) (lf 8707691939896383438856) (lf 16040960235) (lf 16040960235))) (node (node (lf 9597722763) (lf 963856087936163868) (lf 9597722763) (lf 9597722763)) (node (lf 64325255864371) (lf 774711502401011752) (lf 64325255864371) (lf 64325255864371)) (node (lf 16040648847) (lf 1130511267736879112) (lf 16040648847) (lf 16040648847)) (node (lf 13724936101522781798452) (lf 1153055654421626892) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 14429642899) (lf 1008901980485607470) (lf 14429642899) (lf 14429642899)) (node (lf 3825639465) (lf 7896017206044386557996) (lf 3825639465) (lf 3825639465)) (node (lf 761939) (lf 1130511269615927332) (lf 761939) (lf 761939)) (node (lf 2089211) (lf 828744800714293270) (lf 2089211) (lf 2089211))) (node (node (lf 8412526040113556504708) (lf 1144021520621748288) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1564847) (lf 900815590502498350) (lf 1564847) (lf 1564847)) (node (lf 1892515) (lf 138005084799064) (lf 1892515) (lf 1892515)) (node (lf 3178789) (lf 1107976775717814310) (lf 3178789) (lf 3178789)))) (node (node (node (lf 4630814725) (lf 3211631) (lf 1107999865461997648) (lf 4630814725)) (node (lf 130303739076749) (lf 7084360458003596869660) (lf 130303739076749) (lf 130303739076749)) (node (lf 128107132035209) (lf 918839884616663104) (lf 128107132035209) (lf 128107132035209)) (node (lf 130307900154029) (lf 1153030365385375752) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 112711552835717) (lf 878296496611885096) (lf 112711552835717) (lf 112711552835717)) (node (lf 101716973625493) (lf 9297969753449839362088) (lf 101716973625493) (lf 101716973625493)) (node (lf 7584096337) (lf 1130531059214909452) (lf 7584096337) (lf 7584096337)) (node (lf 16980549813) (lf 891790797451083790) (lf 16980549813) (lf 16980549813))) (node (node (lf 1261056275651919880) (lf 963869282075697204) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 516123) (lf 864785693971841068) (lf 516123) (lf 516123)) (node (lf 6510321741) (lf 1130533259983028262) (lf 6510321741) (lf 6510321741)) (node (lf 2089087) (lf 1153049058022850582) (lf 2089087) (lf 2089087))) (node (node (lf 127005875364007) (lf 1008918477656555596) (lf 127005875364007) (lf 127005875364007)) (node (lf 1630403) (lf 7084369478396991160372) (lf 1630403) (lf 1630403)) (node (lf 15906709733) (lf 140754334695542) (lf 15906709733) (lf 15906709733)) (node (lf 3408183) (lf 9002902921859335503928) (lf 3408183) (lf 3408183)))) (node (node (node (lf 4764852231) (lf 3375485) (lf 1108016358136594520) (lf 4764852231)) (node (lf 1071961176664260774) (lf 7527136358968959959068) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 59928820162629) (lf 963880278936961096) (lf 59928820162629) (lf 59928820162629)) (node (lf 13503584176538450182190) (lf 1153051256106614792) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 1433743) (lf 1135014319756378152) (lf 1433743) (lf 1433743)) (node (lf 65424633258007) (lf 8265042157312772997160) (lf 65424633258007) (lf 65424633258007)) (node (lf 14832672917) (lf 1130533258372415502) (lf 14832672917) (lf 14832672917)) (node (lf 17114783927) (lf 7674584206371291693076) (lf 17114783927) (lf 17114783927))) (node (node (lf 1237135) (lf 900819985864613942) (lf 1237135) (lf 1237135)) (node (lf 4362575925) (lf 9371909854331165917228) (lf 4362575925) (lf 4362575925)) (node (lf 6510338135) (lf 1130512371275055172) (lf 6510338135) (lf 6510338135)) (node (lf 17249050817) (lf 1153029267752779812) (lf 17249050817) (lf 17249050817))) (node (node (lf 57728185999399) (lf 1144031966183538774) (lf 57728185999399) (lf 57728185999399)) (node (lf 8412634141899923931268) (lf 9298059832039456702516) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7449927751) (lf 6789068426640514777096) (lf 7449927751) (lf 7449927751)) (node (lf 3227973) (lf 1153055657374416952) (lf 3227973) (lf 3227973)))) (node (node (node (lf 73733) (lf 878296495806578716) (lf 73733) (lf 73733)) (node (lf 7583834157) (lf 963856089681149980) (lf 7583834157) (lf 7583834157)) (node (lf 130306960629957) (lf 9298167937122211463254) (lf 130306960629957) (lf 130306960629957)) (node (lf 7584194641) (lf 1153012773467504652) (lf 7584194641) (lf 7584194641))) (node (node (lf 1220629) (lf 1008900880973791267) (lf 1220629) (lf 1220629)) (node (lf 135801968320663) (lf 1134999473396514856) (lf 135801968320663) (lf 135801968320663)) (node (lf 103367511432038939215151126) (lf 1130493676490096662) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 17249001657) (lf 8560226080294565445652) (lf 17249001657) (lf 17249001657))) (node (node (lf 1351717) (lf 900825483422752832) (lf 1351717) (lf 1351717)) (node (lf 12684992669) (lf 7084369475098456277038) (lf 12684992669) (lf 12684992669)) (node (lf 942181) (lf 1130531063107223622) (lf 942181) (lf 942181)) (node (lf 3162383) (lf 9076861023945032040484) (lf 3162383) (lf 3162383))) (node (node (lf 128104447402121) (lf 1144052856904466556) (lf 128104447402121) (lf 128104447402121)) (node (lf 44535120453701) (lf 9372080995515052818484) (lf 44535120453701) (lf 44535120453701)) (node (lf 1908841) (lf 7674584199774221926408) (lf 1908841) (lf 1908841)) (node (lf 3359063) (lf 1098986069003272260) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 1597579) (lf 3260771) (lf 140750776631366) (lf 1597579)) (node (lf 15771984011) (lf 9297933718055750565916) (lf 15771984011) (lf 15771984011)) (node (lf 99135164195684672269221896) (lf 9298167919530025418806) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 9224444023324234301610) (lf 7305793433487435923464) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1155085) (lf 1008913529384468508) (lf 1155085) (lf 1155085)) (node (lf 64325255864341) (lf 6715398561528040243240) (lf 64325255864341) (lf 64325255864341)) (node (lf 130855843971214) (lf 1130531058946473992) (lf 130855843971214) (lf 130855843971214)) (node (lf 16980549875) (lf 675618015336906766) (lf 16980549875) (lf 16980549875))) (node (node (lf 963870385950048390) (lf 95665028358190) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 101717107974313) (lf 9371756731943835041836) (lf 101717107974313) (lf 101717107974313)) (node (lf 778267) (lf 1130531060825522212) (lf 778267) (lf 778267)) (node (lf 14020088513050675347548) (lf 1153022669743390742) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 56628540203047) (lf 1008916274136809539) (lf 56628540203047) (lf 56628540203047)) (node (lf 1441187619047702584) (lf 9298077843139431333934) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1990851) (lf 1130534363923857512) (lf 1990851) (lf 1990851)) (node (lf 3326245) (lf 9076861025044543668262) (lf 3326245) (lf 3326245)))) (node (node (node (lf 13221568645) (lf 3482023) (lf 9076843033735778336848) (lf 13221568645)) (node (lf 1062952877763674252) (lf 8264952078723155656732) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 1044945627757707400) (lf 963875880890449984) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 139104127393965) (lf 9076734907762302648328) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 918828891447050372) (lf 819747502097350696) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 6936804533563976614036) (lf 7896026211044618059816) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 123709085556937) (lf 140754333827084) (lf 123709085556937) (lf 123709085556937)) (node (lf 65428660084791) (lf 1153035863346249742) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 237595) (lf 1008913530995081268) (lf 237595) (lf 237595)) (node (lf 1564861) (lf 8265042159511796252716) (lf 1564861) (lf 1564861)) (node (lf 6241755165) (lf 140754334040102) (lf 6241755165) (lf 6241755165)) (node (lf 14093884496544365527102) (lf 6789149506826970382372) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 8486285992611741450374) (lf 112163273179212) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 11953940561512800755778) (lf 819754095744565300) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 16443613413) (lf 7674476113383164837896) (lf 16443613413) (lf 16443613413)) (node (lf 3359035) (lf 8707800052675719594040) (lf 3359035) (lf 3359035)))) (node (node (node (lf 9597689991) (lf 3506557) (lf 9003074085033454960744) (lf 9597689991)) (node (lf 8781505959233624260750) (lf 9298023790048298139676) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 100344827939109294114947140) (lf 9371954905720602493000) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 17114718439) (lf 639588118806249484) (lf 17114718439) (lf 17114718439))) (node (node (lf 663567) (lf 878297596391964716) (lf 663567) (lf 663567)) (node (lf 93696104730989123407855638) (lf 7896125290236420390952) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 134155184259220) (lf 140754333843470) (lf 134155184259220) (lf 134155184259220)) (node (lf 140204310421719) (lf 828743701202665492) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 1581213) (lf 1008906378532118582) (lf 1581213) (lf 1581213)) (node (lf 4094074909) (lf 1135001672419770412) (lf 4094074909) (lf 4094074909)) (node (lf 12986944728738600517712) (lf 138001863344196) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3187075) (lf 9002902910864219226148) (lf 3187075) (lf 3187075))) (node (node (lf 7046766629) (lf 1135030262339436640) (lf 7046766629) (lf 7046766629)) (node (lf 12027736542807803314182) (lf 918833287546896436) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 6912794663) (lf 8707529810309797806088) (lf 6912794663) (lf 6912794663)) (node (lf 3162439) (lf 8707755023276515573828) (lf 3162439) (lf 3162439)))) (node (node (node (lf 4899282953) (lf 810737553593761820) (lf 4899282953) (lf 4899282953)) (node (lf 925737) (lf 9298167905236374257692) (lf 925737) (lf 925737)) (node (lf 8117504253868195217548) (lf 1135030259722092640) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7986913395) (lf 882782498684698636) (lf 7986913395) (lf 7986913395))) (node (node (lf 99516339626131) (lf 94568939651116) (lf 99516339626131) (lf 99516339626131)) (node (lf 9076626847213796245654) (lf 6715398563727063498796) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 135804116164759) (lf 1130511268676403222) (lf 135804116164759) (lf 135804116164759)) (node (lf 16443580601) (lf 1107966880113164308) (lf 16443580601) (lf 16443580601))) (node (node (lf 88255274414891845003001860) (lf 963875879145463872) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 4362592303) (lf 8264961095818015064110) (lf 4362592303) (lf 4362592303)) (node (lf 843843) (lf 1130538759688732742) (lf 843843) (lf 843843)) (node (lf 3408145) (lf 8560118003799113007142) (lf 3408145) (lf 3408145))) (node (node (lf 128105521160329) (lf 6715371533333206204444) (lf 128105521160329) (lf 128105521160329)) (node (lf 48933703852103) (lf 8265006136212335362102) (lf 48933703852103) (lf 48933703852103)) (node (lf 108807456308923179341512744) (lf 1153011673687425032) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3539287) (lf 9076843027138708570180) (lf 3539287) (lf 3539287)))))) (node (node (node (node (node (lf 1106053) (lf 3539291) (lf 1153052359644790852) (lf 1106053)) (node (lf 1044936279962468488) (lf 756690506821730332) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 57729259986953) (lf 8265042165009354391606) (lf 57729259986953) (lf 57729259986953)) (node (lf 15638257833) (lf 8707610875103090622472) (lf 15638257833) (lf 15638257833))) (node (node (lf 900812293645844612) (lf 864776894858919964) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 12148170899) (lf 6420241649148895789096) (lf 12148170899) (lf 12148170899)) (node (lf 14027415695) (lf 1130480481410842632) (lf 14027415695) (lf 14027415695)) (node (lf 16577880243) (lf 1153035863212032012) (lf 16577880243) (lf 16577880243))) (node (node (lf 12147990677) (lf 819750800632234030) (lf 12147990677) (lf 12147990677)) (node (lf 31339772813353) (lf 783720900679024684) (lf 31339772813353) (lf 31339772813353)) (node (lf 135254360244374) (lf 1130533258909286422) (lf 135254360244374) (lf 135254360244374)) (node (lf 135256306679992) (lf 9076861015148939018260) (lf 135256306679992) (lf 135256306679992))) (node (node (lf 99517145063557) (lf 105564055928896) (lf 99517145063557) (lf 99517145063557)) (node (lf 12953575607) (lf 7896071250339426730030) (lf 12953575607) (lf 12953575607)) (node (lf 1925349) (lf 1130534362313244752) (lf 1925349) (lf 1925349)) (node (lf 3490073) (lf 1153029267886997542) (lf 3490073) (lf 3490073)))) (node (node (node (lf 2483101701) (lf 3228009) (lf 9076870049835984470086) (lf 2483101701)) (node (lf 3020201997) (lf 7527055294175667142684) (lf 3020201997) (lf 3020201997)) (node (lf 110514274869385) (lf 7896107289032050409536) (lf 110514274869385) (lf 110514274869385)) (node (lf 68727060930637) (lf 9076680864566774104072) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 5167751181) (lf 1134996726765027356) (lf 5167751181) (lf 5167751181)) (node (lf 93091568025196665124454420) (lf 9371729708147047514152) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 5436448841) (lf 140754333794312) (lf 5436448841) (lf 5436448841)) (node (lf 2072821) (lf 8560027918612425900046) (lf 2072821) (lf 2072821))) (node (node (lf 5972877321) (lf 878301994975412276) (lf 5972877321) (lf 5972877321)) (node (lf 12953526453) (lf 8264961094718503436332) (lf 12953526453) (lf 12953526453)) (node (lf 1810635) (lf 140754334023716) (lf 1810635) (lf 1810635)) (node (lf 141304224719085) (lf 1153030366324899862) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 88859811120685952352403462) (lf 109964249923656) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 17248559289) (lf 9371909855430677545006) (lf 17248559289) (lf 17248559289)) (node (lf 7047258181) (lf 1130537662727225452) (lf 7047258181) (lf 7047258181)) (node (lf 3326247) (lf 882806687940509752) (lf 3326247) (lf 3326247)))) (node (node (node (lf 13221666949) (lf 3162487) (lf 1153055658985029712) (lf 13221666949)) (node (lf 3154436111) (lf 7379517370382741323804) (lf 3154436111) (lf 3154436111)) (node (lf 1679563) (lf 9371954901322555981888) (lf 1679563) (lf 1679563)) (node (lf 9298226494919463764140) (lf 1107960283043397640) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 3154239499) (lf 963877533915988008) (lf 3154239499) (lf 3154239499)) (node (lf 9002857885867424645268) (lf 7896071247040891846696) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1728659) (lf 828740400520060942) (lf 1728659) (lf 1728659)) (node (lf 13798732086116386390070) (lf 6789077440436839301140) (lf 13798732086116386390070) (lf 13798732086116386390070))) (node (node (lf 10478164998020038606868) (lf 1135006070465912884) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 1564843) (lf 8265060173910305767468) (lf 1564843) (lf 1564843)) (node (lf 15101304989) (lf 138001058037816) (lf 15101304989) (lf 15101304989)) (node (lf 1148555360443678910) (lf 7674674287159932289060) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 31338833174565) (lf 1008923970718318659) (lf 31338833174565) (lf 31338833174565)) (node (lf 125907840344261) (lf 8265006135112823734324) (lf 125907840344261) (lf 125907840344261)) (node (lf 15369543845) (lf 6789041405042750504968) (lf 15369543845) (lf 15369543845)) (node (lf 3408193) (lf 1098979471933505592) (lf 3408193) (lf 3408193)))) (node (node (node (lf 11208351879) (lf 3441023) (lf 1153055660864077932) (lf 11208351879)) (node (lf 532527) (lf 9371846795140289593372) (lf 532527) (lf 532527)) (node (lf 114912724082885) (lf 1008918474234003532) (lf 114912724082885) (lf 114912724082885)) (node (lf 62129856946281) (lf 9076464693983683182604) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 10134659219) (lf 878301994438541356) (lf 10134659219) (lf 10134659219)) (node (lf 135802102669479) (lf 8265105207707556298792) (lf 135802102669479) (lf 135802102669479)) (node (lf 52232775720983) (lf 1130512368053829652) (lf 52232775720983) (lf 52232775720983)) (node (lf 140204310192311) (lf 7674728321559367811092) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 319523) (lf 1135007172595253302) (lf 319523) (lf 319523)) (node (lf 12953559221) (lf 7379508373079091216430) (lf 12953559221) (lf 12953559221)) (node (lf 1585320401323098192) (lf 1130538759554515012) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3416479) (lf 8781587017975575740452) (lf 3416479) (lf 3416479))) (node (node (lf 7046897705) (lf 138546787516483) (lf 7046897705) (lf 7046897705)) (node (lf 13490512007) (lf 9298122882434240004148) (lf 13490512007) (lf 13490512007)) (node (lf 16577847527) (lf 7674521149379438624776) (lf 16577847527) (lf 16577847527)) (node (lf 3342663) (lf 8560226106682844512324) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 1597573) (lf 3440993) (lf 9002947965552190685254) (lf 1597573)) (node (lf 3154468875) (lf 6641602571436743295004) (lf 3154468875) (lf 3154468875)) (node (lf 57730333745221) (lf 918834387058524214) (lf 57730333745221) (lf 57730333745221)) (node (lf 15638012073) (lf 7674674271766769500168) (lf 15638012073) (lf 15638012073))) (node (node (lf 1138699) (lf 918823944650850332) (lf 1138699) (lf 1138699)) (node (lf 16308920467) (lf 7527046293573482151976) (lf 16308920467) (lf 16308920467)) (node (lf 16040681671) (lf 1130493675550572552) (lf 16040681671) (lf 16040681671)) (node (lf 68727329415221) (lf 8781695091172493295628) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 3691175943) (lf 900827139535339566) (lf 3691175943) (lf 3691175943)) (node (lf 3825655849) (lf 7084360466799689891884) (lf 3825655849) (lf 3825655849)) (node (lf 5973401673) (lf 140754333909014) (lf 5973401673) (lf 5973401673)) (node (lf 1024123) (lf 1153012774138593302) (lf 1024123) (lf 1024123))) (node (node (lf 125905692565637) (lf 1135014321366990912) (lf 125905692565637) (lf 125905692565637)) (node (lf 12819292335) (lf 9371810776238875213870) (lf 12819292335) (lf 12819292335)) (node (lf 1925351) (lf 138004279394392) (lf 1925351) (lf 1925351)) (node (lf 3473693) (lf 8707800042780114944038) (lf 3473693) (lf 3473693)))) (node (node (node (lf 4630618117) (lf 3195245) (lf 1062963868517204048) (lf 4630618117)) (node (lf 95119232770189) (lf 9297942725255005323292) (lf 95119232770189) (lf 95119232770189)) (node (lf 128107132035269) (lf 9371846814931498893376) (lf 128107132035269) (lf 128107132035269)) (node (lf 110016382146554406048989228) (lf 8560181037701221892104) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 112711552835723) (lf 1144000075715338268) (lf 112711552835723) (lf 112711552835723)) (node (lf 134702322573477) (lf 7527082322370501181480) (lf 134702322573477) (lf 134702322573477)) (node (lf 62128917192777) (lf 1130512367516958732) (lf 62128917192777) (lf 62128917192777)) (node (lf 2007221) (lf 1153022669206519822) (lf 2007221) (lf 2007221))) (node (node (lf 5973155861) (lf 900818886352986164) (lf 5973155861) (lf 5973155861)) (node (lf 499739) (lf 7527136367765052981292) (lf 499739) (lf 499739)) (node (lf 2056395) (lf 1130517866820010022) (lf 2056395) (lf 2056395)) (node (lf 9445872513900345000124) (lf 1044917583902081046) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 100616656707719) (lf 1144024269602144328) (lf 100616656707719) (lf 100616656707719)) (node (lf 614467) (lf 1135002771931398190) (lf 614467) (lf 614467)) (node (lf 7852564549) (lf 140754334629998) (lf 7852564549) (lf 7852564549)) (node (lf 3391797) (lf 1153029269094957112) (lf 3391797) (lf 3391797)))) (node (node (node (lf 4764803079) (lf 3449251) (lf 140753058463832) (lf 4764803079)) (node (lf 131403384971431) (lf 9297978754052024352796) (lf 131403384971431) (lf 131403384971431)) (node (lf 1663115) (lf 8265060189303468556360) (lf 1663115) (lf 1663115)) (node (lf 69826438324271) (lf 1153049057083326472) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 11745222795) (lf 92366493474856) (lf 11745222795) (lf 11745222795)) (node (lf 65424767508519) (lf 9371810772940340330536) (lf 65424767508519) (lf 65424767508519)) (node (lf 16443400389) (lf 1130517865209397262) (lf 16443400389) (lf 16443400389)) (node (lf 16577880247) (lf 8707538824106122330132) (lf 16577880247) (lf 16577880247))) (node (node (lf 14832345229) (lf 864791194952532022) (lf 14832345229) (lf 14832345229)) (node (lf 2056363) (lf 8265105209906579554348) (lf 2056363) (lf 2056363)) (node (lf 16980353229) (lf 1130537659237564472) (lf 16980353229) (lf 16980353229)) (node (lf 17249067233) (lf 7674728330355460833316) (lf 17249067233) (lf 17249067233))) (node (node (lf 2751782921) (lf 1135024762163740739) (lf 2751782921) (lf 2751782921)) (node (lf 15369609413) (lf 7896107282434980642868) (lf 15369609413) (lf 15369609413)) (node (lf 7986815079) (lf 5534689829625983565832) (lf 7986815079) (lf 7986815079)) (node (lf 3547567) (lf 9076861034940148318264) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13356032135) (lf 878294296783290396) (lf 13356032135) (lf 13356032135)) (node (lf 368681) (lf 9298077833243826683932) (lf 368681) (lf 368681)) (node (lf 130306155323589) (lf 1144026463994773580) (lf 130306155323589) (lf 130306155323589)) (node (lf 7584211049) (lf 8560027917512914272268) (lf 7584211049) (lf 7584211049))) (node (node (lf 14161207443) (lf 918841537910636588) (lf 14161207443) (lf 14161207443)) (node (lf 135801968418967) (lf 1008898683024703528) (lf 135801968418967) (lf 135801968418967)) (node (lf 65426780905495) (lf 1130537656821645332) (lf 65426780905495) (lf 65426780905495)) (node (lf 16577896681) (lf 891794095985967124) (lf 16577896681) (lf 16577896681))) (node (node (lf 1368227) (lf 1144014369366499382) (lf 1368227) (lf 1368227)) (node (lf 12685058221) (lf 810743597954924590) (lf 12685058221) (lf 12685058221)) (node (lf 140752589652176) (lf 1130517868967493702) (lf 140752589652176) (lf 140752589652176)) (node (lf 3547567) (lf 1107975676206186532) (lf 3547567) (lf 3547567))) (node (node (lf 128104447402149) (lf 139651063988336) (lf 128104447402149) (lf 128104447402149)) (node (lf 15503777927) (lf 9371954894725486215220) (lf 15503777927) (lf 15503777927)) (node (lf 16577781927) (lf 1153003977105915912) (lf 16577781927) (lf 16577781927)) (node (lf 3457357) (lf 1153035866970128452) (lf 3457357) (lf 3457357))))) (node (node (node (node (lf 1597575) (lf 3539297) (lf 1062958370959065158) (lf 1597575)) (node (lf 15772000427) (lf 7895981168451274506268) (lf 15772000427) (lf 15772000427)) (node (lf 48933703852041) (lf 963870383332311094) (lf 48933703852041) (lf 48933703852041)) (node (lf 15906726091) (lf 9002839845076273135624) (lf 15906726091) (lf 15906726091))) (node (node (lf 11476770955) (lf 963877533110681628) (lf 11476770955) (lf 11476770955)) (node (lf 64324987412501) (lf 9297933724652820332584) (lf 64324987412501) (lf 64324987412501)) (node (lf 130855844004038) (lf 1130512367248523272) (lf 130855844004038) (lf 130855844004038)) (node (lf 1675407238955417652) (lf 6789068429939049660430) (lf 1675407238955417652) (lf 1675407238955417652))) (node (node (lf 12282159239) (lf 1008913530592428078) (lf 12282159239) (lf 12282159239)) (node (lf 4362543145) (lf 8264952087519248678956) (lf 4362543145) (lf 4362543145)) (node (lf 761931) (lf 1130512369127571492) (lf 761931) (lf 761931)) (node (lf 2056435) (lf 8560117995003019984918) (lf 2056435) (lf 2056435))) (node (node (lf 1368103) (lf 918844288233209928) (lf 1368103) (lf 1368103)) (node (lf 17114325167) (lf 7896125293534955274286) (lf 17114325167) (lf 17114325167)) (node (lf 1990891) (lf 138005219033176) (lf 1990891) (lf 1990891)) (node (lf 3195173) (lf 140748629147686) (lf 3195173) (lf 3195173)))) (node (node (node (lf 9463472261) (lf 3285391) (lf 140751447720016) (lf 9463472261)) (node (lf 846771849111306380) (lf 7379508363183486566428) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1044949476249747652) (lf 9298077853035035983936) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 139104127590605) (lf 936823495189987336) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 112711552966797) (lf 878297596123529256) (lf 112711552966797) (lf 112711552966797)) (node (lf 134702591025317) (lf 9371756729744811786280) (lf 134702591025317) (lf 134702591025317)) (node (lf 14027432137) (lf 1130533258238197772) (lf 14027432137) (lf 14027432137)) (node (lf 2023543) (lf 9076689875064563744782) (lf 2023543) (lf 2023543))) (node (node (lf 1261056277933637652) (lf 963877534721294388) (lf 1261056277933637652) (lf 1261056277933637652)) (node (lf 1007679) (lf 9298023798844391161900) (lf 1007679) (lf 1007679)) (node (lf 8389402717) (lf 1130534359494672422) (lf 8389402717) (lf 8389402717)) (node (lf 14093884496544902529118) (lf 9076861016248450646038) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 127005338427527) (lf 1008918473160097859) (lf 127005338427527) (lf 127005338427527)) (node (lf 1663171) (lf 7379517383576880857140) (lf 1663171) (lf 1663171)) (node (lf 16443580645) (lf 5239505895649074839560) (lf 16443580645) (lf 16443580645)) (node (lf 3424567) (lf 9076689898154307928120) (lf 3424567) (lf 3424567)))) (node (node (node (lf 2617434119) (lf 3391869) (lf 140753461166168) (lf 2617434119)) (node (lf 1071952929991475342) (lf 7896071240443822080028) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 44535388872717) (lf 9371909869724328706120) (lf 44535388872717) (lf 44535388872717)) (node (lf 17114718443) (lf 1153055654153191432) (lf 17114718443) (lf 17114718443))) (node (node (lf 1006739465) (lf 1144006675268616232) (lf 1006739465) (lf 1006739465)) (node (lf 65424633159703) (lf 900812291967615016) (lf 65424633159703) (lf 65424633159703)) (node (lf 16443285653) (lf 1130534357884059662) (lf 16443285653) (lf 16443285653)) (node (lf 16577781975) (lf 747678907909849108) (lf 16577781975) (lf 16577781975))) (node (node (lf 1564823) (lf 900827140072210486) (lf 1564823) (lf 1564823)) (node (lf 4362575901) (lf 1008900882047959084) (lf 4362575901) (lf 4362575901)) (node (lf 8523620447) (lf 1130517868833275972) (lf 8523620447) (lf 8523620447)) (node (lf 141304224555201) (lf 7674737337554715590692) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 57727112241161) (lf 123156241973344) (lf 57727112241161) (lf 57727112241161)) (node (lf 1630279) (lf 9371846808334429126708) (lf 1630279) (lf 1630279)) (node (lf 7449927719) (lf 7674512142180183867400) (lf 7449927719) (lf 7449927719)) (node (lf 3260741) (lf 7674737355146901635140) (lf 3260741) (lf 3260741)))) (node (node (node (lf 335881) (lf 783715955829489692) (lf 335881) (lf 335881)) (node (lf 925741) (lf 9298122869240100470812) (lf 925741) (lf 925741)) (node (lf 121509793800333) (lf 1135024762163953750) (lf 121509793800333) (lf 121509793800333)) (node (lf 7584161873) (lf 7674674273965792755724) (lf 7584161873) (lf 7584161873))) (node (node (lf 1946329107) (lf 1008900885470511148) (lf 1946329107) (lf 1946329107)) (node (lf 7010591510958326464662) (lf 1144006672785473576) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 103367511432038939215052822) (lf 1130494776001740822) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16577798329) (lf 9076734914359372414996) (lf 16577798329) (lf 16577798329))) (node (node (lf 29140078370853) (lf 900827140743299136) (lf 29140078370853) (lf 29140078370853)) (node (lf 16980091053) (lf 7379517380278345973806) (lf 16980091053) (lf 16980091053)) (node (lf 827459) (lf 1130533262130511942) (lf 827459) (lf 827459)) (node (lf 3211535) (lf 1153051257985663012) (lf 3211535) (lf 3211535))) (node (node (lf 101716168319113) (lf 6346436651858344083484) (lf 101716168319113) (lf 101716168319113)) (node (lf 48933166964805) (lf 7379562420672666271798) (lf 48933166964805) (lf 48933166964805)) (node (lf 62129453998121) (lf 738665111585325064) (lf 62129453998121) (lf 62129453998121)) (node (lf 3408215) (lf 1107993268392230980) (lf 3408215) (lf 3408215))))) (node (node (node (node (lf 1335443) (lf 3309923) (lf 9076843028238220197958) (lf 1335443)) (node (lf 1417261) (lf 9371720694350722990108) (lf 1417261) (lf 1417261)) (node (lf 99135754527527676485877768) (lf 9371954895824997842998) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1941613) (lf 7674728314962298044424) (lf 1941613) (lf 1941613))) (node (node (lf 1946263563) (lf 85769423446044) (lf 1946263563) (lf 1946263563)) (node (lf 64324987297813) (lf 7084333443002902364200) (lf 64324987297813) (lf 64324987297813)) (node (lf 130855441318030) (lf 1130533257969762312) (lf 130855441318030) (lf 130855441318030)) (node (lf 2007283) (lf 9076473702282449567758) (lf 2007283) (lf 2007283))) (node (node (lf 1543675913) (lf 1135002774548742190) (lf 1543675913) (lf 1543675913)) (node (lf 12416639157) (lf 7084369473998944649260) (lf 12416639157) (lf 12416639157)) (node (lf 680011) (lf 1130533259848810532) (lf 680011) (lf 680011)) (node (lf 14020088513050675347516) (lf 882787996242837526) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 88858040197222780681601030) (lf 1008916280780783688) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 12953575609) (lf 9371864819434403758126) (lf 12953575609) (lf 12953575609)) (node (lf 8929278100447367282850) (lf 1130537662458789992) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3162407) (lf 1153051258119880742) (lf 3162407) (lf 3162407)))) (node (node (node (lf 10000375941) (lf 3178869) (lf 8781713142954398154832) (lf 10000375941)) (node (lf 8707709974640019669132) (lf 810733702350274588) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1044949476249747592) (lf 9298122889031309770816) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 1135037413930598604) (lf 1153035862943596552) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 918828892453707914) (lf 878301994170105896) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 9002857885867424759972) (lf 8264961092519480180776) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 123159329734856) (lf 1130484879860072462) (lf 123159329734856) (lf 123159329734856)) (node (lf 69826975162455) (lf 1107963581578280974) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 221195) (lf 98963563118627) (lf 221195) (lf 221195)) (node (lf 1548467) (lf 900814490990870572) (lf 1548467) (lf 1548467)) (node (lf 8389369885) (lf 882806690289319992) (lf 8389369885) (lf 8389369885)) (node (lf 115457101795695841518534718) (lf 7674593222366639472676) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 8486322021408760414342) (lf 1135019264605519939) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 97926681079912863791333380) (lf 9297978767246163886132) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15906676933) (lf 630578720528236552) (lf 15906676933) (lf 15906676933)) (node (lf 3391803) (lf 9002947957855609290808) (lf 3391803) (lf 3391803)))) (node (node (node (lf 10134560903) (lf 3539325) (lf 9076861061328427384936) (lf 10134560903)) (node (lf 385069) (lf 9371810766343270563868) (lf 385069) (lf 385069)) (node (lf 100344237589254090412032012) (lf 1135017065582559304) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 140203773452463) (lf 1152999579327774732) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 106505) (lf 810742501865848876) (lf 106505) (lf 106505)) (node (lf 93696104703966975552176150) (lf 8265060171711282511912) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 134154513055892) (lf 1130493676355878932) (lf 134154513055892) (lf 134154513055892)) (node (lf 140204310421687) (lf 8560117993903508357140) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 1843357) (lf 1008913531129298998) (lf 1843357) (lf 1843357)) (node (lf 8389107765) (lf 1144008871808729132) (lf 8389107765) (lf 8389107765)) (node (lf 12986944728738600517712) (lf 1130531062973005892) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3227907) (lf 1153030367264423972) (lf 3227907) (lf 3227907))) (node (node (lf 31338833158153) (lf 1135030259721961539) (lf 31338833158153) (lf 31338833158153)) (node (lf 98531217821732469624815622) (lf 9298077846437966217268) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16040927463) (lf 1153002877594271752) (lf 16040927463) (lf 16040927463)) (node (lf 3211591) (lf 9002902928456405270596) (lf 3211591) (lf 3211591)))) (node (node (node (lf 110512261111943) (lf 810733699330375708) (lf 110512261111943) (lf 110512261111943)) (node (lf 925761) (lf 9371954881531346681884) (lf 925761) (lf 925761)) (node (lf 8707854109071898132620) (lf 1144037459111051360) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16577896691) (lf 9076680866765797359628) (lf 16577896691) (lf 16577896691))) (node (node (lf 10537312403) (lf 94565516730412) (lf 10537312403) (lf 10537312403)) (node (lf 9076653869361651826838) (lf 7084333445201925619756) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 135804116066455) (lf 1130512368188047382) (lf 135804116066455) (lf 135804116066455)) (node (lf 17248886969) (lf 140747421188116) (lf 17248886969) (lf 17248886969))) (node (node (lf 88255274414894044026257412) (lf 963877535526600768) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 8523358271) (lf 819750797209681966) (lf 8523358271) (lf 8523358271)) (node (lf 942187) (lf 140754334302278) (lf 942187) (lf 942187)) (node (lf 3457297) (lf 1153022670817132582) (lf 3457297) (lf 3457297))) (node (node (lf 828755251310133384) (lf 7084306414808068325404) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 57729796874311) (lf 864791191529979958) (lf 57729796874311) (lf 57729796874311)) (node (lf 13282128667113555558440) (lf 6789149491433807593480) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3359067) (lf 1153049061109858372) (lf 3359067) (lf 3359067)))))))
set_option maxRecDepth 524288 in
private def p33964 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x138e8de8df51ec646dc7a391b90c1e47b226fc4df0a4a138a8dccf571e8e3d848fd8f3f23f23d1c7b081c32372477e02d91dea3f73d840fa91f9811247de01c91f5825e3b528d6c05b235a45028f9c1291ec147c636d8506a3d7048c8f551ef83fa022a8f6cf61025e47ae76a87e18072020a3bcc7790fc147a601b8082a3cf00dc04251e5859a06928f1c155093247862958500a3ab0ecc02191d485670acc1558350a3bf46ac8ce9140a3bb111c24d514182ce45028edc6130c5d47660a580baa3af131c298519da33a1f928eac47907a9474e23b846b0a61474627c8530a35b46b43d351cf87560f028e6c5d507b9472e0a5803f017546368c687a6a3931b2c2cf42f3809e46aa176c2ed05e60d428ded1bd1ec5471e21286108fb31f0c42641bf82de06fa3b1c7630fb120fe364883f108f214442351bd9ec204c48de51c59ed21be47b651c382ce01348a0c5db2281470617381bea37f1394164811ca37b46dc7a351bb875600a41e051b9a3523daa8dbc6ff1ed946d6014918ea367059c2ed82d7034946c60b385dd034943fe2f290fea35f055475251ad8f861f9c89f51ab875a176427483dea3531bcc7b651a7a302068a8d2c4c30a1146068c087a6a34704441ef51a18296058a8cfd0b10fbd46164299184a33b20243d2519b8b2e19928ccc5a30bfd465e8c985fea32b0f748c9d1291045464612481a2a31f0eac2d783c0a31b1f0c3f383dca31704c47b043db875a0f6a8c4c4c30a0919fe33f85c30b3d461e24a8f66a30b1f4c1e05183807e052c8a4517385ae45ca8c0c7c3105a17ea8bfc5d909de0f7a8bec05f01110bfe2f6806307e10bf617e834505fd45ee01b915aa23f059488f517382ce45ca8bcc03b22ef018c044517582ce0b3c0ea81a5226618023bcc8490ef145ce2e9805703490b1e0c3810905870b1c19f82c2a2e30f8c28050af80de42ba85dc3972175192622384988c8b039c08545878c92161c322516f8ba217fa8b6c5c7032945ae17a82e9040145a62688530a2cf025405c5165814e3a128b1c38f05ed45862c285870cc940c6818902d0cce40ba8afc0a714d505ee0b2802d045a05ea8aec1070581456e04a80bca2b3039c8abc095004545560b781c18bde07028a9c3892181454616e914f90ce1ede42787b6a29b1c541a8514b8472090410a80baa293025405d5147898a1a2a8a2c7df1083214c420514382e208540115141859e069289fc5dd07bb0eb41ee513d875a016c1ef513b8f32210e41b8842a27305bc2f5859ea26f17f489ac1a322671f3441151318426094a677cd4f053233ba897c59f0e2e1a14298485782ca42ac0bf476790ae1d9c4068560a25b14dc38e43bf87560efa895c3ad07b144a642887dca24f0b3c55c512582ca05ea38fc70f0e3d448e02f80848e3b1c3c38e46818e2e1a02890c3ab0b4e102c1df46818d0214c288fc2990b5200c40be511d8b4e103c2ff511b8d6a1cba061c3990e8902fe05f8009018544662a483c508f9445e38a86e70e8544561c687150d961d443a1451786c618b43914465902620543e5446188c2145c23251138e26152c3538732a2230e343a247318a9e1cc2887c7130e5e1cc433f85bd0b3d02360b6803b0b8a0adc0fb819281170234003808aa21b132c2458502a217006404c811d09fa14c2884c5630e7a441e430880aa20b203c3c2c84f0f09440e1cb8746a20316ec0f78610a1ff05bc17281f3037d43f633785cd0c0143ee2d4817aa1bf133c26985308007000c00090dea1f30a341a850f78d5e1c1a214c3b50852178c1f850f5850a0be2879c851104543c6073811c8e8f1c543a350ef906e1eea876c3b302da012401150eb898614c2874c5490a61211610982369067214441947638ec62112873c48509f614c2872ccd70a61438e3cb8824a1c3171c02483d48f3b20243ec479790a61e5a074c0e906a11d963b2879ca1bf169c2ff90dda1460f0286dc5310686054a86cc5e90be2095286bc543088e12e423e50d58306008a866c48b2199434e29f853916b143463258258a19f170432150cd89120962865c715038217ac2f78746a19317bc0df50c782de0702862c10501fe008a861c0d52183084c12c50bf8a92136a85ec7fb0ac542ee38a86630e8942e60b785f1038142de2a184bd08f920c64248830a16b150c23e50b38e261cc2858c8530fa542be2f881be8feb218c3fa50ad8f1620323fdd06f10191fe640a87fa8ed31da43fc50ab8fb220243cd50a986d24252853c7b1109e1e32852c0030002169c1df85ff21471f4c4298824a1431854320509f8426095284ec2130c76061411c509b8eda217284cc09d0c3e425241dc10907a2138a3b5c76b1075420e1b09082a12f05c40b98350a12b084c11e50938f3e21443e8509184fe09cc59f508f8e260ddc31e8732a0eb1c3c83a47718ee21ecc16e507786f641da846d0790739422e3e3878b90b21e2a844c18106de08da3d7c8590f5d421e1db83b90a61421607a868d09b9420e29f86290e454206142907f84260dbc1a8507d827a14fc0a3507b81ea04da83cd06f0f8d41de14182dca0eb14fc39048198f2a1f36428879e8edf1dbc3e6475d8eba20642c1507381ce008a838c4c309b941be42c885690c3218c430506d86de08e23b6c76d0f21159e09e853906ae051a2b2c5670a261592835c44d092d) (ReplayFast.packedGroup 6 0x1c543a147458e2a1d120dec16f037906ee0b781ba832b05b40ca419382da064a0c8c16d032106e60b781b88c3b1c6430e472f8e261cba396c7130e591cae389872a87e30ed41f8429182e60a42399c7130e651f4e1b2907487ab0ecc1ea47bb80d643223d3c5ed22111e7e03590fe8eeb0e4c88b40c38e2a030a2b9c06f2171123e1d990e087b3153c84743c188e20f52120c34b068e0be20d2c5d1075a465c1ec404b89861402015c24100963d5c0158055235d012e6fa824100be0ed40d28f6d1e8e0f047b0812f1daa039c0b780390046023c02584271e9e169c1f983e322fe04747b582c902aa173c7528f650bfe208c4148851106e1dd43dd848f009637d412081a51eda3d1c1e08f61025e3b5402f83e322fe3dac2e783f3084e3d3c7b28002891f37d401c8241019203641338e6d0632052c1498644878337d41208f6d1e8e017c8de41a59e7e012c0e8804b1bea0f042138f4f1ec23cfc2e9911d104621443cf804b0ba6059c12087a7034a05540298ea487833cfc6fa91f71ec2012c2e9848f092a3d9c91b8f4f081e447441288530fa60f040009134891f012c2e98df50482017c752857309f6123c7a7840f230a48022b9cea500a6012c2e983b51bea090402f83f11a3217a42b98f67048e19bc41c9214891f014c416804b0ba6059c123848f234d3da620791849a3337d4120805f076a0fc42f48f670096174c752805303a219bc8c09214905b37d40258d190b4a169c7b4882d1e9d3db60f890ae9ecb079c02543c18782012a784c5d302ce48b40d247a79bea109c7a78f6107e60f8c02585d3059237d4120805f023a002c0738ed51eda4612120c7a723e508ee11d8341048120b601e83b50b860f5426984cf2425123e6fa803d076a012c68c86730cde3d947b385bf091e43a41ea47a79ec237d43d381f100c247ac78447a79e123cfc7b081231daa012c02b802b03a23d842e98167230e3a9412381a30f4e1f0c41691ff1bea012c213911d1e9d461e0158df50072018c02585d3010a0fcc2138f4f0b4e44dc8c35233881e0f028ffcdf500ae00ac03191fea44f19bc2fd521f807a109c04451d580660f0289bc1d1226d43ce30a863e9edb070c04147dd8ba24904879916e8057012c7ab8f61080600ac0e891d51daa04bc7a387dd10a2208c8e28f6d0df63da23eec02b009607443ee8f091eae059c2e89232a3ab37d4015804b03a21f74784805f1eae17447b0840301ce49044288823244d1f760258f571ec2100c01581230fba3b542d285a7243d468e2df91d48fbb059c2e883ad22de208c428879f0fba468c0d25081871e4202015c04b1eae00ac2018f608f231e4419d88150f8100ae6fa8f3f00c200ac76a8039247607c4041523b9daa3d5c7a38f6102523c24073923d0fca2024415923f009545fe073923a805737d479f8061009649140f8917f0fbe214c3e991e91cda00ac1e08f4f246300f4041517f9bea46dc7b581f100c2012c7ab85d1075a0f7c8bf84e51e120b9491852459e8e04bc7b051b780c207c48db52438f861e9a7b1c1e71ec547960ea91e4a483059c1d6879f0fba06948df83dea47f17440f39226a47b37d4030804b080617441d683df235613947b5923b85ea047289ac1d102ce43f41249134a473111c23f52379bea00f491ac05d010944de0b382490cde44da835c61520d546362e8918ca4671e7c0d18247235d48c66fa922f823a002c04151858066461488e522da26617fa864c16f05ea4322915d1950bf948a62238496a36f05bc8db43c18756169c1e05227a23a471490fd21f1e9d485e1d69216a2d313548b4522582ce09340d15185904a0eac2d39184a447059c0d251e582ce174c8f241c180d605bc17a81c0a42317441ee4df59bea3d8409392111e1148860a5810aa43f135c7b450af82de42ba90ec0cf0045486e37a92198a8215ba90bc4eb07bd48562f885e91e7e3d9c8c8c167232148460aa80db1d4942be17290aea41b169c2e692078cde17f28e2c5a522dd47062e89194a36f17bc8e051a98c2e14c286ec3ab00524372881c66322053d8e33985fc80973d8c8db804aa3171e9c2c187c3104144261da806d09fe0fc2426c54909b9012e7a3804b2316018c7b0812f240e00e476a47e3808e0f5426a92128fb3074c02687d889c7155c884404b9ec63d5c1d6884d0096138c6fa805f00c23c2479f85dd23523d1c37b86fd1ec23dac7b484eb05ae1f8a8d4c4e31bea46a47b047e38cfa1b243f1884a89c73d5c27184051ec146a6426805f02523c22417c853105d21367ab84e307e63d8c9068f5709c63d841fb8f4f1ec60fcc2028df51e8e484479f805b0bba07348d48f6b09d20b3c8a087a70f862134364867d238946a68d48f62a427111c2985211807a07d4044520f8b5e1a62906cf61080a0fdc6fa8f4f03fa482e01e80888fc720dc3f183e0a41321443ba520789c648161f98084a40700e404448398ca61e9c3e18838a40347e476a51ff81b2479c73651fd807a02123dec8630f7a0cea241c549090547b6305859e89c73d8c27191b71e8e462c02f91eca3ef070c045518b9e8e462c6fa51f5859a46c28decf6123ee0212271d1bd1bea3d8c27191b723e947ee0b790aea3eb10b47b091f523f300e404251f5a3ea3d1a8f9cf4723db47cc78447d98bb6450433e86c90fb21e9a8dcc6db05f9)) (q (ReplayFast.packedGroup 6 0x109c216842b2002417c82185a70ba619dc2fe90c9104a3a44858809524ae1f3c7ba8f0702da41ca7b2c05f010a05bc1da805f07e6109c216842b2002417c82186770ae2209485887cf1eca3c1c8ac8e90a1733d0402f80c522460fcc213842d0856400482f90430b4e42e433b8f9d1eda3f3c0f38571104a42c404181ed24a53d068808e91006e3d04811806322da417c2168084a2db3d048118063248a4404748803722da3e7404290b987e642e28b6cf412046018c79b91011d2200dc828927101053d0679b92451d8a01448808e91006e414427592551e823e740309109010e417c0e181ed0ba2100c7ba83df0b5245b27a0c4eb00a200dc12385dd1e82417c92f87e7248647dc88f525f89d60f7c93a83f7208640042dc83c09e83177420181d11e820f7a92acf3709d63b1402883f324aa417c2e883df0fce490c92f8f9d03a2447a92fc3f31e6e13ac762805124aa417c2e883df0fca20ac3ef90b100c2497c821843120021f3c78387e10386447292fc0dd1d894956762843501ba410a922d1011d2200dc02e808322023a4479b90510386499c7ba927707e6497c7ce81f103ea417c2d492452046016427585d122da0f7a922c16f07e6025402e8037076a109c92a900124ae173483192452495497e1f992671eea070c92f9023084e10b4800905f24aa174c92b525f80ae499c7ba81c30bba497c8c381fd1046417c2d4883b0bfa418c33b848d208549de8808e9100ba479a93ac4eb07fa0f7a933c1f724bd440679b905101b23b148809266a4e700ec042526780ba499a931c03b047549662d991252156473a919c40907ee4962880c0d91d8a017479b905124e60fcc07090430856498c21a90232002417c02c84eb005e17448809232a4e741440e183f31e6e49c47ce81291f9e07dc0fe8f7520be00b411385a90ba605943ca8797230e209481185fd085619dc821527183e2497a937c5e50b7649b60df81bd032642040c8526b8b8e064a934c1fd1f9d499e042803902463c1a932c3470479498e01e8431010d49862e38190a173109c21590b8a4bf04a47e7525d8076020a92cd259208548c602e9230a4b70c0c17e82cd157949662459022a4af00d42d485fd104a42c43cb83bf224a114c10f917aa4ab10ac821866d092a418a85cd0432002074485c8ec4a4a73dd4928c035239d42e62e990b8a49f174c0eb81a2a49b177402d82491ec5492e12892498bd6431a76ac2511da9491e0898022a19343247b2524580460a2c90bc39105f51de602c921687b71de41ed52418ac21ea4406523f8bde06f291ec28d0b59093e1278350a477086c2cf52378a56126a916c367057d485685185708ca7092c32952018b1e18fa8ffc1cd103547d635784d8a3e7018c04151eb8a924796223847aa3ab0e4c1a851cd80be020a8e2c5450e5546f6425856ea36305040b151af80ae47928d3c7bf0f1142e683b86772171467e33b8571232f208c8c3d12910a546162e883dd0b4e465a8bfc5a70bfd45d62a1847aa2db44a4411916ea28f169c784513f820203ca89bc5a50bfd3d960178f64a26b19dc2b851218722056a88fc2470345446e01e91178b720f52888c2010115442e01e8063010900ce019918ea21307d403080869e7f3cfc7a481d11e7944068cf83dea1ff136c295847c8c07111c23e460187aa170c26e45718c0615c430045f9904617e287dc063109d112e225809aa1c3345c29850cb8b6a1842864d0a320e942e68999074a11f41d42d38033104a420e85891cea0ef014c12385d3034541d62d385fc9ed717a41f84f6790a646746fa4f6588ae44827a3c0551e8d3d8e7a088529ec316943014f578b7e0f527a7c52b09313d1e42985dd048e3d063f3924303453cfe0f381cd1e813b562f581bc90c7218c7ac83f51ea1218e20483fd1e9921662f883f0909f178c1f8484b8a4e1262424c01122151f8e1d987e2907b174c8ba483b8ba644da41bc5a31ec520860b790ca87830ecc1e0481f80d645fa40ec40323891f6616787d88cff0ecc33f481b80b647d20b2c16521f5145e3878516902b1c4c88d48138a9220ea0a3c13d028d1c96387872482f305940bc417f82ca05fa0bec16502f9052609e8148828704f40a14145827a05121dec3ab07790f0e1d583c290130c1483b41a782ce069a0cfc167033d0f7e1d683de8347059c0d141a182ce068239cc7110e711cfe388873e8e771c4439d47378e221cda403c70f21051c86387872087c30eb41f047238e1e1c8a39ec7110e791f3e20791d481271f3c04947938f9e1e4a3d5c8150f551fc640a88128f8720543f84787902a1e1a3afc7c30ebd1d8640487608fcb20243f2477b90121dea3f7c83d0fdd1fa641e87e88eff20f43bf47b1909e1ec23d4c8590f511dce42c87728fdb21643f647bf90c61efa3d9c8630f65201641b884a8423212410845839042160a401c81f0b05200640e85828fff206c2c14523900e148a3e0c8030a451efe3ff85228f57201429147a99002148a19dc7c106751dce3df833a84231ea4108475f8f560842049c773012500163af80048ec31d840024ea580aa4732736c05f23d137d602d91b085ff0ed417f42f3880a0bca68cc16d22d916b638b914682f716b40bd485380b644fa398c7130e6121460f0911e905b1c5488848298bca4402345c7170d151d0638a87408e87) (ReplayFast.packedGroup 6 0x50a995c5a7077d4ca6211930aa64f108c99250bda17a1c8a992c46f091d4c8e02093228ec71d8c90753238b8208d40c8531f80ba4c7a2fec037010d075e2d181d70bf94c8629f83650e4549160379244a63f018c24c531d864e0ea298dc6d30a014c6601a85b3263249c2983c5bf007a10c49835319a1560efa98bc04509c14c5618f82c0a6271e5c41285fa9077016c41d4f6583ba3d92988c0470c894c3e02783dea61b185489c530b8b7e4c1a984c5cf0bfd4c1e23783d487c31e943f283e0a60b0b3c55453038cce17ea980c17f25ef4bdc3cd52ff90ae0efa97ec03d0072136a97dc5b90c214be60269190a5ef1e741e148399072068a97ac54b102b0dcc40a50638be201bc83140a981520522979c3b9076a140a978c5bf0b7a1362977c6db02361412976c37b05b20e74975c7b70f91186e38c861b0a614ba60b8816f04a54b9e29c928ca5cb0424971c6af09bd4b8608a811900454b7e2ab8711027a14e43d452dd8986136a359c21904b11a8e35186b30b3d4b6e2aa855718814b6629c92cea5af14e496790ad0ac14b5629c92cf25a742b42b152d18166054a967c36101460522966c3790e5d4ad62a992b49e8737ec7b981d71e854b2e331825684b71b4c3a1425784b60d1c12b52c98da6440a28bc535251e145a963c1a905f94b161208254a587219c39d519b8a8a466a0ddc5ef03754b061b690b2a57f113c04d529381ea4a4a8cdc757216516462c8919aa57b14ec39152bb814e118a95cc64d0e714ade3d3849ca56b0de485952b38a76145a19cc33904420a8a958c75310294abe08684f4900706cc8b147618ec2200a956c37f0e751fe63fc84f4a557193439e52a9850a0b02953c6a725414a960d782f6a5471374295847ea5430ddc3a985450e5d4a7e3e1845ca53b0b748a7873aa537218439e40f38516131c07942a785060a9a94cc181057d4a5e2618502a52b0fac2cf52938d1a0b0216dc19905b54a460338022a51f21743f8855ca51b03ec0a3528b869608e2944c4c309b14a1e1a38238a50b1b0c39d5283a506117a93ed27d02654a0e3f7878e8ff31fe443447c38f862172940c85b24ff1fbc231527d8f161e0a93dc237042e18fa93cc0471ead49460229250a4ef06a412952718b66467a936c1d92085492e2dd803b0321471e0ec919ea1f710b487d50738b72471a821c03520d242ac8c74e9180ca41ca729c067249509861308e5301c63a44821525181d6042a7e7c6770bf93a46748848d1f9d3b560338ed4a49f174c88e522b87c60472903c5b324a147661a886838d060a42831c5c7009249b282fc06b05ca06fa828c0450b8a0aec0c950238fee13c27e7c26123b2394a7b2c5a9233d3c1e3e3839c9d8b16a42e6866f1eca467a748c2611ca63b1406f8e909d8b3f3c82f82611ca63b1420d90509d8b3c1c81190631d8a49c42459042a0c7098406d8e52a00309349274491892245a279bc42307813c1e1308e53009e418c7e7905f0b9a3cdc78380432002169c9158fcf20be19bc8314f0784c2394c78391d981b63b12783c09504c2394c903900124e2410c23891d920a204b4783527184c2038c72952079f9e417c2d382611ca6013c83185cd1e6e4654903526f8b7210bc1e0c04307811f063f787c0a4d307bc9375267892214c28c8c5d7232149560a59166a4670ad40c95069853616c40be4fcfa0a20984729813120d23f3a902c4490c393e762f186109eeb0a1417d4f37a466495482f82611ca6073c0f281db1f3a3f3c7ba879f008a481479b525f80d649ba92ac26103d2394a929c42507a941a637f9068a48b17c40de523384c2394c9198f7503c607240ef905f1f3a3f3c3cf8f3704c2394c0939050a467098472992451f9e48cc0e78f9ca48b09840f28e52a467070c1308e5303d2417c2dd879f03263cdc15a9205823e3c1a8fbc06123d146fe33b83ff0bf9467e01682272249465e02b82cd244545b62bd8698a2b317140c950c9806a0fe40be90e322dd41961b790949ecb1e5c41285fc9e83105459f47cf8fb61d940be4261a0a23d043e790231eca43247ba8261004a00f401b90011d220fdc113925884c33d0402f920520a23d043e790232192098482f8f7500be45642d99064a2b3098482f8f751eca017c85c91592002039c01a8f07239e1f6c3b2817d053249a404151599eca017c8ac87a10fbe020c0fa8f9d00b617746fa91bf07bd456602f90b124a241968329000a173017c832c433010909867ba8f650ba2100c2d490b904c23f3c2ff8825104642c43cb912910a23c1c928900122b20a6c26b9064a2b305f400083dca173009401e803720023a4411390b884c316a420185d11eca017c8e6808503e23e7402d8261200210c482186772203465c2fe4261806a16a485c91cf0fa242c43e68825034609842fe50c98f9e408c7a090512192417c01d91cd220207b47ce51018076100c7b2805f00b6456478380e7010a1f7488085a72001456601d85d108063d9402f8f6920020214880cf650862467c82150c980763d040fd91cc9ecb070c7b28f75007647327b2c1dd038a076482f8f9d0f3e3f3a3e7d0510f9e009401e803b006e40047ba8e91044e3d948fb822724b248cc06c8ec4a173077420792589ecb0fcc216925903ba417a3e7cf4120a242e476287cf038647323e7c3b500be3d947ce912307e6))) (q (q (ReplayFast.packedGroup 6 0x4a9608b92a4a8c71adc3258738a71f0e6c9c7827f18f9506636a9362a71f4e3c19493b8a7eb4b849b9538fa71e0dfc9fe835902c64ee4a0c885f0ede0e7413f89d713b64e1c9fa5419820e5062a30c5592555517e30f847ea8bb18d42cf53998aa24e62a2dc0d104a551660588236a8af1b6ca2ac11b05f5514e844834b05794ef62a693bca8a301740ad544f8a76116439145f98d761b043ae85f88377130c99d41b9837615cc0dc806b0a0d4e1e142942521021c5c9c3544d86f60c341ce46e5a0fa1f4c07a86e4a897044436182dea54715249515449a2761a62410c3991041511e14380e7057951161ac8720a8871b9c3a3422f845e0d42a20d13904a54e1e1429081071e1c649c3534ba8364d2c161543f8d5a0624161461d84361872957c6b7255d50f6843910e9ca7061c15e48219042394c9df543b86ae4d32a1cc60f0e1550de60d938b149550d69d7886aa8670f8c24e536b868a0d2c9b554318a4a14ac240542f82e64fa2a16caef257a2b7aa15c09d26b150a6837878b06de14fc949935d0e4650761a5809d2839509e38c821706a150961b7818d0d5a0afaa11c05d010d50661b7818128315086582938b1455507e5ab939514f54f9605b93e4a83b187c11e541b831a1ab4161540381a6500aa0cc2bd05864d84346861f0e3d505e29f8722a82b0a1c83f54138a7e0d94a078146a43b034490e541182064b42a07d09b0fa550360588022a8170f1496e53818a9a421a117c36f045e4e02a04c0fd0206008a9e2c549278945761b8915ca80f0dbc1a582ad046d50160838162a80703340114821838220840339344a71f4e3c9fe4e539ca62084a00c06b02b54ff613f826717514e3e9fe938ea4770d2c1a0923aa7ff0d2c1a082bea7fb4fb49e153fb85121a2a9fcc2bf058201140c853f791ee23ec2cf53f5861a306a9f9c9d713b6167a9f8c629168d4fb633193eca7df14ec29f8a6aa7db0e5c86153eb86de041c2a68153046a0b0a30ec44d0c394fa61438022a7cf0dbc83f90970512167a9cec549078a4e7426c535786c614fc9ab9394a7cb15440a946e58d1a0b1236fc6e50dbd4f8e10c8022a7c306ac0688256a7bf09e41398a92a7bb152423d523ba12e48ec1a853db84ce09cc58253d9829608ea9ebc28906a14e0e9c182c485530dbc15453d595be4d3450253d3a10e450a9e8c01902394f3e13c826715454f36621827716651a16342859ea7970314086815aa79301749a253c784fa2b22155c36f02a60aac83f53c5878a11ea9e1c27f04e62d5a9cdc54927354f060c5823a855308e41548350a77f0e643a353bd820e054a9ddc14b0589197e32f859ea77309e413f8aee8dbf1b7c2cf53b7842e48129dac0f50d1a4e429d9c6d522054ec61bd908ca75f1dbc1ce53ad8fa603d434684dea7570f242e453a98f164d329d3c4b722314e9688186f5217548e625b9238a7470dd49d0c0b704794e7e1c88350a73b14ac23d539b82c64e661b78107016e054a95ec62725794e5e0839390a72b14fc9675393842641b29c8c3c509bd4e3e623938d84fe31fa98ac37126294e2e403853f21364b3a9c4c10705854e1e2cf86d9036a0be29c2c1890b3d4e0e1a5823e8db31b3c36c859ea703052c15e5217850a485a9bfc21304714dbe1f1850689c71c4427142e187f20b828cec5dd2339075e2e981d686730d6c19c50c98b6643228dfc5d1237d497e0f7925ea28f103c8a3518587f2461298ac6af26294aae1c292aaa67715349b752998b4a4c22946c5b12675493e1ae928c83ab0754927527586de4a62762c1dd1d89496602c9274a0030134800511f806a496209fc053223d024e09f80928ebf05a43af421182d208429bec36101514a161c19284a6bb0d949ae535b8a864d6a2fec0630bf941ce2f19072a36b10448da507783a241da9a1c5c1268549860249260a3370db48cd52cd8aa64b32925c1fb2495446e219911a90b301bc42c4d19809234629bdc5350952158a054c53d01514de62b684bea6ef04140a95315850a041c98a529386ca14fc3c5906f028e4a4c3e951638352458a942c55925094dd622384b909354d3629e934ca6e70e5406a815aa6e3155c2b0536f820e4db635784dca6d70a1c94853698aaa14e42b04cb3996614c2890c11b224114762a184b90add0b4e430873d0e72147416987bca6cf14342b253658ac2441c39d5277871e49da9b1c3990e854d861a5833f030208e2948c25504b20254948528b86de4a2c15f535f86de0ca40c0928b25314d7629f81488e83197436887409d3b13a474e535b888e12e423f535982924d5e3c9885f0e454d563a786d30e814d4e3a7856ea6a318f4398534f8cae167a9a6c0a502914d2e350859ea3931b448e45349857a03f48a15347830208229a2c39902b54d0e0208235032911d623484750a6143762de930c85c3169c86e916e85bf0b8419982de8bfb10ac2fe5207a162481a9a0d0fb085a4cfc88d52538b721094929806f109e4cfe2a4844721d5451e0ea9146a67b017c878519d8ef246748cb533b853e05f299cc3c50881420e01a9082a66f12dc324533588de18fa1dfc5b3077d1f3e2d980350f9d4cce02e84989ec7016c7b143bf806a0efa3e7d18f053e1f3a998c0350b664492855c1ab04a50efe1df90ab22494c2e217930a9ec717747b1532f8c7e02d4320532d81f6) (ReplayFast.packedGroup 6 0x5b40b982bea52b126c24e844d2529515e1c89456936b26d44dc8022a8bb51740d6815d27b552d642a8722a9670af42e282c0a95b01b408e52a587224a929cfc285273d4f6e9ed94ad17114e16083915d05860a249c254b18a76189c39254ad84ce097c599545d82c651743aa94aca95f1c4c99f54ada5ea51723b0c5c1214106761cd8162833706740cd8760a8bb51740d6940ea8ab2d5ca2a8b5aa9571d44a0c5455870a1934a30873928aa2d3aa53d461292b4cfc5a754938a1e50e459e54778d6e1ce2a38c05d0105515635b9454a8bb06b4a10545187160ea2a10cbab28422ea2a20d0790fa550de08d815aa8570e041c28c1ea81f09ac12f8b56a7d3503c9ca53d3a86e2c9a8abc79322ad4f3e5ac80a314f94ee653f80a316b5209e09e8790857714b429484da836f06dc12f8263152506de551826f160906b60db8329035a0dbc15d8553104e4fac39951a1a57e4b82413c6b503591a8e2ef9494857746840b142afa1160e72156d3b9159209f462141b7a77206da155c11702264f4a0dbc1b7234206b4389836f130a260415d821302c6154c1ca941520fe0aac354828901621ccc90e86390c66510412c422f9062209a0dbc2bb234206b4389836f279e058c83f90970aa60ab415882af02a6421c3898553045e18cc10993bb282a48749f486a3036e094a9e7c395057746849e7422f86de0aec117934b86960abc11c42bb86de08ec15d8152855b154c389836f0e6651441a582ad26960b0a156c36f055a50aaa28c36f06a208c415f543d8e264d8c06185e728794f3e9e7945ca85708d40a953fb850a1ad493a5287a50e0ea29e3d1cd28a2020a9ddc36f031651629c7c36f031651da8d0c1ad0eaa4bd40d650dd871643728a7c5eb0cc943763aa83a894b302940a242a984c6524a0d6c1ad072a0aa204dc0ab013527761b2934c909307940f481cf1ef91a861b2907c85534e3c15486a106525172350c2a9271e06b41a3834506de51740c0908923420af2154c38b035906be26486cd0d424fea0d6c84928e24e3c0d68981130a06bc109836f14b217ac154914f26e616240c6905f00d6058c11c823713ba43749dd4a59a18606ba424c1af042606b49c78c43294e0964a388849278e17ac4c0898504260dbc0c0942b035608e452c861513ba50948a754a981861bd49df41ad864e06b2154c7190c2a0aa2a06c077061e383a9a5c14b046d453ea069138835b06bca3894a903520574424836f075250ac525889d042642240c08239035a06ac0b781970ea229fc1c180d52182192c30a934b26e6039c01f810d023a4b8435780af24ea18fc140860b21ee1adc39c914f05c552a60d7947102de084ca53825929524e1c465827d13b552a62f581bf00d64dcaa53c0d5035d382670481d11c9d520e14282f6a8e306bc1099470835f4e3ca418b8904c64e3ca4181af06522b229e4c05f279127761a5828713b91b961b286e4a9070c9c0d7546d895a118aa29c09d29054d661b2853f26b14d260918ddea493503c9ae515790be1c920d7d38f06de455c4c2898128da51740c09249050a06bc15e816302064d22924d38f22ae51b4a2e818128a64922a36d15728da06040ff9453a8a64e3c4c0898502c652349a4c18106de4d22a36d38f22ae51765c4826315915006a01815aa6934fa4844834b2691455e4249491285651740ae9157285605740b7889d28d9455e0c09157249308242f29401218d455e2b9818102de0dbc030924928a6431c2c2858f22ae5274a52c63f2295455ea29889d03020dbc8ab82bd113a0404a01515786960a1c8ab9088a947324c0f38c9ca943149c24f540180ce5002a4fc6af057d5276223849ea85706041b78365285649d415e868d01ea1f4c84d907ca85714fc1b2834b26c2422430f942aa9371be4161545da92206040ff820106de0ea40ae94530302183c303860b0df2021493a935f27fe004400b801505124224a2e80baa933183c0425497a9120b72a4ac5e10e8d5246a488aa3292709f45d4549184d6098c577548f87c6125aa46c05f28a1514e0c0836f007200dca29544b90c21ce2a16d14f28954d3e1a8852f01351d063a0934f0e8949f61b2927d20f94f561b2814127aa426ca16548b855a0d42a44c7b30f11521e0c582c2a90b3dfc70481df1e89520e3b6935ca9030dbc0c58103057951fe7e48f3328fb049472453e981624fa2a3dc05f023950a61b2942890934e3c6228327109151e63db82dea8ef00dc11b547181aa094a424c84928e151d60c6928aa45f017c917547380160472a38caf104fa31f2a34c061037d516e2ef8664a81b1c5c9f353e986de052c05593e90579277684480ab281921269c78c4513c227741c5946d271e31141c5815d06de0ea40c089e113ba21240ff82090bca182c37c927527fe0b0c9458289050e422401f94690b3e4a4431a90c7002202ea424cc1d06de4e3c622838b07521d44640838302ba29f44f089dd28e6084c844803728b6060410090f70356084c844809d03021adc376927505860d34143936b01ea4874011864b02b6212439c853328e22192a39cc7d04d62eaaa38c78b028951be1f985fea8db0a1493a836f284a1a84a32545b8c1e07d4a2d8084a8d70824100806122a951a60c0860b0c0e1be42cf8615251549260309248a8cf03548a95465a84e167c36c81b105f1)) (q (ReplayFast.packedGroup 6 0x1aeea6986bb29a31d4485d46bb8d764f528a8c3830d86454494253d584ee29ea35dc6bb27a70c249e946bba72a1db409e83630e1e09dc60d8c7f05060e0ca688221067506f657886bb1525064e502853f000a2ac4927879310be1e24430836906be232c46483870e461f4c30f868d29562bbc9ea8af30a9206f41099095047202d405781930b8e4ee41a894f78a5a13629dcc34d05164ee4a7b41bd954606f4a308ae6a9ef008c0d98252a9eb0bac12954f38426425411c94f1808253be2dd8192a9db03ec93e41bda8ae50dc08d91b90696019c0de823d0472161402081928447088ca2b54eb84161dcaa74c8030a564462a73c53f249d5396355870aa9bf493c3c4878d0f261ef43d8885f0416537aa71c37b073942661b2853f0f1641bc84c54e18f1a1e4c3d8885f29bf0a8439181750c3e08e2a6ec9dd21364af2a6dc3650a7e1e2442a9099a6ba426439154d9842653561ca80a0a9a30d7ca689394a9a7001451e8b1727162faa935c04924d5534607d94cf8f1a1ec415052b99836307ca1592b8a9971e2c837907d053a1f4a413c20d06c64e541c0870f104d5326141853f01f6493c85382a4a8e72eec52587d30a7e21743b6924ea8bb002c0098082a87f1aac2cf51578a7e0d948ab935ca48f08f411c9159808245628afc1dd03b6384a34dc6d90d2f0ee41d984d88cbf010401f82bc8aeb1a6c2ba8696800b00141b9915f277a00148af8553248e533ca2e814b06e61ccc3898395212e0ca4a1f82c129ae0d2c14482872772096412990872619196632c865ea83f459ca3980bca7ef127c1f184bea7c7185c24f515fa2be058a9efcebb1d06035c71b53cf8582011415f53cd807207fa9dcd087243949262628530a2bf457c3aa8004a48f1ad400251678022001c05e515fa5ea0012869c0bf22be39ea747c3730d6a152c3994e738a92120429584e08d771aec5774e6f8c5a319a729c0d526e6111c331910311f7126ca4e84b70f4d23de10c80ad08951aee9c58a04835b10b47dc4005800a23dc19481ad27be1aec59948f7864e001247ac4c310070f1485f475f822e200a3aec197021a0b62002c005035a1cfe9e193cc8d7709bc5644625a86a1cf2310c219257d18760b8816f04a9160e13b8c7c85c71134875400582ba001216ac5c10c810b4e361873e8597156439e424f8cb619842cf4223869a4cfa108c4c3021f15241e284d881ef045c92340a181aa4dcca63809f80d6094a002c16328ba06b41b38005050a53348b180a104ee53444ed89d70d1a0b0415f804501ce48749529277069e027a050c28506ce2d6450c929310ca23dc47d8389050a06a417c86b722c60d9c1d487510db61bb43798b5b169e0b0415f82070ab20114073805f0e6e008c90e864b0d65027e1c48367212e0b041a8810127c5001616a836728ba0e241d481ad0ea2160c325800504ee31f463f8c1b14f6507c3878363070604f405193570f12088c43087bd05a61ce414082cb1ce632b412740058b06192c1b3945d07120ea43a881ad299a532c16a8b5911f223d45ad8b271432434c5ab83650c3a03648af80a1013e1abc00286bb0d861b045a781af01ee1e4c42f87d30e4619cc2d586210cb60354330875d27ee1e540c4860b233e3a9a07bc365028e03d42a49070800b0d9409e83830e1e23dc47a88f911f60d9c1c482430e722194433878b20de4a4c3db81470e460a041a5828701ee18843b982c7042248740028253021e065c171461d835a2d6450c836507062d5c86988f511f2192ca6694cb28ba0a4ca69935d0f121e4c430885f250a1ce43918b4f0d761b0433985ab0c42196c33081af0eba4fdc3ca81890c1605e4737458386ce51741c483a90ea20b540d6858327724f3c9e9861d04ee028c53d461d835a5334a2e838911f623dc50c86af0c4a21949428b4f01aa187412c818727fd189647b88fb06ce0e24949834b050e0964163921c8b070d9ca2e838907521d440d694cd29a61a342c1827718fa31fc4ed8c1b13ae29ec387941f06c60e0c09e93570f12088c43087bd250a0a0463982c1057e011430ec0d526e61acc970458396b22d6c5938a1921a62d5c1b2935d0f121e4c430885f250a1c8c5a7861f0cd619cc30e81af1d1e182c30393f685ab0d9ca2e8389035a027416a94cd1ca6534c34694d722ce198c12c42d5835a02741b3945d07125354a6b916701725324974801d011e086435982530c964f5c2f5858304ee31f463f8c1b14f61c3ca0f8363070604f49ab87890eda088c430833b0e720a0416582d505820d4466480f501b649f22c1c64b0386090c1498b5911f223d45ad8b271432434c5ab92490e1e4d741c1813d06ca1e243c9876d10c2217c39c87230cfa1b0433986250c421d742c1865b0f2a1d7c2cf81790676062430582cb1e914f5e38b93d6a9af00fc02082c2a9ab02740d6868d29a7492413b94d09ca70d2c10c80b9007e394aa68cc7d27d229ea924cb5924922862a67c1ad299b532c549827715dd532e137827d16ad531ea638258a993459c05c801104321acca63c253298b17ac0df54c38a9243aaa60d2071049457e8af8a19014a2d1a3a3c3990e8e4d1427f849ca97f154c95a943d0c2a030aa5ec6a90e924b32398c54f0e6218c4a1e515f8146457a9e4d3c9010950462a88371282152ee1b881031ca552e63c28136a96f) (q (ReplayFast.packedGroup 6 0x84c34d932d013a08dc0b6835d01f641f44ad532d86ba4cb24afc64b0e6d256e4f092488d370da484e80050d360e0c9dc895b12be49262a480d5088e454c127871724911a6e38887310d35537e18482a08e631e4c42f878906ba04f41c4861f2772505c60e937301aa0a0c184810d0e610a9e3c9885f0f1a1ec41ae87d3183a03ec15353b98426035493b469b8a920da4a7e909d042642549bf80b5015e05b434d80d50f26217c3c4886106ba04f41c4871122a6192c39e855902b6043432293b90fa61a348388c1505060c2439853b993c24b8463a53398c1e4ce234dc32b0712434c9dc86ed0b321a6a9dcc1a9277203dc17b42d38ab20b4aa39c3e3087d4f4e83e87d301ea4f4aa32c35f257921ae1b2886aa75f0c4c157924e845f08bc317486b90ca21ac2c193aea86f05b40b78200a85712340ad52b9a7fa09ac62141b7836e058a19cc33917d545463aa829786460ea20dbc1b7052e2bc448bc0a906d21d54a074297836e2bcc55180a906d2245c55f800515620a0c502853f0e220e141ae813d052e02a248bc1b703270c8c0c980a8836f0e2c0548369036e1e463aa94b88efb060c05a823a836f06dc0028b6d04d62faa0dbc1b7145609ac53d45ad81ee5002111c5850cc906de05481b728560d7409e83690efa1c441118bab0b5a2df23bec35d027a320460f870f0b5b14fc141829781f60c24a6f4223a856088c14b830918390a5e1b480050b06219429f871106ba04f4184924f12b6257c60d92b928e61e243c994610d6e0a543de885f182a082c39192bd0986187c6068505047a02d405792e08447088ca70424582224542111d42b0a7e0d74927879310be1c8c30f878d0f621e2443080fb0e220da4111823b047a05d41a782a10506306ca3092bd182a4cfc606422381f60da41ae809d04d6306c3c8828329d506f614582fa836f0a5c0db81bd071602a41b4832106ba088c5d58913122e2ea429f8583249e1df43c9885f0fa61c8c95e868d0c3e2e64122809d016a02bc07b85490c3e245c489844702b650042d680c50516131c07282fb0a6219cc09286f31a0916b62a484a1096611ec1e28b92848b08ec11e81850696085c36c85ad28c9088e05494e10b06219429f83850e220d7409e838b06d2493c3c4879310be1f4c39182950c3e1ef4105823d0472010413582450e7a15646399437044645220dec1bd015153ae1058780837b06f414bcbad04d631fa0dec35d037a1e2414b8bab0f5b03ec83e4297837a1e241ae934d0f5a1c441b48321027a0e1414b94e718d203ec1118143054253ec04e817510ca53ac11b4297a9c221543c4835d20fa0a5c3e941bd86d20c841ae8861037a2eac48b8ba90a7e03ec927878d0f261ec442f8723257a187c5cc8549088e088c5d085592a0a1e04150834b069e05d495285310476131c05a9142aa0b0ccc335873c837b2184388838b06d20c841ae813d070a06f43de820b29c2540e07d8780a9c309ac63e478186ba14fca70907c837b0a04a2b81bd0d6e0bec086878129f731f4a308c748f0303ec1ae907d24fa1e4c03c885f0fa61a34383860f04d631620dec3850e761ce42ac864d18e506de054838b06d252e2054c1bd036e02a43a490ba8153058c00280a9162e06f40db8a9329f62c9c1848a1901f62d6c1c1828307121c441ae813d26e6035408687310f021e2409980df028553ee1b6875529f5540663f928518e51cae39591c8a9ff11d426c472b8a9e1caaa53c30518350ce61898c428153058c0de8755036e06f41b680a929fa2812054c361036e0e240de836d000a0ce413b94cd29f60ea45f58c6718360c0c05482830f1a03eca5347318f661ef416c820b032e094a19cc3890e260db484b80a306c200142a787310e5e1a3413b94cd29f60ea45f58c7f18360c0c38883830f2203ec19c90a7a14e050aa7ec38929711cae31b86a50e55510e1c99442a9f70e1c19083a8a9f3178c2cf54d38d4e1caa0dbc1b702c5532e30f9112a9730cac1d450dd808a08120dbc1b7037a0cac1b690dca85750ac5be838317591e4609e8c1b01f60a0c3c88142a94f1ec4152868d27a950861b6940f8d4e4f562a5872ea7a71a3483852518ea21d0a413d4b90f191aee184831317f9160e1b294ca837b058c0de858316b106f60de86bb104e4f4c9ea8827065600149c5935727d218b43468c670a92097ca1081a921a61bcc1008d1909be494426c53d38d7606f4195940f07164f4aa07c1bd0d76209c12f9420904f0cac0028b171432209ca0781a929ce1e4c42f87d30d1a434c3798201040e346401d937328ab191426f50d38352090486992c6a81f2d5ca558b5b000a2c5c1ae8b0529ce1e243c9886110be518495e8b4f04462d1a413c38b104e2c149e9c3a9067e0d048b190d382aa49da413d4ab14322d6c0028b1706ba0e2c5ab94e70f121e4c430885f28aa4af41a694a7168d1aee0de86bb104e503c58248278d760014413825f16d9209e35d882704be2df2413c6bb104e097c515482785061aec41394208d770cac1c586bb164e434c3a88b2716b60e0c0028b17050628641ae813d0e1e539c9e98789292b1ecc3de820b29274dcc06a810d04a6065c16c50d3800a2c5c1418a1906ba0e2c1d4834329ce0c2407d87890f1a21843c287b1054a1a34869825b169e0444a498136a1a72d6c86992852929) (ReplayFast.packedGroup 6 0xabc0a45559a1364aca6dec0db01b203746de55578a5e126a6dbc0e301c236daaaac06d07e1397600880070171372e2f8859e9b7f36fc6e580df1cb9554e3dd8500aa0b078c0e48f8c9d77541475d80e31b955546356818d0b913aeea828eba9f273e4c72081d11c0536fe06c80db1b7d553e295852709b955361b98732aa0f541c434529ba536202aaa5c5572559552613382731615551e1a2833d057d55162b9912110b1550e8f0849e89c31abc2705541838a076c700552f82da54baa9fc5530e6554f61bf84e2aa7714bc24b553986ca2cda9dec371277944fe263913eaa6f01e409c553588263f92a51d4a303ca07a46a448b79182099c45b553386ae0522a95d52b1fe20fec80a55319c6e3ca408f8ef2aa5f05c411c552daa5638841fc8e2caa57101c2098fd8a2b7535c8ad5529824a3ca2a93c0e11b7d3e4e0e781e91f25549652f80a51871548e6dd80e11c1d4d2e1b7934aa6cb155c9b248499092548c0e881e71bfd548e4248e05039a384aa90c371285e0b0415f816d281111ee2a8847a91bb099c13988dcaa2f05b4a8b551f87aa00342cf513f850e44faa8ec5370a72282232fc65f0175546e29b85390a6a29baa8cc5b909b1545e0b781feaa2b402481684071c6d544e8f08496a3ab1c5414291d4aa2313e4933550f8ab6058aa86c5372889542e26190eb090a140aa84c5370a6a30daa83c7f10ac5541606d80dd1c6d540e293849685b70e0416d55018a56127aa1fc7f10ac91076288807909621072278c55509e14f4600893d08d3f1a7ca1f54fb893614c4262824ea9a7152ca69543da87a056aa75c1b50cc2095aa0bc3650f1641bc9ae9417013a4fd2a70c53d249d4fc634693f0a99b0f2426c54bf8b6a4282120c3250352090493b41958b820652a2cc6070e1150f69c68350855b060ca2c40a9855a02a40ae90bb287952461cc871506f2425ca5f53f78732506412d811ca71b0bbc9c64e659b7a3a0c0968e64855300dc8a440a981520ab485d82a88d0b421c3428530a7cb18e4352872ca71b03b4343c68705212ac62a584d886730dd49f242ad867200141568beb04fa2ac2381c5bd0b6a1c0a156c339271a0ab29bbc54d06ea02c49bb538d82ba4e32050c389052e02829c6d38d04fa02a29c6d3f706722bbc18a8c7d271a0da4a488213052e306c141950302ba29eaa48c3392921529e1bb940ea92b072c71c42d387060b4a9fbd38d06d2503a9c6c33929990a5e1c382968673070c19c46bba2d2120219cc6bb06724e329e1c39529290ce60548c3306721aec00293c304fe529a9e1c6bb06725384054827f000a2fac60d835529c60a0c3e287c710c21ebc8379501000a2fac63e854d06aa4f0c1ba821327ee319c29d87230e42187c3469095029641c29fbc375016e4f9411b80f502ea0a8239fc28b27ed0ce6a7083250d761cfc13f839b000a0ce239fc27f0e7d51de08d93728e7f0dfc1cd800517d60d541ce87c510c21cfc83e864b28ee434a8c5c16723160682a53d4a717d501c608c83ed00e153869fe86baa9bb0d6439154db8d9a132428054cf8a9a43aa8b3d16723cd44be2f6912ea97300ec89153f7864a458a9f8c0f505494ae69fb849a8d771aec0548c3386f2503a35dc6bb01511ed60fa87088d7700140ae8bc729724ae41098c451886311c1ca835f130226149b980d5021a49dc1298bfd0d76065c0d583830506091416c8c3b0f6a045483793f1257a30caa5cc15d0e7d4fc647b933f004643141e882ba9cdf39bc6348b590c5631f2737ce6f0c4e4fc2737ce6f16ad4d461bb93508d13060c344469d86ee1a74397549986ee0d42a4bc32505f150f69fe92b9a5722e2255fc3990e2a425ca1e90b2922f1b4c8c44193900a1b1a054c1630152245c9f68192922f245c55f42dd86120b72a1ec63328792afea4c8a0515e214fc0028ab11546064c054836929722afc1c08283071a1d4412d936307522b9c35b8303249e0444a4b54b9a956064aa4cc1930152524e1b482a6a7eb187c11d532d86a205d414092ed86ba03ec974d4cf249d46861b294dc8f0300fc0854689816a08da153c38d0ea252e20c9c19302c506de34484cb0521064e0c981b701522bcc1b483890f2200145f78c8106d229fc10980fb2772307c14183090f01064e0db82a72342064a924c30529c546860b180a9072a0ddc10991510141064e0b182a715e206dc0548369140a14fc0028ab106ba084c07d924f0f1a1e4c3d8885f282e187c11c817503262afc14194dea13b0a3417c507d83520e3c84f462586fe18924adc42b01091a2e266868a8f5b0a0c3d64939872a03549744899a93207fa3d6c30525d90a9e15381628e631c5c14783508d37006400580ba854f02a40db82a706d2001451e838904261e4453e8a7b06be4ee4525838305060c2434d8a6b257a21543d994928d370da444c889d213a4922153c1b701520da41c48791000a1a6c1538bed17b60d944ee879310be4af45f542a78d360a9c1ae934d0f5a31a2153c35d06d20e243c9885f0f1221849dc893907060cac38882130e6242549bf817503060a9c8a4868d22a6094c32581ef0e721adc3834939981a306c95e8c1c8d370da410980050d362fb449e893929b621849dc895b177608dc942818317c64dcc06a91a092b702bc05a8939127a4ee45dd928527ea2f8a34dc369213a))))) (q (q (q (ReplayFast.packedGroup 6 0xc5c5604fabaa8e2b2c972807d061e2ffc36d8c3d0a1e3924044805f00c2520a73ccfab0c12128c73c8c2a9f570c4437786f70b760b0c37986090b72182c7e48faf20ce00e47d54e798de61bbc37b86090b72182c7e48e7915ae3ed6a8e851115dd39e62dc831125ca1bbc37b85bb0586041c37985b50c12182ca69872d1f9217847d78359058603d47d58a631cf2538c84586a09cf339e460486db18a93eae1fb84111f7245dc70d4e799cf23eac36a850f18113eae2878c609cf313942c487350dd60a14a1282bf10ae3ee413683f7167d0c4630584a306222f2455983170dde16e4ac0860906222f4c37986f70b6a182c7e48faf08120fdc2088fd11f863ee473c8e1b0bfa2f742a484808623182430584a306222b5c13c8c2a9c2f50d49564b418aae541c95643118de61bbc37b85b50b72182c2518fc706222d0437986f70b7616e4304860b1c2e3eac7df8fc89f571bcc251830705362ffc36d8fcc9c2f3ebc14d8f5496830c54ac08fc916823eac61a83f7082215249ee8fb51c2e17f424043118de61bbc37b86090b72182c7e383111f92137c7d783f708223ee470d806324053f1e2dc86f30dee18242dd860b09462b2c7e3928715820c1491652878c161bcc37b86090b7616e436d8fcd053648b67e48faf1f7f0fdc2088fbe9f9b16e42dd8f711eaa3d7c20890fb1bf93f1e30584a315960c4c37986ef0dee3f527dfce1b1e963ee414f806324063b9273cc45b1c363f0c7dc85fd1cf52d067e68fc71f5610241fb841108b63efc7da8e170bfa39e242bc33d067e1e9c42c82f68e5b128c30585b90c121bdc3778c4918be2bd403e83170e5a022c708472d8a22143c63e957518ed128e30585b90b6a16ec30486f70dde1bcc39684a310ae2d0462f807b011648b470892870a22143c63e958318ed48b618a830f17e248b4610558389f2378e2a084d896831bcc37786f70c1216ec2da860b0946215c5a0807b1bc6022c7244de59f160fdc7c34de38c121bcc37786f70b7616d430584a310ae022c5a0807b1bfa386c37986090dde1bdc2dd85b50b72182c251885701162d040e38de30db652143dd91fb252d378e0e3807b290a1eec42c8de50252378a6f2c3f702523792943ce0b07ee38325a0c72d250e09c45a0485790ae128c2dc85bb0c121bdc37786f32af6560a56ecadd1c51560eac184a4ab0b56146fe81c71c355616a428e2910b20fdc71a5583ab06419c62a850d02c202a2ac1c6db098613642a08549015212fcabe95830a2240daac1d40d181148b6142922cab0314ac29384d8aaff042c26f557d896212ac628557b8c163e86304808a82ff00d497b817f038e0a6c7d055779ebe3e2c0e38fb8a08f152426c4e45806a0a6c9804add9eaa077c7d7485795ba128c30585b90b7618242d086f70de6391404595770c52189c03b8e291bfa386c01a83bd062a215a7cfc02b1fde3e7c01a93009f3f00ac823829b1f853916251860b0b6a16ec30486f70de639127bbcfd11eee071c7cf4e459c8a3ddc0ef8fd0aaf31b6c8fd4add8946182c2dd86090dee1bcc04584a59f923dc40ef8e488947182c2dc85b50b76182437b86ef0de61294251851d15b955de0459067a0ce55c609884111f5d419e7148e1b07ee04a471a87a71bdd2b7637986ef0dee18242dd85b50b72182c25284a30b422b74ab890670c5202a4abb928786d24a1aabbca8d0a1615249448a90aae70fec092901d0f4e3cca56ec6f30dde1bdc30485bb0b6a16e430584a50946168456b8aef15ba55c67fc84531bef3dc482c8fc9006a4bdc8344add8a1655c457444a395ba55dc56b8aef0a2255dc56b957315de128c6fb5577aae6189c829862720cf419c7e88f772006410c1fb90250f4e04a479c557395a22b7c2888ae115a22b7c2578df7897e40da56ecadd15ae2b4431390031fa23ddc821906695bb022c6fb80791c92143caba8adc9bef37dc7fc951d0c4e400a6fbcdf708223914313951d8a1e150426c84c315d139160458e549bef022c03c8e48894b1bbc2da86f30e5a182c2dc85bb0c121bdc57a8ad92a3a2b8c2529577011601e46fb8e431c223914ab98e20aaef1cb42878aeb2aeb150494444a58e5a2b6457885110e5a2b8c56c8af5097e129254bc62b152d1296252802b205e40cc7f28fbb2ae718ac14d93310aeb44ec2ba551d8c16182437785b50de61cb456c8af50b7255d457884af2ae6152426f84d901ea14ac261848115d602742aa814b141254740a290ad0abd55d6379851caae7142c57595718a924a227afcf5f07ee3d52396c36d0e591cbe3ab872eaadf1504838538386de06049c1556d8a7e15743fd87d2a3534bc431f8719235109161418244a6d7155c1ac837f0ac6202c406881710c241bc3b792ad0e420e7435b868d06061c1a144c289049e4daaab5c75525815536354954c8e571d24a6993630c621caaab4d50f28431d54a105567a20e1592ab2c63124091ac631b86b10e6554e61c29364a1a70c848694a598a7a29629cbc6af272d4fbe1ab9538a7cb0ddc9f252e78a6e4fba946c03125191a2e1ae92e68c43033c310428f851e1a2a3eec05b0fb94a4630e9290a4b7043492d50bd8a6e42f2157c357055d51d62db9474aac71b6c280529b8aae4a6c2b05561aa565454aafce2108163902aaec4d70579556e29b8539115554e61b09538855f) (ReplayFast.packedGroup 6 0x38a472484091c7d16b62d6841708223fba2d6cff9081a40da2bac30b0bc215d22bcc1291bdd15d61f9861089f313e472483fb1ff113e61fb84051c510efe1df8ff907ea40da1dfc3d707fa0efa252cf5f1ee1128e10f822d24963dc20a8c549109a41c429684c50d0a48141a5834705ee1d1437540518dee1bcc7e48d5300a2128c1f984a509f2054470d93411f720ff47e1926f1cf6508c06c8eae82a30fcc0a844f99f92011c01e8ee5025a386a252c4a300a21bdc3798fc907e6129470d8151880a3ee43d38150894b070c6a9934103f607d47dc8f4b1efe0ff402d85dd1f864c1c9378fd11cf605ec3ca87cd027e4644757848d1fa5128e37986f71aa601442518e1b26823ee47e48433007a44247bf805b0bba129478e87790fce490c0458085038601740d182471d5d129602886f30dee128c70d803d2171128e02886f70de6037c73d926f01c63f0a028c6f70de63f240288e1b01b63abc09381551e3906b60968ee482a3049c78e40518dee1bcc0a88fc300a2038473d417f8bba44f2028c6f30dee01443778fd51f5e16bc185803709463f442528f4b006a463c3e887d70fb61f344218765035a070c30781f5223e3dfc10f84f91fa649348c88fb900ae1e9c0bf44f98f9a42848c3871b1f721a4c24a857b027e3aba0d6cfd5094a3d2c01a918f0fa217848fb8f7f2196461c0d644a583f64c8a251c6f30dee05447e180510dde3f547d785af0cea11541de87d50fae20c442184a30c5e15fc34c8293094a3d2c0fd94ee894b1bcc37786f71f923f547d785af00a205447e18455077a1f544188675094618bc2bc87d12252178488f81c3038a3dfc3dd94691e3a1b6c92c87808947087c114924b1e95054618585e1086a184402886f30dde1bdc7d781c303f63d2c88f821f0452089c7e88e7b08e6161c96680be80a31bdc37786f31faa3ebc2d78fc91aa60fcc208840907ee386c7e18fb909161e9c87d8eaf1e3a122427c8051090a3f4c29884a3038607ec0fa8f4b1efe00d48c887a121621e5c1e1919f26624a342298e7b043e3b940a880be8947122c75785fd01b239ea1dfcfef07ee404a188cfaf02523c8a0bfcf3b1e3a05fc785430b8c163e84048417f806a41a2048c5b90de602447fc86f30122392437986f70c120c2c04895731f910246048830b062216e42da85bb0b421bdc37786f302fe55c41df8e571bfa386c01a829b0aea41a21dfc6f30dee16e418595711c51069e89d817c82ff05fc72a8411200505feab886290c4e37f47149331006a4bda048c30b0c1616e42dd86090dee1784379809102fe2b74252841107ee56146fe86db038e521471a806f037d05fe37986ef0b6a16e41df817f1ff2024418885bb0b423dc482c9053006a0a6c3138629260105fe04885b90b761bcc0bf81d91ea905fe1df8311094618a431380910616182c2dc85bb0c12168437b86ef0bc21bcc20483f71f3e16b436d94692aee05fc7a287a70bfa122c2448e711d523c2c02b8f79005e0b3412685d70786424c0d345ad87ee168487d8fcd1c8a40aa251c30b0c1616e42da85bb0dee178437990031eee0fdc03081bf204a1b6c87d4091877e0c2c2dc86f70de63f247d784111c360c2c37986f70b6a3f242dc8faf07ee1024188860b0b7618242d08fc31f723d2c7e8848b0f4e43ec2fe80350c4e3abc78e84890db639ec1e1805101223f4c8fd87d11efe482412680c8877f0c2c37b86f32af60efc03d8e1a877f55ec1df85ad0616128c2dd86f70de61294187850f187e1b6c60046d59f663e8c2088e0c8b5b16d437994d28617128c2da86090de60c2c2d694d3185916b6185860b0b6a182437983bf29a62b621dfc27b06210c2e18884a30c1616e42da85bb0c12168437b86ef0de61cb42d686d5077e2ab473c830b176d0efe36a86f30dde1bdc30485bb0b6a16e430584a306221cb42d6885715720c147d78fd11e96189c31483be90af0c4437986ef0dee18242dd85b50b72182c251872d04f616b23c0d0fb1f711b5618886f30dde1bdc30485bb0b6a16e430584a30e5a16b436a88570de61bbc37b86090b7616d42dc860b0622128c39685ad0db61e0413d8ad28f031bcc37786f70c1216ec2da85b90c16128c188872d0b5a1adc3c0827b1559215e13d8ada8f031e04134827504f62a84546837529e51e061bf8559255a09ec4358a008b5b2f043c08ac30b1a162c18a83911faa3f447a586270c520a7c6128b2d1dca56042a484d9090203ac057803f0b591e065618bc117ee0c1c7ea8fd11e96189c314829f184a2cb477295810a92136424080eb016e1e02396c5a10e5a215c5fb8ac305260c3c73c485795861b6c1428c27284a0afc59688570c52414c8128f7709d61eec79c4e799f5e3f447a586270c5200d497f472d84ea09ec9458a8c8623128c30586091cf20c4456b831718550c4673c83110de61bbc37b86090b7616e430584a30e5a3fe47df83171f553efe5658fbf15d21b6c1868ac09f7f142ca8e8aee9f6b55cc724472d8c1616e4377872d07ee10447da86f30dde1bdc30485bb0b72182c25183111cf23eac1858fbf0de61bbc37b86090b76182c18882c30db60a1415f88570b7216ecabb8e351bef0184901472d8de61bbc37b86090b7616d42dc860b0946534c39683111cf23eac2d0830d1f7e0a14a128317152a414c3168df69f7f)) (q (ReplayFast.packedGroup 6 0x36723edc7190e2e05b41d985c70b3d1f5e2d583bd88aa0ef2019c1fb03da07dc38c852f0a5214b40b683b50f3a00cc6d0912f0fab171426c403383f607b40fb879d1abe0eac1da8d331a92070c38c871706920d340b686b70bb60b3c17c87d50b3e16842e085c51b36367c019867d19da1f5c6ce87db106f091c24a8cd28fb734cc16785db038606843d188050d92139499e8d050252363a3ebc2490c26462a3eacd33059e0d3c1a485e904aa36741248b7707d22dec6c784ed025e341499e8cec8f3b0ed46998d490e320d3c2978717069214a41a6816d0b8e109c897859f1b420be42f482cf04aa36741248b7683ab00ec38c852f0e2e14a40b681d5076a1f542e3912f0b3e172c2f4879d106e15c487e86771b4a4ca46c347d58e320d3c1a487150faa34a46a085d3241a41d46a686770bd219948668d448fab0ed438c871702da1f542cf85cb0bd245fc87e8d628fab17042e287d50ba634d469c86731ec11f5641b91371b4d07561a783490faa1f5c3ed824304a621ac0ea8d2d1a56169c8df848d1a5d07567b18d5503aa35ca435cd430cf635023edc7db1a8634a46a085a7237e35142468f471991215e2e885d31a591f6e38c87150fb620f62f386648fb71f6c41e8d6703aa365a41ec2cf0bfa169c7b38d548fb734b433d8d2a8faf1c6438b816d0766171c2cf85cb0bce1f5c69488371a6a15c498386771a5d1f5e3eb879d106e15c433b87db23be1f8e6bb93071add1f6e13093071b151e766a893090b4615c433b879c8faf35cc02d8d47106e1e6c6cb867710791f563ea90fd1af11f562e890fd1a9a34dc41b8da50faa358c98391351b0d1f560ea8d928f3b352c9838d448f3736449838d808f0334c483b8cd08ecb169c2d28d648e8b17740e2813f10324cc2397c36d0e5d1cb60fb808a8d2712a431390bc8cf7169c1fc916e8cab13a42ec86c88bfb174c2ff45ad8bbe18422bfc859090a43aa2bac34b29e913e632684e289ab0d8c31490bc894b0dcc2a292b089470e349284487888e43a223ac2b722b110a60e3919c8623017c901415180a21bcc1f9857502a20c4421481f51f2e37943d381291e1d10a60a883f300a21bdc37990671f6a3fe21e1c4f90bfa38d2188c6f30dde1bdc028857502a20c4421483c307e611d427c8e291fc61e9c0928f2288eb04a40978f231dda112601c912287871bcc37780510aea054437b83110852070c1f985e108220fdc22487a7077e35fc71a902b03f616bc2528035053641a43ca87990f361f3441988430f3a1a641e1857f0af619ec229813f1d7212fc24684872052092432a81a10e6a0b2437584fd08d715a429844498de61bbc028857502a21bdc188842907e611ac22481fb20cd11ae37986ef00a215d40a886f7062210a40948f3a88931bcc37780510aea054437b831108520fdc22481291e4d112637986ef00a215d40a886f7062210a42d781c3089200d414d906902521e543cc8f2d0f9a210c24586991d4215ec09f44498de61bbc028857502a21bdc188878108530fcc7fc9059206e3ed40e181fb1ee200d483487950f9a10a43d3901d0bba016c09f91910e8910a683487950f9a3ccc40d82cd00ae40740cf848b048e1d92188c1c307e612842d683bf03f607d43d3842906223fe482c8f711e6600d4166805720d21e543e69191033e415c12384951d810c46204831088533e1c2048f9682a315d41f980510de60544214844908d63e5c0fa86931c921e9c09284d488d711ac1f983fd08ea1e9c09484d488eb1a4c0fa8f8a88d740dc7c881f5026238fa224c15107e60144379872d0d2600f422490370252448c79644498de60544396869322360fcc2a4857503f610a40e180510dde1f5482c901d1ee20a6c2d8846b0f2a1f346fa881b05923ccc22484dd20e2131ca3d444988924cf2235c179238e08a474691a320a5112637981fb0616178436684d122360ecc8b4847508d611248298e8d0476167c33a84a311f91f56379872d061610a402883fd0faa04bc77847d587e613443f1472d8de6054421483f30f4e1354028934128fa1bcc0a8842907e61e9c26a812900a113567968f33082e4d046f7446d87e24cfc1ea442982a20ecc1f9805106161bdc37785e10de60d0c38b87191b3236cc6c6859f082e0ff40b6816f296e329c6bf8d271a7a43ec3d3829b0db6343c166892282a30ecc1f9830b0bc21bcc93784d5091610a40a8834906861c5c1a7871919ba12242cf951f1b5e05b40b7846f047e349c69e825d1b5208b412688da82a30fcc26a846d24a60542236c4d52682014437980470d0910a626a83f30f4e49bc02886f31d1a04a473541518f4e0c2c37b86ef0bc21bcc1ea930b08da119c8b4907108520054244815089ab49bc2ba81c307e6014418586ef0de61cb426a803d03f64c1c3ea8e951d0239c47498e75053616c411481790f2a1f3440d91231cd51f5626a803d07e601443799123010a017406c87648f0304a478547659d8204a475047459d82123482b44d58de60c2c02883f30d0a011c1ea84d109aa119c03c87448e5b0fcc0fa8685008e0f5426884d508ce1cb43a2cca70a611cb60988d990a611a4e349872d203a100481b472d880a105c80946939c9238fc1fe8e348d0b1a14724812f1bbd1a16098812b1dfd0efe1df90131fc6102480e45fd9fc6104480e45ad8b5a) (ReplayFast.packedGroup 6 0x17f42fd841b082619bc43541d78df634246b6419f89420eec0eb85a319621bec0cf857107e6106c9928d9083af0eec25085d303ae1bec0cf85fa83af174c0eb946f2649075e15a83f30846075c6bb42b58b8e0d3c1a185290a5a0f0426e823d05691e063c084191f9d1e066b785e9244e361a323c04d1982070c323841b0826101c3c043dda0ee46441ee4cb98912358a1eecd871ade1254667419f833e0f746bf4cb18b4616946d38d89264e35ea3c0d19110d5191e66082f30386191c65886fb1ada00a43c04cb19982191c6588cb9009a070c66086471046464483b8d63199612548c38d54997333043238cb1104a42c43b291ba99631d940e185fc8f03169c8e790a30bf9191e02681c323221e0432380e31b0d191e3c08cc10fb6070c17985e701be32fc65c81d72532191c65d9343226a32c265dd1351b09191e2e387190e260adc0c08da7197611e43234cb9998201343c091c1197132fe0718d8a99731f6c2f480e31add1e060e1804d2322330483b87db0f02208c06f8cb90bd232fc2468ccc997f330402691c10f0132e62e38cb91e6e461c6bc4781838601348c887db0b8e0ecc66082f303f21c64297852902da1e042f3912f1af2364c40e86f11b551e060eb804d232241dc3ed85c70e321c4c65f85e90f024cd41304cbf8fb617cc9938da483af19cc0eb4781a5321f6c2f9848d19b2135c65f812d0f0132d6699804d1b3a46443d280df196a1f942e38f3710a635d215ac2b51a31330617981f9198234140fc8033193a049c6c74cc185e607e40198c9d01b605546694bc18b8e037c65a8f3701c6360a179c03305e6081a4abc1311b1d0bce30382f28ddf15b46c042f382da16ec6cf8bc119821c6438b87db0b3e335c1a48715069a14b417983fb0dde0be466a860f135e255c36185011335335669d81c3069e0d243078cd504aa36b4124890e8ddf14a429686ef09b10bce1798d670de635b2179cd2b0386470c3d287e505e635725e0cbc1198200cc0b68c9d0b76181c3ed8c951b3e379465286f3194d379664b8c9103860b3c7b383bb0f39367e38c8717076a53e2686c407009e4702684c5a7082646ea67fc3b5225d33860988d9499b704b46704cd7826235ca660ccc11a821f6c5e086071a9133066948cc11a86335c6a48033192601340e1918499af00cc6498cc11a860fec69481c319ae177c66d4cd79a52070c66b8cdba49a353266bc1c319ab1c6438a866504863d8a660c7190e2e05b41da8bc11a9216eca7c4bc1806617d41034add8916335246dcd2f1a5634b49938d3487bb17a43ed83dc90d735cc6ae8d930bd21f6a42bc489194120de89492109037168c98147d79b1e101c64d47d1859e0b5c67c479d8f3a326c6b983fb1ab91e763ce8c95080a35523cec3f70822325a1f4c3e91aba102c6c0442b9a8e100c6a143e9881e10546ab43dd8912355a0fbc1f707f2100c6ae41f79ae6103c6aa41d5a60e369a0cfc66f1b5d00ce019819f07e652e20cfc349007600cc1f9923502b500ce0fd81d50066067c6ba403383aa07ec01981ed230e34ca0cfc1d503f6070c01987cd03ee35240f68d3307ba341438b871507d2334c1238053027e067c8a085cb0592236c6d043e983f607b40fb81d50f3a0ed40e180330f9a352469987190a5e14a40b684951b3a175c12481a107d20b3c8978da087d314a429687d487bb015c40d82cd232235d40cf88371b39075601991290f9a07dc0f681c306920d340ea882521620f7417b83e90ba641dc2158057232e46446648d4d1a8e1de424a8d4288571c5c38a852d19f233042158d0d0fa233fc281805b0dd646442f38d088fa31c64297852902da0ed42f6912f0fb617042e28cfd1a0e342c3eb848b1a0110ae68182cf23be068467f8249092a34221f4c3dd03da33dc0fb8d29025234c21eec1ed07ba172c435885687bb070c01987cd0e2e1c543e883dd20ee488c16483e9085617b446dc4ff0dd510ae89481c30f9a464491182c920ee14bc38b85290e2a14b421586eb0bce0554872442b89ca0f7c0aa8ccc87d307dc1f4815519910fa60e180330f9a45040aa8cda87bb1f440f6803322520fa41ee8d2c87d307b40fb81c303aa2094858803b06920d3421582f910d617a469b866f07d233848478d2b084e448a1f4c05f267a0fa4042486b876a1c6438b85290a5a05b43ed87d50b3d10ae1da87190a5e14a40b685ed0f4e44bc3ed842b0b8217146958d2f1a6a1f5c69c47d1838607b40fb803303aa209485887cd0e3214bc294816d00021f4443583b50bda44bc3ed85c511b634ac8c78d3891b741dc0aa8ccb231e3362435c0330f9a236c0aa886a91b707b4696805502aa33123e8c1ed00661f343e8815510d634b402a8cc490d741dc02d8ccc907b34bc02d8d6e8fa305543e881ed03ee00cc3e6803b107a41dc66d82cf199120f666280dd1a5e10ac89147d1876a0d341a481ed03ee0be40e180330f9a1c641a7871702da055412987d1107a41dc1248cd70bd21f6c2cf8ccb0b8212248528cd508aa333a41ec3b50e321c5c0b68cc5049634dc2f487db0b3e34ac2e08489214a34d422a8d2e8fa3070c0d08b77198a10ac06e8d2e8067208c3e881f703da07ec0e181d51a9234cc0198d75235a07ec0f681c303ee208c0ea8d330fa200cc6ba8f6303f636840f68d330e321c541218249107a))) (q (q (ReplayFast.packedGroup 6 0x171c930834f264a169a046c1910fb602342f684a10bce54ea046c08d086617d40c88837805e43dc935422f86ca4234990408d845e06442e3802f0a5214b4046482f9aee13a413047819af236b42748d9288ff07440f38d2888eb19f48d591450d3110ce1178191005e171c294852d0866023604688c0886708bc0c884750866363c42b8d7509421f6c2e383b3009a1c6438b8d4908fe20bc699447f839a477c9268da10bce367223ac4a1032208bc42b802f009214bc9998088845f038c017822f193e4c8c3c042b5992232840e8924c845f12840c887db0b96171c026802f0a5e05b4117847508fe327433885a3056a325c24b85eb1922074488042b5993a0d3c1a483bd0bd23244650825503a20ad223fc4a110ae064401780490a5e51c424c4475832212843ed819f106d08be039861f094206443ed847f045e19d4435843f08e921ae2ef886a88ff01cc30f84a103221f6c2fa867108ea0f9421f44758322171c026802f0a5e14a4296848f15ae11fca5184750eca2132460c76509b921ae250953a90af00bc01d91f283a7350c1a4834d0bc217946be81d31a5900ce1a78349006520de2ef953a905f44e4a9d47d58e261c541d3856d0eb5074e17c81d3224d1d9602292328c5f273413e88c68b8b234413f88c088e3074c8e142d580ee2b6c56b864d154106462fc802f20a20aea026c3f3009a17140c8848f0f3906462e2804d0f3a18bc16a802f008a16ec0c885c5009a0fcc1a783430cf64c94238823c8cf719ec64b8d6f082e35ca33dc67b19320ff464d467b880210146c0462f8b8a0134017862f24d61e72317c5290a5a4db216ac2d50b8a013464e8d75080a1f5a16ac04d0b8a0b5441b8c9685ab013420382d48b8b0fcc017808a87bb35cc6c783ff0f350bce17983dd1ae60fd46c043dd88120fdc6b742f39aaa355c1fe8d5c809b0fcc026867b05e50ad61248aa4809b0ad40cf804d1abe08be0cf8bc0809b0ad41f98419083617140f483d7005e05b46ae92610b8e1f6c247821f077a172c2f48453045e364c3ed85cb244e01342478453005e498410f8825104620bc3e6900107ba184c333862e87bb0f5c1ee932715b908be46d8d370c26199c117881a8b8b0ad41eb8d5d005e49ac3578cb085e70ad464a83f3033e32741798c99005e49842e3834f06864c9c2d3c3c104790ad60b687170e320ed42e2859f0bd2172c1de82b50816104c2d383f30cf632646488ca10916322433781d1230241da33dc02f22f1171615a840f08260fcc2e28063193517162e283bb0a5214b498b8c9b005e022215ac02f033e1f5464e83f322f1067e0b685bb1b3d00ce8669244805f00cc0cf81ef056a00bc2f887db0cf61d9464e87d58822363a3b2c413081e326a33dcc951abe106c6ae402f856a00bc0cf81ef0066325c6ba82d5883635ca15ac2d5005e19ec6b7819f03de35d415a87190e26037c65787650ce635dc2e084730c7d1d9633d802f033e0ad40f78d750faa070c3b2467b833e05b41de85c50cf617e2419c4891b551d963b285708fab19ec15a819f03d6215c6a0467b856a00bc0cf81eb02da171c1de8cd71a8517e629494f6877b1c6438b83b51b950b5607182b5805e067c0f7803303861c6438b816d193a325c1da85f10fb6167c64a85a10b82327c3398571104a208c8588833056a328424482d4856b327464f8673192a173430982b505ab0ef464c42b58916194c644402f833e07bc01981c310d632742e88cbb193619ec4119129005e32543ed85ef194a13a4895402f8a5214b41dd87d5006621ac0cf81ef193a070c1eb83bb087a169c15a8cbb0cf6209485883ad0e321c5c38a816d005e327c4d38c61134244e42cf8ca1036217bc3098c090bf23292017c7190e260b5431f823508a6321c017932a856b070c019886b033e07bc64e8cbb0cf6208c89485d10e321c4c3398c9f0b8218fc15a8453192a4294908467ba2de19ec2b885a1056a325265dc19f03de00cc4358837193921ae435819f03de07ac4abc9571a9121ae0cf81c30e321c5c2e8840710d60ecc2e391391a1a32ae38c8713233215c433b90fd1b0e4cd46d2404f809e4652435c19f03d6070c43582e11a8121ae02781c3230a215e0988d5c83af1c5c38a85ef05ea1baa0cfc033038633040cf8c9103ae34ac42b82e11a59215e69883b508261c64297852902da215c69d912f0b82171469a8d390ce648548da48578826169c9848765904a42c468441d78066067c64881d701c634ba0ebc19f0066324469880df01b632ac66284712306336a0cfccc10066067c3b28c9703ae20de2018c9a83af067c0198cc103ae208c3b28c9700b620da3b2c033033e070c0eb88230f9a330483b876519111e060708c868ecb1254650919100ae055464642b58e321c4c33b867319324cd464f41d7833e00cc0eb8c950b8e33042e981c30e321c4c15a91990ae2327c33b863f08de326215ac19f0066075c64a8cc10ba6070c1f982b50bf6168c64f93250c8f3264179c41519350ad633b867319324c9464f41d78066067c66085d30386169c33d85ff0bf6325c205866f10ae32620cfccc10c8e067c203804d2319067e32387cd10461e848588cc10ba60bcc0e1819f03ae0eec15a84d70df61d946c0886b083243f23b2c12d19e50ad63ed87811962106489a419f833e075e0eb87650ba6) (ReplayFast.packedGroup 6 0x1f647c081ef1e9a259601385b1128741a414d9448927b0ecc1da82f3118a1bfc1e148c5aa56101420d84111fb5218e1d983b507851bbe1fb84031c4518be353872e890713642a6810a85e70ed41d982f3090654b43778e4089070ed41d982f309060fdc20786ef1c5d16762cc85930b1616749f989b90c4e2782179c48308d616642c9858b076a167431782f307ee142c9f98cbb0e5e26e431f89e10c4e38c2179ccbb07e60bcc23584be8e5f0ecc1dc8ab08c5f162c43183b3076a54b47208599077232ec26c854b0c7e390c397862e90c7120c2cc858b076a0ecc1dc83f710c632ec26c854b0c7e18bc7184863876a120c1fb840f1c5e0ee4397c1510a011bbe37c83c28cab0ed41dc85008c5f26cc4e6862713a1120e1d98e21076a38742018e2308d6054471384e90a220ed41dc8501139111ae235848307660ed43ce83be88d70ecc1da879d05e60efe1db83b908d50bce1da83b305e6388471683f51c6d0bce1da83b30e5e0ed41d98fe507f640220d3c3b50772558a044c4b513d101f6317807d034e02241da83b305e612842b686ef07ee35fa0d3c3b5076e0ecc1dc8cab08d60efa044c3b5076e0ecc1dc883b09420efc2b582f30a6101f631783b5076626d403e8089077e120c32a81a7081210547ed81fd03f607d47d188631f021be40a88fdf1fc20a6c16788c5095e2b72462c94312ca551c1429496834f120c1da83b303863f5c207900b03fa07ec7d8802b076a0ecc7eb840f20160efc37c8151201e404414d867d034d19563178483076a0ecc1df81c307fa0fdc2018fe703fa07d47d28f8300b61be40a88feb1fda19f48a082cf0f46201432a448389060ed41d9899e8113022431788c507ea10341f983b5002e003c0428e2c918b02244da862f076a40241fd893d1c6d02264da83b31fca0ed41d98fd90c5e10041d9893d1c4101f631783f3002e003c04489b50c5e0ed41d9807d118a267e4658e1d07fa387a465c40907ee38aa462ce37076a23141fa8e2c918b0ecc710407d936a18bc1da83b3119601f440684830aca1cbe20684011fb1120e208872e80fb18bc1d9878b20de267c9ae9321013a187c241807d1189232e317807d1195267e31783b3133e32243978fe4998b0da411c4aa195421a8249ec3f312792716aac937c936b271431783f3097d268665f89dc927b005c007808482d720342b2416982d205ac3b948d18a7e4a7c99046ef8dde3662317c8d1134218bc49e82930282008400b800f076600742a489b513ba1e4c42f87d30d1a55fa5e0c28506364a4a4e2c3b3077242fc46d8cba93371a34a094837876a0ee498d42dd85060b72317c99b0c5e271425b88368c5f18bc5e0880d19131e2c837935d08b64c825e0cc890a7e158c2ab8555076a0ee45e085010da646844f74cc1887210dc657c60f01052f068d089cc938b32244e2462f991218bc4cd883b096e32bc66089c58a7e0ecc5e083b50772158c2aa855713664c6c4e24cc18a7e2774052878f0f161fbc406845f0a36158a657c021002e003c00e8caf136932fe05292829977152434b49a187660ee44d086968c5f322441d899b076a0ecc1dc8fef1fae18bc7f284370de63fb42749171139118be64483b3133614fc3178bc10ac518be2aa83b5076e12640aa83b5076610dc979860f0c5d32d690480c8907732d42b68569107532d61d98fef1aae32aa644cc89133532c61bf839c9913322425083b3076a10dc4688add89420d9438d85990b26162c0108017001e16741d9801d27e620dc31f89b515ba4af4313885d20063fcc3b686ff0d4204bc7d44caf8b32164c2c5859d23424fca49ec005127932ae2b590869913128425584b5106e26f24cfc3650f1641bca27935c933723444cf899b094212ac41b8996933723444cf853f076a0ee464485630aaa155c4cd931b135d32261d98bc1901a1e2c83793ad0d412b7622b845526b12a8684d932091a30ecc1dc854111a2268626d88db8d1a03d4a0948d187660ee46f148c1a7522032435c715267d215e30f883d813a4d6241dc3b31ada421a41bc3b707660ee42a484d927ba11f4346861f013a455a3edc50d13351cbe1da83b3082e10147eb46018c2a186412c45a78b0a163c32144d3829602fc10f911e83430b3c12481a0834f16c401a81a7241d11d6774812b1f4d10ce1b186290a6e1c8a218c45726310ade30084da844711bc26984cf0e4e46a20cfc615044618fa0c8c5450e5d023611481d92249013e2f6867e809b418c017c04f011a0adc6a28d8103221f6c1a4834d0a5a00bc6c1819f0bc2179428082f9025204bc680813119d24cf464c402f809e023415b8d451b0200bc0269051025e33a2026c04f011a0adc6a281910fb6172c0268d890862079c89b4431811a013c02681910fb600bc93582931b0236242d284311b0e209442086990cfa362c2f685ef1ade20ec69742b7805e064493585c70a5214b415b88c0886317a42f585e71ade20f423a8d8a885f1b5c280404f809e00bc0c886af24d5013e0178191009e171c3b282b58a5214b426e404f83221f6c2d385ef0bce10cc2178431009a528c0278cb51939013e0c88433086210bca5187db0b4e17bc2f384230b96171c02682b51956208c3e6804f1a5a4be46bc404f83221f6c2e5804d009d0ad615a8c968b4f0644219842f106d10ce01781910686)) (q (ReplayFast.packedGroup 6 0x162e2cc858b0c8502f62cc858b0c8611ac06083b5076640347f4903907f200764cb88ed001e007405e916488d7187c2c983b508d6540cab54471a2f61272060c3b3076a10dc2cc858b0c8611c41f983b5076610e4925802b018211ac34b8fe90dfe1be47de926d2081030623883b3076a10e4925802b0b32162c3218755001e0ecc00e92b5208a03043a588ef1d0d1a5e2cc858b0c8611ac8224471877e225c18c41778b260ed4a9d87130e2a0efc0c9831902ee128425b88ed1356269c4d741778e2616642c5864102ee064c2c98cd508d611c20bbc7130b32162c3208cd7005e0d0c1a683b507721a5c37f86f90de6183c9fc8501096e11ac68f8d91105e05da34bc343069214a434b86fd0751335e25081930e261c5447689ab135e0efc18c89a78aae13544d34cd5801e007405e47678ece1c8a477c22d11dd334e01782290055224e1a78892995f5504015493783b607140ee8e0491e73cf40e78df2918f0efc18c4177918e24dc0bb88f2939312ac25889969383155c39b49bd8706138a362c6c50d1526d603c8e291c6a0fe4727446b88d627a4481862b138126ce31f937e91831d349a84893805e08e20a2c0f5013a05122c9c3bf0b2626d40b14655a5a64df21b0c361045605222c9c9b5137a064c2c98655096e223232ac593137a064c03e8655096e26aa32ac5930a9e1c4c8434593936a26f41df83190c9627242c9862f00fa26cc25084751382155c2718563065a23022c9c5930b3227243328389136a0efc18c89b3137a128432588a5112622c42ab84e3065a50ac3498655115527261df8089063119561b68389077e0c644d98021002e155c2b1880b10c21cdc35b865522a2047223ac47513e926d69c083bf063226f44e488370c96064c2cc89b513b6162c31f84a106860d3c017815d0eb636a4657823908d532be4c7953d13e92736017834f068608e24dac837094212dc4da89a7135626bc1a1834f005e155c26a88ed016e08da4e4c715270111f61db83b30aa202dc23e49bd877e0c642cc8593011219941da83b701aa126244bc4b5195d022666994210732008400b8cd30ea24fdc0ae825b105a52ac4cf85330e2a0ee444b8089139a27a42868555137a157c2438cae937b20343c589dd0a9226f2044c399133e14cc6698751295620b412d8021002e4fdc0ae815b112e003c03e896b13a2022413b89032926020c46a85550a1a27244a48327091a503244bc8a5112e220c25a811128563cb2669c99f0a9a543a667c12b1d9533361ac92bc99770d9c98e4caf895626f243dc87b00fa2482655c4b52af932262af8add8fde2042232c46507392ac61cd950e89c3041c27049e18732096a4edc5370a6a27024e4c55f137342b434549b58aa2421a4d9c5390a6a224a4cfc715210d261609d87850f920e724bbc54d0d2d2596189839c913b1bec26c4319863222740ae89db04fe261218cd1b1063202a2392ce631cc20a6c1148724928701dc6e981c51ba113861d983b90a9a138249ec37902a51cd61b386af0e69243e1b3873492034af4313885b0fde1182431c6a9108f0dcc16043198eaa0c6241dc3b30772152c26d48378e26154c84347d9a6c249d23ced08b028d1d2e7f7845b1d0d1cd6142831b05811b561ac944c8d8f0ca40c082c28d8b42b42b2469586fe4d922ecc4ab0ac5167695686b70ca90316086811f02b603140724547a20e157223ac07d11610efe23a84bb076a0ecc21c83bf002e003c65744758326269c23a875904fe25da23ac1930a3a11d42b4862f132e269c2cc858b076e0ee44d5863f0c4e36a429844758326269c28e8997095a16642c5800f003a15bc2a28547135618fc44680bb08e9120e2a2874b0add11d631380a51d090efe1da83b3077e12ec21b4471805e347c6cd8da51d8a32da1dfc193077e05844bb43bf876a005c0078471094215b41df883b1afe368c0428ca700ee0b82238c193076a0edc24c815526e6099c487446b88d626f4316890088d7189c31488ee87870e24898431980fa2782179c2290e89064e00783f3002e02141f985930b160ed41d982f3118a064c30841efa87e21720c9c3b3076a0bcc462893d0b3a218c37c86f306321cd40c981ef038620dc235847483270f0c17983b50766120c80d90191f1219f423882cf0bb6064a241c3fb1fee3fd47c285d90cfa11c4167819383261e8a235c7350b3a0f0c1798021002e0ecc23583fb1fee3fd47a885d90cfa009c8348795108e1b1436384ef0592047478f446b89060a4c1e183b507660bcc7ec901b20323d6401485af0cfa5124834431987660ed417988c510c61bcc37c893d0b3a070c1e1846b0daa00a41fd901b203216bc33e83191f1207bc4a18f5886330ed480c867d08e20b3c09587a10f463bbc42090ef09060a4c34a83190e360e6c3ad44838042003c1d983b909051b561d983b505e6231437986f90b3a0f0c3ce8021002e003c1dc8fd91fee3fd436a8f5124d23e143ec812b09ca13bc7748f1f023a0e4487a84828dab0f0c1d983b505e623143798ff70df23fd433e89650b3911d6179859d02560f0c1da83b308ea0fec777459d87860bcc1da83b31f660fec7d343c387660ed417988c508d60fcc2cc85930b1610142088611127a1b541e181510df23f847ef899f0c5e32ec31f859d1fb9267e33e81c3082210141da83b30a16) (q (ReplayFast.packedGroup 6 0x48c1d9424782a236d40178d270a5a091c6d185a9049a4c2441187cd076a343c282917310b234f21dac151048e09b61368ca7025a0ece679830589ae1c02136c06d23f909360a88db5048e368c2e7804f0a5a106c20a8ca71b1a018c244930709160fc46d78da919ba141440d8f6d104634f43e6824d00a6068a123c00f009e1c6438b85b90b3e547c28e81a10a222324195893913ae260413489128343013c461832b134625cc49c826912190546027830302a201446d141518f4e343c0278d99005e349c0d08ca7236e34f40e585d300ae054420a840f1b1a35b42449307091636bc6d48cdd0c26199c126883882a3013c0d08ca7236e34f40178d270396018c2d485fd104a1e5c3788db3251a05420d0c7a71a1e049c6cc404f9aa6013c65381311b31013e6a9802f1a4e0d3c1a4834d0a5a0764027805d00c2018c02f8cdd04a634f46bf8d0f05ee091c166826d1b6a14242778b7a82a347e4679404f834234f40278709060a05bc1db83bc809f068469e83b302a2068469e83b3060a05bc6cc87191b46103c6b6804f0e150ece6cc8d53076605bc18283bd0b421e9c1da83b78b6e1c121dacd531b6a00bc69381d91b464c2441287971eca32f401b9122860b003c0b78d99005e349c6a981d906860d241d48719069e1c5c2968d7f06820ed41db85010bde1eec17a859f03ea1c2c2de85c31b4636a411c8d6d04524324590830516590ede6cc8d7f06820ed40178d271aa607640eb8db509d21ed456943b59b32354c1d9c1291a1d0d06007816f0e321c5c20183f71b4635b42f285b90b3d06866cc802f1a4e354c0ec81a11a1e0ecc6bf91ff08521e843cb83408767003c68780571aa60b341a4834d032e0bdc38c8717076617b41da81510616254c2cf43b5832e36640178d271aa6076438c8da304021c2c8a388bd0cfe35b21d9cd0f032e36640178d271aa607642968db50a0a13b4427820124b506860cb8d5306860d241d4834d03421e8c40283b30f4e36d417c85db059e1c2400787190e2e213c2f184e50d9219f46d985b70b3e253c13f89608767354c6cc81a10f4a1f943d08797005e349c0ec8d7f10a60d060178d2707fa100c1fb8d8d1b4635b49379307197a05ec6d4426d805e2a745bb815128d5077e2f387170e2a1bac27283df080605446d141a1805e349c0ec81a11afe177409f815519b906860178d2703b21e9c6da85db034204fc6d7849519b9069e0e1802f1a4e09b46a981df038e069a136c00f038600bc69387190e2e14a4296808b194e078c0e48da31a7a05bc2f2859f0dfa54620d3cca71bee34f20c9d1690c050306007823d0472025486a408986960d0415e402184da09ec5a4401d801e17049864017802e007474184551cf9007622c845b1fc9005e8178e8908ae3fca007c8c7105a064c1db800f111a022401088b12ab622ac1ac80170c1e229425a801c801f003c4bb401d8aae158c40b876f076e0dfc00e839d062e171200bc3b5076610dc250936a801f1384317868d0a9a02241db847d076a0ee4286800f129227d44e883550626155c1bf839d0f8a218495686b70a01003e04483b70a6e511442a885d10be21843f8876f0daa003c2ab80c1034e25c2007c3b708fa064c1da8017001e0ecc2b184a10b2633043ed45938b3a12d42c943b788fa20b400e88890a1a02244bf8995037618bc4bb8557125a263c346835f0a6e1c8442e87f1076e158a2c9c99f13dd11f6416801d08fa22242a6872e876f164c1da83b7105d1cbe23e8089003a1cbc2ad875b1b32421a397c01d105a20dc444447d88fa022413f89ee88fb11f4139883b12061cbc46e483b905a20dc43a472f86fe14dc1ac937126ca09e440b86b7116a1dbc36a839d11ce0c0c18981a9071e43d4471447d86fe007413382790c5e1cbc1ba847d101a205c837876f107622dc490853706b25114391839d0d1a187c189935f120920ee40b876f101a41bc1bf883b11aa14dc1ac87230daa0e7430f88bf0626224c84088ba9077164c83e85571016218495686b7102e1dbc406906f06fe20ec4b5853706b25114391839d0d1a187c189935f124d20ee1da83b9250a1b5428089d08e5f20b42c9887b2ab622ac437937120fa205c441876f0da911f69b8856508fa276a010c021001e20ec39786b5021520be2508496905b156c00e91b088eb12d42b243bf86aa259218cc357196100761df83190112007203ec75526a1007600e807d02ba229203ec07d284227a200ec01d02ba508423a401d803a164ca334475877e0c6425a955b08ea1a5c43d447d894211f22c5c3870b151e462ab92aa8e9712d434bc38509f117661c4909e8b33155c2ec401da84200720bbc74d105900760bb801d09420efc18c859900fa21d445284d50aae0224458459993d209dc481458b86363dd20bbc177270111c61d3820888d73cfc0ec81dd038a3df2060c5570aaa275205ec36d0f21021e9478432803b00742c983b5245100761df83190182272406083b5002e003c1d9846b0b1640347f480bd010e007205ec32b076611ac2c58fe9076a403405e80c108e207d400e447188d6162c7de83b31fd2166401585b30386164c81f83b5201a3e3c02d869723221e843cb91c708e23a1234bc3b308d6162c7f483b5201a030400e459988d6162c1da900d07663fa405e80c12496007671d83fb0039) (ReplayFast.packedGroup 6 0x346c6ca85a904460fa40fb8d5d077a122401a848b0b7a364c6688d910b9a199c3098653106a1e5c0464223801e00bc68d81e10b5205bc2fa87190e2e170c26b83bd2272167c67583dd1b26172c42886672625071e0b7841b080e104c6ca8d73048e35720d0c16f1936328c201840f192e091c64a402780b217d40a8804f005e0d3c1a1834d08fe0ed410282490342071c15d8027059a323c64d8ca3081e32542e184d704460f0415e8c8b193e321c11f822c859b00bc1a7852f068614a41a6852d0836104c68d8d951aba170c26b822307820af46758d91047e32cc116c299045a2a2215dcd470836324a0e3cc91083634c2013c02f069a0d0c34682bf0bea081423f8349004e323c64d829b08060aec64b87a705ee32341668aa8804f00bc1a683430d1a0afc23f841b080e346c6b9802705ce41a40e387950f4e1f348d78d02849301642fa8151005e0ed4102847f068614a41a6852d076e0afc556829d077213640d38a8d08520a6c1248c8e885300bc6898c930452038c6a58d4508de49e21dccd4f19c2328a1dbc0590bea054401783b5040a1c5423f8adb069a0d2402786ed05f22ae41c1868d0e262b5c1db875b15860ee40d3827515190ee63898ad906b2013c297856d0772217c3b7944c87731f4ca58871f14022b4430f847a876f1c5456d871315b2016402783430eb22b5429b83b7086644b4546861f11250ede2ab885510ba21843f8873d0cda158a1dac151005e01642fa911083a70b9c20a81d28767364420a8d8486230b9c20182d485cf351c14d8d9485ab35ec14d8d4285a30b4467b41c7869a0d2417c8d471a62071c6cb42bb994a00bc6478c9306920d3464882f9038f071c98242498262346a02cc249057601620e9cd450536362202cc04f02a21be4294852d2a320162032c02f03a6324c0ec8c8e80b31c5c38c82e700b216543084059801e1c5c38c82e70b5a1bcc3898d9f0b3e0ecc0d38311034e0d3c1a485e504aa14b428087170e320b9c38a806500b219ec937809103a62a645438a95152219343c041d3805e076c0f28d1280b317941a7834904aa019438b871905ce1c540e982d500b10ece37c85f885cf003ca8b82e6853b00bc1d98d131a460a7466f43b399de0a6c14f8ce2862316d432042bb801e092438c87170a5214b415d83b302de17940fa859f062216e426d43b3809e054415d8349069a0ecc37982f887671bcc02f852d2246002c006811d0a02367c305808a85d3018c8fc42bb85d201740428039007a0aea1a0c1d9038a34a2174c34902b50b9e30391ec856b00bc692829919e109260a88d49049233b40978d8e8493092401782b504020b5e03091f8856b022c124c957193908ae33786731b26369420793071ac507ce0178d1b04521e6c0fb41df805e07740e88d1082a3013c3ea81508343191c20c841b1b0105960ee81c51a6505460a8852f263e06848fe81518342054402781f302ca077c0178c8f0452327a0efc04f02a206840f9816501c6068e6698d8482cb07cc01781df045600ac6c28c9903ba16a4013867302ca1e5c41285fb0b9e068a115c1df034e19dc1158f41193508ae33b8419167d0246017822b0122347a115c229044e32da0f9c1a70e321c4c2df864083bf360c0718c9c834f00bc1a78343046e468c44941a38dea362a0d0c04f0a5214b444e417fa10620920a8c6ff009d02461158ca880cb00bc6488c8f1942327c124866b04522c1a02cc02f069e0d0c11c852d0a0232846c9878100b2101459d4059805e34841148da4809f01946d181a700ca368c0a88d7f009e14b402c86f7012214046cc817f080a0fdc6538d6d03fa00f48be417f9a1e36d41a4834d080a0d046538d3d060207f416b8abc80b301946d181511afe013c02c80918dee36d42748d9880b301946d181511afe013c0d080911b5e175402c87e7248605fc69e805b232105fe296879f0a0501660bf83df1a7a01643cf8d0e8123003c0d080651b4605446bf804f005e349c38c87170a5a177c0d188c30dfa167c6d985a10b7235b43e78cf321061f7c0bf8d3d0f3e37dc04885088347177c38c871503e634f42ee805b02fe1f9c92181a3048619920d0c0651b4605446bf804f15a607cc69e85dd00b605fc3f39243034609ac62a406582a235fc0178d270b52366420180651b6a13a40d081a480cb013c0178d2700ca072c0f18d3d236e329a032c1df1b5e05446bf8d99009e100c2e8802f1a4e16a437885ff1b662094411879722524a343bc8ea519e6343c66e80e705d201943ee811d1a7a13948db930f194d077e0a88d7f1b32100c2e8804f005e349c38b871503be34f42f582b505ce46dc37886eb194e36cc27281e3261e464c40e42b5801e1c640a88d7f1b32077c69e85eb02de17d434f870083bf100c0178d270b52072c02d81df1b6a4c248c991aa83bf016c0178d270396100c2e885a90bfa3c2441182c92252077a0d0c02f03ba349a0a8c04f005e349c296815103420ad46d181cb03c634f465388591eda141215ac1a1034f069c02786fd056906860d08d9884db018c8f342478b860ef20d0c2471ada05446da804f04da368c0d0841123de329a0d0c00f02a236d4123826d1b46178c38c8717076606842cf43b38a5214b42db84d884db00bc6938d6d0b9e103ca60911c849b00f4891424782a2091c2f1826d1a1e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x42aa22ac4bb0add10c62a2856f29a61a9cab79289252e011c994442b84e62ca2214c78b20de1a8484287208467197432b8150846308c4119835087d33d3c8b8400f812a00fc00743df8d6a41c21eec74f28310f061bb869d27ca42cc31981508343179c859861503410ef62ef90ca877318542f48150876f1e2442a83b5a6ba4c8404e861f26b50ece83c86d4801f003c7484289801e0a22188c00f0e550b9e007952085c3003ca1742d7801e502216ac00f29f50b46007869e81ef003c07b424f801e093a166c00f0cb10aee0079384856b003c94a429b801e1d0214cc00f280109260079402848f003c90e422d801e4f9a115c00f2475088e007938683ef003c36f41f3801e4a420f0c00f2391075e007930c83ab003c36c41d3801e4b820e3c00f2189069e00791428347003c89c41a1801e443a0a8c00f0b3d008e0078022811b00f4031842708d901662d2916d226d013e18f90f4806b1f441688d28806700bc6a88d25053636c2016c5370aae1d9a014c03f24a9009e0168029004e01642fa81510386528c030920a805b00a40a8802702de00b41de85c300b217d43838027005a00d442c402d801e00b4014808d004e05bc02c85f502a200bc38c852f0e2e14a4296803321c2174402781a1034617bc2cf867f0b420a748b78047104644a43bc83df19ea01540e080e7243a330a0d1c02f1a261c1c26b812f19bd0686013802d006614b4297802f0a524384027815100b200a404685f506860d340d086b70a022f3caae87068343003c013802d006614b4297802f0a5243840278059011a05bc38c87171a4a17bc2cf85a10349013e01784e509d213ac69281d719e900ce007815100b2009c014808d02de00bc38c871706861c541a6852d0b5200cc2e184d70b3e0af42e585ef0bfe14044128797009e2ab45eb8bcf02fa06c40188bb70d8633c2027c00f00b216a40a88027011a1c5c38c816f005200cc2e1859f09ae17bc016804f034213a40d241a19a860a64673404f856a3542019c00f00b20544013802902de17d438c8717006616fc2cf85ef0e0d00ce0a880590b52009c016808d0bea00cc6a58d771b4e17448b7829b104a208c3cb91290e0e05f43bc80011a0e0f7c27281d6806700bc1a6834302a20afc02c85a9004e00b4014808d00660b5414e85d122de011c41288230f2e44a40bd8779009e32b467c817f81ce4882027c29b0262342c0d18ca2806700bc1a6834302a20afc046822911262c42016c029011a01640a8802f0a5e14a42968d1b1a8e16a40f0804f1ae645bc412879710a233ac26b8d9505ce41a40bc802d1966468c019404f80b20544014802702de17d41de88590b861c1c01ac6db0f4e4dcc2b94029811a009c0b7805902a200bc0148d1b1a8e35740f0817f077a00d4412920d1b26122489a8d80806b00bc68d80351a8e07842d48797266205f402782e682ff00bc68d8d4703c216a40bf8d72809f16f4019c2291b2100a6046802700b205440278029006616a40d08d411aaa07842e8916f104a208c3cb912910a21de40988ce519fa325401c81a380d602120d0c1a31a8607740d041a383c2410c2d481a31af6481c41293090dda35f20d1c1e1034316a40bfc17f22dd00ce017852f0a5214b468a90e10ba200bc68981e705c23da464782d719bd00a6046802700b205440178033005219bc33b8d21091200aa014c02f1a26079c68a806f02de0ef42b88825216206840128029010a323a0d0c02f1a2a16848e74033804e023402c81510e321c540d08d410066068c0d3866f229e35320d3cd4103ba1c6438a914f172a353412585cd1d8a332492b8cac834707741a78349219a351433b8431195a068c24a80dd1991068e6a695570b9a495a019c5f5005e324c104803301c635120d0c05903c202340a8802702de17d40d085f103461c1c3d381291a15068e00787190d3d068634690430e0e1e9c0948cfc811b009c02c8151005e0d3c1a18349069a023434682bf0342068c1f481f70912122c0d3841b081e325468a824919960a6c866822b04962dba0d3c1f707d212240d0808d0b4a00bc68d8d5d1b26078420980350b9a326c8348797104a08ac2fd41a382a2016401381a1011a1a34017834d06860afc2d2816f0346346c0f082e7038e0ef42df81a71b21071e2fa8d730ba21f5c1ee81c70f2e209433985fa838f35cc1ff85f50fae00bc68d81f302f1068e046868d005e0d341a182bf0836100c20a81a31a2e0c4464b8d6f260e35dc0178d17034f069c114822c8347105420d808d0d1a00bc1a68343057e05bc1de85bf038e075411181a30056074c0d3822d8ce62c62111c06f091247f465041d59b4a12241d941c782de0ef42df806f0836071c8fe8c9e838f1054333816f077a16fc046868d005e0d341a182bf0446069c0d1802b03a62c620d0cd4708560aec207806323fa3502046c16f011a351c2158d4f081e0ef42e18d40811b071c0d0816f011a100c20a840f048e08b40ea82cd077a1f8c0fb42cd8b8616f46b041d59b1207546b24247881e1054201816f048e0ef412485c310663622124ccb907d1091e00787190e2e07dc6bd8d790b8644e2116c08d080600bc2e6822d03ee35ec68b84d703c2339c40d90e310a108b6046841502de0ef41118d890b860fa2111c34f0692122c8669544811b071c0d0816f005e) (ReplayFast.packedGroup 6 0xe541b5c36b130e099c48d436b84fe09ac48443638aa60de4353873286870f8c1f443418c5649fa183c7130af50af607d862e845303ec18a927c84431e2c40685c481231a3404841df8e9e4862064c31d0191068e15f88db057905e635b917082e71b4c236416f86b24ec43904165a8820e7205cce491e66047c77f40a38a6e1582048c0f52add00d629c81aa8037155c39e400d801a006a019c027267d007e2a9893c803711544c3827711d100561b18692801b0e2c00a800d0656006c00f80331165007e00a801b0146068c006832b0646007c019c16f02da34f40e28d26803f1c34389871502da22e446988d7119222f41af853705060e0c6428d27044208a43de94b480370e9c006c0a3034600541a187130e2a166c2c683a90c82003400f94370036234c46b88c9119a155c31484d50cee366a006c59b0b1a1c4c320802702de00340b986f90de6183c17c80b9012209bc45c88bd053a00cc0bf8034817305bc0b688df1166239418383411a25028e00a83270cb1007e0b7816d03be059468e401588f2005200dc16f02da11aa00ad09706d60d9c1a9800d003e05b400d80b9002a042c0bc83db014621b445c88d311664d7429f80fb0f26217c1d1872487b700540b7816d074607fa0bcc01f001a042c0b7816d04de05e44a14015801a005404183db074650da1edc1fd07b515ee1c5847986da425a11fc63f047d1156139827f11f90ed63c5906f07690f6e0b7800d002a05b444c9436834705840d142358a8211520d1c4790af624a411a894506b215040af83db10fa248c0d1837b08fa3c1a2bdc479046a003400f857b06aa0c4c0af83db021619b42a090710d1a19fc45689f1299225b233fc54120e21a3418983550cfe229c4b380fb05060a943d787c7063119fe1bf84c306260d5422d839d0f8e41bca22853b111e200c33dc027090d19b63a789e08b43009c875457b88f2130c2a082351316003400f815f0216221426e80fb1335134e99f8447004e200c0a5911888f3057c11a8479131609fc4f2447988f2221413f88a088f311e400f80150a7e493c3c4886109a615042d0874f27ee15ea2d0c97b1322261ca3089391211134e269845b04fe27aa269c015003e0f743a793f70a7e493c3c587c706be4ebc36a837d26e6241a23cc01f002a21f449489330a82134c08e892308f2252c3a7857ba68a030c246856e88f305b4361827308f2237a269c16f02e605b41c883dd129609cc46f84790d6e525c13c88b888f31564956941710c90f6e0b781730722046c36d830085630c943078706846b0a243a9823485131d4c28e42358b361634a0794d306ee190a0ebc6a720e106ae1ae93ae834b140428186b7021a4a720d1c309061a24a20bcc8df01f621c2067c6e72205028e45980a310d903260d490f480ab36f46db8dc901be396a001c0a7014a287a000c6590712084c1b3909720fe000c0008054817714dc540408f811e379c789812b1d91023e0478dd7024a3b6a047c121023e383a000c38906ce000400182350586084c9eb85bd01aa016612c81d704a50156836818d00820a22001c65921020e2483f821306ce422411b818b00060b8406794c680070d9c10982370712196483285c127ae425c127915300ce1762000c2130cb20d9c1c48001280e0d42000c6590712084c1b38001291641b2000c03f0cb20e24a0a821303e60d9c30a93d7000211e42df9183034500061c4865920fe0ac4840821306ce4f5c84b803f282a07cc1d482350296087c1498243035611cc9bc86530176460c1f994c7011e198c1278661219a070c30685a10e0e1bac272817909a601547ae8f5b1d46016406480010006473c2bd876280b31ddc3bd88411056016202ac1a51d4e01541ed80c882f319b40d28f531d6205e402a8cb50f2919b67ef8fdb1e9a05e43cc87970cfd06ae32c90810712052c109866d0b0a18ec8c18253035619ea34ec8c52ac2232c3778e1c835719b42da8389268e084c31d918304a606ac01f8085086e1964840941524564dca33fc843104a016233dc653037d079e33d867f03ce07946fc467f8cf63d240f48df28cf707648af466d8712196483f8367212e00fc1444659869a0d9c017949e8c3b096430e824688d7080423588b28347068c12946538022001c05d464787c64cda317c8270d41136e2a083c5216e14ac26d44578a7a0294157421b8c7a4e8a0a6c21b2ac900760a6815d17fe2584133827304f22dfc5948ac106ea084c11b81830c4203541ca8259003a1cc422b45ff8e925242215c6b527d63a3a0a6c14b029a057c60d815d17fe25842ff815702aa10ac133827304f22dfc5948ac10426430419c80ab0162094c3258c0f03a606ac29a811d2a7a03b48a68c228857052c0af8c1b02ba2ffc2558c0f067210aa2ffc15d17fe4dcc2fec26716fd176e2868560834306843a145d38996045428245d18032004c17345cb8dc61b740a845c58a1a4da22d2d47b0016448a2cec54f0d621c4c24384c5088e126c324859d0772133c399459f86f2154c08292d08b3b111c24d864907724f722cac3e30a05164e1bf83be803b084c1299095003a08da2b8c2130156033c95f44e1888e23ea24ac3570f3a0c6223fc6fb065211ea23ec78b20de4f4a23dc4dd26221362212c4250e0d11b6261917088b70dfc22cc3550a7e4eba22bc023048e)) (q (ReplayFast.packedGroup 6 0x3d408280ff026e1fce08682228927124c8eb81f68fd709fc4ec47e58eb602a23d2c31f0f491f8e0ae898c8f83322422f448382ba260a1dbc0050053120c0b0854100521fcc4c9428987620eb43f540298052120c0b087e28053058438887e5090600a44ba897d0ab20a243e089788513120c1db828913190ede3f2848312fa156409e871107620ebc1db47c1894e1f0241cc9e7256623fa41bc3ab075e029429e845e8fcb120c0b087e5132615043f9d3530ada42ec4c4826b12151f96241802902c225d441b8979094e0584241883712f21f8c24183ab075e14f441980a5131a117c3f987930fc91f0629e87c0906f00a40194835a84222a23e0c3ab07620ebc09e80a50f8120ce1d583af134120be350853f234d20b61af84da812341bc3c586a101221f4a415c6b507b1209e353847a90471b6c3cd448384fe120a1dbc3b70a7e1efa40ec4470a864dcc06a93750eca1984aaa84fb0fbf009c29844838fbe26ec1d883af103a27b4388851d0ea6279c0af88a3027a14fc1db84830f7e15644e544838a7e130c24192ef061a258a40ec74f2176099c48e481b87aa55d23efc02904fe26940af87de900b01e471b47eb8f02408a3efc8a3094e1f7a3f3c07913091f763a9940e805312ec014472986b214ec26d40298f6a1ca401487d584fe279a3dac5450ea615ba3bcc3ab075a0f8c22792971fb20f2c0e64757850a515a394c7290a8215bc3ab874f092a1f523abc02904e6125413f89bb11fe116c052894126b209e4357861f26be233a394c15f005209fc45144db87560ebc2568627253e4af224ac3c50ef21a349ce95810c3e20f488c448386fe0d6424a809102c900a625d802902c2057c4438483131a14fc1b289890eae25e426d83c50f261de442f85138d1a1c8c30f939c8053058401444db86ca14fc9ae8147013a03d426d4029932600a44c6898902be221c28987570ab225e4394897c8eaf0eac1d784ad0f691ca61f186470e82055406a864b0a0e242c1db86b7070a512a289c15f110e14fc09e870f07620ebc3ee87bf076e25e2014c757132608d43f189890e2612ec01487890f1e21843f787e70a2614f495589791216111c06a93c50e5216723f3c13d0e220eac1d883af0f7e15644be933f12f212b4052845e805312ec3f28979088e0f149e291190e4e1ca431e84df005216723f2c13d0e221f7452c94e10ab203d4495897d0d6a55ba3abc75704691f8e0af88868fbf0eac1d7943b0a7a32fa3eec3ab07620ebc29e80a50f7e1e243f5943b08be12b44c447c18f82117a3edd1e1291d136e26d89788faf1b4c8b847d593860d941d589ed095a0294480410f821e22423e8c3e311291f3e31393208f6b189c46847ad80ee0c5409d43ef83c6056a0a6c44706f216342cf854b0e2614c436f824f029a131c0a881e311ee52741f780228f534cfc22380d526e614c436f88f7098e093c2e594ad2939096e35386c92722096a3d2c285108d1e8e1c690ad29c1166629d85988f3b493ca4482dc8f3310bc2a683e30f311e6e217854d098614048b8879987da009c875844d089e00323c0c3af07621ea23bdc36521791de62a494130fa603d442e945321fd1dde034884e8ecf15143994255870e458c96381a906961adc4af8254871b14d42cc4177871a0db42a781768ecb12e432447638d6245f23a6c00517a11d0625c92288ddf12d496a429f8c2a4f8a0bec29f289205f233fc61702a116a62d481dd0bf5003600686ee81a300340684177801a05da1b5c00d06d5172e006867e801f0034007459d801a16721dcc00d077108ce0068232878300342e54311801a0f02060c00d01810b5e006831085ab00346cf42d1801a0b5a166c00d05a90aee00682d0856b003467f40f7801a03da127c00d049d0a6e00682cc8533003415d4249801a0ad2123c00d0535088e006829883ef003412441e3801a091a0f0c00d0445076600681f683ab00340f041d3801a07520e6c00d03a5071e00681c682a300340a84023801a008a02bc0572365072e0e681d91be107267a181cb1f32072472541cb83c6072c703473f8de60d0a398c5570e5f12d426a472b86de4752392c39508a91bbe16886ee8e1b130c8c495790a0510be26183eb085d1bbe2a681c720e117de8fd955280f717dc03d842081a30344065802301ee1cfa178c20700760802175c2f105d60d42320c06f0c811bae2e387648dc74cfc42c46df898a121a36ec30b29c91b6626192ee8d930de4a9f46b18016001c08e469f956e282c5798aed04430884345467f81ee4dca33bcedd023e38422bac38f06960a3402c4231805e08c21efc54b07bd0d161a28574848b0c241224659805e497a320c02f24d1075e2a581d68ba300e48e6459b801617420bfc03f02fd16362a786b084570d1c115457b803a29320cdc635276d059e0b3819a88f34f44a0f446d86aa1eb2111c31f044511ae2da947480e3034c038446586ee2afa115c34f04550dae1b6838d02ed0686261859482ef1d340d08176860f1d24a07425b89be468c00f4171871a1d4412d416d88ca1582006c00d12720dac183815d02da247c13589e482db05c40b68369046e0274a97861f26b221dc13588a086d724e41b544558e2652621f4c0d507850e5e1cb835087b714eca6e43a38a7a0aba0e2c8f3038a076c6ff43078e2600341bb9097060e) (ReplayFast.packedGroup 6 0x1abc087416f87c61cf439d864b0d6e1f6a056c0ad0166008a0b5c16b01fe05bc0bc89f30a2214344d48173139d05e61bc83070a1a06944e9416f82d603fc0bc850d0a2250842ab81a51332272c4be8225126a4e5c9de89b1013a05ba112c37f0aae0d5418983bf0c4a1f2c32687f112224dec0a689b0834b0de488987130a9a130c3cd842f21d64bc4366867e82f3155c0ae898d06fe14344e784c303764bbc4a3896906260a0c3cc81a482df0eac1d785350956117c56e856282d7057407f816b0a1a144429b8179135a274c4c984c303760d64977894d12de0c4c0b7868d0422270c26d89ec82f3057407f850d0a2205e407f85110a1a09fc4d28173139505e64ba817312f905ae0b580ff02ba14344be827f139505ae07f85110aae14dc38783b1075e05ac2b1880b101a205c3df906f0ede0cd419787210d1a153426184dd020e08942ab85370ac6202c43083af07621c3c3df833502f21cea112c92f02ba0efc4ba416b896a12840b584ab137505ae26184d281ff03fc16b816b044a0a8c0ae87110a6e0cdc2ab83b1075e490419a93650d6e0edc29b856110221fa426183ab075a10748b88974876f14dc1d883af0e22155c920832f0ac220348378721102e1dbc19a93650b0215f42bb87c10daa20fc34c43378a6e155c19b893502ba1f044be43378e22155c19b89b1277a027429943378a6e0eac1d883ad075e49042b088110fd210744cc83ab10750a8e07f82a3139e08940b582d713960de419b89b10b1a167c2a987130aae11d4405886125561ea4488433786f2155c1d583af0a6a0edc4e542a385ae05740b582250aae0b5c1ef898d054626fc29a87c1066e251c181830d0eae25a2151c37f054603d40838947077e0c4c3e287c910c21e14aa581370d6e04348c442a38aa20a8a1efc16b044a0b5c0eb8483295e0dfc2ab871107560ec41d7850907be14d42ae880b101a1efc3f6845d0c3e1b2426b8d5887bf159440b83df0ede0efc498450986fe03d42a987130956130c1ef893106260efc3e287c910c21e14aa581370d6e04348758509089e0fb40e3448382d6089416b94af12f214d41bc855707560ebc4c483b78952157440687ed29961172112c16b05ae03fc01489c7005208940dd893b0612208c4ae42a3a81600ca112c0290906089407a80290546154c1db893b0e26130c298835506fe00a43f3877913390a8e1bf822501ea00a44ef8359073a1f243c28137021a0a263cc9296844b00a424184c30a9a1c44014837f03ae41c40dd89df0d1a4bbc49d835912ba0e740b782830f8e146414487730f5e41bc19c82a30e3e089447c43df820e0f7a394c37b02d905ae16b80ff02d61da439487d502ba25f23fec9cf02e22632394c729139e1f56369879a8e531ca43ea87fd139611d4406906f0866099c47893ed12211ff6369910304ce09fc48e47d5805226dc43589c68e531ca401489d90e5212ac2b2880d20de099c48e93ed10711da616b815d132609fc4f6416b82d630cc3a489c3295e274a278c71309861a9ca7f911282d70de401483ab075e30cc3a489e313da14d425491130c3e11743f6816a85af03fc44a802911360b5c29a8537112252bc45442d78052226c16b85570e2203fc1d583b1075a0ebc9208561066a202c408929b26ca21843f4864b0d6e107444584f110f24aac45144f1912a1f4406a954285af22bc16b84258052058a16bc0ff02e22252144c0290a6e14ec4db40ff8fd6155416b810d022203fc44083910faa221ca1088a90e1e14dca558323115e0a2435b8f75084a0d7c43f42898aaa0ec41d684f105121da419a92c2884b221c19185370ac214dc38783ab07620eb41d7880b101a20443df906f0fd21c843468425083a222a212c3ab075a35c42128d588fab03fc014819c866f0ec41d78561066e202c198832f0f7d03fe3f582d702ba0444086855501fe1f544bc87fd131a1c3c29b83ab07620eb41d78561248220443f4841d12ea20ee1e28d588ffb25e41bc858d0b3e1c4c2a6898904d620f23eac10d022203fc3fe85370faa0444389810d1076167c13f857b072220d40ad483b84fe26ea41ac835090d1ff62aa83ab075a158440887e9083a1ff498a8959272e25523fec7c107560ec41d78931125e0f143fe8d5924811ff61d58d5a8fc70eac1d883af1ad635a492040ff8aaa14d4299809d277a1f8c3e08925072214d43e0809d277a153405380ff11c11f8e04e854d12a20e4405388eb01ff4ddc1ba815301fe088a3e0c35506260cde1d883af02da0cd419b92408a670eac1d7853509561f0216bc7eb05ae0eb41d8855509e61da440785610a6e1ff43f183ad076215542798769101e15942b0853710760de43898555075a0ec42798769101e158429a853310ce05744bc89930b3e16344c48791107b1ea4485483b8fc60dac25a89888ffb1fac1d683b10aaa13cc3b4880f0aca158429b82d70ffa17fc25a89e6906b131c0fb47fd8fd615541d683b109e61da4407856505ae219c3fe876f096a27b41bf9285077e15ec98a894085af0eb41d8855509e61da44078835110e028c45482d7115e4dc429a86a711220f64439827511450b5e2aa83ad076213cc3b4880f014622a42b0853505ae224241ac3ad076215542798769101e20d42b0436b8a960daa41ac53710691fae014889b005205743f58982820b))) (q (q (ReplayFast.packedGroup 6 0x217c391861f212a273411c804106a205d414092ed062a0c245738c1501a249da16dc15d14e50a1e1238ba104d631ca123c24729a2091c26d815d0afa0a1c0bc821306d20e2c16d8a791476155c1af80d526e642f41a2861f139a0d4216dd099101a148a143c4e10a6e0e2c5a88a1716aa12d48d085570a462d143bd880d0c3e1e2c837868b26ba1a843e98b15013a03d43468367064e1cd473982c1164a0f441a58287137a192c30e424789b613e40ae87510186128c36894ab222a14dc1c582db0a2614648d082470cae0c2c31e826b16d62dec5cb8283061218ec2bb92ec8c7b4e2c1358b028aef0aec1e781750b9114661358a2885b7128c35b875129561c3c1c58ba3182e29d41b28cbb14ea04f41c0857717ca1e2414183090f661ef416d820d15d2524c5a844f989b613e40ae85188b3b12d42558c628b030d7c34945198a3215f625084b5095612c453a8c63092a315228cc5370a3229e45f489b90a4514662ab8563101a1e2c2bb86970a3115de5f2868b14e91466514868b16d51386270855714f24e2c63c44f989f2128425a84ab0962318c62a815d092a29d227cc15d064e0d9c27c85190a462034299c78b20de4a4c9ae941d2641148e29b85630aca155c2888c7918ae46841d68c648a3314dc28c84e12716155c63c451996aa2c0c34b8b5089f314dc5148a79070a13e453a44db89b6534426d815d174a52ac60c84a30d6e31dc53b851317ce1a2c18482830f121ecc16d8aeb04ee524c5a945138ea20e2c65d44db98f631dc2898ba502ba31dc25a8c7b0aae136c53b85390ac620343c5868b02f22f9a289c4b5070a13e429c815d14ed092e12580e48a13144c39044e18e5e29d496a93e926ae271425084b10d1a187c631939d18a9136e53b8c770dde2d4a269d0991019120e142929288eb1d0c3658246884b20d42ce441d8d6a0dcc40981f70b39068e1b78181050a068a1dbc8db057d0ec632583af872a430a1d5c0ed07550d1607683c3068a0eae035811c873b4344a9e433190ae4dfa151c74f217508962a9863d07b2111c05b833909ae120210dc213043505e61938000828f131ca5640ff86ae5132014c0ff005205042124029844a00a407f9421028e0a8c0bc850d0a22274c4d684c30662270c10888db10050cc6a10839d028d05e607f9421028e0d9438780290a7204f41d883af073a0eac29187ab0f0205e43c9885d101a03d49ae87d30e46158c04e868d0c3e1284951833087570a8ca108147005203fc2aa851102e226c41d68998854700a407f853907620ebca1081470e1e04f4920822507560a8c1ce89c3267e009c1d6c4b709290eaea108147005203fc29c83b1075e1c3c09e92410aaa0d941d583ad073a05c44d889cb0a920edc2b2880d10221e2c83787e926ba1c8c20e809d0c3e48e44cc43b7896a00a21cec0ff005214e42558832866300a425a89ba828f0e6c112802913e6051c28687fc828f08944f98715005203fc0a38555139e279c25a8565101a1fb441b933f137d051e11289f3073603fc014853907620eb42b0880b0fea051c08684f30ff9051e07f80290a721584406878b07620ebc09e92410662051c40887e907560eb49a6841d137e26a41e287e319f60e9c0908d3e844b00a407f853907620ebc388813d0aae490428882250f26493c96f880d0b8a0edc1c1847501fe00a429c82250f260cb40a4809d028e03d41ce855707620ebc96f880d0ac61284388813d0f562174a1094e909061cd44a3944f1261120e07f80290a7208943c9832d02920e0c2ab83b1075e4b7c4068563027a1c443d5885d12d2513c4ac447593321b644aa43b7805203fc29c83b1075e1c4409e8557248214441ce92df101a158c3d5885d10ca1cf41db89a5284219a499089a8876f0edc1d883af005203fc96f88650aae1cf429c8711027a08943c9924f101a17141ce85630f56217423a86692642120ca1089ce890703fc014853907620ebc96f880d0aae158c250886502dd11d64e5894113760f7e3578210876f0ec41d7802901fe4b7c406838c873b00a42ab80ff0a720ec41d792df101a158c2508711027a4904432839d0b8a14444be897509864bbc4a8838302dd0e76014855701fe14e41d883af25be1c4409e9241044a1e4c3e3835706fe0e740978566854700a42aa855713a5089607f80290a7204f41d883af0e22155c29141738dae1b340a84029805205cc151417981fe04f41d883af105d05ce01480ff02e614fca1089de82e700a41d783b102f2278c38880ff027a05cc3df878901fe00a40028224854b0e0c3ce4173805205e44f18559138e03fc002893b249e1e343d880fb06ba130ca1092ef13be25741848283054a1a340b989b7267e08440134179805205e44ef89d92842260c183837704ea23e219bd3cf01ed0cd622393a6865f18e439942a3a36203fa0bcc029054626dc729817912290b5e1e783d1046620d411184e1277d0a8e07f8029054624549f689c511f10a8e014817982f2099c4c14179805205e2112d24f127503fe07f87ea82f31d440544173805224ec41689d882d707340ad410f896e4f12007c4c30c8e111c401800f223103fe0b580ff0a22143444588950986043c3eb88ae821f05ac2ab80ff0a1a2254261851111164bbc44083830fa245c494b86b7021a1cec43388690f6e1fc416e838d10fe) (ReplayFast.packedGroup 6 0x16242cb8707091207d441485d31365216e1d0815a8ba7015405a85d283ff00cc0ff45d3815e0e840b541ff87a61d541a4836910b6182c0ff81fb0ba60aa4436d27b0475174e42d81ff22361be42e983d290d3185c24d45d38742056c22484de8a0b06049ff9088899305548c441ff8ab60f4c1a4832b097e216c37c860b0c0e07fc3798cab06d205542e98505099207dc0a88183042e08dc8c1808e83ff01541d086532242056c86381ff0302060c247945490b7216c1e948678ae64554283485d8ca6479a42dc32b0716130c977885b02aa4a5c8c480690ae651ac42e820690b7056c08c885b040e080442ec1830109216e0e095450a010d261e9942106911fae19594588dd71bac6e680df1cbd1bae06d80d91b810e7e2618369073e1bc4a6686868dbb0ea411e8665853e18fa2e0c07703a338040e88e3889b3186c332434983761fac1a443a9847a170411b434990b60f4c1b484d907520d24261854d0f3614c436e844d02e513661e9832b098615343cd91a90de2136426e86eb27b1216e3f5885a836f14b40db835090b70f4c1b483a10a9a130c144879b23521bb49c684dd09b2509c0a581730b8e08ea42bc4c9036e509c0a84853896a12ac5cd468782e61a1ca134851896a12ac57048478836103c70f4843898647d2420ca5f189a54949ae45ed9896468462645e18bda178421f483f84fe099c13c8aa4907b099c516483b950a1e4451747e7a3121b5c3f3472584261c9241cc041229120de61c8bcd29c2297a419c3cb086d1fee1e5843c8d4b00f47ab45c983ee1f8a197c3770d4a0cba1e9c7fb2a1d063e1e9818f0b911f8e3f180af00450e5e38a8213072d20c60908fc88b5f40f481d8ef51fce16bc33e817c86033b54180482f896a12ac61a4757863e1d5a3fdc1bb0ff50c061428300905b18ec31a81508fc71f8c01140fd81fa07da270c32909c1208e017948a8fd702dc3f54813824e3eea401c1f70996499c28148018c0a18240a847ff87d61b5c28347fba6ee1e6c3fd828887df0e541f747fd9f923c740938e1a8ff70dd408a811902ae05540e6938d034e02ac9a747ef8d061c1a3f5d33f066a009a3f3c4c3057605cc1e790468fc7069c22542ad84260ab23edc18304750ab61ba82ac8faf540428147d186aa4922212c0ab08491f0614584548f7f018c4ad47b78d6e434a3d5c11d04451e661ce875503e51a660908f328c7b07cc2ced4210739148e25e83c5087107ce29181f30b3a0e721d5c3ab04a5167606a83950a8a1d4c31e90c10cc20c42212c0b100450aae1dd846083e707cc31e428191ee03da12ec3790e2610920f9c2ab0a46084c34c839d06ee1c4c3cc825d04fe31e41bf81f314ea14e40d58be5273e422460b809d061a0aba0f9cc7906fe084c1ce821b0b3a318c29a838d2a7a205c325876f077e2f9435493bb03024224194859b2a8e07ca12ec163187a1e6462084b50a460e7410d8c31071a202c3d98213072a11541408c310a6a1c4c12e4799a7da148a143c5390a6a29a212ec287178a09745fd857126ee172a3aec077062a04e212ec395070626f4184864b01aa4dcc3ae825c850f0e5410981e117f626f432580d526e6097403582868c6718e431981508d9b0c949fd459d844a167231ec6cd0c791a6634c8ac704fa30f23c0c5ab0d9516664ee90ad0b311b361398277187918f631e8b308a47148c3668b868a47099c2914779a8f2219a36fc61f28611b2e36591da85af1c5424384c70dbe0e6416b47738a6e158c3fd92b289f312c496a44e18302526c10243a384664efa1cec3a3073a13821d1c2db074609fc27c457d861a115a1d1c2db0afa0e8c10980d524ee1a6613f827915d10e8e34c82470afa0e8c2a184b9088e207406a9373266e52b407785310e2e093c31d83c723c91a66123857d0ee60e8a33fc5ab0d32210c33f477381aa4dd23b4c71721f11c7e38b86de8747091c2be82db02be4fb406a8395042609fc13c825318c631e453a8ae9035202941bf8c17061a0e8a365c8310d951b3613f8ba2805300a48c541678052059a365c0290ffd19fe01488008cd3085407b457d8afa0b6e1ce82da8aef048c827452f8c4e51b21cec161048d0d3e1ca815a85b730f412382db14ae15dc8d08c310a8612e440e80d526e64dd43b283e727162cc41a7809d016a02bc9ac80230c3e03bc8f291d3078e1c5c127434fa34230c425c90d7084e01521a6c56d1ff10b6e0af8247848e0b6c155cc3b04fe31ca04dc39102b60aac07b852f069e026a16dc34d05b60e7425a84ab0962318c62a84db09f309cc5a8439d869a09cc1a684f90afa03541ca85370cd209fc5a88c7904260e72334d3ed0c7b09fc5a8457d84fe099c5d1434d89f20b6c123857d0a6e30f425a834d16621cbc21986290a364b6c42d8e530fde4aec618434d987a12d49f692db069a2f141af8693217a30c430f854d09b602dc19c84470c3b12040139168869b4fb462092db0ae212d49b980d5072a0d349cc8c30869b14dc2b1880d20de084c1ba86270d261c74196868d09c6192c12e806b050e0b441a6802f058915f61238577970e148e1358c3c8a330e0416e44f9848e138661f827f18ed0aae07b82ab089e026a26dc0b706690b6e1238162850f5054840811c848f091c63a828718e60b6c1c5853f06ca4e2c0028b4f17c60da4109924f0f26)) (q (ReplayFast.packedGroup 6 0x215e4ee882890a751dc144425586420952425c42f057520e63b98b350b022c3a414d24f26fa2c6a411d421150900562bd801514210c6e54185811485000618d800090070eec21e45478aae151c39b47ff8c5a320a3b4d35d26fa2d82144c2890ed2174c3ff8171173d1ffe144876910a6019c58085d30aae4b540ae8a268ed31da42e9815d0fdf5084a8d41ef896a07bc21947698fde019c14485d302e21ffc6378b4d14e24e2c3b447ff80ce1d2c12f8b488fdf05742e947e1a49e2c4a3b4d42118e11bc65b4924f144d0a2625582890de21da4053865f04ee2eba32fc5350cbd1da637880670512174c5838b09234228340b88b0b0aae16040dd8afa8de30a242e986f104be1cfe0b8806716be2d848d0815d143d1bc603385350d2e097c5ae859902ba286a375ca0d0b322c22373c7cf0b022882362c5810af501fe1b2807e8b2b1b145b84289a842174a006c54d0512533c1718119089e0032297c53b0a5d01ee259807a8b2314a42ca458f84ce163a1dcc59107710ae615c882285b71c6c16d44318ea610c236ec0670c79109e213910a8db701748f445e7842649da064c38f019111f61b2847c82cb0d5c0b24071a86601c42f383428d9b14dc1ac816c8d0f0d641ab8a6e8d0b1abc95446839416287c3668a508ccb30049598b1e8cbf1dcc959862d0a364a0232ad509186e313452e8b370aae195218cc30d0631191e5ff86971805182636a857a8c0b2cd434b8b388ba7019c2ca80670a5117065af862716c116b6637843318e116562c78b8b04ee2bfa2c7c26b04be2cd2296cc3504ee2cba294c27f04ce09cc58342d185a2007a1dcd161077113669f7814889931bd42834207840249cc103400d885e0032128d4430dce0942173c181268e1324100806105ce02ac28244c9807202249c742e38e320b8a038c3e3286601c47a784d888d707a40e78f9a87a71854a2d439f870e1da21a4d1052a6d066e10983690335094612882fc852f04bc6eb41b383660f0a124c6b70c96270211bc3850e7507b657a8a0713ba2b820dccead01b6383a0cfc4c325fa067c04241b798e253845fa419f80be018c94b40a18696085c17d86e102a101c61f1884a80cf0f4c1b4806700e2084ca7e80a0833742a441c823880e301c4a1083d280e3019c1e9836900e251420c7ce3701be3a0a038c19f00ce0f4c1b48297065606e41938171071601c41f184c3252e45c408a81550d0e0e7c8b094a080e3019c1e9838b0656156c25f808b00e206dc246848b02aa066ca6d87ff221a141c41681510b921bc437b818e836f056c08a85c9016a1baa0cfc19f098610bc2438717105a27320cfc3d306560c9c0338369052e0e2c0cf83e303da1bdc0db41ed886e10fc01e93c6833f019c1e98369052e0cac0dc8327069205c4655808b049232bc0f694f10b7601540cf861083db0f4c195806706d20a5c0dc8cab011605c41a485c10491070625a8c6c836f1824302885722e106b63428e1b035a3f220cfc1550ffd0266a3b94d881074c84391807f86be28fa033c06701aa0f4c033838902b60f0c8908369042605e40db85f722a617ac1a4875501320f8c323865b22e2536c36e8151287a05fc0c2852903da4b72033c3d30eaa026403f806706d20f8c06994db038247a492e8083046e08ec01e8039042e200421b84b7033e21b20e0c3e3038212dc21f81550de64dba0e0c3e30eaa0da40aa850326de149429686f3100610f402481c085231f4c38e8a710c4e2a0a03fc06700fe0f4c1b480990c8e1d541c5815b02324f1c3f08e6d24ba00f4436823b033f16f426f407f813201fc250806707a60da41a4912103720f8c323875502e20e2c1d3815b022a01c414884c90de645c4a80864b033e09f41318b9b145a2ec42cc8bae833f546c235819e899306e4323951b07c6156c424843d033e43b422792b90c9611ae1358aa7137a2a72148c3e329b6191c0f6843d0df21bcc3048605100245c442b829f251507b60e0914b0b7e19920e0c043079a21b203fc3e30e7e10fa033c0990382055403386db26dd019e1e9806700fe0554307832b10ce08040c2818106d216543ff83a110ad019e19581550c1e081c03388670db613220e0c09907a61d541a483692242070403f8081052207b486388670b0a163ca5287e301ce23d2148c3d301320704040807f2242183c1958201005e06040c283690716056c08a8687034e476438341ff8b0a48020e0c60f0656081c1f184c3252e07048b8409987a602640ff802701aa084c1b483c310b60baca6a4099806607fc045809907a61d541a481710ab612fc655846b02aa092414881b9248a47c2148c849195e1bcc2dd8f9d0a0d0926148824888d70e9c1e9409980660262148c511100909265008ad115b6166456c419f940e2b8457b859915e902660ff855b07a612fc045885b074e026437c819f035e11ac2d68248833f01540bf842f25f6137a04cc55b06920f4c25f81ff011605c43aa80550ca6216c1d083a7004e0da4148850106a2067c38394d709fe05ac04c8498833f06bc356934b033e0922280c34b042a197a148d121022a05fc217829106a250f43f74291842e069c02182bb09bd07fe1e981ff01aa0a421d4c38904260da485483a90c0218fa148c3c3042649dc8a9832b071205e4013875506d2216c1a881b7287a045414886830a02) (q (ReplayFast.packedGroup 6 0x202c43092852a1e092c2c8828904ee2ffa144c00d03e612ac1c6826f014e20343f6880b0fea143429a828901aa4dcc08683630c3e118c28f84f50d6e0902144c2771595092e1bc8553071a202c4309285101e1e143fa84ab0e2614d42868b1f161e18141c88aff01aa4dcc086875d15160904115c6b70d9e50f427a84c12226169c978822a847f12ac41c8c4904ee2cda0d3c1b7001a000c0f9809f071a202c4309285101a41bc98a866481db2c3c28b8bca813f14d4006800303e64b6c0db837509560e344058861250a027c0768bff0c8e2dd4109839501aa4f5c860864b049e138c19686931802154c19740ed86ea0c7c1429481284a0e44a1381d321ea3dd40358113084a069c9cf8455005e08fa04fc00d000607cc29a81b7071a202c4309285101a41bc25581ed17fe2ed4323946516ea3004109839501aa4dcc2b884550d6203b404f802283db06dc079d3770a9a026c0aa80d3019a07dc0e380f2836f000ca8741458d521e92028c391063e0a14a12836f284e074c7ba810d00ee04d407a8684800701440ae8002817b044423e4003801a02f40018145150609dc50f41458b3a1714406878b28421da205ec4ab0a6a003436e85550a1a157c406880f0f1641bc3c281ed036e0c9c0a28a5102220e2c23e8a0b017a060454282910d1a141416186530d3600fc3d5414582f227741259421064e2be43578144849709f41318bb0836f20343c5838b036d07b629a86dd0a1a12ac2aa855f101a41bc3c5821f05920e1c19181b7050a07b41258a0b0d0649d4542868d0521092e1258a5883db0c8c14285350dba143425585550abe20343c581ed04fa2a0a125c0f50e6907b652c89dd01ea09f44318c82836f00342ad81ed0d3e02f40db831b150907b60f68a831486160441141eda9c209f45f941b793ba06da028c15d00a1066e36187f880ff033407b4051a84212ac14485350aae14342b0880b10c24a14406906f00fe02fc0cd8051049607b414e877314361c3419192bd0b021c741a98a0f0d1a4dcc3108285066d0a762218a1c849714d43a5825f143507b62ab86eb0a2e28ba0cdc5350aae14342b0880b10c24a14406878b10ae29642cc92d501ea1cd4595408381aa0d149b9407fa84212ac14485570a1a14d42ae880b10c24a1403f819b0106293c0bc84fc8107155c29a855d10162184942880d0b3215ec3138082833714d40cd859918421a5c5c0419b8af61a5c511407f8aae0a2428685350aba202c430880d06d2003403f821300020e7c19181ed011e187c0418a41075e03549b9824f07520f0c0bf85bd053a0baa041d06f0aae14d40418722811f0004109836907162734854819b04720d44329869b22a6179c020925d068a042ca15808e83db1e2c2ab934d01070cb41d8873c80ff0a242ab850d0a6a1574405886109fe020c03f883b1501020e191836907160a14a12942703a618fc90b8117022627349cf85012782069a03fc5570a1a14d42ae880d20de01fc3738a2c80ff0c8c2ab850d0aba20443bf880d20de1e2c405886106d20e2c1c2874b2a721cf403f80830d6e1c8430f868d04c607b415883c114c6027403c824a89ff155c29a855d101a1e2c52c85990f4603d439a85950e962fc227ec5990f462efa1e0c23d04760d2c10a818301ee0bea144c00d0b3905ce58392b3175d05160c08505028a0b0a0b7c31f0d5250949e781d301ee3dd2028ca4f0ee6284200ac273164500361e081a5002a0f040b7885300ce161c2a681bb04b21e6c21782e3001a01440b982bb005e4eac0134259862609620b7c3c1034a05bc00a8067165e0a2461b8c350e5e4b242ab8c38889b09cc5a443c182de543a1b6d24f178509661868bb882df05c41448067002a05bc6378b4d02ba29c49c58c7106da1d54a7e826f15c905be144801502de05742ab8067071202fc1e080d528ee113439792d504b111f603b830f027111362ab87ef0ac620343c580670ab628540678b23137a192c95c852708fa2d2c1e6c75510290f062508cab01aa18841f1943302d6536c419865b100105be144801502ba019c5a485570fde29b416892d50f121284655886128ee05bc1c18c0e85a34b3c5a44259a84229ba067c7e11429032e27f8700802b0a242ad801526e6033c881866301aa1d1c95c8115023213fc27e84bf089a113c01183c1019617dc96540cb879a0204306843c802b12ac00a80cb04e6019c13f8b5e819700541398853002a14d42ab8563102e1dbc2c9880d0f1654f43258067051250ec230851b04f209fc54a93e116320ca4354825922b6032c168451b84fe007436a8b5c88c309fc50d4015895600540d2956900290d06a108162802b019c2ad8587002a0d04053865f02ba1d6c624862b1b5200321a0c01500ce057459c8b370aae06ec41c40158a6a0054053865f08864b549be851b0aae1e3c1a08c82888709dc540401580ce005432a8a130b322ce200ac0670a6a0a2439f838d101a1e2c3f686b310b6005450e8829014a296423080f507764b8a00ac38d101a41bc3f6855700ce14d42ad85990e4600541af89bd141e192c06a92b90886149c22e83bb1085216e1c6880d0f16019c29a855b0e1a2874595882914b226f407a864b01aa1abcaa792b88e1b16643138a1a8d670e3440588610aae046c19182550e1a46e212cc39504b21acc1a594bb02d5) (ReplayFast.packedGroup 6 0x2b8a02cd06f0f16023c3c88433055a29540768b85165e0a14840836f005e0162047cc3514da1a1c22d82432a1a2f745a4868d013d00060068003073a05cc4058861250a2034837878b000229246088c0f26ba201c9908791013a2c8c30f90a916f10006001800d073a05cc406878b101621840478a6f18da493c0b3879117be00045ce408f800605cc406906f101621842ab82bd0f2210cc191808f06ce031c50a81e1144d023e8378003057a10cc3c5800d019e0da425a86f1011e426430f8a3906be42f215ec78b14da0b44927836917822f72156c37f29ba19ac94d419ba50a04440cd42ab86e20e441429217013e4aa49e782bf01ee0ae410c826704e62c0214ec6af013d090e9b8802d101a1e2c1b04167a59e2d2a082c2b90432008a076c36d14a9031e18f8482813f0dbc1c8831f050a4aa49e782bf284e509415c81d3013d02c618482bc80eb1abc38540038a6a003403a839b01da0034001807502ce02c40a085350ab617fc2c381050aaa14340b9880b0f661fd414e824326e6440c33190bb2766043435b86f3018e0a6427b84a904f640c425f83f31ec60aac1398b2a85570c3416f429d80ea02c4294429984e62d72076c7cb0fe205cc0f940b180ea14d400680b10f961fc40b9810481630034001807502ce17fc1cd81f30aaa02c4133827f01d902c60a080f3018d02ae05880ab01ee0fba0b9c5550bb5007e23c801e82cf2ac403a4105873607ca076d3ed175d0146357872b063e01449ff40c58d5e1b1a03ac0030a6a00342ad84ab00ea03140f985550a1a157c405880d101e1ecc3fa906f0f0a04142ff859104860354331937322064ecc08686b708f2199427b80bd07ae127425f83f31ec60b7c18493bd01d90416a8780c580ea000c006836b0ea2057405f84ab0a6a0e742aa850d0abe20343c5906f29a203140828167014a3a320b3c26b1419041625592d52566110a062c17304be286c4ee8b5c80eb000c2ad80c500ea03e62ff8162812703cc0b14075818a000c9f68093000603142ad86dd0aaa143429a84ab0abe202c3fa8811101e1e14156800d2a1e01d49f6876b101a41bc3f68399020a192c32e8657053a007405e8acb01f20ca423a86ad053103e60b380f8853b12ac29a862704d619e438e85f50d1a09f414e8a9e82cf0dd49f688210732007408880bd1596060419481670d62511c0fb947b09c208140a5860f097e4f7a0b3d42b1e1a0b3c789410587324efc06194a90d6e1bcc376859b01f2189c08281f704460434a3d94ad09ea127428f84bf10061172082c103290d03e600e811109ea130499d407586ea4fb429a86dd0a1a12ac2aa855f101e1e14406906f10161ecc40b83990e2a0b0c35b93bf0a9a4ddc2499345021a01d4049cb8d04d6312203ac54d055609ac00e8bc907020c2414186bd06be0b6409c8137020a1c84391807501f2054c34886230126059a161c5350a1a12ac2aa855f10161ecc1618b8d18020a245e542c38a6a143425585550abe2034837880b0f660b0c155c2ab17150b0e161826b17910b0e2aa858105120072156c0f32a1d0aaea328b64853b0ca4173428982221462062c00306d6000c9f6815d000614d436e850d095615542af880f0f0a20443bf880d20de1fb43c5880b0fea0e64a4987512956128c23a86b70616031465d8289145a1b9c51742898a6a143425585550abe203c3c2880b0f660a741448a4e853b044405e838105ba27ea144c6c5146503160528a5913ba538406284f50a3e118c22f861f077655440f6cab5017a2efa0ecc6b709e9062e1eb84f680b341bc3c586e480a3060438a836f273e08541c98285284e06340c581d901ee4efc18093448007000c028805904fe06de1398b5e80b3000c006839b03e612ac9b388170ede09e42aa81b7028201440f6824b0512031c1ba8213072a4f5c13f8af719060ab40c0871320da505431c81e300b10a262559367102e1dbc13f8bf30fa20072125c27f04ce2ec211fc50d02d9083e15681e30bcd05be142839108aa08541b7942702dd0146001839b0a6a003425581f316821b0c0db820f00a24c540db420f84fe00720d3c6a904965532063c3590d26182204fc669242d0146001839b0a6a0034255838d03e62d0413988170d6e1b0c3b7859300a22c64586869704f62bec54480d504810146001838d102e1dbc2c98535095654f4325800d073607cc5a086c300a22ef434b83af16c5014629a84ab2a7a192c1c688170ede164c04f8b410d8620343c5943b01e628fc13d8050813f0e3440b876f0b2620343c5943b0a6a1d2c0798a3e80a328cc510907d13f5000e006800303e64b6c04f8c4b018e069c0db820f0a6a07cc28692db0956157c40787850d52014460180bd159e0ca421541a7800600340f992db013e031c62585350a1a12ac2af880f0f0a20343f6878b106e069c079820f84ee2ce20d3c379179a300c0888309026e444c35380f50c3e007c26f809d0555031e62585350a1a12ac2af880f0f0a2034837878b189a210428b94650c4e2ce45e6871d0d1a014460180bd159e0604194938880a30a1418f805124ea2b3a049c09d088a083c0638092813f003400181f3013e08fc0d3838d1016218494281b705122ffc13b8b1e85131aa436483730e26092e9cf831f0c32433c9ff41a7834e08fe04f800d000607cc96d823f071a))))) (q (q (q (ReplayFast.packedGroup 6 0x1584406878b25ae27742ab85390ac22034837929b0e2204f41b2802d0e4205a43c042c380a20b3c16c82cf05a20b0c97a879926d220343c592d90d6a0f64a108b38858714e416782d1073a4da4406878b20de203c3c282c304d6312c5af8c8306ca4d7435087210e46027407a868d0c3e243c9c18c23017a2bda168c2d125ea14343cc42d985b20e1429c82df0d6a4bd41ec87990a1a4a6c326942116690b7e1c285570e2214e409e839d05a24a6ca9c85610c9e194432686b90d86203483782df06ca00b439081690cfd0b7e5ae829d18410b662ab82d90e26121c263841d09424b5216cc55725ae0b46286839c859f4cfc013800f896e003c0d042c38aaa143496b42bd80062f7a156c113227d0aae3c8857b250a29d210ac2150895040635784c702022132148c2d71ce50a1e9cc80148337287c9428a1081f30ce43c2907a80a309fc07c801500a209642a78391063e0a141b986a92a9a4f3c15f86370c62074c17d90f50cb21c1a028c051033503e6028828717e22ef41cd855b002a0a4407c8bf285230084a5781f2850f066c1cd801504f720ac2c8423f8a9e13c20cdc267175d00ce1ef803280a308fc38d855b04ce2dbc3ab819b048e01442aa850d160e4b5c98a8a2c8337005422985370e36156c3ab824702e61434406878b20de066ca86868d0b56027c13d837f16164e5498a8a3084f714dcaa4827326ca4a6c46c86bf0d72184c365423f847e17f213ac10d2a6d08fe1cd823f0dba164211fc55506f60d6429b830d047d09a60dd824684b3099c5b742318462090e1218847019d090e2048415082e388a120ce392a2a100c7154231aabe38da115c04707a90816358864481fb152c07e41c1a8c60d0a0a3c1471e9d05ae227816a835706341db94b2834f1ddc24d417d871e06a419281d3213905be1b2842882db0604844850511b602220b3d3c30f11040e24291d081fb0ddc3998e8f248d03b61bb86390b6e1cca067cfe7205a104471c40c584260e3c3e040a381aa15d200ac00100b20054a5e80ce802b000c0588015003b069c61b40158ab600341238003003a016405880150a6e05cc406881720de1dbc36a80ed0006000400e80590ab60034123850d0162033c00a853702e6203c3c288170ede1b5405e8ac506520dc40c0882f01464d149e886b1288e008ca3d806b040a183c25f88051849028e56280c5020603f200ac50d0aaa30445fc85370146203483794dd2a1a09e430f868d15760ca43ec8014819f543c058c0010a26016600080b10bfe0034058863d0a1a155400e80010006033c02c8bb917be2f0c29b835902dd016631e805902220c240b387d10f961fc40b641678c7a14342aa8c372a120d7c0b9854d1016203440787f520de1e143909537026e1a3461280f509be13741e484c1098a13d435b83a2819f0574058c01d0002000c00680cf02ce07cc05886b70e924d8a0b3c167019f000c00e8001001a156c12381632a3605cc406878b101e1e1428685550ea205f45dc8a39022211f496b8aaf2926033a0bed51b02e6203c3c2850d04422924088830908fa280c1958fc8816314342aa80b1177228e45e1853906ae05be12c8728816308845248a5502221f449758808815716c40be401d81624c5405880010bfe00740588001000600341ce816d101a205c837876f02de02ac0cd81a784fe31b20cdc53729b902ae0cd861f015609fc22640ab86ea0e5c84a828b0155066e0cd8bdd04d22da20cdc3bf06fa09fc5cd416f82da20348378c3701e603b20b6c50d02e6159429b81c082cf0dac00040ed986a10cc59740b1aa1e0076a5580018002000c00e808f987209fc637401da8420034001800118ca0074609815d18e214dc0b9880d20de16b45a6880f0f0a1e2c088850d14e20a44350935d264202c434680f5013a187c5f09383017a2b9200ed421001a000c0008c6518e214dc0b9880d0f1641bc0ae8a7105221a84927868d01ea243c5f04001803a0004001800d03e6008402ccc0f04fe2fe2010c50d0aae0e0c361819b0a2a4d92000c0010e2601642a98379004205bc0d34021800200740018059011e03b413f8bdd0b261f143e588610fe2552c9b386a70d6e32ac07982b100422142076c50d0aae000c61a8bc302ce1454417826b0aca2e14405880f0fea1e149b992af01d9059e0018c3502e6202c4308791170a203c3c287f517860e4428683790aa61c4c2ab80d526e603cc076810d045503b606a9373048204343ae8ac4811f007400681f280b3023c00e80010e260e4402c800301da14e452a827f14d903b60b9880d102e1e2c3b780ed0b2609fc5ee408f803a00043898003001a30c41438a6906fe06ac5ec839100b30dcc142939f063e3a3c35a8619057e08c4867401da842000600180010a6e31b400e827f2a110076000815d2a350006001800d073a14340b9880b101a2184837928500020164047801d18220ab45fc408f800605cc40b876f101a41bc40588610a1a023c3c88167186e2e7434a827b0b261adc57180c917bd059e00181730a1a203483788170ede023c21982ad01e62cba047c557186a31b41bf83590d2a05b4a8685930d6e0c0c34682ab17b901660ae8001801a000c1ce817310162184942880d20de1e2c2868001011e01645fc82ad181d023e5378c6d186e493c2b3827504f62f7c07a8b4b018a) (ReplayFast.packedGroup 6 0x2ac0ae80b70006155c00d880b101a21843c587910d16227c53a9421150214dc12f82508157156c0b1807f000202ec16781f30a1a159425080ab096a05cc29b80b7003609140a0857b18920a2607981d4817701fc00080b70036202c40b88610ede164c16781f3017603cc2c74287a8422992128c35f070a202c406886120de1cf439d87210e46194432786b90d221b2a05bc2510e3601fc000834300fe02dc00d822105a102de0ae8251003601fc000855106be14dc38d8447059e0e742aa850d02e60c1c4068c4b20de1cbc3918b390c3e0ce405b84db0c390946128815d00fe000400d8287150a08841678c7a850f5084128c55b02c601fc1288265989a09fc641425180fe0004112858e8467006c03f8221146105de06d801480ff01fc0bb41d584fe0a62058c5370aaa0d5400a83130a1a05cc19c80b70d9a203407a83330f5e41bc150872302ea4fd203fc0b1002a394c2c882d71ca61c7c03f84470a9a0e6405b80f326ee120441085c9044618ec31a882d00da0754119828682ef543c058d4d1016102f6890811b0eea0e9c12840b1816205dc00a40b181620d0c00d83450a6e0574286822102e6202c40787b30f0a1d44a0c84a30d6e0d1c0f78265141a288ca4980bc84cb05743a8941909461adc1a382891422524c13289fc868f28b4144857a868b02c41a1815d003614341108a2f05261d44a0c84a30aca293c35b880b05060c241c081110ee10d0e167839c865f14341a4832e866f39748f3432f8aaa12c4285855e865b1524171842f09861f9c15d847a864f1e343c287ac863728c41228a22860f0c4c1be86cc851f1a0414742478d86091a0bec58902f901fe2a4807e84bb006c5b64215815e0852050c347014102ae2cf825c806300c405541698942158c406878b20de05a40b740338aaa00ca0eecbd30e5e2f520edc1dd03b638e2180c62918e10bae00f827f16310b9e91b83b91e9d0b1651b92d916210a6e1e7829a85872cbc3138b368583287c541872f15090afe795903509d64042019c50b0065021e25a8086852712d45404291987e10cc61e42478ef24a1203fc4c700fd075e34682b082f341bc3c592d9149e10cc2bd41458b822d32083c8010e0d04168f085eb092d036e167863c80b3036c74b401f802a0a4c00d801f02f20162080c373060d007e00a801f059e0e74149801b26e6035472985490d5e0e542ad810106e205740839315272e50443ad8247004e1ea48ae82c50b0a0f3c0c485bb22fa417caaa89b505220b0a080c447059e4dcc06a85490d5e0e540b18367064e040408294ad023a091c99b849f1cba0b0415f80270ec21aea082c367072a0a143af890f057e4f3c082401f8526006c2ad942126e650140b1814d03ae051400f42d988024052161cab900422b6a155c27315290a462358e08850f1a8c2f941879e5213bc8044089830e4f34044424786960eaa0f6c2190895031e6678de880ff1c54909407b896a3082028c60f0411000e2298002806714dc21984af251d006e00d803300a2000c5b44051803600cc5b784b500a20e2c03f8b730aae031c5b8853709aa158c57d880d10220da40ae86dd0f161fa4510850d00421decab686a126ba2d8c30f868d01ea027419193911ce62d9c1dd807900f6108454d86670a8e1adc1e040c7803600cc5b7807f16e6155c25a805102ba1d54510935125aa2bea03fc01b00662dbc028817716e2057451081ed27162bea019c05100360a44000815d00fe0c9c1b3803300ce1b742868287101a031c2998bb300420a745c040c79462008414e8a228067156c063850d0066091a134ca31145a28343988a2e818f156c1348539055620343c592d916162c2406382cf15fa008412342ab8aca158425a8557176109a61348a2e8523144c02842878aca12d451685c5174509a651681ef1419014600d805116ca09a40018b8484d309a44358b8b0ab6058c0f985550bfe2e34397939915fd09a65c780011716155c25a85d303e61434010856516ea203418f8269144a4b5c57f882b28522e32134c5d303e6008498a8b74817b02f44fc40598ab64e6a027c00317b9006e134801b009e016400a81ed050d043e223810e83db1b7446082ab101e1e14406906f0f161434a4994ab222a128c368882d03da143416186a126ba1f4c07a809d0d1a0a42161c9fb017a28ca155c1730b8a14dc520428784d2006c027950f00b3016405b80670c7a143438a937709b620d49e48dbe84f72904507872f147d06ee0ae8bcc809f006c02881bb04d20574027875526a20002027c6dd0a1a09ac5f98a3f009e2fc2134c01b04d6097c58c419584020bc40ca41bb979a06ec36e850d17921e4425a95668377097c5874169a6ba4c8404e86de8037006c289855b02c60a1c2c840bb8f224a145ff404f870a14e49b2929b0d721afc327816880370b0c028804f0036005403fc54f0799013e00a827b0037006c05d950f002a156c134850d282200840278537262a3002027c3850e9654e494d857b0d6e192c1c8831f009e485c03f82e68177005400d8a5f0376312c62692db0e5e4e6459c401b82ba0b7c16c839d0a1a0e142ab8015071602ec40588610e76006c15586b70c96013c2c5815505cf111c24d949d096e551216fc2cf00290b660ae82d184d62a0a05dc565096a02ec2b042c3858600020b4c5570a72)) (q (ReplayFast.packedGroup 6 0x31ca150c00118890a660008c2885270004621429180022c5a144c00117b50a1e0008be2850300045e3427b80022faa13ac00117d909c60008bee84d30004593425b80022d6212bc001168d09460008b32849300045ab424380022a8a11fc001152508ce0008ac884630004578422580022862110c00114fd086e0008a608423000453541ef800228f20f1c001140907760008ade83b3000457741bb80022e620dcc001145506d60008ba8836700045c4419b8002319a0bcc00114f505de0008c1a82e7000462d41698002311a0a9c00118fd05360008c6a826f0004640410780022eb207cc00116b5036e0008c58819f000462e40bb8002313a05bc00117a102c60008b92815b000459e4087806641c2041c44f22d101fe2da90f280f71c5c38c8150801b15140064067867a4992027c06307e100d6371848e80670b8c425402d8462090c01680cf081a3fc2016c4192a69008600093da803f06e406e80e31b8d006e00093fc801b1d4c188400580020012001c6290c4e2cba000c01f001a00cc38d80670aae0004001801b009e2c6427c802d03b9006e0018067000200cc2cc85570a6e003400d84b52716158c3bd8b13101a204430f878b20de1fa4350935d0fa603d404e868d1ce60eec1e282c50a2201e4339842080070004019803500f50006033855700f600cc29b871b001a006c001807f147e09ec25a86dd0002143401080831465019e03d8033001a006c03f8a4317e64e2c58e80358dba143405b4033801a000c043807b006a155c0588bf1057a1bbc58d86dd00ce0084019403580f6003403f8034810f003400d8a412842006c0068a3504fe28fa041c0db0bb2192c13e85470f6e27ea019c0d501060f0c39280db177d00b62a48539078a05a424a400d810e003200ad23d020d00360068557015a02c400a82df073900560588015001a00cc29b835f0aae1584406880b10c200b403d801b00fe4a1405d8179033502ee272861f00060e241098369139a020c1a8403380f6006c52780210dba0e7450e835b00660a4c2b2403380360c24141838300fe00042ab880b101a203c43087af0f0a1cec01986b7050e09d48c4400d8162005400d80bb04420e74196800c8177006c03f8a51150a0c241af80bb0dba287c0f78a82817714dc03f8001003605cc088880d101e0cbc837878514ce1c849da8136802b02c400a8221017502de00186dd06d2134c9b44015816202ec03d80f906be02c405b802d002a14dc2ab8561101a41bc03f80010a921c84346880b0fea21840a6801b02a609bc13e8a1a82a7006c4fb81ef140d05362ab80030036434c12a86b7021a13d4260847a802b187c00180b3002903e6058807b016e006c1498565101e1e1440588610036000c06a9373021a1d7450481a921a6092412b40f387d2036e1098369073e06d441680b2816f006c03f8a8506be02dc05dc6d9073902de00d807f150a14dc00080030aaa05cc406906f0e46187c16080b3939a02ba058d42100f502be1c7821306d242a41a880b5015e0a2c0f181b3004502b629c89b90ac101eea87801b80f602b400d827305d502b603d80ad0036007c36e802101e609fc5de40ad8036007c03f8bf304fe01ee03f800101b6057403d80210aae006c00f807f0002000c5e48bb501e62c3c397814d179501ee00d801f00fe06ea01ad42117e9006e03f8001059e006c189863d0aaa1434056837f0b26091436687cb0fe24d9c01a828900f502b600d807f006a02b464180b1036d02b613f801a815709fc57b40878a1a05da00dc15d003500ce47a93f10421006e043871b00fe000400d850d0685006e03f80870e360d7c00d85370aae00040018561005a203430f906f015a00cc16780aa8067006c2ab8087000601fc000835f005a187c29b8561015a202c3fa8245088e043c01380d526e623dc243871f021a130427983d7093e093c1e794310166172c5fb8bff00662c7a056c37504264e82055c2911661021e00d807f0002021c01a8c010042036a043c07f0002036c00d855700fe0004001850d006a312425a85651016203c3fa8785071e154422380d526e623dc086811702261d740e380ad159a054c86d81a9064a0cfc26081d905f100d603f8001029a000a00dc15d003601fc0008c4b006a300c18480ab0a6e01fc00085550a1a05cc0888087101e03e459c403580fe006c000803501570b3c16d403580fe312c29b85550a1a021c0798b388037057403f80011896313425a83790036300c1848035047e18f201ac07f1806000428681110aca203c3c2813701ea096a00dc37900fe312c000800304362ce42cf858d222618c413881d3159e0c940688281258d000e001807f0156155c00080b7059e006c36e8ba314521bbc581401b8156155c03f8001016e00d41c580030036088418d8a2d096a02ec1348a2f06be42f430f810f004e121c263827d13f21df411181170b9102eea108035816e01fc00080ab0006006c1678035044228b413f8a24806b2e1c514837f006902de055801b02ba0b7c0f98245016e16440ae82df03e6000c00d80f316ea02c45c040b780fe00040ae82250b2102ae001807f176202dc11980ab000102de03f815d04fe2e3a055c2cf174d000e03f8001059e000c286863c8007000c055815d016e155c2b085650a7214dc25a94211501000e03f8001059e) (q (ReplayFast.packedGroup 6 0x58c149827704a24ddc149800505024dcc0aa827704a209042a981690142026c160824505f10906149827704f609420a0c14105b209041808e2c851b0da4a13428385060a3454b8ae2851b18a43138a8e850703fc54a862d15e909ee9f68000847b4ecc000420f814207ca041c3ed07c602842a08033010e082caba8023004e020a0e6c20b103505ae2eb922482b305ac0ac81570fad05660ac816b841e05ac06681f7039a0846265850282d7083c0b5849e841f028410585410065082eaba80472add06c62a090ea834b37ac0918dda8343479c93141719e6620c477f40e581ca05c4094812f1da105c634c8efe81cb3f2477281231e390286050815d0349028636c8099859e0394108809903620c240b180a1034205c411041a182f2519442a80a905060d7c387838304d606e406a93c3074e148466380d9041d0396167809903620c2414180a125ce0d7c0b1871b0e1e04f407d94e725d21e240ba80e502e205341c187bd04162a841a3861f1989039605081630716026416781b10612039497391a101b605c426181a122e2054c08686b70549039605294e70f1e1dfc253807901ca4f2ca7641b1859e02841968311234205da04cc00503620a2404c821584ba09ac06141b1814200140f791a10185026600281ef02c6028404c80ed81864e2c14840a18142058c16780c1067102661b4937301aa084c04c8115023208543448022814302a40b1839b014209dc15640a18142058c054875504b5029e05280a7044903063aa80a881430d6c050834101520bac199833d06120d7407d94e1014a09ec3c681750f0a09fc150838b0182056c1d3810d026601cc03c807702e6014411840c181aa0302050d47701420cf4060c26b0685028622980a902c61c4c89080d3074e0e9408d94770722030437086e90c6601041a882f7014248fc0c2823b055211c42a580ec80830d2c1458239047a01040fb40c1a242034c08d947707220bf417d834b05160a340609245234903060d8863301810d6e002834104e906963ea81a50001059e09e83090506059c92743279e26204c707430185b20ffc72042db80565414a4a8e0085b30504120841507fa38ba120c419082e0b620cdc74f08e9050612095150836101480541018b861d9a07fc0ff186a05840cd40ff833603fc0af8a6c81ff066c0a0810101fe31b4252854509860c9a07fc1010282066c07f80c308b60c0463740ff85b61e2c3e381010eae03fc60742db8202066c16d86a082030404631819b0e9e1d4c1b18c6e8203318c0808c6f06b60d8e636845b018609e41398ae116920ca41339429173621949dc9285181d0d6ea53844c8203318c0cd83dd26c6303c35b837b0222150408080c30f3a14fc1398c6d08ca2d22080c19b07ba303c631810118da0d6c287823518a10d6e18682731692318c08886af0c5e03d4363827915c10cfe22d80c285bb0dfc70b42db81ea0b1e357956e855b0ab4149875506790ab63ac875318910a165ca8267185509a607b81bd004507b614880f905b6091413440c996a20b74124835b166a0cfc1ee8b5f0ab209e454a831f050a4a9412484a516ba057c112835b166a0f745af86af055a0b1c01181ed255a1adc064859083db0d6c59a835910ca1e2c9a6935d169202742c880d103d90cfe124815f04920d6c59a80c306260f745af822508b603ec5ae8753281e1a9c19f8279152a0c949529439167e143c03c8edd23f238421adc16104910b76124835b04920b740b08b3485bb0b743c587c706c303fc59442dd96520dec1ab824916a20d8c5ae84a50ea6030c1b08111061a03ec16e81430f72037c3c3813286c71a841b180fb01850d8e35080f516522d444ee8b490d5e4e4459f8111061a143ca9b87850f9203fa1b0c6b70d864d8c5af435b82be0892193c82708610c0626185410da64d5448b804b0bd211ec30d82ba853703ec19386a0844b08942308a12844b0584112427b81f6429c10e425f888e12e43b283b9093504ae12f8ecf1e3204ac6f6425f84be3b8408f8e1484bf04940908ddc818f097c0638131025e373a12fcde11e2a04b47634145828a097c315830084bf1ffc637425984d6097c124420f8a5e1f0ca3240c5818a083a10ec28301f6537a044c089043a008a0b7c1ff2195030e13d83630123030c0488bf1294e09cc58c40c384f602443a98bf0812309ec0b08bc906b62ef413d837b061a057c51f809108ae2f72048c25904f60d6c5de815f147e14fc186837b0a8202445f286d5045e0abc3e287c70c3e0274430836102de4a142b684c528622fcc14d80c286b709ec0b08bc906b60d9c12c435b84f6057c51f8161179221943c58361287615b41ad436784f60f745f9816117920dfc0af8a3f04e62c640488be50ab224fc956873d0d7e1ae4325907d15660c5c117816508ae184c3c0436382c22f221b0c27b0a8214fc3c5906f02de54cca1d93210a560274a2f8bdc812309ec0af8a3f02c22f2426192ef177a09ec07f80910f8d0d6e28e8bdc800300043f2434980021d32054c00101510d1e0008e6e868b0004582434380022eaa19ec00118f90ce60008c688667000453e432f80022df2196c00114950c6e0008bba8623000460643078002301a17cc00117f90bae0008c1c85bf000460f42db80022d3a168c00118a50b160008a728583000461d42bd8002) (ReplayFast.packedGroup 6 0x2a205dc005236202ec1b480a92132219405e875104e102f605083af050e192c16540bb800a03b2058d38b003102be07180df1ced02b621f814100c9026633e8030812310ec34e806480d70ecc6664065815a02f40358065012202646168365269a1e4c42f87cf185502b60328091184a024403282990972150c04c8c2d015a30bc05e806b015e1e4c42f93210c3e0b5c8f240af8122019414c80bd00d6026461680ad185e14fc1b28149013a0b5c86b40ad80ca0244057809100ca0a6405e806b185602b416783b5184e21942ac881d25562e0a057c099185902b604880bd00ca30948d0806a8133024403280e9053101960b08019017a01ac054834901f603040b986a1271646845508789015a02ec30f875110c2033c05780bd00ca4a1404c82d0815f009c36c80af05a2518405840bd82be02440ae8298812309fc048839b0509024613980db27da024405e40db81ee02445a190bb26e6035433191030ada4ada048d09101b6045407b80f3023a041413f839b01220dbc0c08329050a0cc40b6411d820a04f408e806506321f1c3c5906f26ba50ec990809d0c3e050c13390651721050e3e383b501ed04f613c8aac82770c740d1411d820a09fc048831f034609e456b4105820a036c08ac27f18bd041607b837f02be116403540db81b603de13f801880830c341bf835908b208bc0b282dd00821892079c15f00d503a695380db165a09dc61540dba54e424205ec27f18c102de292856e8107049c766406b843601ac0b08a5280d709fc531406580ca2fdc0b0830680cb09fc6044059816e01643cf9473016e1e7c032806b02810196032806b80b204540414065817a0b9403581bf032e043406d832b00c9036e02c921b23c501960028064817b01642f885ef020902de172806b03e253147b68059236e544a032c307053211b405b405985ca01642b993a500b22164032823505ca0164032806b215e15ac08e80ef02be11fa032c2e5015201ac878811d01de0e9c00081630df6154c26e40598f3e0b940cb810d06060164032843f01d202f406d80590f3e019421f80e905ca065c086830301e603dc0b0827f185d03de0b0824703e503ce07987b5181503ce0af8a47234230140aa864881d30b9403580e9298a1eec9df40e981b61e7c032843f00b20b9419580e904fe0a62074c2a31041036e06d81df0031036e3cf8065087e01641728197021a0c0c05e879f00ca10fc02c82e5032e043418180db0f6a0e7206dcc09048e318205ec2d1060e091c067406585ca07c491740598f3e0b941f9814103e21d8a028c0f3051101160508221048a0b12020c67d0c261b0433f403782ba07ba00cc0a900321d440224019803205dc0a98041006d0116149804504e60922022c045036a00dc00c817701420af412293ed02a5011613382928083091405082bc806f00140614019803252ac1498013003500a608b87e2802702a400c80130e9208f2009c15d017a004a00cc0190142004a00cc15d0526006c0ae820f048200140a9815d0526030c1aa831306fe0efc3e288610ab21894956864b0d6e00640d4816880330e449624013857a05e412080a9000a030c07d806503b2004c03c80db008a006402080050c8a055402c401983b205e406180fb05920c4c098812505260ab43a8801928262a842c181530d6e1a4434788650fee156439d873709ee00dc1c286130baa191417a80291dad0116009807901b601cc03281d902f2001406180fb01520af412080e9021a058c1cd804502620ab43a8860f0032160c0a986b70ff61fdc2ac818a808b01e406d807303b2001406180fb02aa0164022805081d3004c03281d902f201060b1807901b6001406180fb01520af401b813b10c900de01b86b70ea2054c2ac82550e760e140da4037873603ec00cc2ad03ae504a009c06503b205e400280c301f60d7405482bd027a0904009831305260ab41c387510e1e539ca098aa10b06054c3b6868d052a187c43287830ab2006401b8255036a0e1439d833b02b61adc10682fb04920e940204037857a090408681350a1e036c04083cb0562183c26f881f21b90066054875102a61564a10838700ca07640bc8005018603ec00c810d0c8a04d428784df01b60f141e482b1068e074c177828c80330e1c1208255036a0e1439d82230d6e06f2009c179057a0014061806501f602a4120816307420e9401b80e90026004400c808501ee1e0c09dc78b028503de3f98132802705e4054800501860e6c0c2824101f6019401b81d901ee088c009828b010a09a48b186b7036a050c3c68785027604cc27382a7046e054a0a1c0c306ba050ca70809d066a03fa0c2c8650f16539c15640e9848205e400280c301f601940548163006e0e941d081d919263754322810b0032004c14580e904d2458c0da8259042e1bcc104818503a500de01280371baa011c022803f1c1637cc0ce8dba806f009401b8039007600f47318ed31db2067605285b325ee467a032c179000a030c07d831500ee090400281c30152067414983a500ca001c14091e924ba09bc131827a85033754131826f008a00fc13dc1b5108a0922032c3910386090413d864502160064009828b28ba09a417b8065247e0bb41378213049109ee1c881c304824f1c6ea424184820c8c1494241864a05a613c81d881370a4c13b825127da)))) (q (q (ReplayFast.packedGroup 6 0x1e24430853f00a22a8430f80b101660e442ac92ab005209f412140b3837651840a640b186d205740688391042602cc05d93b9062a0772049c00103ae024c0ae80d1000a00648d0825701521b6431e80f90ab20a44191805129ce2a843c4861f10c2030486981a904aa043c3798117040d024e0ae80b101a100860498020800300040b1822100320764062801a84430574009421988ce45a2028c051008905e62a08085033e1ac20bbc17702f203fa107d0e72aa908362248e3a83df3e947dd81851c1d078e0f18153030a3f8a0f1ce35022a38a20e9c13d203906e60dc8fe51c3e054c7eb41b98372061409e9008837338ac08a8e368357415408a9026831302240b98e4282cb03cc0adcefb023e3cba09cc4951871046e7218149202d044e0b9816b1fe503f67e08e1902923eda07dc36f0355014607d805081c305a40268138808b058c068832d000a07bc05e804481a303440f180db84fa0062068c32101b606e406a93730352434c93b81170226086401180a90de60bc2014c9cd0efa121c41a84c70052056a055c05103dd028e056856d03be028c0a98165209d028e71a90210212407200ac3250bce03840d480d10efa0bc4303882c802706240098279013606240e982130146004c1068015015603f408d929681fb08340c480fd03e605a413e827904420a6c06140fd804e4202055c39121b24dcca3b811707e10056106818903a6084c1c880d526e60ebc12994eb0cb60b9417a82bb0029028e0e9801304fa09e462481890426028c1064013831208340558013159a074c10980a38e4a03f431c80a2802709fc00980ab03a64a9c57a40138312004c10640ab831208340558013846609fc00940ab831208341ee81d302be078405589ff15962aac1b2853f2342493c107879310be088c25e8508844720740c440ab84fe02ac19f8a068443057c4ff827d14b5087610e80dd030f0afc0c384ed09d23c9210ec21d044213b42778eb484433a7474d421d9d6e3afc2758e9e843707cc0b48215809a3922107c0ff04fa2b12106c18929b2074a104ce4f02fa38a20f8ce4d02fa389a0f5ce3d028238ca0efce491c9e053c71a41d984ee09fc12841b38366053c08a8ffc836741340928ff6831320fc0c4401b8036006413581b283af006412c82770689074e0e9827904fa09bc59a41d383a609dc13f8a8a83a70aac56541c79d16045473f41bf9c66391c08a8e2682ff05a403a40978dfe147201fc0e7007e05fc011809702ae0aca0dec06323d104862ee8120819f00f41ea8585019d02de05b8502836b49848ba9323216906be7098e0f01da384201bc051006d068e0448e10833b17a4aaa418f8a820ada0c5cffb0112412a0c4c189023a09ac54f4189823a2b2a032c41f00c9061620880648303104c032417d881e01920bcc4a700c905de259806482e71034032416d881601920b5c41700c905a6287806482cb101c0324153880a01920a7c40300c90526200806482870ffc032414187fa019209ec3fb00c904961fc8064822b0fdc032410b87ea0192084c41b00c903ce20c806481db105403240e386ba0872029c05302d503862cb817c81bf129400240c7808e0f54268867a815f01ec11640958b7208aa046c66d01410226204806480f303b419340758f3207cc960839c80ab20f452d400980f2015403680e709761104023802300ea002202ac0ad00aa15b438540098012057c322407580f2039c08490f700ea15b405684410bc201b41e48023089e01ec8b4407981ce00e42e8805f0046057c08583290d5e43dc0ab8079267a55d40d786d7079201ec0a8845122d101e602f85d1065243dc17a832901ce45ac0c482b90112074a02ac4d70879013603c8064806b3c5c7e281271c2500be0638114803f00bc01a8423009a07ac2e385f1011a025402a8155003d015604a8055013a00bc01a8423009a07ac2e385f1011a0c9c0718142812b01540178049006a108c02681eb0b8e17c4046864101be02540768ebb025e04c40578dd681bf01540178049006a108c02681eb0b8e17c40468641012a3aec09781290262049405780dd1b8902be0a5817f078a4d1c05f4095812a01560178035084601340f585c70be2023402a849101be02bca9140df81c2038c06f8e6481c30384097813c81c3375c0708db8812b00bc024804d03d6171c2f8808d00de050404a80232292053c0e38148818f03cc063414180de012404a8023005e00d402681eb0b8e17c40468477028205260798149018d050e0178049006a108c02681eb0b8e17c4046806f003e36ec04a8023078a050a0a4c0ef24cd050e8a484c7029e499a0a0c095078a472a09ed527031d04966eb80dd1b85047613c811c8243016c1f0411d84fa098c5c540e9807a03a208ac0c70cee048c0938dd481db03b40989528820b54c40828123025a379a082cef31d92049c6eb402d805a1104032410185ce093c91b40f3824204a40928dd881db38dc0948de681d33d5c08083d4819f018c24281b107e1030613b827d047d02ee4e6932d0471014607480c1017646c40028051070a033c1384051815200143aa8275000a097400c91a100a103a606080bb000a0c6c1c1838104e24fb412e40c1800a0a448d8801901524e2c3aa82748177001405d8275018246c205dc0050176085206dc26b0031033e8d880bd8ea2) (ReplayFast.packedGroup 6 0x392c2dc80f3000e0f52079cc9f01c6111ca61817f1c8501ce0398e25193e390c0768e3b01e6394407bc48521bd03ce72180ed1c76327c0798261020605e40bf40f39c8603b471d867d02c6390c0768e3b193e17d42478dfb02f215fc0e480311bba035e242916880e703cc084902f026a414a02dc16900b601cc06b80fd203e05040d980f7207903f60a7817d01da3f8480880f7807a4c1c042805f0a0e0e7407b807481af035c719814f1c99035e0a98109203d01ce02d80d700e604c206bc0d701fa062c06bc13d02d21e640f980d70fd6013a06bc169073a07cc0d48859027a016c06b81f1264a080a09ec1690c7a04f404580fc827b016c045813181ae042409681851e063ff409a830481fb016c06b8ca502f2439c8c440d781ae40f40848e3c81af03b40b58e4c80b705a402d80d702c606ec22380970f320fb407e85b50b724f7206bc0d700b6038c0b4804d194a38cc0df814102da38f207ec13d01fa054c0988fb681fb035c07e805b01c605a465281bf02db11bc23394c300e903f607e813103d504f6427805b02c60b5406b80e3242613ec03c802f011205ac0638e2681af016c06b813d23ce021401e809a827b038c0b4805f00c6141c3cc813681af058c02dc05b027a178c045911b03fa018c30580d723ce47e416a80890302122c0b68e9901b2399a0b6c123025e05b478d41819f8204bc77b413d809a04f47238e27011238f409a8e5882db041c107413d80b6445c003c095000e213c08fc179010d016e02d8169009618f206bcfad025204bc79084491dd5016e80d80d71c8e022c88d81f503f6070c7fb8f951ede042c02d85dd206a047c3ca87cd027e464475f848d0355047e04581c324e24cc40e3821f22cd035e80d813d02923fdc81a926f012a3a2c77e811f1e62055406b8ebe81d303b40b581a481b7413c7fc816d206d03067f98189205d02ce8129003022a414a04cc0b30182413c0c08ff88077078c7fc81d31c9100960128135037216d40ae906b0c7d009601287270076026403181ff07e102660128727034e045c09a802d099e46a201dc025022e00ca012c1a7026a00942c285bf005a018c0e583f0804b069c09a8025005a49e47ab81cd2a9e001c7b5849b02ee0554082402582ee04d408b8027004a0bfc0ae95110c7e43cc4344025834e04d4031823d0c7e190c1bb80e9011602140e180db004a00ec01c8098847b018c30b8615093648d404591f9084e009401d81c301b60266015823d206a0264779423d8b5e05f47f680991dcd069e09a85b50df2057431f807f0c2e08f40e581a6847b16d47ab81cd000e213a0dcc13502861a94032418b82f2067a0a1c18b028505ce91a81dc816306e405881b902e638840858e2c835706ac8024173837205240b98fd88207041c081423982ee40c407f41ef826a08cc308418b83de03b40c541ef83de05040448fda83df07bc7f3423782fa4082092c125022a413a11ac14f1ffd07be08a900a8317050c0a7817d1fad036e06d818b01da05b47fa41a383de08d40b981a2846b382c0b58fa6818b08d40a080c4846b3e9408a8fb0846716dc1858704828708cc7f28fd902863fc2119c233201204948164233821605b480a4001a38a000201bc037000102de05b8000836b06d40004097812e0002067c0cf0001063e0c78000846346f400040e981d20002117c2c70001002600480008417082c00041cd839a00020d8c1b1000108b63ee800084574a9c000419b83360002111c25f000108863da8000801b00340004217869a0002104c2a30001081e40e800083db4d4c00041e58e8200020eec7650001076690c800083af0f7400041cbaaea00020c8c191000107169ba80008377147400041a9a33600020ccd2a1000105e62a0800082bf057c000416182c200020bac4bd0001058e25c800082bb1d4c000414d8e9e000209bc56f000104d62b68000822f15ac00041078ad2000207bc5450001038e2a18000818b02247d140a38146000205ec16b209102ee12782b5051d02e625d8000815751fc3fe81310af102a605c80a9269237ba054c12d024e3b42051c56d018902862da82d48137435c000406581460002028c52300010116031805f099100a60e281e50395006e0cc942d05a50066367909c800b213c00391168003000407b809b0035000600280a901421e6400c815d008a0144055827704d602f400081ed00520d041b48205022e2a84a73861f0f1a1ec403280e3048a05d49bf810680cb4dcc197402982ba014405080050156006413b80bd008a02a43cc81ed0682045ca098aa129ce468429f868d0c3e19cc33a866b0f121e3c3c688610fd21e1405d830900520b7c9c88559009a05a4032873709de04d205dc36907420e9c05d8edf1dc6084c10b945a822f04dc122800105d503e6133827f175d036e81d8feb02fa40ca068d0592056053c83040c5816603041a68181209d030608481851ffd02ce1048e48816305ac0a080891c39024e049804d1c69024e7dc901d025e04a477884491e4d00de02f81788053000418840219f963ebc0928fb880030004a55800127660082000c0010052508401b801904d609dc1a193b904b500de06d8230805300040ae80d10a7e024c00c91a1053a00dc0288aa10c3e02c4014826b020d00a6000809300321b6431e815d01a2468414e803729ce)) (q (ReplayFast.packedGroup 6 0x28a003c03501c607b40008017005a001c2df84690fbe0f4438f84c703ee0402003c029006a038c00b8001026e1bd401680e3079e01d40b4800710b2007c0638031033a05548ee4031820a00c40b286710b46016c70180571bd100d600b80290c7a05a40bb804d1c6d005e0148001084e018c02791e701163dac195809b03e608840ff8169002e08e2014c02902f21682018c0e901063902014c0350a4e04dc37d86f500520ca4018403983420212018c527006100d609a80350f4e001201ac001026a1c041f5817905c60aea018c79b098611ec8c44029805204d4167808b00520094003800107da00b42478177004e1bd40ae8031063e47ec16d8283045e462401f823a80630004003802d091e05dc03e8283047605e4021879b23121914043402983b200040458099004e001407b80ca800300c401491ef0dfe1bf437b81bb01e601340008027000a39240b4839d02f2439c02540318dfe0762014c32b23de1bfc10d86ff03b2182c303807b03f2070c8f786ff0dfa1bdc026805b1cae37f433e80311bbe01cc0e540218e2e1334243401186ae00a2002c03500560044024800500421cb401c811b0912018c8f3806900ba3a340918e6880d315dc782405d80ba3d943cb882500d2401c0be905680d3173433785a880bb3d540be8f70807300e43df811a804300d401580110092001407280390f7e00840948112806b012404581fd00ba001401a817080c307d42f281ee80bb012404581fd03f600e401587bf246a442401580110092001402e8035825200d202ed01d042e3dc47cb8ec10e8a0bcc10f822701660244746402b80220124045808903f607d40fe806123f2018c02e809323f2017403190131fde00ac7c88ebd0e8a087c11380691d0d024e04980dd1d65024e085809280c30124045808903fa0044002806102e102260248011000a050c03191f901b601860918eed01123be2008c049007a48d4213823100924c1c01e80050116109c04281c30022018408381630316445c24783d500ea05a408885c320a640747cb8f711bea03443d0879702f64a3474691cb1dfd01260ec80970132009c00280a909ae08540b481270092077c0819188812f085404b80ab0dee462204bc16900921bf4055400581423cb40b180a11e5a02e479980051e6a02847968d0f02fa053c0848f231e4e033c6f7400581423cb4002843522363c8c7998115012e3c9a002c0a11e5a02e46f78d0f1e6606140a98f231e4e00140bc950a814312840ec40979e66025c04587bf084e00e47918ed102fa3cd40fe812f1e39025e6878f331bde06140848f231e6a01cc054409188e6459a037c5e3041d01a60a5833680a348d401e80fc809307cc0c8839c80530d94624401f8386007c0dd8051005201bc839804900d2071438f80970122212204bc3cf0051024612783a7023901260e18051005241cc1e2802702c6121c00f81c300a200a403784471f2624dc048809702d637e402481b5098e172204bcf8d039e0742048cf9301da07a40e8406f80c6487a014c05102c6038c0e18603037a00a40b1802c8053070c062805300a2007c2f18097219610b4014405182c6038c0e181dd03ca0144029860300de0ef436d843880a307740e1923102c607940e180ad0b72177c028861080df07740b180e30c061b6c048401f838604ac922801f0be2417c9b9401f838604ac00f90730386007c095816301c6014c30180a1090e16d409591fb248a0e3c037816301c604dc379822101de03540e28601297e4cbc2e440ef81de03c417d401f8386007c095806f02c6038c0f3921f23d2180a00fc12b003e0312095c1dd1daa0792092c0f5023d04860b08bcb01b309fc06140d782f207b2058c439016103160299323013501f60ed802a806b031403e802f006a01e40d1816b012a06ba01ac0c500fa00bc0b480d7006a025406c8127030a3c4206cc1791926542c31e40d7829e04240be8e0d1926035c70540c580fa058c0178079034605ac2688c93090d01f60628169007a48d406c803d010a01840458201091e038c0c581f30f320e7403a807d25ea065206cc42703ba446a062c121011203140918f13026a3c72062c121022a0224062806323ce47e476d8e630916036474b40c5818a04d47dc41218116070c0b48f1102463b6401c91f9246a018c0308eab1f463dec2ee8121027d00ee0d680c70075044e089901c80b7016c723408382b604b4041411b8226407411b8fe28227049411a8ff880af173c2fd913300ad03f68f3809a81e716d40b786110332169a060c03d02e502f670782971c6d001e00380bd018205240a9902e800f001c05e80c1201a05ac08d40c1800e02f47188e3b0282046a05ec007017a04d4812815320a501ce10c8094800f01cc00380bd826a3952003c007026a01ca003c007030a414a039c0070776062406081851c75014e071816323c9001e039800701e6014c0718163088e47ac05e85b90bc6031c8759555012e04aa029c07300a603ce6cd8d610b720b52029c07301e603f408980f7091e122c2448859000a072406b8052822712140d840fd81e604d480140f3800e03cc0898fe881e7001c03980f3036203f2079c00700e603cc07ec0050179014e7b98ec320b63e6482e8f0100a6206494640f38a4e001c03980f3017b02f481c40f3812a021a003c0731c4a) (q (ReplayFast.packedGroup 6 0x401d805f224611248608039007a00ac866807f023500360b0815f000e05dc00780092342084c0139373001a4d3452c94e106a603d45e5939f002e00dc01d400d841217b400491a1042600041ca80d50f12218400983af24ee192c32d8661180200841c18bcb0e7201cc05786b7004a1c0a004c21326e604341ca80d514b600443c687930f0a217c00a8013075e49dc32d866117fe00341848c49018600249904011a69a0d4c1168010802b013400d400f809a4dcc086820901aa057c0b0800f04fe2a0c1bf80150f921e1400c801b81c204cc09281f280330c5c18683130af607842f389fa802b09e41df8a070186179c06f857b0daa2a02007c21304120e5406a943b04fe1e2c3c987c710be004c1d792770cb6198403a800d06fe00641df807b07b5002630f80728007002c002815f02c2000c0048273044a50ec13f878b01921f1ca3b83608013057c0b080050016001c00180a7001e09dc52d89c518920ab4004400f814e02fc59a801502ba002601f8220800700b40148002800f082406a815f02c202e41108009000e00b4001c0ff186e2cbc52a800326ad001e05c82210b0e02fc053800f000e006c00a8b35138a296a00ac58700b6005200dcb37189218ac00ac4ad0069001e05c822103aa0dfc05380b9044209cc29d827f044a136406480070f11003e0538587017e051400d8035095a06da004c0b9044208240af81610012099405c8221001e4ee4009400f8412023c0078a5f150601ac528400f8bda468403a4009842602e41ca937301aa057c0b0800f0c1e4ee486082530cb619840cb80590012007400a801f01b2030c5e191a11469007e9b9810d0046007c22d846d1491007e3888a5517f214fc00f4023a6e60434011802f048a047c0f9402f97fe4684522402388b611b413f857a802b02e41109373021a00540908021003211b452740218e222974600853d003f0e0c021401da83602ba00cc0a50a7a09fc1bf82af061a308200ac0b904420072007c1610025001e4308006801700140b08207001e002c00a801280170584002820701aa071432d81dd07ca058c110820902be006400f800b00f9007e59b83ad0449002e0b0815f003e008400589fe804305840b18221003e4e2c0058acc8037312c52f8c4d27162ce200cc207001e0172005c3c500420aec2fc400582c216440058005026a045c00d802702be00640178025004600c40328095016100c68fc885d00ce5232011c2e902ee0134000802702c201e471b80e700da05a40f984fb0a62113c019820b004500be2238487032603ac26880b503ee088c9ee40198002009c00c8177090e00c4017815503ba071427d819c806300c42138056806307740698050803301340028135003600040b08081002e006403486f3008a011c03883d5031e48d48b0923680330004040808b084e09b4031809b010a00943ed4017800204d4040808b009a017c89191e70306011c04d8025047500160008027037600140bb815502ae00ec0458449291a00ac0188107002e08cc03780610c0e006401c829f02a100ee02681bb02ee001400080271c7e041c00b823300de00ea018c00502ae06ec0bb801b0002009c0d6948d0b4a00ac08390e7002e05641e98038805700c481b401b8002057c0a6808d0732075c0248005040a1ac4029400b8172035c05c800b07c6020c027815501a6033405b821100461bcc419400b82be0584020800b14b609ac512400b83e602e4110800b0ab2006c0088b8b18920e1402a80ff269a1e243c9886110be4a1439d87d317fe1adc34682b1013e2b2c0618077045200ac14d4055875a3122005c0b9044217b4005401b8172088400d826b1719006e8d083ad170a1934a3088650f1641bc350935d29ce4c843e980f5013a2f0c30f868d2706027c562801b17f101060b081f30172088402a801304fe099c12580f91232156422d8041018604ec5bf405582be058413f805481074dbc0aa804e8103013405e407d82be058452d81bb075a0ab201ac0351d2501ee30f8073018501d654180751845017613f805c80eb0dec2be4073a72606340574047808e00f405e407181820192034c1870a0e07ca00bc001026a005c3d3870880bb09cc064405b8c560b0a029c001224606b2024c14d0e86066c18586ad0e15005e00b806480430124040860f001e043c0b1844701c614c441a8223059a0d3c355814727220c940044015840e03549b980150d62058c8ee86610cb6111c24c80e307ce1f8c01080bb105a0f1c029405784da026a027c0b900e1012e0bc847a80370c3c00d403382f200ca024c1752671011621b814280870d740b3403f817e3a34083804d02d237040cf81f2806b04d474240319df204bc7e1402d84fe03fa015c10d0d6e13b48c481f280531a9c0ae8028800f02e40034029a7aa0ddc296400b82723132003c1c1286500060008007001602b40a1803d010a017c0158001000e002c056808b065600a40f98143007a021402f92350dea0872014c001000e002c0568143007a021402f8045016d002e00080070016005e09a811b049a0012005c00100ca001e01480170002001c016832501461efc005803128f60012018c135000d00b60038001026a009c00287a701ee1c0200bc02d0116005c003402d8002001c0458485004e03dc8b481350e021e9c05440178002) (ReplayFast.packedGroup 2 0x140058003001203fc13f800902c200a40b0800902be2954003804d02ee0004013839526e6035461b8011026a005c07a8449282638dc346816903e604640d884c3039a082c227804b05c203ea004c007009a05dc1ca937301aa057c0b0800f001208ac0068a5d0c4e004409a8025041a005a008c21302ee)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33964 : (runProg 6 (evenMask 217) (s33964,get4 s33964 0) p33964).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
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
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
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
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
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
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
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
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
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
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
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
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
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
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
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
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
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
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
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
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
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
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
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
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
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
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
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
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3370 := (m.bitC 4 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4173 := (m.poolC true [13, 55] [16] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4453 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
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
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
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
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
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
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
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
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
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
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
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
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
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
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5950 := (m.poolC false [63] [12, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [6, 9] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6125 := (m.poolC false [6, 27] [12] 0 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6255 := (m.poolC false [10, 33] [60] 0 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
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
  have Z6495 := (m.poolC false [27, 33] [60] 0 0 (by decide))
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
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6565 := (m.poolC false [33, 63] [12] 0 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 43] [12] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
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
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h8 h12 h24 h64 h72 h76 h79 h80 h103 h106 h108 h120 h124
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u16 := (R u80 Z777 80)
  have u88 := (R u24 Z1201 24)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u42 := (R u106 Z2136 106)
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u109 (R u103 (R u79 Z2423 79) 103) 109)
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u77 := (R u109 (R u93 (R u79 Z660 79) 93) 109)
  have good : Claims4 f s33964 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3735,Z7761,(R u1 Z3 1)⟩,⟨(R Z1037 u88 88),Z5078,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1825,Z5661,Z1825,Z1825⟩,⟨(R Z2653 u60 60),Z6810,(R Z2653 u60 60),(R Z2653 u60 60)⟩⟩,⟨⟨Z183,Z4143,Z183,Z183⟩,⟨Z1254,(R Z5188 u120 120),Z1254,Z1254⟩,⟨Z1975,Z5868,Z1975,Z1975⟩,⟨(R u113 Z2927 113),(R Z7008 u64 64),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u106 Z495 106),(R Z4356 u120 120),(R u106 Z495 106),(R u106 Z495 106)⟩,⟨Z1412,Z5422,Z1412,Z1412⟩,⟨(R (R Z2236 u108 108) u111 111),Z6264,(R (R Z2236 u108 108) u111 111),(R (R Z2236 u108 108) u111 111)⟩,⟨(R u124 (R Z3099 u108 108) 124),Z7278,(R u124 (R Z3099 u108 108) 124),(R u124 (R Z3099 u108 108) 124)⟩⟩,⟨⟨Z920,Z4534,Z920,Z920⟩,⟨(R u29 Z1564 29),Z5530,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2502 49),(R Z6604 u108 108),(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3432,Z7588,Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3774,(R Z7786 u64 64),(R u65 Z32 65)⟩,⟨(R u24 Z1096 24),Z5102,(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨Z1844,(R Z5703 u120 120),Z1844,Z1844⟩,⟨Z2736,(R Z6841 u108 108),Z2736,Z2736⟩⟩,⟨⟨(R u8 Z258 8),(R Z4174 u120 120),(R u8 Z258 8),(R u8 Z258 8)⟩,⟨Z1328,Z5330,Z1328,Z1328⟩,⟨Z2030,Z6016,Z2030,Z2030⟩,⟨(R u124 Z2976 124),(R Z7067 u64 64),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨(R u12 Z568 12),Z4416,(R u12 Z568 12),(R u12 Z568 12)⟩,⟨Z1444,Z5444,Z1444,Z1444⟩,⟨(R u45 Z2310 45),Z6388,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R Z3181 u64 64),Z7360,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z958,(R Z4573 u120 120),Z958,Z958⟩,⟨(R u80 Z1642 80),Z5572,(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨Z2522,Z6668,Z2522,Z2522⟩,⟨Z3500,(R Z7631 u64 64),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3843,Z7809,(R u65 Z67 65)⟩,⟨(R Z1147 u88 88),Z5125,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R Z1870 u108 108),Z5742,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R Z2782 u120 120),(R Z6863 u108 108),(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨Z298,Z4272,Z298,Z298⟩,⟨Z1356,(R Z5359 u120 120),Z1356,Z1356⟩,⟨Z2083,Z6108,Z2083,Z2083⟩,⟨Z3017,(R (R Z7157 u64 64) u108 108),Z3017,Z3017⟩⟩,⟨⟨Z671,(R Z4455 u120 120),Z671,Z671⟩,⟨(R u93 Z1486 93),Z5471,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 (R u106 Z2356 106) 109),Z6496,(R u109 (R u106 Z2356 106) 109),(R u109 (R u106 Z2356 106) 109)⟩,⟨(R Z3258 u111 111),Z7495,(R Z3258 u111 111),(R Z3258 u111 111)⟩⟩,⟨⟨Z988,Z4616,Z988,Z988⟩,⟨(R Z1736 u42 42),Z5598,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u113 Z2555 113),(R Z6730 u64 64),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3595,Z7710,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3880,(R Z7841 u64 64),(R u65 Z117 65)⟩,⟨(R u24 Z1205 24),Z5152,(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨Z1947,(R Z5785 u120 120),Z1947,Z1947⟩,⟨(R u103 Z2832 103),Z6903,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R u24 (R u8 Z369 8) 24),Z4319,(R u24 (R u8 Z369 8) 24),(R u24 (R u8 Z369 8) 24)⟩,⟨Z1385,(R Z5386 u120 120),Z1385,Z1385⟩,⟨(R u106 Z2187 106),Z6184,(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨Z3041,Z7243,Z3041,Z3041⟩⟩,⟨⟨(R u80 (R u79 Z813 79) 80),(R Z4498 u120 120),(R u80 (R u79 Z813 79) 80),(R u80 (R u79 Z813 79) 80)⟩,⟨(R u29 Z1508 29),Z5508,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R (R Z2458 u16 16) u64 64),Z6552,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3325,(R Z7539 u108 108),Z3325,Z3325⟩⟩,⟨⟨Z1004,Z4704,Z1004,Z1004⟩,⟨(R Z1791 u39 39),Z5624,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u113 Z2603 113),Z6768,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3645,Z7739,Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3756,(R Z7769 u108 108),(R u65 Z20 65)⟩,⟨(R Z1041 u88 88),Z5086,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1829,(R Z5668 u120 120),Z1829,Z1829⟩,⟨(R u124 Z2668 124),(R Z6817 u64 64),(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨(R Z191 u76 76),Z4148,(R Z191 u76 76),(R Z191 u76 76)⟩,⟨(R u93 Z1287 93),Z5314,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u103 Z2009 103),Z5960,(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R u113 Z2939 113),(R Z7017 u108 108),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u106 Z505 106),Z4378,(R u106 Z505 106),(R u106 Z505 106)⟩,⟨(R u12 Z1416 12),Z5429,(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨(R Z2241 u111 111),Z6280,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R u124 (R Z3103 u108 108) 124),Z7312,(R u124 (R Z3103 u108 108) 124),(R u124 (R Z3103 u108 108) 124)⟩⟩,⟨⟨Z924,(R Z4539 u120 120),Z924,Z924⟩,⟨(R u93 Z1581 93),Z5537,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2508 113),Z6620,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3451,(R Z7598 u108 108),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3797,(R Z7793 u64 64),(R u1 Z39 1)⟩,⟨(R u24 Z1108 24),Z5109,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨Z1850,Z5712,Z1850,Z1850⟩,⟨Z2749,(R Z6847 u64 64),Z2749,Z2749⟩⟩,⟨⟨Z267,Z4183,Z267,Z267⟩,⟨Z1335,Z5340,Z1335,Z1335⟩,⟨Z2044,Z6048,Z2044,Z2044⟩,⟨(R u124 Z2985 124),(R Z7094 u64 64),(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩,⟨⟨(R u12 Z575 12),Z4426,(R u12 Z575 12),(R u12 Z575 12)⟩,⟨(R u124 Z1454 124),(R Z5450 u120 120),(R u124 Z1454 124),(R u124 Z1454 124)⟩,⟨(R u109 Z2316 109),Z6408,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3199,(R Z7370 u108 108),Z3199,Z3199⟩⟩,⟨⟨Z967,Z4583,Z967,Z967⟩,⟨(R Z1654 u88 88),(R Z5577 u120 120),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u49 Z2526 49),(R Z6688 u64 64),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3521,Z7692,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3854,(R Z7818 u108 108),(R u65 Z71 65)⟩,⟨(R u24 Z1155 24),Z5129,(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨(R u109 Z1905 109),(R Z5748 u120 120),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R Z2786 u120 120),(R (R Z6868 u64 64) u108 108),(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨(R (R Z326 u15 15) u39 39),Z4294,(R (R Z326 u15 15) u39 39),(R (R Z326 u15 15) u39 39)⟩,⟨Z1360,Z5368,Z1360,Z1360⟩,⟨(R u109 Z2121 109),Z6128,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R Z3023 u60 60),Z7180,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R Z695 u16 16),Z4464,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u93 Z1492 93),(R Z5477 u120 120),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 (R u106 Z2360 106) 109),Z6512,(R u109 (R u106 Z2360 106) 109),(R u109 (R u106 Z2360 106) 109)⟩,⟨(R u124 Z3291 124),Z7516,(R u124 Z3291 124),(R u124 Z3291 124)⟩⟩,⟨⟨Z992,Z4676,Z992,Z992⟩,⟨(R u106 Z1752 106),(R Z5604 u120 120),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨Z2574,Z6740,Z2574,Z2574⟩,⟨Z3616,(R (R Z7717 u64 64) u108 108),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3885,(R Z7848 u64 64),(R u65 Z127 65)⟩,⟨(R u24 Z1210 24),Z5159,(R u24 Z1210 24),(R u24 Z1210 24)⟩,⟨Z1956,Z5809,Z1956,Z1956⟩,⟨Z2843,(R Z6916 u64 64),Z2843,Z2843⟩⟩,⟨⟨(R u65 Z440 65),Z4326,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1396,(R Z5404 u120 120),Z1396,Z1396⟩,⟨Z2197,Z6204,Z2197,Z2197⟩,⟨Z3045,(R Z7250 u108 108),Z3045,Z3045⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4507,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1528 93),Z5512,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u80 Z2476 80),(R Z6565 u64 64),(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨Z3333,Z7543,Z3333,Z3333⟩⟩,⟨⟨(R u24 Z1008 24),(R Z4716 u120 120),(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨Z1799,Z5642,Z1799,Z1799⟩,⟨(R u113 Z2613 113),(R Z6772 u108 108),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3656,Z7743,Z3656,Z3656⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3761,Z7774,(R u65 Z24 65)⟩,⟨Z1065,Z5090,Z1065,Z1065⟩,⟨Z1833,Z5678,Z1833,Z1833⟩,⟨(R Z2677 u120 120),(R Z6832 u108 108),(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨(R u1 Z195 1),Z4155,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1304,Z5321,Z1304,Z1304⟩,⟨(R u103 Z2016 103),Z5980,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨Z2964,Z7029,Z2964,Z2964⟩⟩,⟨⟨(R u12 Z522 12),Z4399,(R u12 Z522 12),(R u12 Z522 12)⟩,⟨Z1424,Z5433,Z1424,Z1424⟩,⟨(R u12 Z2260 12),Z6352,(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z7343,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z932,Z4550,Z932,Z932⟩,⟨(R u93 (R u79 Z1591 79) 93),Z5542,(R u93 (R u79 Z1591 79) 93),(R u93 (R u79 Z1591 79) 93)⟩,⟨(R u113 Z2512 113),(R Z6636 u108 108),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3456,(R Z7611 u64 64),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3813,(R Z7799 u108 108),(R u1 Z43 1)⟩,⟨Z1128,Z5114,Z1128,Z1128⟩,⟨Z1857,Z5719,Z1857,Z1857⟩,⟨Z2768,Z6851,Z2768,Z2768⟩⟩,⟨⟨Z290,Z4188,Z290,Z290⟩,⟨Z1343,Z5347,Z1343,Z1343⟩,⟨(R u8 Z2048 8),Z6072,(R u8 Z2048 8),(R u8 Z2048 8)⟩,⟨(R u106 Z2989 106),Z7131,(R u106 Z2989 106),(R u106 Z2989 106)⟩⟩,⟨⟨(R u12 Z585 12),Z4435,(R u12 Z585 12),(R u12 Z585 12)⟩,⟨(R u29 Z1472 29),Z5458,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R (R u109 (R Z2328 u77 77) 109) u111 111),(R Z6424 u108 108),(R (R u109 (R Z2328 u77 77) 109) u111 111),(R (R u109 (R Z2328 u77 77) 109) u111 111)⟩,⟨Z3208,(R Z7381 u108 108),Z3208,Z3208⟩⟩,⟨⟨Z971,Z4599,Z971,Z971⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5583 u120 120),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2531 49),Z6704,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3566,Z7697,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3866,(R Z7825 u108 108),(R u1 Z99 1)⟩,⟨Z1193,Z5137,Z1193,Z1193⟩,⟨(R u109 Z1917 109),(R Z5757 u120 120),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2805,Z6875,Z2805,Z2805⟩⟩,⟨⟨(R u79 Z343 79),(R Z4300 u120 120),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1370,Z5373,Z1370,Z1370⟩,⟨(R u106 Z2171 106),(R Z6144 u108 108),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u124 Z3030 124),(R Z7187 u64 64),(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨Z715,Z4471,Z715,Z715⟩,⟨(R u93 (R Z1499 u77 77) 93),(R Z5495 u120 120),(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,⟨(R u109 Z2364 109),Z6528,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨(R u124 Z3297 124),(R Z7524 u108 108),(R u124 Z3297 124),(R u124 Z3297 124)⟩⟩,⟨⟨(R u24 Z996 24),Z4688,(R u24 Z996 24),(R u24 Z996 24)⟩,⟨(R u106 Z1756 106),Z5612,(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R u49 Z2578 49),Z6750,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3632,(R Z7726 u64 64),Z3632,Z3632⟩⟩⟩,⟨⟨⟨Z139,Z4130,Z139,Z139⟩,⟨(R u24 Z1214 24),Z5164,(R u24 Z1214 24),(R u24 Z1214 24)⟩,⟨Z1963,Z5816,Z1963,Z1963⟩,⟨Z2852,(R Z6958 u64 64),Z2852,Z2852⟩⟩,⟨⟨(R u65 Z452 65),Z4347,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1403,Z5410,Z1403,Z1403⟩,⟨Z2210,Z6228,Z2210,Z2210⟩,⟨(R u124 Z3082 124),(R Z7264 u64 64),(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4512,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1532 93),Z5519,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u49 Z2490 49),(R Z6573 u108 108),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3341,(R (R Z7551 u64 64) u108 108),Z3341,Z3341⟩⟩,⟨⟨Z1023,Z4730,Z1023,Z1023⟩,⟨Z1815,(R Z5648 u120 120),Z1815,Z1815⟩,⟨(R u113 Z2617 113),Z6793,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3677,(R Z7748 u108 108),Z3677,Z3677⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3765,(R Z7779 u108 108),(R u65 Z28 65)⟩,⟨(R u93 Z1082 93),Z5097,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1837,Z5696,Z1837,Z1837⟩,⟨(R u113 Z2714 113),Z6837,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u65 Z227 65),Z4170,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1321,Z5326,Z1321,Z1321⟩,⟨(R (R u103 Z2025 103) u111 111),Z6000,(R (R u103 Z2025 103) u111 111),(R (R u103 Z2025 103) u111 111)⟩,⟨(R (R Z2970 u42 42) u60 60),Z7051,(R (R Z2970 u42 42) u60 60),(R (R Z2970 u42 42) u60 60)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4405 u120 120),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R Z1435 u60 60),(R Z5439 u120 120),(R Z1435 u60 60),(R Z1435 u60 60)⟩,⟨(R u45 Z2301 45),Z6372,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7348,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z941,Z4567,Z941,Z941⟩,⟨(R u93 (R u79 Z1595 79) 93),Z5554,(R u93 (R u79 Z1595 79) 93),(R u93 (R u79 Z1595 79) 93)⟩,⟨(R u113 Z2516 113),(R (R Z6652 u64 64) u108 108),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3493,Z7618,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3825,Z7803,(R u65 Z63 65)⟩,⟨(R Z1143 u88 88),Z5118,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R Z1866 u108 108),Z5724,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨Z2778,Z6857,Z2778,Z2778⟩⟩,⟨⟨(R Z294 u72 72),Z4262,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1350,Z5353,Z1350,Z1350⟩,⟨(R u103 Z2058 103),Z6088,(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨Z3011,(R Z7144 u64 64),Z3011,Z3011⟩⟩,⟨⟨(R (R u12 Z590 12) u16 16),Z4450,(R (R u12 Z590 12) u16 16),(R (R u12 Z590 12) u16 16)⟩,⟨(R u29 Z1477 29),Z5463,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2333 45),Z6440,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R Z3233 u64 64),(R Z7391 u64 64),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z983,Z4604,Z983,Z983⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5589,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2551 113),Z6714,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3578,(R Z7704 u64 64),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3875,(R (R Z7831 u64 64) u108 108),(R u1 Z103 1)⟩,⟨(R Z1198 u88 88),Z5143,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z1940,(R Z5779 u120 120),Z1940,Z1940⟩,⟨Z2828,(R Z6883 u64 64),Z2828,Z2828⟩⟩,⟨⟨(R u24 (R u8 Z356 8) 24),Z4313,(R u24 (R u8 Z356 8) 24),(R u24 (R u8 Z356 8) 24)⟩,⟨Z1381,Z5380,Z1381,Z1381⟩,⟨(R (R u106 Z2183 106) u108 108),Z6160,(R (R u106 Z2183 106) u108 108),(R (R u106 Z2183 106) u108 108)⟩,⟨(R u124 Z3034 124),Z7238,(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨(R u80 (R u79 Z758 79) 80),Z4479,(R u80 (R u79 Z758 79) 80),(R u80 (R u79 Z758 79) 80)⟩,⟨(R u29 Z1504 29),Z5501,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u45 Z2394 45),(R Z6541 u108 108),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨(R u124 Z3309 124),(R Z7532 u108 108),(R u124 Z3309 124),(R u124 Z3309 124)⟩⟩,⟨⟨(R u24 Z1000 24),(R Z4695 u120 120),(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨(R Z1786 u39 39),Z5619,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u49 Z2589 49),(R Z6757 u108 108),(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3639,(R Z7734 u108 108),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u12 (R u8 Z159 8) 12),Z4135,(R u12 (R u8 Z159 8) 12),(R u12 (R u8 Z159 8) 12)⟩,⟨(R u24 (R u8 Z1218 8) 24),Z5182,(R u24 (R u8 Z1218 8) 24),(R u24 (R u8 Z1218 8) 24)⟩,⟨Z1969,(R Z5859 u120 120),Z1969,Z1969⟩,⟨(R Z2861 u64 64),Z6989,(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R u12 Z462 12),Z4351,(R u12 Z462 12),(R u12 Z462 12)⟩,⟨Z1408,Z5417,Z1408,Z1408⟩,⟨Z2229,Z6252,Z2229,Z2229⟩,⟨(R u124 Z3089 124),(R Z7271 u64 64),(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨Z905,Z4519,Z905,Z905⟩,⟨(R u93 Z1536 93),Z5523,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u49 Z2495 49),Z6588,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3385,(R Z7563 u64 64),Z3385,Z3385⟩⟩,⟨⟨Z1030,Z5074,Z1030,Z1030⟩,⟨Z1821,Z5654,Z1821,Z1821⟩,⟨(R Z2649 u60 60),Z6800,(R Z2649 u60 60),(R Z2649 u60 60)⟩,⟨Z3719,(R (R Z7753 u64 64) u108 108),Z3719,Z3719⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3738,(R Z7762 u64 64),(R u1 Z11 1)⟩,⟨(R Z1038 u88 88),Z5079,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1826,Z5662,Z1826,Z1826⟩,⟨(R Z2654 u60 60),(R Z6811 u108 108),(R Z2654 u60 60),(R Z2654 u60 60)⟩⟩,⟨⟨(R (R Z188 u72 72) u76 76),Z4144,(R (R Z188 u72 72) u76 76),(R (R Z188 u72 72) u76 76)⟩,⟨(R u29 Z1255 29),(R Z5189 u120 120),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1976,(R Z5871 u120 120),Z1976,Z1976⟩,⟨(R u113 Z2928 113),(R Z7009 u108 108),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z502,Z4364,Z502,Z502⟩,⟨Z1413,Z5425,Z1413,Z1413⟩,⟨(R (R Z2237 u108 108) u111 111),(R Z6268 u108 108),(R (R Z2237 u108 108) u111 111),(R (R Z2237 u108 108) u111 111)⟩,⟨(R u124 Z3100 124),Z7281,(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩,⟨⟨Z921,Z4535,Z921,Z921⟩,⟨(R u29 Z1566 29),Z5532,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u49 Z2505 49),Z6608,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3433,Z7589,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3793,Z7789,(R u65 Z34 65)⟩,⟨(R u24 Z1099 24),Z5103,(R u24 Z1099 24),(R u24 Z1099 24)⟩,⟨Z1845,(R Z5704 u120 120),Z1845,Z1845⟩,⟨Z2742,Z6842,Z2742,Z2742⟩⟩,⟨⟨(R u8 Z261 8),(R Z4175 u120 120),(R u8 Z261 8),(R u8 Z261 8)⟩,⟨Z1329,Z5335,Z1329,Z1329⟩,⟨Z2041,Z6020,Z2041,Z2041⟩,⟨Z2979,Z7086,Z2979,Z2979⟩⟩,⟨⟨(R u12 Z569 12),Z4422,(R u12 Z569 12),(R u12 Z569 12)⟩,⟨(R u124 Z1446 124),Z5445,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u45 Z2312 45),Z6392,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R Z3182 u64 64),(R Z7361 u64 64),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z959,(R Z4574 u120 120),Z959,Z959⟩,⟨(R u80 Z1644 80),(R Z5573 u120 120),(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u49 Z2523 49),(R Z6672 u64 64),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3503,Z7688,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3847,Z7810,(R u65 Z68 65)⟩,⟨Z1148,Z5126,Z1148,Z1148⟩,⟨Z1871,(R Z5743 u120 120),Z1871,Z1871⟩,⟨(R Z2783 u120 120),(R Z6864 u108 108),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R Z299 u72 72),Z4274,(R Z299 u72 72),(R Z299 u72 72)⟩,⟨Z1357,Z5363,Z1357,Z1357⟩,⟨(R u109 (R u106 Z2110 106) 109),Z6116,(R u109 (R u106 Z2110 106) 109),(R u109 (R u106 Z2110 106) 109)⟩,⟨Z3018,Z7158,Z3018,Z3018⟩⟩,⟨⟨(R Z692 u16 16),(R Z4456 u120 120),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u93 Z1488 93),Z5472,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2357 109),Z6500,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R Z3260 u111 111),Z7496,(R Z3260 u111 111),(R Z3260 u111 111)⟩⟩,⟨⟨Z989,Z4619,Z989,Z989⟩,⟨(R Z1737 u42 42),Z5599,(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u113 Z2556 113),Z6731,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3613,(R Z7711 u64 64),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3881,Z7844,(R u65 Z118 65)⟩,⟨(R u24 (R u8 Z1207 8) 24),(R Z5153 u120 120),(R u24 (R u8 Z1207 8) 24),(R u24 (R u8 Z1207 8) 24)⟩,⟨Z1948,(R Z5803 u120 120),Z1948,Z1948⟩,⟨(R u103 Z2833 103),Z6906,(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨(R u24 (R u8 Z372 8) 24),Z4320,(R u24 (R u8 Z372 8) 24),(R u24 (R u8 Z372 8) 24)⟩,⟨Z1386,Z5388,Z1386,Z1386⟩,⟨(R (R u106 Z2188 106) u108 108),Z6192,(R (R u106 Z2188 106) u108 108),(R (R u106 Z2188 106) u108 108)⟩,⟨Z3042,Z7244,Z3042,Z3042⟩⟩,⟨⟨(R u80 (R (R Z829 u72 72) u76 76) 80),(R Z4499 u120 120),(R u80 (R (R Z829 u72 72) u76 76) 80),(R u80 (R (R Z829 u72 72) u76 76) 80)⟩,⟨(R u29 Z1509 29),Z5509,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R (R Z2459 u16 16) u64 64),Z6556,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3326,Z7540,Z3326,Z3326⟩⟩,⟨⟨Z1005,Z4707,Z1005,Z1005⟩,⟨(R u103 Z1796 103),Z5638,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u113 Z2604 113),Z6769,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3647,(R Z7740 u64 64),Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3758,Z7770,(R u65 Z21 65)⟩,⟨Z1042,Z5087,Z1042,Z1042⟩,⟨Z1830,Z5670,Z1830,Z1830⟩,⟨(R u124 Z2669 124),Z6829,(R u124 Z2669 124),(R u124 Z2669 124)⟩⟩,⟨⟨(R (R Z192 u72 72) u76 76),Z4151,(R (R Z192 u72 72) u76 76),(R (R Z192 u72 72) u76 76)⟩,⟨(R u93 Z1292 93),Z5316,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u103 Z2010 103),Z5964,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨Z2942,(R Z7020 u108 108),Z2942,Z2942⟩⟩,⟨⟨(R Z506 u76 76),Z4379,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨Z1418,Z5430,Z1418,Z1418⟩,⟨Z2247,Z6284,Z2247,Z2247⟩,⟨(R u124 (R Z3104 u108 108) 124),(R Z7319 u64 64),(R u124 (R Z3104 u108 108) 124),(R u124 (R Z3104 u108 108) 124)⟩⟩,⟨⟨Z926,Z4546,Z926,Z926⟩,⟨(R u93 (R u79 Z1582 79) 93),(R Z5538 u120 120),(R u93 (R u79 Z1582 79) 93),(R u93 (R u79 Z1582 79) 93)⟩,⟨(R u113 Z2509 113),Z6624,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3452,(R Z7604 u64 64),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3799,(R Z7795 u64 64),(R u1 Z40 1)⟩,⟨(R u24 Z1111 24),Z5110,(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨Z1851,(R Z5713 u120 120),Z1851,Z1851⟩,⟨Z2750,Z6848,Z2750,Z2750⟩⟩,⟨⟨Z281,Z4184,Z281,Z281⟩,⟨Z1336,Z5341,Z1336,Z1336⟩,⟨(R u8 Z2045 8),Z6052,(R u8 Z2045 8),(R u8 Z2045 8)⟩,⟨(R u124 (R u106 Z2986 106) 124),Z7118,(R u124 (R u106 Z2986 106) 124),(R u124 (R u106 Z2986 106) 124)⟩⟩,⟨⟨(R u12 Z579 12),Z4427,(R u12 Z579 12),(R u12 Z579 12)⟩,⟨(R u124 Z1457 124),Z5452,(R u124 Z1457 124),(R u124 Z1457 124)⟩,⟨(R u109 Z2322 109),Z6412,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3205,Z7375,Z3205,Z3205⟩⟩,⟨⟨Z968,Z4584,Z968,Z968⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5579,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2527 49),Z6692,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3525,Z7694,Z3525,Z3525⟩⟩⟩,⟨⟨⟨Z88,Z3855,(R Z7820 u108 108),Z88⟩,⟨(R u24 Z1158 24),Z5133,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R u109 Z1906 109),(R Z5749 u120 120),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2787,Z6869,Z2787,Z2787⟩⟩,⟨⟨(R u79 Z340 79),Z4296,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1364,(R Z5369 u120 120),Z1364,Z1364⟩,⟨(R u109 Z2122 109),Z6132,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u124 Z3026 124),(R Z7181 u108 108),(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨(R u80 Z708 80),Z4466,(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u93 Z1493 93),Z5479,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 (R u106 Z2361 106) 109),Z6516,(R u109 (R u106 Z2361 106) 109),(R u109 (R u106 Z2361 106) 109)⟩,⟨Z3293,(R Z7521 u64 64),Z3293,Z3293⟩⟩,⟨⟨Z993,(R Z4679 u120 120),Z993,Z993⟩,⟨(R u106 Z1753 106),Z5606,(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨Z2575,(R Z6741 u108 108),Z2575,Z2575⟩,⟨Z3618,(R Z7722 u64 64),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3886,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u24 (R u8 Z1211 8) 24),Z5160,(R u24 (R u8 Z1211 8) 24),(R u24 (R u8 Z1211 8) 24)⟩,⟨Z1957,Z5810,Z1957,Z1957⟩,⟨(R u24 Z2844 24),(R Z6931 u64 64),(R u24 Z2844 24),(R u24 Z2844 24)⟩⟩,⟨⟨(R u65 Z441 65),Z4327,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1400,Z5406,Z1400,Z1400⟩,⟨Z2198,(R Z6208 u108 108),Z2198,Z2198⟩,⟨Z3051,Z7255,Z3051,Z3051⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4508,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1529 93),Z5515,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u80 Z2477 80),(R Z6567 u64 64),(R u80 Z2477 80),(R u80 Z2477 80)⟩,⟨Z3335,Z7544,Z3335,Z3335⟩⟩,⟨⟨Z1017,(R Z4718 u120 120),Z1017,Z1017⟩,⟨(R u103 Z1808 103),(R Z5643 u120 120),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u113 Z2614 113),Z6773,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3671,Z7745,Z3671,Z3671⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3762,(R Z7775 u64 64),(R u65 Z25 65)⟩,⟨(R u93 Z1070 93),Z5091,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1834,Z5679,Z1834,Z1834⟩,⟨(R u49 Z2682 49),Z6833,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z218,Z4156,Z218,Z218⟩,⟨Z1307,Z5322,Z1307,Z1307⟩,⟨(R u103 Z2019 103),Z5988,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨(R (R Z2967 u42 42) u60 60),(R Z7030 u64 64),(R (R Z2967 u42 42) u60 60),(R (R Z2967 u42 42) u60 60)⟩⟩,⟨⟨(R u79 Z550 79),Z4402,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u12 Z1425 12),Z5434,(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨(R u45 Z2297 45),Z6360,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7345,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z933,Z4551,Z933,Z933⟩,⟨(R u93 Z1592 93),Z5546,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2513 113),(R Z6640 u108 108),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3458,(R Z7612 u108 108),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3818,(R Z7800 u108 108),(R u1 Z44 1)⟩,⟨Z1139,Z5115,Z1139,Z1139⟩,⟨Z1860,Z5720,Z1860,Z1860⟩,⟨Z2769,Z6854,Z2769,Z2769⟩⟩,⟨⟨Z291,Z4254,Z291,Z291⟩,⟨Z1345,(R Z5348 u120 120),Z1345,Z1345⟩,⟨(R u8 Z2049 8),(R Z6076 u108 108),(R u8 Z2049 8),(R u8 Z2049 8)⟩,⟨Z2990,(R Z7136 u64 64),Z2990,Z2990⟩⟩,⟨⟨(R (R u12 Z586 12) u16 16),Z4446,(R (R u12 Z586 12) u16 16),(R (R u12 Z586 12) u16 16)⟩,⟨(R u29 Z1473 29),Z5459,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2329,Z6428,Z2329,Z2329⟩,⟨Z3209,(R (R Z7382 u64 64) u108 108),Z3209,Z3209⟩⟩,⟨⟨Z979,Z4600,Z979,Z979⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5586,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2532 49),(R Z6708 u64 64),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3572,(R Z7698 u108 108),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3868,(R (R Z7826 u64 64) u108 108),(R u1 Z100 1)⟩,⟨(R Z1195 u88 88),Z5138,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z1924,Z5774,Z1924,Z1924⟩,⟨(R Z2810 u39 39),Z6876,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨(R u103 (R u79 Z344 79) 103),Z4306,(R u103 (R u79 Z344 79) 103),(R u103 (R u79 Z344 79) 103)⟩,⟨Z1375,Z5376,Z1375,Z1375⟩,⟨(R u106 Z2179 106),Z6148,(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R u124 Z3031 124),Z7204,(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨(R Z722 u77 77),Z4474,(R Z722 u77 77),(R Z722 u77 77)⟩,⟨Z1500,Z5497,Z1500,Z1500⟩,⟨(R u109 Z2365 109),(R Z6532 u64 64),(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨(R u124 Z3302 124),Z7525,(R u124 Z3302 124),(R u124 Z3302 124)⟩⟩,⟨⟨Z997,Z4691,Z997,Z997⟩,⟨Z1757,(R Z5613 u120 120),Z1757,Z1757⟩,⟨(R u49 Z2579 49),Z6751,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3633,(R Z7729 u64 64),Z3633,Z3633⟩⟩⟩,⟨⟨⟨Z141,Z4131,Z141,Z141⟩,⟨(R u24 (R u8 Z1215 8) 24),Z5178,(R u24 (R u8 Z1215 8) 24),(R u24 (R u8 Z1215 8) 24)⟩,⟨Z1966,(R Z5853 u120 120),Z1966,Z1966⟩,⟨(R u24 Z2853 24),Z6960,(R u24 Z2853 24),(R u24 Z2853 24)⟩⟩,⟨⟨(R Z455 u77 77),Z4348,(R Z455 u77 77),(R Z455 u77 77)⟩,⟨Z1404,Z5411,Z1404,Z1404⟩,⟨Z2211,(R Z6232 u64 64),Z2211,Z2211⟩,⟨(R u124 Z3083 124),(R Z7265 u108 108),(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4514,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1533 93),Z5520,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u49 Z2491 49),(R Z6576 u108 108),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3370,Z7552,Z3370,Z3370⟩⟩,⟨⟨Z1024,Z4731,Z1024,Z1024⟩,⟨Z1818,(R Z5649 u120 120),Z1818,Z1818⟩,⟨Z2626,Z6795,Z2626,Z2626⟩,⟨Z3679,(R Z7749 u108 108),Z3679,Z3679⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3769,(R Z7780 u108 108),(R u65 Z29 65)⟩,⟨(R u93 Z1083 93),(R Z5098 u120 120),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1838,(R Z5698 u120 120),Z1838,Z1838⟩,⟨(R u113 Z2719 113),(R Z6838 u64 64),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R Z244 u77 77),Z4171,(R Z244 u77 77),(R Z244 u77 77)⟩,⟨Z1322,Z5327,Z1322,Z1322⟩,⟨(R (R u103 Z2027 103) u111 111),(R Z6004 u108 108),(R (R u103 Z2027 103) u111 111),(R (R u103 Z2027 103) u111 111)⟩,⟨(R (R Z2972 u42 42) u60 60),Z7059,(R (R Z2972 u42 42) u60 60),(R (R Z2972 u42 42) u60 60)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4406 u120 120),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1440,Z5441,Z1440,Z1440⟩,⟨(R u45 Z2303 45),(R Z6376 u108 108),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3158,Z7351,Z3158,Z3158⟩⟩,⟨⟨Z953,Z4568,Z953,Z953⟩,⟨Z1606,(R Z5555 u120 120),Z1606,Z1606⟩,⟨(R u113 Z2517 113),Z6656,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3495,(R Z7622 u64 64),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3829,Z7805,(R u65 Z64 65)⟩,⟨(R Z1144 u88 88),Z5121,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1867,Z5738,Z1867,Z1867⟩,⟨Z2779,Z6858,Z2779,Z2779⟩⟩,⟨⟨(R Z295 u72 72),Z4264,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1353,Z5354,Z1353,Z1353⟩,⟨(R u103 Z2061 103),Z6092,(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨Z3012,(R Z7145 u108 108),Z3012,Z3012⟩⟩,⟨⟨(R (R u12 Z591 12) u16 16),Z4451,(R (R u12 Z591 12) u16 16),(R (R u12 Z591 12) u16 16)⟩,⟨(R u29 Z1483 29),Z5467,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2337 45),Z6444,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R Z3234 u64 64),(R Z7396 u64 64),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z984,(R Z4607 u120 120),Z984,Z984⟩,⟨Z1712,Z5593,Z1712,Z1712⟩,⟨(R u113 Z2552 113),Z6720,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3585,(R Z7705 u108 108),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3877,Z7833,(R u1 Z104 1)⟩,⟨(R Z1199 u88 88),(R Z5144 u120 120),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z1943,Z5781,Z1943,Z1943⟩,⟨(R u103 Z2829 103),Z6893,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R u24 (R u8 Z359 8) 24),Z4314,(R u24 (R u8 Z359 8) 24),(R u24 (R u8 Z359 8) 24)⟩,⟨Z1382,Z5381,Z1382,Z1382⟩,⟨(R (R u106 Z2184 106) u108 108),Z6164,(R (R u106 Z2184 106) u108 108),(R (R u106 Z2184 106) u108 108)⟩,⟨(R u124 Z3035 124),Z7240,(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨(R (R u79 (R Z776 u77 77) 79) u111 111),Z4494,(R (R u79 (R Z776 u77 77) 79) u111 111),(R (R u79 (R Z776 u77 77) 79) u111 111)⟩,⟨(R u29 Z1505 29),Z5502,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨Z2435,(R Z6543 u108 108),Z2435,Z2435⟩,⟨(R Z3314 u120 120),Z7533,(R Z3314 u120 120),(R Z3314 u120 120)⟩⟩,⟨⟨(R u24 Z1001 24),(R Z4696 u120 120),(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨(R Z1787 u39 39),Z5620,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u49 Z2590 49),Z6758,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3641,Z7735,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u8 Z160 8),Z4136,(R u8 Z160 8),(R u8 Z160 8)⟩,⟨(R u24 Z1219 24),(R Z5183 u120 120),(R u24 Z1219 24),(R u24 Z1219 24)⟩,⟨Z1971,Z5862,Z1971,Z1971⟩,⟨Z2893,(R Z6991 u64 64),Z2893,Z2893⟩⟩,⟨⟨(R u12 Z471 12),Z4352,(R u12 Z471 12),(R u12 Z471 12)⟩,⟨Z1409,Z5418,Z1409,Z1409⟩,⟨Z2230,Z6255,Z2230,Z2230⟩,⟨(R u124 Z3091 124),(R Z7272 u108 108),(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩,⟨⟨Z906,Z4530,Z906,Z906⟩,⟨(R u29 Z1554 29),Z5526,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2496 49),Z6592,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3388,Z7578,Z3388,Z3388⟩⟩,⟨⟨Z1031,Z5075,Z1031,Z1031⟩,⟨Z1822,Z5657,Z1822,Z1822⟩,⟨(R Z2650 u60 60),Z6801,(R Z2650 u60 60),(R Z2650 u60 60)⟩,⟨Z3722,Z7756,Z3722,Z3722⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3739,Z7764,(R u1 Z18 1)⟩,⟨Z1039,Z5083,Z1039,Z1039⟩,⟨Z1827,Z5663,Z1827,Z1827⟩,⟨(R u124 Z2662 124),Z6812,(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨(R (R Z189 u72 72) u76 76),Z4146,(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨(R u93 Z1281 93),Z5192,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u103 Z2004 103),(R Z5950 u64 64),(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨(R u113 Z2933 113),Z7011,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u106 Z503 106),Z4372,(R u106 Z503 106),(R u106 Z503 106)⟩,⟨Z1414,Z5426,Z1414,Z1414⟩,⟨(R (R Z2238 u108 108) u111 111),Z6272,(R (R Z2238 u108 108) u111 111),(R (R Z2238 u108 108) u111 111)⟩,⟨(R u124 (R Z3101 u108 108) 124),(R Z7282 u64 64),(R u124 (R Z3101 u108 108) 124),(R u124 (R Z3101 u108 108) 124)⟩⟩,⟨⟨Z922,Z4536,Z922,Z922⟩,⟨(R u29 Z1568 29),Z5533,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2506 113),Z6612,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3434,(R Z7590 u108 108),Z3434,Z3434⟩⟩⟩,⟨⟨⟨Z35,Z3794,(R Z7790 u64 64),Z35⟩,⟨Z1102,Z5104,Z1102,Z1102⟩,⟨Z1847,Z5708,Z1847,Z1847⟩,⟨Z2745,Z6843,Z2745,Z2745⟩⟩,⟨⟨(R u8 Z262 8),(R Z4176 u120 120),(R u8 Z262 8),(R u8 Z262 8)⟩,⟨Z1330,(R Z5336 u120 120),Z1330,Z1330⟩,⟨Z2042,Z6024,Z2042,Z2042⟩,⟨(R u124 Z2983 124),Z7087,(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩,⟨⟨(R u12 Z573 12),Z4423,(R u12 Z573 12),(R u12 Z573 12)⟩,⟨(R u124 Z1448 124),Z5448,(R u124 Z1448 124),(R u124 Z1448 124)⟩,⟨(R u109 Z2314 109),Z6396,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3183,Z7362,Z3183,Z3183⟩⟩,⟨⟨Z960,(R Z4575 u120 120),Z960,Z960⟩,⟨(R u80 Z1648 80),Z5575,(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨(R u49 Z2524 49),Z6676,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3505,Z7689,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3848,(R Z7811 u64 64),(R u65 Z69 65)⟩,⟨(R u24 Z1152 24),Z5127,(R u24 Z1152 24),(R u24 Z1152 24)⟩,⟨(R u45 Z1880 45),Z5745,(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨(R Z2784 u120 120),(R Z6866 u108 108),(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨Z300,Z4280,Z300,Z300⟩,⟨Z1358,Z5364,Z1358,Z1358⟩,⟨(R u109 (R u106 Z2115 106) 109),Z6120,(R u109 (R u106 Z2115 106) 109),(R u109 (R u106 Z2115 106) 109)⟩,⟨(R Z3020 u60 60),Z7165,(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨(R Z693 u16 16),Z4462,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u93 Z1489 93),Z5475,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2358 109),Z6504,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R Z3261 u111 111),(R Z7500 u64 64),(R Z3261 u111 111),(R Z3261 u111 111)⟩⟩,⟨⟨(R u24 Z990 24),Z4620,(R u24 Z990 24),(R u24 Z990 24)⟩,⟨(R u106 Z1749 106),Z5602,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u113 Z2557 113),Z6732,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3614,(R Z7712 u108 108),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3882,Z7846,(R u65 Z125 65)⟩,⟨(R u24 Z1208 24),Z5155,(R u24 Z1208 24),(R u24 Z1208 24)⟩,⟨Z1950,Z5806,Z1950,Z1950⟩,⟨(R Z2835 u120 120),Z6909,(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨(R (R u8 Z375 8) u16 16),Z4322,(R (R u8 Z375 8) u16 16),(R (R u8 Z375 8) u16 16)⟩,⟨Z1394,Z5389,Z1394,Z1394⟩,⟨Z2189,Z6196,Z2189,Z2189⟩,⟨Z3043,(R Z7247 u64 64),Z3043,Z3043⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4500 u120 120),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1510 29),Z5510,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R (R Z2460 u16 16) u64 64),Z6560,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3328,Z7541,Z3328,Z3328⟩⟩,⟨⟨(R u24 Z1006 24),(R Z4714 u120 120),(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨(R u103 Z1797 103),(R Z5639 u120 120),(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u113 Z2605 113),Z6770,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3649,(R Z7741 u108 108),Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3759,Z7771,(R u65 Z22 65)⟩,⟨(R u29 Z1044 29),Z5088,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1831,Z5675,Z1831,Z1831⟩,⟨Z2670,Z6830,Z2670,Z2670⟩⟩,⟨⟨(R (R Z193 u72 72) u76 76),Z4152,(R (R Z193 u72 72) u76 76),(R (R Z193 u72 72) u76 76)⟩,⟨(R u93 Z1293 93),Z5317,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u103 Z2013 103),Z5968,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨Z2946,(R (R Z7021 u64 64) u108 108),Z2946,Z2946⟩⟩,⟨⟨Z512,Z4382,Z512,Z512⟩,⟨(R u12 Z1419 12),Z5431,(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨(R u12 Z2249 12),Z6288,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z3105,Z7324,Z3105,Z3105⟩⟩,⟨⟨Z927,Z4547,Z927,Z927⟩,⟨(R u93 Z1583 93),Z5540,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2510 113),(R Z6628 u64 64),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3454,Z7606,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3800,(R Z7797 u108 108),(R u1 Z41 1)⟩,⟨Z1114,(R Z5111 u120 120),Z1114,Z1114⟩,⟨Z1854,Z5715,Z1854,Z1854⟩,⟨Z2754,(R Z6849 u108 108),Z2754,Z2754⟩⟩,⟨⟨Z282,Z4186,Z282,Z282⟩,⟨Z1341,Z5342,Z1341,Z1341⟩,⟨(R u8 Z2046 8),Z6060,(R u8 Z2046 8),(R u8 Z2046 8)⟩,⟨(R u124 Z2987 124),Z7120,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨(R u12 Z580 12),Z4428,(R u12 Z580 12),(R u12 Z580 12)⟩,⟨(R u29 Z1468 29),Z5454,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2323 109),Z6416,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3206,(R Z7376 u64 64),Z3206,Z3206⟩⟩,⟨⟨Z969,Z4587,Z969,Z969⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5580,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2529 49),Z6696,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3563,Z7695,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3857,(R Z7821 u108 108),(R u1 Z91 1)⟩,⟨Z1167,(R Z5134 u120 120),Z1167,Z1167⟩,⟨(R u109 (R u103 Z1911 103) 109),Z5752,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2796,Z6872,Z2796,Z2796⟩⟩,⟨⟨(R u103 (R u79 Z341 79) 103),(R Z4298 u120 120),(R u103 (R u79 Z341 79) 103),(R u103 (R u79 Z341 79) 103)⟩,⟨Z1368,Z5371,Z1368,Z1368⟩,⟨(R u109 Z2128 109),Z6136,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u124 Z3028 124),Z7182,(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨(R u80 Z711 80),Z4467,(R u80 Z711 80),(R u80 Z711 80)⟩,⟨(R u93 Z1495 93),Z5480,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 (R u106 Z2362 106) 109),Z6520,(R u109 (R u106 Z2362 106) 109),(R u109 (R u106 Z2362 106) 109)⟩,⟨Z3294,Z7522,Z3294,Z3294⟩⟩,⟨⟨(R u24 Z994 24),(R Z4680 u120 120),(R u24 Z994 24),(R u24 Z994 24)⟩,⟨Z1754,Z5607,Z1754,Z1754⟩,⟨(R u49 Z2576 49),(R Z6747 u64 64),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3619,Z7724,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4126,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u24 Z1212 24),(R Z5161 u120 120),(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨Z1961,(R Z5812 u120 120),Z1961,Z1961⟩,⟨Z2846,Z6951,Z2846,Z2846⟩⟩,⟨⟨(R u65 Z446 65),Z4332,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1401,Z5407,Z1401,Z1401⟩,⟨Z2199,Z6212,Z2199,Z2199⟩,⟨(R u124 Z3079 124),(R Z7256 u64 64),(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4510,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1530 93),Z5516,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u80 Z2481 80),(R Z6568 u64 64),(R u80 Z2481 80),(R u80 Z2481 80)⟩,⟨Z3337,(R Z7545 u64 64),Z3337,Z3337⟩⟩,⟨⟨Z1018,(R Z4719 u120 120),Z1018,Z1018⟩,⟨(R u103 Z1809 103),Z5645,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u113 Z2615 113),Z6774,(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3672,Z7746,Z3672,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3763,(R Z7776 u108 108),(R u65 Z26 65)⟩,⟨(R u93 Z1076 93),Z5093,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1835,Z5693,Z1835,Z1835⟩,⟨(R u113 Z2708 113),Z6834,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u65 Z221 65),Z4167,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1311,(R Z5323 u120 120),Z1311,Z1311⟩,⟨(R u103 Z2022 103),Z5992,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R Z2968 u60 60),(R Z7035 u64 64),(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩,⟨⟨(R u79 Z551 79),Z4403,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u12 Z1427 12),Z5437,(R u12 Z1427 12),(R u12 Z1427 12)⟩,⟨(R u45 Z2298 45),Z6364,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z7346 u108 108),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z934,Z4552,Z934,Z934⟩,⟨(R u93 (R u79 Z1593 79) 93),(R Z5547 u120 120),(R u93 (R u79 Z1593 79) 93),(R u93 (R u79 Z1593 79) 93)⟩,⟨(R u113 Z2514 113),(R Z6644 u108 108),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3488,(R Z7616 u108 108),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3820,(R Z7801 u108 108),(R u1 Z45 1)⟩,⟨Z1140,Z5116,Z1140,Z1140⟩,⟨Z1863,(R Z5721 u120 120),Z1863,Z1863⟩,⟨Z2770,(R Z6855 u64 64),Z2770,Z2770⟩⟩,⟨⟨Z292,Z4256,Z292,Z292⟩,⟨Z1347,Z5350,Z1347,Z1347⟩,⟨(R u8 Z2050 8),Z6080,(R u8 Z2050 8),(R u8 Z2050 8)⟩,⟨(R u106 Z2991 106),(R Z7138 u108 108),(R u106 Z2991 106),(R u106 Z2991 106)⟩⟩,⟨⟨(R (R u12 Z587 12) u16 16),Z4447,(R (R u12 Z587 12) u16 16),(R (R u12 Z587 12) u16 16)⟩,⟨(R u29 Z1475 29),(R Z5460 u120 120),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u45 Z2331 45),Z6432,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3211,(R Z7387 u64 64),Z3211,Z3211⟩⟩,⟨⟨Z980,Z4602,Z980,Z980⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5587,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2549 113),(R Z6712 u64 64),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3574,Z7702,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3873,(R Z7828 u108 108),(R u1 Z101 1)⟩,⟨(R Z1196 u88 88),Z5139,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z1936,(R Z5775 u120 120),Z1936,Z1936⟩,⟨(R Z2813 u39 39),(R Z6877 u64 64),(R Z2813 u39 39),(R Z2813 u39 39)⟩⟩,⟨⟨(R u103 (R u79 Z346 79) 103),Z4308,(R u103 (R u79 Z346 79) 103),(R u103 (R u79 Z346 79) 103)⟩,⟨Z1376,Z5377,Z1376,Z1376⟩,⟨(R u106 Z2180 106),Z6152,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u124 Z3032 124),Z7207,(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨(R u80 (R u79 Z755 79) 80),Z4475,(R u80 (R u79 Z755 79) 80),(R u80 (R u79 Z755 79) 80)⟩,⟨(R u29 Z1501 29),Z5498,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2383 45),Z6536,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨(R u124 Z3303 124),(R Z7530 u64 64),(R u124 Z3303 124),(R u124 Z3303 124)⟩⟩,⟨⟨Z998,Z4692,Z998,Z998⟩,⟨Z1761,Z5615,Z1761,Z1761⟩,⟨(R u49 Z2587 49),Z6753,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3635,(R Z7731 u64 64),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u12 (R u8 Z152 8) 12),Z4132,(R u12 (R u8 Z152 8) 12),(R u12 (R u8 Z152 8) 12)⟩,⟨(R u24 Z1216 24),(R Z5179 u120 120),(R u24 Z1216 24),(R u24 Z1216 24)⟩,⟨Z1967,Z5855,Z1967,Z1967⟩,⟨(R u24 Z2856 24),(R Z6970 u64 64),(R u24 Z2856 24),(R u24 Z2856 24)⟩⟩,⟨⟨Z459,Z4349,Z459,Z459⟩,⟨Z1406,(R Z5413 u120 120),Z1406,Z1406⟩,⟨Z2212,Z6240,Z2212,Z2212⟩,⟨(R u124 Z3085 124),Z7266,(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨Z883,Z4515,Z883,Z883⟩,⟨(R u93 Z1534 93),Z5521,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u49 Z2492 49),Z6580,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3382,Z7559,Z3382,Z3382⟩⟩,⟨⟨Z1025,Z4732,Z1025,Z1025⟩,⟨Z1819,Z5652,Z1819,Z1819⟩,⟨Z2628,Z6798,Z2628,Z2628⟩,⟨Z3716,(R Z7751 u108 108),Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3771,(R (R Z7781 u64 64) u108 108),(R u65 Z30 65)⟩,⟨(R u93 Z1088 93),Z5100,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1840,Z5700,Z1840,Z1840⟩,⟨Z2731,Z6839,Z2731,Z2731⟩⟩,⟨⟨Z247,Z4172,Z247,Z247⟩,⟨Z1323,Z5328,Z1323,Z1323⟩,⟨(R (R u103 Z2028 103) u111 111),Z6008,(R (R u103 Z2028 103) u111 111),(R (R u103 Z2028 103) u111 111)⟩,⟨(R u124 Z2973 124),(R Z7061 u108 108),(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨(R Z562 u76 76),(R Z4407 u120 120),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1441,Z5442,Z1441,Z1441⟩,⟨(R u45 Z2305 45),Z6380,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨(R Z3179 u64 64),(R Z7352 u64 64),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z954,Z4571,Z954,Z954⟩,⟨(R (R Z1629 u16 16) u64 64),Z5557,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u113 Z2518 113),Z6660,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3496,Z7625,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3830,Z7806,(R u65 Z65 65)⟩,⟨(R Z1145 u88 88),Z5122,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R Z1868 u108 108),(R Z5739 u120 120),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨Z2780,Z6861,Z2780,Z2780⟩⟩,⟨⟨(R Z296 u72 72),Z4266,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1354,Z5357,Z1354,Z1354⟩,⟨Z2067,(R Z6100 u64 64),Z2067,Z2067⟩,⟨Z3015,(R Z7151 u64 64),Z3015,Z3015⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4452,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1484 93),Z5468,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2338 45),(R Z6448 u64 64),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R Z3235 u64 64),Z7490,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z985,(R Z4608 u120 120),Z985,Z985⟩,⟨(R Z1733 u42 42),(R Z5594 u120 120),(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨(R u113 Z2553 113),Z6723,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3589,Z7707,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3878,Z7834,(R u65 Z115 65)⟩,⟨Z1200,Z5146,Z1200,Z1200⟩,⟨Z1945,Z5782,Z1945,Z1945⟩,⟨(R u103 Z2830 103),(R Z6894 u108 108),(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨(R u24 (R u8 Z363 8) 24),Z4316,(R u24 (R u8 Z363 8) 24),(R u24 (R u8 Z363 8) 24)⟩,⟨Z1383,Z5384,Z1383,Z1383⟩,⟨(R (R u106 Z2185 106) u108 108),(R Z6168 u64 64),(R (R u106 Z2185 106) u108 108),(R (R u106 Z2185 106) u108 108)⟩,⟨Z3037,(R Z7241 u108 108),Z3037,Z3037⟩⟩,⟨⟨(R u80 (R u79 Z806 79) 80),Z4495,(R u80 (R u79 Z806 79) 80),(R u80 (R u79 Z806 79) 80)⟩,⟨(R u29 Z1506 29),(R Z5504 u120 120),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R Z2456 u64 64),(R Z6544 u108 108),(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3318,Z7536,Z3318,Z3318⟩⟩,⟨⟨(R u24 Z1002 24),Z4702,(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨(R Z1788 u39 39),(R Z5621 u120 120),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u49 Z2591 49),Z6759,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3642,Z7736,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u12 Z161 12),Z4138,(R u12 Z161 12),(R u12 Z161 12)⟩,⟨(R u24 (R u8 Z1220 8) 24),Z5185,(R u24 (R u8 Z1220 8) 24),(R u24 (R u8 Z1220 8) 24)⟩,⟨Z1972,(R Z5864 u120 120),Z1972,Z1972⟩,⟨(R u49 Z2895 49),(R Z6994 u108 108),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z491,(R Z4354 u120 120),Z491,Z491⟩,⟨Z1410,Z5419,Z1410,Z1410⟩,⟨Z2231,Z6256,Z2231,Z2231⟩,⟨(R u124 Z3093 124),(R Z7276 u108 108),(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨Z907,Z4531,Z907,Z907⟩,⟨(R u29 Z1555 29),Z5527,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2497 49),Z6596,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3393,Z7582,Z3393,Z3393⟩⟩,⟨⟨Z1035,Z5076,Z1035,Z1035⟩,⟨Z1823,Z5658,Z1823,Z1823⟩,⟨Z2651,(R Z6805 u64 64),Z2651,Z2651⟩,⟨Z3724,Z7757,Z3724,Z3724⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3741,(R Z7765 u64 64),(R u65 Z19 65)⟩,⟨(R Z1040 u88 88),(R Z5084 u120 120),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1828,Z5667,Z1828,Z1828⟩,⟨(R u124 Z2663 124),Z6813,(R u124 Z2663 124),(R u124 Z2663 124)⟩⟩,⟨⟨(R Z190 u72 72),Z4147,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R u93 Z1286 93),Z5313,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u103 Z2007 103),Z5956,(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨(R u113 Z2934 113),(R Z7015 u64 64),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u106 Z504 106),Z4374,(R u106 Z504 106),(R u106 Z504 106)⟩,⟨Z1415,(R Z5427 u120 120),Z1415,Z1415⟩,⟨(R (R Z2240 u108 108) u111 111),Z6276,(R (R Z2240 u108 108) u111 111),(R (R Z2240 u108 108) u111 111)⟩,⟨(R u124 (R Z3102 u108 108) 124),Z7285,(R u124 (R Z3102 u108 108) 124),(R u124 (R Z3102 u108 108) 124)⟩⟩,⟨⟨Z923,(R Z4538 u120 120),Z923,Z923⟩,⟨(R u93 Z1580 93),Z5536,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2507 113),Z6616,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3437,(R Z7596 u64 64),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3795,Z7792,(R u1 Z38 1)⟩,⟨(R u24 Z1107 24),Z5106,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z1848,Z5711,Z1848,Z1848⟩,⟨Z2748,Z6846,Z2748,Z2748⟩⟩,⟨⟨(R u8 Z263 8),Z4182,(R u8 Z263 8),(R u8 Z263 8)⟩,⟨Z1332,Z5339,Z1332,Z1332⟩,⟨(R u8 Z2043 8),(R Z6028 u64 64),(R u8 Z2043 8),(R u8 Z2043 8)⟩,⟨(R u124 (R u106 Z2984 106) 124),Z7089,(R u124 (R u106 Z2984 106) 124),(R u124 (R u106 Z2984 106) 124)⟩⟩,⟨⟨(R u12 Z574 12),Z4424,(R u12 Z574 12),(R u12 Z574 12)⟩,⟨(R u124 Z1452 124),Z5449,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u109 Z2315 109),(R Z6400 u64 64),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3195,(R Z7369 u64 64),Z3195,Z3195⟩⟩,⟨⟨Z962,(R Z4576 u120 120),Z962,Z962⟩,⟨(R u80 Z1651 80),Z5576,(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨(R u49 Z2525 49),Z6680,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3506,(R Z7690 u108 108),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3850,(R Z7816 u64 64),(R u65 Z70 65)⟩,⟨(R u24 Z1154 24),Z5128,(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨(R u109 (R u103 Z1899 103) 109),Z5746,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨Z2785,(R Z6867 u108 108),Z2785,Z2785⟩⟩,⟨⟨(R u8 Z303 8),Z4292,(R u8 Z303 8),(R u8 Z303 8)⟩,⟨Z1359,Z5367,Z1359,Z1359⟩,⟨(R u109 (R u106 Z2116 106) 109),Z6125,(R u109 (R u106 Z2116 106) 109),(R u109 (R u106 Z2116 106) 109)⟩,⟨(R Z3021 u60 60),Z7177,(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩,⟨⟨(R Z694 u16 16),Z4463,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u93 Z1490 93),Z5476,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2359 109),(R Z6508 u108 108),(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨(R Z3263 u111 111),Z7514,(R Z3263 u111 111),(R Z3263 u111 111)⟩⟩,⟨⟨Z991,Z4675,Z991,Z991⟩,⟨Z1750,Z5603,Z1750,Z1750⟩,⟨(R u113 Z2558 113),Z6737,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3615,(R Z7715 u108 108),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3883,(R Z7847 u64 64),(R u65 Z126 65)⟩,⟨(R u24 (R u8 Z1209 8) 24),Z5156,(R u24 (R u8 Z1209 8) 24),(R u24 (R u8 Z1209 8) 24)⟩,⟨Z1951,(R Z5807 u120 120),Z1951,Z1951⟩,⟨Z2841,Z6915,Z2841,Z2841⟩⟩,⟨⟨(R u65 Z434 65),Z4324,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1395,Z5403,Z1395,Z1395⟩,⟨Z2196,Z6200,Z2196,Z2196⟩,⟨Z3044,Z7249,Z3044,Z3044⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4506,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1527 93),Z5511,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R (R Z2461 u16 16) u64 64),Z6564,(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,⟨Z3331,Z7542,Z3331,Z3331⟩⟩,⟨⟨(R u24 Z1007 24),(R Z4715 u120 120),(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨(R u103 Z1798 103),Z5641,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u113 Z2612 113),Z6771,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3651,Z7742,Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3760,Z7773,(R u65 Z23 65)⟩,⟨(R u29 Z1056 29),Z5089,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1832,(R Z5676 u120 120),Z1832,Z1832⟩,⟨(R u124 Z2674 124),Z6831,(R u124 Z2674 124),(R u124 Z2674 124)⟩⟩,⟨⟨Z194,Z4154,Z194,Z194⟩,⟨(R u93 Z1299 93),Z5318,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u103 Z2015 103),Z5976,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨Z2953,Z7023,Z2953,Z2953⟩⟩,⟨⟨(R u12 Z520 12),Z4384,(R u12 Z520 12),(R u12 Z520 12)⟩,⟨(R u12 Z1421 12),Z5432,(R u12 Z1421 12),(R u12 Z1421 12)⟩,⟨(R u12 Z2251 12),(R Z6292 u64 64),(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z7331 u64 64),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z928,Z4548,Z928,Z928⟩,⟨(R u93 Z1590 93),Z5541,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2511 113),(R Z6632 u108 108),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3455,Z7607,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3811,(R Z7798 u108 108),(R u1 Z42 1)⟩,⟨Z1127,Z5113,Z1127,Z1127⟩,⟨Z1856,Z5716,Z1856,Z1856⟩,⟨Z2757,Z6850,Z2757,Z2757⟩⟩,⟨⟨Z283,Z4187,Z283,Z283⟩,⟨Z1342,Z5343,Z1342,Z1342⟩,⟨Z2047,Z6068,Z2047,Z2047⟩,⟨(R u124 (R u106 Z2988 106) 124),(R Z7127 u64 64),(R u124 (R u106 Z2988 106) 124),(R u124 (R u106 Z2988 106) 124)⟩⟩,⟨⟨(R u12 Z581 12),Z4431,(R u12 Z581 12),(R u12 Z581 12)⟩,⟨(R u29 Z1471 29),Z5455,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u109 Z2325 109),Z6420,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3207,(R Z7377 u108 108),Z3207,Z3207⟩⟩,⟨⟨Z970,Z4588,Z970,Z970⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5582 u120 120),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2530 49),(R Z6700 u64 64),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3564,(R Z7696 u64 64),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3861,(R (R Z7822 u64 64) u108 108),(R u1 Z92 1)⟩,⟨Z1187,Z5136,Z1187,Z1187⟩,⟨(R u109 (R u103 Z1912 103) 109),Z5756,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2802,(R Z6873 u64 64),Z2802,Z2802⟩⟩,⟨⟨(R u103 Z342 103),(R Z4299 u120 120),(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1369,Z5372,Z1369,Z1369⟩,⟨(R u106 Z2170 106),Z6140,(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R u124 Z3029 124),Z7183,(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨(R u80 Z712 80),Z4470,(R u80 Z712 80),(R u80 Z712 80)⟩,⟨(R u93 Z1497 93),Z5494,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2363 109),Z6524,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R u124 Z3296 124),Z7523,(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩,⟨⟨(R u24 Z995 24),Z4687,(R u24 Z995 24),(R u24 Z995 24)⟩,⟨(R u106 Z1755 106),Z5611,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u49 Z2577 49),Z6748,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3620,Z7725,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4128,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u24 (R u8 Z1213 8) 24),Z5163,(R u24 (R u8 Z1213 8) 24),(R u24 (R u8 Z1213 8) 24)⟩,⟨Z1962,(R Z5813 u120 120),Z1962,Z1962⟩,⟨(R u24 Z2847 24),Z6953,(R u24 Z2847 24),(R u24 Z2847 24)⟩⟩,⟨⟨(R u65 Z447 65),Z4336,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1402,(R Z5408 u120 120),Z1402,Z1402⟩,⟨Z2209,Z6224,Z2209,Z2209⟩,⟨(R u124 Z3080 124),(R Z7258 u108 108),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4511,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1531 93),(R Z5517 u120 120),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R (R Z2482 u108 108) u111 111),Z6572,(R (R Z2482 u108 108) u111 111),(R (R Z2482 u108 108) u111 111)⟩,⟨Z3339,(R Z7550 u108 108),Z3339,Z3339⟩⟩,⟨⟨Z1019,(R Z4720 u120 120),Z1019,Z1019⟩,⟨(R u103 Z1810 103),Z5646,(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨(R u113 Z2616 113),(R Z6778 u64 64),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3675,(R Z7747 u64 64),Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3764,(R Z7777 u108 108),(R u65 Z27 65)⟩,⟨(R u93 Z1077 93),Z5096,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1836,(R Z5694 u120 120),Z1836,Z1836⟩,⟨(R u113 Z2713 113),Z6836,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u65 Z226 65),Z4168,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1317,Z5325,Z1317,Z1317⟩,⟨(R (R u103 Z2024 103) u111 111),Z5996,(R (R u103 Z2024 103) u111 111),(R (R u103 Z2024 103) u111 111)⟩,⟨(R (R Z2969 u42 42) u60 60),Z7042,(R (R Z2969 u42 42) u60 60),(R (R Z2969 u42 42) u60 60)⟩⟩,⟨⟨(R u79 Z555 79),Z4404,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u12 Z1430 12),Z5438,(R u12 Z1430 12),(R u12 Z1430 12)⟩,⟨(R u45 Z2299 45),Z6368,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7347,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z936,Z4556,Z936,Z936⟩,⟨(R u93 Z1594 93),Z5553,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2515 113),(R Z6648 u108 108),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3489,(R (R Z7617 u64 64) u108 108),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3823,(R (R Z7802 u64 64) u108 108),(R u65 Z62 65)⟩,⟨(R Z1142 u88 88),Z5117,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R Z1865 u108 108),Z5723,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨Z2777,(R Z6856 u108 108),Z2777,Z2777⟩⟩,⟨⟨Z293,Z4260,Z293,Z293⟩,⟨Z1348,Z5351,Z1348,Z1348⟩,⟨(R u103 Z2057 103),Z6084,(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨Z2999,Z7143,Z2999,Z2999⟩⟩,⟨⟨(R (R u12 Z588 12) u16 16),Z4448,(R (R u12 Z588 12) u16 16),(R (R u12 Z588 12) u16 16)⟩,⟨(R u29 Z1476 29),Z5462,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u45 Z2332 45),Z6436,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R Z3232 u64 64),Z7390,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z981,Z4603,Z981,Z981⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5588,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2550 113),Z6713,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3575,Z7703,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3874,(R (R Z7829 u64 64) u108 108),(R u1 Z102 1)⟩,⟨(R Z1197 u88 88),Z5142,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z1937,Z5778,Z1937,Z1937⟩,⟨(R u103 Z2827 103),(R Z6882 u64 64),(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨(R u8 Z354 8),Z4310,(R u8 Z354 8),(R u8 Z354 8)⟩,⟨Z1380,(R Z5378 u120 120),Z1380,Z1380⟩,⟨(R u106 Z2182 106),Z6156,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u124 Z3033 124),(R Z7220 u108 108),(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨(R u80 (R u79 Z756 79) 80),Z4476,(R u80 (R u79 Z756 79) 80),(R u80 (R u79 Z756 79) 80)⟩,⟨(R u29 Z1503 29),(R Z5499 u120 120),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u45 Z2385 45),Z6540,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3306,Z7531,Z3306,Z3306⟩⟩,⟨⟨Z999,(R Z4694 u120 120),Z999,Z999⟩,⟨Z1765,Z5616,Z1765,Z1765⟩,⟨(R u49 Z2588 49),Z6756,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3637,Z7733,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u12 (R u8 Z158 8) 12),Z4134,(R u12 (R u8 Z158 8) 12),(R u12 (R u8 Z158 8) 12)⟩,⟨(R u24 (R u8 Z1217 8) 24),Z5181,(R u24 (R u8 Z1217 8) 24),(R u24 (R u8 Z1217 8) 24)⟩,⟨Z1968,(R Z5858 u120 120),Z1968,Z1968⟩,⟨(R u24 Z2859 24),Z6984,(R u24 Z2859 24),(R u24 Z2859 24)⟩⟩,⟨⟨(R u12 Z460 12),Z4350,(R u12 Z460 12),(R u12 Z460 12)⟩,⟨Z1407,(R Z5414 u120 120),Z1407,Z1407⟩,⟨Z2214,Z6244,Z2214,Z2214⟩,⟨(R u124 Z3087 124),Z7270,(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨Z894,Z4516,Z894,Z894⟩,⟨(R u93 Z1535 93),Z5522,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u49 Z2493 49),Z6584,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3384,(R Z7560 u64 64),Z3384,Z3384⟩⟩,⟨⟨Z1029,Z5073,Z1029,Z1029⟩,⟨Z1820,Z5653,Z1820,Z1820⟩,⟨Z2647,(R Z6799 u108 108),Z2647,Z2647⟩,⟨Z3718,(R Z7752 u108 108),Z3718,Z3718⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3773,Z7785,(R u65 Z31 65)⟩,⟨Z1095,Z5101,Z1095,Z1095⟩,⟨Z1843,Z5701,Z1843,Z1843⟩,⟨Z2734,Z6840,Z2734,Z2734⟩⟩,⟨⟨(R u8 Z249 8),(R Z4173 u120 120),(R u8 Z249 8),(R u8 Z249 8)⟩,⟨Z1327,Z5329,Z1327,Z1327⟩,⟨(R (R u103 Z2029 103) u111 111),Z6012,(R (R u103 Z2029 103) u111 111),(R (R u103 Z2029 103) u111 111)⟩,⟨(R u124 (R u106 Z2975 106) 124),Z7066,(R u124 (R u106 Z2975 106) 124),(R u124 (R u106 Z2975 106) 124)⟩⟩,⟨⟨(R u12 Z567 12),Z4414,(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u124 Z1443 124),Z5443,(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u45 Z2306 45),Z6384,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R Z3180 u64 64),(R Z7355 u108 108),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z957,Z4572,Z957,Z957⟩,⟨(R u80 Z1638 80),Z5558,(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u113 Z2521 113),Z6664,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3498,(R Z7626 u64 64),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3842,Z7808,(R u65 Z66 65)⟩,⟨Z1146,(R Z5123 u120 120),Z1146,Z1146⟩,⟨(R Z1869 u108 108),Z5741,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R Z2781 u120 120),(R Z6862 u64 64),(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨(R Z297 u72 72),Z4268,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1355,Z5358,Z1355,Z1355⟩,⟨(R (R Z2082 u72 72) u120 120),Z6104,(R (R Z2082 u72 72) u120 120),(R (R Z2082 u72 72) u120 120)⟩,⟨Z3016,(R Z7156 u108 108),Z3016,Z3016⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),(R Z4453 u120 120),(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u93 Z1485 93),(R Z5469 u120 120),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2339 45),Z6495,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3237,Z7493,Z3237,Z3237⟩⟩,⟨⟨Z986,Z4615,Z986,Z986⟩,⟨Z1735,Z5596,Z1735,Z1735⟩,⟨(R u113 Z2554 113),(R Z6724 u108 108),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3591,Z7709,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3879,Z7835,(R u65 Z116 65)⟩,⟨(R u24 (R u8 Z1204 8) 24),Z5147,(R u24 (R u8 Z1204 8) 24),(R u24 (R u8 Z1204 8) 24)⟩,⟨Z1946,(R Z5784 u120 120),Z1946,Z1946⟩,⟨Z2831,(R Z6900 u64 64),Z2831,Z2831⟩⟩,⟨⟨(R u24 (R u8 Z365 8) 24),Z4318,(R u24 (R u8 Z365 8) 24),(R u24 (R u8 Z365 8) 24)⟩,⟨Z1384,Z5385,Z1384,Z1384⟩,⟨(R (R u106 Z2186 106) u108 108),Z6180,(R (R u106 Z2186 106) u108 108),(R (R u106 Z2186 106) u108 108)⟩,⟨Z3038,Z7242,Z3038,Z3038⟩⟩,⟨⟨(R u80 (R u79 Z807 79) 80),Z4496,(R u80 (R u79 Z807 79) 80),(R u80 (R u79 Z807 79) 80)⟩,⟨(R u29 Z1507 29),(R Z5505 u120 120),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R Z2457 u16 16),Z6548,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3321,(R Z7538 u64 64),Z3321,Z3321⟩⟩,⟨⟨Z1003,Z4703,Z1003,Z1003⟩,⟨Z1789,Z5623,Z1789,Z1789⟩,⟨(R u113 Z2602 113),(R Z6763 u64 64),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3644,Z7738,Z3644,Z3644⟩⟩⟩,⟨⟨⟨Z177,Z4139,Z177,Z177⟩,⟨(R u24 (R u8 Z1221 8) 24),Z5186,(R u24 (R u8 Z1221 8) 24),(R u24 (R u8 Z1221 8) 24)⟩,⟨Z1974,(R Z5865 u120 120),Z1974,Z1974⟩,⟨(R u113 Z2921 113),Z6999,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u106 Z492 106),(R Z4355 u120 120),(R u106 Z492 106),(R u106 Z492 106)⟩,⟨Z1411,Z5420,Z1411,Z1411⟩,⟨Z2235,Z6260,Z2235,Z2235⟩,⟨(R u124 Z3096 124),(R (R Z7277 u64 64) u108 108),(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩,⟨⟨Z908,Z4532,Z908,Z908⟩,⟨(R u29 Z1557 29),(R Z5528 u120 120),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u49 Z2499 49),(R Z6600 u64 64),(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3395,(R Z7587 u64 64),Z3395,Z3395⟩⟩,⟨⟨(R Z1036 u88 88),Z5077,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1824,(R Z5659 u120 120),Z1824,Z1824⟩,⟨(R Z2652 u60 60),Z6807,(R Z2652 u60 60),(R Z2652 u60 60)⟩,⟨Z3733,(R Z7758 u64 64),Z3733,Z3733⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33964 ok33964)
