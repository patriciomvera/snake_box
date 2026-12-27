import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1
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
private def s13699 : Store4 := (node (node (node (node (node (lf 57349) (lf 9076653868811560468630) (lf 15638257831) (lf 963880281084444744)) (node (lf 9961593105864873598982) (lf 46734412161093) (lf 2097388) (lf 8264952079822667284510)) (node (lf 5972893705) (lf 5839167571) (lf 3260743) (lf 7822320306140008218676)) (node (lf 15906250925) (lf 6510321741) (lf 1008913529116033048) (lf 8707800041680603316260))) (node (node (lf 4630585349) (lf 101717107974297) (lf 1941613) (lf 7895918115857467949080)) (node (lf 14026940553) (lf 44535120453701) (lf 3449251) (lf 8265060166213724373022)) (node (lf 122058542669974) (lf 65426915254343) (lf 3359063) (lf 7896125303430559924288)) (node (lf 35737416622125) (lf 123710025179345) (lf 783709907710230552) (lf 7969930289725995352120))) (node (node (lf 7305658333200028598407) (lf 4362575917) (lf 7986913395) (lf 8265006119719660945432)) (node (lf 47830836387863) (lf 7969930299079227113608) (lf 3162407) (lf 8264925065921484406828)) (node (lf 98967590576290) (lf 1777753) (lf 3457393) (lf 7674584199774221926408)) (node (lf 105564995944592) (lf 1876131) (lf 86871082909726) (lf 105564995944592))) (node (node (lf 1171595) (lf 1564847) (lf 7986667575) (lf 6641602572536254922782)) (node (lf 118208171532435) (lf 61028197523471) (lf 3473717) (lf 8265105209906579554348)) (node (lf 31338833174537) (lf 123709622493385) (lf 89620802043934) (lf 1153022669743390742)) (node (lf 1499191) (lf 16443580645) (lf 864790094165835828) (lf 1499191)))) (node (node (node (lf 548869) (lf 3825655861) (lf 128108541542600) (lf 123154966773838)) (node (lf 96217938927759) (lf 1026937276696404162) (lf 17248936127) (lf 7527136360068471586846)) (node (lf 14563877015) (lf 1744981) (lf 3391821) (lf 8265096207105371308084)) (node (lf 61026049777679) (lf 6510338079) (lf 1008913529518686238) (lf 1153035864822644772))) (node (node (lf 4764803079) (lf 864792845495992472) (lf 15906726061) (lf 7379472332187444281368)) (node (lf 1466515) (lf 44535120453641) (lf 3211529) (lf 8265096195010743402526)) (node (lf 6510092319) (lf 135804250415315) (lf 3375457) (lf 7896161332227578953792)) (node (lf 3288703017) (lf 140752589668568) (lf 918817896531591192) (lf 1044949475913236548))) (node (node (lf 9740205152082650513412) (lf 4362592287) (lf 16577880275) (lf 7896107267041817853976)) (node (lf 84022336846697872777953286) (lf 5302231115) (lf 3326247) (lf 8264961094718503436332)) (node (lf 88859811084653856798556166) (lf 5973401625) (lf 3252619) (lf 1044943974328483848)) (node (lf 7717953587) (lf 1892515) (lf 105562780467240) (lf 7717953587))) (node (node (lf 1417355) (lf 11806208975238779568176) (lf 16577650871) (lf 774706002561171486)) (node (lf 118209782210711) (lf 53331750412365) (lf 3375425) (lf 7527136368864564609070)) (node (lf 3154485291) (lf 1008925627905638552) (lf 105564056191040) (lf 6789194542823244169252)) (node (lf 101717107957911) (lf 15906676901) (lf 864791193677463606) (lf 101717107957911)))) (node (node (node (lf 1204359) (lf 4362543157) (lf 15638233288) (lf 6346391613663047041048)) (node (lf 783705509597364358) (lf 98531217821732469624815622) (lf 140753462083774) (lf 8265006123018195828766)) (node (lf 14564139161) (lf 12544308436063486623812) (lf 3539277) (lf 8265060179407863906358)) (node (lf 131403519221927) (lf 15101321431) (lf 1008913530458210348) (lf 1044931881713664038))) (node (node (lf 10134560903) (lf 499755) (lf 7449731119) (lf 8264925054926368129048)) (node (lf 1482899) (lf 48933166948361) (lf 3162383) (lf 918839882200645672)) (node (lf 319523) (lf 122609976533143) (lf 3490145) (lf 8265060189303468556360)) (node (lf 106114751783085) (lf 942181) (lf 1008889889079164952) (lf 1153035867104346182))) (node (node (lf 84122371432583) (lf 12953575607) (lf 7852433461) (lf 7896125281440327368728)) (node (lf 87421443301523) (lf 1679437) (lf 3506477) (lf 7896071249239915102252)) (node (lf 1035927981531652258) (lf 5973385289) (lf 3539321) (lf 1044953869933281288)) (node (lf 1482805) (lf 1990851) (lf 864785696119324716) (lf 1482805))) (node (node (lf 1679533) (lf 140750441922744) (lf 7986683961) (lf 6641611579735509680158)) (node (lf 7896026202252887867526) (lf 5436448841) (lf 3506497) (lf 8265060175009817395246)) (node (lf 59926672416805) (lf 761939) (lf 109960827043907) (lf 8707655926492527198244)) (node (lf 135802505339063) (lf 7449927751) (lf 900825488254632000) (lf 135802505339063)))) (node (node (node (lf 1597579) (lf 4362543129) (lf 15906726091) (lf 7084261376612771282968)) (node (lf 9731956873) (lf 1035945575462789314) (lf 17248821441) (lf 7896107270340352737310)) (node (lf 2080563215) (lf 14564368581) (lf 3375445) (lf 7822320312737077985344)) (node (lf 8781505959783715651750) (lf 14967038111) (lf 1008918479804039244) (lf 1044936280431329328))) (node (node (lf 11208351879) (lf 1007667) (lf 131407344877742) (lf 7527136356769936703512)) (node (lf 14295670937) (lf 128106595147913) (lf 3440927) (lf 954873077803057192)) (node (lf 1466531) (lf 9076798002144061571222) (lf 3309923) (lf 1008918473160114252)) (node (lf 105564995961004) (lf 1892581) (lf 810734804009386014) (lf 1044953874765119568))) (node (node (lf 900803498022609030) (lf 12819292335) (lf 16443416757) (lf 810734797835272222)) (node (lf 118208171548823) (lf 13758980293) (lf 3522863) (lf 8265042159511796252716)) (node (lf 31338833174565) (lf 123709622509781) (lf 3383707) (lf 1153022669206519822)) (node (lf 11363716799950966136868) (lf 7852630117) (lf 810743600102408238) (lf 11363716799950966136868))) (node (node (lf 43433863667727) (lf 1614019) (lf 206715971371064) (lf 7527082316872943042590)) (node (lf 5972893719) (lf 114912656949392) (lf 3293509) (lf 7527136372163099492404)) (node (lf 11068532865974057410596) (lf 104576584825608356753915930) (lf 878288798956634136) (lf 7674728330355460833316)) (node (lf 135802505322663) (lf 6912794663) (lf 963875883037933632) (lf 135802505322663))))) (node (node (node (node (lf 90117) (lf 1515577) (lf 16577847527) (lf 1008916277358231624)) (node (lf 87420906365067) (lf 97926681079912863791333380) (lf 1999084) (lf 7379517371482252951582)) (node (lf 48932092846089) (lf 14430150867) (lf 3293511) (lf 8265042163909842763828)) (node (lf 15906218149) (lf 6241820749) (lf 878307491057238046) (lf 8781587017975575740452))) (node (node (lf 1105927) (lf 106115288719513) (lf 7315742765) (lf 8264852997332330070040)) (node (lf 14027202705) (lf 48933166964805) (lf 3482023) (lf 954849988058923038)) (node (lf 122058542669966) (lf 48934106488855) (lf 3424599) (lf 8265060184905422045248)) (node (lf 3288719405) (lf 141302345490649) (lf 810731505474502680) (lf 1044949475107930168))) (node (node (lf 1122313) (lf 4094074925) (lf 16577896691) (lf 7527172385566955733016)) (node (lf 47832447000599) (lf 8560262138234951729288) (lf 3211559) (lf 7084360466799689891884)) (node (lf 1026919682631049378) (lf 5973401685) (lf 3482023) (lf 1044936277746974728)) (node (lf 1466419) (lf 1925351) (lf 954849992085504030) (lf 1466419))) (node (node (lf 1400971) (lf 1564831) (lf 13798700558169410289718) (lf 7084324430306089467934)) (node (lf 118209782145171) (lf 100949364644900102929465414) (lf 3522869) (lf 7084360467899201519662)) (node (lf 31339370061861) (lf 123709622493337) (lf 107212988088350) (lf 1153040261929697302)) (node (lf 31339772698647) (lf 15638241477) (lf 900818891184865332) (lf 31339772698647)))) (node (node (node (lf 155659) (lf 4362543159) (lf 15638249700) (lf 1008922874427998292)) (node (lf 96217938911371) (lf 1026937276964839618) (lf 140753999085790) (lf 864777995108745246)) (node (lf 119309428007063) (lf 64327403610181) (lf 3440973) (lf 7527136373262611120182)) (node (lf 91277957943850287122169870) (lf 6376054863) (lf 94568939094056) (lf 1044953871812329508))) (node (node (lf 4764852231) (lf 101717040857240) (lf 15906676909) (lf 7895981166252251250712)) (node (lf 1728659) (lf 48933166964745) (lf 3227913) (lf 1008900880973791272)) (node (lf 6510092313) (lf 119311441748119) (lf 3408225) (lf 8265096213702441074752)) (node (lf 4362477613) (lf 140752589668560) (lf 83572548026392) (lf 1044953873959813188))) (node (node (lf 79791760605869319544422404) (lf 4228309039) (lf 16577880243) (lf 8265042148516679974936)) (node (lf 84023517438318590189256710) (lf 7181279307) (lf 3391789) (lf 7379562415175108132908)) (node (lf 88859811120682653817520134) (lf 53332287332425) (lf 3309943) (lf 1153030365385375752)) (node (lf 12282405043) (lf 1990891) (lf 109960827043880) (lf 12282405043))) (node (node (lf 1679499) (lf 141300197744817) (lf 1112522164304265398) (lf 7822194193255813709854)) (node (lf 118209782145159) (lf 5436465229) (lf 3408193) (lf 8265006131814288850990)) (node (lf 11745468587) (lf 977398781112287384) (lf 107215269789760) (lf 7231916400593078714404)) (node (lf 135802102669491) (lf 16443547845) (lf 900819990696493110) (lf 135802102669491)))) (node (node (node (lf 1335431) (lf 31339638497305) (lf 1925227) (lf 6420178589958019465240)) (node (lf 783713206245908618) (lf 127008023060679) (lf 135255903944894) (lf 7527172388865490616350)) (node (lf 972878684850667656) (lf 12544308438262711230532) (lf 3359055) (lf 8265096208204882935862)) (node (lf 131404458762415) (lf 1843423) (lf 1008913530995081268) (lf 1044936279760240678))) (node (node (lf 11208302727) (lf 516147) (lf 61030076637231) (lf 7084369463003828371480)) (node (lf 1745043) (lf 48933703852041) (lf 3244303) (lf 954868679756480552)) (node (lf 1351843) (lf 135804116066455) (lf 3514795) (lf 1008916274136858696)) (node (lf 97318524526737) (lf 827459) (lf 86871082598430) (lf 1044953874094030918))) (node (node (lf 110511187370119) (lf 12953575599) (lf 16443662549) (lf 8265060162915189489688)) (node (lf 100615582834835) (lf 12249052440094493458500) (lf 3522861) (lf 8265006130714777223212)) (node (lf 1035923583015338118) (lf 5973385241) (lf 3187075) (lf 1153040260990173192)) (node (lf 11363464596172608782372) (lf 1990819) (lf 900814493138354220) (lf 11363464596172608782372))) (node (node (lf 112161729937546) (lf 140750441922736) (lf 7852466233) (lf 7379481342685233922078)) (node (lf 7896026205551489900678) (lf 6510223437) (lf 3522881) (lf 8265096203806836424750)) (node (lf 90673421238059478307651620) (lf 778323) (lf 109964250185800) (lf 1153018272636338212)) (node (lf 101717107859607) (lf 7449927719) (lf 918839886764146752) (lf 101717107859607)))) (node (node (node (lf 1335443) (lf 3825541145) (lf 15906726059) (lf 7379409281792660979736)) (node (lf 11879456911) (lf 1035937878814244998) (lf 3195139) (lf 8265042151815214858270)) (node (lf 86441664369572064459407374) (lf 16443449557) (lf 3391829) (lf 8265042170506912530496)) (node (lf 8781505959783715651726) (lf 1826975) (lf 711652313672171544) (lf 1153022671488221232))) (node (node (lf 11208417415) (lf 1564851) (lf 1657385143260282928) (lf 864774696573861912)) (node (lf 1745077) (lf 128107668906181) (lf 3473695) (lf 1008916274136809512)) (node (lf 29140078370853) (lf 9076770979996205891734) (lf 3342691) (lf 8265096220299510841420)) (node (lf 97318457409680) (lf 1925349) (lf 864777999537930270) (lf 1153040265822011472))) (node (node (lf 109960827576454) (lf 12819292319) (lf 1103514964915290292) (lf 900806791724859422)) (node (lf 100615582834823) (lf 14027432133) (lf 3309873) (lf 8265060173910305767468)) (node (lf 22542605918217) (lf 119311441764553) (lf 116561319460899) (lf 8781587005880947834894)) (node (lf 12416622771) (lf 7315693637) (lf 864786795630952494) (lf 12416622771))) (node (node (lf 9961448981879698046982) (lf 1630403) (lf 17248985325) (lf 810734799580200990)) (node (lf 31337759301641) (lf 123159329734800) (lf 3162439) (lf 864790089736650804)) (node (lf 11879686315) (lf 1827027) (lf 878307490654584856) (lf 7674737337554715590692)) (node (lf 135801968320663) (lf 16040927463) (lf 1008911879311720512) (lf 135801968320663))))) (node (node (node (node (lf 155653) (lf 35737953558581) (lf 16040911015) (lf 954875280852942924)) (node (lf 87420906365063) (lf 97926681115941660810297348) (lf 17249001711) (lf 7527091324072197799966)) (node (lf 10268893321) (lf 16309215443) (lf 3342663) (lf 8265060178308352278580)) (node (lf 1433647) (lf 6510338135) (lf 900809546275553310) (lf 9002947946860493013028))) (node (node (lf 1543577607) (lf 106115288703129) (lf 7315693613) (lf 1008889885857480728)) (node (lf 936845489248256136) (lf 40136939708425) (lf 3547567) (lf 1008893184392675358)) (node (lf 4362330137) (lf 65426780905495) (lf 3359067) (lf 954868679756595264)) (node (lf 4362477615) (lf 141302345490641) (lf 864774701003046936) (lf 1153040264211398712))) (node (node (lf 22541666164741) (lf 4362592311) (lf 16443662547) (lf 900803493592891416)) (node (lf 47830836371475) (lf 8560262142083443769480) (lf 3227943) (lf 7379508371979579588652)) (node (lf 125355869642914) (lf 6510288983) (lf 3506545) (lf 9002839845076273135624)) (node (lf 3691421747) (lf 1990887) (lf 963857191340261406) (lf 3691421747))) (node (node (lf 1663115) (lf 1581121) (lf 16577880279) (lf 7379472335485979164702)) (node (lf 100615985488007) (lf 100949364644900102929465358) (lf 3309881) (lf 8264952088618760306734)) (node (lf 31339370061833) (lf 123709622395033) (lf 95668451541038) (lf 7674593222366639472676)) (node (lf 65424767508519) (lf 16443613413) (lf 963869285968166964) (lf 65424767508519)))) (node (node (node (lf 77978150488493595035746308) (lf 3825655849) (lf 128108541542600) (lf 1008923973939626070)) (node (lf 96217938911367) (lf 1630279) (lf 140753999085758) (lf 7822284265248361283614)) (node (lf 12416393353) (lf 12544200349672429731908) (lf 3457357) (lf 8265006136212335362102)) (node (lf 131403519221931) (lf 6376054815) (lf 100066497314856) (lf 1153040262869221412))) (node (node (lf 4765048839) (lf 105565532897432) (lf 1067481769849749676) (lf 8264916047727113371672)) (node (lf 14161207443) (lf 48933703852101) (lf 3293449) (lf 900819985864507432)) (node (lf 158336117096472) (lf 135804653084887) (lf 3440993) (lf 8265105220901695832128)) (node (lf 4362477609) (lf 140752589619408) (lf 954846693550620696) (lf 140753059217476))) (node (node (lf 9740205152083657170950) (lf 4228309023) (lf 2007157) (lf 918817892102406168)) (node (lf 84023517546404981246148614) (lf 5167996939) (lf 3440941) (lf 7527136367765052981292)) (node (lf 88859811120685952352403462) (lf 6510288981) (lf 3424633) (lf 1044949471886704648)) (node (lf 12282388627) (lf 1925315) (lf 117657408553000) (lf 12282388627))) (node (node (lf 1417361) (lf 141300197695665) (lf 7986913369) (lf 7895981169550786134046)) (node (lf 6715326495144419672198) (lf 6510223439) (lf 3440961) (lf 7822320302841473335342)) (node (lf 15772016811) (lf 1008925627905540248) (lf 109960827043875) (lf 7674638258362913259556)) (node (lf 105015777091751) (lf 16443547813) (lf 963870385479794742) (lf 105015777091751)))) (node (node (node (lf 1597575) (lf 3825639465) (lf 7449976939) (lf 6641539518842936737816)) (node (lf 783713206245908614) (lf 118210990497927) (lf 2105569) (lf 900806792127774750)) (node (lf 253979) (lf 134704738771155) (lf 3457359) (lf 7527172407557188288576)) (node (lf 131403519221903) (lf 15101321375) (lf 1008913531800387648) (lf 1044953871946547238))) (node (node (lf 13355786375) (lf 516139) (lf 16040943791) (lf 7379517368183718068248)) (node (lf 1482905) (lf 128106595147973) (lf 3162391) (lf 1008911876090232872)) (node (lf 1368227) (lf 9076798002144061571270) (lf 3539297) (lf 7896161336625625464904)) (node (lf 106114751783057) (lf 843843) (lf 774706006990356510) (lf 1153040265150922822))) (node (node (lf 110511187435657) (lf 12953575583) (lf 16443547861) (lf 963853888912998424)) (node (lf 118207768879251) (lf 12249124504285802504266) (lf 3457327) (lf 7527172396562072010796)) (node (lf 1035927981061849222) (lf 6510288969) (lf 3219847) (lf 7674584203072756809742)) (node (lf 93091568025198314593337380) (lf 8929278100447367282850) (lf 963864887921655852) (lf 93091568025198314593337380))) (node (node (lf 1171471) (lf 565315) (lf 206716105818200) (lf 7527055295275178770462)) (node (lf 1253401) (lf 6510223433) (lf 3547567) (lf 8264961099116549947444)) (node (lf 11068532859376786292772) (lf 778315) (lf 123156242235488) (lf 7674674287159932289060)) (node (lf 135802102669479) (lf 7986798663) (lf 105562780581952) (lf 135802102669479)))) (node (node (node (lf 1597587) (lf 94298575369917379513745432) (lf 16040943819) (lf 7526983234382605828120)) (node (lf 14026940559) (lf 8486466154191170060422) (lf 3219847) (lf 7822338308443889827870)) (node (lf 104464276177038) (lf 16443416773) (lf 3424597) (lf 918839882334961728)) (node (lf 8781505959233624260750) (lf 1843297) (lf 83572547715096) (lf 1044953872617635888))) (node (node (lf 13355901063) (lf 12752142506) (lf 202317387923504) (lf 7822284261949826400280)) (node (lf 116560313385106) (lf 128107668906121) (lf 3490079) (lf 1008918473160097832)) (node (lf 29139809902597) (lf 9076798002144061472918) (lf 3285391) (lf 1008922871206674510)) (node (lf 864788446912544912) (lf 1990885) (lf 900806796556959774) (lf 1108013065641574480))) (node (node (lf 109961364447366) (lf 1564855) (lf 2023543) (lf 918821190502776862)) (node (lf 118207768879239) (lf 15906513101) (lf 3391797) (lf 1008900880974069804)) (node (lf 31339370061863) (lf 123709622509721) (lf 89620399390744) (lf 7674584207470803320854)) (node (lf 16443154611) (lf 7852564549) (lf 963865987433283630) (lf 16443154611))) (node (node (lf 9961593097067773902854) (lf 1663171) (lf 17181868268) (lf 7822230222052832739358)) (node (lf 48929945346057) (lf 123159329702032) (lf 3211591) (lf 8265006135112823734324)) (node (lf 130304007577771) (lf 14899888330) (lf 900809545872900120) (lf 7969930278730879074340)) (node (lf 9076626847213796245654) (lf 16577798375) (lf 918844284810657864) (lf 9076626847213796245654))))) (node (node (node (node (lf 286725) (lf 31339772813353) (lf 16577781927) (lf 1008918476381487180)) (node (lf 96216999387271) (lf 1026932878649893058) (lf 17248936159) (lf 7379562407478526738462)) (node (lf 12416393367) (lf 8929188018558074372242) (lf 3375437) (lf 1008905279020580916)) (node (lf 26941189316623) (lf 6510338127) (lf 900827138461597726) (lf 9076734923155465437220))) (node (node (lf 2617319431) (lf 105565532897460) (lf 7315497005) (lf 7084324427007554584600)) (node (lf 1237139) (lf 48933703852103) (lf 3178761) (lf 7896161313535881281566)) (node (lf 6509813785) (lf 103367511432038939215151126) (lf 3318163) (lf 1008911876090347584)) (node (lf 35737416605737) (lf 123709958062288) (lf 900803498022076440) (lf 1044943978355015748))) (node (node (lf 9740205143286557491204) (lf 4362592303) (lf 16443662515) (lf 7822320290746845429784)) (node (lf 47832447049751) (lf 8560262142083443753096) (lf 3309863) (lf 8264952087519248678956)) (node (lf 30239724216359) (lf 53332287348761) (lf 3539313) (lf 1044942874816839688)) (node (lf 3557187603) (lf 1892547) (lf 1008893187614048286) (lf 3557187603))) (node (node (lf 1187979) (lf 4362543153) (lf 16577781975) (lf 7527046288075924013086)) (node (lf 118208171532423) (lf 1712209) (lf 3350935) (lf 8264961095818015064110)) (node (lf 1400875) (lf 1008925627905638600) (lf 100066498052150) (lf 1044926384021225508)) (node (lf 65424633159703) (lf 15906676933) (lf 1008905282241953844) (lf 65424633159703)))) (node (node (node (lf 1138823) (lf 35737953542185) (lf 15638249672) (lf 711652306692849688)) (node (lf 711647915559436422) (lf 98531217785703672605851654) (lf 140753998954686) (lf 7896071241543333707806)) (node (lf 14563877001) (lf 12544308438262711230546) (lf 3490125) (lf 7527172402059630149686)) (node (lf 97318524477583) (lf 6375989279) (lf 105564055535656) (lf 140753058955300))) (node (node (lf 9597689991) (lf 105565532881048) (lf 1957999) (lf 7084333434206809341976)) (node (lf 1253523) (lf 44535120437257) (lf 3326217) (lf 900825483422728232)) (node (lf 1297089473536049176) (lf 135804250415255) (lf 3473761) (lf 7822338331533634011208)) (node (lf 11215908654132681343016) (lf 843877) (lf 963853892805378072) (lf 1044949476047454278))) (node (node (lf 9740205152083657170948) (lf 4228243487) (lf 7852679221) (lf 7822338305145354944536)) (node (lf 84023517546408279848181766) (lf 1053954476615417994) (lf 3457325) (lf 7822284272944942678060)) (node (lf 100617059360903) (lf 53332287332377) (lf 3449251) (lf 1153035862943596552)) (node (lf 8929043885775664726162) (lf 1925283) (lf 123154966773800) (lf 8929043885775664726162))) (node (node (lf 1679505) (lf 106115624272048) (lf 7986913337) (lf 8264916051025648255006)) (node (lf 7896026205551489900690) (lf 53331750395977) (lf 3473729) (lf 8265042160611307880494)) (node (lf 8633859947400709554314) (lf 1008925627771322520) (lf 109962102702152) (lf 1044931881579446308)) (node (lf 105015777091735) (lf 1892455) (lf 1008906381753581622) (lf 105015777091735)))) (node (node (node (lf 1204363) (lf 4362543145) (lf 16040960235) (lf 6715326495137909162008)) (node (lf 783713206178758790) (lf 127008023044231) (lf 2105537) (lf 7822320294045380313118)) (node (lf 1302559) (lf 14564368595) (lf 3539279) (lf 900825483825446976)) (node (lf 131403384971431) (lf 1827031) (lf 1008918477656555596) (lf 1153040263003439142))) (node (node (lf 10134610055) (lf 417835) (lf 16040911023) (lf 7379562404179991855128)) (node (lf 1745049) (lf 128107668906183) (lf 3277079) (lf 918844280247222312)) (node (lf 1400995) (lf 8191327264458147414166) (lf 3195235) (lf 8265096218100487585864)) (node (lf 106114751766673) (lf 106994141370981130044981282) (lf 783713206245113886) (lf 140753059233862))) (node (node (lf 83572548509830) (lf 1581247) (lf 16443547829) (lf 1008889885857792024)) (node (lf 100615985504407) (lf 14027432139) (lf 3506479) (lf 7822320301741961707564)) (node (lf 26940786663461) (lf 6510288921) (lf 3416479) (lf 1153018271159943182)) (node (lf 11363716799950966136882) (lf 1876069) (lf 1008900884195442732) (lf 11363716799950966136882))) (node (node (lf 43432789794827) (lf 581699) (lf 1693418338862694456) (lf 7379508364282998194206)) (node (lf 1677910025) (lf 123709085524113) (lf 3195205) (lf 7379562419573154644020)) (node (lf 11068532865974057410602) (lf 680011) (lf 123158389719136) (lf 1044936279626022948)) (node (lf 135802102669463) (lf 7986798631) (lf 954868683783176256) (lf 135802102669463)))) (node (node (node (lf 873787397950750854) (lf 106115288719541) (lf 16040943787) (lf 711652309242986520)) (node (lf 11879456905) (lf 1646665) (lf 3326211) (lf 7896125284738862252062)) (node (lf 122056462221454) (lf 1761367) (lf 3539285) (lf 7822338327135587500096)) (node (lf 1450033) (lf 12986944728738600517712) (lf 774702708455473176) (lf 1153040263674527792))) (node (node (lf 13356032135) (lf 4362575925) (lf 1990771) (lf 7896071238244798824472)) (node (lf 30238650343447) (lf 8560262142083443769540) (lf 3244321) (lf 1008922871206674472)) (node (lf 55528894308389) (lf 9076798001593970114710) (lf 3408241) (lf 6493992579054663139336)) (node (lf 105564995960976) (lf 1876163) (lf 918821195066474526) (lf 140753059315792))) (node (node (lf 1138699) (lf 12819226783) (lf 7986896983) (lf 1008893184392364062)) (node (lf 100615985488019) (lf 15906480325) (lf 3424565) (lf 8265096202707324796972)) (node (lf 26940786663433) (lf 119311441666201) (lf 107212585435160) (lf 1153018271696814102)) (node (lf 16443187381) (lf 15906709733) (lf 1008901983707070510) (lf 16443187381))) (node (node (lf 9961593105863866925062) (lf 1728707) (lf 2097396) (lf 7896017198347805163550)) (node (lf 3825410057) (lf 1728595) (lf 3227975) (lf 7527172400960118521908)) (node (lf 15906218155) (lf 6510321749) (lf 900827138058944536) (lf 1044949473765752868)) (node (lf 9076653869361651826838) (lf 15638257863) (lf 954873081829687368) (lf 9076653869361651826838))))))
set_option maxRecDepth 524288 in
private def p13699 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xf7c14387650292211419e833187fa102a0a4c3f9026200a41988149030a09dc024880b095212bc253855509ce154c29b850510061e1c1fe883f079610fc1db8433109d0cc601482770992130427385530a0a129c148804d00920d2416cc8450ef90a1e1ef884a84eb11ac0fd875c835f1dfc0d7832f0efa0db43b2802706661dd414384a90aaa13dc1da87dd056a1de413a8021050a0c2c14e83090f0a1e1c0ef81e70eba041c411429d84ea0fca143c3ff04f6013402480fd00421d743bc82b507c60a24143829d06060b64198837c876b009c09884a9095a155429384f7098e052c1da83f70f0e1f7415a877907e70084185842303be1e12199c32f0efa009c081804d0952155427b84ad0a4e131c01384710f121e1c1f981e103c6113c199875c87e704c40a583f309090db6197877d07fe04d41b6877502aa07d43c383ff08db11b442944e582da08f2227c3ff04f60a7423582b508861de4227878489b70ad414d446f901a13da227c0210615108e010828506160c243c283e110390db6197877d08e621443c2432f87fe09ec15b829a83e710fc220878507c2116a0d7c7810efe1dec13b80291012211402484af095a139c2938505098e0cbc0f0883b0eca06bc3ba81f503e61e1c0ff875c835f1dfc0148845009212bc273850504ee11bc3ae81ff0f0e06bc1f88836835f00a43bf8845009211bc3ae80fb095a149c263832f03c220ec3b284db09ca12a42aa84f70a6e06bc405407786d20db418482bb00ed06be3bf8401026a078413b8153030a08743b687e1035d08763f1818f0f060b843aa41af8f0a099c10e81af084611442278285076e1de404b855b103511be0148845009212b429384c7065e078441d8765080221243c3846f10a71f843c2485187c2212a427c4390f05212e200840a907704c41fc814a865f00a44228049095e139c2828277065e1d740ff8787109620ea197c4a90aaa14dc2538553065d213620087e6907720ec3b2432f865e1e1c1fa880310961d92197c27707fa2124197876508d604c41fc843f076e105441b409786120c6403bc2850ef1017e064800d022e017c03b80970ea9212e200813502a92126200813503f60552422c0211089211e131839b091d21163bc8841863209e440dc3e305760a22195c13101f6078c195804c90131dec01487810efa21043ba881b0eca04d420087e702aa1d740fa80fd0f0e0134404883490371df43bd802904ee0fe419e8845103520ee1fe883a908b21043ba81f707fa00a4080883b0099210e0c38148908300a413b810308e211cc02687890f0e1e1425784ad07fa110c27385270a0a131c41f8765108207ec3ae832305220fc4242c4850f05210613b846b090a0c7c3c183f1052120fe13b813107f2052c14881e1107b0c7c235481b8eba0c8c07e881b052120ee1fc813104ee12a425784ad0aaa139c29385370a0a131c1488149063e061441d433d8ef61df40148787106a13ec2a984a7067920ee23583cb087e10e41db84150f0520e617088378f0612143c4483584ee0fd419082908fc706443f1483384c60e6c090483182f608f2417c1890f051f16273850489eb004418d81df01791316136878886f7149c263400985c21e0a003c03b0eca00f43bd83f9006e1d540018001000e00240c384c50292045c26484e70a0a0a4418f832101de07dc3c3433d82020132185c27507ba0c2c142433b86760dec19e433986060ce211dc2790f89032e13b8291019613d428041ff87ea0c9414841fd83fa08ec0ff44c58262061c0a4807b098a20b62a484b2905704c40b0814910530254025429984f60a6227ac53d096d03ce1f1840881df03cc00880ee828304cc0a044cf8a86133a269c4f509a5209e0b4818a904b0e5409141f183e207ac11e4823814e02f2410c06100e5207e1cd8122903b110c22d408f80c2023a40dc8090099202e014880a90330194167481783ca052a40ac1850871204e1fc881184ee0a3a407c1cb04790cae0a58095812a129a056c0ad06560c1a406c5550951201e40188070091202e13b828f0092202627d88078aa6129a402c093008114762a7851c900709dc09884c109f6052c230829090030aec20447ff87f6102a2a6c24704d11286250854c8ffb09d414147fb87f610223fcc17d04791116222837c88b3116423f47f78736098c24840d784b6035a3fac39708d2123a3f9c2570726126424784030902105c3f747f187261264291c257092112e629184b88fdf11fc240844307ca0f5224ec00d093a126a20ec41d059d1fb603282d700e51fae0d8826e8fd3098424947e7826a07cc0aa47e586360da23f1c1350802054a3f0c3e108151ef60fb846a8f471e8c3dc84710f791f761ff87dc8fbf02a411e47dd84f60a6a290c389071e1b72251c4a30975144e05380ec816702cc00f44e38ab2144a252c4a509c514562ac85208947128c28a44cb8aae132a291c4a10a451f6e09d876e88230ff4204440f881e0ee420847d98a7e10f22a0c4a30a811f5e09b813904791f5604681228fa713ac26ec55709b91f4613e827f06f91f3e1a18301061d1f360d585d28f970bfc1be47c98c3602d433b40d781ae04823e3c3e108111f161f58288812b154c26040938126003c04a44f3894a13ca26cc4a509b113562a184d48f87029c00f44bd8a6612f23e0c23502ed) (ReplayFast.packedGroup 6 0x1743b2840100b21df4206802587c60f843bc80250f090166011875d00ba1d9420080f504ee211402384a9095e129c255855509ce154c2a484f70a0a12d425f81ff0f0e10341eb83bd07c61de4142830900b101760b083f9065501663ae802300721d5408c8059063e0cb4067811f041a196a02cc46b06ce07e41ce8393024204bc10b865a80530fe4014805783c620ea015c10f00b1009e01387410efe00ac13d83ff05720a6a016c02d017100ae3bd80270e821dfc085802b01ea01743ae884d0eca103c15e877d00ae03d4053802d013e02643b68755030e032c078822c80bb017415e80f90ef9017607a805c80571dfc0138741021600ac0138741021a015a015c77f004e00ac3a0405587c21ffa015c77b0216103c02a82bd0efa027c04c876d0eaa00ac0a9876507f2061c03d875d019608b405380f18a2603c40aac39904aa048a065c3f9026207840fb814d0f0e13243e2883480f700ac13b832302320a4406584ff00161524259807a82a71d543be877b026a10043f381550eba07d40f6832302320cec08e8620829709e4144402980520a4203fc07f105a13fa085c7750216103a0a4c78308160eec21c410b857a1df423884730f0e1e141fe87e0819b0c6418d80cd0ef104060ed823c817320d4014809182620cca022c40b081e0f8c1604043856e103a014c37b0a05009e3bf804507ae02440858787005204043b2815f0eda05843ba802707ae0ebc021877b02920db41e3840f017205843ba8149081e0aec3bc83dd0f0a11ec3c441498f0e009c1d883af0f020f641ed87850ef221043be88350642140c293854b08c61e1c0f081e70eba077c083822a82170f5c198410187ae212a079c02703ca052c2608553094e0004024810305b103361ee8784805303341da83af0ef600a407983d7081503363c083db0ef209e406683ff09b503361d7877b00520334079c40107fa1d943c3833d108a201a066c0290f020f6c3bc83d90f0a0f5c400877d01e612bc2738505106a1e1c22180cc81e7040400040cd87660ebc25784ad09ce149c28284c7052220fc18f832304ea1d92022c77f008a0522012c0fd004a033202fc0fd07ea0012022c04507be017c048c3ff0815017e022805f0f0e0f7c021877b00520fd41b683c7078610041fd876502c2057c3ba876d081e024405cc77d058220d42818527098e03cc2628227045a0b7c05c828a81e704c40f0814d030a13140c081b88123057c3b681610eea1e1c079809103ce1d7408581ae8123080404840f3881e0aec3bc884502621e1c1fa802904ee0f7c0f0809101e6061412c814d098613242aa84e709ee141414181ff05a21d7421681e90ff103ce3c480f504da06e4117817d039608f40f7818e8123211409887830f0e0fd40148091008e12bc25684e70a4e141426388130866053202fc3df0661011602283ff00be1df4079846d0f0d03ce079877900421df40a98765004e05843ba829d09ee15542548101008d054e1ff813502a60552079c3ff056a03ca0a9c77d03ea07ec3ba875d0206009442583e307c21de43c280cd80420c2c062c46f008d017e19780458ef600a43c081530eea03343b2815f0eda017c1e283b907f60ff43c18415018a03d4022820103e60876080877c840303d40d741f38f020fec3c1841507fa1e1c1fc813104ee078410084fd0a061554293853709ee131c1db814d030a06243aa88410ef20a1418481f30136087c0df420187f60ff41e183c7078a0fe413b8291063e21043bc878310261e1c0ff875d03c21e2420783f9026209dc05684f90a4e131c218814c815b01dc141836107460b44056881906f903163c383f9026200a413b80910efa20d427e84fb0aaa154c29b84a7076e011c22080210f0a1de418e81df08b502463c383f9026200a413b8845008e12a4257855509ce14dc282821c80bf03343b2815f0eda017c3be810100520804066876507f20a3c014809104ee12bc2738505018a20f4148428f8202078401480050eba07dc100c787106a13ec2a984a70123011c010877907c6102a002c02904ee0c8c14884fb0a02154c29e84a7096e001202fc78100be03d404881af898a08b2048c78100be03d40668029035e102c1df83c107760f843c38785088207843b283f9026209dc10083b70a6e15542618091029a20543c142018f0210543c18789091209b411781cb040208f40538063003d08761db845f052102461fc8131098605340c281890eaa018404d8090835f07dc0c7c0f70eb9017e42280cd0eca0fe40148277008e12a425784ad094e12ac2aa84e70a4e154c2a4853709ee126c28284c7096a12fc4098291063e017c062846b0f0e07fc3ae810b045a03bc03b8265022e0e7409740c5877a102a02fc13103c205340c2805f0eba07dc3c3840b07760f8421c87850f06110420a83b680bf0c7c02f80c5022201dc1ce812c819b00a413b813508021f9c0aa875d03c207d43c381ff064a13ec28085530a7a129c25b818f0efa03f4002c047000a03320c7c029108a03dc02341538ef600a413b816102ca1d943b681350802054c3f1821d031e06143c1875507e20a3c27d84ff0aa6152425384b300fe000c07f804682931dfc0d78149076b0ffc1b6c3df08150cce1fb8816809f105c216404d84c208f2000c04d0002013a143c417087105263bf81af0ef6)) (q (ReplayFast.packedGroup 6 0x7642e5813d027e127400684a90096011c1f787450f8e1d0a0b7c23f0b96083c0b740cf88a2172c107823f03ae1374275816c819b033c066806d028905ee03680b50bc5033605a817b02be0332067c15f029218dc06780b50ded061e1c984950751033e0af80cf02f5061603685f082ff01a4057801e82fb101401a417b82be01b42f8806d040605141248129016e180c2f580710bfe08842e585e3022208fc228816f835a09a427684a108f20d0c300839105f20e9a0a8c12902a105b60d6826882cb095c24b827282c30e3c03c807e82bf095c24b827302bb0604240412d836204b20a9c45108ed05460368602829b0b24172414980da03d409381250c0617c41c9814902f6095c24c848f047a09c40f581db045505260938603024a04c42f841458b7a04942d34143888a116a081c10305c904c612b849904e504be0da812d84a609ca08fc31506f9042e1c8810a8237126412b80a304e5042e1ac83a88207128c03f410189b2145a07fc3ed006103f6019837c81f70944111827081f316ac2d080790b3500de01b87c2804f02a4013403b807608f207bc447004d03ce03280448077107c01d40f187960eec22d40cf83a203360f082268197088c13740c982fe106c03140b982da0f52056c41f00c7018c01d40a784ba08f2048c0910eed027e18e823a81331aec17986b6812f019c00f40918ede05743b340818fe61fc203fc115023501f612f87d480f714cc29840778a66143a006c4e70019017e2a1850c80bb153c26f40578aae1422024c5590091012e29d83b6809314941bc400d893e0032022c27d0839010e12987ea807704dc0b74035826a0542019c27d059d00c60998142805f04cc0a2402984f20a2a013c139039d009613f8306801709743fa40098a56001e2ab851a800b0c5c1be400387260eaa000c77f00020a7c20740018efe009c00080350e8200f43ae83ff00861df4012840a8003009c011877f0ef609dc0008003006200cc017875d0eca1d541fc810d000a00243be83230522140429e84b7023203e406781e1035d00160198765005e1d543b6818707f200c43ae80090efa03e403d40038efe009c3a0800b043a1dfc01380010e82000c3b2877b07f200ec00280070eda00dc01180130022003c27a8785005206ba016c3c3081500a63a0884507f204c413b81e103de07dc0f48787088200a410f80bd047a033401684f91062149c29c84c7076e0534209818502dd00a63aa83f9026208f4022814d0992139c28280290f060fec0c6841f087101160c288310371001e01b87550046057c02284c10aa6129c0248845000e1df2005c005006e1d5401d877b00061d941fc87410002008c00a804b0efa015c3b6800b09f6154c253877d0e821dec02380210ef20f8c3c4826d045a1ffc41780ca80171df43bd88350015015e01b87550046057c00388290089012e3bd8845008e21141fc8277095212bc256855509ce149c27b8505098e00a41488783063e0fec022876d0816103c1eb83bd07760f8c03b84390ef20e4c0c980ad0f7a123a022c13102be210a002c7410eba03dc001875d0eca01143bd83f90efa00143a040458e82211400180410eba00ec3bd876507f204c413b8023008e12a425784ad0956155427385270a9213dc28284c7097e0a4418f804502be1db40168369073a04b408b80c70136024c0c2814c808b008c41d859d018e0214307403b8002041c001876500021d7408887410ef60fe43be80f5000b00140f3800b8f0e0ff402240038e820004005803b0eba015c3be80390eaa0004200877b0046004c07e804b00060174115822d02a2076c1298185047a065c3c182e100fe00a202ec1e103ea017c3c3405780761d7407b8001108a00e43aa803b0eba10043bd80230026012e13b8047095e139c28281ff00521e1c3c181f5045608b40a88253032e0402005c40102220112000c10b0001002615e840e80031dd43bd80230e820024025877d0206015c3b2816100161d7401b877b07f21d0413b8023000212bc25684e70a4e1414263829110760c7c0f080ef00b3098c40f400b8646002a02bc77b0e82012c200804480971dd40118057007600dc3b28755108a03fc1fc816104ee20ac0258185031212bc256878309ce149c1fd8505098e0a44048883b063e1e1c0f08439079611aa02bc8450eea008c3ae805700b21d9202bc0fb00ad01663ba875d01f6211413b802300721d5402384af09ce14140ff8029106e1e1a016c0cd012d00a61f882e1102100263bd8023001200ec01b87650eea1d040b0875500521df4016878701ea000425784e70a0a20e4409402987f2058409880f5108a20ac0258185031212bc256878309ce149c07983fb0a0a131c3c3883f079610e2005c277005100263bd80590226008c3ba87410eba01743b280390eaa100407a8013108a0aec0238779094e154c25884b5023202040b2876d001200e43aa8401004607840a780c9001601f4170814881031d74011874100ba1d9401c8755023209dc07a8845008e12bc273850503fe1e1c2538553096212a42aa84f70802004c3f0878507ba0a1404c809f001305440c281910012020204fc03903f2047422880b50cb102663ae875502321db405282670b66172404ac255023901663a0877500b21dea014c1610051015e0b0804b012a015a02cc75d0046) (q (ReplayFast.packedGroup 6 0x3a617480e881530774054414980c202ca07bc1a50a9902a605480f6805f0fa40c1802e828b049c09285948213028402d402d87be00b421640e7878610b2062c0c50ff9038607080e7003d03a61c0816e81cb096c1cc80e9024103661e283b908b502961cc80d90241027612d80e5023902660bc823102e901763d4874d054a1eba025c1290af10036052804b0132052404e805d001a054c23f400d801a017605280990096052424a809c801b029402e81250096191c006862904820514124809902920274322806f0c860e0c16481090c920e441d582e70356109c0058635041609a40b6c4eb00ae0b52084c0a5009602640a4809d063e0dac0ec405d813202940258149013a125423f8099014a012c2f88149013a003402e80bb00de115c1c98187092a0dac240842d082e1064245832906f9017602e8099014a012c0a481e50139017604c80a5009617c403787150dee00340a4809d0d96090c22682e70e2e109c16481530e320e0c16a850b0a220174269810882a70c6c0c34149824e04a431b409d8e360494325404b81320294006809d009604a430186d9035601bc3988427016a02dc3818737028708440a440cb848206840a1404b8be2012c037871480971b2c21380b70e32012c38d82f307020b5402b852b0702032a0a1c16902ed04660d4843c813b078c04c800d013a046405a81e50d961bdc051816d0d5d046605a8393092a079405b848108fe0f940a1410982e61aba04ec1e502a602940f1849507260ea40f58267014602743ab811902121d7a0f5c09d0eb20464084876082a702d42f18393047e0294108824903c6026400687cd092a09a41d4879b09da0d041b181bd094217fc130815308ba123a067c44d019d07a606e811282a708440a941e7848206ac13441e5872612541d541e38222061a08dc2dd090102ae1c8835d074d00d62038034813302ac00680990ba6046c0f0c497031d076e09d8215038e09b43bb411b816a178c05b85ff0b96046c266805d08a2072208dc2430b9606a409d8178813302ac052800d023602620ecc393075105ce10a81728133026436c80b700de1b5c36a8383069a032c29684a103a6080c11286c503ab114423c40998132109c0ea81d28133074c04c81d58446089410180b700de1cbc39886ff0d6e1c3c228834d048604ec0e281d5027b04f423c41d384ae073e24b8270813302dc04c80b50e021c0c1c182f3019614ac02b800705aa0ddc0c2844d0327125c23f40cb87120bcc0c94099816e090c06581cf034605ec26684d10996017403d853f01321cdc1c482f307020e7c21d8345085e1cd424b83970a450266168838308a202640e4c243027608540ec40cb83a20b440da81c90196080c2078141038e1aec35c838108a202640e9852a81331aec04c83890325074e12184cb09ba075c0b981c50d59073e37786ed07120bcc1c0834d08a20e7c2958057000e0b541bb81848393094c0da826e8207093c218838f059201e408141af80f204060c5810105c902ae00680a5035e049c05541c783521f6a055c1c70236095c24c839300060ea424787ed06fa0014194802581561124012411b8236000a0e3c60300de1cc40e382eb0e6506be0d7864b0b4e01bc32182f3038f095c24b82730146103c3df41af8afe15f404041ad8896009a001c499000505c612181c5040e04ec0e9817102f100c61f48030832312f426b418d85aa0dd41cf4173835204ec0b9823703a905b60d48215081e1e62052c65b001a19940b682430cee029434380b501761a5c3e481a9031a1a6c1a7819106de103c3ce4191801a19940b682430cee029434380b501761a5c3e4839d03220d3c34985bd05e6028c24b847f03be0dbc10d87a0832f0dfc0c9c34d073d064603785bc82db02940b6869b0d0e06362c28587010106260b881d882db0294343849704ae09cc0cf827103121a5c0068665031a089433b865b08a204ec0b684e1099e05e40c7c4210901063634b834d014a1a1c24b825704e20e74006866506de11fc0ef865b081e050433b813b0f1506260528687001a199405b80bb0c3619dc24b848108fe0f9418d865b006204ec1ab878c830b0d34187417b82d2068c0bb416d840603ec11286830cee196c0e2813b03a9029605285bc82871fb40a1414988a2033e1208148814b003433282410b0e161406780f502da1a6c0bd837f069a1f240378067042211440578693003e01440528427029305242758269046a08cc0bb81d702e301742664149899613740a440a58482067c0d08673010e02941738695070e0b241cf852b09ba015c0ec817105a905ee06780b70d2d05be16482d482db1254067800d01ea1f240e880b700de042e23f81510901033e006861b02561a6c067861b043201bc24a861b08fe1204085869702a20d4c0ef879b0f4a028c1b583910755042e085831b0d320eb41a480a30f3d05461f2845b02970f2c216414982ee08dc0eb413f87ca013a09ec4a50aa104560d2879a819f06b432d40cb84a2032a006c00d00da16f2066c07b061e0dcc1cf400d82be00340c2404b85921c5a024c20f02d9011e1f3814a801b0524066815100da05140bd80b70bfe114403885fd070615bc2b9817f004608fc2b8856d0492045406782390392071c0b7834106ba043c300838d0602084418785190a3e012425282cd0596) (ReplayFast.packedGroup 6 0x5200ec0130039012e009804a8117004c04540b1802602c2067c013029101f6009807c8173004c0f640b38026038204cc013019d024600980b28103004c06b401f8026020200dc01f0027004c3eb801b04c20244135806d0371024609981bf07920f041e9813904c202e201fc03f03f9011603282d70089023e0a9817480bb1f5c04c403b872e00de12b8497006e024200ec49502c5004e09b8139047a04cc00e858f003a004c01d806d00b900ee00e813300260f3c1e483c104ba09e4036806f085a00ec20587988077120c1e083d303ea00ec114405d8356162a00ec13300260f3c1e083d300ba01b4037842d090607d422d80b7045d006e00983cf07820072009c7d704ae004c09a826e802704d42b085690fae004c00d849502ea098412e848104f615940c0856701da15740d2808e840b08140e2820c84fb077c114427b87820f4c05a803a84f3082c2c6426f8ac215d4094856884d301e421882eb0eb5097e2188100826b098c3eb413384ae1f5a02ec133026a01741e483c1081508d62798177046a09a20a6c2eb0299087e17685aa842f0bb4179864c83f7170417485be83ef0b4c1bb830c82ff06842a64037806e123a04bc46708ca025a0bcc3930932095c2474015872a209400a812082eb125423f41638726123c01b849082b3014c00f4099872a2094090806180c2005201bc4030902105c04c4029839600a41f58482802b005401b408b802a022a058c0150161052600a817480fb005403e40b9802a02e2070c0150291035e00a817e819f005407040b3802a02ca040c0150101026600a87ee812f00541ea401f802a007a02dc13b0131012e00a8096809308fc0244015802a033c02540198a3a142a00ac04b002a0a0c00c805b01ad048e1cc812282af0e4c245404b802a0a0c00c81f7009504261cd8090818f0d141cf401582be0052052c21f03a5024624b8522802b0f341df827904be0b7400a405d812201740b181570f2501763cc81590f21016e084817907360292015c2570919005601580150212095c24b8285018e1232015c217003209ec0fb81fa802b09bc00a828904fa017200ac05b002a00ac13dc06f04f509f610b82f5003109ee1e683bf04f310b412f421782121fc2091c0890245031e1af80fb018d035e06b856a8213085c0378217079a0efc3e8806d090e042210bc283003207dc0fd80b70fa202d4243821708fd09be0fb800c84cf022402c404b84ce012c2bd4267825609ba0fdc563024e157a02ec27b04f201720a2c52b00ae03a206bc1290ac5029606b80a4819f02dc05a821704ce120a00cc27d0032125c2ca401983ee006200ec06f00da042200cc0190b2609942c480b5028a160200cc57704220f341df801d002a0064036806f0b2207ec21681ab084e033c241428b88a21f3a0d3c13b034e1da213ec4810aee099e1e683bf00de01b4216416f85d605ba12fc497090107fe24b8458821310b424040a5878e0f4423580a184c6029202dc10900b60284145826681430a3c13e80a103fd016e12f829f002a016c08482ad05460a7c1e383bf04f6028420687ae8143028412f428f82120a2c13c828f05461eb2147c27b0f6d099e13d82790f4e0a9c3d44109853e0f1c1df827b021210343d94109853e0f1c1df840d002a097c14f827902121ee415087aa84bf09e413d825f0516099c15582b10f4d09fe1cb837c84bf0a7c1e383bf04be10243a8425f877e0f1c14f827b04fe0a8c12f427f877e0f1c14f827908121d1a12fc4090e91048e12f812284fb09f413f83a506f90a2e14f8289878e0efc204428584f209ec15f83c7077e102a141c3930fa1039e1dc80e684ef08742d885fb024a171a116c22d0b9d084e10982770f6a0aa43dd427785560acc3d842138ea61d3c153874a81a304ec10987688117097c1cd8059024203440454275840a09a2139c13b000109c624b800a83f30e340fc407f849a01fa137c1270b05072e16f81ca84cf1eac15287b284b30e041bf871e848f0e041bf860484770d141a686a68473167409385b283970f9c01440a78396029a0adc78b0ea2056c3ca4237868a0d343944231869a0d542ff422d8b9204a42d9422186ae0882112c355069a1c62111c34d0d39087610e8127025616ea110c34d0c7908762cd81290b49031e1e883c708d501fe1c680c700fd086e178843c842f0f441df845a827f11fc09f848083e704ec0d48772839b036c0a781fc807702dc22d4017802e073401d417d84c61f5c0f940ff84ae05f41f083df08f900c607f803108f9083611f81d6830306040de419d841a067437e420d8422082438641ff853e0bf20f7c25d03dd067610586f4833707fc1384199844a074a0bac43502e905de1208176811f02fc3af40398336066401c808e82cf059c0ce420787960f0c2354201892e095c0dd827283ff077c23f41f3890207cc20b87f683f7165c2cc801e83f311841808343018e0c9a0fbc39b0fa107d60ef848283e7211c3fb839b080607b20f1c1e30d6a086c320417d88161ffc1fe848c806b05f401a848c83df11a424941ed8fa21fba046c0dd052a0cea045c08d011507ae1cd80d683c7085c10c86248117022c00f41dd8a8213ba03ec07d00d602c6058801e81731f5c05c823c830b091c12286e683070b7417d41798736098c2494175886e0f520b9c37f0309)))) (q (q (ReplayFast.packedGroup 6 0x4d42d0404f809e0262048c091009e16a2048c04f00e6019404885a50b3e0e4c3e58169084e05dc2668175011e061c28e844d0b5a0d041c1830e812306940d18626809f02441c9818703ca125422c82f708fe12041b5845701ce013c0ab832902a902461c98187092a11fc2408151023e115404840998b6202cc04c407b85d60e3c03d40b3892e02ca04cc5b100da16c4320809904ce188c124862d0ca6109c32b82eb0c8218940f1811903ba079a04cc6530c8218c43168241084e05ec265853f0132195a061c09301f21d5a05ec16f0c7502c63d487b905621d32042c5a1034a1692041c089010605240424083817a020c0448017073a125c22c801301660d5c1b480ef000602c43b140bd817a02240a48188817b05240158089010902c606180c10d09020e0a48082813b10bc0b340838112020c042c12b04d5020e05280890256049c0c4802b0d1100f6036809d010a00f403380830192018c05880e28167095c0cd802a813b0214059809c811304ac0a48089017a005c093868f068e0e14331838102fe109c072839e817b095c01b8017017a0d1c093839d092e00ac23f81fb05f61f943dd40bd84ae000c0158037892e066a015c257092e120409781d3006e0a1c064802b047a07c40d6408982be049c03681490b75018605e852e807b022404e4017807a04242d4803d00c2042431c80170252048c30e41098256018401e8017024e1a2409185f281e70bd438a4061807a03cc030818881e7005c0da8164807b052401e40db821206540b24091883210b201ec03b043a00ec06d8217007a18640368611084e06ac0d080e900ae1f6201ec1290712036c00b839704c200ec10e80f300da019c0c6834104420c0c05d809104fe00f423481ad09ca00ca0c6c627084e0e041cf81458a56015c074863a81b7036c01d821c81cb14ac02b818c81b704ac01d812701b60d5c1c0814501c9036e06d852a81cb03941cf418d81d21a2a06dc05700da198c345842701d102f62a08118802f00ec00b4077884e0bcc03b84d102f501ee0d18169049e0b2421881ae80ef0e0403d80770319020e12880830fbe02f204cc2eb0131035606a80da810709444074017802e020a0d0c12b0252187a0a2c0f3024e05120bfc0f3024e05240a2c2f30d11020e041810185da0bcc38e40f38c720ba431d40e5870e0e2434540998862109c04c40ad848205fa041c083002f04a40958149043a01b43098611034205a4120861d002e185c105854d09d6132c21381768107020c072821d00da005e12e839703de005c07980ad06fa029c18180bc8107020c09381010106049c123838102921a2c0368357070e198c1cf8427028904060a486888133068c21d4083848e18bc31d83870c720b24319824b0862020c30c806d00f2189c0b481a30201020e02c883301060262135c1270d11091e12380cd1041096e0a585f2848f016410e4229813e102210dc215081503f621480fc808708ac021421585260ff419d420d872e07ba0fec0790be907d617e87ba807b0c0c19a803d067107b61ff833a83d30e241c385c0809b05ac02640dd81ba035405440eb8852038e0788482803703ac071801a83ab0d342e141bd81ba06f20dfc37f07021a72046c35f0119058e17685c0819b0524066815f043903360af80b700e205240668129071217dc2f982f3032e14ac05a8007015e01a42f0801b08a20e5c0b140cd816e03340b58071029216ec2df85c3016a02bc03485b900360844228839704c2058c11e851f03861294106416381ba0d341bf817306260bfc1408163001906f606a801a837316dc09385a0831316a409385be82f3049c2dc40cd82be033206bc35f0036035c0f440cd8292087405a80cc81db0e1c1748196819b052410e80b700e2091c07681290b8616fc2db85b9047e0d34108845105e603dc27584f1000e0332076c149043a02dc03882470be617dc2f085bb07120d3422880af00d2006c06e839705e6065c295800701da0c3c14082ff0be2058e1af8295066d052e17485f4815301a400d40278152009c24183bd029505661a881d48197109c065414d884e0b5209ec431029904c6213821a822b082c07b40fb86ca0be202ec21508f1016e22681c88007052400140258312016a001c05d0b8a000c2fc81290c1a009424a815c804b171400185f90252183402e81350379000e0af85d5092e000a002c1c9042a04f2001c003016a179402e819f01f612042f6842102e21732001c5c50b5e049409385f90c1a0e4c3f881790932000c0ec8045000a00941be405d80ba058c2f281310bf205641088495030e04d408881150bb9058e05a805d82b204c42fc85af024a01742e241318262056630681650bf204a40a485c482ab02e41be8419090104863e98204823b027c20540df85b600a206dc0dd01a5014e02980d380d6006a04fc3e107be120a023c09f008e120a030c39902aa095403081208097034c06d804a813b021412d811d01be012a042c0850139004e1cd801282a700241cf41499066018402c400587421fc4022800480330b4c00c830c8273079424a811a802b01a41318014826f01dc2a2413584c2007202ec26300b904ce12e801c81db0c441b8831281c302bc025403780da01bc07384808027004c01b403b802600ea030c01300c1035e0098158812f004c04b40158026) (ReplayFast.packedGroup 6 0xe040a4802100a602dc11b808700c21aca043c0370292008405b8001046e014c043810107020e7c2958057000e114418783770299021e1c0842705e6065c295805702de1bea02ac6f90e4202dc12c871f08a20a2c28f84a503921ac2029c38507121a3a025c68d00321a1a010c12900960524010804b0292014c33680010292199c05b80510cd6006400640538096052400086670702052401b8661016e19ac14580070a5603b4334404b8252052402980370b72012c05b80990b85014e0948001015a052402580b700a20e04006801906aa014c04386a280a714bc2a081ab026101460708051016e00a41af805280330e04177828106960154295839f06ea0dcc00c405580ae001c0fb404b8252012a029c08d052a0b0c233811c809700040a485bf0002052401b8679016e1a74108845100aa19d4025805280ab00040a480370cf202dc34e80ad01c201442288223028209040d580e50842120c0118685041a11a40a781cd0cba015407b40238242008a056c0b7025200dc0a48001015a08ec05d86a7013219fa05dc001029206fc01b82f3070a0e7c29580bb070a0e7c29a84f30a56132c12081ab084e1f0408440bb800e015c33e87cf089a120c21080e90cf502b633c869d0d3e06fc228828b0a3e1294029c1c90cb9008e1228274800301bc0a480010ba2008609485b4800301bc05685f505da00dc2f08149073a050405780d300460b4407a81c1045a06a409d800105fa060c16d829f00a61dc43b5873f084a008406240ad80de052409480b70b860dfc01b85b90482058c0f481d5073e0844228852b0a6a137427981d70466042204ec20f034d021e1c380868123054c1874009873e0024145407d8a56096c1cf4037806e0dfc1c080b5012201f405d806f0b5a049c2e14091810602ec327407d816a074403e8034806f00dc05a8091015901f61cd807c812302d403780170106024404e86110c42022430e8385014f0184307409d816a07441338034812304a40938389022e00dc08580b50176189c31c863d084e0bcc0a2819680c3109c1798061073d022600b8345023101ee1ce829f05ea07d201ac07b013a052401b80350252022410e806f0176096431c80bb0c7a0e1417981970a5214ac28a800703f21f3c319844d014e032424140358112032c1a2831f0c1e095c1ce849703fe029401a83690122185a065c345070a087430c806f017606fc30e82f3073e14ac03684cb01961842044c089006f095c01b40898256049c10e806f01121a2203dc12301f202740a4800300da047c0938003033218ac037865100f6195208fc12f0d3e02d408f412f80de000a091c03b01f1047e04486208233020c310410b80de034207cc14901f204640958129021602d4310411982161a3c09380b50c7d0456041863e81e70bcc079410b816a01bc00b40f98292034605a821c813b02740a4867102521b8c05985d8813b02d40a4809d016606e204ec149015a01bc04e80830252184a056c1490439027631780890dd102460a38796810f0ba41cf4085849e058203fc75100bf02c415682b30e8d010603680b300be03d4020405f80be01bc3698723084e01fc05d872b0d6a0e0c39382eb02de04dc08c407f80be190403787230da601fc0a0872705d608bc35a81a9027603bc068407f80561bf203ac079086201fc0c8882680bf01bc0a4807500be0494350407584ca0106037804080bf017c03a81490cdd01d602f826505a2010410c81ab084e090403a853f0a8e132c11a4075884e052404e405f84ca0b44092804080b707e425c807e8097137427580ac80830104391801500961a8403686db03560904133805903d61bc403a8739030a1c440b48431031613542778114809701b402080150db61c8c12480b7016a1cec38280e50212108427586bd09ba02d4241805b0e09010600a808500da024402086d30e1a109c05b80b50e561bf40ce838308a2090c0e281d709c2017c0b7872680831b4c213872704ce1a441c782eb059202dc05a804b01c21cac37e8051010e053c0208383051a05bc283850b09c61474171828b085e083439640f78222056a048c6d30dd605a40d180f90e1a092c07b869101420164396807501221c9a07bc6d301ee1baa07cc6d30dd607ac34880f780f61c9a077c0a30001027635282eb013902160368084818701e409e4085802a0214061409d8232197a042c0ef013a052405a80b70cde038436386df07060e3c12482eb059203dc04284dd09d603e207bc08700a2012c0a78041051a03dc07cc0490d5503de27484eb09c6001c171828b085e0834370409d81de09841338427016a02dc07080f7084e0bac1648249013a067407c8709070605b40f340f9884e06ac072871302e21afa04ec38f0492021c028842703560bac164804b029e010414680f9013a05bc1c181090e110276283851109c6134c04e41098422079a07cc4e909d6138c265809d85c602740bb40ef829203bc33786c10a4202d403c86c7027a08fc28b84f301c503be21380ef00f602d405b80f78d02039435440ef816a02dc37286f301cb06ac0a140e3842203da061c015016a02dc36e87070e7a02660d584270285021636f86c908a20812027c0b5016e042a00ac015003e026200ac099009e00540368495026a057404280c281230e2c16482eb04bd013e04c8091009e)) (q (ReplayFast.packedGroup 6 0x12006c06d092a076409c800c80130074003c017000b001405a814904ee001c0528004800f001c24b803a800f001400380b50045001e00381490059001e0928012800b00140a4801104ed0016003800f00660524016831f000a0d0c1b480230182125c4118762800f009c003803705d602dc011800904a205240168039092e120423f827107ca114c00180c10206009401880cf005203fc0178035038e00aa003c027007202dc0118149005a001c00180c1002a01c401581410052125c0f94015829200b40cf8025049e01e42188085097613544138014800f002401c802900e200ac0a08007081e04741ad821500d6006a006c495090205d41f2801d04ba0e4c21680e7027e00342458329040d00861328020807711fc00481df03a5009601d803f04da063c0da81b104da00ac129819f0082066c2268029040600e409d824300490106136847e807f094c0e7403b802e00c2004c039007600c4014803f00560024021403f807e06a40f081708077057c0158149005a00fc1268165033e00ec013807500050056038802a8003000400a403f800217ba01bc0010c0d00ce000860a805b00042e3402b8002175a014c0010b9d009e0008608804700042d84021816a004200cc38f0031005e0008040802300ac0088021000a000c0878105013e086c00b4021804202bc008809f0012001400187fb0046120c114841101420e5c1ff840101ce1fa406a880501a5008e0088021016e03641144021800a000c1af80af016e004404f80090042120c01181070435008e002800306be044c06a802c80430e5c078845b012e1114046806501a600ca008c0010042043408880b70046011c30182fd0021008e002800306be02bc05b8021021a008c14a80d30052009a011c2c501be0b0a010c0090282070401080010bce00dc2eb402180021b4c37e81c70d69005e114841103d9004603f805301620abc3d5400980120014007c03b00050026004800500060204008800f00e202ac00b82f9044e035a00bc469011a0be2004c013001201c40028003072e005c241842b0852025c3f480cf060a01a407e4017800201340e1808b0b8e09242f38211047e11340eb85cf09ba13ac0244009800202bc05480b701d601c42f385fb0c16114400086090c0e177c0028003014200242e3809305f60a5c21c826880130004108823f000a000c06e81a500a2008c27685ef094211a419d834108f1001605a802b0002179c0008005016e0c7c00481d3092e064c0108111021a046c06c82990426180a002c005011600042fd85c7049202dc000860b08a20d0c00b80490b9d005e0008016800b001401ec0b50055001600280b5007300042f34037813a173a002c1d1000a00ac018c0010bbd001600281d1005712540154005800a000405b860b00a211441a1801789da128402e85ce800b005c00280710401001600b8001016e01c409c872b0da60d0c22880050d6900ae05b847f09020f941c981e501b203c422d80b9088a01140ab4017802e00260af8008802f004c0c380fb03c9004e00085fa8013125c02740018292005c000801301a100060a480010026005c2f081290b71000600b80130292087400080cd000601c405b802b02520d142df85c305e60022015c1490026087402585f70002033403880030be6052c0044013802e057c009802b006200dc0bc4031800200dc2d1402b805600fc0e8802b073a125c0968001006208e401d847f0902000c3f281830072049c1a381630f7500e60008039043e09ca01cc0010b3d00d60b581b1007100ae059849702ca05740dd402785f60b1a00cc0c30946021200bc06f0166005c02c8019025218e40368627084e0e0405e80590032005c094863900aa0bcc1c0838900ae14ac063401780320164030805f036e06d401b802b002e187430880670c1d005e0db803700b2005c00c803504aa06d40db803d0136028c0138095047a208c03180c907760f0c10384830456102c18d87a280bf018400c805900be06cc01b82670c3a1844307861500cf0bcc09d814101dd0186030826700b200640368611002e18841c2861d07020224053406182ca017e02c80190292184c015861900da08fc30880190c3a022403b402b8056052430a405980da000202ac0170229014e1a0805e80a308fc071403f81b6016201ac217002900ae0e88034803303d4041400d82aa122a003c13b03b61e3a000c0b7001a001c0008037073a008411880190bfd00360068007000200dc1ce8021892e074c0c984810222043406c81cb03060474163400986fe0e14004400d829200340008007069a00661ce803b06ce125c03d4007800200dc0154001816e00fc01080010d9a052433186cf07120bcc0cb852b000e0084000803f0d9a0e0401b86c30292174414580190da20144006404b869a17da01fc03f004202dc2fb834d0002008401f8149016e00dc0398065009617dc2f9838104fe0bfc2dd83890bc211441798090809717dc2f983810006014c11b85e10516001c03e403f807e01540108001029202dc0288225001a012c00c838907020bbc1cf852b00ae109c0748724807f0154010800102921a241c480b700a2019c070800d037a00dc37c871f08a2089412c80f3072e0e7c295852d000e12840b9847502b20bfc22e820304120cfc01f870a80ab00dc000802100aa) (q (ReplayFast.packedGroup 2 0x24007800d04ba098400980050902060413e879a802706942db40078272001a008c08f000d003e0ba8006801b1254003400b803e001a002c00d002d000e002800b0006007409a813304c6176c2f485bb03fa016a005c005092a002c2f4803d02fa00742d285bb04c202fc2ed800f0be600642fa400f8272) (ReplayFast.packedGroup 1 0x2c0028001000600442fb4001800200140104001800e000409280050292001c000821904ca)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok13699 : (runProg 6 (evenMask 217) (s13699,get4 s13699 0) p13699).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1479 := (m.upC 28 0 [24, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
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
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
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
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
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
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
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
  have Z2734 := (m.sepC 53 (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  intro h8 h16 h52 h56 h60 h64 h78 h80 h84 h103 h120 h124 h126 h127
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u29 := Z1466
  have u93 := Z1467
  have u94 := (R u126 (R u93 (R u78 Z1536 78) 93) 126)
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u126 (R u109 (R u78 Z2365 78) 109) 126)
  have u49 := Z2488
  have u113 := Z2489
  have u125 := (R u126 (R u109 (R u93 Z3141 93) 109) 126)
  have u63 := (R u127 Z3211 127)
  have u77 := (R u109 (R u93 (R u78 Z654 78) 93) 109)
  have u74 := (R (R (R (R u78 (R Z720 u77 77) 78) u80 80) u94 94) u110 110)
  have u70 := (R (R (R (R u78 (R Z721 u77 77) 78) u80 80) u94 94) u110 110)
  have u66 := (R u74 (R u70 (R u65 Z66 65) 70) 74)
  have u6 := (R u70 Z247 70)
  have u10 := (R u74 Z459 74)
  have good : Claims4 f s13699 := ⟨⟨⟨⟨⟨(R u1 Z3 1),Z1412,(R u113 Z2605 113),(R Z4862 u8 8)⟩,⟨(R Z325 u8 8),Z1723,(R u126 (R (R (R Z3208 u94 94) u110 110) u125 125) 126),Z5242⟩,⟨(R u16 Z583 16),(R u45 Z2084 45),Z3647,Z5610⟩,⟨(R u70 Z1137 70),(R u45 Z2331 45),Z4104,Z7541⟩⟩,⟨⟨(R u1 Z39 1),Z1442,Z2734,Z4931⟩,⟨(R u70 Z392 70),Z1819,Z3333,Z5280⟩,⟨(R (R Z773 u77 77) u80 80),Z2197,Z3716,Z5719⟩,⟨Z1203,Z2466,(R Z4737 u8 8),Z7705⟩⟩,⟨⟨Z139,(R u29 Z1502 29),(R u49 Z2895 49),Z5007⟩,⟨Z519,Z1866,Z3498,Z5426⟩,⟨(R (R Z930 u66 66) u84 84),Z2242,Z3829,Z6798⟩,⟨(R (R Z1253 u84 84) u120 120),(R u113 Z2510 113),(R (R Z4776 u8 8) u103 103),(R (R Z1253 u84 84) u120 120)⟩⟩,⟨⟨(R u70 (R u65 Z221 65) 70),(R u127 (R u93 Z1594 93) 127),(R u60 Z3009 60),Z5209⟩,⟨Z551,Z1996,Z3568,Z5494⟩,⟨Z997,Z2279,(R Z3982 u8 8),(R Z7352 u64 64)⟩,⟨Z1360,(R u113 Z2550 113),(R Z4827 u8 8),Z1360⟩⟩⟩,⟨⟨⟨(R u1 Z7 1),(R u60 Z1417 60),(R (R Z2675 u120 120) u124 124),(R (R Z4878 u8 8) u103 103)⟩,⟨Z334,(R Z1762 u66 66),(R u127 Z3246 127),Z5259⟩,⟨(R u74 Z595 74),Z2136,Z3672,Z5633⟩,⟨Z1167,(R u45 Z2386 45),Z4236,(R Z7545 u64 64)⟩⟩,⟨⟨(R u1 Z92 1),(R Z1462 u124 124),(R u126 Z2769 126),Z4956⟩,⟨(R u74 (R u65 Z440 65) 74),Z1825,Z3352,Z5293⟩,⟨(R u16 Z787 16),Z2218,Z3758,Z5732⟩,⟨(R u56 Z1214 56),(R (R Z2484 u80 80) u110 110),(R Z4742 u8 8),(R Z7742 u52 52)⟩⟩,⟨⟨(R Z164 u8 8),(R u29 Z1556 29),(R u113 Z2933 113),Z5015⟩,⟨Z533,(R u45 Z1873 45),Z3506,Z5449⟩,⟨Z959,(R u60 Z2252 60),Z3854,(R Z6850 u52 52)⟩,⟨(R u29 Z1261 29),(R u113 Z2514 113),(R (R Z4788 u8 8) u84 84),(R u29 Z1261 29)⟩⟩,⟨⟨(R u78 (R u70 Z281 70) 78),(R Z1628 u64 64),(R u127 Z3044 127),(R Z5214 u103 103)⟩,⟨Z557,Z2032,Z3614,Z5533⟩,⟨(R u29 Z1044 29),(R Z2291 u124 124),(R Z4006 u8 8),Z7501⟩,⟨Z1389,(R u113 Z2555 113),(R Z4838 u8 8),Z1389⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u60 Z1426 60),(R (R (R Z2680 u84 84) u120 120) u124 124),Z4922⟩,⟨(R Z349 u103 103),Z1789,(R u127 (R Z3261 u125 125) 127),Z5263⟩,⟨(R u74 Z607 74),(R Z2160 u10 10),Z3679,Z5675⟩,⟨Z1181,(R u109 Z2409 109),Z4352,(R Z7572 u52 52)⟩⟩,⟨⟨(R u65 Z116 65),(R u29 Z1470 29),(R u56 Z2797 56),Z4974⟩,⟨(R u78 (R u74 Z491 74) 78),Z1833,Z3382,(R Z5364 u84 84)⟩,⟨(R u49 (R u1 Z846 1) 49),Z2233,Z3762,Z5756⟩,⟨Z1229,(R u49 Z2492 49),(R Z4746 u8 8),(R Z7775 u64 64)⟩⟩,⟨⟨Z172,(R u93 Z1580 93),(R u60 Z2962 60),Z5023⟩,⟨Z539,Z1924,Z3533,Z5458⟩,⟨(R Z984 u84 84),(R u60 Z2256 60),Z3864,(R Z6863 u52 52)⟩,⟨Z1307,(R u113 Z2518 113),(R Z4802 u8 8),Z1307⟩⟩,⟨⟨(R u78 (R u70 Z293 70) 78),(R (R Z1655 u80 80) u94 94),(R u60 Z3062 60),Z5222⟩,⟨Z562,(R u56 Z2042 56),Z3618,Z5554⟩,⟨Z1108,(R u45 Z2298 45),(R Z4011 u8 8),Z7507⟩,⟨Z1393,(R u49 Z2587 49),(R Z4849 u8 8),Z1393⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u60 Z1432 60),(R u113 Z2713 113),Z4926⟩,⟨(R u70 Z380 70),(R Z1812 u103 103),(R u127 Z3300 127),Z5271⟩,⟨(R u16 Z729 16),(R u74 Z2177 74),Z3707,Z5710⟩,⟨Z1196,(R u109 Z2421 109),Z4604,(R Z7637 u52 52)⟩⟩,⟨⟨(R u65 Z126 65),(R u29 Z1479 29),(R (R Z2836 u103 103) u120 120),Z5003⟩,⟨(R u74 Z501 74),Z1854,Z3463,(R Z5375 u84 84)⟩,⟨(R u113 (R u65 Z876 65) 113),Z2238,Z3773,(R Z5791 u103 103)⟩,⟨(R (R Z1249 u84 84) u120 120),(R u113 Z2506 113),(R Z4771 u8 8),(R Z7797 u52 52)⟩⟩,⟨⟨(R Z189 u66 66),(R u93 Z1590 93),(R u126 Z2991 126),(R Z5195 u84 84)⟩,⟨Z545,(R u70 Z1957 70),Z3543,Z5468⟩,⟨Z991,Z2269,Z3881,(R Z7127 u64 64)⟩,⟨(R Z1333 u10 10),(R u49 Z2527 49),(R Z4813 u8 8),(R Z1333 u10 10)⟩⟩,⟨⟨Z320,(R u113 (R u65 Z1695 65) 113),(R (R u60 (R Z3078 u52 52) 60) u64 64),Z5238⟩,⟨(R u16 Z572 16),(R (R Z2079 u103 103) u120 120),Z3639,Z5599⟩,⟨(R Z1121 u6 6),(R u45 Z2312 45),Z4056,Z7523⟩,⟨Z1404,(R u49 Z2591 49),(R Z4853 u8 8),Z1404⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z4 1),Z1413,(R u113 Z2612 113),(R Z4863 u8 8)⟩,⟨Z328,Z1735,(R u126 (R (R (R Z3209 u94 94) u110 110) u125 125) 126),Z5248⟩,⟨Z585,(R u109 Z2110 109),Z3649,Z5612⟩,⟨(R u70 Z1140 70),(R u45 Z2334 45),Z4212,Z7542⟩⟩,⟨⟨Z88,Z1445,(R u56 Z2738 56),Z4932⟩,⟨(R u70 Z395 70),Z1820,Z3335,(R Z5285 u103 103)⟩,⟨(R (R Z774 u77 77) u80 80),Z2198,Z3719,Z5720⟩,⟨(R u56 Z1205 56),Z2467,(R Z4738 u8 8),(R Z7706 u52 52)⟩⟩,⟨⟨Z141,(R u29 Z1505 29),(R u113 Z2921 113),Z5012⟩,⟨Z522,Z1868,Z3500,Z5432⟩,⟨(R Z931 u84 84),(R u60 Z2245 60),Z3830,(R Z6833 u52 52)⟩,⟨Z1254,(R u113 Z2511 113),(R Z4777 u8 8),Z1254⟩⟩,⟨⟨(R u70 (R u65 Z226 65) 70),(R u127 (R u93 Z1595 93) 127),(R Z3025 u63 63),Z5211⟩,⟨Z554,Z1998,Z3570,Z5510⟩,⟨Z1000,Z2281,(R Z3984 u8 8),(R Z7382 u64 64)⟩,⟨Z1368,(R u113 Z2551 113),(R Z4828 u8 8),Z1368⟩⟩⟩,⟨⟨⟨(R u1 Z12 1),(R u60 Z1420 60),(R (R (R Z2676 u84 84) u120 120) u124 124),(R Z4884 u8 8)⟩,⟨Z340,(R Z1763 u66 66),(R u127 (R Z3258 u125 125) 127),(R Z5260 u103 103)⟩,⟨Z601,Z2150,Z3674,Z5654⟩,⟨Z1172,(R u45 Z2393 45),(R Z4254 u84 84),(R Z7546 u52 52)⟩⟩,⟨⟨(R u1 Z101 1),(R (R Z1463 u84 84) u124 124),(R u126 Z2778 126),Z4960⟩,⟨(R u74 (R u65 Z441 65) 74),Z1827,Z3353,(R Z5322 u84 84)⟩,⟨(R u16 Z796 16),Z2219,Z3759,Z5733⟩,⟨(R u56 Z1216 56),(R (R Z2485 u80 80) u110 110),(R (R Z4743 u8 8) u103 103),(R Z7748 u52 52)⟩⟩,⟨⟨Z165,(R u29 Z1564 29),(R u113 Z2934 113),Z5016⟩,⟨Z534,(R u45 Z1879 45),Z3528,Z5454⟩,⟨Z960,Z2253,Z3856,(R Z6855 u64 64)⟩,⟨(R u93 Z1281 93),(R u113 Z2515 113),(R (R Z4789 u8 8) u84 84),(R u93 Z1281 93)⟩⟩,⟨⟨(R u78 (R u70 Z282 70) 78),Z1641,(R Z3049 u124 124),Z5215⟩,⟨Z558,(R u56 Z2033 56),Z3615,Z5537⟩,⟨(R u93 Z1070 93),(R Z2292 u124 124),(R Z4008 u8 8),Z7502⟩,⟨Z1390,(R u113 Z2556 113),(R Z4839 u8 8),Z1390⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1427,Z2681,Z4923⟩,⟨(R Z350 u103 103),Z1799,(R u127 (R Z3263 u125 125) 127),Z5268⟩,⟨(R Z616 u80 80),(R Z2162 u10 10),Z3680,Z5688⟩,⟨Z1183,(R u127 (R u109 Z2411 109) 127),Z4452,(R Z7582 u52 52)⟩⟩,⟨⟨(R u65 Z117 65),(R u29 Z1473 29),Z2803,Z4991⟩,⟨(R u78 (R u74 Z492 74) 78),Z1836,Z3385,(R Z5366 u84 84)⟩,⟨(R u113 (R u65 Z866 65) 113),Z2235,Z3763,(R Z5763 u103 103)⟩,⟨Z1230,(R u49 Z2493 49),(R (R Z4768 u8 8) u84 84),(R Z7776 u52 52)⟩⟩,⟨⟨Z176,(R u93 Z1581 93),(R u126 Z2978 126),Z5024⟩,⟨Z541,(R Z1946 u6 6),Z3534,Z5459⟩,⟨(R Z985 u84 84),(R u60 Z2258 60),Z3866,(R Z6868 u64 64)⟩,⟨(R Z1328 u10 10),(R u113 Z2519 113),(R Z4803 u8 8),(R Z1328 u10 10)⟩⟩,⟨⟨(R u70 (R Z296 u66 66) 70),(R (R Z1656 u80 80) u94 94),(R u60 Z3068 60),Z5225⟩,⟨Z563,(R u56 Z2044 56),Z3619,Z5567⟩,⟨Z1117,(R u45 Z2302 45),(R Z4012 u8 8),(R Z7511 u64 64)⟩,⟨Z1394,(R u49 Z2588 49),(R Z4850 u8 8),Z1394⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u60 Z1433 60),(R u113 Z2714 113),Z4927⟩,⟨(R u70 Z382 70),(R Z1814 u103 103),Z3319,Z5272⟩,⟨Z750,(R u74 Z2178 74),Z3708,Z5712⟩,⟨Z1198,(R u127 (R u109 Z2424 109) 127),(R Z4734 u8 8),(R Z7642 u64 64)⟩⟩,⟨⟨(R u65 Z128 65),(R u93 Z1489 93),(R (R u56 Z2864 56) u64 64),(R Z5004 u103 103)⟩,⟨(R u78 (R u74 Z504 74) 78),Z1858,Z3464,(R Z5377 u84 84)⟩,⟨Z894,Z2239,Z3774,Z5797⟩,⟨(R (R Z1250 u84 84) u120 120),(R u113 Z2507 113),(R Z4773 u8 8),(R Z7802 u64 64)⟩⟩,⟨⟨(R (R Z190 u66 66) u84 84),(R u93 Z1591 93),(R Z2996 u124 124),(R Z5198 u84 84)⟩,⟨Z546,(R u70 Z1963 70),Z3550,Z5476⟩,⟨Z992,Z2270,Z3946,Z7148⟩,⟨(R u74 Z1336 74),(R u49 Z2528 49),(R Z4815 u8 8),(R u74 Z1336 74)⟩⟩,⟨⟨(R Z321 u8 8),(R u113 (R u65 Z1701 65) 113),(R u126 Z3195 126),(R Z5239 u103 103)⟩,⟨Z573,(R (R Z2080 u103 103) u120 120),Z3642,(R Z5600 u103 103)⟩,⟨(R u70 Z1124 70),(R u109 Z2318 109),Z4080,Z7531⟩,⟨Z1406,(R u113 Z2602 113),(R Z4854 u8 8),Z1406⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),Z1414,(R u113 Z2614 113),(R Z4869 u8 8)⟩,⟨Z331,Z1736,(R u127 Z3242 127),Z5249⟩,⟨(R u74 Z593 74),(R u109 Z2121 109),Z3651,Z5620⟩,⟨Z1148,(R u45 Z2383 45),Z4214,Z7543⟩⟩,⟨⟨(R u1 Z90 1),Z1451,(R u56 Z2747 56),(R Z4947 u84 84)⟩,⟨(R Z404 u80 80),Z1822,Z3339,(R Z5287 u103 103)⟩,⟨(R u16 Z783 16),Z2209,Z3733,(R Z5725 u103 103)⟩,⟨(R u56 Z1210 56),Z2469,(R Z4740 u8 8),(R Z7717 u64 64)⟩⟩,⟨⟨Z155,(R u29 Z1554 29),(R u113 Z2927 113),(R Z5013 u103 103)⟩,⟨Z525,Z1869,Z3501,Z5433⟩,⟨(R (R Z932 u66 66) u84 84),(R u60 Z2248 60),Z3831,Z6836⟩,⟨(R u29 Z1255 29),(R u113 Z2512 113),(R Z4778 u8 8),(R u29 Z1255 29)⟩⟩,⟨⟨(R u70 (R u65 Z227 65) 70),Z1606,(R u127 Z3037 127),Z5212⟩,⟨Z555,Z2001,Z3586,Z5516⟩,⟨Z1006,Z2286,(R Z3994 u8 8),Z7493⟩,⟨Z1369,(R u113 Z2553 113),(R Z4832 u8 8),Z1369⟩⟩⟩,⟨⟨⟨(R u1 Z18 1),(R u60 Z1422 60),(R (R Z2678 u84 84) u124 124),(R Z4889 u8 8)⟩,⟨Z343,Z1765,(R u127 (R Z3259 u125 125) 127),Z5261⟩,⟨(R u74 Z605 74),(R Z2158 u10 10),Z3675,Z5658⟩,⟨Z1178,(R u45 Z2395 45),(R Z4266 u84 84),(R Z7551 u64 64)⟩⟩,⟨⟨(R u1 Z104 1),(R (R Z1464 u84 84) u124 124),(R Z2783 u120 120),Z4961⟩,⟨(R u65 Z447 65),Z1829,Z3357,(R Z5353 u84 84)⟩,⟨(R u16 (R (R Z799 u8 8) u14 14) 16),Z2221,Z3760,Z5738⟩,⟨(R u56 Z1219 56),(R (R Z2487 u80 80) u110 110),(R Z4744 u8 8),(R (R Z7758 u52 52) u64 64)⟩⟩,⟨⟨(R Z166 u8 8),(R u29 Z1565 29),Z2946,(R Z5021 u103 103)⟩,⟨Z536,(R u45 Z1880 45),Z3530,Z5455⟩,⟨Z962,(R u60 Z2254 60),Z3860,(R Z6857 u52 52)⟩,⟨(R u93 Z1292 93),(R u113 Z2516 113),(R (R Z4793 u8 8) u84 84),(R u93 Z1292 93)⟩⟩,⟨⟨(R u78 (R u70 Z287 70) 78),Z1650,(R u60 Z3055 60),Z5216⟩,⟨Z559,(R u56 Z2038 56),Z3616,Z5544⟩,⟨(R u93 Z1083 93),(R Z2293 u124 124),(R Z4009 u8 8),Z7504⟩,⟨Z1391,(R u113 Z2557 113),(R Z4843 u8 8),Z1391⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u60 Z1428 60),(R u49 Z2682 49),Z4924⟩,⟨(R Z351 u103 103),Z1800,(R u127 (R u126 Z3293 126) 127),(R Z5269 u103 103)⟩,⟨(R u45 (R u29 Z634 29) 45),Z2165,Z3684,Z5708⟩,⟨Z1184,(R u109 Z2412 109),Z4536,(R Z7612 u52 52)⟩⟩,⟨⟨(R u65 Z118 65),(R u29 Z1474 29),(R u127 Z2828 127),Z4992⟩,⟨(R u78 (R u74 Z497 74) 78),Z1847,Z3422,(R Z5368 u84 84)⟩,⟨(R u113 (R u65 Z872 65) 113),Z2236,Z3764,Z5768⟩,⟨Z1235,(R u49 Z2497 49),(R Z4769 u8 8),(R Z7781 u64 64)⟩⟩,⟨⟨Z185,(R u93 Z1582 93),(R u126 Z2989 126),(R Z5030 u103 103)⟩,⟨Z542,(R Z1948 u6 6),Z3540,Z5464⟩,⟨(R Z986 u84 84),(R u60 Z2259 60),Z3868,Z7087⟩,⟨Z1329,(R u113 Z2521 113),(R Z4807 u8 8),Z1329⟩⟩,⟨⟨Z300,(R u49 (R u1 Z1669 1) 49),(R (R u60 (R Z3073 u52 52) 60) u64 64),Z5226⟩,⟨Z565,(R u56 Z2047 56),Z3620,Z5593⟩,⟨(R Z1118 u6 6),(R u45 Z2303 45),(R Z4030 u8 8),Z7514⟩,⟨Z1395,(R u49 Z2589 49),(R (R Z4851 u8 8) u103 103),Z1395⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1434,(R u113 Z2719 113),Z4928⟩,⟨(R u70 Z383 70),Z1815,Z3320,Z5278⟩,⟨(R (R Z771 u77 77) u80 80),(R u74 Z2182 74),Z3710,(R Z5717 u103 103)⟩,⟨Z1200,Z2435,(R (R Z4735 u8 8) u84 84),(R Z7667 u52 52)⟩⟩,⟨⟨(R u65 Z129 65),(R (R (R u93 (R Z1499 u77 77) 93) u94 94) u125 125),(R (R u56 (R Z2866 u52 52) 56) u64 64),Z5005⟩,⟨(R u74 (R Z509 u66 66) 74),Z1864,Z3465,(R Z5385 u84 84)⟩,⟨Z897,Z2240,Z3823,(R Z5818 u103 103)⟩,⟨(R Z1251 u120 120),(R u113 Z2508 113),(R Z4774 u8 8),(R Z7806 u52 52)⟩⟩,⟨⟨(R (R Z191 u66 66) u84 84),(R u127 (R u93 Z1592 93) 127),Z2999,(R Z5199 u84 84)⟩,⟨Z547,(R u70 Z1966 70),Z3564,(R Z5483 u103 103)⟩,⟨Z994,Z2275,(R Z3974 u8 8),Z7312⟩,⟨(R u74 Z1343 74),(R u49 Z2530 49),(R Z4820 u8 8),(R u74 Z1343 74)⟩⟩,⟨⟨(R Z322 u8 8),(R u113 (R u65 Z1704 65) 113),(R u126 (R (R Z3206 u94 94) u125 125) 126),Z5240⟩,⟨Z574,(R (R Z2081 u103 103) u120 120),Z3644,Z5603⟩,⟨Z1125,(R (R (R u109 (R Z2328 u77 77) 109) u110 110) u125 125),Z4082,Z7539⟩,⟨Z1410,(R u113 Z2603 113),(R Z4859 u8 8),Z1410⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z6 1),Z1415,(R u113 Z2616 113),(R Z4871 u8 8)⟩,⟨Z332,(R Z1761 u66 66),(R u127 Z3245 127),Z5258⟩,⟨(R u74 Z594 74),Z2133,Z3671,(R Z5627 u103 103)⟩,⟨Z1154,(R u45 Z2384 45),Z4216,Z7544⟩⟩,⟨⟨(R u1 Z91 1),(R (R Z1461 u84 84) u124 124),(R u56 Z2750 56),Z4955⟩,⟨(R u74 (R u65 Z434 65) 74),Z1823,Z3351,Z5292⟩,⟨(R u16 Z784 16),Z2212,Z3756,(R Z5727 u103 103)⟩,⟨Z1212,(R (R Z2483 u80 80) u110 110),(R Z4741 u8 8),(R Z7735 u52 52)⟩⟩,⟨⟨(R Z163 u8 8),(R u29 Z1555 29),(R u113 Z2928 113),Z5014⟩,⟨Z531,Z1870,Z3505,Z5438⟩,⟨Z941,Z2249,Z3832,(R Z6842 u52 52)⟩,⟨(R u29 Z1260 29),(R u113 Z2513 113),(R Z4779 u8 8),(R u29 Z1260 29)⟩⟩,⟨⟨(R u78 (R u70 Z275 70) 78),(R u16 Z1623 16),(R u127 Z3042 127),Z5213⟩,⟨Z556,Z2030,Z3613,Z5527⟩,⟨Z1042,(R Z2289 u124 124),(R Z4002 u8 8),(R Z7495 u52 52)⟩,⟨Z1380,(R u113 Z2554 113),(R Z4833 u8 8),Z1380⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z1424,(R (R (R Z2679 u84 84) u120 120) u124 124),(R Z4921 u84 84)⟩,⟨(R Z348 u103 103),Z1788,(R u127 (R Z3260 u125 125) 127),Z5262⟩,⟨(R u74 Z606 74),(R Z2159 u10 10),Z3677,Z5663⟩,⟨Z1180,(R u45 Z2397 45),(R Z4270 u84 84),(R (R Z7556 u52 52) u64 64)⟩⟩,⟨⟨(R u65 Z115 65),(R (R Z1465 u84 84) u124 124),Z2787,Z4968⟩,⟨(R u78 (R u74 Z486 74) 78),Z1831,Z3359,(R Z5363 u84 84)⟩,⟨(R u16 (R Z802 u8 8) 16),Z2225,Z3761,Z5754⟩,⟨(R Z1222 u8 8),(R u49 Z2490 49),(R Z4745 u8 8),(R Z7770 u52 52)⟩⟩,⟨⟨(R Z167 u8 8),(R u29 Z1567 29),(R u60 Z2950 60),Z5022⟩,⟨Z537,(R Z1920 u103 103),Z3531,Z5457⟩,⟨Z979,Z2255,Z3861,(R Z6862 u64 64)⟩,⟨Z1304,(R u113 Z2517 113),(R (R Z4794 u8 8) u84 84),Z1304⟩⟩,⟨⟨(R u78 (R u70 Z288 70) 78),(R (R Z1653 u80 80) u94 94),(R u60 Z3056 60),Z5217⟩,⟨Z561,Z2041,Z3617,Z5546⟩,⟨Z1091,(R Z2294 u124 124),(R Z4010 u8 8),(R Z7506 u52 52)⟩,⟨Z1392,Z2575,(R Z4844 u8 8),Z1392⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u60 Z1431 60),(R u113 Z2708 113),Z4925⟩,⟨(R Z352 u103 103),Z1811,(R u127 (R u126 Z3294 126) 127),Z5270⟩,⟨Z724,(R u74 Z2166 74),Z3688,(R Z5709 u103 103)⟩,⟨Z1187,(R u127 (R u109 Z2420 109) 127),Z4602,(R Z7617 u64 64)⟩⟩,⟨⟨(R u65 Z125 65),(R u29 Z1477 29),(R u127 Z2831 127),Z5002⟩,⟨(R u78 (R u74 Z498 74) 78),Z1852,Z3427,(R Z5373 u84 84)⟩,⟨(R u113 (R u65 Z875 65) 113),Z2237,Z3767,Z5769⟩,⟨Z1241,(R u49 Z2505 49),(R Z4770 u8 8),(R (R Z7786 u52 52) u64 64)⟩⟩,⟨⟨(R (R Z188 u66 66) u84 84),(R u127 (R u93 Z1583 93) 127),(R u126 Z2990 126),(R Z5031 u103 103)⟩,⟨Z544,(R u70 Z1954 70),Z3542,Z5466⟩,⟨Z990,(R u60 Z2261 60),Z3875,(R Z7117 u64 64)⟩,⟨(R Z1330 u10 10),Z2522,(R Z4808 u8 8),(R Z1330 u10 10)⟩⟩,⟨⟨Z315,(R u49 (R u1 Z1675 1) 49),(R (R u60 Z3075 60) u64 64),Z5237⟩,⟨(R u16 Z570 16),Z2074,Z3633,Z5598⟩,⟨(R Z1119 u6 6),(R u45 Z2306 45),(R Z4032 u8 8),(R Z7516 u52 52)⟩,⟨Z1396,(R u49 Z2590 49),(R Z4852 u8 8),Z1396⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),Z1440,(R u113 Z2720 113),(R Z4929 u103 103)⟩,⟨(R u70 Z391 70),Z1818,Z3327,Z5279⟩,⟨(R (R Z772 u77 77) u80 80),Z2189,Z3715,Z5718⟩,⟨Z1201,(R Z2456 u64 64),(R Z4736 u8 8),(R Z7672 u64 64)⟩⟩,⟨⟨(R u65 Z130 65),(R u29 Z1501 29),Z2893,Z5006⟩,⟨Z518,Z1865,Z3471,(R Z5398 u84 84)⟩,⟨Z898,Z2241,Z3827,Z6794⟩,⟨(R (R Z1252 u84 84) u120 120),(R u113 Z2509 113),(R Z4775 u8 8),(R (R Z7807 u52 52) u64 64)⟩⟩,⟨⟨Z194,(R u93 Z1593 93),(R u60 Z3002 60),(R Z5203 u84 84)⟩,⟨Z550,(R u70 Z1969 70),Z3566,Z5489⟩,⟨Z995,Z2277,(R Z3976 u8 8),(R Z7342 u64 64)⟩,⟨(R u74 Z1349 74),(R u113 Z2549 113),(R Z4821 u8 8),(R u74 Z1349 74)⟩⟩,⟨⟨(R Z323 u8 8),(R u113 (R u65 Z1705 65) 113),(R u126 (R (R (R Z3207 u94 94) u110 110) u125 125) 126),Z5241⟩,⟨(R u16 Z582 16),Z2083,Z3645,Z5608⟩,⟨(R u70 Z1131 70),(R u45 Z2330 45),Z4084,(R Z7540 u52 52)⟩,⟨Z1411,(R u113 Z2604 113),(R Z4861 u8 8),Z1411⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p13699 ok13699)
