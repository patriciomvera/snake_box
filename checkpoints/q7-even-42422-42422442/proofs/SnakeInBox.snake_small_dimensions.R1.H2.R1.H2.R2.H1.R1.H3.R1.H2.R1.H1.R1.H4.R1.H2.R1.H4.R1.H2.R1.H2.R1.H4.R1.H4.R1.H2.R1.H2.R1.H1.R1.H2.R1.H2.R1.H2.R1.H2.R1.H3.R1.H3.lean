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
private def s37360 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3178789) (lf 9002839867066505691184) (lf 57349)) (node (lf 221195) (lf 1135014320024813612) (lf 221195) (lf 221195)) (node (lf 12953559221) (lf 8264916051025648255006) (lf 12953559221) (lf 12953559221)) (node (lf 119311307448473) (lf 1135030264822464608) (lf 119311307448473) (lf 119311307448473))) (node (node (lf 1122313) (lf 3457357) (lf 1153040265822011472) (lf 1122313)) (node (lf 15772016811) (lf 109961364504600) (lf 15772016811) (lf 15772016811)) (node (lf 8412670172895966150788) (lf 13423263798) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 123709890961617) (lf 8707691939896383438856) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 87420906365063) (lf 3219847) (lf 87420906365063) (lf 87420906365063)) (node (lf 97318524526737) (lf 105562780581952) (lf 97318524526737) (lf 97318524526737)) (node (lf 8707800064226900869260) (lf 9298077842039919706156) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7449731119) (lf 8707800029585975410702) (lf 7449731119) (lf 7449731119))) (node (node (lf 47832446984211) (lf 954846689523949592) (lf 47832446984211) (lf 47832446984211)) (node (lf 135802102669491) (lf 8264925054926368129048) (lf 135802102669491) (lf 135802102669491)) (node (lf 117112149942421) (lf 918844287226576948) (lf 117112149942421) (lf 117112149942421)) (node (lf 14020088513050138345532) (lf 9076861016248450646038) (lf 14020088513050138345532) (lf 14020088513050138345532)))) (node (node (node (lf 1597579) (lf 3522861) (lf 9003074054247129382960) (lf 1597579)) (node (lf 122056462221454) (lf 109964048228416) (lf 122056462221454) (lf 122056462221454)) (node (lf 4228243487) (lf 9297969747952281223198) (lf 4228243487) (lf 4228243487)) (node (lf 1007691) (lf 738668406630473742) (lf 1007691) (lf 1007691))) (node (node (lf 900799099506311300) (lf 3490133) (lf 9076897092324469669996) (lf 900799099506311300)) (node (lf 130303739125901) (lf 954849992085504030) (lf 130303739125901) (lf 130303739125901)) (node (lf 114912455614601) (lf 15034024032) (lf 114912455614601) (lf 114912455614601)) (node (lf 1925351) (lf 9003074032256896827400) (lf 1925351) (lf 1925351))) (node (node (lf 114910844559503) (lf 1597584) (lf 114910844559503) (lf 114910844559503)) (node (lf 8929043885775664726162) (lf 138548129792078) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 100949364581849158054887438) (lf 7896017207143898185774) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 1990771) (lf 8707655917696434176020) (lf 1990771) (lf 1990771))) (node (node (lf 100615985488019) (lf 878307491057238046) (lf 100615985488019) (lf 100615985488019)) (node (lf 9076626847213796245654) (lf 9297978751853001097240) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 65426915254343) (lf 9298167918430513791028) (lf 65426915254343) (lf 65426915254343)) (node (lf 140753999085790) (lf 8707655926492527198244) (lf 140753999085790) (lf 140753999085790)))) (node (node (node (lf 10000343173) (lf 3473719) (lf 9002947957855609290808) (lf 10000343173)) (node (lf 1368227) (lf 13423370318) (lf 1368227) (lf 1368227)) (node (lf 11806208975238779568176) (lf 1008916278297755678) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 8389369933) (lf 140751448006736) (lf 8389369933) (lf 8389369933))) (node (node (lf 42334217674763) (lf 3318163) (lf 42334217674763) (lf 42334217674763)) (node (lf 61026184060943) (lf 819749699845537836) (lf 61026184060943) (lf 61026184060943)) (node (lf 13758980235) (lf 7527055302971760164908) (lf 13758980235) (lf 13758980235)) (node (lf 1099008066820014244) (lf 1153011673955860492) (lf 1099008066820014244) (lf 1099008066820014244))) (node (node (lf 12013707411) (lf 13087408206) (lf 12013707411) (lf 12013707411)) (node (lf 101716973740181) (lf 9297870665461944008728) (lf 101716973740181) (lf 101716973740181)) (node (lf 123159329734800) (lf 9298023799943902789678) (lf 123159329734800) (lf 123159329734800)) (node (lf 139104664461493) (lf 6493992586751244533782) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 48929945346069) (lf 1134993975838007326) (lf 48929945346069) (lf 48929945346069)) (node (lf 101717107974297) (lf 7896125281440327368728) (lf 101717107974297) (lf 101717107974297)) (node (lf 122610110881943) (lf 8265105215404137693238) (lf 122610110881943) (lf 122610110881943)) (node (lf 3293443) (lf 1153029267752779812) (lf 3293443) (lf 3293443)))) (node (node (node (lf 2617368583) (lf 3547567) (lf 1153035866970128452) (lf 2617368583)) (node (lf 1324083581831888902) (lf 138546787237955) (lf 1324083581831888902) (lf 1324083581831888902)) (node (lf 1614019) (lf 9298167906335885885470) (lf 1614019) (lf 1614019)) (node (lf 6375989279) (lf 8707538817509052563464) (lf 6375989279) (lf 6375989279))) (node (node (lf 11610988677) (lf 3408241) (lf 11610988677) (lf 11610988677)) (node (lf 105015105872015) (lf 819754097892048948) (lf 105015105872015) (lf 105015105872015)) (node (lf 100344827939107644646129676) (lf 8264961094718503436332) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1941613) (lf 1153003977508569102) (lf 1941613) (lf 1941613))) (node (node (lf 12147925139) (lf 774702703288090648) (lf 12147925139) (lf 12147925139)) (node (lf 9002857885867424759972) (lf 7084324427007554584600) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 64327135158293) (lf 8265096203806836424750) (lf 64327135158293) (lf 64327135158293)) (node (lf 1112522164304265398) (lf 7969822184643240591382) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 101715094462613) (lf 15033172035) (lf 101715094462613) (lf 101715094462613)) (node (lf 1007667) (lf 105563719991326) (lf 1007667) (lf 1007667)) (node (lf 6510288983) (lf 1135012667535769664) (lf 6510288983) (lf 6510288983)) (node (lf 3260685) (lf 9002983975657512042532) (lf 3260685) (lf 3260685))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3326245) (lf 1153029268558086192) (lf 77978150488493595035746308)) (node (lf 14765162636) (lf 1135002771931029550) (lf 14765162636) (lf 14765162636)) (node (lf 12685058221) (lf 7527055295275178770462) (lf 12685058221) (lf 12685058221)) (node (lf 977398781112287384) (lf 9298113888429124780108) (lf 977398781112287384) (lf 977398781112287384))) (node (node (lf 1188963496369373188) (lf 3408207) (lf 1153051260938453072) (lf 1188963496369373188)) (node (lf 26941055131685) (lf 963853892805378072) (lf 26941055131685) (lf 26941055131685)) (node (lf 127008023060679) (lf 123157516910646) (lf 127008023060679) (lf 127008023060679)) (node (lf 1013431976714764496) (lf 7969876220142187741192) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 96217938911367) (lf 3441021) (lf 96217938911367) (lf 96217938911367)) (node (lf 97318457409680) (lf 112163608985676) (lf 97318457409680) (lf 97318457409680)) (node (lf 44535523139655) (lf 7896161321232462676012) (lf 44535523139655) (lf 44535523139655)) (node (lf 16040911023) (lf 6051207677487115059220) (lf 16040911023) (lf 16040911023))) (node (node (lf 84023517438318590189256710) (lf 1008895936929988632) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 101717107859607) (lf 900818891721572376) (lf 101717107859607) (lf 101717107859607)) (node (lf 134704738771141) (lf 1008916279774150708) (lf 134704738771141) (lf 134704738771141)) (node (lf 141304224719037) (lf 1153056754604359702) (lf 141304224719037) (lf 141304224719037)))) (node (node (node (lf 1089541) (lf 3506479) (lf 9076897059339120836656) (lf 1089541)) (node (lf 6509813785) (lf 105558351306816) (lf 6509813785) (lf 6509813785)) (node (lf 1581247) (lf 8264961087021922041886) (lf 1581247) (lf 1581247)) (node (lf 1810643) (lf 140747554906134) (lf 1810643) (lf 1810643))) (node (node (lf 1138699) (lf 3424599) (lf 1138699) (lf 1138699)) (node (lf 130304812916909) (lf 11678122030) (lf 130304812916909) (lf 130304812916909)) (node (lf 119310502109321) (lf 123158993305676) (lf 119310502109321) (lf 119310502109321)) (node (lf 1990891) (lf 6051207673089068548108) (lf 1990891) (lf 1990891))) (node (node (lf 114910844559497) (lf 107214061830190) (lf 114910844559497) (lf 114910844559497)) (node (lf 64325255864371) (lf 86871619387416) (lf 64325255864371) (lf 64325255864371)) (node (lf 53331750412365) (lf 900819992709611566) (lf 53331750412365) (lf 53331750412365)) (node (lf 16443662515) (lf 8707691946493453205524) (lf 16443662515) (lf 16443662515))) (node (node (lf 118208171532423) (lf 918823944785068062) (lf 118208171532423) (lf 118208171532423)) (node (lf 35737953558581) (lf 7822284261949826400280) (lf 35737953558581) (lf 35737953558581)) (node (lf 47834326425623) (lf 8265006136212335362102) (lf 47834326425623) (lf 47834326425623)) (node (lf 135255903944894) (lf 1153018272636338212) (lf 135255903944894) (lf 135255903944894)))) (node (node (node (lf 11074117765) (lf 3309881) (lf 9002983986652628320312) (lf 11074117765)) (node (lf 10773132750418740527108) (lf 138551888470140) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 141300197728441) (lf 7896125284738862252062) (lf 141300197728441) (lf 141300197728441)) (node (lf 1843421) (lf 140753326931995) (lf 1843421) (lf 1843421))) (node (node (lf 1207006484530044932) (lf 3473761) (lf 1207006484530044932) (lf 1207006484530044932)) (node (lf 91277957943850287122169870) (lf 94567664304172) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 44535388921925) (lf 9297942734051098345516) (lf 44535388921925) (lf 44535388921925)) (node (lf 16577781959) (lf 8707691942095406694412) (lf 16577781959) (lf 16577781959))) (node (node (lf 14161436819) (lf 117657408553027) (lf 14161436819) (lf 14161436819)) (node (lf 134702322573461) (lf 100065759117336) (lf 134702322573461) (lf 134702322573461)) (node (lf 5839167571) (lf 963880283097710638) (lf 5839167571) (lf 5839167571)) (node (lf 1135041812513849524) (lf 7674584207470803320854) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 31337759301641) (lf 11678277678) (lf 31337759301641) (lf 31337759301641)) (node (lf 105565532897460) (lf 1008889885857792024) (lf 105565532897460) (lf 105565532897460)) (node (lf 135804116164759) (lf 954873085050912832) (lf 135804116164759) (lf 135804116164759)) (node (lf 3449251) (lf 8781541981979301953572) (lf 3449251) (lf 3449251)))) (node (node (node (lf 4765048839) (lf 3260741) (lf 9076861041537218084932) (lf 4765048839)) (node (lf 1035927981531652258) (lf 1135023667417153620) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 1613893) (lf 117659287601196) (lf 1613893) (lf 1613893)) (node (lf 15101321375) (lf 6789149491433807593480) (lf 15101321375) (lf 15101321375))) (node (node (lf 1171471) (lf 3178869) (lf 1171471) (lf 1171471)) (node (lf 8781505959783715651750) (lf 98965710815284) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 114912724082829) (lf 7822284272944942678060) (lf 114912724082829) (lf 114912724082829)) (node (lf 7315497005) (lf 7231862345302922264590) (lf 7315497005) (lf 7315497005))) (node (node (lf 14295441557) (lf 810731500307120152) (lf 14295441557) (lf 14295441557)) (node (lf 9002857885867424645268) (lf 7822194189957278826520) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 64327672045637) (lf 7084369478396991160372) (lf 64327672045637) (lf 64327672045637)) (node (lf 7986683961) (lf 1153029266813255702) (lf 7986683961) (lf 7986683961))) (node (node (lf 119309428007063) (lf 810742501865848876) (lf 119309428007063) (lf 119309428007063)) (node (lf 1548459) (lf 116558836432926) (lf 1548459) (lf 1548459)) (node (lf 53332287332377) (lf 8265105220901695832128) (lf 53332287332377) (lf 53332287332377)) (node (lf 3244303) (lf 9076861023945032040484) (lf 3244303) (lf 3244303))))) (node (node (node (node (lf 1335429) (lf 3260711) (lf 8707800048277673082928) (lf 1335429)) (node (lf 1302559) (lf 918833285130903604) (lf 1302559) (lf 1302559)) (node (lf 16980091053) (lf 9297942726354516951070) (lf 16980091053) (lf 16980091053)) (node (lf 761939) (lf 1008922871206674510) (lf 761939) (lf 761939))) (node (node (lf 110510650499207) (lf 3539279) (lf 9003074076237361938520) (lf 110510650499207)) (node (lf 59926672416781) (lf 774706006990356510) (lf 59926672416781) (lf 59926672416781)) (node (lf 963880284776317062) (lf 116561118134336) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 1153045214430691536) (lf 8707754990291166740488) (lf 1153045214430691536) (lf 1153045214430691536))) (node (node (lf 783713206245908618) (lf 3383707) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 1466419) (lf 123158725263456) (lf 1466419) (lf 1466419)) (node (lf 61028331806735) (lf 9298122878036193493036) (lf 61028331806735) (lf 61028331806735)) (node (lf 7449976881) (lf 1153003977911222292) (lf 7449976881) (lf 7449976881))) (node (node (lf 100615582834835) (lf 1135014318682636312) (lf 100615582834835) (lf 100615582834835)) (node (lf 135801968418983) (lf 7896017195049270280216) (lf 135801968418983) (lf 135801968418983)) (node (lf 134704470204565) (lf 7896125296833490157620) (lf 134704470204565) (lf 134704470204565)) (node (lf 1153060608667254972) (lf 7674593222366639472676) (lf 1153060608667254972) (lf 1153060608667254972)))) (node (node (node (lf 4630585349) (lf 3375413) (lf 9002893914660080746552) (lf 4630585349)) (node (lf 158336117096472) (lf 1008911876090257472) (lf 158336117096472) (lf 158336117096472)) (node (lf 12819226783) (lf 864777995108745246) (lf 12819226783) (lf 12819226783)) (node (lf 1728715) (lf 1062946276330831899) (lf 1728715) (lf 1728715))) (node (node (lf 9597722763) (lf 3277145) (lf 9597722763) (lf 9597722763)) (node (lf 8707709976289488486564) (lf 13691387980) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 972888033719779464) (lf 117661971955796) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 1990819) (lf 7231862344203410636812) (lf 1990819) (lf 1990819))) (node (node (lf 936845489248256136) (lf 105562780467235) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 64325255864341) (lf 6715326495137909162008) (lf 64325255864341) (lf 64325255864341)) (node (lf 1513262256791076940) (lf 8264961095818015064110) (lf 1513262256791076940) (lf 1513262256791076940)) (node (lf 2007157) (lf 8707754996888236507156) (lf 2007157) (lf 2007157))) (node (node (lf 7895918115861830975622) (lf 107212987547678) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 4362543159) (lf 918844285347528728) (lf 4362543159) (lf 4362543159)) (node (lf 103366625961301253300994070) (lf 1135017069474971702) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 141304224555201) (lf 7969822192339821985828) (lf 141304224555201) (lf 141304224555201)))) (node (node (node (lf 13221798021) (lf 3522875) (lf 1153051259327840312) (lf 13221798021)) (node (lf 125906229502117) (lf 963882476215304259) (lf 125906229502117) (lf 125906229502117)) (node (lf 1153027620231151800) (lf 963857187447881758) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1810637) (lf 6789068426640514777096) (lf 1810637) (lf 1810637))) (node (node (lf 11610988683) (lf 3162467) (lf 11610988683) (lf 11610988683)) (node (lf 105015240155303) (lf 810743600102408238) (lf 105015240155303) (lf 105015240155303)) (node (lf 44535388872717) (lf 810742496161595436) (lf 44535388872717) (lf 44535388872717)) (node (lf 109412288176133265261412394) (lf 7969930265536739541004) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 46732801155093) (lf 138551552508028) (lf 46732801155093) (lf 46732801155093)) (node (lf 101716973625493) (lf 10201186328) (lf 101716973625493) (lf 101716973625493)) (node (lf 16309199059) (lf 7822338317239982850094) (lf 16309199059) (lf 16309199059)) (node (lf 2023543) (lf 9076536757075279380502) (lf 2023543) (lf 2023543))) (node (node (lf 5972893717) (lf 13087801408) (lf 5972893717) (lf 5972893717)) (node (lf 105565532881048) (lf 9298113859841822457880) (lf 105565532881048) (lf 105565532881048)) (node (lf 9076798002144061571222) (lf 918839882334961728) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3178761) (lf 7969930278730879074340) (lf 3178761) (lf 3178761)))) (node (node (node (lf 13355786375) (lf 3211591) (lf 8781587036667273412678) (lf 13355786375)) (node (lf 1400875) (lf 1135030259721961539) (lf 1400875) (lf 1400875)) (node (lf 112713432342661) (lf 123156980039726) (lf 112713432342661) (lf 112713432342661)) (node (lf 1843297) (lf 8707655911099364409352) (lf 1843297) (lf 1843297))) (node (node (lf 43432789794823) (lf 3375481) (lf 43432789794823) (lf 43432789794823)) (node (lf 8781505959233624260750) (lf 109963377770550) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 121510062301381) (lf 918844286689706028) (lf 121510062301381) (lf 121510062301381)) (node (lf 1135037413930598604) (lf 8781388847497343172622) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 14295408773) (lf 864774695835664408) (lf 14295408773) (lf 14295408773)) (node (lf 65424767508503) (lf 6641611576436974796824) (lf 65424767508503) (lf 65424767508503)) (node (lf 102762974726248130400632900) (lf 9297978767246163886132) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 729145) (lf 1153035863883120662) (lf 729145) (lf 729145))) (node (node (lf 119309428007049) (lf 878307491996762156) (lf 119309428007049) (lf 119309428007049)) (node (lf 104466222563498) (lf 6420241643651337650206) (lf 104466222563498) (lf 104466222563498)) (node (lf 123709622509781) (lf 1008918480139583564) (lf 123709622509781) (lf 123709622509781)) (node (lf 3162391) (lf 1153035864956862502) (lf 3162391) (lf 3162391))))) (node (node (node (node (lf 1335431) (lf 3391789) (lf 8707836077074692112432) (lf 1335431)) (node (lf 86441664369572064459407374) (lf 1135006070465912884) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 4362592303) (lf 810734799580200990) (lf 4362592303) (lf 4362592303)) (node (lf 778315) (lf 8265105231896812109908) (lf 778315) (lf 778315))) (node (node (lf 110511187370117) (lf 3375445) (lf 1153055659521900632) (lf 110511187370117)) (node (lf 90673421238059478307651596) (lf 864777999537930270) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 114912455614661) (lf 13691846732) (lf 114912455614661) (lf 114912455614661)) (node (lf 1925349) (lf 9002947931467330224136) (lf 1925349) (lf 1925349))) (node (node (lf 97316511015053) (lf 89620802043934) (lf 97316511015053) (lf 97316511015053)) (node (lf 12148170899) (lf 1008918476381487180) (lf 12148170899) (lf 12148170899)) (node (lf 52232104501263) (lf 900818893197967406) (lf 52232104501263) (lf 52232104501263)) (node (lf 892977) (lf 7231862348601457147924) (lf 892977) (lf 892977))) (node (node (lf 118208171548823) (lf 878296495940796446) (lf 118208171548823) (lf 118208171548823)) (node (lf 135801968320663) (lf 7527091320773662916632) (lf 135801968320663) (lf 135801968320663)) (node (lf 9002984002601856041108) (lf 1008905279020580916) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 17249001663) (lf 7231916400593078714404) (lf 17249001663) (lf 17249001663)))) (node (node (node (lf 2483200005) (lf 3522869) (lf 9076689898154307928120) (lf 2483200005)) (node (lf 319523) (lf 112163609403468) (lf 319523) (lf 319523)) (node (lf 4362592313) (lf 9298023791147809767454) (lf 4362592313) (lf 4362592313)) (node (lf 6510321741) (lf 140750642700356) (lf 6510321741) (lf 6510321741))) (node (node (lf 13624270987) (lf 3473755) (lf 13624270987) (lf 13624270987)) (node (lf 8707709976289488437388) (lf 15033565280) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 5302231115) (lf 138552827412566) (lf 5302231115) (lf 5302231115)) (node (lf 15906676901) (lf 8707601870102859120652) (lf 15906676901) (lf 15906676901))) (node (node (lf 3422724115) (lf 13422952515) (lf 3422724115) (lf 3422724115)) (node (lf 93091568025198314593337364) (lf 711652309242986520) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 123709085524113) (lf 864786791201767470) (lf 123709085524113) (lf 123709085524113)) (node (lf 68727329169461) (lf 8707836061681529323540) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 7896026205551422750854) (lf 963877533244899358) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 3825639449) (lf 1008916277895102488) (lf 3825639449) (lf 3825639449)) (node (lf 119311441748167) (lf 8265060179407863906358) (lf 119311441748167) (lf 119311441748167)) (node (lf 3195139) (lf 7674728330355460833316) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1543577607) (lf 3440961) (lf 1153030369411907652) (lf 1543577607)) (node (lf 1026919682161262724) (lf 116553870327875) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 565315) (lf 8265096195010743402526) (lf 565315) (lf 565315)) (node (lf 6510338127) (lf 1153002877594271752) (lf 6510338127) (lf 6510338127))) (node (node (lf 112709673787525) (lf 3457387) (lf 112709673787525) (lf 112709673787525)) (node (lf 131403519221903) (lf 95667175931950) (lf 131403519221903) (lf 131403519221903)) (node (lf 100344827939109294114947140) (lf 9297969755648862617644) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16040943819) (lf 9076861010750892507148) (lf 16040943819) (lf 16040943819))) (node (node (lf 83418980840614172431630340) (lf 10200834072) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 134702859460773) (lf 138548666662936) (lf 134702859460773) (lf 134702859460773)) (node (lf 1744981) (lf 954858784151945262) (lf 1744981) (lf 1744981)) (node (lf 16577880279) (lf 8707655918795945803798) (lf 16577880279) (lf 16577880279))) (node (node (lf 5972893705) (lf 13691805772) (lf 5972893705) (lf 5972893705)) (node (lf 1007677) (lf 94568603549726) (lf 1007677) (lf 1007677)) (node (lf 1777753) (lf 9298077853035035983936) (lf 1777753) (lf 1777753)) (node (lf 3293449) (lf 9076734923155465437220) (lf 3293449) (lf 3293449)))) (node (node (node (lf 11208417415) (lf 3342663) (lf 9076861042636729712710) (lf 11208417415)) (node (lf 11745468587) (lf 783709907710230552) (lf 11745468587) (lf 11745468587)) (node (lf 8412670172896167502018) (lf 116560312827956) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 12986944728738600517712) (lf 7231952413996934955016) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 9961593105863866925062) (lf 3473785) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 4362477615) (lf 1008906381753581622) (lf 4362477615) (lf 4362477615)) (node (lf 121509793800333) (lf 1135017068803883052) (lf 121509793800333) (lf 121509793800333)) (node (lf 1135037413527748780) (lf 7969786151448175050766) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 1237015) (lf 918817891968114712) (lf 1237015) (lf 1237015)) (node (lf 93696104703966975552176150) (lf 7527055291976643887128) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 102762974726246480931749908) (lf 7822284277342989189172) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 2072701) (lf 9076770944255903072278) (lf 2072701) (lf 2072701))) (node (node (lf 972878684850667656) (lf 963864884029186092) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 8389140541) (lf 7527046288075924013086) (lf 8389140541) (lf 8389140541)) (node (lf 123709622509721) (lf 963886881912307796) (lf 123709622509721) (lf 123709622509721)) (node (lf 3440927) (lf 7674674293757002055728) (lf 3440927) (lf 3440927)))))) (node (node (node (node (node (lf 90117) (lf 3195173) (lf 1153022671488221232) (lf 90117)) (node (lf 12684796045) (lf 864786790463569966) (lf 12684796045) (lf 12684796045)) (node (lf 12953559213) (lf 9297933719155262193694) (lf 12953559213) (lf 12953559213)) (node (lf 123709622395033) (lf 1135019264605536332) (lf 123709622395033) (lf 123709622395033))) (node (node (lf 1188963496369373188) (lf 3490125) (lf 8781713142954398154832) (lf 1188963496369373188)) (node (lf 15771984011) (lf 918817896531591192) (lf 15771984011) (lf 15771984011)) (node (lf 1630279) (lf 112162400469046) (lf 1630279) (lf 1630279)) (node (lf 141302345474265) (lf 9076626821371245559816) (lf 141302345474265) (lf 141302345474265))) (node (node (lf 96216999387271) (lf 3375485) (lf 96216999387271) (lf 96216999387271)) (node (lf 106114751783057) (lf 954868683783176256) (lf 106114751783057) (lf 106114751783057)) (node (lf 8707854109071898132620) (lf 963864884029276204) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 61030076637231) (lf 8781587005880947834894) (lf 61030076637231) (lf 61030076637231))) (node (node (lf 47830836371463) (lf 954870333587488792) (lf 47830836371463) (lf 47830836371463)) (node (lf 105015777091751) (lf 9297942723055982067736) (lf 105015777091751) (lf 105015777091751)) (node (lf 134704470319253) (lf 109963243012148) (lf 134704470319253) (lf 134704470319253)) (node (lf 114852565098911132447113276) (lf 1153051257046138902) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 1335443) (lf 3359023) (lf 9076861030542101807152) (lf 1335443)) (node (lf 122058542669974) (lf 918839882200645667) (lf 122058542669974) (lf 122058542669974)) (node (lf 12953575607) (lf 900819991635869726) (lf 12953575607) (lf 12953575607)) (node (lf 614427) (lf 738668412469018638) (lf 614427) (lf 614427))) (node (node (lf 900803497552822404) (lf 3539285) (lf 1153055660864077932) (lf 900803497552822404)) (node (lf 103915728511141) (lf 1008893187614048286) (lf 103915728511141) (lf 103915728511141)) (node (lf 119310502125705) (lf 16913072252) (lf 119310502125705) (lf 119310502125705)) (node (lf 1990887) (lf 9076861008551869251592) (lf 1990887) (lf 1990887))) (node (node (lf 97316510998665) (lf 94567664214060) (lf 97316510998665) (lf 97316510998665)) (node (lf 1482805) (lf 1008922874427998292) (lf 1482805) (lf 1482805)) (node (lf 100949364644900102929465358) (lf 8264952088618760306734) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 111830139851395719213236274) (lf 1153018271562596372) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 118208171532435) (lf 109962102816798) (lf 118208171532435) (lf 118208171532435)) (node (lf 9076653869361651826838) (lf 900825488791437336) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 48934106488855) (lf 900825490804703286) (lf 48934106488855) (lf 48934106488855)) (node (lf 140753999085758) (lf 8781442902787499622436) (lf 140753999085758) (lf 140753999085758)))) (node (node (node (lf 11074084997) (lf 3506487) (lf 9076734934150581715000) (lf 11074084997)) (node (lf 1400995) (lf 116561655005251) (lf 1400995) (lf 1400995)) (node (lf 141300197744825) (lf 1135017067864358942) (lf 141300197744825) (lf 141300197744825)) (node (lf 15101305045) (lf 1099008059705819244) (lf 15101305045) (lf 15101305045))) (node (node (lf 1206988890263601156) (lf 3375457) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 25841409253391) (lf 864785696119324716) (lf 25841409253391) (lf 25841409253391)) (node (lf 15772246155) (lf 7822203208151649861676) (lf 15772246155) (lf 15772246155)) (node (lf 16577847527) (lf 6789194529629104635916) (lf 16577847527) (lf 16577847527))) (node (node (lf 14161191059) (lf 116557896908867) (lf 14161191059) (lf 14161191059)) (node (lf 134702591025331) (lf 94568200896536) (lf 134702591025331) (lf 134702591025331)) (node (lf 123159329702032) (lf 918844286823923758) (lf 123159329702032) (lf 123159329702032)) (node (lf 139104664330421) (lf 6789140491931134230550) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 1677910025) (lf 1135014319085289502) (lf 1677910025) (lf 1677910025)) (node (lf 106115288719513) (lf 9298077831044803428376) (lf 106115288719513) (lf 106115288719513)) (node (lf 135804250415303) (lf 9298167919530025418806) (lf 135804250415303) (lf 135804250415303)) (node (lf 3318163) (lf 7674737337554715590692) (lf 3318163) (lf 3318163)))) (node (node (node (lf 4764852231) (lf 3178821) (lf 8707836088069808390212) (lf 4764852231)) (node (lf 1324087979878400006) (lf 963886874261880899) (lf 1324087979878400006) (lf 1324087979878400006)) (node (lf 1630403) (lf 13423181868) (lf 1630403) (lf 1630403)) (node (lf 12913153249393488019486) (lf 1153003977105915912) (lf 12913153249393488019486) (lf 12913153249393488019486))) (node (node (lf 13758472325) (lf 3457393) (lf 13758472325) (lf 13758472325)) (node (lf 131404458746023) (lf 864790094165835828) (lf 131404458746023) (lf 131404458746023)) (node (lf 100344827939109294114897932) (lf 900825490133614636) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 7315742797) (lf 6125057700878335901710) (lf 7315742797) (lf 7315742797))) (node (node (lf 14295408787) (lf 878296495538143256) (lf 14295408787) (lf 14295408787)) (node (lf 9002857885867424759956) (lf 900814493674995736) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 64327403610181) (lf 9298113871936450363438) (lf 64327403610181) (lf 64327403610181)) (node (lf 974965) (lf 9002839852772854530070) (lf 974965) (lf 974965))) (node (node (lf 119307280507029) (lf 15033983072) (lf 119307280507029) (lf 119307280507029)) (node (lf 94905178124558540946620442) (lf 13423067166) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 53332287348761) (lf 7896161332227578953792) (lf 53332287348761) (lf 53332287348761)) (node (lf 3326221) (lf 9076770951952484466724) (lf 3326221) (lf 3326221))))) (node (node (node (node (lf 1106053) (lf 3162407) (lf 7674737344151785357360) (lf 1106053)) (node (lf 14765490324) (lf 864790088998453300) (lf 14765490324) (lf 14765490324)) (node (lf 1548469) (lf 783713201815928862) (lf 1548469) (lf 1548469)) (node (lf 1008925627905540248) (lf 9298122895628379537484) (lf 1008925627905540248) (lf 1008925627905540248))) (node (node (lf 145137145552902) (lf 3440975) (lf 1153052360450097232) (lf 145137145552902)) (node (lf 24741897609229) (lf 1008889889079164952) (lf 24741897609229) (lf 24741897609229)) (node (lf 118210990497927) (lf 138550679928886) (lf 118210990497927) (lf 118210990497927)) (node (lf 1153045214564942040) (lf 8707745983091911983112) (lf 1153045214564942040) (lf 1153045214564942040))) (node (node (lf 6420178585566483398790) (lf 3473789) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 864788446912544912) (lf 13422952526) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 52232238784583) (lf 8265096202707324796972) (lf 52232238784583) (lf 52232238784583)) (node (lf 131407344877742) (lf 7674521155976508391444) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 84023517546404981246148614) (lf 1008889885857701912) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 135802102669479) (lf 7527082313574408159256) (lf 135802102669479) (lf 135802102669479)) (node (lf 119311307415701) (lf 1135017069340753972) (lf 119311307415701) (lf 119311307415701)) (node (lf 1153060609204256988) (lf 6494001601647080685604) (lf 1153060609204256988) (lf 1153060609204256988)))) (node (node (node (lf 872488965) (lf 3522863) (lf 1153055656837546032) (lf 872488965)) (node (lf 6510092319) (lf 954868679756505152) (lf 6510092319) (lf 6510092319)) (node (lf 12819292335) (lf 9297978755151535980574) (lf 12819292335) (lf 12819292335)) (node (lf 1810635) (lf 140747555692566) (lf 1810635) (lf 1810635))) (node (node (lf 1006739467) (lf 3473751) (lf 1006739467) (lf 1006739467)) (node (lf 130304007577741) (lf 12214992950) (lf 130304007577741) (lf 130304007577741)) (node (lf 119311039013001) (lf 138552156323916) (lf 119311039013001) (lf 119311039013001)) (node (lf 1925315) (lf 1153003977374351372) (lf 1925315) (lf 1925315))) (node (node (lf 792713258540826760) (lf 98965710725172) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 64324987412517) (lf 6346391613663047041048) (lf 64324987412517) (lf 64324987412517)) (node (lf 5436465229) (lf 7527091332868290822190) (lf 5436465229) (lf 5436465229)) (node (lf 16577880275) (lf 1153022669609173012) (lf 16577880275) (lf 16577880275))) (node (node (lf 118209782210711) (lf 918821190502998046) (lf 118209782210711) (lf 118209782210711)) (node (lf 31339772813337) (lf 7896071238244798824472) (lf 31339772813337) (lf 31339772813337)) (node (lf 52232641372183) (lf 9298023804341949300790) (lf 52232641372183) (lf 52232641372183)) (node (lf 17249050849) (lf 7231952429390097743908) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 13221601413) (lf 3359035) (lf 9076770962947600744504) (lf 13221601413)) (node (lf 1315075282931302404) (lf 112155421147203) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 141300197728433) (lf 8265060166213724373022) (lf 141300197728433) (lf 141300197728433)) (node (lf 16980353237) (lf 140753327054956) (lf 16980353237) (lf 16980353237))) (node (node (lf 9731940491) (lf 3490145) (lf 9731940491) (lf 9731940491)) (node (lf 97318524510375) (lf 954857688666898476) (lf 97318524510375) (lf 97318524510375)) (node (lf 59928551710789) (lf 7084360466799689891884) (lf 59928551710789) (lf 59928551710789)) (node (lf 16577781927) (lf 9002839847275296391180) (lf 16577781927) (lf 16577781927))) (node (node (lf 945853788350218387) (lf 123156242235488) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 103916265447589) (lf 105563317338136) (lf 103916265447589) (lf 103916265447589)) (node (lf 7718215763) (lf 1008916279371497518) (lf 7718215763) (lf 7718215763)) (node (lf 1103514964915290292) (lf 7969732112650693017622) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 48929945346057) (lf 12080930868) (lf 48929945346057) (lf 48929945346057)) (node (lf 864792845495992472) (lf 1134990677303214104) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 135804116066455) (lf 963880284305670208) (lf 135804116066455) (lf 135804116066455)) (node (lf 3482023) (lf 9002902910864219226148) (lf 3482023) (lf 3482023)))) (node (node (node (lf 9597689991) (lf 3293509) (lf 1153051260133146692) (lf 9597689991)) (node (lf 1035923583015338118) (lf 1008923970718318659) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1459208065340948484) (lf 123156845821996) (lf 1459208065340948484) (lf 1459208065340948484)) (node (lf 1827031) (lf 6789194527430081380360) (lf 1827031) (lf 1827031))) (node (node (lf 25840603750411) (lf 3195253) (lf 25840603750411) (lf 25840603750411)) (node (lf 8781442908838841073806) (lf 954862086713409588) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 130305886871749) (lf 7896071249239915102252) (lf 130305886871749) (lf 130305886871749)) (node (lf 68726792233005) (lf 7305649321597894688782) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 117108257235077) (lf 819738699561877528) (lf 117108257235077) (lf 117108257235077)) (node (lf 1499191) (lf 7895981166252251250712) (lf 1499191) (lf 1499191)) (node (lf 51132995510293) (lf 900819993112264756) (lf 51132995510293) (lf 51132995510293)) (node (lf 958553) (lf 7674737329858134196246) (lf 958553) (lf 958553))) (node (node (lf 101715094446217) (lf 810742495423397932) (lf 101715094446217) (lf 101715094446217)) (node (lf 1564851) (lf 117658348077086) (lf 1564851) (lf 1564851)) (node (lf 5973385241) (lf 9298122889031309770816) (lf 5973385241) (lf 5973385241)) (node (lf 3195157) (lf 9076870031144286797860) (lf 3195157) (lf 3195157))))) (node (node (node (node (lf 1597573) (lf 3309863) (lf 8781587024572645507120) (lf 1597573)) (node (lf 2080563215) (lf 954862082686738484) (lf 2080563215) (lf 2080563215)) (node (lf 2072765) (lf 7084360459103108497438) (lf 2072765) (lf 2072765)) (node (lf 761931) (lf 1135023662652096590) (lf 761931) (lf 761931))) (node (node (lf 110511187370119) (lf 3178833) (lf 9076861052532334362712) (lf 110511187370119)) (node (lf 33538124849165) (lf 783713206245113886) (lf 33538124849165) (lf 33538124849165)) (node (lf 1035937878814244998) (lf 117660629778496) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 942187) (lf 7969930263337716285448) (lf 942187) (lf 942187))) (node (node (lf 783713206245908614) (lf 89620399390744) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 3691421747) (lf 138551888052348) (lf 3691421747) (lf 3691421747)) (node (lf 61028197556295) (lf 9298167914032467279916) (lf 61028197556295) (lf 61028197556295)) (node (lf 909393) (lf 6125057704176870785044) (lf 909393) (lf 909393))) (node (node (lf 118207768879251) (lf 10940039198) (lf 118207768879251) (lf 118207768879251)) (node (lf 135801968418967) (lf 8264952076524132401176) (lf 135801968418967) (lf 135801968418967)) (node (lf 9003002018649834406084) (lf 9298077846437966217268) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1139544861982818492) (lf 7969741127546529169444) (lf 1139544861982818492) (lf 1139544861982818492)))) (node (node (node (lf 1409392645) (lf 3391797) (lf 1153029269094957112) (lf 1409392645)) (node (lf 1297089473536049176) (lf 1135012667535679552) (lf 1297089473536049176) (lf 1297089473536049176)) (node (lf 1564847) (lf 7822284265248361283614) (lf 1564847) (lf 1564847)) (node (lf 122060556353738) (lf 891820486613844036) (lf 122060556353738) (lf 122060556353738))) (node (node (lf 11476770955) (lf 3359067) (lf 11476770955) (lf 11476770955)) (node (lf 8707655931444491223180) (lf 1179726) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 972891882211819656) (lf 123159530176596) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 8929278100447367282850) (lf 7305649320498383061004) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 936845489248239752) (lf 105564056191040) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 64324987297813) (lf 7084261376612771282968) (lf 64324987297813) (lf 64324987297813)) (node (lf 123709085556937) (lf 9297978763947629002798) (lf 123709085556937) (lf 123709085556937)) (node (lf 8389566549) (lf 7969930269934786052116) (lf 8389566549) (lf 8389566549))) (node (node (lf 7896026205551489900690) (lf 954849988058832926) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 3825655833) (lf 109961363963928) (lf 3825655833) (lf 3825655833)) (node (lf 103367511432038939215151126) (lf 918834384776822838) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 141304157438144) (lf 8707691955289546227748) (lf 141304157438144) (lf 141304157438144)))) (node (node (node (lf 7231862348606289805445) (lf 3350935) (lf 9076897063737167347768) (lf 7231862348606289805445)) (node (lf 810742502000967812) (lf 1008918473160097859) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 1153027620231151792) (lf 1008893184392675358) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 2072797) (lf 7674512142180183867400) (lf 2072797) (lf 2072797))) (node (node (lf 13758472331) (lf 3195235) (lf 13758472331) (lf 13758472331)) (node (lf 97318524477583) (lf 819750799357165614) (lf 97318524477583) (lf 97318524477583)) (node (lf 59928820162573) (lf 7822230229749414133804) (lf 59928820162573) (lf 59928820162573)) (node (lf 16040960235) (lf 1153035863212032012) (lf 16040960235) (lf 16040960235))) (node (node (lf 46732801122309) (lf 734173610880778264) (lf 46732801122309) (lf 46732801122309)) (node (lf 134702591025317) (lf 116558433779736) (lf 134702591025317) (lf 134702591025317)) (node (lf 14295916691) (lf 7896125293534955274286) (lf 14295916691) (lf 14295916691)) (node (lf 7986896983) (lf 1153011674626949142) (lf 7986896983) (lf 7986896983))) (node (node (lf 31337759285257) (lf 1638563) (lf 31337759285257) (lf 31337759285257)) (node (lf 516157) (lf 8265105198911463276568) (lf 516157) (lf 516157)) (node (lf 9076770979996205891734) (lf 7822338327135587500096) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3211529) (lf 8707800041680603316260) (lf 3211529) (lf 3211529)))) (node (node (node (lf 10134610055) (lf 3227975) (lf 9002947965552190685254) (lf 10134610055)) (node (lf 3154485291) (lf 711652313672171544) (lf 3154485291) (lf 3154485291)) (node (lf 117111478853765) (lf 138550143057966) (lf 117111478853765) (lf 117111478853765)) (node (lf 6510338137) (lf 8781442887394336833544) (lf 6510338137) (lf 6510338137))) (node (node (lf 43433863667727) (lf 3408249) (lf 43433863667727) (lf 43433863667727)) (node (lf 1450033) (lf 918834389206007862) (lf 1450033) (lf 1450033)) (node (lf 114912724033677) (lf 109962706141228) (lf 114912724033677) (lf 114912724033677)) (node (lf 1135037413930598572) (lf 9002749776382260445198) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 14295670933) (lf 878307490654584856) (lf 14295670933) (lf 14295670933)) (node (lf 30239992635415) (lf 6715398552731947221016) (lf 30239992635415) (lf 30239992635415)) (node (lf 102762089264516544363790356) (lf 900825490670485556) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 1693418338862694456) (lf 8707836062781040951318) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 828746454143238280) (lf 109962706051116) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1548349) (lf 6641602572536254922782) (lf 1548349) (lf 1548349)) (node (lf 119311441764553) (lf 117661166649422) (lf 119311441764553) (lf 119311441764553)) (node (lf 3277079) (lf 9002983976757023670310) (lf 3277079) (lf 3277079))))) (node (node (node (node (lf 1597575) (lf 3440941) (lf 9002983982254581809200) (lf 1597575)) (node (lf 105014031999119) (lf 918834384642531382) (lf 105014031999119) (lf 105014031999119)) (node (lf 4362592287) (lf 7822230222052832739358) (lf 4362592287) (lf 4362592287)) (node (lf 680011) (lf 9298122900026426048596) (lf 680011) (lf 680011))) (node (node (lf 110511187435657) (lf 3391829) (lf 9003083094431732973676) (lf 110511187435657)) (node (lf 97318390292645) (lf 109961767157790) (lf 97318390292645) (lf 97318390292645)) (node (lf 119310502125765) (lf 1638478) (lf 119310502125765) (lf 119310502125765)) (node (lf 1990885) (lf 1153035862943596552) (lf 1990885) (lf 1990885))) (node (node (lf 114908697059469) (lf 86871082819614) (lf 114908697059469) (lf 114908697059469)) (node (lf 16308936883) (lf 1135019265948090444) (lf 16308936883) (lf 16308936883)) (node (lf 61028197523471) (lf 7527082325669036064814) (lf 61028197523471) (lf 61028197523471)) (node (lf 7315529777) (lf 7305649324896429572116) (lf 7315529777) (lf 7315529777))) (node (node (lf 100615582834823) (lf 810737553727979550) (lf 100615582834823) (lf 100615582834823)) (node (lf 7010591510958326464662) (lf 819738700300075032) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9003002017000365523092) (lf 1135006070466002996) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 17248936159) (lf 7305703376888051138596) (lf 17248936159) (lf 17248936159)))) (node (node (node (lf 4630683653) (lf 3359031) (lf 7969930289725995352120) (lf 4630683653)) (node (lf 352291) (lf 13422411811) (lf 352291) (lf 352291)) (node (lf 4362575929) (lf 918844285750181918) (lf 4362575929) (lf 4362575929)) (node (lf 8389402717) (lf 1062963868517138459) (lf 8389402717) (lf 8389402717))) (node (node (lf 13624500363) (lf 3490139) (lf 13624500363) (lf 13624500363)) (node (lf 1433647) (lf 16912613500) (lf 1433647) (lf 1433647)) (node (lf 7181279307) (lf 138553498501216) (lf 7181279307) (lf 7181279307)) (node (lf 16443547845) (lf 8781388846397831544844) (lf 16443547845) (lf 16443547845))) (node (node (lf 5570207763) (lf 112159850332227) (lf 5570207763) (lf 5570207763)) (node (lf 93091568025196665124454420) (lf 7822131139562495524888) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 123159329734856) (lf 7822284274044454305838) (lf 123159329734856) (lf 123159329734856)) (node (lf 13724936101522781667380) (lf 9002983966861419020308) (lf 13724936101522781667380) (lf 13724936101522781667380))) (node (node (lf 1253401) (lf 1008895937332641822) (lf 1253401) (lf 1253401)) (node (lf 4362543129) (lf 1135017067461705752) (lf 4362543129) (lf 4362543129)) (node (lf 135804250415315) (lf 9298077847537477845046) (lf 135804250415315) (lf 135804250415315)) (node (lf 3219847) (lf 7969876235535350530084) (lf 3219847) (lf 3219847)))) (node (node (node (lf 2617319431) (lf 3473729) (lf 7969930296323065118788) (lf 2617319431)) (node (lf 8412526040113556504708) (lf 117653516173379) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 581699) (lf 9298113863140357341214) (lf 581699) (lf 581699)) (node (lf 6510338079) (lf 6789077433839769534472) (lf 6510338079) (lf 6510338079))) (node (node (lf 11611021453) (lf 3162479) (lf 11611021453) (lf 11611021453)) (node (lf 96218744414351) (lf 954858788178526254) (lf 96218744414351) (lf 96218744414351)) (node (lf 100344237589254090412032012) (lf 900819992575393836) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16040943787) (lf 6051198666989325418510) (lf 16040943787) (lf 16040943787))) (node (node (lf 10268876947) (lf 10939990040) (lf 10268876947) (lf 10268876947)) (node (lf 134702859460757) (lf 6420241640352802766872) (lf 134702859460757) (lf 134702859460757)) (node (lf 48933972369477) (lf 963865983540903982) (lf 48933972369477) (lf 48933972369477)) (node (lf 16577880247) (lf 1153018271696814102) (lf 16577880247) (lf 16577880247))) (node (node (lf 5973155865) (lf 1335374) (lf 5973155865) (lf 5973155865)) (node (lf 516147) (lf 95668115193886) (lf 516147) (lf 516147)) (node (lf 53332287348821) (lf 954868679756595264) (lf 53332287348821) (lf 53332287348821)) (node (lf 3326217) (lf 1153035864822644772) (lf 3326217) (lf 3326217)))) (node (node (node (lf 13355901063) (lf 3375437) (lf 8707836094666878156880) (lf 13355901063)) (node (lf 11611234443) (lf 810731505474502680) (lf 11611234443) (lf 11611234443)) (node (lf 7822338331541218279556) (lf 123157382692916) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 123710025179345) (lf 7305739390291907379208) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 9961593105864873598982) (lf 3506553) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 4362477613) (lf 1135007171320184886) (lf 4362477613) (lf 4362477613)) (node (lf 130305886822541) (lf 7822338316140471222316) (lf 130305886822541) (lf 130305886822541)) (node (lf 1957999) (lf 9002803819577788989454) (lf 1957999) (lf 1957999))) (node (node (lf 30238650343447) (lf 918841536568459288) (lf 30238650343447) (lf 30238650343447)) (node (lf 93696104730989123407757334) (lf 783709903281045528) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 102762974726248130400518164) (lf 7896071253637961613364) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 14020088513050675347548) (lf 1153040261929697302) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 972878684850651272) (lf 1008900880973979692) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 4094074925) (lf 774706002561171486) (lf 4094074925) (lf 4094074925)) (node (lf 119311441666201) (lf 1008922878186094676) (lf 119311441666201) (lf 119311441666201)) (node (lf 3473695) (lf 7969822198936891752496) (lf 3473695) (lf 3473695)))))) (node (node (node (node (node (lf 155653) (lf 3227941) (lf 7969876242132420296752) (lf 155653)) (node (lf 14832279693) (lf 954858784151855150) (lf 14832279693) (lf 14832279693)) (node (lf 1581245) (lf 6641611579735509680158) (lf 1581245) (lf 1581245)) (node (lf 1008925627905638600) (lf 7896161338824648720460) (lf 1008925627905638600) (lf 1008925627905638600))) (node (node (lf 1188963496369373188) (lf 3539277) (lf 9003074071839315427408) (lf 1188963496369373188)) (node (lf 8633859947400709554314) (lf 83572548026392) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1468216364241534982) (lf 12214452278) (lf 1468216364241534982) (lf 1468216364241534982)) (node (lf 141302345441489) (lf 1153022668803866632) (lf 141302345441489) (lf 141302345441489))) (node (node (lf 96217938927759) (lf 3391869) (lf 96217938927759) (lf 96217938927759)) (node (lf 106114751766673) (lf 1008911879311720512) (lf 106114751766673) (lf 106114751766673)) (node (lf 8707854107422429315212) (lf 1008900880974069804) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1648378493627121710) (lf 1153035863346249742) (lf 1648378493627121710) (lf 1648378493627121710))) (node (node (lf 47832447049751) (lf 963853888912908312) (lf 47832447049751) (lf 47832447049751)) (node (lf 105015777091735) (lf 6715425574329711493144) (lf 105015777091735) (lf 105015777091735)) (node (lf 134705007239381) (lf 954873084245606452) (lf 134705007239381) (lf 134705007239381)) (node (lf 141304224719085) (lf 1153052356557783062) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 1597587) (lf 3408175) (lf 1153051258790969392) (lf 1597587)) (node (lf 122058542669966) (lf 918839882200670272) (lf 122058542669966) (lf 122058542669966)) (node (lf 12953575599) (lf 7527091324072197799966) (lf 12953575599) (lf 12953575599)) (node (lf 104576584825608356753915930) (lf 882783600545136654) (lf 104576584825608356753915930) (lf 104576584825608356753915930))) (node (node (lf 900803498022609030) (lf 3359063) (lf 1153056760375722092) (lf 900803498022609030)) (node (lf 97318390243469) (lf 1134993977180651550) (lf 97318390243469) (lf 97318390243469)) (node (lf 119311039013061) (lf 116561923440716) (lf 119311039013061) (lf 119311039013061)) (node (lf 1892547) (lf 6051171644292049518604) (lf 1892547) (lf 1892547))) (node (node (lf 114908697043081) (lf 107213927612460) (lf 114908697043081) (lf 114908697043081)) (node (lf 31339638579237) (lf 1135023663994601556) (lf 31339638579237) (lf 31339638579237)) (node (lf 100949364644899552838074382) (lf 9297969756748374245422) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16577896691) (lf 7674674278363839266836) (lf 16577896691) (lf 16577896691))) (node (node (lf 118209782145171) (lf 109961766527006) (lf 118209782145171) (lf 118209782145171)) (node (lf 9076653868811560468630) (lf 7527136356769936703512) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 65426915254295) (lf 7527136373262611120182) (lf 65426915254295) (lf 65426915254295)) (node (lf 140753998954686) (lf 9002803831672416895012) (lf 140753998954686) (lf 140753998954686)))) (node (node (node (lf 13221568645) (lf 3522871) (lf 1153035866164822072) (lf 13221568645)) (node (lf 1466531) (lf 116561655914580) (lf 1466531) (lf 1466531)) (node (lf 141300197744817) (lf 918821190637289502) (lf 141300197744817) (lf 141300197744817)) (node (lf 15101305037) (lf 1108015258624950299) (lf 15101305037) (lf 15101305037))) (node (node (lf 1207006482449645572) (lf 3408225) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 34637770711055) (lf 109962706681900) (lf 34637770711055) (lf 34637770711055)) (node (lf 1053954476615417994) (lf 7895990184446622285868) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 16040911047) (lf 1153018271025725452) (lf 16040911047) (lf 16040911047))) (node (node (lf 12013723795) (lf 116561319952468) (lf 12013723795) (lf 12013723795)) (node (lf 99517816152213) (lf 95667712540696) (lf 99517816152213) (lf 99517816152213)) (node (lf 1008921229187940496) (lf 109962840358958) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 1135041812513980628) (lf 7231862349700968775702) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 3825410071) (lf 11544059948) (lf 3825410071) (lf 3825410071)) (node (lf 106115288703129) (lf 954846689524039704) (lf 106115288703129) (lf 106115288703129)) (node (lf 119311441649815) (lf 918844288031883328) (lf 119311441649815) (lf 119311441649815)) (node (lf 3350935) (lf 7969885242734605287460) (lf 3350935) (lf 3350935)))) (node (node (node (lf 2617434119) (lf 3195205) (lf 9002983993249698086980) (lf 2617434119)) (node (lf 100617059360903) (lf 1008922871206674499) (lf 100617059360903) (lf 100617059360903)) (node (lf 1663171) (lf 112161729380396) (lf 1663171) (lf 1663171)) (node (lf 15101321431) (lf 6789140484234552836104) (lf 15101321431) (lf 15101321431))) (node (node (lf 13758734477) (lf 3482023) (lf 13758734477) (lf 13758734477)) (node (lf 131403384938639) (lf 109963243552820) (lf 131403384938639) (lf 131403384938639)) (node (lf 114912724082885) (lf 7527136367765052981292) (lf 114912724082885) (lf 114912724082885)) (node (lf 8389501005) (lf 6493992582353198022670) (lf 8389501005) (lf 8389501005))) (node (node (lf 10268876933) (lf 783715955561054232) (lf 10268876933) (lf 10268876933)) (node (lf 9002839869819446395028) (lf 7527046284777389129752) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 48933972254741) (lf 9298122879135705120814) (lf 48933972254741) (lf 48933972254741)) (node (lf 974937) (lf 9076626829067826954262) (lf 974937) (lf 974937))) (node (node (lf 101715094462601) (lf 16912769148) (lf 101715094462601) (lf 101715094462601)) (node (lf 1564861) (lf 112160789856286) (lf 1564861) (lf 1564861)) (node (lf 5973401625) (lf 8265096213702441074752) (lf 5973401625) (lf 5973401625)) (node (lf 3162383) (lf 1153040262869221412) (lf 3162383) (lf 3162383))))) (node (node (node (node (lf 1138821) (lf 3211559) (lf 9002902917461288992816) (lf 1138821)) (node (lf 14765490316) (lf 878307492533633076) (lf 14765490316) (lf 14765490316)) (node (lf 16980091061) (lf 7822203200455068467230) (lf 16980091061) (lf 16980091061)) (node (lf 1008925627771322520) (lf 9298167931624653324364) (lf 1008925627771322520) (lf 1008925627771322520))) (node (node (lf 145137145552900) (lf 3457359) (lf 1153055658985029712) (lf 145137145552900)) (node (lf 26941055082509) (lf 1134990678645768216) (lf 26941055082509) (lf 26941055082509)) (node (lf 127008023044231) (lf 13423345728) (lf 127008023044231) (lf 127008023044231)) (node (lf 1153045214564942032) (lf 7674737322161552801800) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 711647915559436422) (lf 3506557) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 105564995960976) (lf 116561655496788) (lf 105564995960976) (lf 105564995960976)) (node (lf 61028331806791) (lf 9298113870836938735660) (lf 61028331806791) (lf 61028331806791)) (node (lf 909421) (lf 7969669061156398088212) (lf 909421) (lf 909421))) (node (node (lf 84023517546408279781031942) (lf 1134996726496591896) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 135802102669463) (lf 810731501045317656) (lf 135802102669463) (lf 135802102669463)) (node (lf 134704738771093) (lf 918833285265195060) (lf 134704738771093) (lf 134704738771093)) (node (lf 1153060609204256956) (lf 7231871364596804927524) (lf 1153060609204256956) (lf 1153060609204256956)))) (node (node (node (lf 1409359877) (lf 3211569) (lf 1153056756349190192) (lf 1409359877)) (node (lf 6510092313) (lf 954870336271843392) (lf 6510092313) (lf 6510092313)) (node (lf 12819292319) (lf 900825489194090526) (lf 12819292319) (lf 12819292319)) (node (lf 1827027) (lf 936838887815544859) (lf 1827027) (lf 1827027))) (node (node (lf 2885787659) (lf 3490135) (lf 2885787659) (lf 2885787659)) (node (lf 103915460010125) (lf 12886081600) (lf 103915460010125) (lf 103915460010125)) (node (lf 972891882211819716) (lf 14362001486) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 1925283) (lf 6125057699778824273932) (lf 1925283) (lf 1925283))) (node (node (lf 936828446616682632) (lf 100066498052150) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 31339638464533) (lf 6420178589958019465240) (lf 31339638464533) (lf 31339638464533)) (node (lf 6510223439) (lf 819750794927980590) (lf 6510223439) (lf 6510223439)) (node (lf 16577880243) (lf 8707745989688981749780) (lf 16577880243) (lf 16577880243))) (node (node (lf 118209782145159) (lf 918841536971112478) (lf 118209782145159) (lf 118209782145159)) (node (lf 3825655861) (lf 8265006119719660945432) (lf 3825655861) (lf 3825655861)) (node (lf 65426780905495) (lf 109963377229878) (lf 65426780905495) (lf 65426780905495)) (node (lf 17249050817) (lf 7305739405685070168100) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 11074183301) (lf 3391803) (lf 9003074058645175894072) (lf 11074183301)) (node (lf 1315079680977813508) (lf 112163272900684) (lf 1315079680977813508) (lf 1315079680977813508)) (node (lf 141300197695665) (lf 9298077834343338311710) (lf 141300197695665) (lf 141300197695665)) (node (lf 1810645) (lf 8707502788712033533960) (lf 1810645) (lf 1810645))) (node (node (lf 95117487743115) (lf 3514795) (lf 95117487743115) (lf 95117487743115)) (node (lf 97318524510351) (lf 1008900884195442732) (lf 97318524510351) (lf 97318524510351)) (node (lf 42336231399437) (lf 900818893063749676) (lf 42336231399437) (lf 42336231399437)) (node (lf 15503777959) (lf 1153022669072302092) (lf 15503777959) (lf 15503777959))) (node (node (lf 1220629) (lf 123154966773827) (lf 1220629) (lf 1220629)) (node (lf 103916265447573) (lf 13423018008) (lf 103916265447573) (lf 103916265447573)) (node (lf 7718232147) (lf 1135017068938100782) (lf 7718232147) (lf 7718232147)) (node (lf 9298262528114529304756) (lf 8707601875600417259542) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 1677893641) (lf 12215148598) (lf 1677893641) (lf 1677893641)) (node (lf 101717040857240) (lf 7896161310237346398232) (lf 101717040857240) (lf 101717040857240)) (node (lf 9076798002144061571270) (lf 1008916280579457088) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3547567) (lf 9076689887159191650340) (lf 3547567) (lf 3547567)))) (node (node (node (lf 10134560903) (lf 3342661) (lf 7969930297422576746566) (lf 10134560903)) (node (lf 1035927981061849222) (lf 1135024762163740739) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1459212463387459588) (lf 138550008840236) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 14967038111) (lf 7674638242969750470664) (lf 14967038111) (lf 14967038111))) (node (node (lf 43432789794827) (lf 3277173) (lf 43432789794827) (lf 43432789794827)) (node (lf 8781505959783715651726) (lf 1135006071808557108) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 112713566560397) (lf 8265006130714777223212) (lf 112713566560397) (lf 112713566560397)) (node (lf 139104127590605) (lf 7674584203072756809742) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 117110136316053) (lf 864774695634100248) (lf 117110136316053) (lf 117110136316053)) (node (lf 31339772698647) (lf 8264916047727113371672) (lf 31339772698647) (lf 31339772698647)) (node (lf 64327672045589) (lf 7527091336166825705524) (lf 64327672045589) (lf 64327672045589)) (node (lf 958521) (lf 1153030366324899862) (lf 958521) (lf 958521))) (node (node (lf 119307280490633) (lf 819749694678155308) (lf 119307280490633) (lf 119307280490633)) (node (lf 1564843) (lf 123155906297886) (lf 1564843) (lf 1564843)) (node (lf 6510288921) (lf 9298167925027583557696) (lf 6510288921) (lf 6510288921)) (node (lf 3277077) (lf 1153018272770555942) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 1138823) (lf 3326247) (lf 9002947953457562779696) (lf 1138823)) (node (lf 4228112407) (lf 963869282075697204) (lf 4228112407) (lf 4228112407)) (node (lf 1564735) (lf 900818892124225566) (lf 1564735) (lf 1564735)) (node (lf 761883) (lf 1135024762163740750) (lf 761883) (lf 761883))) (node (node (lf 84122371432581) (lf 3244369) (lf 1153051261475323992) (lf 84122371432581)) (node (lf 59926403915789) (lf 810734804009386014) (lf 59926403915789) (lf 59926403915789)) (node (lf 8486466154191170060422) (lf 123158187999296) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1594336947366019106) (lf 8707800026287440527368) (lf 1594336947366019106) (lf 1594336947366019106))) (node (node (lf 783713206178758790) (lf 83572547936280) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 7717969971) (lf 112159850348620) (lf 7717969971) (lf 7717969971)) (node (lf 43435743043599) (lf 6715425586424339398702) (lf 43435743043599) (lf 43435743043599)) (node (lf 909361) (lf 6493992585651732906004) (lf 909361) (lf 909361))) (node (node (lf 87421443301511) (lf 774708756708950046) (lf 87421443301511) (lf 87421443301511)) (node (lf 105015642742935) (lf 9297969744653746339864) (lf 105015642742935) (lf 105015642742935)) (node (lf 8117540287063797563540) (lf 954862082686828596) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 17249001711) (lf 8707610890496253411364) (lf 17249001711) (lf 17249001711)))) (node (node (node (lf 2483134469) (lf 3424565) (lf 7674737348549831868472) (lf 2483134469)) (node (lf 158336117375000) (lf 1135014321366990912) (lf 158336117375000) (lf 158336117375000)) (node (lf 1564831) (lf 7896071241543333707806) (lf 1564831) (lf 1564831)) (node (lf 1810525) (lf 972885277557686299) (lf 1810525) (lf 1810525))) (node (node (lf 13624254603) (lf 3391835) (lf 13624254603) (lf 13624254603)) (node (lf 8707709976289488486540) (lf 14228258900) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 972891882211803272) (lf 138552693194836) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 16443613413) (lf 7674584201973245181964) (lf 16443613413) (lf 16443613413))) (node (node (lf 1204243) (lf 105562780491840) (lf 1204243) (lf 1204243)) (node (lf 93089501971846011145191444) (lf 900806797093486616) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 114912724066449) (lf 900825490267832366) (lf 114912724066449) (lf 114912724066449)) (node (lf 8389566517) (lf 8707800032884510294036) (lf 8389566517) (lf 8389566517))) (node (node (lf 7896026202252887867526) (lf 954870333990141982) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 35737953542169) (lf 954873082366558232) (lf 35737953542169) (lf 35737953542169)) (node (lf 103367511405016791359471638) (lf 7822338321638029361206) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3162371) (lf 9076626836764408348708) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1105927) (lf 3375425) (lf 1153055657374416952) (lf 1105927)) (node (lf 1026919682631049378) (lf 1135019264605519939) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 1153027620231119024) (lf 1134993975838097438) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 1826911) (lf 7969660047360073564168) (lf 1826911) (lf 1826911))) (node (node (lf 9731940485) (lf 3359083) (lf 9731940485) (lf 9731940485)) (node (lf 131403519221927) (lf 864786795630952494) (lf 131403519221927) (lf 131403519221927)) (node (lf 51132458639373) (lf 7896017206044386557996) (lf 51132458639373) (lf 51132458639373)) (node (lf 15906726091) (lf 8707836057283482812428) (lf 15906726091) (lf 15906726091))) (node (node (lf 10182836929063844724740) (lf 711652308504789016) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 134702591025301) (lf 117657945423896) (lf 134702591025301) (lf 134702591025301)) (node (lf 14430134419) (lf 8265060175009817395246) (lf 14430134419) (lf 14430134419)) (node (lf 7986896951) (lf 1153012774138593302) (lf 7986896951) (lf 7986896951))) (node (node (lf 48929945329673) (lf 1638595) (lf 48929945329673) (lf 48929945329673)) (node (lf 499763) (lf 9298122867041077215256) (lf 499763) (lf 499763)) (node (lf 9076798002144061472918) (lf 7896125303430559924288) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3227913) (lf 8781587017975575740452) (lf 3227913) (lf 3227913)))) (node (node (node (lf 11208351879) (lf 3260743) (lf 9076734941847163109446) (lf 11208351879)) (node (lf 3154468875) (lf 10201727000) (lf 3154468875) (lf 3154468875)) (node (lf 125907571875973) (lf 105565196386356) (lf 125907571875973) (lf 125907571875973)) (node (lf 6510321745) (lf 9002803816279254106120) (lf 6510321745) (lf 6510321745))) (node (node (lf 9961448981879698046982) (lf 3424633) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 35737416622125) (lf 100065222443062) (lf 35737416622125) (lf 35737416622125)) (node (lf 121510062301325) (lf 954873083708735532) (lf 121510062301325) (lf 121510062301325)) (node (lf 1067481769849749676) (lf 9076536752677232869390) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 117110136283269) (lf 109961363873816) (lf 117110136283269) (lf 117110136283269)) (node (lf 65424633159703) (lf 7084333434206809341976) (lf 65424633159703) (lf 65424633159703)) (node (lf 102762974726248130400632852) (lf 7527136372163099492404) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1024123) (lf 8781623039076013375510) (lf 1024123) (lf 1024123))) (node (node (lf 972861642219094152) (lf 918841537910636588) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 4362575925) (lf 6715389548831227346974) (lf 4362575925) (lf 4362575925)) (node (lf 119311441764505) (lf 123158724870222) (lf 119311441764505) (lf 119311441764505)) (node (lf 3490073) (lf 9003074048749571244070) (lf 3490073) (lf 3490073))))) (node (node (node (node (lf 1204363) (lf 3457325) (lf 1153040263674527792) (lf 1204363)) (node (lf 122606218043535) (lf 954863182198366262) (lf 122606218043535) (lf 122606218043535)) (node (lf 4228309039) (lf 7896017198347805163550) (lf 4228309039) (lf 4228309039)) (node (lf 1007699) (lf 9298167936022699835476) (lf 1007699) (lf 1007699))) (node (node (lf 684626317392527492) (lf 3424597) (lf 9076870070726705397868) (lf 684626317392527492)) (node (lf 97318390292621) (lf 918821195066474526) (lf 97318390292621) (lf 97318390292621)) (node (lf 110514274869385) (lf 14228717652) (lf 110514274869385) (lf 110514274869385)) (node (lf 1876163) (lf 8707836055084459556872) (lf 1876163) (lf 1876163))) (node (node (lf 97316511015049) (lf 107212988088350) (lf 97316511015049) (lf 97316511015049)) (node (lf 12282388627) (lf 116557896908878) (lf 12282388627) (lf 12282388627)) (node (lf 100949364644900102929465414) (lf 810743595673223214) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 663601) (lf 7674584206371291693076) (lf 663601) (lf 663601))) (node (node (lf 118207768879239) (lf 810734798842003486) (lf 118207768879239) (lf 118207768879239)) (node (lf 9076653869361651925158) (lf 7822239225953552613400) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9003002018649834291348) (lf 7896161325630509187124) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 17248936127) (lf 7674638258362913259556) (lf 17248936127) (lf 17248936127)))) (node (node (node (lf 4630814725) (lf 3408183) (lf 8707800052675719594040) (lf 4630814725)) (node (lf 417827) (lf 13423108174) (lf 417827) (lf 417827)) (node (lf 4362575921) (lf 109961766617118) (lf 4362575921) (lf 4362575921)) (node (lf 6241820749) (lf 1062963869524000848) (lf 6241820749) (lf 6241820749))) (node (node (lf 909820592747806859) (lf 3539291) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 26941189316623) (lf 783720902826508332) (lf 26941189316623) (lf 26941189316623)) (node (lf 5302214667) (lf 6641611587432091074604) (lf 5302214667) (lf 5302214667)) (node (lf 16443547813) (lf 9002749775282748817420) (lf 16443547813) (lf 16443547813))) (node (node (lf 3422740499) (lf 112163273441356) (lf 3422740499) (lf 3422740499)) (node (lf 93091568025198314593222676) (lf 7895918115857467949080) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 1008921229187940496) (lf 7896071250339426730030) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 139104664576213) (lf 9076861015148939018260) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 1677910037) (lf 1008893184392585246) (lf 1677910037) (lf 1677910037)) (node (lf 11511056563710617616408) (lf 918817892102406168) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 119311441748119) (lf 1008906378532208694) (lf 119311441748119) (lf 119311441748119)) (node (lf 3227907) (lf 9002893903664964468772) (lf 3227907) (lf 3227907)))) (node (node (node (lf 4764803079) (lf 3506497) (lf 8707800059272789360708) (lf 4764803079)) (node (lf 1368103) (lf 117660831105102) (lf 1368103) (lf 1368103)) (node (lf 614467) (lf 8265105202209998159902) (lf 614467) (lf 614467)) (node (lf 6376054863) (lf 7674521149379438624776) (lf 6376054863) (lf 6376054863))) (node (node (lf 13758505101) (lf 3285391) (lf 13758505101) (lf 13758505101)) (node (lf 131403384971431) (lf 1008901983707070510) (lf 131403384971431) (lf 131403384971431)) (node (lf 100344827885064449117683724) (lf 7527091331768779194412) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 15772246187) (lf 8707529813608332689422) (lf 15772246187) (lf 15772246187))) (node (node (lf 99516071190675) (lf 10201096216) (lf 99516071190675) (lf 99516071190675)) (node (lf 134702322458773) (lf 6641602569237720039448) (lf 134702322458773) (lf 134702322458773)) (node (lf 64327135158341) (lf 1135002771931119662) (lf 64327135158341) (lf 64327135158341)) (node (lf 16577781975) (lf 7305739397988488773654) (lf 16577781975) (lf 16577781975))) (node (node (lf 84628054252196339615170568) (lf 14228414548) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 516139) (lf 98966650126366) (lf 516139) (lf 516139)) (node (lf 5973401685) (lf 963875879145553984) (lf 5973401685) (lf 5973401685)) (node (lf 3195149) (lf 8707836070477622345764) (lf 3195149) (lf 3195149)))) (node (node (node (lf 13356032135) (lf 3391821) (lf 9002983999846767853648) (lf 13356032135)) (node (lf 15772000427) (lf 819738704729260056) (lf 15772000427) (lf 15772000427)) (node (lf 8412634141899923931268) (lf 138550545711156) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 141302345490649) (lf 7674674271766769500168) (lf 141302345490649) (lf 141302345490649))) (node (node (lf 87420906365067) (lf 3539321) (lf 87420906365067) (lf 87420906365067)) (node (lf 1369129474381430828) (lf 109964048859200) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 8707854109071898132676) (lf 7896125292435443646508) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7449960527) (lf 1153018271159943182) (lf 7449960527) (lf 7449960527))) (node (node (lf 47830836387863) (lf 89620398850072) (lf 47830836387863) (lf 47830836387863)) (node (lf 101717107957927) (lf 7822203197156533583896) (lf 101717107957927) (lf 101717107957927)) (node (lf 134704738771155) (lf 8265006135112823734324) (lf 134704738771155) (lf 134704738771155)) (node (lf 14020088513050675347516) (lf 8781713111068560949270) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 253979) (lf 1135001675037114412) (lf 253979) (lf 253979)) (node (lf 8389107765) (lf 7822194193255813709854) (lf 8389107765) (lf 8389107765)) (node (lf 123709622493385) (lf 1135023667752697940) (lf 123709622493385) (lf 123709622493385)) (node (lf 3244321) (lf 8707691961886615994416) (lf 3244321) (lf 3244321)))))) (node (node (node (node (node (lf 155659) (lf 3309861) (lf 9002893910262034235440) (lf 155659)) (node (lf 12617678988) (lf 1008901980485607470) (lf 12617678988) (lf 12617678988)) (node (lf 16980123837) (lf 7084333437505344225310) (lf 16980123837) (lf 16980123837)) (node (lf 1008925627905638552) (lf 8265096220299510841420) (lf 1008925627905638552) (lf 1008925627905638552))) (node (node (lf 145136138895364) (lf 3359055) (lf 9076861048134287851600) (lf 145136138895364)) (node (lf 1417261) (lf 954846693550620696) (lf 1417261) (lf 1417261)) (node (lf 1468220762288046086) (lf 116560447045686) (lf 1468220762288046086) (lf 1468220762288046086)) (node (lf 9445746397716005191888) (lf 7305793433487435923464) (lf 9445746397716005191888) (lf 9445746397716005191888))) (node (node (lf 96217938911371) (lf 3416479) (lf 96217938911371) (lf 96217938911371)) (node (lf 105564995961004) (lf 1135012668878323776) (lf 105564995961004) (lf 105564995961004)) (node (lf 8707854109071898083468) (lf 1135001672419491884) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16040943791) (lf 9076861011850404134926) (lf 16040943791) (lf 16040943791))) (node (node (lf 84022336846697872777953286) (lf 963877532842246168) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 135802505339063) (lf 7084360455804573614104) (lf 135802505339063) (lf 135802505339063)) (node (lf 121510599237781) (lf 963880283500363828) (lf 121510599237781) (lf 121510599237781)) (node (lf 141304224719069) (lf 1153055655092715542) (lf 141304224719069) (lf 141304224719069)))) (node (node (node (lf 7158066364012550996100) (lf 3457327) (lf 1153052358302613552) (lf 7158066364012550996100)) (node (lf 4362330137) (lf 918841539252813888) (lf 4362330137) (lf 4362330137)) (node (lf 12953575583) (lf 7822239229252087496734) (lf 12953575583) (lf 12953575583)) (node (lf 1827037) (lf 882787998591647766) (lf 1827037) (lf 1827037))) (node (node (lf 900803498022609028) (lf 3408215) (lf 1153055660998295662) (lf 900803498022609028)) (node (lf 103915728511117) (lf 11543904300) (lf 103915728511117) (lf 103915728511117)) (node (lf 114912455598217) (lf 117661435084876) (lf 114912455598217) (lf 114912455598217)) (node (lf 1892515) (lf 6051198665889813790732) (lf 1892515) (lf 1892515))) (node (node (lf 114910844559501) (lf 95668451541038) (lf 114910844559501) (lf 114910844559501)) (node (lf 31339638579221) (lf 1135030261064368224) (lf 31339638579221) (lf 31339638579221)) (node (lf 1712209) (lf 7084369475098456277038) (lf 1712209) (lf 1712209)) (node (lf 16443662547) (lf 7969822183543728963604) (lf 16443662547) (lf 16443662547))) (node (node (lf 100615985488007) (lf 109964250300446) (lf 100615985488007) (lf 100615985488007)) (node (lf 1515577) (lf 864774696573861912) (lf 1515577) (lf 1515577)) (node (lf 65426781003847) (lf 864791189248278582) (lf 65426781003847) (lf 65426781003847)) (node (lf 140753462083774) (lf 9076590807967389319204) (lf 140753462083774) (lf 140753462083774)))) (node (node (node (lf 10000375941) (lf 3277113) (lf 8707836081472738623544) (lf 10000375941)) (node (lf 1351717) (lf 138551887888451) (lf 1351717) (lf 1351717)) (node (lf 106115557171377) (lf 7822338308443889827870) (lf 106115557171377) (lf 106115557171377)) (node (lf 16980386013) (lf 1108015258960576620) (lf 16980386013) (lf 16980386013))) (node (node (lf 9887797121270128132100) (lf 3440993) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 61026049777679) (lf 918828891647868972) (lf 61026049777679) (lf 61026049777679)) (node (lf 1679437) (lf 8264925065921484406828) (lf 1679437) (lf 1679437)) (node (lf 16040911015) (lf 7969822179145682452492) (lf 16040911015) (lf 16040911015))) (node (node (lf 14161207443) (lf 117657408552995) (lf 14161207443) (lf 14161207443)) (node (lf 134702322573477) (lf 98966247473176) (lf 134702322573477) (lf 134702322573477)) (node (lf 1728595) (lf 954873083842953262) (lf 1728595) (lf 1728595)) (node (lf 1135041812513980596) (lf 7305649325995941199894) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 5972893719) (lf 13087637548) (lf 5972893719) (lf 5972893719)) (node (lf 864792845495992472) (lf 963853888912998424) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 135804250415255) (lf 109964048318528) (lf 135804250415255) (lf 135804250415255)) (node (lf 3416479) (lf 8707755005684329529380) (lf 3416479) (lf 3416479)))) (node (node (node (lf 4764917767) (lf 3227973) (lf 9003074065242245660740) (lf 4764917767)) (node (lf 819750800901554310) (lf 1135023662652096579) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1728707) (lf 116559775957036) (lf 1728707) (lf 1728707)) (node (lf 1843423) (lf 7674584199774221926408) (lf 1843423) (lf 1843423))) (node (node (lf 7527046280383705464964) (lf 3359091) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 7010555477762724118670) (lf 918833289694380084) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 130306155323595) (lf 864785691690139692) (lf 130306155323595) (lf 130306155323595)) (node (lf 8389500973) (lf 6789140487533087719438) (lf 8389500973) (lf 8389500973))) (node (node (lf 12147957909) (lf 810737553325326360) (lf 12147957909) (lf 12147957909)) (node (lf 9002857884217955877012) (lf 774702704026288152) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 64327403610133) (lf 9298167915131978907694) (lf 64327403610133) (lf 64327403610133)) (node (lf 974905) (lf 1153022669743390742) (lf 974905) (lf 974905))) (node (node (lf 119307280507017) (lf 16913031292) (lf 119307280507017) (lf 119307280507017)) (node (lf 1548467) (lf 10603839518) (lf 1548467) (lf 1548467)) (node (lf 6510288981) (lf 9298113881832055013440) (lf 6510288981) (lf 6510288981)) (node (lf 3211535) (lf 9003074047650059616292) (lf 3211535) (lf 3211535))))) (node (node (node (node (lf 1204357) (lf 3227943) (lf 1153030368069730352) (lf 1204357)) (node (lf 120958896734348) (lf 109963242922036) (lf 120958896734348) (lf 120958896734348)) (node (lf 1548461) (lf 8264925058224903012382) (lf 1548461) (lf 1548461)) (node (lf 778333) (lf 963886874261880910) (lf 778333) (lf 778333))) (node (node (lf 84122371432583) (lf 3490127) (lf 1153056758496673872) (lf 84122371432583)) (node (lf 59926672416805) (lf 10604380190) (lf 59926672416805) (lf 59926672416805)) (node (lf 1035945575462789314) (lf 112163071557696) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 1153045214564909264) (lf 7969885227341442498568) (lf 1153045214564909264) (lf 1153045214564909264))) (node (node (lf 783705509597364358) (lf 3539325) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 105564995944592) (lf 117661167124566) (lf 105564995944592) (lf 105564995944592)) (node (lf 44535523106831) (lf 8265105209906579554348) (lf 44535523106831) (lf 44535523106831)) (node (lf 7449976913) (lf 8707538824106122330132) (lf 7449976913) (lf 7449976913))) (node (node (lf 87421443301523) (lf 1134990677303123992) (lf 87421443301523) (lf 87421443301523)) (node (lf 100617327796375) (lf 7822230218754297856024) (lf 100617327796375) (lf 100617327796375)) (node (lf 121510330671253) (lf 7822338320538517733428) (lf 121510330671253) (lf 121510330671253)) (node (lf 1153060609204125884) (lf 7305658340891777351716) (lf 1153060609204125884) (lf 1153060609204125884)))) (node (node (node (lf 2483101701) (lf 3244337) (lf 7969876246530466807864) (lf 2483101701)) (node (lf 158333969612824) (lf 963875879145463872) (lf 158333969612824) (lf 158333969612824)) (node (lf 1564855) (lf 7527136360068471586846) (lf 1564855) (lf 1564855)) (node (lf 1827019) (lf 936838890701586468) (lf 1827019) (lf 1827019))) (node (node (lf 2885804043) (lf 3539287) (lf 2885804043) (lf 2885804043)) (node (lf 6936768500368374268044) (lf 1638544) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 936859236700815496) (lf 15033172046) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 1990851) (lf 6789140486433576091660) (lf 1990851) (lf 1990851))) (node (node (lf 936845489248256140) (lf 100065222352950) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 64325255864357) (lf 6641539518842936737816) (lf 64325255864357) (lf 64325255864357)) (node (lf 6510223437) (lf 7822239238048180518958) (lf 6510223437) (lf 6510223437)) (node (lf 16309182643) (lf 7674737328758622568468) (lf 16309182643) (lf 16309182643))) (node (node (lf 6715326495144419672198) (lf 86866653634590) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 35737953558553) (lf 9298023787849274884120) (lf 35737953558553) (lf 35737953558553)) (node (lf 103367511432038939215151174) (lf 1008916279908368438) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 17248821441) (lf 7674674287159932289060) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 13221666949) (lf 3473723) (lf 9076861034940148318264) (lf 13221666949)) (node (lf 99517413499013) (lf 954875276826345539) (lf 99517413499013) (lf 99517413499013)) (node (lf 869299194305118384) (lf 954849988058923038) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 16980353229) (lf 5534689829625983565832) (lf 16980353229) (lf 16980353229))) (node (node (lf 112709673787531) (lf 3539297) (lf 112709673787531) (lf 112709673787531)) (node (lf 131403519221931) (lf 1135001673762045996) (lf 131403519221931) (lf 131403519221931)) (node (lf 59928820162629) (lf 7527082324569524437036) (lf 59928820162629) (lf 59928820162629)) (node (lf 1925227) (lf 7969876222341210996748) (lf 1925227) (lf 1925227))) (node (node (lf 46732801122323) (lf 138548129792067) (lf 46732801122323) (lf 46732801122323)) (node (lf 134702859493557) (lf 112160387203096) (lf 134702859493557) (lf 134702859493557)) (node (lf 14430150867) (lf 918829986730311726) (lf 14430150867) (lf 14430150867)) (node (lf 1135041811574325428) (lf 9002749780780306956310) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 3825410069) (lf 12886237248) (lf 3825410069) (lf 3825410069)) (node (lf 105565532897432) (lf 8265096191712208519192) (lf 105565532897432) (lf 105565532897432)) (node (lf 8191327264458147414166) (lf 1135017070146060352) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3383707) (lf 1153030367264423972) (lf 3383707) (lf 3383707)))) (node (node (node (lf 11208302727) (lf 3162439) (lf 8707800060372300988486) (lf 11208302727)) (node (lf 8486322024707295297670) (lf 1135030262339436640) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 117111747322053) (lf 117659421818926) (lf 117111747322053) (lf 117111747322053)) (node (lf 1826975) (lf 7969786148149640167432) (lf 1826975) (lf 1826975))) (node (node (lf 43433863536651) (lf 3252619) (lf 43433863536651) (lf 43433863536651)) (node (lf 8781505959783715618958) (lf 864791193677463606) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 130305886871693) (lf 9298023798844391161900) (lf 130305886871693) (lf 130305886871693)) (node (lf 139104127590573) (lf 7969732108252646506510) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 12147925125) (lf 864780748853870616) (lf 12147925125) (lf 12147925125)) (node (lf 65424767508519) (lf 9297933715856727310360) (lf 65424767508519) (lf 65424767508519)) (node (lf 64327135043605) (lf 8264961099116549947444) (lf 64327135043605) (lf 64327135043605)) (node (lf 7852466233) (lf 8707800033984021921814) (lf 7852466233) (lf 7852466233))) (node (node (lf 119309428007061) (lf 864785690951942188) (lf 119309428007061) (lf 119309428007061)) (node (lf 1466539) (lf 138549069316126) (lf 1466539) (lf 1466539)) (node (lf 12691792317210438565912) (lf 112163608445004) (lf 12691792317210438565912) (lf 12691792317210438565912)) (node (lf 3293461) (lf 8707800042780114944038) (lf 3293461) (lf 3293461))))) (node (node (node (node (lf 1204359) (lf 3375405) (lf 1153035865627951152) (lf 1204359)) (node (lf 52231030431767) (lf 1008905279020490804) (lf 52231030431767) (lf 52231030431767)) (node (lf 4362592311) (lf 7527082316872943042590) (lf 4362592311) (lf 4362592311)) (node (lf 778323) (lf 1135030259721961550) (lf 778323) (lf 778323))) (node (node (lf 110510650499205) (lf 3342673) (lf 9076897081329353392216) (lf 110510650499205)) (node (lf 90673421238059478307651620) (lf 819742003264143390) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1035945575395639430) (lf 138551351017536) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1892581) (lf 8781587002582412951560) (lf 1892581) (lf 1892581))) (node (node (lf 79724190736521) (lf 107212585435160) (lf 79724190736521) (lf 79724190736521)) (node (lf 12282405043) (lf 954875280852942924) (lf 12282405043) (lf 12282405043)) (node (lf 61029271330887) (lf 7084360467899201519662) (lf 61029271330887) (lf 61029271330887)) (node (lf 893009) (lf 6789140490831622602772) (lf 893009) (lf 893009))) (node (node (lf 100615985504407) (lf 774706001822973982) (lf 100615985504407) (lf 100615985504407)) (node (lf 135802505322663) (lf 7084369463003828371480) (lf 135802505322663) (lf 135802505322663)) (node (lf 9003002018649834406036) (lf 963869282075787316) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 17249001695) (lf 6789194542823244169252) (lf 17249001695) (lf 17249001695)))) (node (node (node (lf 4630618117) (lf 3506485) (lf 7969885253729721565240) (lf 4630618117)) (node (lf 303139) (lf 112163608428611) (lf 303139) (lf 303139)) (node (lf 1581121) (lf 8265006123018195828766) (lf 1581121) (lf 1581121)) (node (lf 6510321749) (lf 972885279906660420) (lf 6510321749) (lf 6510321749))) (node (node (lf 11476787339) (lf 3440987) (lf 11476787339) (lf 11476787339)) (node (lf 8707709974640019669132) (lf 14362476630) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1663051) (lf 123159664394326) (lf 1663051) (lf 1663051)) (node (lf 15906676933) (lf 7969732107153134878732) (lf 15906676933) (lf 15906676933))) (node (node (lf 1543675923) (lf 107215269789760) (lf 1543675923) (lf 1543675923)) (node (lf 93091568025198314593337380) (lf 7526983234382605828120) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 123709085556881) (lf 7527136368864564609070) (lf 123709085556881) (lf 123709085556881)) (node (lf 7852433461) (lf 1153035863748902932) (lf 7852433461) (lf 7852433461))) (node (node (lf 7896026205551489900678) (lf 963857187447791646) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 4362543157) (lf 963880281621315608) (lf 4362543157) (lf 4362543157)) (node (lf 103367511432038939215052822) (lf 7896125297933001785398) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 3187075) (lf 7305793448880598712356) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1006706695) (lf 3408193) (lf 9002902928456405270596) (lf 1006706695)) (node (lf 1026915284114751620) (lf 1135019269370642508) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1153027620096901296) (lf 7896161313535881281566) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 6510338135) (lf 8707529810309797806088) (lf 6510338135) (lf 6510338135))) (node (node (lf 95117487743109) (lf 3391851) (lf 95117487743109) (lf 95117487743109)) (node (lf 105015240155279) (lf 918829991159496750) (lf 105015240155279) (lf 105015240155279)) (node (lf 59928551661581) (lf 8264952087519248678956) (lf 59928551661581) (lf 59928551661581)) (node (lf 15906726059) (lf 9002983962463372509196) (lf 15906726059) (lf 15906726059))) (node (node (lf 10182981044251920580612) (lf 878288798956634136) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 103915996881045) (lf 123155503644696) (lf 103915996881045) (lf 103915996881045)) (node (lf 8929188018558074372242) (lf 9298077843139431333934) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 7986667575) (lf 7674638250666331865110) (lf 7986667575) (lf 7986667575))) (node (node (lf 3825410057) (lf 13691543628) (lf 3825410057) (lf 3825410057)) (node (lf 499739) (lf 9298167903037351002136) (lf 499739) (lf 499739)) (node (lf 9076798001593970114710) (lf 8265060184905422045248) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3260681) (lf 9002947946860493013028) (lf 3260681) (lf 3260681)))) (node (node (node (lf 13355835527) (lf 3293511) (lf 1153035867104346182) (lf 13355835527)) (node (lf 7181033515) (lf 774702708455473176) (lf 7181033515) (lf 7181033515)) (node (lf 125908377247941) (lf 13423247412) (lf 125908377247941) (lf 125908377247941)) (node (lf 6510288977) (lf 1153018270757289992) (lf 6510288977) (lf 6510288977))) (node (node (lf 9961593097067773902854) (lf 3449251) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 3288719405) (lf 954863186225037366) (lf 3288719405) (lf 3288719405)) (node (lf 130306155323533) (lf 1008916279237279788) (lf 130306155323533) (lf 130306155323533)) (node (lf 1135037413930401964) (lf 1153011674090078222) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 7822230218758660702340) (lf 918823944382414872) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 93696104730989123407855638) (lf 900815593186639896) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 102762974708232082422267924) (lf 864790089736650804) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 1007723) (lf 9002983967960930648086) (lf 1007723) (lf 1007723))) (node (node (lf 972878684850667668) (lf 954857684640227372) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 4362575917) (lf 7084324430306089467934) (lf 4362575917) (lf 4362575917)) (node (lf 123709622509769) (lf 138551887888462) (lf 123709622509769) (lf 123709622509769)) (node (lf 3359007) (lf 9076861025044543668262) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 1335435) (lf 3506477) (lf 8781713125362212110384) (lf 1335435)) (node (lf 104464276177038) (lf 1135007169977540662) (lf 104464276177038) (lf 104464276177038)) (node (lf 4228309023) (lf 8264952079822667284510) (lf 4228309023) (lf 4228309023)) (node (lf 679963) (lf 1098953083653939208) (lf 679963) (lf 679963))) (node (node (lf 7379382255801213173892) (lf 3473749) (lf 1153052362329145452) (lf 7379382255801213173892)) (node (lf 130304007577771) (lf 86871082909726) (lf 130304007577771) (lf 130304007577771)) (node (lf 119311039013063) (lf 14362935382) (lf 119311039013063) (lf 119311039013063)) (node (lf 1876131) (lf 9002983960264349253640) (lf 1876131) (lf 1876131))) (node (node (lf 114908697059465) (lf 1335440) (lf 114908697059465) (lf 114908697059465)) (node (lf 16308953267) (lf 123154966773838) (lf 16308953267) (lf 16308953267)) (node (lf 100948774286038799349235726) (lf 7822230230848925761582) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 1657385143260282928) (lf 7969732111551181389844) (lf 1657385143260282928) (lf 1657385143260282928))) (node (node (lf 118209782161559) (lf 864777994370547742) (lf 118209782161559) (lf 118209782161559)) (node (lf 9076653869361651925142) (lf 8264961083723387158552) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1761367) (lf 8265096207105371308084) (lf 1761367) (lf 1761367)) (node (lf 16577847519) (lf 7969786163542802956324) (lf 16577847519) (lf 16577847519)))) (node (node (node (lf 9463472261) (lf 3424567) (lf 8781587028970692018232) (lf 9463472261)) (node (lf 1351843) (lf 13422411843) (lf 1351843) (lf 1351843)) (node (lf 4362543153) (lf 954873082769211422) (lf 4362543153) (lf 4362543153)) (node (lf 8389369941) (lf 140751447654427) (lf 8389369941) (lf 8389369941))) (node (node (lf 1155085) (lf 3162463) (lf 1155085) (lf 1155085)) (node (lf 61026184060967) (lf 810742500590780460) (lf 61026184060967) (lf 61026184060967)) (node (lf 15772262603) (lf 7084333445201925619756) (lf 15772262603) (lf 15772262603)) (node (lf 15369543845) (lf 9076536751577721241612) (lf 15369543845) (lf 15369543845))) (node (node (lf 10134659219) (lf 9664315459) (lf 10134659219) (lf 10134659219)) (node (lf 101716973740197) (lf 8264852997332330070040) (lf 101716973740197) (lf 101716973740197)) (node (lf 114912656949392) (lf 8265006131814288850990) (lf 114912656949392) (lf 114912656949392)) (node (lf 139104664461525) (lf 6125057705276382412822) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 13745439023113) (lf 1134996726899245086) (lf 13745439023113) (lf 13745439023113)) (node (lf 106115288719541) (lf 7822338305145354944536) (lf 106115288719541) (lf 106115288719541)) (node (lf 122610110881991) (lf 1135007169977630774) (lf 122610110881991) (lf 122610110881991)) (node (lf 3260675) (lf 9076680879959936892964) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1543626759) (lf 3522881) (lf 9002947964452679057476) (lf 1543626759)) (node (lf 10846928735012479320070) (lf 123151745400899) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 680003) (lf 9298122870339612098590) (lf 680003) (lf 680003)) (node (lf 6376054815) (lf 7969669054559328321544) (lf 6376054815) (lf 6376054815))) (node (node (lf 112711552868493) (lf 3375473) (lf 112711552868493) (lf 112711552868493)) (node (lf 131403384971407) (lf 1135002773273673774) (lf 131403384971407) (lf 131403384971407)) (node (lf 100344827939109294114947084) (lf 7822239236948668891180) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1071986469458493610) (lf 6051207674188580175886) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 117108257235091) (lf 774708756306296856) (lf 117108257235091) (lf 117108257235091)) (node (lf 6936804533563976614036) (lf 6715389545532692463640) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 46734814781461) (lf 7896161322331974303790) (lf 46734814781461) (lf 46734814781461)) (node (lf 16577650871) (lf 7674674279463350894614) (lf 16577650871) (lf 16577650871))) (node (node (lf 84122774184073) (lf 15033720928) (lf 84122774184073) (lf 84122774184073)) (node (lf 417835) (lf 100066161770526) (lf 417835) (lf 417835)) (node (lf 48934106603545) (lf 1008911876090347584) (lf 48934106603545) (lf 48934106603545)) (node (lf 3244301) (lf 8781623046772594769956) (lf 3244301) (lf 3244301)))) (node (node (node (lf 7305658333200028598407) (lf 3440973) (lf 9076770976141740277840) (lf 7305658333200028598407)) (node (lf 11745452171) (lf 864774701003046936) (lf 11745452171) (lf 11745452171)) (node (lf 8412670170696942895236) (lf 105565330604086) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 141302345490641) (lf 7969822176946659196936) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 96216999387275) (lf 3187075) (lf 96216999387275) (lf 96216999387275)) (node (lf 106114751783085) (lf 918839886764146752) (lf 106114751783085) (lf 106114751783085)) (node (lf 8117504253868195217548) (lf 8265060173910305767468) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7449960495) (lf 1153022669206519822) (lf 7449960495) (lf 7449960495))) (node (node (lf 47832447000599) (lf 83568118751256) (lf 47832447000599) (lf 47832447000599)) (node (lf 101717107957911) (lf 7895990173451506008088) (lf 101717107957911) (lf 101717107957911)) (node (lf 119311307530389) (lf 9298023803242437673012) (lf 119311307530389) (lf 119311307530389)) (node (lf 14020088513050675216444) (lf 9003074039953478221846) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 221203) (lf 1135001672419401772) (lf 221203) (lf 221203)) (node (lf 8389107757) (lf 7895981169550786134046) (lf 8389107757) (lf 8389107757)) (node (lf 123709622493337) (lf 1008923977697722454) (lf 123709622493337) (lf 123709622493337)) (node (lf 3277089) (lf 8781478938181588418608) (lf 3277089) (lf 3277089)))))))
set_option maxRecDepth 524288 in
private def p37360 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x14cc3a7522ba45235fc1ff8ccaa4530fe41fa83f719b1489e3139225885e1e920dbc03f013a005407341b3836e005c0d95223847e0124129474f8c8617f434447498e9e1a6c3a446f9803a034c86446f78df21a6437b52218d1612ac346521f87ca1eac3d3521d8532486e485881d91ca207290cc7350e6e379a90bc90f21b220864308820a42b09cc16452138b0218ca482c905120e2092908c7250d761d1a907c3e5241b19a4112520b870e0e041f8426f885a10c413752098cce1a22903c13f0361481635b84fb0df1480e81f870d2079092e11b8035052a092a900c13f02ed47fe058810ea3fb02c408551fb8162039a8fcc66f0449404e808870d202546c618983e32362240a873d0e70c6547b60b191eca3ef1b2c13751f58f5e1a3a271c42509c547ce087827b01620ada8f8c4610c86191424051318852114a348d13104451a3e34886270d1d21461f1886110a120fe47b883ea3df118435d84810c9a164410551ed8c9a082a8b1c4610d7e458c0b18480a3d719a434448eb920223aa8f4c0b10219479e121827b004d47968e2808aa39301748e4436f86de098a8f1c2bd15a94786212844ea3bf0aec385509788b61212829d0530eda1dac8255053a0a61dc484b51dd8a5e2ac2476c8dd11d9476e18b83f0a3b3090436386b2a3af1e741f851d584c6474e85f87d0a3a3051c2de8556a39f1b1c037826aa39b4734576873315d5473639a87371649200e40191cb92021f4a417c8ef105d224e8d08892a393116c24291c7810e471643788ff0fa1470e00b801d0219470613c82e6a37f143c58551bd8ae246ee484889d91ee227285cc775217146e623084a9008a11fa8dbc213153546d622d8239101621bc1318757090d46ce35a87850de242bc37951b19222212a8d7c5fd0f6546b632c8678a3572d5c2968b50a353106422051a7921223d63b987c98f9223d28d2c3f90ef9468e31d877aa34323fc43747c58f8a21b28cfc23704951df63ba877ca33b29d41dd8aaca337084c547477b8eea1dea8ccca8914fa061453951978eea0ff43be519586860fc28c9c45908d54646385827907e11c9e3938632a31f0cb401c824ca31b1d0c3c7518b886a088a8c4c4b90c72136a8c3c66f086a1e9a861c42d21854616335875f0f491cf639f873d0d65460e1ff86eb0f0145fe21486670f5e1e9436184070c8e1e4436991768c27199c8bf44e384f20bfc17644dd89ba184c27151818c821b9485c517f8f5e45f621487a6a2f744443fc51798c9e1e428bbc78f0f221c9435a86b2a2eb001c002845789a2031222ac23f00861af41a98258814f115c1f28454814b029c00580a48f77013c23d47b980121eec3dc51738db213128b8c0b509d2039a8b7c07b22dd43ee17f90faa2df118c2e586c9092d45b621987a8a2a709048b6512988c6454a089d1290d9a118c08981ab092d45b61c4826c8fdf163430347c3900e05543e187eea2d71b24392838d0ec10c7e18f83f0a2d30c5c1ce5167809e05da83fc04f0b2205da821d07f20761d94821507f8ee21d9c83f5165827e06d2423c8dd108d458e230823f00a2009a8b0c54f0c65457e1a3835907e1457613c82aea2b724043f548db91fe236a8acc6bf00a211f2435c8c110d5455e4808802a2ab1c943b051538b8a127c24a515182820fc2404c7c510110b4605e802685970b4416583f0a23f447c23648b191ba22c28a7c0b9021945362318490a297118c24951498d8a1b34174514188c645028a3c65b0cc234123fdc7cb0ff545168908902a28709bc36386cb0f5145063668492a27f1b2c136513d828a06ba89dc13f035d44e62998688a26f19248565135881e42aa443c8871222230a899c17102c6009a855c64d215544c60a283f0a25f1b24896c463092d44ae23186cd092d44a612086cd04dd449e2028452a24b191429984fe8fbf23bc3ef51238fda0562890c911110d447e0ac911d90d2446e46e87eca2331c943a248398c8a13fa3e6c7cd1071445e4808864914b1b34136488d922222923e5c7cb111920664838818a22b42dc4625113914a244448148ad919a22b2888c7c91151443e45688cd10854436328910b880a0832884c86b1182201a883c40321e142be32890aea20b194c881c4130419440639a83fd0efd43fe36986f2a1fb20d447b890891c71f2c47150fb8806113a87cc3c5216543de1f782f0a1eb038c10650f3848609141f850f184f20ad23e7c7cf10760dda877c417218943b68678440a1d70fe41fb8cf8a1d3042411250e7828e088a419c9071065439623284670c65438e3928748a1c317742a48574a1bf15242d950dd87f2106c17d90db8dce434286cc6e70531435e18b90d584f210241f850d385f62b12868c775076e1cd4220877d219f42dc42b50b58a8e18ca3e3c77507fe1b9c38f88df11c21f3c3e38887120a1e0430790b4a19b0eec1db8b88a197102c0b3820aa1930834104840b02ed431e16483df06ed43161898376a187065c11150c18d7611fa85fc8ff1015044608880150225234629b8533155d217e3e6885e90571f3441547b78f6e234434a50bd833607e2413c8e5104d208e4888822a17704fc01350b98e3e1e0447090b7920e24123fbc9110fed42d63098522a167100422750b187ba0a62857c0e5215b103c10650ab82d2082a854c6a90d42088c0cc81970ec1) (ReplayFast.packedGroup 6 0x47547c852b180ee44b215fc2bf1fa113ae94d8eec857f399c7e1805d08b64d1c2758f9125623ebc15f859f090e21dc437932f118223fc40987d125420dac1e681c31e92171c7ec87631fae0d5499f42bfa5623ebc2758f911f864d1c73393491e924d2c95a93491e924ac47d784eb1f223f0c9a38e67027e0afc257858b009e05dc1aa8fd7263a1d8c7ec531d871a4b941e781b5084e01cc98e42bf80ba18242c582bf1f7200c4043534b80020afe11c805d05e61f643e888c111fe204c8da92a104c24a6c7ec836b057e3bb497283cd079e3f5410d84010f2a114a9a4c4eb1f223f0c733805d266f4b4499b53318e4a4ae635d92b8a563399c7e19347256212bc3b687671fae3f647ed86bb0b124a9c99c52b183ae2d32275c24126923ebc2758f4900f20e2413686c7266113ae7e1845b1cce0174275859f090e070c99752af8d964aba275d3491f5e3f0c73384eb25623d22275ce6703864d247d78fc3268e399c02e845b265e2d3492884af1fb21b2c1c583cd079e45543b084010d361cb439584eb06cd4d267e18e6726923d240eb805d265e1db43b38fd71fb21c943658399252d4d2602e845b03924cbc9289336a68f399c02e81bb265e116c24393431f5e07a47a485ad266d4d163b38fd8a6871d9c99b53418daa18ca99fcf1d005a4cf60e68088a5634ac41c481e900f24cf2958c05d08b60e240f48079265e121c2cf81b5036604d409f82111e3a00b404487d30faa240447787eb0ffa4cfc9588606a67f15640ab533d836a04fc95a533b8ec61c6438a8fdb1fae3f4c7ea932d8d6a1b4c8f8c7850de113ae22d932f090e167c23081ef265a013c30384810cce47c431984eb26731c647e953379fb24cd67ed93338f2a4cc638a8fd4a65f21bc47f87d100014cb622d85590b163ee4018846d23960222995c1370382062a991c1eb264515fe2bf8632a653118c03d85cb0929124e231807109254c9e10881b08fcb23fc3f252e583d24b92992c1ed2647010405153218cce1a3298fc007030d212e488884b07c54bf60e392fca4f7084c93d531d8b8e47e40d9529b84724a6a98dc45b090e21d446e87f310e224043f5813703160dac0aa832307994c66226830ca62f10d48fc53158a36425a989c0f32391497e354870a86e316b41b8925ea6233d2477682131f3a04c421f8a8f155a4c3e213821ea61b0db4950530b848222922cec041013916662cc86290b394b7e03492dea613084c7764b899e3a3ebc7eb836506622e22983c64d22154bee97d8872a60b06f478e5303806e04dc2b28156a60319b497fc42704494bf6031845b0b46084c243925510e6001c97dc8ef0fd203d297cc2090c9a1924306447f88c211fa97bc0690246047475a8eed0156146c163909701f24bd69208872a5e7193410452f18d321c2a977c2bb06114bb6211839b07ce113a975c21317c54ba601d8565026e11b40c5886325cf23fc3f852cf88c2012c967434d869a0f42972c5c7071a06ca971c2cd07e14b861a6834107e14b7e947927d06df08e41b752dda1ae0c3a96dd11d08d94b661c08387054d4b5e39683f0a5ab0c8c1a6834f1e3a3f5c2b7813702b14b4e15d810ea5a3116c1ba9251254249f693e8876a59f13ec23e52cd89f213b431952cb811200b478e52c98b8e06d2963c45b06d60e349508f49102a168c4298879090d4b169628fda853f0b3414f80b705094b1622691aea58707841e652c187220e5c1f852bf8f0a1d1c8d78323257b10dc1de52bb9202234c34a51af8f0a46bc3a252b98b220d543a552b786aa4ad60e68f1ca56702c408c810ea56319c4118408d8da61bd2045c43307e10006045800101194abe1c5826ca55b1164018846ca5571b4c38552a983c24592935d26b0de14a9e39287850e894a9614083f0a397472c43252a380621752950c23904c54a7e120826ca53b10d433787a4a3ab08e40e4836d23aa022a94dc2bd04c14a663ca8fd4a52f116c3b0859f090d47968f28486a52b21dc93e8260a5273f54948c7951fb54a3e22d85a1090d4a360f880a4a51710d4944c66f04454a1e35d858908fd49e60e580891fb61f6446088130e1a49e47ea42a7854e0a741f85285a22e21c2941c00b002e4a062c6835502ed48de11c81c506da061c91b8262a4ff1d843618612a4fb2304409527b837607c40f58fd11e3a168c09b9254a4ef11643868fd51fb649e440a885310f2494493b5279a4b249de3ca8fd8a4eb00c423552738b8216f43195271857e0982937c2390d2949b63c286f324d71aa43a245d588b2158c23645d38ba618b42ea52698bea499e2a785d0a4cb1594236526380ae3bb2930c45900ce16b492fd25124a6062a8dcc6bb0b1246e2860c4612181497602c818b000a022292dc1c3011149661ba9238a4af1dc43b58faf06aa3f5a92ac45b090e0624929c36910e92ede0e585a3176d49462d68486a49f23043ec524d83ce01b405143a38d9201c424a43a187420fac1d1524b807e045c8fd524980be084c0c4518f846e463a923c74506361d2291cc2392471491621490f8a48708e415e826101ea203e407924191de1fa291fc00f001606ba91ec00b036148ee11c826123a6022291cc06504c5123e231848ea46f20441b4c8dd0fe50d961b483e706c948d632192338cca1a22452c07d114948c60b4864d0b2d48be2e1848ea45b)) (q (ReplayFast.packedGroup 6 0x116493248498e421f642cf82a91fa2399c7e1845b00ba121c438886f120223fc43287d10ed63f5c0ea8f1d0eca3f649988fb9006202242f5846c8fb31c841548fd11cce1d943b58fd91fae3f6c4058f910472016c4248f49071a45543ca86c91faa3f0c949845b1dda01cc9548f1d03aa1f6c3ec8853118221e440984850e020982424c7651fb21dac7eb880b1f22016c0e5884903aa022478e803126623ee2424c80b1f221f6c3ec8853118221e4409923906d645543648fc30fe3116c3f8480b8d960e2c8aa4721855213ae2758fd08d9f01ec895458f85a647fa1b7c07d22550afe2c792128553399c154859f06de170c7ec85c51e921d9c7d782bf1f3a1d8c7ed8fd70d9e3e4492c83751016204447f88dd0fa21fcc0e1925c8d9f1134120807d0d9a2294135837d05960d3c3c483d10bea1d22154c36f1cce212493a82a90e423d244248e670d9e3f643b18fdb1fae4cfc0f4813f0b1a0d5430381770e921a0c02391028d9f0aa41b787211e9201ec4248e67071a4a549ac42a986de1c847a4807b109207a473387d30fb20aa448088c11f22234c43288130472098c1b592a9036a3c74007802d24da3f6423187550ec63f6c7eb86951f72126c943469588b211ac34a84c70d9e1b8c7e991f18d6a47c2936c07b25523c74364932922aa126c7eb8fb923ef15bc8f2c45908d91c86733872103864d62390c36f08c61f4c3ec89011182234c40982a91f2208e492c826124723f641b586c90ec21c849488fd5058e1bfc776926f00ee11649a6849485531f4c480886510920dbc23182bf1f3a399c120807d0d9a1254452826b09360e2c1be82d505963ee47ec8fd508b200c423685590e1a1d8c7e98fdb1fae1ad4154926c90933ebc9ad82bf1f3a399c424805b00b2015c7c88f491dda0b4c8fb484986de1f64460881310924d143648c85a6920dac1cc92a11f2121261b78e671e9207243ec88c11092204c231876d0ece3f5c7ec8fdb0d921c949a4929106d63f5491c8f9100fa12543868fd30d6a4afa1b7ce671f8601741b7845b190a167c243886f11fe1f4496588771182204c15f8f9d23ca171c9ac8fd90ec63f5c7ed844d26aa3e4411c826306d64adc1e551e59e92399c7e18c850b3e070c8f2429f8dae0a7a8f2c45b1cce01748f252cb837607bc9654c859f860dbc9a98f4903d232147ec8e6700ba0afc7ce87631fb63f5c22693551f2246d447f87d126b2073478e8355027e16343049167095d4d561c483cea6a732147ec8fc306de399c02e845b24a216b443788ff0fa2070c0448b55005a07bc78e4c859f863214948836f25ca0e34337843503d20afc7ce87a7256b11341e75295a5524ad2949c239262a0b1c94a4c85857e3e747e1836f190a3e447a48e6703864a4c9ac53519fa61c3494c52938472399c02e845b0fb61f6442988c110f2204c242826125224d4a642cf491f8609041c586cb04da09a4219807505aa3bb47ea851b195a32140c2821f17cd0dbe7d792931f224d447a4836f0b8e4d121b7d2931f223ebc733805d26ba1f649aa88c11fb2204c1b7535d9f5e4d6e73381d726b3000473353558472116c3ed87d910a6230443c8813090a098c130836b26a94d5e36192aaa6ab4d2436193538e023f529a8ce6700ba4752949cfaf268a116c733805d2526167c243886f11fe1f447d785c71e92072400052939f5e4a4c7a4935126894a4e7d78e6703924d14733805d057e3e7494988530fb60002949c6cb048221e49a5826b00ea3bb498a9292a6a31b2c9a7c399269147de9a2807904820e648fb534b85a60b5477693151fa94d263b687610e4a3f5a99cc6b5254d0afe15f932fa66a498a988c241269149c612088a50716498e3b28fd883ab00b40ea80888fe3168c24344eb8ee23eba24bc23924e10afe15f8fd11cce4c4478e802d092e3ebc93a84eb0b3e170c2e28fd91e9206fc09b80890fb21f4493188c111fe274c40987f124b2062c7c8836b114913ae73382bf26223c7424b8faf005a0734275527580b64d2c1208f90a4c749d43e944eb857e3f44733926312b62d349a5808909d61f4c7ec92759202219493a44eb89d60222931c2bf1fa2399c17981e91e92016400087d30fb224044608865102613ac7ec927524b22abc7c881310d9a4ac2275c6c909d63e44120838b1149125e7e8932f03a6125c7a480010ece3f6436493392562498a99cc6c909d63e4412083991149125e9a281d3005a016404484630d9213ac7c8807d092d4c7631288a9915223dc45b5311857e3f4473393111f5e4c742e28f490386170c7ec81ef169a1d8c2f98fd71fb60d543a4878526714c767e893111f5e07bc15f8e67263a070c7a4807b027e06d41b58389071a3e447ec823900b6098c406890110ca49d4304858d26771d8c7eb527589364cec7dc84c708b249d29a6c49b1f7113ae3ec88c110264ac4275531d9fa24c447d781ef057e399c4ad931d2697016c02c8f911e924d261c488a4a63b399c15f8fd126223ebc0f78b4d09363ee4018895d05e602243e9890110ca11ac263933b1fb21b24958813114e94c4615f8fd1265e4c7415f84631cce0bcc988807b027e481c0eb895b14ea04cc09880fd008e009a9a3c0b50c654c4615f82f30ece3f6436492b126214c7615f8fd11cce0bcc0f18f4926224c74958932f8b864d1298ec0590d9a) (q (ReplayFast.packedGroup 6 0x11aa236c3971f5e061c0dd834d04da3e747ed844d07a20f3c1bf8385235d0d0e1c692e5079e19bc948844d22f909b61a683971f5e170478e8fc308b60aa499a8fd90ec63f6c7eb91b91f7200ec1318f910e2a46d47ea88ff10c611ac38c84c7265a3f4a131c34d072e3ebc2e08f1d05521d8c7eb91b91f7200ec7ed806d030e06ec7e1845b0482098c1c48871079e0f34133826d1202110c22483430d461a9434b86a10d8e21941f88fd508da11ac13f88a90ab2131c3a284c50f0e49ca1cbc34d02f2061c7e182a91c5e38b43b8876d0ece0ecc7e88fd723723ee43aa8f91072e4a842428f1c8eab1dc43aa8fd0869b061c7a4834d26091fa69429096869b061c0dd834d1f3a22943f48fd0914b1dc492b8faf190a3f6a3f4c34d1f3a0aa47a4818703763f0c3f48f91072e3ebc9688fd91fb611341e783d1062e0e1c8d792f725311fa61a68f9d055201047a4818703763f0c120806f114a21cc04e88ef024604743f48eb51dda02ac10980f501ee0aec28d91cf1fa90d367a4834d1f224cdc7e1434d855201047a4818703763f0c03792131f5e2124131809d1fb221d43b187650b5a23747ed8fd71fa21fcc1a6858d25020d5409a83cd0e920dac329820d031a045c98452138ee23f443b687670e323f5c7ec8fdb1fa6163499c48a59f8622941318faea3ff1adc96751af861a435418750d78856435a89fc21301ed0b5e0378241239e1b1c16e82e305ad0d36224834ca2470a1c061511f864605da131c2a910923f640378241030e06ec7e1845b090e49442cf8f49071209b413386c711523f520c3cfc30552098c0c38fd10ee21d947d78fd91fb607ac4248f91258e1a52424c06f1091061e13182a903da3f0c0c38f91072e3ebc2e08f4925a23f647ed93351f3a11341e783d1070e447c96e830ca23f3d24154811d1dda087c871c213165120564298814990b11341e845c1855207b4020806d027e4a047eb87631fb20e342e392a8872f1db43b38fd71fb23f6c2c6933926a1061e154826303da01047e1806f0b823d240c38faf10924c947ec84a90ec63ee47eb858d06aa0f340bb836b026a49820c3c5c11e920aa4037824104c607b47e1845b0eda1d9c7eb8fd91fb646e42c686cb1f722294438890110ca4ce47e987191f3a061c1368005072e0e443a9846a914b1d9c7ec86cb0eda3f5c392858d1fb60aa4037824103da116c24392970b3e0e5c1c886070f2a1eac7ea90e3262a0d6c77683f105b609aa2e0c5c11f5e1d563b38fd90d96171c9a742d784da0a7e1be83f084c73f0c1548f1d053e098c3b2876b1fb23f5c7ed87550f2a1a547ea81e50e2a3d247ce927b089a3bb41e4811d069e0d0c18682d725c51d5622d836b071a3d242d1932b24a6121a34ac7951faa1c5495a8f9c84c70a7c7e888a51f223f0c22d82631e921a547eb87631fb23f6c3aa93331f391d567eb82a903e23c7422683cf07a20e041b387551f7212a405288d382464be23aac03b0ade4b6c96a47538552131c26b913f1d691a5699b8f9d25a23f6439282a903e22d348dc8fb924ee3f4c35a92c484c70aa47e881f11e3a116c0368b891f7200ec1318fd70ec615bc7ec846d071a171c43483cd036a237419181352245098e78e82a91fa22e247dc803b03e208e422d8263090e21c443b89011182234c432881325420aa45c48fb916aa171c7ec87550d29098e1548fd117123ee401d806d03e2116c2cf826306d61d5c1e683cf036a3f6419181350e4a49fc3038559223d098e0bc823904c60aa47e891b91f7200ec7178e2d101a1214480875311a6219434ac6951fb52e2602284a92499229614f82a900de21247ec88a505520a7c0f8806f10923f641208f1d1f861d8c7eb91b91f7217047a481370b5a4954930836b04ce0f341e78401068610941f882db26111706154806f109207c41208fc30712099c13686c71faa22a42e0916c91530aec15481b3036a0844007809d020a3bb498a851b10e6490407d429f853e13aa1b8c7711fa10a7e2ec8faf1e3a3f0c1548e2f1c5a0dc47a481e717123ee48ff8f9104721d9c7ec85c7090a321413186c306d63f5438a829f1f39121601d845b101a2054480885310ca21e4242429f8eda3f5c3928fdb0b8e0aa40f3806d03664d240da87950d4e1a5c0078145086a1e5c7ea82250e1a04747e9809f053e46bc22583f0890b11ac2368487090a15ac2af865d0972189445485b2a3ff0aa41b88f4900da3ebc1cc9344a27f048c15381b6873309041cc913e97130aa48dc84a917110dc67d78f1d1f860aa409b83711fb247fc7c8806f2426061e7e186cb030d0dc622d8370830f0904136826b06d60b4c9a58eed10ea084c46e87f3030d484e7d793431f3909be120826f043d47fe22d82a925a24c343b68fd9101a3f5c48091b910ca3ee401d927708da3f4c2ac93391fb5440e15d81b3042203ea733c24107161b2c13448a58eca3f4244dc24104da09ac1be82ca8df3194437c484984824aba3f5c6c9245d1f664628721920e226a154ce67114a3e4402d88a51f22212439087d905523f4473387650ed63f647eb8fdb0b961c947a487eb1e3a495c9988fb9006249e47e986b50f0a1d1a452c8490e420aa49388fd08fd7072c01681d5026e1f4c480879510ca1fac7ea886f1f7222943868fd2914b1aec95387850ab24844191815890df) (ReplayFast.packedGroup 6 0x46fc917c6771f89487e288850f1f913f5e7eb8b0aa1831644860521380e245327dac7710eca3ed2168c21f04420fac1f6862f02960b428e8c42d043d00261b48008a39f084c79f51b384263d0a3e0c7c110253b9638e8ee4a2eb143c7598fb71f1e02ac22c917f0472018443188670f6a3c5e3ef91749e2b3c5c0368f15001e06d40d8842d007e01048d951b58f6a218a8d9c2250c4e08228d7cca122b314bc64c50d98b8603da78bcf17030e3c5401f804103ce025486c4f1780da453278ac06d229a3c540c380a3249a07940ef8fb11dce3eb478b867700c6143c84b887110e6445c44a83850a623eac38b84c722b23eca8c4d11723c946167e58fcf0ec61e547e6518380c24a6a407c061057a098440780faa3031fcc93e88a8a2ff13448c95173857a3f567ea87f2a2c7131c26884d31f6e3f1c8acc6b708f13c56036914d249a061c78a8c9a9beb0824103862707ca10141128df51b8e08ac61e50f59fb63282874c0cb004d3c5687a90e89e27098c78a8edb1e26454e77682bd1fa9450e09f9207036a44a6216920ca2031924205820ca1f711fc35d8ef2a1eb143c877c7711ddd43a63b88fc4a1b32c2c874850f21b23bba874cfc521b319dc5888fdb8c9208227ebcfd71fb3143c2868ef09faf3bac7e4851116153f5643c881504c13f4e16a8fd18d8e09aa7e1c71d1f353ee61b581b29f5f446c00444958d9a12520e0c1c125d13e7603392549f2301849214f4980b648ea488c7752301241e0e89302920301448b148ff8da646ca47bc241228523be1ff90d8843b118410e446b80ea11aa248c03f09211216035848491cf07bc94048e580ae4a6a46ec06925a1236622d925091af01a498648d58eea460a466d17f0c25232e29491889183194487a47838eea1e0a124c2370491093611b824c917f0ea4877421983fa086212fc23904bd121e22d848684c308e413048bd886243a2430c77522011dfe3ba877e8f031dd43c0484590c22112427c8cd109d228646688ca911f23344504883919a223a429c8cd11051fd646687f48fc7214c3f147db90a61f6a3e0c8c10f8121de46088769177239445d488191ca220241ac8f7106922e648388b8909b241c42647bf920e1efa43ec90710f91c8e48887228da3244436848b3922222ca41dc91110751ffe46e87fe912b23bc44a47fd91de1ff23eec9010fb9198e47f86628f6b23fc3da472391ce1c8a368c8d50da122ee46c86d09173235c3684663917e198a312c8bd0c4922de45b8624916b22e431248b391661892427c8bb0c49213645a862487c7213c1f147bf909a0f8a004c7bf00111ef63de80088f6b1ed400447c18f82002278ec6a90de53bb6034850f212d3ad603193149c5f07bc9414e2d8c9247aa469c5f1246922a603492a08747118c1d148a58482473a432c46723a11fce03490968fdb199c90f47c588ca45ca3ddc4610f751d5621290fa8ea701e48a9455780f644a2142c243050909ae120826a84d3090413444c588ca131212dc23f04b5096611f825884ab08fc12a4257847e095a133c24104cd11ee230847a89031184240449588c61252190c245064111f6233855684a708fc129447988c211f21ccc46108f10b8603c839885b71b2499442a9885e4612136c46122b1098e03180691dc50876279847c830f1d4c1368fc3030e01a47c8824100c63bb4154826300da08743aa8faf0712099c08282e105b644f41f883cd08020f3a3aac26304da3f0c0c380690eaa3e4210ec26d1f86061c0348f910552098c03683990ea6018c776809d001a0434087821d05ca45b23c3c54f0b991d4e1368fc3030e01a47c88263055207943aa8fae8d2b063c013446b823a0282136c2a904c601b4231826d1fa2128c23545c38fca218a248c123013911ae2e2849086e303f401342b98c9a05da136c2630ee21d943b58faf1fb23f5c2e5916a84c70aa4131806f1e9209b40338fc30d9a452c2358faf05523d2413680671f86128c1b8426d88d609b2159c2b307d20ae22e0c14d03ed11ae2e182a908d63f44131806f1e92019c2e08fc28b870aa42358fd104c601bc0c385c18d9a13ae251914a88d70aa4131884924c50e5e24e914a84c73d247c8839704c63f440e38f491f220e5c1318fd108d64cbc7ce446b9e923e441cb846b1e3a13ac13188a51fa1121608e809c88d701940c382a908d612747dc8263090a3f42275c065030e0aa4235849d1f72098c7e881eb1e3a121609b8565070a00ec43488dd0fda055a236c071225911ae032818704c63f44154807122961b249314263855201940c380710946098c15493232609098e1548065030e098c7ec837503e248e440888dd0fe611ac0c58135026e3c740209281267511ae15484a300e2118c2cf8490872f3ebc1b88f491f223ebc03281870552098c9a2426d84da13aa1c2c03b10dd09b6154818700e2128c13681f1070a3f5438a8f9d251a4c944694385894601c41a6c6c522950d0e038914084db0aa40c382631fb21d9c7d742638946118c2e183a2830f0d340c381bb072e3ebc1318fd10eca3f647ed838d0d29098e1cb8faf069a061c0dd8fc308b60aa42e08f1d04da3e745c48fb900760d0c7ec876304c63f6c7eb8f91089a0f3c1e8838506fe0d3c1f8846d0246047497b8eb51dda3f5405582cf0db60c1c8d982871fa6030c3a987e30f8a)))) (q (q (ReplayFast.packedGroup 6 0x3eec8bacf8f09463e4a7ddcfb708d24944036823900c23eec2518eb3006e45d444b4fbb80c208e475b8fc524c2225a7dbcfbb09463eda7ddcfc5093a3eea928c1e703ca46fe8df8fb0995b32b47decfbd24ea061c05685d908d212b4038849124ee1d94928912f1d7d49d60c380ad0bb211a4256807124ee49d293fc1eb064d49de288912d0eca1b243628fea995b49dc0c3850f24fe1794656527f830e143c5a8527d815603da93dc18724f3143c5595277830e143c93ac0ad01362aca7dec5d9015a3ef406384ad00e21d948978fbe818f17640568187093a3d1c3b887650ed6084c7d68fcd1f963f3c9988795243e031c04d83269f7b05e493a849d0ee21d943b58fbd1f5549d63b887651f5a3f347e781e524e30e3495a526f8fe6224c2984457807602ac22b4fd7885e0fc27a6c2ab06113c660918f451e9a464c15584c7036d03ae88b8061047208440d881b3240e04d41b5825f01d61ee478c8eb100763a9a78ccf1500663c6278bcf151fae3c5c4334fd788b2018411c8fd6a4db113418750d98156436478a4a8b9516494c539526587d20832931c37f03694986288912d0d8a3f7a928cf1509a2219c44a86770a61225e22c80ab1e2a00dc92888628fc714c406287e3112d4956362912ca4a31f943da80f7026a4c9a8b5cf9b1f2e4b7c92a9250a2a701848a94fb789523eda46ec05f1f362374949925122d63e8a92ec5ed0bc22a2292ac0611f363ea494987951f4549460308fcd22a63e9a91ad23524871c747cf52358eca1c4c38e8fa31f4e45ae3ca8fa89f7b3d147df916b1f7948be3ca8ef6a3a3131c0734fc7901a204c88b88771dda3edc78d803b0ece1c5c8f28fcd0eda3f3c7e3855926723f2a8dfc7671fc63f943ca91b58e263f7a877cfc51f263adc03080ab0a1e3bb48c0887306d649040d9821101ed3f5e055803723693cfe75782331f553c5601b917e9c471c747a04c9b80c645cc21c8f96815b326c78a80ad1dbd327e2c5847e815b02b464f4c9b815a484c78a81871936143c7a38c9f9c46474464f4a419e8e143c5204c9f969a327c0be8be29c472d3464f817f190138861168c409beb0f941d24bc99652494c5ab480b8c5e1a323f3c1c51509031e7e2922f038e2f249298b38815b061c056880b018e048c77240c78fce202c9098f15015a00fc0638edf1dc6061c77581ed1db607c461ecee700ce4c343b68439101a3bcc88b91b91dd200ec295919290171f9c90980ad1e2a202a51ec21f085a10c4133480b830e07b40f8880b147a46fc0c34a3b880a082a405cf471e363eb402f8137042648dc7c7806f1016048c7cd843f17c64c3c646480b953609bc3638fd68fcf484c056803f03763c540c38a3b0fce3b7c7778eeb0b46019c2438875116219dc6fa85ef1dd2158c3b287711de63bd44058ee69477484c056803f03763c540c38a3b03d61f9c76f8edb1dc63bbc77580690b4619dc243887110ea445c45883851bea3ba23f3d213015a3c540c38a3d0fcd290679f80611e8e45cc7a047e7830e1f9c109923524a62a6a51dca3b21de3b9a51dd213015a3c540c38a3b147b048c9288fc29477061c3f3856b1be62a6a2b5d1b3239e0db42b547e7a37e3d1a2b5d1cf00c24a8440988771dda084c7a3443986da4602198c31902950c9e54f821f04420f9410ac6270415031e03780a0815b06ec78a81870662031c0f681f124261f9c7118e211d4a3ba476f8edb1dce02b477540c98ca20822056c067026e134401b911d22fe16a42d5886310ce21a48d087df0ffa446c84b80c50192055c0aa8509015a0fec2b583270c4a214421c8215045d1f9e78a8331018e07b40c3921324aa1f9c759850f14751f9e0c38f150662031c0f6921324861f9a51dca3d1616290404a808f18791f9e92a805f1d623c647db80ab026e00cc109845b0a1e03dc3f38a3b0f7146d68da917ea4b3017c7588fb70156084c92bc50f212e4bd407b52559d523d14921c0ab006e13448b1c0c50fbe219c8c943a39f1a018478c8fab026e084c91b40c786623c540c380c71d4a3ba476f8eef07463bac03385a3223b00dc8bf8f1fa50a121a6f9c66f0441241e31786888fd301bc7e945c39d523d1c7a2850f00c608ce01b87e922fd031e9098187066206ec78a924300be241c02080c70a1e37cc2e140c780be3edc759922f22c600dc8bf80ab0426218c43387e50fbe1ff407a80c704660aec1438437060e3f0a483c1871e2a0cc4909924300be241c7e28fbb1d6e3c7c22d850f006e45fc0558137147646d2483cdf31f6e3acc78d803722fe44744834df38a1e168c6f952439d523d2c7a38f450cee143c268803722fe14c444a8866a1f70db46404f4f8ece3d422e1cfbb1d6e44fc01b85c322fd0cc6022833103da4bcc104865108f50cc678a8331030e3bbc76f804503760e8c77580670b46121c43a88b10cee37d62f7876b0ab243ea1d1c3a30eca3bd2198c04508c23c540c392131bea07b40f891b906ca490c2878b0b147a360c0478331187b0b441098c3c85a3088431682d086633c247a183311e9d490e1b28eb31f5a3c6c7e59163066208243288d809beb484c92181eb1fb637d2929c669044137d60c3804524a6143c6fa52539d6648bc8b182090ca237c289fceb71e9602ac89f5243830e484c92192518a1e326a921cfc524771dc47d652359622) (ReplayFast.packedGroup 6 0xc9c42483870a1e01bc07d81f106ea0b0436388a5253e0aec1c4871d18790b060c380630a1e170c7d38feb1d6a0b0443992410722098c7a845c380c6143c84b887324820e4451e8a411c450dd619380fb03e202b425480c71092061c1c3806f1fa612441ba80630a1e120c84b887324820e4451e8a410b850e461c4910304cd03ee0c38327070e018c28780c70722203c7cf909710e6490407d82bb058222947ef40fb84c603ec7a5821103ca0e240d9480f8722061c40780c68723031c1938849030e0e1c287806f195a3f8c7f2844d07223d2c51e8a41842616b4628439183ca4d521bac7131fd50c9e19380c700de0e1c0c383910e3a0dd21c8c50f00c6425c43992410d960b8413582bb04c6388a1bacf970ece3e9a193c0ad018e01bc1c38a410952061c031850f090601bc84b887110e6445c92083270d960b84135929f057610ac1c880f901f6098c054800306ea170c8c9803f02460a9c8e8432780c6143c54484910246079c0f6832704263d3c8d94a89a12e21c488b8f3f0ece3efc78a8ebe9483061c2878a411c5e326a520c2f31c5e3ec454487671d6a3f8c43986cb05c249045204e2f9f6a1b2c170826b05761dc497e8f429937490c0c3480f8e3a203a61ec0631f4e3d0413192f511b1224e449909697931e243a44a899f3e3f4c7ef4a4184d63d2c15d826291ff164424048e78d421bc21c3c1870e3a0e1a1a7c34f08920f4246ec6db112f02cc142426380be098a1c3c0ad070e031c0378187112e3e6c7e987131f91225e03784a31f3e3f4c8da4387818e01bc7de8386901f1dc43b28f9710923e9a2b5c0c700de44aa1c3d12b1f3503ae2138452818f061c06380eb1dc9031e0c380eb018e15aa1bac2131e89031e1c3818722a602b41c3818701d6120c063880f1f3e12a47cc88dd148201b47768879102a21cc9208871222e018c2878375058e3e8c38b8fa11f524604369889706d64594789437586ea03ea44bc03b23264794263856f23e23e92407c0eb015a0e1c0c3850f0906176433b84ad24de131c38b87131f423e8c7d486b70da61bc43c2876b1f4915ae38e8f8a870f03ac0568187070e490c2518fc2870f03ac2ec9235030d0dd61088fb904bd031e0c380ad013649e406380ad1f1e45d424e92751f1908ce8cd92531571031e056809b24f60dd40f281f101d6061c0638f9f070e3d2c109880e818f0dd40f281f1030e02b404d80c7095a08cc559437581d602b4030818706ea120c2878c9b22e629048b5925086eb01840c3809b06ea3edc8df8469094607b47cd8fad1f8e4a6a1bac187156608cc91d4263842603ea075c0eb1dc602b40c383751dde128c2548eeb1dd2098c2b588ff092201b476f88e71fb221d47738a8910ea3b9c248806d1dbe3b6c0de803b263616b444b48e78fe6239c43c8ee7102a4c32544ce2f1de61d8c44b48e78fe621e440a88e691ff3a9478a8863217e46843f98fd910ea3b9c473d2a11dee0dac95a48758ece225a2b5c1e703da07c476f8c3d1db50dd60758ee3030e176433b856b1dd6098c3b88ee706ea21d476f85a3038e2f4c347844d07a22a240919100912f48bc77a48758ee23b9c3b28ef524e23bda1bac1bb03ca07ac76f8edb0b46121c43a836911624cac2f7836b06ea159c77a8ef322aa1b0c3f3c7131de115ae0388765225e3bd21d1c13724910e1e7e2807124c108ce038927681d702b40c38cad01d608cc2878063070e0e8c7c991cf0952425c7c6887110e6436488b92411d5a03dc09180032326131c26781b705563e521d1c063030e143c776887310f2490440a83a3015a12a40c38eed10f22054439924110e2445c031850f090615ac78a87e702463aa410980f7000647942ac86070ce2494c8c08beb02fe2f223f3c0ad030e3bb443891170906143c0318873248221e440a84a90ad61f9c44b88e7042603dc00191e50ab2181c9298a8e91cf170c473800301f20aec98c8f5291cf3c642679192912f3bb4439924110e2445c031850f1e7e46cc07d80f70576000c8c98f4d099e3eca3f3d181076629d22b5cf4524b2084c986812301f63eac15d93191f810e8e7a5930d227e084c7d8812301f60aec98c8fe4870f143c04d83871f26473c0f68326870f026c031850f09063bb44388879222e20541c384a903da07c430183a30fce15ac19347e79e1200ec8c9852f15710e8e1d18f44870f3d2c109930d24fe3ec2119c0eb195a02b40c38fb722ea0184119889709463d1c1098387243e3c5c759803f0246124400b87e71e3623fc7d688e7230923fe0e28a748fcf3d1c0de813714e648dc10f8fad1f9e10c498c43879e8e084c0c390d91d6600fc09184910fce2a1400b8fad037a3c6c4738fcb0ec63f347e7844d079e0e1c10f8a9e912f3f147a5821300e2498424890d91d6d08ce07580ad030e018411984a303da07c47a38f1b0ad63eb409b9236846702b4049809b195a03ac0c38fc51e96084c930927f237d03ae65680ad030e01b492884911f76143c0318eb101d608cc75640eb815a120c23484ad00c6061c287845b00da124411c8eed10e221cc43c911724822054075889701ee03ec00182c72326479475d84cf0ab23ae430391431d4e15bc76088ff1d793ac67588f9309523e32758c0630a1e120c22d806d09223bb4438887310f2490440a90ef09523ac4075927c9f77)) (q (ReplayFast.packedGroup 6 0x3e47fb87e9213a141c07c8ff700de11ac7838129000a424c25580a503ce28f48db8f80800b03e47fb806f025206dc83480051e7a062c76c803308d63c1c3f4909d001241e475a8871222e21ba0dbc045094e02820c5c46b1e0e03e47fb87e9213a002483c8eb510e2445c03780051e7a00fc09180a1031612ac2539093070a41a20c5d08701f22a2a004c0f91fee1fa484e806f000a3cf42358f070d9a4c2c13582bb00123b6401f81230142127425184a120d2424c84383850a22218c3f28771209e0e241318f80801303e47fb930b06d601bc0028f3d08d63c1c0558033036e04a42508495014202942cf8045008606ec0cf90691fd23e0422c823700be04dc004818a836f421c07c8ff70d9a01bc0db867709d6424a0dbc0051e7a11ac783908701f23fdc3f4909d0a2200cc05580bf0fc6131c2689069008a127455940f9800a3cf42358f07036e424c21c81290246421c76c81d10cee00cc07c907915e201c43b48f8108ae084c3f087ff04612bc62358f07087204a484381231db206dc84980051e7a074433b803301f241e4036876921e9115e0028f3d0872048c76c803308d63c1c0558129210e115c0629069098e0114559d2f308f503e605580611dda143c43888730fba49043fe80c301f208d414382bb086e0c1a2c3c06d03ca0272119c49d094208ca21cc1b72126170c2358f07000a3cf40db84391fd2161c8494439a126018401c8439231e467c827828704ba0c3a21cc801217e098415d8771061a413c12ec44d214906de2358f07000a3cf412e84a9094612ac8349079210e00ec2878eed10e2445c8ab91931e2a131c76c812305a210e40db49d3849a3fa221cc1f103ce413c21c8f8085a30a1c152919f1fd109760028f3d04ba04a409190871db20b4482781f1169a06f47c08b8920d20dd42688c9886db010c12942d184ba001479e81cf024611ac78389d5169a274c047809503ce0b449758f8084bb0974946904f014a079c7c083a106da2bc23e1c76d209d00160208005212607b43e1907900e2128c05147c3800a424c2358f0700c61f0c0948123210e3b642878b0f1fee1fa45598eb521392c3e00290930f8604a4843846b1e0e143c0918ed900c63bb4559c0ab10e221cc88b924101ee084c7c08b891e2a41a23e1c005212607b40208ab31fee1f0c0524ab380de02723e1c005212612ac843846b1e0e018c287909710f220543e1806d1f024c348278063212e21e440a826105764c6485247c3800a424c0f6859c800b01040028f8100da077c04e846b1e0e01040028f8103be1f0c83c81290246421c76c8a8b0156143c031813f03be01b4776887310f2490440a80f7042206bc544c36b25411f0e03685d9013a04a409190871db219dc0518769a10e11ac783849d20d23c54268823310ce3fdc44a87e90a62144484e40058f8641e42d185d902f2174c3b49087025211ac7838213038e031c7ce8871000a445c58784a720d2464c263854124a62a2459e47c38ed2421c094804100e23a923b4c46b1e0e084c02f85d90ed2048c76c80ab0f86495c83c47c38a4e11ac3e18a8b9fee1fa4407c71321391f0e03887c3093a08ca3e1c25d02f24c8c407904e8ed319dc2358f070426071c0bc8a891515163e8958ff6890b2a2479e446b823a01ac242846b20d2011425480a088d7121408e846b0052010c0208fe91e7a163c2558769210d163e052928d0376079c8278f81065a04dc3e1824c890b424c08e806b1482413c61e8f81090a41a402280a1093a41e41c8c5d3072112162428f3d0b1e3b64019811d070a11ac4368043101242945598fe8987b121479e858f1db200cc08e806b03ca0274022804320d23fa41c2886d10124294559d19f0fcf1134143830e890b04740358041156511ae2428459023a163c76c8037187a424c0f681f103ce3cf48278f81026e11ac7fb83a104720194986880d0f7202a471790fa88d730f4849858f08d61f9c2559086987b163c61e87e7210d30f661e9079023a01ac752c4a1014130f62428c3d2342031c7c081e50b8538be03584ab0946421c83c8f1506e2218a711c6852149203e1d090fa8b1f163c4079086995b1db48504c9b82ce102c328820a8b1f0474035803f014202c408e806b007e128425384ab20f241a48498c3d06e2163c7fb4c3d823a01ac43183851e7a2ace04e8a898ee207ac8274a418ee2424a452c2d9021d203e035880e90eb1f9c407c71d20461c4c84e87f185b24aca3f3c52708d23b641ba84d10e3a408c08e8ab08ed3010c020803f1fd23cf476c8f1510da1c4c38e8809213a4294811918f05b2047498c904e8467421c849871d204608cc2e1c771209d124601e91e5049a156488f42339e0e424c843849103ca026c33b82331f011246834908709223c5c76c458788aa15fe3b590a08ad7127c283c713210d140602d81d486eb1404315850686e301a485f92d304c10d3e09f8371240d0b5e1728fd081f7161c2bf40c780ce1fc2056c187018e03ec05683751dce212477a87631de63bdc1a782d70fcd0dd607d818710ea1f9a056c0ad013603ec2b58eeb06ea3bbc0f88ee710ea061c7ec8ab286eb03ec1ba8edf015a026c2b58eeb0723168c55b43878786113a1bac0fb018e079c0f282e11dde3b9c3b48ef485430a8436b8896864f0c5c1af42c185021aca07dc187018e) (q (ReplayFast.packedGroup 6 0x98a0c4c18d1e7a012411f850d06e241e423180051d4602c403b8027026a11ac8f48211100a226c04487d1217e4b9c289859f034606247c0489b800a3a8c02c805b1f023fdc0d1912a900b00140e68ea28fff446c3eb446b8ffe42720c6d09d08d63c1c0c687ff8236141a0c6c0051d4601241b8907908c608fc2358f0700ee02c4013813f1f02016428680870fa24b9c85f813523d2043c28982110576167c130818d1fee0dac985451380ee043c89682bb0d9a144a235c46b2046001475180570a1a021c28bc0051d46015c024909d0fa242fc28b8ff7058f0b1c130450d86e241e484e80051d4600bc0188fe920d21afc28384f589321fa21b8d09d000a3a8c1b8850d239200a427a450d8a361434783811b210d0dc61b880290096012402390691fd23cf40028ea300ba1ffc927933c8fff427485287152046201c2b2919f0fcf1f9c827451384c23fda1b8c0051d4642741b88f070a36144c8e44517854a095c00486bd195a413a289d09d09eb1ffc2834371800a3a8c058880f210e20141b8802f006200b47f490691e7a1afc27987e9094a24048498073018e3e021b8d09d000a3a8c02e8805212e145c2898487101e421c05f8e451c8e0dc479e81cd01121f4c88b91570fca41a427991fb050e103c8cf820b1fd2193435f848086e342740028ea300ba2014243859f212e145c289880f210e02c405f8e451c8e13d41b890930b1a21d483487e510da1f6c04481bb1c46181a43ac4a521810dc60028ea300ba42740ec80c701123e043e88073021e0dc47fb82d304c513d640790a109ea20563b5909289eb421c850909d0e2a1db481190a5209e080c342844d0a821ecc27a8792900b203c84380051d46017443c87db010e1ffe0028ea3005e00c40168fe920d23cf435f84f30fd21204252859106851fa6025821c8fcb47948c9863d0a921f8e26f888111691f861a882588f7b0cbc126429b80560a6a3b4c317073d17060ec90928b0f493c041457f800a3a8c014802f04ae3fa21b4d24f010d0a6e163808723a60982119c323079107068fb90a0823f001475181c9037e413c1a88f3c81eb0a6c1f840a3800a070c751400980120a9412b92230d2e1a6419f889b05960054134828507060fc2004c34b0381001605180090afe413c0f8800520461c7484384ab024a0292051c2331f023b64004857f209e07c4002902306d2421c25580a5023e3c1c0558213014601bc7c88ff681470da484380090afe413c0f884ab014a047c7838ed9000a408c051804301ea3fa2119c009000a408c11984ab036d08ce76c8009171241a401b857f209e07c40029023014a49340218fe905660a342b388050fbe161c119458f8156030a2c3c52709a20dd4632457fa14a00241b490870d0a161c08f857e8b0f3c1c852800906d2421c34284ab0eda42848dc90690afe049476c8037015614ec26391628aff002425585428acf00d4146919e8acb00ec196824c80cb0194986449d913a22da24ac6bd04b1121631385d08723064c0a543438afe424a004c0091fd2424c3b590a10ee21154827400980120da484381251db20014811828d048e0acc1a184a718c503d6055828d006a0e4202fc05f0fca4b9c98f80f4887318b43444391a33e20143ef80c2868741a400483431db204941c843a390da20241264391a10e0da6002871d20450d0e0029023007a0024146919f100a201c3ef886b23261344119d087023e030c0558f068013424c00483691fd20d0c002902300520114020803f046641a21b4c0092126010c1a1c7710b0e413a119cf3d1db21594146845683830ab41294009892a41e403883910012167c2c7859f0466484a004c49520f201c47c083911e0e017c0048ed9007e424c002902303823fdc15e8261101a204488b83690466027c0dd834320d20e8c0f590c120a50d0e1c28484846701c411941c1892a41e40388f8107223c1c02f909306861274834845926160dac0e08f3d0872466a288c52915090d0e24a834320f112561c8849521250e8e1d18f3c892b3e042d18f0700be0014811848710f2205424a929b1fed12567c08f0700de28f48cd439180123b6401f8f81212601ac050809d03760e447fb8065092a41e42d1848710f2205446b904f03d63cf409b8f9d042247f4275c2bb04c11256035849d094241a443a908688d71c5484e439180d60b5c84e800504c71c54811400980123c1c131839088af467c88491e4872301ac05f8005204602840218fe905660a345624263800a408c1319079094206da131d0931f02120c1c841b78e3a421a004cf81212602ac00481b70422098c22b8439808210e404e445780be0014811807100de41e47fb85a3057a4bec243443981d20014811809303d628f410f904f087e3fdc218842723c5098e07480bf043e0f9410341b7a3363e020c5d29f04d6096486b825681f31afc12c400980120292019c2f514ed0026002902301d202fc7c080091e7a01040f5904f087e084c07c8a990066055e201844f07da0ad2019c00520463e04109843f153200cc7f4842921f2094a07cc21f084e2bf2019c0e9017e091c14682b315864c3c54840098376001481180ab1f02017c05f8137006617040048fe9056608dc146892301861f7c3de40099f0204dc849804308aa028485080710ace41e42e9815708b6168c4a38fae800b) (ReplayFast.packedGroup 6 0x72479e802d010e1f4c02c8f81037e04dc4ac895d0f722d4407680ef16522d14171821e84df00147518f0700ae002481181c91e7a00b404387d322ae0164363918f049a467c82783230ea63e040df82f7168a0f34132826e83930014751800920463c1c02c86c700ae072403c813f04d64a7c17182dd07120e3c1f8904f088e3fa4017846b010e1f4c88b915709221ef4126906921420c8c83f4447809a0d5c2078252839300147518f0700ae3e040e484e5088e00a401780311fd203e48344447800a3a8c78380570012408c7c080870fa61f548ab87fd088e3fa48cf81c304260bec1174447800a3a8c7838057010e1f4c88b8f810392139402682590d7e41a48f28559088e05da272d0a1064613943e9915709f2093427844f9a1420014751802f09e33fa41a887c289cb00147518087000200bc08f8fe883933e040028ea31e0e015c1638fe9005e13941918355049a413c40381c90b0d1396783800920460b1c7f4846b088e3e040028ea302ee09bc2c8858d00fa424c83c85d309622eda235c0051d46011c76c8567100e493c11b4447802e09be7c080051d4601643638f0704de070c8714395801206dc8114371914e16ba1aec04b08f50b2e35d92b90b22120427684f90f361c9a151c49b193d0a6e0028ea31e0e00248e4850f210e129485286850a76150c279812a84db131c3f280bf214a1a14095854084d31afc028848084cf02d43e241cb850a0fc207ac6db0509002678380f5000a3a8c02b82371db200247f4813d805e021a004c05905aa1b1c0028ea3054a01241358257001201e435f904f1f0241a40e48031011103d602c82d50d8e03d47f4826b04d2002c385842f0d321b6c12b82590546476a07ac05905aa001475186c7005e1f4c8ab824d064603d482787bd2142463c09e8f3c8313050c23e413d80b21dc4849870b0b1a044e35486990e9503d63e99157000a3a8c017919f050e016416a86c704d20e0c1be870b060e1b6c22383f080b30014751909d03123b6402c8f810e2a408c1368ff701ea3c1c11b82670fa2413c8d0931106e103d6089909d01ea3fa48528713210e062476c871520460014751802b0242072c3e9813d22ae424c8cf87710fcd044e02c8f81213a1c54811826d1fee01e43899087000a3a8c02b805d1e0e41e41698121022509b60028ea3213a016c0c48ed905363c1c07a8fe90e26421c090802b214a072c3e987d122ae42fc8cf824d050e11aa133c0591f02062476c909d000a3a8c11b87130fa2421c8d08eb520f21dc43668557212508de0158057010d03d602c8f81000a3a8c0c48ed9005642741ae87d30fae445c4238715204609b483491e50ab208dc7fb807901ea013479e856f21421af413382550e960a8c3518729059609aa133c04d1e7a00147518323049e0d4c1ac8347209e0b2c0e98267060e0dac95e40f589ca428435e84e52142427438a9023046e3fdc02c8f8100f209641ac83470596099c12b839501e908de84e8713210e1c54811823721260d740c48ed9000a3a8c02d829b027a3c1a272c26d20d2001475181891db200ac1ae87d3222e47942ac8237212601647c0856f0eda3cf482781ef092b04fc1a8817684db42743899087046e424c852868500b23e0435f8051094a09b423f84f109ca162493990a10eda182c0f4904e846f08dc1ae43719d6a41e21aec0591f0242740028ea30396016c02e8ff7000241e428386cd000a3a8c2ab85c08397001475181891db20306015808680b3001475181891db200ac02c925b0182203c84340c181823fa40e59093046f0d7411b906886bb1f4c88b80051d46062476c802b10de175479e90a1058f01341ae8494846f1afc02887710ed6413c850835304b1072e84e87150396408a10bc05108fd072e3e891a1217e0014751805903123b6484e813d1e0e3ad414d90791fee0b1c24f9140827b1f4c88b81211c46001475181891db200ac0e540c1800a3a8c0c48ed9005642743899087018241e438a9023214a04f43e987d1222e468475a80c71e0e424c0908685039715042a184c7094a464c834413d800a3a8c0c48ed900b200ac92d40c1846e0014751805903123b64015909d1c8a391c2869093039602243e987d1222e455c8cf824d0ace0a2c149832320461dc43b590a1018241a424c837081831164437919323ca133426a80c10ab6179c2ee87b5027a0ce441888b30e46212c3db82170dfa198a1b8c0051d46062476c802b01121f4485f82c70fae22c48a6914b06e2167c35186970ce21d2c2ac85ee8a1b127c0028ea300b2062476c802b010e1f4c3e89157217e159c1639023214a1a141b8c1891db242740028ea32296150c36681211fee0a6c78342c7a13a01f403b8ff7058e3c1a131c5bf0b7218ca0c6c4e50c65062684e8263000a3a8c0c480571e0e016c7fb805505a64aca0c4c18d03123fa4286837120f242740028ea301121f4c88b9157233e093414387150e26408c84390a5024e49b4827832d0f7a1dc479e90a12126011c43a856b0d0a41a42a284c7232511ae13092a105760eb4185844d209d06360c48fe90a1a42740dd846b031a1f4c8ab824d06461c541dc9023214a3214827446b86e241e40028ea300b2016c7c08ff703b2424c2e286ce831b143400280871d45062628680051d4606247838057010e0624783909d0a2e))))) (q (q (q (ReplayFast.packedGroup 6 0x1f4c3e891a10fe6031c24390930b5616a40c08185027241a42528aaf02022f8a09cd11700b608e401887b923ca464c25e863d01df148c3e588b480570014751924f10ee022406380310056424c8348ed90d7e12943f4406580b2000c0048ff71f020014751805b23aa413a004c07505ad000e0028ea3000641a401880651e0e015c04387d3222e03bc00481bb03de07848498f81042647943ea87fd0bce08c2004c0ef000a3a8c7838057000641a401880870fa242fc0048ff725364a84811836b027209741e5413981de00147518f0700ae000c8348031010e1f4c8ab806506460d444e940ef800a3a8c7838057000641a401880870fa242fc0048ff7151204e409d81c901de089433780ee839304ec03281e30b86424a09dd04f000a3a8c783805700123fdc8ea8f80827301643ce90a481df019409f80051d463c1c02b800320d200c404387d1234206bc0d9807b0b3e121c83c400380123fdc0028ea31e0e015c7228e4701de000c7f4802f010e00bc02b87d30fa2455c85f919f049a239413092a106260fec16182c501ef212c40b8298800700247fb8065009e04e4849858b01de3b640028ea31e0e015c35f82690546131c2799079210e3bb4287887310f2472493792410fb6000c07b8229000104e60778ed900ca013c02c87710ed6413c85082cb214903be032804f01de4304850881500ca013c07780091fee00147518f070156015c02c858b08fe11ec34b8699098e04e440691df04c104e60028ea300561f7406240ef80123fdc0028ea31e0e08dc3e891a101de424c252849b210e3bb483c40ef80123fdc0028ea31e0e08dc3e890bf00ae098415d806500b21dc4827876b21424ae4061c6a324bd020e024825680cb00247fb80ef209e00147518f0700ae3cf401681d30272020c3e890bf2536408c8d087d322ae463c7f4806520d2014435f80c3210e3bb4119907881870014751802d00ae074c04187d30fba049c76c80ab01860a1c10e406580123fdc0028ea301de413c79e802d1e0e015c0e980830fa242fc950826100ca3e043ea87fd07620724843813b20f24c4c11741c981de413c0028ea31e7a00b40048ff71e0e015c0e98083214a1f4c88b91e50ade42843e890bf22ae463c7f481c104c20aec94d902300b23c540e48ed90092237412d821706b2475a09ccf3d000a3a8c077904f03a600247fb802d1e0e015c09c80830fa242fc94d826125de408a032c7d1217e0192119c76d0ee242848498589093611fa10ec6bf00a2095a10bd157222e0014751802d0536479412d856f068e428209cc287027210dc79e80051d4603bc82781d300123fdc0168f0700ae020c3ea882f042e408c15e82fc842f3cf40028ea3005a03bc82782871e0e015c0e980830fa6455c10b8fe90272100c1528206839300147518f3d005a03bc8278f0700ae074c04187d30fba072210bc32d0491072614382a50b1e3b6209dc0590d8a155c5204139800a3a8c79e802d00123fdc077904f1e0e015c0e980830fa242fc0e4826120460aec18640ef800a3a8c79e80091fee3c1c02b81c9204603bc84985010fa242fc13082bb214a11341868f3d0392408c852844d027200247fb80051d463c1c02b8f3d01de424c28087d1217e098415d87d322ae0724811802d025a0b441834139800a3a8c79e802d0392408c0048ff701de424c28087d31e0e015c3e890bf04c20aec3ee8139061a049c76c80ab01860a1c18341398392097481140ef8bb2072481180091fee001475183a7005a08e4783805700b21bec72380870fa61f4488b915b22ae42fc973826125420b0c162836b01de41e410e9087027204dc0df8373027641a424d90a5089a08cc0028ea3005a09340ac8fe90ab21afc10b413b88b247948c9856f0abe13243b988f10da21c8c3db41399e0e0014751802d00ae00247fb80870fa242fc1308239074e176495082c501de41e402c86c51f0201ec2e2912c81df00b402b80870fa246843e9845b2392121c28c80ef0f7204dc09d813906ee443c2d9421d80b2001475186c5093e155c2478f810b3e04dc0df9248839300247fb80051d4600b4783805723060da4409405f8e520c82004c0051d463c1c004902300b21b1c0e481bb00021f4c3e887d7222e211c136826b253e0aec17182dd06d609bc1ca821d20d247942ac805f1f021d4c1c7904f07e210fc1de83230e6e42945e490a0853707042b28fe880bf084c02f421d84de0164363826b0576001475181bb00021f4c8ab829b1fd209342b38ed9043a1aec850876d06661dac8278f3d03de424a10ec04b00b21b1c27a821d20f21294849877125fa413c3a98f8085371afc028818a84df016436380051d4600a401780311fd241a435f857f04de0962136c0051d463c1c0e481bb00021f448d08057001601f403c90791f02031c84b90930a1e421c136802f006200ac7f490691db21afc252821c84db3c1c03e9079000a3a8c02b8009039206ec00087d12342425c28790870a2a121c32e80791f02031c84987d3222e3914723829b20d209b48c9426f84d6435c94f4255a22e0014751802b03821f74891825483831afc35e81c120d107260028ea30012016436381c91e7a09bc7f4846b00f21d4c135929f209e0b8c16e838f03a60fc4002902314ea04ac21f8049055a2d2c200825288d700147518f0700ae) (ReplayFast.packedGroup 6 0x189629b86450d11033606b80cd004d140e31785028bdf13242b845d58a0613fc2e1c6b708fd1706427890c8b7f20ec2dcc757117d16ae876877e8b5308ac650459186261ce4280458f8c7e1dcc11b877e8b131b942c3c441219e1e022bfc6470ac915be3c0856d846213622b5c4b909b1155e32485568acb199c3d5868a8ac31b9426c4557a26e082c02380d102b6009a2a1c1ef0d151466189850187fa140228bc41f0cbe06143ab821906ee20fc3fc45158d7611e21b5c64904150a7614e8aae855b103c1b5429d881e0a741b582ac8a27154c0a5436b8c920722156cca10456323214ec403053a0dac1828429055a113c22990f907861eb46408ca10a26143606d850c8a2709c463b841f0626328c0fe87750c760ff4425890310c1143610382b5055e05941b9450b8cc203cc10c4507855e0dce35c825886d70a741b5840306e60ab2280c339106a24243bf436b880642ac27a90af1622196c5898b0d161218ec1b544f9a22a468a27ac42908061eb422984f1a20a194c155879084df100c17f826e89d7153c2e744e581b64412249c8350675124606d820688d7053410544478cca17e434543e38972148a1dec9070a050e5603a8026871f0d642ee9090837f1a6c0df43598e661cd46c2429d853a0d641828a8086e704ec324820b080610a433387af054e1e94228872d02820d0496c832086b30a7420183591772196c54081c9215e18d4326865317622ed45dd836b8a5e1b9439985e705c61dea1acc40305590d4e035811485c72434162c8a10cf10a760dd82270452103c14e82c505c50d3631f8860868f1ccc3bd434386aa1d22171c2e30c923732162c2c519410cb603d913a853b06ec2078229044e2c4457e8649226e199c105832d053a10a43d787a507e211441c0834107990cb61148b11081e089c1568afc85c7103c0e48afd05bb2a6c1138a8085af19a486142d18dca30ea165d21b052d0b1e203827484b710c412d42c5860a0ab2161d0fd06710ab621487af08a50a8e31f87330efd0a6e0b9820a852722742b84275860609be212845284db15f431942638c9228ea12ec17f06ed094e332825284b7041490642558f5e10a43248405041a049c22942538be21a2a124c82b112108de3e4890884671b24249423190a6243210bc73321210756262863283a7242c44084de8393036c10641c1855e09f437841bf8d521bc20dbc423077e42ca0c0c58d0e91056602682528277192488541398c92083209bc4230786114208fc1df240d031e5428a7901e629ca051c2050c65016603990ba800f0504190400581ea0fc2001c00301d2016437d80051d46391472380091fee016c0038fe9005e028c03b80870fa61f448ab90bf018e047c81192b31db2467c13092a1049a0a4c1458313083a0b2441383e2823f00147518059000600247fb805b000e3fa401780870fa6455c08f85671db1047e0638003014601dc058810f023606da063c0051d46016400180091fee016c0038fe9005e021c3e890bf09d5028e83c8059000600247fb80051d46001c7f4802f00b603a437d8e451c8e021c3e987d122ae42fc8cf824d115209841fd8313083a09cc3df882505ee0b22032c6670f4900ae03b834c800f00ac0028ea300b2000c0048ff700b6001c83c86c5069a44b40328f3d0146126c24f85c50bf641a48438f810062031c431886d217e1f6c91c930d01120dac827811f0799031e0028ea30062016478a91931db2131c133820504c5028e0328f3d058e0d0a032c02b000e41e402c86c5225a0d340329069000a3a8c02c800300123fdc02d802d2126127c2e285fb0bee421c7c081bf235500b601681d5239621ba032c02b000e41e402c834d00a21afc24d825921261dac85083530466413a003c0051d46016400180091fee016c03280a3000e3cf402682c706a2428412c86bf20d200c404487d30ed6445c84991e503de1cdc5a340078146019402c800300123fdc22d802b000a3a8c02d802d01121f4c3e8915b217e468413087f3090e0aec0038323067e0d2c852879d07e21b6c05b82850e16093c35291e7026a0552003c65d000a3a8c01691170382016400180091fee03a437d8e451c8e0964028804920d23b648f28f1504aa152400381388147016400180091fee413c0028ea300ca016c0518f3d005a02243b690a10fa242fc45487d3222e07043ea87fd1e920aec01583b1214a1e740638115042208ba063c00d016e457c12c40a3858e32b2032c0051d4601940eb904e80cb0014751806506a2073479e40658376028c7c08065100a3cf2032c02b047e000c026813f088e0964129869d004e479c05882b504ba0f42015c0051d46000c0398f810386000c039807720f20014751806500b200247fb8f8100b600ac843813b06a23cf401680890fa242fc1308137115210740028ea300b60d4479e802d01121f448d087f30a161f4c8ad835321420c8c0ac8561018d04ee01580051d46000c03b800b00b200247fb805b04b21afc35e9069095e42840188c7701121f4c39b9188818f0014751845b00b608e400180e900b21bec7228e4706460d441a98f3d214200b404487d30fa2456c3dc90bf2342056413087f30e3a15b413a8509059220ac312402b800a3a8c001807720f201640048ff708b601cc7c0805b01d21bec7228e470a4e00ac40988a90002)) (q (ReplayFast.packedGroup 6 0x2c4c86990da871f02845f18085073e2eec1c7439f8c92212c60a81fd0876199c5dd86890bb217fc3a483b7199a361c6c58d850dce197c3ba83590c7e15241518903121222cc44e84b70ae2175463186f709924212042cc4117c62c2c58480a118861eac042838f81422f8c20d8c1509e5021660a8c430f5619243428c2d02d21d2429b87bb087e021409c83e707ca03c41cf838e976f17043c0438f8dee0edc6c38d8b176e0e3c6c2476f804e1ab4262439f8ebe0e7a078c3b7076235aa042c74903760494093811b010a401c3b79004810b1d240428ef90ede3bea042c7490dee03c4640876f1cde00c437b80850fa6445c9518c77203132068108c77876e2eda621c6670a6e149c60a864903761a2c2ff8c43087e10ec6318c7701aa0494093811b08f639dc8048efd0062084c07880851eb61f4c0f19117176a3c8c8fb8749205531de333910502720f943d386fb076e24446c54c63876e3602621c649182a14dc2ff8c43200631dc63182fb19e131de0dd80d5024a046c23d8e851dfe40cc10980f100623d9c04281e30fa62ed479591170e9247dc82a4c63a20a3f6c76686f70f76414426b90329887049c0908fdb1dfe078c1098f669883234429f4b0b97c6106c60a8b0901422c2c29b8d8319e637bc17d83b707ea1ba48688df7220a1eac0939002987f05a42ca45d58c9203742ea8fda987b156c4594c2d83f604941044c23833a07e22eac16502d217523e1c3f705f6110211bc2370f852c265848c158c92432a5d8c16717692c265d88b08979303748824bbb8c8e199c3d5868c976f33343748d80976b104c1054b1188262c448824bb18c8e104c10581ef0ac92c4627b91789613241c64680a117c6106c1d384f399462c44914844110ae42dc631864924521b9c5d887810efa05a42ff86410e6208249048599240a13cc58482fb0dce2ec4220816910ae082485b81270efa1dac80c4bb185f61b9c2208857216e0d643be4b89817e05347ed4b3581ba0822588c2fb18c5212e33285f90d110a26425883505112c3e05f820695e318ec4304aaf880e10a43d68452920f241c557495d880e1e422a1c649080a082c21487af0cce150c2284907920e2f8c050895c956710041e28450859309cc07982c892bb09544ae46db8db624221cfc19f073d2a2e333868a92bb1014631895d0dd22a2a4aec95d151720dc64c4a4188521eb4228495da15625745208653220a082c05f814d02ce36146c4863d0a5e2a24462887d0e42137c30d88250e621eb43c74a41a156290405f8ca307fe190446a890b121a2074450881515162a246c288271a8d2a2e6a588271b112a2632d852f108d29068558207041a059c31a8d8b1b0a36241ff82a30cb614bc2f382e292bb42ac5209105041a18d464e84c712b9290685584c7017e29040a6820b0c6a194c64e895d951644544ae4a4187f62a2452082f7102a207c40c881d114223844858ab31bf6196c29786390cf2235438f85e11bfa1bec6fc87ad0cd645f2559c4c70c7a2a2a54dcffd0f0a4002544c4c70606274c1c383a71942327431c873715162a244624a8b994246bc32d884695130fec419833906263202520cd4b1a8e196c29786390bce1cdc33c88c510fa1c8426f861b104928f637d891093a71094181844e934f059c10349a381e6092616482490a45209e2128826920f02845f18b4d0452241a4aecca31932318c1ff89598c821e0207bc27301ed251e13283cc920f101465086490276082c023825508521ebc333889b0d161e948b8863301f616ec480c14311cb1cac23e42558c92095444d48d78e6a1402458c72d000d22a637d861291371ebc9904875817e21d2447c84b102e0a5a129c64304a521e626f86190cf121de2028875829a081a439c90b103a2052437c637108f179c33c483781ba4432418c0bf102920be2f587728c3f0ce441888371096223c30f8574904f0c0c87c48258bce15d240ac27305ee0a62409c0bf2209203e37586410f05201620987908fe7190446a47e990be22123f3c41321550cde39b83f705a2215c22083dd07b60a6419c883510350b4640c883305a10a261ef8289066d1f961fb82fb11de0f7486847dd88820f6c19c47db829a15ca3ebc4b909bd1f0e2ee87330ee51ef62a485dd0b651ee6332868c8e531ad43a582dd8d521bd2168c29907be0ce214ec6b50119028614e80a105a20b7459a82ad1c411bf633387a88db722742ba42d1853a0b4462184e5053a2a6a168c29d15360ab405083f90ef20a7421b8c410f6618ec54d840f215e44d406d8c3b05a230fc103852f0f021ccc2f3814d02ce1bf43a49098870f108c1c344938e6a1462050c29d185a100c8578c3b01422cd424986350c92194c3268c41188630fc2f48a9b01b6081c0a682d10a5e1ccc36d91a289270a7420181c9153502864d189a7092602848578a9b060a0ab406d811d0a7604ca391c313075a1402050c403078a059c0fd820703ee00fc06d806d0141124e201849302ce081c06d8a9a8927124c54d46fd8bb21b6e484890d113a1b3e45085750c2e19e2249cc15215e30ec89a8c3f0c7a100c18281c901b6194c1038c43029a07bc1fe8739089e0fb4211877f055e308c48482470626124a08ec40f01b6081c0ad8165039218ac047802723ce143408e80bc8d9b243445086bf8a5e19e2331c4b91b8d) (q (ReplayFast.packedGroup 6 0x194c2bc905f0da6461a12ec75704b93d16773840b0ca2326c46086f91e8a3b8a041c6bd01060d7a860d0b7054542ee48182a28d7b0d7c35e83628f070ffc14c921b0f053ba618b8ee8a1670ffc15150a58d7243fa850c073035d427632e9121111a424e291861b0b651f1e38087c6a10f1d5c2a485dd030a16ca83fc66f21c941e61aa84c8a0d3194c26483550f25419e152835ea0bf4a748c3866f0d863f1a7cacf951929414e2138450a09f088c0398224a06710240b780e1040d408e04e90050082081a802c03f01393fde8dd877a9fd701b40d74fe988fa18ca7f2c34507e13f8e25b84de9fbf11f463b4fd980da06d27e9c00f03693d262198f489f9f177c86f4eed8c9a3bb27e6c66f230e4a7411182250df61d440bc80e9218d3f2e1fc877e9f931d7c3d44f498e121c1c7a44fc7a1ca45da7e2c6fb0ea23bba7e1c04b0b293f0621a866f1f513efe0ce848b0ba53ef61228f4a8a07189c2814fbb8c6a432a7dcc27d07e11a560ca86949f6f1b9c13982969e8f03947a34fb5886a03a48fc4fb1831e144a7d7c5f50a9e48c27a8c31921a904260848f509f5b1ecc94e4fab8b8e181a2c7c7330bd6163a7d4cfa5087d3e9e2378c2c9f4b08940588f189f4701e41354fa18cde430a7cfc225016e3c627cec74506c53e6e0b0816f004d3e661d88c889f2b0eec5ab4f938832106c6074f8f8da60ac27c6c4c11e313e2e34b92f09f030fc413e870a98530ec461442c187de0fa41604b3f97a6061459f4f51820e009a7a7c15d004d370611190e703692e7e5cf8dc102fa30a27a6c6e719fd3d2e18c80269e93102486a90f306361aca417c733105d3d1e328820e85371944205829b1182082c45e86f91e8b05840134f43809612d27a0c20b1e7a0832160d0f305820fc279fc41b082e30a279ec04701cd3cae106820b008e47ea19fc3f1067e0aba78fc31b07e13c6e34d86970ec13bce2048ef291ef01e447b4f1984460894039810e9e2f02742574f1380961202784c01d03693c1e27b854088db12d423684ac9df302dc1424ef7a53a37e48c34ef588de18042cc4ef385623bc619f83f09ddf19bc21a87a89ddb05cc1074eeb8e121aca759c64d1d6530fe3008c3e9dd310b41f84ee788160a6a4acc6e512b13b96429881e9dc7102c105411d9d5204723f2c6e70fc93ae675b8eb88edf11943b748258c6e209237cc00d0df13b7e2138e6e8fa7195c3e94edb80ba425a4abc54f12ad2f8e2948be289e310442784035806a45fa3bbc14524c51b463bb86d091771ddc45d48b98eee22e276cc03d2325098603482609483101c5204ecd807647da08fc06d023d203e1ff880e8393103c0e4429b8c9a0a6a3f5c4630fd5236603388d89d83109c9064ebf87f2434275ed0ed232d1d9e82987630ece1d948244ebb880a42aa02fc34900bd23fe35d88fe908f194c4234eb98cde461c94e90c30d861d8275bc42716153ad61068c4301cd3ace105820d016244ca758c171041d3ab633392248aaf103c2ab4ea981b610fa753c0dd0ba93a963d991869d47102c8554e8585f246a2737c30508a51f4e2ed90de832f065c216839a872b0ba417680b107291f461fc82a286f71944106408980620dec04487d30fa2445c8d091e50bba36121bdc0310bd6179478f91e486f30dec1ed8378916b0f641eb88b4969b19742a48b4d0b61017e0a0805e91ff013c47f4e47807a47920efc06d027e077c0da4e458d6a49aa199c333049938be005914a9c4700f48cf4e2180f6173216ac6c705aa4aaa6fec1df013937e6361870a9bdf002c08a4d8b899a22ca6c3d1c71b0b01742434d6b8da64762666c46108c612c2656c6a10de9327e12782ae905b455c4164c8d8c9610348c64c858d6e1ad42c94c81907e216263bc6d90c65318e32680b90c65310e8828047099131060d181a9004d30b62a785f30b292f8e31c87d6976f10b433681ab04452ed635186970e952ec62168197043d0666336819904412d3628f87cb11552c2e336819904452c2621681a7043d2a26318862f0ba1255e2fa8c3e831b08ac4ab408597c602140c682271699269e3ba8bb6920f1b5426248d58e6a428a423c4130f1d20162dd86328cc715242ef85748b8745b413386328acb19242c685648b5319040e9880e831b241c64640a1845208ac5d14085920e2f8c0508085031915e632988048ab7215c22044c98ca62ed21cfd24706bd06362d4818c866f0edc19b42ef87ee0bd41cf418d99c62bf41778dc50ca2037410491050baa059c3a48dcd15fa03743288209220a373c264863b0eea17546e48165029a198c32d81fd0dce1e044818909121a2274450818d0b86156c29388468ab713fc6e384b70a5a22cc33c855b20bd06366e78dcd0c761dd446a84690af215ec2a385490cee372c842866b031923561ba850520ce149c25b8c3d0cf10bbe67186e905dd198e1ff83fb1b9e35cc279c65317610bbe1778dcf220a104c8558dc9017e198c6e6852f0c72137c43e88c50c722a22177cdcd19c6198c29784f285d70bbc1f682ea89e7196c0fe84f30eea18e4481890b1166220426c84df017e17546e4855b087517560b492f289e718e446a44c982ce05a46e487391ae510fe20589a6887718e417188d4873f09cc14c4085920e0214646438f8a9222ca042c0a117c6305420d8085071e2b9456283f51776) (ReplayFast.packedGroup 6 0x18ca27bc4f7220924964a886e712494b6e2188224a5b319247a1423b847608f43df52d5860606da969c40108a54b46230846309592936296852f14993d0e33390e4870700fc7a1429f87060a7a656c69719594b3e1ff86e70c761e02965c4051d6514562ca85150b2d37f63218688994701b46fe435986b2328a8b1d16302ed1f8602687e0927b2544372893c8f8308e43e04495809a1252963c763000503c60788da3075a35ca962c13f03c606d2408c8ed1021467e147919ea5871ba43738b1aa57f101410352bd855a43aa95cc669084e088a7c0c40921aa3e0295bc0dd06e94ad64e689cf0752272a043c05b010d396e73f81c71cb541ae12d870a8c6318c431585928ac741ec842856320b909ae83590a280df01bc135506ba12a158c83552b38dd231b23c6c4070f193af61fa82fb0dce3af2642cc8526821bc2957d1a71f95132e2f387330c821dd42a4865710de230c4628721216e15c43bf877b07ae132c45952a7886219bc98b8223031e0422951c8e3119147f61d4844091f722b447d51038dda1cfc3c946db869a1ce436d50878cbe421a61fc64d187d022602e80889f63107c8fe433382be3ec201cc03906653b7e2018ede872b440c1ca49a787f2269a168c3fb05a11436207850c869f01cc1a752a188163e6c7de8366934308a44d0529b8bda2caa94cc3ff0efd4a5e116895292df08ac4b74391a16e26620aec15d07214a563f98ac297c3012c23c44fb89f62f8236fc2e10b990a0e14186dea527059c0fd5291803a003c073528d8ca61e4a8f0c40123c14a1e05b83f09ddb102c7764a818bda2a02941cf9b04154a0631c86371ba529a631d863714d1438e87191fa872315541c8527f8c7218dc58b5241a4822a4293ed27d1752178c6f1527d8bd2176c5d54e1ba4fa2f442f18e1aa4fb17a42ed8bd4a4f717842f38c56a4f329d493bc229151d13f632784fca4eb0c6418d8fe8a4e3194427e526f97fe317c3758c4887230c641c8526d8c7618e458d426d8b0a09b216dceef086a0b6c1114f4f808e3d3a789c42f0f512f8635b8f1297bf2f841d88bde97b32f645f04ef18bda17842f38bcc86970d2c7784fd7862e3f5a935cb4907622d2a931c5e10bce378a930c31902ba052a92fcad705ea2b1a92dc63b0c7231324fec3f707f227f2912d225155949662058f4ba1e63d2c1f852578cb622ca928c5ed0bce2cea927c5e718b50dee06e837a92df08a44b7524d8bce2d4a924caad04562a3a921c40b0d523be478f52378bda48da4ccc9ad13321fcc4e152418fe62a9291dc63b0c7218dc70452398bce311a91ad235045208b454c52378bce2ea291aca73045629fa5eccbdb05ea2f627cec3630e4a1af635e8f9ca44b4894554523187ee0fe4567522f8cae16ba784c0151e1116a637583ff0b51489617a8aa6a43f1abc3528760a4270ffc2c752058c9a07228fec65f030a08628fcc6af0d3a1d2a737c429080639ba8fbd12310c10a76423829d0af10dce15a804d06e50a9e1e180a681d70a9c07551f18e920b4c81551e991620fc25cfd0ab0e952cfe59f8b9ea263101489851558ca63f1a850c6010e9138763a3869722a90b4e1698e1d1b410b4e39a82d292af19344ab4c5d8c9a0832085c10b21412cfe62e8b3e800b007418e8004a3c719342ca51df8e2e405a82fc435082643cc82f51d981c2059410351d1871a0f2a829c39323a10a9e94e840520a610d43378223071a4c5c8c391d107e203d415392c3040d434600690d0a3af0034005810c8217007400b810aa3ab430c1e851d1828a471e39683208e9b1ad43a650cf829a14027a3c65102ca471a758c3f907520d345d8d0cf235121462078f46865f193420780e11d610b4e3998d9e85170fec145832f064a21420cbc19705a62ec23bec6e70ef9473e1fa8338a3931b9c75f51c781c608228dfc2ab061546e61fc8780a36f054419c51b5911a16c27c6c62f1f1946ce0a8866281d71014075477d8e6a1df28d7c833067146ae006801d02ed466e2648c4302ed0cae40c87bf06560a5a7a6cf4d1c1a1ba46894f4d8dca3d328c7c41107e1463654d870d1ffd46263ab85dd0ee5461600e8017021d0dde1d58376a3031a643a34e1d8e6e38726d4c72f0aaa0c826b7cda91ade35f26d4c3b7075a36a28bfc4a1013d45e639c863f02a214028bac3fd12b11f0622d87c09f9310bc7e44d6f876235ba3e0c0690f8209828b9c2d906150b7e1f880f585be03d247ac909077223d28b5d187253a42a46fc485190a2243c3be40f980a203e28b2c05f07e1458e00780170139457e31784fe86bf119c230859280930124023835ea0f3103483c8450a2b70f14520513f8d6e12c2775c7071dd53f4e89f8fd301cd455e1fb8298a2a705ec7ad5143a3d201dc03584aea2830bb4174807523d144fe00a800b01cd44be20687430c961e4a87dc40b0105010e87d804306bd020e0b38083087d44ae26e82310fe5448e30885b2a23f09c41784c5d82fe05ec62e511b8d521a843b0510f8d6a1bca884c84511f91b2e3658760a207090c12082e8a1fb486c3be4f978cd61ea2761cffd1f2e0a5476150fb86be1af412b50f58d421bca877c1a70342009a871c04700920d9286fc6c7253d436e3d684290612114a86cc4351f494346005810ea18f19bc78c5079a0f2211a07ac0b701e938662f58e18a0bf)))) (q (q (ReplayFast.packedGroup 6 0x247649480f3123924de31f854902a21b6a352c4270d3a004c13c82b11de60962305c3c30ea9141631385d689fb0f14053435f88c2119c0b493108317041496d4137a5b204dc355869d13c6062c1af931b26950d7e4f1852708ca118427e8a4c84d729344f1418b93c604dc29386ab0d3a062c37989370de1062e09b852708ca11849388a4c826f09ac2ec846508c2062c09b835f0c161a9496c89e3124a15e44a290e50caa254406e850492a328d431d8679118a42dc9a48999087608ac4f849458af228d4996818d124a1944326934903c62834851873313691a96305826b25b2289a305c13704d61e6c872868312890d7e0c586ab0d3a0d7c37a846508c2182c99286ab0d3a1bcc27b86f48c1704dc0c586ab0d3a1bcc1af907f1e8624944f1435f8d561a741af86f488a342240f1c9f514021ba452b4137831609ac355869d08ca118496c813703c649c499886f30cd61e6c4238f170c0e326c8fc41e3a5b21014214818b04d6118c009846700422544305860d0c0a19ac35280e7040e078c0f785d70f2a1142352c4050d561a94385866b04d6118c233827513a61e54981460ba5b2193475d90e50cd6182a4a8c4050d561a944a889830c9a43943cd82750e15260e09b92d913c625444c1826b0c0e19ac97a818b13861764167c9b1059d260e2318461013612ba4a8c137031609ac009802101ce10142318461130612bc0f68206826f4b644f1813726624bd42a089c313624b644f1818b04d624f62ec82cf938e276421d89e6826f1aac352870b25b2278c202842904d60094357866b0cde1e6c49e8303059e15041f889510c0e326c09b832092a33aec48b493d8f3644c20c5c6ab0d4a4b644a884290e160bfc49e818b148924f621486ab0d4a1c2c17f893d0c9a2916872879b224d24f649b840f08521aac352870b05fe09e41f88a4925b209ac34e86070cd624f413592d9081e10a435586a50e160bfc13c83f11492183434e8a451305292601286af070e43e41904a45881e036c182820705661f8451c4a2d8bf604dc90f495192a24b6435586a50e1610cc0c581c9215e15020c5c40f0d561a7432886530a821bc4180818a92a34b644a2826b144e28b496c894513c61aac352870b06022542516d2d9128a278c207826b0d561a94516870b1492189c3358eb5148a24dc355869d0de2211c78bc58d09913ad6207893713c61aac34e86071d6a1bc49a088469d6b103c5224a498d561a9496c89e3128a28b43858937081e1a7497a86f1148b43c406d8950945b4b644a2826b144f19bc83f84350c9a088c94e866f26763eaa4e1c6ab0d4a4d320c5c2790d4a1a7400d8013056a0ac408d818b05cd260e231801b0026118478b495184de24924a2c79b25ea1eca49ed2f50de124de23284610ca2039427f4925a67e24da2b1c2ff23810d7e32786f284d724942b1846508c209ac29a8651264909ae49286ab0d3a09ac97a84e50f364c4a135ca4525b2278c355869d0de24cb41af894504d608ac51a8a27127a28b2135d2d913c62914996835f128a08a44a8826b1305254649292f70ac509ae96c89e3148a4cb41af894504521aac34e86f10ac6249435284610bce254438583032036179c38c826a92a31ccc97b899084d709ac8488795258d2516355869d0de24b644f189ad138626d449ec6e5042d0d7e326835e842f179c10b4925948a158c96c89e308c2119c99f8917187e24940108945126e101449e865309ea3ad249ed2d913c6179c355869d0de24cb44a8893d042d249696c89e3148a245c2b1846708c230fc355869d2662194485790cb0f3647e442386f3128a24941354a458cde4cc42b192d90d561a94968870b1342150251cc405089d158e96c89e3010a19bc83f9351149a14ec51c86ab0d3a118497a864d265a2924378856314894d46042934f8cde4cc24c3d2d913c6118c012801b08ce261c2e7875f035d4d3638589a1820a4c5a4b9c3f912b106364d0818d12e5268611689a0a69714b44a04917923a08a448b4a0d8c72196c1158679087628b446289f1216e3aa41a68a0ca693289c11589ac946b270c1158a34a64303748829320a68b22044645343918a21f45f15341a19642ac8fc533f8456247299ec8870cf14cee94e9309a1864c2299cc63b0c72295a99bc66b243d4cd623184670bb24b8c77849b18cb2196c4d8533390c217b417153318ca24392997c42907e1261e2f685e1130d4cb634e86af0e8e3b9c3a241d38a5612e40e9532b86f6139498953298e0242e2993c73721c10b7e19082dea64b037427f531b89ca4c6a3ebc52b0fad4c8e3d68578a6431aac34e846508c2194406e850503921bca98fc0dd1dd94c6e5e486f4a633053451d531588261d1a989c6f50af1083e209820ea62319342cd436388020d8a986c70b1ddd4b26012801b071a4b22984c6a50d5e1d84982c43516154c0e0f485d6a5fb1ecc82a4b358ca22cd297dc7330b554bde231846125ed4be621a8f188b570fe42d550ed87fa43b41a652f7813612c297ac65321c90d8e18b83bf06c54bc618b83bf08460e6a977c52908753d0e3238f42a20f0bfc88345638dca158a975c7af15154ba68268771212127d637286e713e94b9e842871d20414b9633285cea5c719ac2e752df878a478217ec28d05fa159a8e0c425238120b6324868a85fb20b417e52dd8cd6) (q (ReplayFast.packedGroup 6 0x3ff41468ec89ca339540e881d903b6394272ace5f1cfe073c72a4e5f83ae07347934e4f9c9e397c0e181cd1e19397e7278e55037a397a727c1d103b2071c7274f4b83ae070c7b04f499216243c40e885f22ae0f7422049a992b226a21dec64507793d164d0870b230d1a1e29986869e87104c8794f1792ce1cd44c64eeb93961cd44f24ed188323afa767c6e713190dde18983769d8314ac1f14eb582124c5a759d2c3158e1b945674dff8a5a2a126fdc52d0a5e2ef23edc2ed0fb60b9a6f4ca9f0a522a726f2c185075a1d5c20f90c494d300540058a689b0b1dd431f884c935b19a44d64d6b88624832666c431020a087a63ac13f0415310633792f8975b10c45004a8b85ea46a2534c6690d2a04041104a5d869a295e88a886e949b18f42f7c5ef11651ace35987a4949303f40094a2d880a192409c8a2d04152916112904f119928d63ae87590d5d28b695c89d51d81289e33387af08521e92506c66911792806334920d0026088a4fac7ab081a1e3a4f8c6670c8e1e9435987a693cf1cd41db92ae93c7192454547f9913a1fe2043cd85238a021a4ecc0990126009a4eac0b1008e004a4e8c225138f0f9410649c38c8e19a4209820b0272310c90682230162004a359c6c30f221b4c35946c58da61b1435749b9886a439a4dac47101c613fa4d8c5490cae16c23c3c6650f0d26b632285370d19266608d91fa93233f5c3b04987809613ec24086bb0f25016636a80b50989004e00980589307004c965497b80264a9a4b1c0132505254600992a0928b004c7de494180263d2a49ec01324b124a60098f4e924b004c7cd4921802643ba34ac0130d2924760098eea922f004c7a2429b80260a6a084c013021123660098f488583004c16048cd80263aca1cac01307291f6e0098d6a8aaf004c2ab4797802631023b6c0132265033600980cc823b004c08e434f80260d3a3a2c01323cd1cf6009873c8db7004c46646b3802645da357c0130d65009e00980268d57452c35084c4872f01c41cb46a58a921a7631f86da8b27011423d45458a8a1b9c3728cce8a8b364c3748cd8818331341ff8bf8806b00d48e580c089ef016c09e44d387ca082a268c54f0be2164a256c4291f2d119e00980d521d111962308b4b076e2d1a230c3b9077631d200dd27d00350d06007923c859f37fc2ee8dfa83c7078c1678ed1099e3b3a167c4d309ae416a0f1d07b1daa1344831401b9bca37a42ef8bac80274b64167846100261aac34e86af13c608ac1a0932108ce26d49a4801b137219ac97a8a350f661bc43a281e28037278c00982cf00360d0499084672692118411589b50d561a744c184cb146a13cc329841309ca1192233c4ad0035119637a846488c3004c4e843918fb613221afc89d10fd0b3e77382ce8683006c00992d913c612b449242cf80361a7435790ab262a0d7a153c27906020bb20f1c7330dca428a0c6c66d031504de33387a08037004c96c89e3031a04dc00d41578c921a3200dd18700261ecc33792f48027004c00d83050d561a7406d883709ca4afc37881e302ad09ae37882b283c71f84159401b83c6006a086c66f013900862f086788037004c4a289e3026e006c010934b128204342718929123a1c0478185410ca2039488541e3802642bc20186ab0d3a006c010931709ea043c37882ff0d4a1d52012c423004904a606d82ae813b1eb48be4025877e1da2009c6ab0d3a004c32989210026194c46c81e309ee004e153894500260094328876c804b004c4a2854103c5004e009894513c6118415381e30a4e20dc090812904d633342ec860726020b3a009c341054e04dc21480131476189c3d480250bb2261a012c94513c60d0404e81e3106e26c42308a69054e149c1c84013813a0d0441b894513c6118453482a703c6149c012801b002605dc0db81af266a26c41c8c67912c6231411483908683027441b840503c604dc35580250d5e00842138a39134219bc7779317050a462c4a883f1071a4afc1a08320813b0a9c0f18945026e119c2138a3920fe19bc777865104461514964809c88cf0a9c4a2891713c51186326893d08c2119c3cb932d0b251e5e32690e50f2e24f40f1894513c64ce432a82a70a4e176433c8963118a42dc114907f1331258e4bd89630876264249ec64d0f2e1aac34e89218dea23663d6895c813b006c009809d19991e5e41b864d054e25143b6c9e320fe245a2c2c77707e10a9e1538920895b04dc777866f261111968fc879288a321842f082e2854f114415381e3024e04dc21487a70c4e442a153c451054e04dc21487a7266e118e21487a288a31eb40f184510a6a026c231894513c6078c293893d1999114641b845088c725144f186590cae26c475b8a5c88a3078c135c9450a75078e135845103c61aac34e846508c249c43798405026e10a43d692d1145a1e8a135c1e3128a278c135934f122d1146228907f0109114632881e284d720dc0f14257880a0e1a0f1c9d50d3a004c13581e304ae061a0f1c6ab0d3a1bd40f185790f5a078e2308463095a1aac34e86f504d604dc012801b08ca1abc0f1845120de420c82e876d210a1d142ac86010b0a17cc1368e4720fe1e5c43181b10006468446c8f6e8edb1db481e844d0e2a4042228c6ab0d3a1bd422849838a5e26b2135c94504d5254600980210236039a4a2c1370c25) (ReplayFast.packedGroup 6 0xe2e1c4838b151125f622e845f109925ee1d883b3075a2e1a4bbc46724ca02f24b7c15b08cd1ace034928f250a391a327c6690d5e088a122c03d0489169621484070c9e1aca1a0ceef085e3e5c1a045a18b4a16847ae496784fe02f24b2c02702ee034462e496387d643da4afc4e5179232b42bc495b9eba3d942d08f60891b045c802401180221232359c0110d65254e0088b9e92a300447a2494b802227c2499c01113a924a60088a68924b00444ec46c580221b12490c0111469247e0088bac923b004450049198022252a48bc0111d6923360088a448f2f004451644678022119a009c01100251e1600889828edf00444bd476d8022258a3a3c01112a11bce00889288db7004449246b180224552357c01112411a5600886948d5b004448e46a78022245a14dc0110535042600881088d3f00447e345578022233223fc0110f2d112e008876c819b0044066411d80220472222c0110aad0d3e008834e8747004436d42c380221aba013c011004d09161d18e468487081c10483e50483189c111423f8f6640920d7c53502650066324884a80230044121823f05863b244e780191326089c20d895b123e305409489cb138a45dc7db89e480330b0c00886ad0d4e090448f81af003243ca120c2c31d92273c22282410cd2004434f86b10896102c4e587471dd60edc1229000848327144e7801105ea247c12089c888970b0c76489cf027202fc4f28445138a0fdc008891f04820dec4e489d704e64712222c2c3055a247a161c2c31d924722161c9df0022090c11f8ec9139e08b448f895b048204a449989c9138a0bd47cd866f0826102c86189e513964ad44e68eb12352277442b8ea7216e4702122d1d50791008e205837a8023008c35686a7123e0044181870b060a1a7c4e289db13921c0489886f308962792011c245002300444e7401f8dce254a00cd06b0fd9004648f86ad0d3e004400c80230d62007c16184450cce257c60a87850c921bcc4b2847f0ede2464319930508f911fe34f80110a6e03748318b35256e439423f491980220064011801f0ede246431949658c9217542ff812724112466358891f004611f442589138a720212222c9191e86244c2198444923324648e449538a5a18ec85c4919923e1ecc48c42c3923e1ab43538953044e08b416189bb1f362684209870b1d490b0e4a98227123e1ab434f80110046007c333895f0f0a192437982c3262e048408c8e2d1fb643242c580fb256e1312161c91f0f0a27f41798995137e1b9c1dd82c3017e03747a489a88587192400880231fb643240a681731e4e0b0c4cd495392de254c4afc7ab1225254e4be891f05e61ab4353801104860064011801f0f0a19244af8ecf12ce3b9c205894121923e6c1bd8433024e04644a989770e163c0c4b24967931a0fe44b38f17076e1df48be8b891e9125be4be891f05e626243c2896f0a5a257c7cd93171342104c07489650f8e29ba3c2d0c50f09244e2098912a393273c4c9822b13bd1e16121823f01b61e1215cc2b9040d439600880230e9e180c0bb496f92de4a5a222c91f088a439418351c58dd648743f951c18fe6275a165c3ff0fe61bac16551a78c760b8c1a6518d88123f5a432c8650c651f76484890f106a217c3ee517d876e0fe4161cebf232e0f6c161444b8dce427a122c44b048939161db85aa8f0b103c15b46dfa6161b7a27bc5f72465085610a822284371e14722410b80e6042c087821b250d125e27b91d3092d44ae375912a8e7b02d427487c48acb13242b28faa891b19342a78633099244143b6805921de163439e848d0b99454e335854f259a255a881c63b0e6a469c43050ef88264a324e3c221043e189c4e350e98b1613ea007c00f001606d21bec38906fa052a860d0c111891436754850c9363176c4d849b58ca226d27a7c2f71e9d125e02d84969947010465147878be21e1a4e1cf431385134632184d0892b078424a50698c9e440a160c3ed0581016627780589f9b10747e6432b87f60caa145c295051537068278dc08537326c14d4fd39e123f4a4b1c40b12c51df61fd877c9f6f0bec8e4425d876609727a7c3ff1f6d0b6e33782da9e8b19ac5cfc40708521ace3d686b3013921460b4885094931ecc15449f1a512292498b49e99f4a17524a5c7ab13e109161218245265d04a62078128926727f427989e8924f14e430191ea835f44c44e781af124e13944994927924e0f9489881af0d5a1a7c217879d21d2194c272837b0dea1e4c398918d0ca61e4c34f86b120d22e7c1e5493385f62712496c701204d249e1f2891292331ab43538f44922706bc356869f265506be7a18429035e3d3c4a541af9e9e2464499910508263d0c00c80230f563eac219842f0af243bc49391bf125a06bc48982f922a545e61d48313239d45de20990ef1f5544ce1aa83caa26310a47a150ef8d3e1ac460a8b9ea1d30ec44e6494b9232252c1158932a1cb0f94121823f218a036c15b4f0381e61c042958f02a18b1ab434f84e5215e1bc283fc7010491418e29b83bca0b718fc39985dd255d29be4c6822d14dd3ef618991789f6718ec7e54e5f8bca1d5c3b942418482090c2188e5e93d30fd41fb89e89f571eac4234f9b886a43ca7a7c4351e85083e329820e9d9310a47644f278e6a266a786c5390e9d3b2620290f29cbf04141734e559f66))) (q (ReplayFast.packedGroup 6 0x8b432b85590b3e116422f845b25164c5c0bc89b1114e444439088c70ae615c433c814d039a05443988a4304aa116495f8a3b0c0e1944134852f142109a6058807306c6003c3a38269091a3a22521ca290a5224d459a8a248b5f461c37d929d0ea2095422f845b08ba297c32e85af11561f2c7da8524934b09544df8a30932b05e4945457784aa26f42a1d28b220a132449993168747089c32f8993132a229c390825508b208a45188a7109921eb40a688470e6215da1afc45908be11741af4255934a0e8c12a8a2086e3117c22d837084ab09541d18a430f5e150c30489e294871ebc4f18649113628de33d8649147604ec309873d01f527c632089ce930714dc8f54255948a09544c18a370a4e291449d86451135260e51b8527148a260c2f885d90cca0e8c324813b14761a3405f814d0f62290c22c845f08ba18f42b9889f1102138437289f0946f28dc52289830be2176422c845f08ba192409d8a3b017e0534534894306bf18f426d835f0ae529a612a8a44946f0e8c51b8a45074620dc49c4a4b94aa20dc4a749a988b2117c4d44a45934a0e8c5104a3f949e3aec4bc49838cca192434587af0cca19243448527147e26945128935055a27bc37489830adb116422e86410ada1fca51fc6650c8a1a2c3448537134a1ebc49a49cf88be116c4e742dba62e00ac16d4a358a6e234a516cc9b1dce2602507cbbb0f562c424f9c0fd08962cd24d2c3a3010a4c5c9458073134a28dc21a90af13861a9c4f98a4721d6283c17d87350dce1df41db917d1e92053405f80c8942b19144688688940b09b43c54a0386f627542058a14891f123c8a68697001611e248fc40f226e034410580e1123d275622c845f069a1ce48de437192fa0dc224ec49d0ae526964d28211074602124d2c9d5134a131c1d189d78f562eec8c3929d0d8614fc83586d313ad27564ea89f094031924207913701a2082c07089fd886a24724f8c3a3148d27561d1845908ba1b9432083f912b2242c44089d509b126961d189a493bb14ac28e49d7a30e1b64354843525164a7433486470afe31dc3c590e70b8e15f423e49d58a5628fa2b7c4331231158617c83f90a5627721d1c6670ade14e41d1856117761d3c4ea89c1136626fc2ee85eb13ae26da4eac56f0a72199c3a78bbb031610d498b928b209e03f40bc89d513e21764301856f07460ab450086490eda27f2500c45f08b629845048a6d131e27fc20c865d07761f0c2d888ad10b927f64df8a0513ee284c20c8fb693e315bc29c8e2c93cb0be44eec701122127562b785390bee38b22b7c9dd13aa14cc29383a308b2117449d89db129e0fe4320856e93bf192420791371266082a4eec561123527564ea85611236253c4edc435138515be372856e93b30b941d249d7803225524eac561123619a41d1874f128626fc2f585dd122a4c144a449cf92fa229c2d845218fe61bac485888109c10e8e2b083a30a42267c21a89c30c9238b451984f70bb217f43019317251628bc5158971126e282c2058ee3126604e2290c6491135055e3348156874714cc293856107461ebc4f1845908b6129424f905887470e8c333845908b611745198a251452267c32086e5086a136443d88812242242c324904f262e03a429087011406041c430876d14150e8e3d583a320be267a4c4c413123115862b089890afd26ee5e48a50934f25c43f38a2a8ac315844c489e2932b197c0fe845f08ba177c6c288a7132515863d786670ac22624113899512691a1e32286868ac326ec4d389890ac2199c4e449cd8c8a48222b0c5610a72262433389c48ac327342b088a9927e14ac49d456183fa117c22e8561144a292c4bc8ebb1152250c6c28888939b19844bf8543145115863ba81fd08b2117c22e8641116621ec2b049a793760fe44c4845908ba269c32a860f0cc2272452589590dca242c44084d90a4e27163248688934f26ec1fc898903fa199c4e489cd134e37f429c89c507f21dd40fe845f08ba22cc48189591275269e22f845d149e190437289a6939b1dd422f845d0c7e272e45990ba9393191489c49bb8cce26ea2e9c75f0ba52716320893a9153116c22e88a90a3926fe22c845f0e6618fc8de87d0937726244a789958c9214e434449898bb217dc2fe8603132a262245bc63f116d26562ec89bb0e4226544df83a3044e116422f8fab0e6215c431e8a25179224d24dfc9950bfa089c1d18a2a932b17dc2fe89bb0e4226542ec865f044e26fc31a89c914ce28ac32089c5149d272631a81fd08be11746c2863d146629544e2c533113526fe32f82270e4207f422c845f12fa1dd45338a330ae6053413149958bb2116422f8a63132a29b44d4c7330c7e15c24cac9a9132926ee2fe85f70bb2229c4dd860f1326298c4d4c63d14a226a441b8948937717f42fb89bb0cc2197c52d49bb914e17640fe899314c622dc53683a31353089c517499b885e24624cac5d908b2117c1c848b788b2117c22e87750e660a4e14988b69327117c22d817d0b6126260fe845f08b611744c289810cbe262445385af210e1d444b58ead144e1eac4b8898f0eea1f4431f85c0931307f422f845d1b0a263c4c4863d131b25e45e489149313117422f8d85131e191c39084590ae21cc439b89f512d1260e2bf8a328c2319b4275457b8802476a2bbc5770c2215ea1cbc6c9072d) (q (ReplayFast.packedGroup 6 0x4afc0bc8185143e095c1e1812303e50a5622c845f08ba05340b38573093a286444f88a307b20f8444087cd132a1cdc1af84d9052a0cea4f7c84d13da116422f910509921d1c0a6896f0ae627bc44c49f1939e1e8c03a884d13da00940dd845908ba299c51f910509921d1c05f896f13de21ec29784da93df197c0fe845f08b6117444688b306e216c23fcc0250ff2299c27289f68ff321344f680250cbe07f422c845f08b61fe488284c90e8e05344b78573093a0dc48da88988ff3116422f89ff023a0c1406d825702564afc50f80e9029a3ec43fc8572939f1e8c03a884d139e27b631b8639149d273e03a87a3109a00940dd89cf1132263422c845f099205342b9822b134d273e42680250cbe07f422f845b08ba223445985b113da273c1158a2493db44144c649cf939e13244c649cf817e05344b783710e8e26541af8a66932b14a4530437188b2116c1b8484d804a197c0fe825508b2117c22d845d14e22994529910509921d1c31e896f029a15cc44c888d116616c41b8ce33042601dc71240258cbe07f412a845908be11743ba884d219610fc7548635017e22cc1b889cf10f6240c3a88179030a0094497822b13f62964529492f88b211744f78a59144900960128a1b0fe627b2426c7790eea197c0fe845f08ba0a4c91d884d1166226448189a90376284c8ba8a3e852709545328293142d1e8e03a82550ca21e8c753883701ba432c1069105166a3d1c1f2815b145226544de8a71125e299450b81fd052526560a68995161227c2514c20d07ca2c4410f89d1032a28a434a4b11820203f40134b0988be26cc34e899c93e3252c4e049958cae21344c6c22b146521360fe822b13191e8e03a884d12d6265475d87a3045624d23d1c99512363d1c3d185d4932b253c4a18c9b12fe24aa4c6ca2b0526282a4c5c4310212087a4bfc63f13a924be12a865d14bd0a4e3ba845908be117431f87390525213603a892f1099127622c845f08ba18dc24e492f9d7613240a6896b08b2117c22d89430c6e15cc44c888d245e1d5c49783c314812136426896b84aa2532426c93500ea08ac8828c4312361e8e06985038d2a4a2a03ac07504aa262c281863b131e18e44c6450384aa262c22d845f0a061d443d1450384aa262c22d845f0a061e8e9179111118e195c33c852d12fd140e12a898b0a06263c32984130f461eb44b8875712d610bc115820b188624544a589548f4709544c5865720be25543d18429045625c23d1c5790dc2104c329845908b611743d186fb12fe213428e888910fa083448a84d901ba25e2426c2550a5a262a281c7750b3e26544b5884d02f206cc21a8502909b1dd412a898b0cae117c22d884d0b6206144f849958eea09544c5865708be1174217850302f226544aa81fd0456213c4b8890d004a21844b4484d88be1174453884d03fa27c694589548a0709544c5865708be116c22e85b1139e22ac0fe87cb12aa19bc77782250df603a4292897e88a70b44216864d043e08940d0862f08ce25dc52142d182022c22075c3d7116501d6229817d05a203ac03a822d02f24a2c4cf4075880a05f40bc8075041619341d189b280eb05e40be865708b211744f88075106e26544d989ab0c9a18e488580bf0b5e140c33c49f1880a05c402389b3041a109c120407582f205f40bf8075261e246a281d34509b501d603a8785128501d60bc801700ee01d4035850302ee4bc450e45038386116422d8e870b163a3a229c0eb05a208a422d845f0cae16c488888c7114e42dc43e822d0a06114c3c9c543133d114e3c9883708a6246a3c9c9f1220a02fc62184c90826194c22d845f0cae16c4453887d0b3e095422c845d0c721384370879323de1fbc71b8e35139d140e22c845d0a0626cc4e0899f1236193431d8837240a442c4d58997017e296637584e08a07195c52c8a2b146624d4773863b240a282c33c89ef07fa149c3f98781144a1b841bd80dd13e60f94281822494b3195c525867914d2250c41b8a4f0a522962525c6390c76292a534c66f130d29164f9931693e3150c4d549938a8626ca229c66f0b490b46075825514ca29144de81fd044e197c0be89931462229c4a6864d1476053488580bf080a10a412a8ee7142e48141bd89fb14a627c453887ad1482211c3c88453074e1cc437082f305a127c63ba89f0948b095422c845f08b6117494593170cde10d40bc8073119a103c20989fb14e225344f980fd14be294c225865d0c821bac97985b1017e229c43e84e09487112c9794a298c5e25da4f9c10113e5261e202842711991d1e2098653130e083c02788ff09021adc87743a3884e090451d42698fb219e2075c3a304aa116422e80eb137a195c11686371236267c41b89ab04d216bc26d84d9017e441437289c08b5f09544de83638a5226ba134c45908be116c43d887f111a22743a340eb86c603ac945817908b6117c94e87510b6a22ac3e591870df616bc98b80e908b6117432b822d0a4a28a2075d28b02f2116c22f929d0ea216d445387210ab2167c12a8459148618dc2b98571029a07343988607262e4a2c03980eb257e1a9c1344a4384aa417c521436384aa0d8c945931700e629a43d68a4514e2227431f89d50e6629be4848a170ef61a9c3728a5294d309542a189a514e1291612a87ad148726a453847478b6206f42b943638c6e) (ReplayFast.packedGroup 6 0x6ec31d877508be11742f38a4f145a284c4d984bf10c115b62f0856c8aa7293c4d5893b048742ac2ea83e707ca035406582428a07140c48a893908de3aec8558f470baa30fc49a83e501a618b42a9822b004e413c48d4573966a03743288f4702b628a22b6c5e714c5149622c845f08ba1364440890b116a1e02281c9490bb6250a25fc1fd0b8112760b3815d087e119c0ce808f03e91246336854f02c605c422d8c6308fe009c245861088b719b42a7864d044227449a3847e8723179c4c0433ba21a24cc51d4295881e124212ac66d1622088422d89d082e719342a7849c80eb153c32685030e8644bc0b98eed23fe166a008c011004b09544f040118722009414a80750c6e0cec00889ed1792250a008c39100ea18d431c8025052a0cec4a88011144a08b43f3897880230e442a780750c6a009414a833b082641a43358633098212fc490801089b7454c0b4820e8057175c2f9802a8677292c26d40758722009414a833b00ea136e519822b045a2704982898e80eb116422f845d00ea270432d8229129e263c41b8ebb14aa299c297886f118a21f439084db0ae6148605f887680eb19ac98b80e9129e29840c5865900ea1c04504433b8722194c4a8833a86e319b49808427220a13241b1c93304450cee1c88371045608b419d891b260a245219dc4131792150c4aa89ab215626cc1b1833a86e30e441b882290f250dc6264814d220a104c22c845f08ba25c44d393052156056c2b9899f113207f432d88b3126a2f242338747033a0dc471345038ca6153c3a18173093b17cc2cb445b819611fa1c8c025052a29b41c88a2f0a8608ac4db43918ca6009422c845f08ba1eb44a9895d108e417c32a86e1136e07f44a48837147644144dd88ff017e18e42978e390fc50a5614a8391145e252412a8a6b0c76116422e883714a21b94297856d09b227e443f9205113a26a4531439184aa29ac31d822b137e298c4a48391240a296c4fc83338cb24bba14ac2950c761dd422f845d066607f432d822b12fa213c462890d08b608a433c88b710c212745158ee71415127641b852f147d116e115865b03fa24d445b84050452250c855891486670a5424e845b0c76116422e928b262e0ccc05f80b108fe038c070893b0a42248a199c50308b60ccc97989428a0719ac21a904f262e4a2c22d89330666250c2a78c6308950cce98b80e908b626fc4d4893511324434890893f11520cca22dd305251606ac0d481a3262e119c07e8b11148618ec22d92bf040e102c2818981045a28aa281c9bf13aa282a22dc77908b2116c0a6804f02de1d24281873320ca171482b45039302287450984e18772124a24ec63b123612744cf89bf136613844d589af0c7619642948679087623144cb90b701b62184776899c89c33a9c1168954893b246c22c845d106e26ac2d786e509b215b443f8997113a48144d489b2852b095414a89a514ca12744de894d04aa0a54518841b0c9a095477381c9142e3edc4fd449d84aa0a544d28a650a9e19ac4a6928b0352068c98b846718c6290a1eccfa522190a5612a83d9052a20dc4a643d984aa19ac214849d137a07f43ba845f08ba13845328ee7142e218448183d91165138612a89a90e66227448492990ef627ec37290af14a512762028255119a413c532863f13521ccc4ea889d14dd0f663308a5e872329444db8949148a280c531435f8fe60bd45d843318aaa068c0b08330867718e422c845d0676204c26d433b88b2117c43f889d07210cce22d845d0cb2147a149c52d0cf101d622d845d0a4a14b499e402584aa00944a680750f460094149893b066613240a681691286204c1af4293929e0a54149896b0cae24ec199845908ba19e421d88c5124621f42078b0f09b50cce294893e8527253c0b48167052a250c4ea892a804b1e8c03a8255004a3aec3f39135215617541f383e501aa032c1218293052a295431c8a70852b095431d864114a50a4e05f825508b2117c22e829314e2294c4de89fb0eea07f432f86eb116621ec2704293817e117c22e8657052607f44c68775045622cc43d892e833706440cd846685270cec4e0424386662c4434a821e804b01d43d1802504860a4c2bb8993099244140a680bf08b2117c2b9889f1102150c4d588cb135d0a4e12a89ed14ca18f4529424384aa090c31a860f0c2a48ec865829314e1090e121816502b60f6414a89c087b3090c0ad8165029a116422f83d90ae62264446833b02ce095424e897f142d12760b3815b02ca053422d89b102f22c241f0cb11138d0f664d9829596224c5a121c25508be116c14a8a6514ce26cc52786570676081c121840f02f227dc2d891130fe50a5612a83d914e2294c4de849d01aa032c1f082951461127612a845908be10fc1038a17081e1ce44fd85712376203a1f0c25508b2117405f80d50196036c34a89fb199a1bac50384e11dca0bba1ecc3d9138229541f080d50196140a1f0c45b08ba082410382430c4e0f940bc822501d229842948b4c87b3195c22f845b067610fc103840f07b2229c2d88179048625fc4ce43d988b2117c39090b70ae21ce450887f313d50cee05f80d50196036c281845908ba265c29089aa852b1a541d1402580ea1e8c22c845f08b607f432f8025109a27b44e787f913e227bc52a8295257e02fc19d85b1114e21f44658a608677)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2a3443086e51216243444088a110de2a1c2a7864d215a18cc05f8fe28c2318e45528a7312a6218437286190c2e2424485889d110224e426f8aa1017e18424aaca93045229e24a9caa5266629ca498ca8304522a72443ca7b10bb08a454a44f9865e03ac40984f9078a057421f80d10a96021227cc32f09ea0cbc75d8ab5157603ac1978a8f0cb63aec857885d15ce14bc37291cd09f221ba42ed0af23ba0d3448688a101d62a3c32d886e8e87064c0ad81f68a9717ec2a547038e8a0fc22a5c027124a308a197c40f01d648d485590af24fe240419784f302ba10fc06880270a9608ac5508a9d154a1ccc7e5890d11422a7c367c6590a5221ba2a5c05524fe167c56a893115fe2c0c54c8b070eea2c04281c65b03fa03cc29484b910de230c89088b30a46147c2a587030f6e21c4243432f881e03ac91a90ab215e49fc197822b15422a745498a9507ea179c1db87370a0613240a6852f1d0a215c42e87210d9d140e20780eb246a42ac197822b15422a542f390af153a2a9454f83498cb214a48d3432f881e03ac91a90ab215e49fc4808aff16062b8c54c865b0bce1cdc19784c9220a05340ad80d1004e0674335852f10de231439085750a8e2bf41a2c5fb0916173a197ca990cb62b8c5818aff160e469c15bc529160106fe443886e81d719b45db840f215e03ac2188279044a088c083852508fe03848198207009a0adc1f881bf000d03ae075837115760dc475b866d130e140c2138223034642bc980840f176e19c41a2832f1f4a4afc3a1810b06922ad44aa8af3162a14b44a949558a5e2aac4a9c3b30e664102290c6170d39140e857923b15062a34543852f0dca179c399877b1212242c486889d1102228443786190c2e137c2908574868b109c827840f021e3e940068965257d0cbe33684270446068c82790330e8a3e9497092be81d74c14857840f176e19b4075822d150629f431c832f086a150c945904f119a2a34543850314f62a140858fa50cb214a4103834523e61b8452b91b88a0710d44668a870a86140c546432f976e29f4207866d044a088419783ed034606a45438953004e310c0709033151a081c53d8739029a0c4c1d4850081d742bc2078bb70cda29fc5778aff0c72255421a85432516413c4668b0716061dd44a785e915c63e940858b01040e0d1432c8529097247cc33c86e11186231443e90b709b2468c3c0855d01d525565db8aef0cda0894110832f07da2c0c4a9847f188640cc583894f15c5254e06880bd0c5642b24a7c3ab1f790cbe197845a929b179c6f342dd80be001c877869b05b9252e00b800b02ed072e0209162828300740a081ca92933bc470c8bd292870eec5aa4941863a0e9249fc0e1004d24ee37484de92731cdc0a88824926b1c0490a472b8e56051c23e492f8c0e4072396c7011d811b2e960872d0d9508560c7815b042924ae480876e8d771a6c78e439f8d760e7a493c6031391248e31f86411c09247e1d88e849237180c29f49158e6a1ccc6ce4901881e4762465cc1d0e72315a45bcf470edd22d690d88ee9153117c886462d8cb618b244fc2ff25bd22668e3887f8d461aa4986487782ce07da426c6e50dce33f2409c16501c24afa407c63f23711fe60da8fd3027e3f6a3ddc14b004d1ed6324891e802300443da47b780224aea3d1c0110f6d18562398598843741ec10d907c86bb0d743dd8fda8adb102c2b6432ba16e1dd48dc91a50c2a0caa3c9c00f12811d6e32c8bc6803f0ffc00f47439e321be42a0469f8e1a468a339c5ed0772440a32acf1f1321193e4308d908c5b196462846118c9a42b22e0c435080e04343d68eb901ea4b5c94e4197862e065a2d7c63f25f5165e39a8e448aef098c09d86490cce184c51387af1136278c39e8a37120218ca2b6c6490272082c0238553885a193c058920c8a4b132449991048a071ce418983a90a0205347d2820689b742dc3be44bf8f5a417a22ec6471776249c29b89d688b31b24896916f00ee37ca1c8cb1104490d8e217875b0f510b263d383e50d3e18cc36a879080573bbc2a7866f1be600ac2e840258e021084164401180220092107c4270cda0d8c980401180221164107845d0ada194c4a883910aee4c14115859688bf034c071802688bb179c5334397a1560f94585420f88b2004422e820f0fce1784536420f88ba1764107895708e60e5c0ce8193004e153c326866b0c6602d42ea420f88ba255c7d786bb02d2291c10784db17c10e5e4ab81690cd649a4275839703e911762f6864d0bb2263c26485e112ea26144a8849112e208ac4aa44598022116422e863b097e0e443268ee70bda25a422f85e110c24bcc1058975130a242c05f840f1f4e22044b08a5912f1117e1c88ee70c761dd42ec845f08ba25a42f0886112ea2614481849112aa07f492b43918bda0e4225fc63b0eea004422f845d0ce6149425f8903116607f428185af0bce1702281c63b08ba117c3ba80110ce612fc48188b303fa14940dd85590baa154c8a98ea70a0512fe292863b097e3aec855816907e61dfc3988611144a3bd45104611897e05a431d90ab07e61dfc39885590a4a08ac2a98ea71dea24e225fc525097d17064d98573128516be4d58a4f260a176c52845258cee19cc31d86e50a49166e21a894a897f15b498284bf0cb6165e2f389b28aef179c51544bfa60a) (ReplayFast.packedGroup 6 0x1459883b12352215c40c86e922ad0d7e029822d176e150c1af83e2892319b42a7824918c6040408d8a4288ff1d2482a87350e662e3a1f1c0eb14f229f453b8a83151a0ec419a435fa516068c3368435209e4c5c029822d0a862edc33881a901fa119c0d683cb14860d7c22d83e3177a2efc5c5865914b90f8e1f187f3066a24345be8b7b11421b3a22dd28b034619b421a81a9176e103c3d9875887c72d9c1988b6886bf1d243388b9517a21cdc97e433587f20d7a198c7d1222a1b3a12ac85f1d09093e1ff82f712210926326866d08b603544e8421987f609cc25c824907c62224419887d066a0a341478be2835319b419881a901aa032c588847f044106a6336833102de0f8423f8b110985014e0d4899100a506a60298bb7246a1394002d1050826194c217866b1f92001413388dd0c663f5c2a7919a80a719c40d487b300a608a412780530452124431c85431862441427285ed0cb202fc5fb86790dd24d0a0d4c0530452124410c82551b4a30bc6ec928b076617b494e9317034606a43a88b1108ce440c0b78d7484ab08a412a8c39186217b432c843b0a072fdc20792050f9a30ca12ac66d086a461c94e93172516413c4ca85c701fa068c2e4847f0c66119c326923702de26143a489a682df102c0b782068433014c11484910432093e2a18c2e843308a402c8c07186244142728579017e2fdc3708be310fa2384380817585ee1c7a029c4910b3e2e945ba896d172e2e9c31c841d0972196412a8503175e1dd410c8659097218e48c3931725161bec07480fd0a4611fc44487cb216e232443087f30cf22e1c5b0923702ea093c06b8ba3012e11cc0294503974e19645d28503166644142bc80f3017e1b845f1887b22421cb2281c66b174e19645d284b90c72461c94e931725161bec4ca85c901d2148c31987cb0c96232450342558ce209543d94219966607f40798a0b246e2ea433c88c30fee448410c851f00ce140a505c775083a48147738b61170e09cc3f983ff236109565d38659174a12e45cb841d0e02095459984e501e62d843c4c2730c630bdc12442558cd62e9c32c8ba5097218e421a9317251603a407e852308fe1f2c46486790bb248dc2a7864b174618cc23984c5185a18c436e878922c9016633685790ca64414621805913720952504c229185d281e91b86788923477450380eb21a247ec0889105092229fc57f8b0115862c1c32c85ed0875124688280eb045a2a345428a771506196421d85d9150225d424892f292d30adc57f44c3844a0fb44b489d08507130c1414a07a62e48d22f9c9bf25b906ae2f99266805706ac3af802a8e07471c38149f793ee1c2a501c5470d3927fe38c90888eb31e943ac87a687c719641f149fb8e8a0aba1b3c6b506cd27e62e492dc93ef09f47c749f193da30844f7c73718b527b643091a30e66306a2e9c19f0ba527ae2f6924c935f4aac4d744eb8cd63f2204fc4271d6e2edc1e6844e808b153c02284eb013d011602280410b2926be4d7870a89d701b403884ea93c3363c4308e088a0f0bfc13c84030a0e441a23ac4750381239e34b88e693af404c38c8715210507060e082b293ab18ec31c8bc2939f419c103432d8c52121419685cc938f0ad435c82ae938301b481149bf9b520fc24dec027127e02f24ddc0f3160126de2a785cd00f6499a4d9c473096126c632d8659153d26be13e82b4811709e404549ab8d2e12024d4cb210a522c6a4d3c1ad079641223acc7590d360c847dc8920934b1964760499f856a0acc02687448d371a5c34d8699064246424cec0732275265e207820a91b3044c877439591b20e524cac6d9131b02e426241ad835a25ee4bd898c931f179c69d41ad92f6263a0d2c1ad034a009a4c9c65b188926463388a48931f0eec1db8b84931b2e5c1dc8d68930b48646bf87331af126061d98c7e92ff17b453945118a222a0a242c629090905ce616921102e525f65508a990fa22a924bcc5e7154125d62f385ed150d03e607c84b092e31ccc2ba496ba2ce010425846ab8d5618ca4b4c62b017913e60ce84f8927f034449f49618bce376a4aec5ed0bce2f124a9c07122fd235e1f6904f0e89228e3368431044a088c0d181088c2318dc31c8c46868b17ec7df432f8e72311a188c52d153d03ae075840f215e0cbc13c8345246a10943aa83a712621844114895d0c7248d43e68a870c9a3b9c1f88a3b110e0c44451461181d60d148578931246a14bc27a90af081e184443a8ee71529228e0a688d6868b103c855832f215e03ac1a2889f09ea21d432d8abb156a1f345738b150bce14b48d34875953a2a8455287cd8bce21d21a2c901081e42ac85780eb0f9a08ac32d8b0315fe14bc2f3887510de2c1c46284c9220a13cc390814d02b6034457180270e6e19ac1a247cd9202103c855832f04f242bc0758a99153a2a842f38875154a132488284f3029a056c0688a95004e0edc39b866b08660d148c788a306221f348e74939897230f426c4345833a20942a38345010913e60c98026865f0cbc857840f01d613e449889391dce254c1148a870bce21d44aec4f51519254e8578931081e4944550887509ea2a9243ac52f0c721ccc37291a31212242c486889d1102228433c86190c2e137c43a8824927303ac27c90af12620cbc443852f09ea03ac85789310c7219ac308865b0452)) (q (ReplayFast.packedGroup 6 0xe9c20292510c7214bc50c85010cb219e44628833216e27b44f88c2b1842316c601831307f646da175cee705d518c63748be28c3f001418183db036e2544202863909d628fc928852f1432140432c8679118a42dc4f68bee8a033154270c7cd189d0bae18184251472153c326930703c64b74065894702061f1417543db860609e404f8372867f0c0c0db827906e50a661998c1883c7101498391ed08cd027e06d833e813b14bc21d4005800a027404f80eb03c62b5c22d8a2916360ffc75982f723ba4ca458a409f813a0014214866b12a20a648278223176e06a451581a308ce4afc0a6809f17862e645c587350e45027e00284290cd60a6482782230346119c95f814d176e254420281a92602027c0748a2b130e02742f683db1aae36ec7018d01083a1964380852d05ee485433c88a110510f6e2f684e107b634ac4a78d1a87b70f6c6c68ccf003f1c0417b801e87b71ccc4a783b90a021a746d98cdd07be0f6c30d86170e0214b431844e19b6a13846c74299813a2d3c04e821984522f9204ec66b000a027420289510432261c14c85cb95be1f3456d449396d21f345b74299800a02744a880eb04324c040748bb70cd6261c202829904e6124c57d82f7083a2c842978659097241fa249c005013a03ac2028951043219ac4c3829912ea0ccc3e68b1c85332b3c122c7cd15950866002809d12a210140758955043229dc546827307fe1bac17b92cf121620743e68299144a2a1a10cc229152225fc5528333153d078e1848aae813b0014214866b048a413c1118bb72602068c04e81e3080a06a44c3849308ce4afc04f814d043233246998d5d1a4a172c6b142198bda1e0c19987cd1ab1078e0028245176e4c0404e84290cd6088c0d180e9209e10140d4898708ce4afc0a6809f03c637ec5238b9516de2e845e58313075a08620f1c005048a2edc980809d0cd610a48278223034610140d48467013e1bdc95f814d130e1d24074863903c614bc3c486e90bda187c32c8175254619e230fc2731b36384c6df83b907f60c4c39b841d0c3d086620e86590e0208623c4cd071a1a1c0450f86ce8b970ecc39b86cf07f60c4c8d788c483c719c40028245176e4c0404e866b0852413c11181a3162210140d48467013e1bdc95f804f008205344c3852f0f06093c37d87010f5225742e385cb03c612c429d47838c721f3466984e119bd027e182809e813b10a433584070f5a290404e8e6f0f4a4d5c07a83cd232a1e3225bc52f083a196425c87010f1109160028245096e124e24989511705124e29784050f9a2df42a7864d1dce481498392dd16e2124c5ad44b7845212dc4a88c10896f14bc20287cd181a153c3268ee7240a4c1c96e8c0517e2124e05f84b7146d0916002895104890ce6374881e848b091431c8005080a0ce45a086e50f9a2cec7739205260e2cbc59580bf0e6a09cc17b878286730014122833916b23b9c2028a46867300141228a4f0cb610a419c852f143a2dbc43c8bca8673101437284930dee1f3419c8b8f16ba4c1c1ff92cf017e21ca19cc4050f9a124c372852f0c720ff443087351212242c4868835103a228433c833905e624441e68b4913d60eb437d9203024e4c1a19cca39074e0ce417b8815204202fc983874886732d7c5b483130c9a4c6419c4493880a18e418280db240a28e495f83a7029a1f345ce8493171d293e2758b590df614bc1278b43080a4814523c7cd16a528de39a85a8848b00144a88229048a2fba30fce430c3d207e2978853103e205250ec42909b30c1450e4245800a08a4202866b146e091477382cb8f9a2fa2122c4050c7210a429786e50bda1f345238a4f04e6093c3f982f708761bec485890d059618643d4888110a613643a880bf260e091461383ab2205293e5fa8bfd17e60ecc525c64d06261cd48678a3a948f0c1406d920514724afc6138c1b074e28b251bc4eb0df608a4202852f0f9a093c51b8bfd147f153c326930704ce4b7251bd20517d1268e2b5855d234521e617b8273084212e438089a290a718e4450885310f115ee2648405084615ec8a8919a94674a6c902925094630ccc6054a2f959e2b0455f894f159528b60a6849286e7101406d812906e64afa4a8c65312a128ae3368371130e48ea514c63512a249b2512c0bf260d28869008206943f230c89089a4943b0f3451c46dd8dba1312363c6c71f45286e37286e916dd286637286e918051b7636e83f0942f1eb473749bd87ee0fe468041758a5605d249bc74513790d5e1ab8fe490ef0f1443b457b884615ea2efc5df126d1236035848c867f1d5413c842505fe100c19f4a13886a3f32145c7750515282e1fb8f4893230ecc72f46b188261ac233ac41908363022002c991000a282c116822b166d116e0758ac6800b26440028a0b0a8619d41168b79150606a45c58419178619c42cb82f508b62d92508c0bd004d282e2978004934f238411489a6940f23841148543134f14bc6174991800a25b6296852f1ba123865d28529174d1d6637291b88c97036c776451f8cb2196c61844c3875e0cd215ecf051fe20af480b43e38c7218dc5df41758e0205d21afcecb09ae40c20bac6e902e9014e1fb8a8a800b014c115822d06be48d459b8b39165a00145a08331167648147738b2b165e0edc19a400589ca2cb459582f504e60fdc88280bf166e) (q (ReplayFast.packedGroup 6 0x114c1688873019615ec15088970eda2362086cedf0219187e32a83ef1f01155e2149079058d09d6202827488a70b4422980fd0aae290c22583e701aa119c35785128b8b1ce48d94379875e0de2231c11922090d0617d8bf0867f31441998c5e864f103c06d8a24803708b400d411b8cde10d47cf410b877e0c9a00dc3410a86001408583410236006c2f18657262e03a431c867112da19e446188c5224242dc41989a50df63a9200dc66f086a413c98b86390ce22adc6758deb01fa1bac3f98ddd121612e429483331102137c00d80bf1485046e33780050ce2043423185e3130e1bdc303811b1d6614bc338854120f5046e338866f130e181c0868435209e4c5c4d080fd02361b6c95f80d5132624f4203889682372684337898725164c5c21a852f0bc603a419f86e920f6048408d8a3920324afc76a828d092a3f7219fc33f0cae178c31c8679118a42dc265917519a5118e0028ab70bda4c5c07e89a1000a04343378435209e19c44c386f70c0e14bc23186db257e046c08b8f33039a3a4a231c52f0c721d2423186790cb2340c70a8e0f0dd6085a231c8c5119242dc47185c511c2251c0ba8d108683042c1a08463220a02fc0028229186a178c32b8bf70c72281c37486310cf1118e002822902160d0461a85e30cae269c30f43418452001421484630bc60d042c28ee70802195c43a86cd8a5e1b3243acc030f131f345fe4341800a118c2f182290ce20d043d682c70992211c6f485410fde42021a0c00508c6195c2f18229068214bc2f1865704521b3621d8bee868318e4601834117e5118e2148229156e10142318ee7145216163d6907888c708a45ff86e90a5e0b1c62f87f31212243444e85ed114218e433c88530c2e02fc95f9307029a315c4658574880f03d451043d782fe05f454b433f8f123322163c40508521eb42bc84c9220a0b1c520895f25560a8423183f1241622c2086c66f086a413c9459317080e043452080f50b09042e114810b067e3b9c1eb8a991606150c5838005143a2ada1ebc0051dce49f48198409045218e406d84e5040e166c61a8c331872195c2a4852f0cf2231485b895907ae27c219fc10b04520014207833f156e2b8c54c84350cde150c4668b070bbe2c0a19fc0050ce24814272927d130a1d2430382cb8f664262085c229000a0cfc0858ee709ea0b2c4438ab685973b9c201895d05962fba085c403085208a427a8875156e195c2f186cd0cde4c5c945904f036a0514045810a90eb13d420182870c722574902852f146628a432b8679118a1c8485b89ed18b625fc610433f880608a419f81b7077e0c145208ee72066463443a827b13250cfe20184290452001427a833f156e195c2f186cd0cde2334443c52f1576132c55a46cd8c72221c55283418a5e0b8c8ba433f89ea100c2148005060a0cfc06d89b7240a4afc77886cd2516166c1c68495068227dc34b81c08d9b481420186391452195c366920517de27b631c86e513d928a662f87cd18ad28969459317001e0d3c1034a21a2363bba50fc0db081e4a2c902800f144128764b484ca93e3361425c8c3093d70ee457149b7860a28e24c9c6af251525fe39b91b2928f251c662497ba2a205da4bac17f0eae16ca4aec42701b6072418292bf0c4e28e482792a90445251e3f98d6490e70c0c082842d044a087c313887291c3340c3f98e1490e70b4422981a108ce432409580410411207e621881e906737843f98ce6903f480426445c58fe62bc466a400580521714541802900ea17145d280050456063459b478d8cb2264a2e2c22d0b8917a62a792dc8b8b01d40148005045230bc0c68afe80eb00a45a7802900ea24c422d866d06e228ac4c38b1b23ba2c5458b92cf0cb217a41714075800a08a4014818d17c900a6014878d23b900a603a85430051021e08682d9155d00a603a8005114600a498b84310cda088c827878d0ce203ac2a0859f0dee3acc84487b3130e10144ba907b0b8e17148b6906f05ca3fbc04390231d291c8e4ca872309891e3603a866d03160012280c6d50de9124e37d84ea80eb01d42808b2881431f3459d40758456196c28080050cd610cc0508951246a238427284130ca6132488280cb0926176491b854f00ea112c96e89b70ebe22c495284c489272d8437480bf0c7219e4175c8c510fa2f8c5d340a1800a10cc115850105d648d4470822b175e19ac32d86390ce21ecc3c687a505522d84050843a85d7196c28082eb01d629dc2978a8d080a10ec4ba854f0c9a4c1c7a080b525b90bae280800507b6196c2028dfb05d6124c4f5843b16b11e3620792050f9a2ea2050c22b175e2e5c91b864d1dce02840b98b8712f628b2280c50101d608a491a8a91080a2544961897f10ea49042979307121a02fc4294631918a21f43184783a52a2c1a280c22d0a01140e20780db060243c4378840f04f2036c4e3412984f204a2280c5010452140c2f68639134e1e0a281c50311891e0e28f86788c632f8c6184503a16e21f42818c3909ca44145fb8c31017e18c2281c7f30a051c8e14082e8872b03fc081802684a309441ca461f987210ec5fb450192a208a400282eb0c3e4944338842506060f6c51c84050c7214bc50c85010cb212e433c88c510fa137c05f92bf25c209fc36d8103025e04ac048853a8c3f0014114861f084a0c0c17583db1472) (ReplayFast.packedGroup 6 0x18f43e187e909bd0cde37480bf066e32ca241c6610836040c04780bf0dd20bec29584b90336099403f8483103614743eb863d1062367a28ec87b110a4484410851c90630edc3e1481b90aa215c89088190a3b147443991568f23150c3c88c01198e451c32990cb01e6335c39683f51122217c3c747918dd21e4443c8653220a132486587e7017e05343e3cc1f066e31623c8c653220a132486587e7017e05346918d61066f0bec19b478f876e3a12394c08d0ca6441426490cb0fce02fc0a68d051b32384437fc2fb0dd20cda371c65321961f9c2bc8729108d1b4617c8c7084ef12ec37f86e304ee1b42053c3cd014d1e2e37b8f8281df197407747418c8e1ec4346408d811a04ec5ab41d38c82074a318c54912e1184e2a489ca8aef153c2f886430cd222f46b581071146112c7e18a428a0319741eec7d122261ef21c7c4190b2d09b68d48855104620ec50940c78cba0e3a046cb57011a2804063417593be4a2a063c0c7055a29fa063c2ad15060ab489b80bf018e2a341fc86410dca256448588810e81031e156840f0f5615bc2788577018d02365ab826d02ea29fc04683dd0c922d943738613262e3cac2058b8b0efa0edc206c73522fa2e2450543dd811a1de437b8a7725164c5c0398613081a29e408383f912b2242c440881d0dca1904324876d0a0223bc3eb83dd1d7e2e32280c6490eda1de405f8fdb148629ec0a691cd22f910361fc89591216207437286130576106419a82ef1e9e0c2c05f8e3102720a2c318417596ae09b412d808d02ea2e945b08b75081a096c5ba93170f8e2e9a0bacb4f16ae09b40468b5704b605d45ad856116cd05d698b810116ae096c324882d168a158419a83b71719023604689db1519023612d8175011a2f0a0bac1750a022eba0bac25b0a022dbc5c182fb08322f2c380817511be1d86411931701d24852280c25b011909b65ab826d0a022a0c53f8a730c821d6448588810c261de450d841b1d7e29ec2058139017e1d063eb8a848a032d3c5a5826d16ae140459586670c9219043ac890b103a242444e80850a7213dc3a78b3d16761ccc870814d1fb63b8c05f87e5165d14063bc86f714362d0c20d82fb1226192490486410eb2242c4408597010a17f4280840b027202fc3eb8b508a031de45c68749171e14ac399908484db2d5c1368501151a104c2b78a788a032d5c2808b588afb049c8124501882615bc046426d857609b45e18a83011b15f4046426d84da2a34882864908263d0405a840d14fe192453b8667216a09cc37484c9029a441405f915710363eac2b2857f113a1cc454385d90c7a15d2206c2f905ee2d82136c2bb119614040468baf0dee2dbc5d08a1b05f210641fb83b11ffa110420683ca811b199c323857f0f560234136873f8f4e1e9406186c31bf223743b0450185e6232c280808d175e2dbc5d08a1b08320fdc1d88441081b215c2058819106204e2046c6670c8e15fc5dd87ab081a323429c878f0f2218243a08cad011a04dc2dd82c88a03232c15d81ad0796140437b885b14364142280c6670c8e15fc3d5878b04db0f943c787910e5209b439f85008f171eac2bf86470cce1e9c3d2878b1bf223762dd8c7691970aec2be8b5890b72ebc17c885b172915f621786670c8e15fc48c8bbb0f561fb429c8ead055215f2464c40d12311e2e33386470afe2eec29c857d9bf24d5c3048c770afa1e2a42dc7ab175e2dbc91483b72352216c47181751795221e0d98f5a8f8f03a429587c690f314ac33088788aaf1eb42ab40c78222031c77e483387d209fc7a0482d88163b8c0b084670419138e271914123ae141a402c7d7174d184e17d8a768aef29e417c8a7e82771ebc51386670c26192409d8577105a226c39e880486cf07041f783668c9f103c0454631881629ea203c93f226d086600d84070092150c3184049880e0514024801b000a19c43d68c8d097e155c2f6860703662adc10c8f7a880f00142f18ab70cae0514024801b12624a2c7738af316362c5c0bc84068bc70514024801b000a08b42f186311bb237546d28ee7064e1d5c1d98dd3242633922f1c229028a012400d800508523b9c65386570bc619bc193928b0316413c784800f128a1b6c41945e3843230946268c47080f1d5c1d98fcf11f620ba142c407050905160a285e30036150c49845e3800a051455b85e30092006c5798ae716360ecc43a43ab990222fa0a2c1450a860514163801b0c610516024801b000a0eac21a866f143e4a2c0c5904f1e12003c0da859b028a08b432785e30036001441981ad1aea36946ec88758eae440a419c435080a4afc1f88825850a2374510464f9c1636dc6c88dd5129e261c70243ab8092006c1168229184a305c626925b185e0eac4a78a4b188d08660bf817d1849012600d8219045a4c5c327840b062e3ba40b780b715fe264c1df80488c9f08642a1822d0cde006c002864f156e2b9c57f8b1b0bbe261c58b464f84324a2c0d09317162219bc217904f08ce001400d822d0a86114c43a92bf0082459c0a6923b0ce217b4303864f118a329c32b86790a4e12d48ac464fa4761c8485b864f13c215244bf88331049193e3278e0a90eb37546ec8d750bbe374a0b7d28b05a24c5c0d0846702de2c42439c6fb223d0126024816e90671ccc6c94631845a282210cc01b043115ee329910509ca)))) (q (q (ReplayFast.packedGroup 6 0x87e5c3801b1ae9058e22989f302c6087c7ec812c8e5f1cbc30f811b0e0719bc21a8901081e0854861904f21b2235c381820707e23bbc0618006911f3c6c777472f8cde10d430f811b0066150c861928b031e1cbc20280f507e22264190472f999635fc00f8d768d4f1cbc190461f8cde046c0198a7b15c605144c3888e850b109c51c411b8236052c142445988b2495477740f5a62e19bc21a8ef901ea42a477742859f82046e08d82850352187c18281b7064d187e14281a9081219c430f85430f650a160d48543050919565468a77003e2a1208dc66f086a4c5c945904f0236102c35391851fae00140da461f886a461c94e8df90d8609f432a447f86662e9a03ac075041f194451d820f041900ce019861f08fe10d433789db260a4a2c8278d211a3a063c2b9854307c2119c4d38d1a93b7187c23f822d16e1269e6928cbd0baa0ccc2ed8d1e88ff10dc338847f0eb7150c42d447f8c3e11fc0a28b8b0a861d6c482447f8cde187c01984370ce22f2459a8a450ca24a2c3d9847f027e461c94e86c301863f7c385447f886e19c43d9847e91bf0ec446f4947971e48145ae447f886e09245db81ad079608b423f8b94928b4a2c0c784350cde413c9828d8d1b2e150c1f084670a5e195c6cd8cd10baa10ec2ed8d9487c30a540e4890102b618ac1f049059b26006c5ca475b8ac22e3235ec0c3132a3fa230fc0330296150c0118005086a10dc33887b3230e4a74361861f00460014142461f8812187a142d31701fa19bc21a904f02de1b6c3378435209e4a2c0078945262e102c7739243050a1af21eec6570eb5052e865843f01aa032c0a5403380662b44019866f086a08b47d48a788067150c0198aed0f762ba49828ab7006619643378fa12516436457081790baa1d5c1ee8aea91bf1d5c82d40338a8600ca2d5c5e1156d00ce0198fc111be08b477390af150a2a1c1988a8280673f0421b841911be18ec1168ee700662a1c399919d0b55237e1168a8c911f1be4620487386662b623accc9b21c610fa171c2e30eb11eee1168a7a8a17011c020812a850b1ddc14283f088431cd43b988f111e6223485b91f68653108428543259bca44248c442c185820ba2158c09503d61eea145c28b106e0ac214bd2ab0d2e43fa145cc95111e0a5c4d0828b0fb6368466b829707f2348c20c82b11b321f6c6d086e705e6291498b8d9f01d218fc49a89050f010a5e439828b05620a5c8578cd6852f0bcc1458c1f08361f6c6d083f905621b9c2c3863f1b3e3a9c46f8b9285171f6c65d82b1215e251c19440f784e61b9c3ba8297064a0a2c07b488f856219440e44329911e21cc194488f88362fb2194c2b105e643b46598ea7134e2d5a124c9f304910a5e3ba888f06520a5a4e5c63f0c250a5e87e829686570cac42b493787ce37d246ece81039a3ca2158c8dd0fb60ac418289a1197631ac6548c71195e1c04295824e85631f6c17982b113b60c0449b412182424c5a4a3c66f03160c1a46ec8dd060a0c0c6358ca917da31c443c8cae926f27b44a348dd856206ec49b87db11ba1ecc1e8905113961b9462582271bad27b665d86e519512786027847893b70ac40dd89370fb63d3446e87b307a2414246ec8dd1929272e6f6822718c1269e5f68227192925c603d81b092bf00346f7493d812e0244013493785e61f6c49e8301126d251e65d8c9518f632a4638841907f20ed441049378dc224da49ec7db0ded24de65d8c9518f63b44638491385a6415247dc119262d0b0e36182c28da31b4464a48a38376228a379c1f703e6026c3024221860a0e1a0a5c6950c52189c111822107d6040458886f30295010e02181f28a271e8c474873a82bf0c740af851284e309c417348df9afa089c60f48dd876a31ea465c09b0c0207ea408c8110e751f6e2ab87da81ef0bdc07b47db8fb632522e0c5c1262d1f3e1ea87ce914717944a44885813614d4096436381860d8a439c3b718f51f6e209837b0a8621cc3ed8227189521ce209843706f60ac23edc7db0a862fb23edc437098e089c158472da10e45ec7d8455f87d60c6e1f7831b0fb5156e0f985c703f50ea61fc83a90656156a158c2b119510f8606d8b1107c2065449b441182ca082219bc19b03e50ac619b8c9484a3104413c82b121e210cc7a88250866f023419b855f0e5a1b9465d485b8f661e42396c72d109f09e4180850c8e5b1ecc3c8872d17d9208632085868e5b106c3688cbb07f219042c383b71d5231ea2afc337011a157c396481b811e009a3f4c52b0ad51da618b90fa8abf26847a686f70f6639247258cbb0c8246e4485890d121e220442f8bed08361da43f48ce11a0a451c1d884b90a5615ac3eb884f211211a405f85470a7630fc21f8d0b19ae157c2c847e99f321f0a3b4c7b305523d3437b8cbb0c8246e4487885f1216220448689031c96392420d87691a0a451c68784b90a5615ac42780c7211211a42a38d0b187e14ea3b4c7c3074e0edc3b48c7a8e5b0cdc7a686f70e591f1e05f843e8e5b1ecc39647918cde10d48b547699d460c5c865816708163e74913472d860e1b44812433789ca0cda394c0f30e591b1e21791690ed21b1c3d44337811a1ca463583370f21147641d88be8907217c4184337886626843748653220a132486587e7017e05344b787c7017e1ba429584b90836120c6b783371b3e) (ReplayFast.packedGroup 6 0x37fc4374029885210041758211064619c41e290f901be209c014859f1dce059c95f804301061bcc10e8123024e0c640dc929300f612bc30240df81be3b9c55a40df99361564200865b0e061c2406f809d15611c263e68ac68e070bac55d447fa4fa11fa175c22b0452196c10881e9096e13cc773910516c22e945d480bf0dd214bc175886e8de70f1437946c78f9a339234fc3c1008518b6617882715390e7e2f38c8686cb179c5f4421d843a0e7c1b2431b8bce374a15ac5e719d1037e2f38ab4817b10cc7a884090116102413c830101be02f422d82b5138e0c6c01345c1800a17842e0427f97822f543f98b6a81ff2cec2ed8b3c819f18ec31b8bd0817b09fc07f84c1019e02f218dc1030635185632b862c8b4b00bc12644ad8e121d7425643d787ae46622c2c6e50fad0bb68a492b085030a0417644318cde10c411288bd2516041c1668ee90f25116e18082790812327a171c07b08b1006e01480330006006a0c2c6db040d05ae29782e28037116c00d81e902d6061420081b7060a167c41b8ee71de2195c122cb59169e1f3404e8b68830b10045468ee7150e1f3449890af221a1c0c53b416b8036091422d81e90b3e06cc2c28401106e3b9c2cf8ef10ce2181c0b5859f030a1d5c7bd8f791e36446c3ca86f11eea1c347b945858b3e06cc338925d233229f45468ee70eae181c5438f790e663c6c88c8f7688b70914115801b246a008c7739281174a3b9c5d4840b0cae14bc3e6886f175e230c462910509922234390814d210e43845cb87311fae0a8487742459652006e00d8229043207a441b8aa5215e44343818a9083d310a42c2401b845a08a491a8023003630ba0b5cb9d17421f345cc4029805205ac019800303d208a455b8245060a49142008ee7106e13945e68bc10f9a2f52122c1e904522adc122845b193610fc05f85a50a5e10a421f90cb0c6a059c1e2865b21f2048c94981f30bb205e433c88c3118a1fdc85b832911c1169667e861f1c15116e0f48229156e456c122cb6b106e2f0443c8bc683d32adc1228c490c2a116c0f48bfe88b713cc21f870318bd091641b8ab6805305ac019800308b61a7c2d284c700520f1452084011d7610fc05f80eb0d8e187c12246c781d62b3c43c8b208b4b169434fc4c700520f1434f45a5898e00a421f80bf1d7613cc0758401154a187c3c4445b82d600cc2d283c51482326c34f8b1b08b61f1c30f469f82ba059c21f80cb01aa119c27c808f03e5169634f816b0d8e05ac01980eb000a19ac2d2822914ee1cbc546469f80061a7c64d8be4812b025440d472fa21a1c0e05f861e8d3f05ac01980030d3e1b1e41b80048d3f03ac00284010ca2254410680bf154a2a4430fc27305ee22d4967461580362cf22e5c21917810d4e09783530265170610c8b3c896f008c64d923482d7000c0b585c1045a08ac25b8b3d1d46326c20584f318ae31243e68c5e8b8312dc61a822917563a8c64d840b09e6378c6ea87cd1bd512de205837b000a11d624e85fb01090c8661987cd185d085610c8baa835f0be417b8bf682db14b4618416b800619c455b80eb0616489491a84f319361bdc3d98eb3204900ce0868003180a08ac68b8ad1106e346c297816b1a4200cc75d8d1f0996155c692416b821a000c602822b1a2e2b4441b8d1b00663aec68f84050f9a2544692411b813606ba021c3170816059c21f819b008504360198003023605ac23a81e91d7604341908cc2821b11d40b6865b078a100431d883702ce4afc2148a3902464a4c2ec92cf121a228433c810d0f9a14b46a7416d842a0f1425b8c0d02da232c04244b78bce20dc5188c0888eb10043bc8c9b1d76172c56b444f95ae21cc55e43218802326c3e68cc0842b2fc40f4c305248905ae08d8033000605ac1158ea3193630346048331181505ae56a840b1dce0dec754898f1a6e32fc1998d38823700cc08d915b18e5046e0198003023608ac2798d40823713cc608410d8a5e3542019c03316e2000c1148c048067000c0198955021a10047738557106e2df45c187cd16f104364aa8837009101461df866b0ebe1b1a019c0030066008c08d821904562cb2019d23500070434001928b262e03f434a803300a2052c68b8eb71a423e8468a875702f203a42f08d1d0cb21e4429687ad1a4a18ec33c88c3118a223484e90b70f7a1a7c68f8d190e6205ac3008614800704347e08703006601440868fc11a2e10142138215197a3adc6908fa1251603d42e08d1507e234943ab905306421b9c35d8002828b176c21d410d80a200cc30f810d16e2051402880330c3e043441b8d16821b008c08d8005021a01245bc8b8316fe37ec2658ee716f9051600d8d1a82372dd400d8d3680a300cc338811b0e5e10d43378145260a4c5c945904f08b203f40c78695012a226441587910f5a12dc1828403019a04cc227853b03d212c40288474896f4c5c0748fa1260a25144488d931ae212dc66c48918a5a196431d801f199e235c66a482ba62e03a47d093051af635a46bb8d750cae10743808ec1112220ac48283e11995241617b8934913305142b9872e88e314d410fc471095d0516397811b043e4c5c0748899000a0514482810d8f5a04320a2c0050c7605145c683dd17222e2c6fd88d78e0226942f0933c91331cbc41b821f823600cc10f90af199635dc00f85431afd)) (q (ReplayFast.packedGroup 6 0x67c0ce8bdf0792119c2ea874917d21ccc1b280850bf641220ffc33f053205540508191009600a4338847503fe07de0b485f50a9e42ac97981f703ea0f9c065808f056111d60258299067e05540508191005219c40c9819d08ce17540ffcc5b0e9207fa19fc04b00522f7214cc191014207a6025815f810a1324882896f011e1f9c3a385fb02bd0556115815482bf122c25841558322012c5f240a18322012c050816902be05540f492f3017e08ac62f926f0fe6242c4408be318a107a6115865702aa057c31c8191009600a40f48aa5152a37a422841e98052012c0af8155014205a497982990cae18e40c886710dee1ecc0f4832f8a5e114214ccc210bc20a620afc1910096057c1158c4882bf05540c8804b0052057c115867524b6305c626829b1811057e0508029009606440aa822b02d2496c60b8c4d0bc20b7c4f38a9d184a1d4485592f302be066c2338265126d05563f380a1845600a4025819117ca49ec0508c57183a0cfc2649105029a02fc37f40a18322012c3088475014211d42978029009606440aa87490cae19c421d8c5b03ff1cdc37b87b30dd2428a0aac7490cae18440dd8c2118361dd41978733087615244818909113a021431885ef0ae2026c01d81ff1c3e05543ff800088eb06440258611005214bc88280bf0cae19e446284750cae19e4467885f118a20641fb82fb0dd242c441844758e4221f488280bf0992053460d90e10e6243bc3708be318310e9620b91fc865f1fcc7d9832f182d0e5e1158a90832306441a0c04b249106460c8804b01ba0214183811a8323012c59a815b1e8e03741ca88850109057e0c8815e85270c4c1d68516835f06bc1a0416d8cb20a4a07ac51f02da19e206fc42f0749012e0258ebb01e9012e21a866f08ea03d44f480df0cde03d401486710fce0e5c326816921861dbc2ea804b0b3216542a88e1d1f59037e23a84e101ea18042a186710a7a477437b87b301bd138607a84750cde10d42ea88b71f4912de32b84511635127636492b088eb090c07a444f8b7e2152162c85502f214720cbc2c5108503d60cb9305032a2adc32b85430ce212dc91d80f5164a47742284197832a03d40148aea832b4a2c0c793171622059421a866f209e119c95f81950ce21d6a07ac671096e3e84982849d01ea113c55b928b02f24c5c07484350a8619bc0148fa5032e101495f83f1000e414c43f444f8ce212742a1928b031e4c5c5888165086a19bc8278467257e216a0cbc5db0cae000c31b8475089e138418c8b211592065c57a44e196362bcc92f8eb0889f113c56f449d8ce212dc98285430052268455b87490bb619c424e87370dee15048ee8eb3210912de945818f086a19bc82793050a8615cc32888b71f1a117c319910b11ca3eb224ec029157e2ba4573833315d909a61348574882319e43ec9326832b062c66681050c4e18bc0ca818f08ce25dc208802685d71cdc175447f9046241223ac65715fe0c645804431918a0ec64b4867885bf178416f43198bb614a425c86791186448444685231f8a1f4a188c52d15d10bae1d6918885bf0eb443a42d98bb61a9214dc2f50b2d065e17a8eb0828b030c16f40c18bb6469a014c0290c6e18e40608197028a3b9c0118a8704522a820cbc2191dce2efa0a2c0c10646065c00d40c19f7600a602180c1005248d4773829b0432001453b851107ba2adc2a18a8715060514546429b8646006c91a81978cde0a6a014c0c1004608640148b2901820c8c4d0801a818303040cb8323048b2684001421d86622fea060c029032e3b9c21f821d0d3e326c27986f7017e3b9c2058043005201ec1228c2f189a03046128c4705f60a8c1d886e71415091633887b3017e07a43f986eb121a14bc42941e9987207a437482fb0afa422210ec5d9093a49ea0f4c52f189906e661a8c4902d6317a03dc07b180502864bc8de9136202820cbc0430ce213cc64d87b30dee47742a080df9d664222050c679118a42dc4be40438646010c00d80a113420c8c021801b014210043379317251622f4083807505361b6c2188207036e3f4a050c0430802037c01481e91dce20dc2f18b3701422d0206fc0431dce00a49288a9103d22a94967890d1142020e54f83112359010e19183c50086020c213800321f2209c06f410d8a5a2b2206fc3230006065c5858779262e0b647778f1b1dce44643ac408382ce4afc05f8c9b1dce010c20080290646020c086861f00f5020e86586270c52059c95f8c9b1dce0f142008437084a4784041876905e60fbc03d83ff043a037c2ec867724f648e443b89110dbe1bec0dc421d8cb213843c641b9a2da0bc4925855a81bf0274316407b97fa1f345fc4043878a100419184f31dce059c86592bf0c4e010c213800316160a140a590c3117a4bfc3f880830eb2223c923404389e62fbc014c211045208ac175802900862d845d784b71dce001423f8ba48087084432d822b0052010c03d8ee7096e11d493180df19d202746e940df84563b9c0148211096e196c021807b08ea498c20586c712da0ffc860867880f73b9c25b8b0315fe2b0c2f389690875010e01482eb04562c1c34f8dab0456084425b8dd9160e3b9c6f38043210e444446386cf1bc1010e23a8dea80530bac114865b080200a47738043106e0014778824480872a3453b8ee7150e0ffc151890d1142) (q (ReplayFast.packedGroup 6 0xe3c62a8c5b249e196419b8123055206e21c7c2f9071d0e1e60687cd18210cde29783370cb231540af8c4e866f14bc33c816b119e0cdc6154373989a302433a82f90b2d0d961158c17184200cc2b08c18832f196c2f081971bc90d061fc858884a30c0421982191ea209441ca86ef0abe435219fc7570bc2065c45f433790be0a62199d0af002105ae320816a866317944ba4215800a0852196c63f0c610c9e31f859085930c141b942c787c20c9a15ac73522f90a661fa83a4851300142e54075880a01d2134c3f50f1d021e043931684af18fc2e2422f8a220232110cdfb01190876754869e8433035c22d421787c60232107c40513a507fe202820e83ef100c110404983760122094c301025107a64ea808c80370c8c00d414982921a9a0cdc1bb043105ce3268172832325ac0bb410d8c4e0cb205ac40f139d028e1f786ca81430b243d0407b87ea1f72025c925217a009a008c0111d76028c63385e70096028403d865b014602d4567810d234d02d605180a100522afa025c0a10022012c05a40a18142028c0088837080a31b43e68c6480f7012c051807b152102d63388191010901ee00880a3009610140148837058e01ea051c0b5156a07dc10b821d0052004405a819b03d2196c0ff85fb0dce179c39c8749080a424437b866b0ca2443410584ef029a280c0514217805202d40f4865b03ee42cc48688a1062221ba0ffc405156e16ac0ff82d9013a053451d8651156107fe31b90b30f9a2424573889d0ca211ac31841f7833602d455d41e9809602d4547419b843a02d400886710323441426487ad148215e40f781eb09f63c1c25a41838dce31320afc521234d048e31b8657082102d6014801102460f0c1d38837016a0b1c37b87490096179c63c815f089a32d437388d482bf0fec41b86f70e920d9465a839f03fa1dd457886e70e6a107c189890312120a248104123816a1764008815f013607e441b8029058e1bdc3a4812318f21784658819f196a1b9c39a839f075a41320afc0b50bce3272091c5e7016b048c0508029002202d43a4804b106e101437b815f0e6a060c32d86e7013a42442fd8c9883072fa43e68be482bf1bdc0148749009615145ee865b013a363c04285fb042d048e014804b002202d405081230e9220dc37b8cb50e6e08742fd90910dd232aa0a7c131126604ca091cc210cb620dc0a78d92816b0284014874902be196c09180b5013a06440c18cb48323027465c41838cb618e42978679118a1c84461809d0dd207f41fd84c70dee00442a4818306061cdc6398e430ae2362c19c4183880a0e1c1928c8a82bf028405a804b0d9a195c5f54123814202d402580290246196c0a7c09d18f9048e60e8657013a308205ac011106e028405a8ca7002220dc014814f194a004441b83251906095c1e18cab05b2053495f8123066d053e41b923b1b26363c967890312123604446889d013618c4843814d1ada4afc1e18336816b028400888370dee10dc02581bb0052305c6238c4d0e721b9c11787fd18761f5404d80010e923a82050c01100520b1a008c0a100222b0c05a80a10022053c2f08ceb03ee338a0a7c0a10052004466580b50fce33bc578890d1142012c5fb865b0322339431c86be816b0044050819119ca012c5fb8ce90cb600a466582b50a5e469c677886f118a1c8405081910022339431c80291996012c2648ac3029a4c9c0af8cea802302840c8801115fe02d4583814f0cee054c0b492f3017e44ac23489570b55054e2f38b02829f028400880b5160e064457f8333160102d600880a10fce2c0c2f381910142004402587e70052194c2099105099205347a080b5029e2c0c57f863925ba151c54c865b15c61cdc2978268829f2c0c57f8639156e07fc9318ae3264e1c8421840118142064402580290ce207a43bc80110dd6053c04281f70e92261419f414f809602840f48011010a026c0ff87f312162204481883b0dd600a404e85d924c605a497981f5017e066c5f18da7186235dc6f28ddc802307a40508191009600a43388085002237540fb8dd30bce0a62008c09b00520644050804b185e35d41ff82df1b4a00446e9816925e618040cd81f4802318ec32d84510bc22bc4484889d1206223439a81fd14461dd430982d90a92054c0a785711ba212f428485b1030600444319192853335d439a87790dee1ecc37390952142428a0f4c0a1032200a43388299068207a41cb81f7129a0cc21cbc0a103d2373a198c6f70f661ba484a85f5066107a60f4829886830a6405081910096057c6ec429985320872192c737075a0c9214cc029032202846478671053237ac37b87b30dd2178484a860106631d244c290a2853302843f38c910052012c05087e70992053488280bf0322498c0ff829912da18e433c88c510fa1c8439b85750c3624ea14cc6390dd214bc43788c510fa1f5c6bb421d809602120ffc6570cb630d2050c22b0142012c1cb80a1009607fc5ff819117f207a4601808503ee08745fe41f782d2255c0fb92f308e6032c27c41e9832207a20ffc0a1009606445fc863900522fcc32b81ff180611442948bfa83ff18e4025802917e61f9c2648bfd029a4c9c39088c50d9e2fea050c0a10681055620b8fb6814308ac14c81550142012c014833103fd0cfe37b87b321450cc619f81f717d20cc45f3433f8326) (ReplayFast.packedGroup 6 0x2a340c5801f02c619443d98bd5253a461c77b85c918ed006e10b807501d6006c0248403011619bc214928b209e021c3aa404980ea006c17f80c1155e0122060c89f24f1012603a8403009242bc0cd8a7b15da3aec13f4075818212fc060866f002200a402484290ce2101403a88cd05120c4477886070a821bdc2a2907a81830124060802910b90306008802914f5012600d842901f219bc945904f0092100c07587550116021e4958776809303e404382890091021e00d80f9002237fc98b80e9251605e4043866f0852101403a88cd05122adc1ee80cf1de203040d781fa81f3006c07c87ad04de004493c40f9a4ee006c15080f90022182c07591dd0c2a00440758ab724da12dc2f08679118a42dc8ba8aa5032e2bea07cc005151a07a411780f9156d0a86857829b802229d2144d3170ca20cec945422184f20bfc271401b8036155c00d87ad155e13c4184401b8442012441b801a810718ec07c401b803619bc110842907b2012200dc083044206ec00d885c81070884144863b0bda2bc448688a10452020a144c22104522a92110c221042e03ac55b828900362a34857822f0c76195c2288a7a8513088414480331d7642bc2018ab10f9a2ad2144c033157509fe57587cd15cd0886008821714f2004432a4217906e007a079c0f315d1028e0518962842b01b40d84159a446056410441bf8e521fec194416d9082210c3e588ad2125058e1228163006605b40df82df173506fe2cf928b05c64c5c07e801f0066068435781bf176505b60b68162837f24f4238416d8c76195c296845082c7167c00f80330cde20dc5e490af148a062c5d7931716de033c70d8bcb170603a40b6841908fe230a0a0c37b07ca2cd406e8162825308a41168c3881ef2f2400f409f965a0a6c599409d975e08ac5a04043965608ac5b0401f81ee00cc002819b003e2f541448021080a14bc3e68bcd1dce48149838b9116d602fc39a85a909722f1a00fc0f70042007c32d819b006604a4202809f008602745c540438066066c07b81e90086008204ec09d172904a600f802101ee196c019819b0036027c5c58b95080a02762f087cd013a251a04fc09f0066066c5a7409f8066066c07b81e9003e196c1978033033603dc5ac4043813e010a07bc5570043007c32d8033033608ac5d28215028210cc07b8b6100422ebc2f0809c8043007c0199105017e066c1158ba50282085421980f716c21ba431c88050066066c00f822b174a085429786390cb621f4462802081ef00cc13c80db081e04a407b820706ae2e1a0a0c0330336007c1158ba5042a006c5ba8b8701ee2d8443c8ba681ef00cc2728baf0066036c2079205040e2ea40a682d8803f066c019801f01ee0c0c0df8b29060a00a40198005033619c411082170242050477886070e922d6439a907c842f0884213840506060c1488284c90af6118c09382dd261e0fc440f88970542446c87783cd0b1a410a07bc19b006603dc07fc9a1165103de00f82f3006600140cd81bf042e03dc59b8b3d166603fc596865707ea0cca07bc033000a066c98b928b0a860f7411080e902f203dc0608bc081ef00cc0cd82210a8603dc1fe85430ce228f475242178066066c0df801f240a050459b8b33165a2cac1fa83211682158459c4141a62e23ec07e8101148503de002819b07ba085c0fd8bd4803f00cc0cd80f7003e10140a08b3716762abc3e68b4082832684019819b044200141ee8427042e006c0df8141262e4a2c074810102f23bc433c88c5216e0c6c19a827e86370a1414a895d027e0e3418d8eee8283101426484e5233645440a086d711b1007e019819b01ee085c002801f166e2cf45998b3b01fe195c2a4852f02d619e45a088c509921394390814d005215d439b8b2e866705ac5a0910509ca02fc19c8b2a803f268407b8033000a066c33881bf262e4a2c2a180e9020205e4199833516d62dfc5ea801f178d0cd60cd8221000a0f7410b80c103f606bc2ed8b7d178a007c5b443338a860a5409f831b1d4903060cd8bbf01822f0a18dc467052a103c4d788e7133d0a6e20c829a83f72f2c18c8bd0835f469c21d8b6881ef03dc4d0803303362ca207bc033000a066c0df831b166e2cf431c86570a5e03dc55781fa81ef00cc0cd831b165a2cdc0df8b33240a10641fa81af16561ba419086f7168238c407b83348643066c59b91050b8202fc19c431b94d200cc0028671262e19bc21a80fd020219342a18453148637041338ea483f711445a041bf8036000c59741b9879207ea0afc7950ba103e632b84508067057c019801108060c14338811d106e036c7548207102604ac099815b0a7610a451c81ef0a1a1d1403b80f9038244fc1594195860a449c1f6850c82bf004450b8033866606540dc83210cb607f400884e501b63aa44279135039218d420782070066053418d852f02be06fc8ba8903121a4484450872912c219e20dfc52f0cb637846f381bf0e51057e2978d411a761dd4372917502be240c4858881127234e218dc6711bb2374c39c82d91baa37142fd87b30e920c6c84c43218666065400884e5226a103c0dc8321187100ce6ba8c131afe35e40198d770dca196c0fe852f09721ca4444887d216e268c6c241b9832a0ccc00884e501b63aa44279135081e081c1b2822b029a072431a8373070e0be433887b30a5e))))) (q (q (q (ReplayFast.packedGroup 6 0x111400b8015120242bc42581410a7e0f242a541418ebe0d1429f40ff800647c200fc01f182a00ca075c0031911007e019813b003d012e2ee80eb2165007e00f80330cce249c025401f803e012e04f8ae4803f012c019809f00921514571801f01fe175405f8aed15d22b9c0e98972803f00cc301801f05ae1dbc0b28099037103fe0198049013e03fa025c0330c06192400f859f24121924207820b226e199c045804b029222c4319873d22d9012e207808b0866199c2228017226a44dc13c86030c92012c18f838108fa170a07fcaed15d22a545738aeb07f212e407f4129809200ca025c445226e240406880170095027e04f80f9827600ca04fc0f9006619240248667013e17fc89a920902c604a40a08143152e055454841438e6a106c0a18de5107a42dc50a8eb3232d050e39a83b71d7a2b020a0c129013e00cc32485ff2412058c07c913515322bbc56181411bc904a6019804901f204a404f91350286054a0b1c0330baa44d42ff801f0b3e22dc6b58a0d0ede14fc92584591365054e57d8aa5159e1d5c20b928b058a20c20a1c41b15f62b3c6f28c81106104a60198049160d027e019804901f204a40a18153013e007c5508af71256105c7db8aca813f192446f809f0fa205344858fdb0416207405f840f0fca2b020a9c64902a6106c39a83b715ee379475e883d159642dc8579175162d054e20d83b711be027c876814d05f6082c2078ac0828700cc07c804902522c0c1fe82a312121f241758aee8283136c41e4129960e04a4592801f15f62a941758417125623f42418ace82532c941928afa824710343be40ff8cbe07f43ba89ca81f300cc16b80f9155a03fc0918a91076e1cd43be82fb00f71b9c5058b8900f5048e07c8aad01fe437455340ff8066012455d40f980660124324840f226a082c0a68abb013e2ad2079c00318d503061d58298803f007c01980c1182a2b42060c033027600cc2cf80c101e503de2ee80eb0fa103ce0198c150092007c5768a9515c60fe407b8abf05ea0c2c37380f90baa1d248e6811101e63bea07cc2f5152a02fc17788171046009457440f78066305400f8aed0c92103c857913504162b9c8e68aeb029a19043bf80f58bba03ae8dd832c81cb000c63d4087a4a6088c041c3e51e55007e2cf80830182000c56e801f010e10640724087803e020c0018fa1160a2be43ab82891d760eb4043823716450306945818f086a4c5c32486691f4a3c642ea80b90c66239443f847c803f020c00f854315bd007e00f80c101060b5c2a1928b15f60be40bc844f0531030600180830a862c9a041c0eb01ee030454984190c92020c07a8fb7154244d454840f781d6199c060808301ee17fc89a8437244a106c3bc8ebf142a3aca07bc0c1083603ac333864901060ff407b8603124e482429380f515b62c744f28b1681ef106c58680f5876e10dc04f90ed029a265c91240eb800603040418f9301cb000c56e82f9076e3edc2cb90ed159a190459188511631033e37386e519c9030601980c102762b52060c033027600cc04183fd01822c0c89a85d5244a2b0c05f8273242e1df2060c63f0c92218404f890b029a20747ed820b017e103c9128ac304e623ba04fc5490bba1a7204ec5dd0659021e0018861069a19047034083957600cc19180498f560122019c0031571007e0198083215e101486d801e81072c1c0198003141e3252024d1050fce211c2bc86b50ca6199c5dd8bb502261d2c35887270e7a04da019c049003e13d40194049960e01242bf891b177501260018b0480671eb437140298006377a00fc00302762c9a00dc0790ac500461f28222800b09240a04003802200a400d8435000a000c7a893172066042200dc0110036008c00f401b802200a4204801b01d648d40248ab7215e13cc0198b0716062bfc8ee84ca8067195c1158a9d154a2a842ed816a802300140088245002200cc0028083045608b45974083802200cc002801b182608a45c34011810e0014041809d00221eec002801b15c5027698b80e9251605e40028003086a19bc85780eb081e24ac0cd8ab707ba23340f48b8b171a0c645c74083800a006c04140878a86001400d80f701072b8c1158a9480eb2bec4b98af2809342ac91a4005800a03dc00d8543246a00440758ab7220a03942098653041605a40a680490456178454e8aa10a5e048a024c0050826194c105814d220a150c00d923502a62c0c00880eb01ca2adc57f82b70245010e0a18176804319ac3af81aa800b0084002801b0ce219cc3a88fad00422bc448688a1000a17b431d8229045a006c07a4021800a08b40cd81bb0646006c3388129160e4a2c1dc8a450e9226143d9929d23a24152002c01b0086012431d83fd00ea103c8578021000a48d455b866f086a195c4668ef10e6a1dfc48688a1045e19e203ac01b0066010c0758049156e103c855832307fa01d42d5822b215e020c16f8de91f422bdc579834915e901d6857840f215600cc0758ab70cae18ec93189850efe243445083b08093010c024801b00662c1c01980eb156e195c1158aa525163e84857817915f626a4936833e80870044024829b00ea08ac07f822b0036010c008873515e22424487883510be09a40b1801f16fe2cd45db814d22f22dca021c63b0022027c02140758022006c5a54049803619c404e866f2516) (ReplayFast.packedGroup 6 0x354c6af8d3d08d214ac0c641ff9a56355c69b88df1aa1064621a88e725563bbc8548f1b0de10636372863d12e6242c440856b1a5a237c6ad41838b1e1f3c478414585360c0c01941098d2e43d202dca1903062fe200dc05b0036109c33682230346261c827930106e207fc5db8797080a0db437b8109031a06a45888467051600d4103804d028a23dc16987491fce408484d8ea1092e3fd2084c7970065016e3cb8033084e006c75b8bb70352136201fcf21039a39c201ac041007e4afa00dc427020a2adc00f803500364a2c78490c6803700d4213840500b61d5413c819101c20f344c5893f0212006a02dc05b006a041455b801f262e4a2c03982cd079a06d202dc035084e1014142805b0321069e2ee8320832308341208627209d016e0c8804700b6058448b405b80b6064601a8105156e007c51d83a30ca23f4a02dc105156e007c0238a6924024a2a01ad28b262e041455b801f0342069c454808d0f2e14943c28035257e24fc925805a816f23740eb81cf1cad016e30388a31ca20efc16987491d3e073479d4035834e1e142928105156e007c0d088a9011a1e5c202893307ba00d40c880b70db500d61df8389092a181c451916705a61d247f9859d1fc23a7c8328ed720fa016c01a41919146181c90082d30e9201040c843dd834e04140d088a90f2e15021eccea103ae41320c8ce9f03ae4122082c4270f2e101441b810508a60b441ec83dd040e083431390c325fe088c07e81a10db6181c22c81910a75041698b83e312ba041406a80cb162220941e643e3884e1014103820d0c4e4bfc11180fd0026059400743dd884e1e5c20282d107b2081c106862721864bfc11180fd069e1b6c020828b02650f6606a80cb13250906103820d255209020edc1db03b23a0a1e6c427080a1a4421384050c4e454451d40b7816e3ba21d8c2a102fa0a621d6c3870f650eae1b686f720210e960d5839f85f603ca1b2c50f0669057e3d9836502bd09ae38e89d684b3096413542b183ca0ac21cbc3f90b0d0e3e37382b885eb1cd417a400380063e4a1c6c0030da10a2e001828a870f000c3ed4381800630a2046c00301190b3e00182ce86e7000c59f42d380060b4a1b6c0031e990d960018d6e86af000c7ca434d80063cfa1a4c0031f310d160018b6c867f000c663433b8006303a19cc00317010cde0018d66866b000c298433380063832197c0031a610cb60018db88653000c6d743278006370a192c0031c0d0c860018bce863f000c625431b8006307a18cc003186d0c460018dec8617000c6eb43098006373217fc00319ad0bd60018b92846b000c11a42ef80062f5a175c00317710b7e0018ce085bb000c68942d980063002162c00319fd0ae60018cec856f000c68542a180062d5a14fc003196d0a6e0018c708533000c5f64291800632ea147c00319650a260018ca88507000c70b427f800636f2137c003195d09a60018d548493000c69f42458006314a11bc00318c108be0018e00845b000c6f8422b80063622114c0031a9508860018cf68147028c8b6421f8016005c15c90ac842f19248658098837f19840df41fb8bee19944e441f981fa0b8c0d086af127a087a0f4c669241a318c48e41d3886601920dcc2f31caa0a3c1488eae835f1924771419d9342000c3ed885a833319144c1419380ee49520b9c603096505a64d0885a825314e49044111800611743ed4083803e2adc0cc80831615026600f8ab7260a007c55b80330bf2199450a8033003e2adc32481d3022204a4019801f156e17e433286490d16212c0498099124e1284253816906da1bdc3a486c10ba60f243a1854b0ece1e5414189208283064c60d87331841044604280330282024c8eb801f156e199449391fb1fb604a42fc8649109605a43a48111033a07848a789f90ecd044601981410126007c55b8665124e192479583e70bf204440fc81730791064e39a89ee82e710cc275875f13b1050600f8ab7006605043328927010905060198141003e2adc32481d2828304a4019801f156e17e433286491096024c0a0816903263f6c0f087490dee473475992e882d305a42a7895702e612642e64193803e2adc04980330bf219240a0819f032610cc41981b90c92007c55b884b0126059410191710be5064e094809303d10506019801f156e17e43248193109607d40fc8165035e04e41f48141079107a6912830b03d105063af8141151228420d7c01f156e00cc2fc81f903ea0594049820301ce02cc0d783c883d31d2437b91cd1d6640820d7c01f156e04a401985f90cca192434581f5035e05a43a481f9012610bc14f830f05ce48940b190290eca406a0e9c53f109506be3cc875f23d106ae0018c948337000c66b8d1321da342a0afc0030e92244a049c1431026007c55b8eb7081e024c13c84250c1609bc4df850701a213e40cd82210cd6057a0cdc01f156e17e40cd40938286204c857801f156e3adc019864910961114049853e82c7058c65a873518f1058e399873718f9024e00f8ab7033a005c00a83450916024c2a5811102c5064e0ad819303e905562a08154833717ec0b54197833a07b4038820b0c5214120b5c0031941058e733807e82ab000c56e8b1915463c0c58f4007800e193a044c0892035054e6a38d191a520c9c6a64089a00e39d4044900c828700cc324801f156e)) (q (ReplayFast.packedGroup 6 0x5a41ab87b302420c4419b8419230e1bec16e82e300a509b600d838706220bcc11582dd07ee0b8419387b302d20d5c4d0826d066d0b8e3b0885485c305bc14542db85c200243d442cf813614e409942cd80ae0916287889306c908ae156828b08120e1c1158301060a0b341bd808d0356089c122833b046e158418f42cda62e03f4156828b081223ec08081848283050411389848597022404242858c5210e212dc3bb1301093e2d09038845f14dc4e6422d8a562442115c2ad1d520a2a114c62b10150886322915f0c49043e2a78665086a15dc906904f18c6043a10dcc150413008c04641d58a9e15540bb41918f5e0aa20c7c64713e906362058139035e4c5c499928a8223044415c82f9067d05ce026859a82430c4417c833682230bdc17d8248820b477c81240f1a516063c98b843501e21af477740f1a15223940ea4089820a0ab4082801b0112371c07893051b96197404a82d71b461074380931701d2338c0c892151052220c76085731b8903c60829317022203c44f982cc81e30224082801b022214dc0788dcf17462edc4698da31b92253c0118d728223041400d808901e2373c04a8dc70e023714295824f055a338a078d28b0f5615fc94e85c704350226082808901e204445dd8537011903c60448105012a106417c931701d219a421a904f2516006c0908649055a20b487580f1235221544118173031e05942338fda82e72ecc4828b628243022408282d7176e023422982cc8113041404a82f9262e03f43348435209e0b6c94581bb031a2edc0d086af04361924229856d08ce05cc1ae86090e920824716804102420d64044421ba62e10d412d86690c8e24645dd87ab0afe1fb429b8ef70c1226543698a04831b041404a841905f24c5c074843504b619a410d8dad0e0206346d883bb07f246a442a8823242a0ab466d421b886a041412d8669031a4af4082809508324c5c0748669086a413c48f885510ae208c85b8649055a20b410d890519f20a8c4b98cf513e633c210dccf31bee1df46c14105820a268411441f98dce0ffc20b82fb03f104161c3822f020a0ca420e801b06120be410d822104e61b9c1d4822b0296008c17584c30459086e1c3822f00360c241fc82f9020a0ca420e81c9215e0f8431a822d05d61b940fcc3af0b0d04160b7822f04561cd45db8453020a18143a482cf0595059649486690c9225bc0b28b1113a1064617c82f719c5054e68882a31a11029e96980a6812b006c02cc05904b602540a98d3b033234d204ac059012a096c334808d16fa48b45bb415384b606440cc81531a92351432e81f90f5635342f283bb251605e410d8eef0ea210847738d188437197498b80e90df6291419041f984b606646a28643262e03a421a8669135a1e9c77b868b0df626543698a05064106663348f0c8323054c02c809504b606446b1857f177614e4304419180b2054c12d8d5903223544295931701fa4a2c171864112e61b94142890b1a5e22040d0856b08d2351c29c893d095d06460a9928b262e19a421a904f012a14dc0cc415380b2025412d8669176e07e421a9317251606340c8821b1a5e358c1428d510c8a14dc27b8152850b0fe420b83af0c821b942c382fb13be330a10dc49111a5064612d80591a76064446941f984b6023451a8b7c80b301640fc821b04b6352210dc05903f2156404a81538cd2096c21a8bb7031a4a2c0d1904f0c9206a423381ad041205340a941f98a7207e40ffc64909ed07e612d8c6e80b3025412d805916f607e429c8bbb1aba177c142856d1a3907e612d8d4480b3197402c809504b619a421a93172516413c07e817904362eec0ff86fb1dde1d440fc808d1f9e229c39085011aae19243b6863d12fe34920fcd28b0cd210d482793170b3e15640ccc19903f20b320ffc05904362eec94593170cd210d4827865d0b3e156404a825b068e07fc0cc81f983f24b1459a41ff81d219742ac808d06c63b046ab81ff0bbe15b468d436382f219742ac888b22223f3c3a88eef01862654334864910ca38b21a3cbbb262e03a404a825b059a0c866a682411a850b36304819884833b048a2897284374a2c0bc931701d210d432e825b0a72086c12086fb1d82222485b897313863532120d1871dde1eac3a885011a99086e29b853904b6350a02cc64900b219a4216822303422edc2ac825b1a7a34e41b1847d241a03f404a863302e634dc26289950daa461c3d58c9704361a141204173885a48343348223176e14dc0cc81f90c110166945825b00b24a7477b817303221a3a0b9c5c72235016602c8c9702e6096c33484351a72413c10d86831059086e12d8733012a2dd42f58559033234dc372852b0436064629c8d3480b31eac32380950ab219a4345868d0a720164304417384b6349c3348d17086a05cc64b818d8c8e1eac39f857e82e7025412d894f16e90256982931725160b8c07e818f012a05cc12d818d0486351a0c6d28b031e4c5c07e809504b6044498282e3031a35340b9c53902e5063612d87910f5e15640c68111260a0b5c33482cd0a72249c0c881fe859b34d446f8d2883230a14263819104810a161428d3884831b9431f87750a9209044818346850b237c69642418cba14ac25c8e3b11650636945818f262e03f404a8111260a0b5c12d86691ab635946a48539124e1d3c30191f5096a) (q (ReplayFast.packedGroup 6 0x89c54e419d811a089c18f40bd817a00ca02cc059158d05160a2807a80b30b143338059011a01ec16281458a72180c4e2405980b20eec16281450136243c4de825480b310dc02c4145858a199c04d8d01137a0a8c67d81219e1a01ea02cc059044e2fe208cc13b0049042e4ad810b206e16b4825410b8b46093a028c649003e111c55b40258516048410e8025037e003c04682270531009611580f3037e0e1c0078025066608dc64b827d028900961458121043a00940a281aa804b003c012811906310096145840b045606fc1c3836d033a18fc1ff8781121620747a7824705760234484889d1206208c0908317004a00a41df810b06c20534398866300a20a7a090c1eb03e204840078318824307c4090800f0701048611581bf03e20484179819d0c7e04841c3800f00b60d341cb4121870e04820f8c1eb035607ac11581bf070e067414882110ab20e1c1a4823e83d7046411580f3028a06741158387037e0db400781eb0c7e0ffc3c089031046009413741eb828a0b740f2c33304fa08da07ac0f5054506fe011828a833b0a3c773828a831f0d14073c22705b1014614180510515039639282c28093104c0198049156e24642b7899b086a2b545778a9913761cb2024c0330f560aa4577804920be262453f8a99086605ec56a80e515fe06fc58040e5941e00ca050c7310e6e1ccc571818f192d026e27287ab13c6283c0504035813600d40f58262819f19041a040cd8c861452059c0cf192d027e1ca8966813700d410b81eb0c92082c1f38fdb03e204940658285033900d601a83c1078601ec04d8098811f08ac066403583ca00d41e48033011e432c21f84670c52498201ac243078a039401381e503e207ac20292bf006a027c51d8ab70ca2121494880e7238e02cc9974243813601ea110d1490485046600d82988203046408041e98a6e08820b8c17103d1087e207821e858319042c2416582b60592002cea70009009617b802480b30164007409f8646027a024cc1500910ace2e4872a831f063c12d4095812a003a158c8c904b502e605c8722854f19247ed8041219108fe11f834d054e243c42f83a508810abe857808c854f25cc1b6880f06490a567fc87171ff90a0e183822b06190a0629a8533006509fe36e863284fb21e4141426b84d6275c3898717203d09ce1dd89ea83eb0eec57f41b180da3f6489481b081af08ac02680d70a1507860fa81e0819b03344fd40d78456035c8ae895e84db12d403d426984da09a47fc426d8e3a1c5481f42698e263ffa12dc387006509460d983731eb1090e1b792b105cd086612d926a83ef12cc03d41ef895e01ea0c1c5b70c2e16d20b3c5eb0305014e373805281df1524077407b82ce01ea0c5c77d0e6a23d20bac54f190901ee03d81ef010902863d585791f561ad44c4842f0c8e199c37a8cad053a02843d085bb2235022618687b5061d01ee03d80850596150c0b5818d15ca1cd4589407b8596021498b816b011205d4869818d219a150c5728b13158a01ec3be40f1a62e03f4334818b260a1924121857301e10226042808902d607ce21b821683df022457e41e19c9e02320cbc65f02fa17941dc842083070ecc39981830ee5065632e833082870ab460a814282cf006c042415d8bd62c0a08ec4c50db20a0205ac4330df9009e05a8403215e204c013822b070e072408e884f01b607dc75486290c4e081c095815b02ba110c0f781e10a1a09f43a280770b9e09647c58f1b0f5105760138155885226da013c813003642bc05a84030126007c0b3843f078a227c55b80d102ba13e4013887703e6065c035879502a902d60ca80930432059c1e28ab307d602d210cc4fd0125042e200810a817b086421980bd04a23d441ca82a70e0e140a118c6410b0a08c44b9423f87f20ffc15c4073a51601cc98b420f81760fc2104c17f0b7106e621986ad058106a617287950741067604782b0833714dc1ba858b20c506160e18e5682df04ec13a819b030a4b540b7820e8337109418183a7147106161c3829082df11243bc830307b620dc1b686f701e603941ff8779051209bc3be87350a5612e448485a9106a02fc1039307029a1d2419e828d204105a60dc8ec28297052c9598caa82971b9c3728c648243003c11b4119839a070c78841019cb206f4731400f8036067498b800f0352066a007d28b020203f4090801b0052066c4d0816902220e1c011840b02de0c2c0c2800f0a5604644cc83aa8243066c09080231dce052c31f86410649052e0cd814b041204840b4801b1342044411f841904d209b40fc832d0ac209fa136c3f9070e0b7c0a5802304120db416283af104109a60b7819a847f04840cd816913420cfc0a58023067209a432081f902de0cba029c41904e60cac029419b8242066c373801b134205a408883871d4a0a5c11f419b84da006c4d0816902220e1c19f82b905fe10642b98a45068a0ed40cd426d82d2006c1c389a102220db437b823f851607061c3823e82e710241598367055d05a6857822b00360e1c21a816925160b1c20780db02e6068c0d481c10d363a920b4c16905a208ac9458295081e036c0d0899e82e705cc14a416980360e1c75290af070e239c4d092aa824326841c3801b0f66461c94e86c302d20d5c337843504da048480182e123161c2c95591d104fa3bca170c01b070e) (ReplayFast.packedGroup 6 0x2b1a083c033042206fa07ac0f5086a10dc019841715e60b5c04681f513120bec01992c302462c6a07ac5431f6e2c6a078c0f90066044c07a80f9158603c455b80330f56041c113810f1521041e0198227152206345db8a2e81eb03c455b803301ea094c56540f581f22b0c07a8acf246200cc0838113842e29da083c3bb0b1e1d4494e810681eb00cc0788ab704a603e45618033042e29dc07a8129020d03d642385790d6a00cc32380f1156e19943a581130e4e03d427386f481eb03d40194121833e4802078c0f101f22b0a078c033086e03c40908a9081e300cc078818d157d04a621a82b08243085c1138a7681e303c407e8a76820f089c54840f187ea089c548854301e22b3a07ec0f901ef085c01940f181f22b0c1db80330e6a085c3338a770bca089c2ef8a9115964a2c21a8179044a413c07880e91582068407b88f311fa42dc42f89591d0a2b1c55e845f020e290a07bc0330cce1dcc03d8751245a1ea45638ac90df6197412040f1882e1d5c4c8910906ed038e09282068127305404940d3853a1bda064c1c51cfd02e6399828e816f01dc0f740999146069c4a440898e662fa2041c5830311014e0ad827e8023003c008801b000a014c64d809880a7004432880530416230409c80d313f9014e008800501e219a432883e507d2483c827822300a6117c0719185034626e42768089044207ba029c01111a2102c00880c907ca19a4111813f025a413c90783e9000a03c48578651003604a45db8120800b009429b80dd06f600142b98b3502660f9437c80411239004600d8053001e050c3348649010605947ed820b01aa032c34a801080a7003c0c680528113006c04440b385f22aa2029c0b3012a003c046801b2516150c98b86f707a2014c2468933029602da029d31701fa006c23085430c921bdc039802502b23f6c0b48a4304fa166c02987490082058c07b40b3812a003c32481590cd2023400d80f1010e150c98b8435061e1bdc1e884611e560b6c0a2820302d202e491280b28173192498b8f2b07ce150c0398435010e19a40468107017218cc22582b3073a28ba0a2c6f71d6602da043c6490cd2021a071c6490cd2038c22f84e90aa604fc0d184d31b8104b68b3858102e104a627f8f8d03de0c3c1764121836a046627b807a81e303c40368ca3200a3f6a078c66924a6088c03583e5204502ce0a58ffc812b2804007408583de43a40fb4059804a04ca029c05919c9012e09d809b0cce012c0298c9718be021411381450119021604d80530276325c0258c5f0cce009429b80dd166a189409981ed044e2f52029c04b0276199c32481c9004a014c29b80dd166a008c3128133029a07b4649808517fe089c5b540858dce0bec0428227056a2e42042c2b51839014e042804b00a619240e4809b0dee199c09086490392213401289150e92408417d8c68810b04ec649404b81e2012a029c13b0c92072488080bf00a633ac67e82311a05014e10d813b00a637541138c4880a70ffc88080cb017e3b9c49186491dc6058404e8c150392213433380250516271430487f3127a242c098881d1102040c40a87d71ab5012e98b80e9031a04ec04d86490392324c4a1809508320be491491a910aa215c41190b70096014c03d819902a5014e20c82f9120a014c70a404b9b2e241466a40258096009408c8c93010a0954025802517d502161138084804b009432480250cca02cc1458688824f1a5c1428015229503de1af83d881eb191c3dc40b3804a17dc03d409d8c9220b202dc46f0bfa07a2025c0250136012c042805b044e00943248119192e177c03d8539241217f4648404b81ee012c042805b044e009408c80b3192e199c04e8b35029a03d40908d78813b012c04e808500b6089c08c80b3192e1b9c3ba865f03fa00942f2822b1aea1bdc4ac89031212227403d85391e1a26143a48d79210a152452640f78232012c04e8025013607c204ec05b0096021408c822b013a089c665409d810a016c1138025023208ac04e809b19dd02760428025023208ac11385df19d2199c090405b809609545ee802504aa199c02d809b17dd016e0428255004a177c0908be88097009404d8255004a3b9c04e8be90a92016c8808127017e06bc0a6802304561bdc02580f7189a18f462a865d0a5612e471d8e3d0fc5012e12a811904562fdc0258c96813b016c0129101017e06bc0a68ee70046021408c82270166325c0948733013a18fc7fb4129823208ac6e98ce907fe256448588810582376a059c09b0049016e012802304aa08ac059809b00b502ce0128023010a089c04d80b2810b0094107819b0232021429b8f47166a037409481ed025a0e54141419b82322d2c0cd808517922d620cdc2a305861b84117841b010a08ac01282f304362cd406e8b5d03360edc8768b68858708bc20d822b004a0bcc75f821b16b90a8e012821b045e106c7db8b46845f0954594420f804a08bc042415b841e18ca094c15b1fb5021604680250252180c12a8084825301ec012864902510a2e29c807a850b1a6423b84c484fb013c2cd42558232268414140b3823208ac0594185830a07340de8e60830b0614787424f839a3a2a123c119036d05560aa8032801f003c019423f906e00ca10ec2790856435c4bd41f1850e0fec915401f803e2ada0f5c53f03dd06fe21b8217011a)))) (q (q (ReplayFast.packedGroup 6 0x3c1054057896201ea01fc03d08ad00ce89b8000801f000400780e1226d003e8578001055a024c046800307a2103c3da8649041a034400782ab054a00cc4e0813f24020694499897100ae00fc1c9864e80af00042fe858b03d500fe000827908560bc42ac840f0c9208340688003055a024c046846107a248243e2803f0cfe0afc02b8e651cd239ec7418e7f0d6639e202bc1d901ea411c3728aba807f019400040338002000c23082ad01260f44215840f0c920e841cd831d043a25940198963007e02943ca879f244100fe000801300fe17f43f540338002103c324820d00061184156809307a2123400980298bfa01ea009c1071cb5003e000840f0c920834068827908560ab404982e905ce004c4ca83a1043a1e543cf80fb0d15000e09d8001807e10bc0148003000206ec0078033004a096c20780db00ae05bc51c92bf0592087c902834307de01b43af84eb1fa2037c06b812080db096c01482d3000206ec00792070c0e228c7bb83b1053d015e01f8029000206ec12d8033075a292402b874905a6181c451909880af00cc9028002807f00a40018001037600cc12d803f079648140af403f885200040dd8003005213640194029800206ec014803f071a054c01f8029000600040dd825b1492026201fc0030066036c04480010376003c0198025036e48fc02b803f0006096c0478173002644ec036812a811f000c0aa8351257d0226019800301b600cc012800f00060a642048001036e192c10381c9011205ec07540898c4e00040dd80eb02b21d443ab816b01fe0a7a02bc029000600040dd8033047e0e341d681530552026201fc00304f610240148001037600fc1c68fd702a500fe01f8155000500fe001840900660054006801d011e09ec214834a805302f4001c25b052200cc01280e7005200040dd800f04b6000c0b7883704ea1bdc01f83730366094404487150a763df43cd805703c61934983809114761cf473080fb03b23dca02bc0010376228c3038f72807f00cc001883700521094012809f019600fc0f1864d0bd2040c08e403f8066027c05f8029000612b412d88370dee00942128a3901ce00040798057017218d4102810d1e4200fc48581bd022e20747ac88ef0ea609c205cc0e70066009412d8003106e1bdc0148425147228ec1a180b92041015e01980030052027c256859f04b620dc01284251472015c51d871d0e2a0d0c05c825b0dee00cc0738001210a426c092873d1d4207640e1909124e63dfa02bc003006600a431a810d1216220410280d5017e096c41b86f7004a109451c840502de039c000871d01da14ec4cc80e30222395c76e805703b23ce4252849f1e5a3cc40188d868223039c00081d1039a3a7472684a5093e093c748803b00c6121c438911723260b0413740ed81ce044401482bb000206ec00780331e6a07440e6907b1d2a183425484a3022e3fac3a9905d20de3c0409a8fef04de0a6401d80ed0f8104460008033030a04947b781bd1e69027e0018033005200942128a39257e4c1c88583a7013d0436073878107fe03ca04fc62b0cd600a4019816f00f6027c07f8751021a000400783d307fe0b6416f82b702f6059a086c62b0cd600a4019816f013e03fc3a880010b1e0a3a07fc629000206ec0078033004a04342eb849f094604ca04fc0010376003c0198025247e267409f809f127a04aa001c0030355039e001825b00660db441b838f192d022600081bb001e00cc012825106e61c747b7402981e600a417b829a80530a6c0148033106e03cc007825b03ca00a4019883701e609bc1ff8701045a0a22014c0f3000600cc012825b192e044412483ad0dce409414b892d0051000e000800f01ce00040dd8113001e03fc0018437000206ec1ab87c310ae42dc3738089234903fe21b800103760514091800f04b6046c11b86e701fe0e7c21b8001037600cc01283ad06ae022480190251eb640ac1c486b50285048e21b825b01fe2924007811b046e0e7c00081bd038e10dc00081bb006600941d680891e4640743f7902a81ff10dc019839f000206ec07f83ad024503fe07f83f7001e0d34219839f086e00040dd8033004a096c33583ad06ae400c3d2844107961d4442b8859216e1f2408d8237025220bc98f8be88237089c00040ff82720002013c713204d00061508033004a000406e811b00f500060008033004a096c01380ff06da1bdc1d690250e2a427a07fc027000200cc75492050066009412d83ad05a61d2407f8715214d009e019802504b6009c4278ea9081e036c4d789011f161a8412c402784b61bdc1b68001006600940e083a5000300cc41b808d004a491412d8033106e023401386f706da3aec21b874905a608d43fe87d5048600047504159801e096c1488299054203ac147841f02cd054e0198025075a0d5c1e79002828b0d1409c82b8813300cc1d680250c960e3404c892e8287096c0848033004a096c35d81b88273003c073412982521fcc007819c825b03741334113801e096c11b822705dd02260198089044e023401182f48113003c0448735022504a6007818e8247003c019802506e6221a089cee70635032608986850191044e0e28e7c820f07647a540f9804a14dc06e86f906a503d607a803301f206fc57f40f581ea006c57f40f58066041c54e928b031a4c5c4ef8ae701ea) (q (ReplayFast.packedGroup 6 0x14477080ab0189014603580b6807b009492a8f6d0a1e229477040398e2e3e0c3898f850e3a3d6c01282ab01a613bc293807b02b601fc26386d308d201444da8055221e42940848f871ea600f476c886d101200e41268f11064611b4032800e80ab149c09b87171f061c4c7c2871d1eb6009415580d3098e1b4c376884701c20b548a18f551dc201841228f6d026a1b12027c019004a1c747ad402d81aa12a4252802d03460232016c49b1eda12947b880df01aa398c080804f00aa131c03f82cd013e3b8405e802d010a01648e190c8805b00b47b8405589021adc016c7171f05005603d8089093e00540768098802b06a47c486c91cc612647b4849f1ef60a04896801500aa1dac0168f871e221c9404181a7033106a624f87651ef5069e3e289071f0a1c347c1415b81da036c0ad41a58da603820cdc0651e25007601280dd003a0d4a0a4c0d5033503960ea92e281c31ad40724027804e405a00dc0d504860294012813100f605240fb826d0706006c05280e081fb090c07e41a380fe019404f41078d524602070c0d701c2041a0d0c04b156d01160718044801709b400581f6833f01940ab418589f6037c8ff4143804a050c499813080db0294012806c8037029404480dd024a006a00fc6410c7a2c9200dc9ab2561006600c85270221006600d80190119006e00f801b0a4e01ec00f80bd01f203d42958b1d164206144b98909011222740928ab7028a095c574401f81ea14ac00c808d153e000c1138b008033149c00c801e819710b40658222833b0a0403d419b831e18220b2c19102c90666032863283273b9c1e8418f81be01ea06ac0d500f5052e0528089013d02e6052802501aa037c05c814b26460f4423287190529052e05280250e92058c38b8719202900be0178186827b035405c80db014a009402c8131027a041406e814b000a4c8c38b8192827b035400280b9027a044c052802507a211940b2871b1cd504f601280a50262016406a80b9008e022406e8025031e1c6c3878e77027a39ca0c7c0a5004a39b43888e9b027a3a5a0b2c1651cf904f6075818e805f00bc8cf88030279064e05283d108ca0644023834f03863d7a0c8c1cd03ae3c920c7c995001d063606a80048173037c06a80a5004a01b40528025031a063c3a480b907a2119481e871d1535063e052802525cd063639890ef02c50586052853e828f079c2de814702c104ee07680d722c104d609a813b0185026e04d86f6814b029403d4165839e394a093c1611622085208fc11f03be0104065c42d03420e4200ec01d01960592066c10509921bda005c18d091e153c07680d70c66049c23c89e1001603320c6c3990b2611ec34b8e2f03ed011607680d70089062617c8a92819b035c066800d0d55061607a852b160105d6076817482f7153c8f1417581ae05d2064c025061d0006064800082f307cc0004087810e000202dc05b000105ce3fc80008097012c000409d813a00020b8d101000101460288000819b0334000416ba5d6000204dc09b000105a60fd800082cb0a9c0004161836200020afc8390001056e343800080330064000410f821e00020acc1910001055e4e2800082ab08a40004153931200020a4c2cf000105160c68000828706bc000413b83a6000209cc741000104de0ab8000826b04dc000412b941e0002094c9c90001049627b8000824715940004121877a000208ecfab0001046e3c3800082331344000411384c60002088cbbb0001043644d8000821715fc0004107a4120002082c2ad000103fe7ed800081f748b400040f98e9e0002079d125000103b6332800081d719f400040e78cf60002071c5f1000103862ff800081bf17f400040db8bee000206bc64300010356301800081a31eac00040bd8cd2000205cc7b1000102d63d78000814b14e400040a38d1e000204fc68d00010266345800081271a0c000408b8d020002044c649000101fe322800080fb32b427288e680f3064c098407188ca0f44134406d820a1c744ff40658cce0002021c0b5000100a60b19040800b00040468b350a6e009406e8133008204bc014834f009603a40118005106e1914904807b095217f41e8846509fe03e4134822903522d245948293168d00a6000808d0a6e191408c4013800224cc09f81ff0361003e31980fb0085001e0008649081e082c0008013081e09e4003842b22a2101a003c013001e4a7c351800680270004156809300fe252c001800f04ca06b41e3807900fa004c2078029156e022408540138002103c324820b0002003c156809300e2002c03e8079129607542f892e4801f00041568093055e00041568093001e000c1e581ad00ca01b420787b50cce022c00981490366414c710913c811322c4045406580020ab4049800f00060f2c0d680650f6a01ec2fb85fd156e1d240d991cd07ae3d8a038c001081e09e43248433041a454449f406d80020ab4049840f0c9201b405285fd0396082a036c001001e0ab4049840f00da0224811806b00e2000415680930006003c1e3800100060ab455b8093081e278c333808b014606b43ca810a811f01c492a40898002003c03682ad01261924332807f008207542e785d112a613dc119407f8002103c1b5406d80020ab4049840f0f6a192463a8fea80cb0194000400f8002003c032c40f0add003e000840f0c92) (ReplayFast.packedGroup 6 0x16ba012c001151d00560008015155a056403f816b021a0a040a44015800600040138a9915de008c53f8025156e05fc3ab812b192e065c00a8ae31dce2c0a013c0270a86325a013c001004a2adc5778757004629fc0bf80151606019407d807a802b0ecc00a402582d201ea011c00101ed007607181748037038c0bd40178cba05b200ac16707a6163a009c0011525003e00080b31559002e000853f0015002637d84b913b9000600a807b014a009404481250002003c004809d02e23b9c2058017012204b409881030186019423e814b24ea1e74029400f8002041404d4009814a01ec05c819e80030054052807b011204940148001020a004400d8025002620dc06e8b351792008c099812f00b60d3c0bb800f0012007401687950d761d3401383cf0432058c38e9000805b01ec05280b902410056052802d004a04c409980b1002200bc08a8077002900be052807b005e0094052802d0262010c24e8015802a09aa017c0ed01b6055a016c00f016a022403d8091105a006c052802500e100560528025026600540f74029814a00940478078804f10ac4a0401380f60294012809701b204ca002c0691fa9000600080a5033d000601b8005005200040528e9a800300140138029014a397400080131cfa01ec06d802501d604c409981bd1ca6011c065802d010a02e2016c0a5004a39b4123804b02fa00b4082810317b100062ec80a5074e3a6c0008036802700dc0528e7d00f6037c06d80a51cba06f47298025026239b4088928b06863a640098103020a0684001817d17b1004e0528111004a006c00980b50852029a014c027003602940078037005e00c408880b500520f3c01d4031801e006c01a402f80f6003c07580370122009c0528025005e0e9c0188139036e108c0b792ed136e02e4084806e805f01ec0138037005e02440528039005a00ee7af81bd1e4900e601780a5022200a603d8091013a01ec06f801b014a0f440c08028805f01ec00780eb014a009409c81b70172041441b86f6804f01ec06d8027005e003c075811f00f6003c0498091020a20b459a84c90dee02e201ac0b5043100c604e8460805f02940128037029e0592013c07b01b6006c0138091012e049c09f81130059009e052802503de00e40994005814a0094040803b0266001401c81ee800b00d405280310076073478580251eae02040998005004e017403d8085027a3dbc1a8802e8077029404081f6807301ec06f84fb027a02940a14005803600140eb80a5006a3d7c04080a5004a04c40998933032100de0c6807a806b070c018c01b0009009e05280271d1a009400d8131026600140e181cd1ed624cc7974027814a009c81a807b001e024405a802d803602741e8402780f6009c007818d014a03ac06d81cf038a3cbc08f8f6a804f029483680270eca41d2013c0a5004a402c01390730e2a1c6483881a520dd009e052876b20d900560c281f6802702740a0400f814a028c00d80a500f6025c06d800f005a004c78281170029004e007807b0036029401280e9025e004c052807b095200b48308f37007603a40129017001e009c06d80970122006c0c68147024e073c82280311002218c76691e5211a054422a824d015900c603190bf2342460c84b8ff10a360df486f908a805b01ec2548025006a009c0168117004a00c401e8040806301ec007802d014a006c00984c7099e009438e80cd204900b603d8025001e036c04b801b014a04bc00ac34f01fd003e013807b09520094007802d01d2045c0c68031002a1c747624015814a0554079806d004a005401ac71d2011005603380a5004a1c7478a8015223a218c004817f00fa4aac85f8fed0576097a018c18d00ce0294012901720c23b4c01a81bd006e3cdc01c919310da20242b3818706a200c405c40399c7e390426a84cd09ae42240188187051a159c01f88012342425c243871501dd00c635c87e0805b003c013807b012206346f98031005a00e400d80a5004a405c7828ff1057a06f41098bdb1e6e3e4413a80a90db60f4201cc0250072010638e8efc805b01ec06d8027001e06346f98031109200b2018c0a5006200d401cc50f04262f9a01ac1c5208900c60e28efe805b02940078025009616b4847871d2059009e03d84a3014a009483b871d201d005638e8026801f00e47b8819d001e3dec01680311e220054731800f1ef600e47b8804f094e3da43b88f67006a02341c28863234212847b685e50eca121c7c4806910923d52018c04f00723dc400a8e630942003c7bd804101fa02342f2877103423d9c1aa80e4802b003c04081e100723dc40408015001e015c7bd88ff005b1dac7c3400f80723dc402780d501be039c04584ab011a398c08081d71ece00b47a98351009a46ac0d3800e805b035404680391ee2013c2558101005a3da406f80a500a246ac0188e23050e3cf4755910504961e2a018c0391ee2013c2558e63093e3db402e802d1ed200c41b4880680a3013c01c8f710956398c06d81a101aa02340eb8f670202127c7b6802d1ed238ac714832306aa16947c38801100e1d8c8d0886b1db64ab476c84b90cba15747e785692639013e01c81611ee100e603d80391ed2149c01680a2807b018c1224039809e00e4293807b02b6131c2348eab02be00dc78a871d0982219c3898f5b0fbe22547c28335007a))) (q (ReplayFast.packedGroup 5 0x400880190052023407a838b06fe0b9c02982f307e62444016401380020044005c045001500160008005156e007c071810b0025007e00980158ef200540088029011a089c2a18be8802700040088029011a089c5478001002200a4046801301ea007c01881f9004d00c600080151649004e0008005156e043c0008031002603c2018c001082e0044014808d05f600bc01640138022105c014808d006200bc17c822700263b9c003403180020044014808d005b089c55240058002105c0088029011a0eec2f2875702fe001417c80c1005e005401c8843107e20ec456885911e211044c8802d07e61cc401b8035006100e60008417000a0be401780150eae0044014808d02fe030407a825d07aa08f418a891f10aa216413b87c90a26264201bc001082e001417c802f002a1d5c0088029011a05fc06083bb01ea20f441f883b10fa216447887c3132203c4398801700621f5c7738ae8805f00040088029011a0eec06780f4800b00040088029011a05fc3ab8417077603d400280c1019e00540028011005202340bf87570bca105c1dd802f0882215442c883b111a1f2412e83790306264418a881104c100be0328001002a00140088029011a105c1dd83d507e60fdc12e80f1107a2104421883b10fa238c45687f511e201ec4c880170e6200c407c8527005e00d6370928d1dce2bb2018c001023a2c92017c00102fe179400880f50e3e1374017886310d2236c476873b0d2615340ca8704805f4ab476681dc800b10f400080110052023420b80f5000a186430d86210c4612ec19888a7115e223485b884511e225cc104825d13220c5400a823b0a2500560148014800b1c6438a8001002200a404682fb01e205fc3ab85e501ea00141bc883d108621f4456871d002e137c016c60f2245005e05f8032800b0044014808d044e05fc3ab85e5082e00bc12e883d108622b40c1802d000a005c32e8f910b660804057861d0f7d00be0008239002200a4046817f0eae179407a83df062a0c4c0178183114e223485b88b911e225cc4c887a311d21cec00ac559002900be0008313062a0f7c11c8011005202340bf875701ea098440688eb000a1edc32e88bb121622ac47c89731f9e1cec4c8402d8002004407a852b000900a60008178802b0044046822700020054008808d077610dc5528153023a03442178433031200042bc9105099246fc8999002802b000400a8027812a03c200ac001002202341dd843701ea0a1c17d86e9010e150c37b8145262e1d248e69021209a45cc8e8819b07950046032807b0252004400080d5002a10dc09590af01e20bec012841b044e2a340c78a87233a) (q (ReplayFast.packedGroup 4 0x1f5c440890b10c23b9c571400b800200140878a990a9e038c00880f7011a03d40038c970c821b945808ac30f060ffc43c8909121620d444087d70fd202fc2348eed0232478c57182730e62053419e851905fa2bbc249822c800f0004002804902462c0a002c001000a0044014808d0016003417d80f1000e02541138a96800f0004008800b001a0bec0788029011a001c04a82270311002e0058014801b00040058011005202341dd80f500620fe44b9802f121210543e480650002004407a801912221bec3d48751105e2ad2005c18f002200a4046800b044e10dc06480950049002e0008011005202340058ab70bca03d4006828705f61ba480e901901a21bda006c001002200a4046800b156e179400683bb1ff610dc0c9400d800203c40008005086e2aac0078007a1ae001a005c065005200442a7800d00161d742e6400b80021224005400d821600340328001000a0044014808d07762bec1fc8075121e217c7428ad31216220407a86410dca153c06b8af50fd211a409d84330036046402f805306b6041c113898d262e2a5a006c0010022042c0148013003200742a780d7011a0eec07a84eb0ebe04ec010842f00561bec13386d9132a046c262870b001a02ec00f80272086254c3b281da804f40ec8238ec70932135c817401f80ca) (ReplayFast.packedGroup 3 0x18001000a2c040038c970016008c00691210012000455b8011011a179432e800501ea02549458145262e01cc5618ae301d205cc0c58ec10ea21bec0cd400d8002004407a8005192e1904372887b12061f5c00b8782801300040028a9903fa0044011808d1602002c55b865d01ea001c64b86410eea12e4890883b018e22cc5818ee715c637940cb8aef0ea2169c004819a8017000400880f5000a001c64b86410dca2c0407b808d00162c0c0ae80a10ef6242c440807b0fae036c05f80330dee42440b887488017000400880f5000a001c64b86410dca2c040058033017e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37360 : (runProg 6 (evenMask 217) (s37360,get4 s37360 0) p37360).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1.H3 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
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
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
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
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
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
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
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
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1479 := (m.upC 28 0 [24, 60] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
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
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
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
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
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
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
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
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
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
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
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
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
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
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4057 := (m.poolC true [11, 19] [16] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4059 := (m.poolC true [11, 19] [32] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4323 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4557 := (m.poolC true [35, 38] [16] 0 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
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
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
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
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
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
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z6017 := (m.poolC false [3, 57] [12] 0 0 (by decide))
  have Z6113 := (m.poolC false [6, 17] [12] 0 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [60] 0 0 (by decide))
  have Z6131 := (m.poolC false [6, 33] [60] 0 0 (by decide))
  have Z6255 := (m.poolC false [10, 33] [60] 0 0 (by decide))
  have Z6289 := (m.poolC false [10, 63] [12] 0 0 (by decide))
  have Z6291 := (m.poolC false [10, 63] [60] 0 0 (by decide))
  have Z6369 := (m.poolC false [17, 39] [12] 0 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6473 := (m.poolC false [23, 53] [12] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [60] 0 0 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6609 := (m.poolC false [39, 53] [12] 0 0 (by decide))
  have Z6611 := (m.poolC false [39, 53] [60] 0 0 (by decide))
  have Z6625 := (m.poolC false [39, 63] [12] 0 0 (by decide))
  have Z6627 := (m.poolC false [39, 63] [60] 0 0 (by decide))
  have Z6679 := (m.poolC false [53, 57] [60] 0 0 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6685 := (m.poolC false [53, 63] [12] 0 0 (by decide))
  have Z6687 := (m.poolC false [53, 63] [60] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h52 h56 h60 h64 h78 h80 h84 h103 h120 h124 h127
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u116 := (R u52 Z2628 52)
  have u51 := (R u60 (R u56 (R u52 Z2633 52) 56) 60)
  have u50 := (R u60 (R u56 (R u52 Z2639 52) 56) 60)
  have u36 := (R u60 (R u56 (R u52 Z2645 52) 56) 60)
  have u20 := (R u60 (R u56 (R u52 Z2646 52) 56) 60)
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have u63 := (R u127 Z3211 127)
  have u77 := (R u109 (R u93 (R u78 Z654 78) 93) 109)
  have good : Claims4 f s37360 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3488,Z7640,(R u1 Z3 1)⟩,⟨(R u45 (R u29 Z638 29) 45),Z4364,(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u93 Z1527 93),Z5217,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨Z2283,(R Z5781 u36 36),Z2283,Z2283⟩⟩,⟨⟨Z141,Z3675,(R Z7802 u64 64),Z141⟩,⟨(R u93 Z1083 93),(R (R Z4741 u8 8) u36 36),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1763,(R (R (R Z5353 u20 20) u36 36) u84 84),Z1763,Z1763⟩,⟨Z2472,Z6834,Z2472,Z2472⟩⟩,⟨⟨Z331,Z3868,Z331,Z331⟩,⟨Z1230,(R (R Z4851 u8 8) u103 103),Z1230,Z1230⟩,⟨Z1973,Z5479,Z1973,Z1973⟩,⟨(R u56 Z2797 56),Z7147,(R u56 Z2797 56),(R u56 Z2797 56)⟩⟩,⟨⟨Z528,Z4095,Z528,Z528⟩,⟨Z1390,Z4974,Z1390,Z1390⟩,⟨Z2171,(R Z5608 u36 36),Z2171,Z2171⟩,⟨(R Z3182 u64 64),Z7390,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3534,Z7679,(R u65 Z30 65)⟩,⟨(R (R Z772 u77 77) u80 80),(R Z4515 u36 36),(R (R Z772 u77 77) u80 80),(R (R Z772 u77 77) u80 80)⟩,⟨(R u29 Z1567 29),Z5245,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u45 Z2309 45),Z6113,(R u45 Z2309 45),(R u45 Z2309 45)⟩⟩,⟨⟨(R Z190 u84 84),Z3713,Z7846,(R Z190 u84 84)⟩,⟨Z1131,(R Z4777 u8 8),Z1131,Z1131⟩,⟨Z1851,(R (R (R Z5377 u20 20) u36 36) u84 84),Z1851,Z1851⟩,⟨(R u113 Z2511 113),Z6875,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z389,(R (R (R Z3988 u8 8) u20 20) u84 84),Z389,Z389⟩,⟨Z1304,(R (R Z4881 u8 8) u103 103),Z1304,Z1304⟩,⟨Z2000,Z5515,Z2000,Z2000⟩,⟨Z2893,Z7233,Z2893,Z2893⟩⟩,⟨⟨Z550,Z4212,Z550,Z550⟩,⟨Z1410,Z5000,Z1410,Z1410⟩,⟨Z2197,Z5645,Z2197,Z2197⟩,⟨(R u127 (R Z3258 u125 125) 127),Z7507,(R u127 (R Z3258 u125 125) 127),(R u127 (R Z3258 u125 125) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3577,Z7709,(R u65 Z63 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R (R Z4560 u36 36) u103 103),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1628 u64 64),(R Z5272 u36 36),(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u45 Z2337 45),(R Z6627 u64 64),(R u45 Z2337 45),(R u45 Z2337 45)⟩⟩,⟨⟨Z257,Z3756,Z257,Z257⟩,⟨Z1158,(R Z4801 u8 8),Z1158,Z1158⟩,⟨(R u109 Z1906 109),Z5422,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R Z2574 u116 116),(R Z6958 u64 64),(R Z2574 u116 116),(R Z2574 u116 116)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4020 u8 8) u103 103),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1336,Z4935,Z1336,Z1336⟩,⟨(R (R Z2080 u103 103) u120 120),Z5540,(R (R Z2080 u103 103) u120 120),(R (R Z2080 u103 103) u120 120)⟩,⟨Z2990,Z7308,Z2990,Z2990⟩⟩,⟨⟨Z569,Z4247,Z569,Z569⟩,⟨Z1442,Z5023,Z1442,Z1442⟩,⟨Z2222,Z5693,Z2222,Z2222⟩,⟨Z3325,(R Z7530 u64 64),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3620,(R Z7747 u64 64),(R u1 Z100 1)⟩,⟨(R (R Z959 u20 20) u51 51),(R Z4643 u103 103),(R (R Z959 u20 20) u51 51),(R (R Z959 u20 20) u51 51)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5305,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u45 Z2397 45),Z6774,(R u45 Z2397 45),(R u45 Z2397 45)⟩⟩,⟨⟨(R u78 Z290 78),Z3827,(R u78 Z290 78),(R u78 Z290 78)⟩,⟨Z1191,(R Z4826 u8 8),Z1191,Z1191⟩,⟨Z1949,Z5449,Z1949,Z1949⟩,⟨Z2734,(R Z7067 u64 64),Z2734,Z2734⟩⟩,⟨⟨(R u78 Z491 78),Z4063,(R u78 Z491 78),(R u78 Z491 78)⟩,⟨Z1355,Z4955,Z1355,Z1355⟩,⟨Z2146,Z5567,Z2146,Z2146⟩,⟨(R Z3049 u124 124),Z7346,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨Z594,(R (R Z4295 u20 20) u84 84),Z594,Z594⟩,⟨(R u29 Z1479 29),(R (R Z5197 u20 20) u84 84),(R u29 Z1479 29),(R u29 Z1479 29)⟩,⟨(R u60 Z2248 60),(R Z5730 u103 103),(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨Z3376,Z7549,Z3376,Z3376⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3496,(R Z7651 u64 64),(R u1 Z18 1)⟩,⟨(R (R u78 (R Z719 u77 77) 78) u80 80),Z4415,(R (R u78 (R Z719 u77 77) 78) u80 80),(R (R u78 (R Z719 u77 77) 78) u80 80)⟩,⟨(R u93 Z1531 93),Z5226,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R Z2292 u124 124),Z5800,(R Z2292 u124 124),(R Z2292 u124 124)⟩⟩,⟨⟨(R (R Z165 u20 20) u36 36),Z3682,(R Z7811 u64 64),(R (R Z165 u20 20) u36 36)⟩,⟨Z1096,(R Z4745 u8 8),Z1096,Z1096⟩,⟨Z1799,(R (R Z5358 u20 20) u84 84),Z1799,Z1799⟩,⟨(R Z2483 u80 80),Z6841,(R Z2483 u80 80),(R Z2483 u80 80)⟩⟩,⟨⟨Z343,Z3876,Z343,Z343⟩,⟨(R (R Z1250 u84 84) u120 120),(R (R Z4859 u8 8) u36 36),(R (R Z1250 u84 84) u120 120),(R (R Z1250 u84 84) u120 120)⟩,⟨Z1978,Z5488,Z1978,Z1978⟩,⟨(R u127 Z2831 127),Z7174,(R u127 Z2831 127),(R u127 Z2831 127)⟩⟩,⟨⟨Z534,Z4102,Z534,Z534⟩,⟨Z1394,(R Z4981 u36 36),Z1394,Z1394⟩,⟨Z2176,(R Z5612 u36 36),Z2176,Z2176⟩,⟨Z3197,(R Z7397 u64 64),Z3197,Z3197⟩⟩⟩,⟨⟨⟨Z35,Z3542,Z7685,Z35⟩,⟨(R u16 Z784 16),(R Z4523 u103 103),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R u127 (R u93 Z1583 93) 127),Z5253,(R u127 (R u93 Z1583 93) 127),(R u127 (R u93 Z1583 93) 127)⟩,⟨(R u109 Z2314 109),(R Z6289 u64 64),(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨Z194,Z3719,Z194,Z194⟩,⟨Z1136,(R (R (R Z4785 u8 8) u20 20) u84 84),Z1136,Z1136⟩,⟨Z1859,(R (R Z5385 u20 20) u84 84),Z1859,Z1859⟩,⟨(R u113 Z2515 113),Z6918,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z398,(R Z3996 u8 8),Z398,Z398⟩,⟨Z1311,(R (R Z4921 u20 20) u84 84),Z1311,Z1311⟩,⟨Z2032,(R Z5522 u36 36),Z2032,Z2032⟩,⟨(R u113 Z2928 113),Z7243,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z556,Z4218,Z556,Z556⟩,⟨Z1414,Z5005,Z1414,Z1414⟩,⟨Z2204,Z5658,Z2204,Z2204⟩,⟨(R u127 (R Z3263 u125 125) 127),(R Z7511 u64 64),(R u127 (R Z3263 u125 125) 127),(R u127 (R Z3263 u125 125) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3586,Z7715,(R u65 Z67 65)⟩,⟨(R Z904 u20 20),(R Z4584 u36 36),(R Z904 u20 20),(R Z904 u20 20)⟩,⟨Z1645,Z5279,Z1645,Z1645⟩,⟨(R u109 (R u78 Z2359 78) 109),(R Z6685 u64 64),(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩⟩,⟨⟨(R (R Z273 u8 8) u14 14),Z3761,(R (R Z273 u8 8) u14 14),(R (R Z273 u8 8) u14 14)⟩,⟨Z1172,(R (R Z4805 u8 8) u103 103),Z1172,Z1172⟩,⟨Z1925,Z5429,Z1925,Z1925⟩,⟨(R u113 Z2615 113),Z6987,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4027 u8 8),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1343,(R (R Z4940 u20 20) u84 84),Z1343,Z1343⟩,⟨(R u45 Z2084 45),(R Z5545 u36 36),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R Z2995 u124 124),Z7312,(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨Z573,(R (R Z4258 u20 20) u84 84),Z573,Z573⟩,⟨(R (R Z1461 u84 84) u124 124),(R Z5031 u103 103),(R (R Z1461 u84 84) u124 124),(R (R Z1461 u84 84) u124 124)⟩,⟨Z2231,(R Z5710 u36 36),Z2231,Z2231⟩,⟨Z3333,Z7535,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3637,Z7761,(R u1 Z104 1)⟩,⟨(R Z984 u84 84),Z4668,(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1712,(R (R Z5321 u20 20) u84 84),Z1712,Z1712⟩,⟨(R u109 Z2412 109),Z6807,(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨Z300,Z3842,Z300,Z300⟩,⟨Z1196,(R (R Z4830 u8 8) u103 103),Z1196,Z1196⟩,⟨Z1954,Z5457,Z1954,Z1954⟩,⟨(R u56 Z2750 56),Z7085,(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨(R u78 Z498 78),Z4071,(R u78 Z498 78),(R u78 Z498 78)⟩,⟨Z1359,Z4959,Z1359,Z1359⟩,⟨Z2153,Z5587,Z2153,Z2153⟩,⟨(R u60 Z3062 60),(R Z7361 u64 64),(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨Z601,Z4318,Z601,Z601⟩,⟨(R u93 Z1486 93),(R (R Z5201 u20 20) u84 84),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2255,Z5738,Z2255,Z2255⟩,⟨Z3385,Z7559,Z3385,Z3385⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3503,Z7662,(R u65 Z22 65)⟩,⟨Z724,Z4435,Z724,Z724⟩,⟨(R u93 Z1535 93),Z5233,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u45 Z2298 45),(R Z5818 u103 103),(R u45 Z2298 45),(R u45 Z2298 45)⟩⟩,⟨⟨Z174,Z3688,Z7824,Z174⟩,⟨Z1111,(R Z4769 u8 8),Z1111,Z1111⟩,⟨(R Z1813 u103 103),(R (R Z5366 u20 20) u84 84),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R Z2487 u80 80),Z6851,(R Z2487 u80 80),(R Z2487 u80 80)⟩⟩,⟨⟨(R Z350 u103 103),Z3881,(R Z350 u103 103),(R Z350 u103 103)⟩,⟨Z1254,(R (R Z4863 u8 8) u36 36),Z1254,Z1254⟩,⟨Z1987,Z5497,Z1987,Z1987⟩,⟨(R u56 Z2844 56),(R Z7187 u64 64),(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩,⟨⟨Z541,Z4116,Z541,Z541⟩,⟨Z1401,Z4985,Z1401,Z1401⟩,⟨Z2182,Z5619,Z2182,Z2182⟩,⟨(R Z3208 u125 125),Z7493,(R Z3208 u125 125),(R Z3208 u125 125)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3563,Z7694,(R u1 Z39 1)⟩,⟨(R u16 (R (R Z799 u8 8) u14 14) 16),Z4535,(R u16 (R (R Z799 u8 8) u14 14) 16),(R u16 (R (R Z799 u8 8) u14 14) 16)⟩,⟨(R u93 Z1593 93),(R Z5260 u103 103),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u109 Z2322 109),Z6473,(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨(R u65 Z221 65),Z3729,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1143,(R (R (R Z4790 u8 8) u20 20) u84 84),Z1143,Z1143⟩,⟨(R Z1868 u116 116),(R (R Z5397 u20 20) u84 84),(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨(R u113 Z2519 113),Z6949,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R Z404 u80 80),(R Z4005 u8 8),(R Z404 u80 80),(R Z404 u80 80)⟩,⟨Z1323,Z4925,Z1323,Z1323⟩,⟨(R (R Z2052 u8 8) u36 36),Z5527,(R (R Z2052 u8 8) u36 36),(R (R Z2052 u8 8) u36 36)⟩,⟨Z2946,Z7260,Z2946,Z2946⟩⟩,⟨⟨Z560,(R Z4224 u103 103),Z560,Z560⟩,⟨(R u60 Z1420 60),(R Z5012 u36 36),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨Z2211,(R Z5670 u36 36),Z2211,Z2211⟩,⟨Z3306,Z7515,Z3306,Z3306⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3596,(R Z7726 u64 64),(R u65 Z71 65)⟩,⟨Z927,Z4599,Z927,Z927⟩,⟨(R Z1655 u80 80),(R Z5286 u103 103),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u109 (R u78 Z2364 78) 109),Z6753,(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩⟩,⟨⟨(R u78 Z281 78),Z3765,(R u78 Z281 78),(R u78 Z281 78)⟩,⟨Z1179,(R Z4813 u8 8),Z1179,Z1179⟩,⟨Z1937,(R Z5435 u103 103),Z1937,Z1937⟩,⟨Z2705,Z7009,Z2705,Z2705⟩⟩,⟨⟨Z475,(R Z4044 u8 8),Z475,Z475⟩,⟨Z1347,(R (R (R Z4944 u20 20) u84 84) u103 103),Z1347,Z1347⟩,⟨(R u109 Z2115 109),Z5552,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2999,Z7318,Z2999,Z2999⟩⟩,⟨⟨(R u16 Z578 16),(R (R Z4272 u20 20) u84 84),(R u16 Z578 16),(R u16 Z578 16)⟩,⟨(R (R Z1465 u84 84) u124 124),Z5040,(R (R Z1465 u84 84) u124 124),(R (R Z1465 u84 84) u124 124)⟩,⟨Z2238,(R Z5717 u103 103),Z2238,Z2238⟩,⟨Z3351,Z7539,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3644,Z7772,(R u65 Z118 65)⟩,⟨Z1042,Z4703,Z1042,Z1042⟩,⟨Z1751,(R (R Z5335 u20 20) u84 84),Z1751,Z1751⟩,⟨Z2435,Z6824,Z2435,Z2435⟩⟩,⟨⟨Z318,Z3858,Z318,Z318⟩,⟨Z1200,(R (R Z4839 u8 8) u36 36),Z1200,Z1200⟩,⟨Z1961,(R Z5464 u36 36),Z1961,Z1961⟩,⟨(R Z2781 u120 120),Z7091,(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨(R u78 Z503 78),Z4079,(R u78 Z503 78),(R u78 Z503 78)⟩,⟨Z1370,Z4966,Z1370,Z1370⟩,⟨Z2157,Z5596,Z2157,Z2157⟩,⟨(R u60 (R u52 Z3072 52) 60),(R Z7376 u64 64),(R u60 (R u52 Z3072 52) 60),(R u60 (R u52 Z3072 52) 60)⟩⟩,⟨⟨Z611,Z4328,Z611,Z611⟩,⟨(R (R u93 (R Z1499 u77 77) 93) u125 125),Z5208,(R (R u93 (R Z1499 u77 77) 93) u125 125),(R (R u93 (R Z1499 u77 77) 93) u125 125)⟩,⟨Z2269,(R Z5756 u36 36),Z2269,Z2269⟩,⟨Z3422,(R Z7611 u64 64),Z3422,Z3422⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3528,Z7668,(R u65 Z26 65)⟩,⟨Z750,Z4463,Z750,Z750⟩,⟨(R u29 Z1555 29),(R Z5239 u103 103),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 Z2303 45),Z5838,(R u45 Z2303 45),(R u45 Z2303 45)⟩⟩,⟨⟨Z182,Z3707,(R Z7831 u64 64),Z182⟩,⟨Z1119,(R Z4773 u8 8),Z1119,Z1119⟩,⟨Z1845,(R (R (R Z5373 u20 20) u36 36) u84 84),Z1845,Z1845⟩,⟨(R u113 Z2507 113),Z6860,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z382,(R Z3982 u8 8),Z382,Z382⟩,⟨(R u93 Z1286 93),(R Z4871 u8 8),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1995,(R Z5511 u36 36),Z1995,Z1995⟩,⟨(R u56 (R u52 Z2853 52) 56),Z7205,(R u56 (R u52 Z2853 52) 56),(R u56 (R u52 Z2853 52) 56)⟩⟩,⟨⟨Z545,Z4196,Z545,Z545⟩,⟨Z1406,Z4993,Z1406,Z1406⟩,⟨Z2186,(R Z5627 u103 103),Z2186,Z2186⟩,⟨(R u127 Z3244 127),Z7502,(R u127 Z3244 127),(R u127 Z3244 127)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3570,Z7703,(R u1 Z43 1)⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z4556 u36 36),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u16 Z1612 16),Z5266,(R u16 Z1612 16),(R u16 Z1612 16)⟩,⟨(R u45 Z2331 45),(R Z6567 u64 64),(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨(R u65 Z233 65),Z3738,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1147,(R (R (R Z4794 u8 8) u20 20) u84 84),Z1147,Z1147⟩,⟨(R u45 Z1873 45),(R (R Z5406 u20 20) u84 84),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u113 Z2555 113),Z6954,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4011 u8 8) u36 36),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1330,(R Z4929 u103 103),Z1330,Z1330⟩,⟨Z2074,(R Z5534 u103 103),Z2074,Z2074⟩,⟨Z2965,Z7273,Z2965,Z2965⟩⟩,⟨⟨Z564,Z4232,Z564,Z564⟩,⟨(R u60 Z1429 60),(R Z5016 u36 36),(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨Z2217,Z5675,Z2217,Z2217⟩,⟨Z3319,Z7523,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3616,(R Z7740 u64 64),(R u1 Z90 1)⟩,⟨(R Z933 u84 84),(R Z4623 u103 103),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5293,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u45 Z2384 45),(R Z6763 u64 64),(R u45 Z2384 45),(R u45 Z2384 45)⟩⟩,⟨⟨Z286,Z3806,Z286,Z286⟩,⟨Z1184,(R (R Z4818 u8 8) u103 103),Z1184,Z1184⟩,⟨Z1945,Z5441,Z1945,Z1945⟩,⟨(R u113 Z2719 113),Z7029,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z483,(R (R Z4057 u20 20) u84 84),Z483,Z483⟩,⟨Z1351,(R (R Z4950 u20 20) u84 84),Z1351,Z1351⟩,⟨Z2136,(R Z5559 u103 103),Z2136,Z2136⟩,⟨(R u127 Z3037 127),Z7338,(R u127 Z3037 127),(R u127 Z3037 127)⟩⟩,⟨⟨(R u16 Z583 16),(R (R Z4280 u20 20) u84 84),(R u16 Z583 16),(R u16 Z583 16)⟩,⟨(R u29 Z1472 29),(R (R Z5193 u20 20) u84 84),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨Z2242,Z5723,Z2242,Z2242⟩,⟨Z3357,Z7544,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3651,Z7789,(R u65 Z128 65)⟩,⟨(R u93 Z1070 93),(R Z4737 u8 8),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1759,(R (R Z5345 u20 20) u84 84),Z1759,Z1759⟩,⟨(R Z2456 u64 64),Z6829,(R Z2456 u64 64),(R Z2456 u64 64)⟩⟩,⟨⟨(R Z323 u8 8),Z3862,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R u56 Z1210 56),(R Z4844 u8 8),(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨Z1968,(R Z5471 u36 36),Z1968,Z1968⟩,⟨(R Z2786 u120 120),Z7111,(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨Z512,Z4087,Z512,Z512⟩,⟨Z1384,Z4970,Z1384,Z1384⟩,⟨Z2161,Z5601,Z2161,Z2161⟩,⟨Z3158,Z7381,Z3158,Z3158⟩⟩,⟨⟨(R Z616 u80 80),Z4347,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u29 Z1504 29),Z5213,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨Z2275,(R Z5768 u36 36),Z2275,Z2275⟩,⟨Z3463,Z7635,Z3463,Z3463⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3489,(R Z7642 u64 64),(R u1 Z4 1)⟩,⟨(R u78 Z714 78),Z4379,(R u78 Z714 78),(R u78 Z714 78)⟩,⟨(R u93 Z1528 93),Z5220,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨Z2286,(R Z5794 u103 103),Z2286,Z2286⟩⟩,⟨⟨(R (R Z162 u8 8) u20 20),Z3677,Z7808,(R (R Z162 u8 8) u20 20)⟩,⟨(R u93 Z1088 93),(R Z4742 u8 8),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1765,(R (R Z5354 u20 20) u84 84),Z1765,Z1765⟩,⟨Z2473,Z6837,Z2473,Z2473⟩⟩,⟨⟨Z332,Z3873,Z332,Z332⟩,⟨Z1235,(R Z4852 u8 8),Z1235,Z1235⟩,⟨Z1974,(R Z5482 u103 103),Z1974,Z1974⟩,⟨Z2803,Z7148,Z2803,Z2803⟩⟩,⟨⟨Z530,Z4096,Z530,Z530⟩,⟨Z1391,Z4977,Z1391,Z1391⟩,⟨Z2172,(R (R Z5609 u36 36) u103 103),Z2172,Z2172⟩,⟨Z3183,(R Z7391 u64 64),Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3536,Z7680,(R u65 Z31 65)⟩,⟨(R (R Z773 u77 77) u80 80),Z4517,(R (R Z773 u77 77) u80 80),(R (R Z773 u77 77) u80 80)⟩,⟨(R u93 Z1580 93),(R Z5248 u36 36),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u45 Z2310 45),Z6115,(R u45 Z2310 45),(R u45 Z2310 45)⟩⟩,⟨⟨(R Z191 u84 84),Z3715,(R Z7847 u64 64),(R Z191 u84 84)⟩,⟨Z1132,(R Z4779 u8 8),Z1132,Z1132⟩,⟨Z1853,(R (R (R Z5380 u20 20) u36 36) u84 84),Z1853,Z1853⟩,⟨(R u113 Z2512 113),Z6876,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z391,(R Z3991 u8 8),Z391,Z391⟩,⟨Z1307,(R Z4884 u8 8),Z1307,Z1307⟩,⟨Z2001,Z5516,Z2001,Z2001⟩,⟨Z2916,(R Z7237 u64 64),Z2916,Z2916⟩⟩,⟨⟨Z551,(R Z4214 u36 36),Z551,Z551⟩,⟨Z1411,(R Z5002 u36 36),Z1411,Z1411⟩,⟨Z2198,(R Z5653 u36 36),Z2198,Z2198⟩,⟨(R u127 (R Z3259 u125 125) 127),Z7508,(R u127 (R Z3259 u125 125) 127),(R u127 (R Z3259 u125 125) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3578,Z7710,(R u65 Z64 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R Z4563 u36 36),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1639,(R Z5275 u36 36),Z1639,Z1639⟩,⟨(R u109 Z2356 109),Z6679,(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨(R (R Z268 u8 8) u14 14),Z3758,(R (R Z268 u8 8) u14 14),(R (R Z268 u8 8) u14 14)⟩,⟨Z1160,(R Z4802 u8 8),Z1160,Z1160⟩,⟨(R u109 Z1917 109),Z5424,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u113 Z2612 113),Z6971,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4023 u8 8),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1337,(R (R Z4937 u20 20) u84 84),Z1337,Z1337⟩,⟨(R (R Z2081 u103 103) u120 120),(R Z5542 u36 36),(R (R Z2081 u103 103) u120 120),(R (R Z2081 u103 103) u120 120)⟩,⟨Z2991,Z7309,Z2991,Z2991⟩⟩,⟨⟨(R u16 Z570 16),Z4248,(R u16 Z570 16),(R u16 Z570 16)⟩,⟨Z1445,Z5027,Z1445,Z1445⟩,⟨Z2223,Z5700,Z2223,Z2223⟩,⟨Z3326,Z7531,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3632,Z7749,(R u1 Z101 1)⟩,⟨(R (R Z960 u20 20) u51 51),Z4651,(R (R Z960 u20 20) u51 51),(R (R Z960 u20 20) u51 51)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R (R Z5317 u20 20) u36 36) u84 84),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R Z2407 u63 63),(R Z6778 u64 64),(R Z2407 u63 63),(R Z2407 u63 63)⟩⟩,⟨⟨(R u78 Z291 78),Z3829,(R u78 Z291 78),(R u78 Z291 78)⟩,⟨Z1192,(R Z4827 u8 8),Z1192,Z1192⟩,⟨Z1950,(R Z5454 u36 36),Z1950,Z1950⟩,⟨(R u56 Z2737 56),Z7082,(R u56 Z2737 56),(R u56 Z2737 56)⟩⟩,⟨⟨(R u78 Z492 78),Z4064,(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1356,(R Z4956 u36 36),Z1356,Z1356⟩,⟨Z2150,Z5570,Z2150,Z2150⟩,⟨(R u60 (R u52 Z3054 52) 60),Z7350,(R u60 (R u52 Z3054 52) 60),(R u60 (R u52 Z3054 52) 60)⟩⟩,⟨⟨Z595,(R (R Z4296 u20 20) u84 84),Z595,Z595⟩,⟨(R u29 Z1483 29),(R (R (R Z5198 u20 20) u36 36) u84 84),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨Z2249,Z5732,Z2249,Z2249⟩,⟨Z3380,Z7550,Z3380,Z3380⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3498,Z7652,(R u65 Z19 65)⟩,⟨(R (R u78 (R Z720 u77 77) 78) u80 80),Z4427,(R (R u78 (R Z720 u77 77) 78) u80 80),(R (R u78 (R Z720 u77 77) 78) u80 80)⟩,⟨(R u93 (R u78 Z1532 78) 93),(R Z5227 u103 103),(R u93 (R u78 Z1532 78) 93),(R u93 (R u78 Z1532 78) 93)⟩,⟨(R Z2293 u124 124),Z5805,(R Z2293 u124 124),(R Z2293 u124 124)⟩⟩,⟨⟨(R (R (R Z166 u8 8) u20 20) u36 36),Z3683,(R Z7814 u64 64),(R (R (R Z166 u8 8) u20 20) u36 36)⟩,⟨Z1101,(R Z4746 u8 8),Z1101,Z1101⟩,⟨Z1800,(R (R Z5361 u20 20) u84 84),Z1800,Z1800⟩,⟨(R Z2484 u80 80),Z6843,(R Z2484 u80 80),(R Z2484 u80 80)⟩⟩,⟨⟨Z347,Z3877,Z347,Z347⟩,⟨(R Z1251 u120 120),(R (R (R Z4860 u8 8) u36 36) u103 103),(R Z1251 u120 120),(R Z1251 u120 120)⟩,⟨Z1982,Z5489,Z1982,Z1982⟩,⟨(R (R Z2836 u103 103) u120 120),Z7180,(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨Z536,Z4103,Z536,Z536⟩,⟨Z1395,Z4982,Z1395,Z1395⟩,⟨Z2177,(R Z5615 u36 36),Z2177,Z2177⟩,⟨(R Z3205 u125 125),Z7489,(R Z3205 u125 125),(R Z3205 u125 125)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3543,(R Z7686 u64 64),(R u1 Z36 1)⟩,⟨(R u16 Z787 16),Z4527,(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R u93 Z1590 93),Z5256,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u109 Z2315 109),(R Z6291 u64 64),(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨(R u1 Z195 1),Z3721,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1137,(R (R (R Z4787 u8 8) u20 20) u84 84),Z1137,Z1137⟩,⟨Z1862,(R (R Z5388 u20 20) u84 84),Z1862,Z1862⟩,⟨(R u113 Z2516 113),(R Z6931 u64 64),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R Z400 u80 80),(R Z3999 u8 8),(R Z400 u80 80),(R Z400 u80 80)⟩,⟨Z1316,Z4922,Z1316,Z1316⟩,⟨(R u56 Z2033 56),Z5523,(R u56 Z2033 56),(R u56 Z2033 56)⟩,⟨(R u113 Z2933 113),(R Z7247 u64 64),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z557,Z4219,Z557,Z557⟩,⟨Z1416,Z5006,Z1416,Z1416⟩,⟨Z2207,Z5661,Z2207,Z2207⟩,⟨(R u127 Z3293 127),Z7512,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3589,Z7716,(R u65 Z68 65)⟩,⟨(R (R Z906 u20 20) u50 50),(R Z4591 u103 103),(R (R Z906 u20 20) u50 50),(R (R Z906 u20 20) u50 50)⟩,⟨Z1647,Z5280,Z1647,Z1647⟩,⟨(R u109 Z2361 109),(R Z6687 u64 64),(R u109 Z2361 109),(R u109 Z2361 109)⟩⟩,⟨⟨(R u78 Z275 78),Z3762,(R u78 Z275 78),(R u78 Z275 78)⟩,⟨Z1175,(R Z4806 u8 8),Z1175,Z1175⟩,⟨Z1930,Z5432,Z1930,Z1930⟩,⟨(R u113 Z2616 113),Z6989,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R Z455 u77 77),(R Z4030 u8 8),(R Z455 u77 77),(R Z455 u77 77)⟩,⟨Z1344,(R (R Z4941 u20 20) u84 84),Z1344,Z1344⟩,⟨(R u45 Z2089 45),(R Z5546 u36 36),(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨(R Z2996 u124 124),Z7313,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨Z574,(R (R Z4262 u20 20) u84 84),Z574,Z574⟩,⟨(R Z1462 u124 124),(R Z5034 u103 103),(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨Z2235,(R Z5711 u36 36),Z2235,Z2235⟩,⟨Z3335,Z7536,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3639,(R Z7762 u64 64),(R u65 Z115 65)⟩,⟨(R Z985 u84 84),Z4675,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R (R Z1735 u36 36) u50 50),(R (R Z5322 u20 20) u84 84),(R (R Z1735 u36 36) u50 50),(R (R Z1735 u36 36) u50 50)⟩,⟨(R u127 (R u109 Z2420 109) 127),Z6818,(R u127 (R u109 Z2420 109) 127),(R u127 (R u109 Z2420 109) 127)⟩⟩,⟨⟨Z314,Z3843,Z314,Z314⟩,⟨Z1197,(R Z4831 u8 8),Z1197,Z1197⟩,⟨Z1956,Z5458,Z1956,Z1956⟩,⟨Z2754,Z7086,Z2754,Z2754⟩⟩,⟨⟨Z500,Z4075,Z500,Z500⟩,⟨Z1360,Z4960,Z1360,Z1360⟩,⟨Z2154,(R Z5588 u36 36),Z2154,Z2154⟩,⟨(R u60 (R u52 Z3066 52) 60),Z7362,(R u60 (R u52 Z3066 52) 60),(R u60 (R u52 Z3066 52) 60)⟩⟩,⟨⟨Z605,Z4319,Z605,Z605⟩,⟨(R u93 Z1489 93),(R (R Z5202 u20 20) u84 84),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u60 Z2258 60),Z5741,(R u60 Z2258 60),(R u60 Z2258 60)⟩,⟨Z3413,Z7562,Z3413,Z3413⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3505,Z7663,(R u65 Z23 65)⟩,⟨(R u16 Z729 16),Z4443,(R u16 Z729 16),(R u16 Z729 16)⟩,⟨(R u93 (R u78 Z1536 78) 93),Z5236,(R u93 (R u78 Z1536 78) 93),(R u93 (R u78 Z1536 78) 93)⟩,⟨(R u45 Z2299 45),(R Z5821 u103 103),(R u45 Z2299 45),(R u45 Z2299 45)⟩⟩,⟨⟨Z176,Z3689,Z7825,Z176⟩,⟨Z1112,(R Z4770 u8 8),Z1112,Z1112⟩,⟨(R Z1814 u103 103),(R (R Z5367 u20 20) u84 84),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u49 Z2499 49),Z6856,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨(R Z351 u103 103),(R Z3974 u8 8),(R Z351 u103 103),(R Z351 u103 103)⟩,⟨(R u29 Z1255 29),(R (R Z4866 u8 8) u36 36),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1989,Z5501,Z1989,Z1989⟩,⟨(R u56 (R u52 Z2846 52) 56),Z7202,(R u56 (R u52 Z2846 52) 56),(R u56 (R u52 Z2846 52) 56)⟩⟩,⟨⟨Z542,(R (R Z4190 u20 20) u84 84),Z542,Z542⟩,⟨Z1402,Z4986,Z1402,Z1402⟩,⟨Z2183,Z5623,Z2183,Z2183⟩,⟨(R Z3209 u125 125),Z7494,(R Z3209 u125 125),(R Z3209 u125 125)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3564,(R Z7696 u64 64),(R u1 Z40 1)⟩,⟨(R u16 (R Z802 u8 8) 16),Z4547,(R u16 (R Z802 u8 8) 16),(R u16 (R Z802 u8 8) 16)⟩,⟨(R u127 (R u93 Z1594 93) 127),Z5261,(R u127 (R u93 Z1594 93) 127),(R u127 (R u93 Z1594 93) 127)⟩,⟨(R (R u109 (R Z2328 u77 77) 109) u125 125),Z6535,(R (R u109 (R Z2328 u77 77) 109) u125 125),(R (R u109 (R Z2328 u77 77) 109) u125 125)⟩⟩,⟨⟨(R u65 Z226 65),Z3733,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1144,(R (R (R (R Z4791 u8 8) u20 20) u84 84) u103 103),Z1144,Z1144⟩,⟨(R Z1869 u116 116),(R (R Z5398 u20 20) u84 84),(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨(R u113 Z2521 113),Z6950,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R Z405 u80 80),(R Z4006 u8 8),(R Z405 u80 80),(R Z405 u80 80)⟩,⟨Z1327,Z4926,Z1327,Z1327⟩,⟨Z2067,Z5530,Z2067,Z2067⟩,⟨(R u60 Z2958 60),Z7265,(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨Z561,Z4227,Z561,Z561⟩,⟨(R u60 Z1423 60),(R (R Z5013 u36 36) u103 103),(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨Z2212,(R Z5672 u103 103),Z2212,Z2212⟩,⟨(R (R Z3316 u120 120) u124 124),Z7517,(R (R Z3316 u120 120) u124 124),(R (R Z3316 u120 120) u124 124)⟩⟩⟩,⟨⟨⟨Z87,Z3613,Z7730,Z87⟩,⟨(R Z930 u84 84),Z4603,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R Z1656 u80 80),(R Z5287 u103 103),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u109 (R u78 Z2365 78) 109),Z6756,(R u109 (R u78 Z2365 78) 109),(R u109 (R u78 Z2365 78) 109)⟩⟩,⟨⟨(R u78 Z282 78),Z3767,(R u78 Z282 78),(R u78 Z282 78)⟩,⟨Z1180,(R Z4814 u8 8),Z1180,Z1180⟩,⟨Z1940,Z5436,Z1940,Z1940⟩,⟨(R u113 Z2708 113),(R Z7015 u64 64),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z479,Z4054,Z479,Z479⟩,⟨Z1348,(R (R Z4945 u20 20) u84 84),Z1348,Z1348⟩,⟨(R u109 Z2116 109),Z5553,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u60 Z3002 60),(R Z7319 u64 64),(R u60 Z3002 60),(R u60 Z3002 60)⟩⟩,⟨⟨Z579,(R (R (R Z4274 u20 20) u36 36) u84 84),Z579,Z579⟩,⟨(R u29 Z1468 29),Z5042,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2239,Z5718,Z2239,Z2239⟩,⟨Z3352,Z7541,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3645,Z7773,(R u65 Z125 65)⟩,⟨(R u29 Z1044 29),(R Z4734 u8 8),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1753,(R (R Z5338 u20 20) u84 84),Z1753,Z1753⟩,⟨(R u16 Z2442 16),Z6825,(R u16 Z2442 16),(R u16 Z2442 16)⟩⟩,⟨⟨Z320,Z3859,Z320,Z320⟩,⟨Z1201,(R Z4840 u8 8),Z1201,Z1201⟩,⟨Z1963,(R (R Z5465 u36 36) u103 103),Z1963,Z1963⟩,⟨(R Z2782 u120 120),Z7092,(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨(R u78 Z504 78),Z4080,(R u78 Z504 78),(R u78 Z504 78)⟩,⟨Z1374,Z4967,Z1374,Z1374⟩,⟨Z2158,(R Z5598 u36 36),Z2158,Z2158⟩,⟨(R (R u60 Z3075 60) u64 64),Z7378,(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨(R Z612 u80 80),(R Z4331 u36 36),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1500,Z5209,Z1500,Z1500⟩,⟨Z2270,(R (R Z5762 u36 36) u103 103),Z2270,Z2270⟩,⟨Z3427,Z7615,Z3427,Z3427⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3530,Z7670,(R u65 Z27 65)⟩,⟨Z767,Z4479,Z767,Z767⟩,⟨(R u29 Z1556 29),Z5240,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u45 Z2306 45),Z5841,(R u45 Z2306 45),(R u45 Z2306 45)⟩⟩,⟨⟨Z185,Z3708,Z7843,Z185⟩,⟨Z1122,(R (R Z4774 u8 8) u36 36),Z1122,Z1122⟩,⟨Z1846,(R (R (R (R Z5374 u20 20) u36 36) u84 84) u103 103),Z1846,Z1846⟩,⟨(R u113 Z2508 113),(R Z6862 u64 64),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z383,(R Z3983 u8 8),Z383,Z383⟩,⟨(R u93 Z1287 93),(R Z4874 u8 8),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z1996,Z5512,Z1996,Z1996⟩,⟨(R u56 Z2856 56),Z7206,(R u56 Z2856 56),(R u56 Z2856 56)⟩⟩,⟨⟨Z546,Z4202,Z546,Z546⟩,⟨Z1407,(R Z4994 u103 103),Z1407,Z1407⟩,⟨Z2187,(R Z5630 u103 103),Z2187,Z2187⟩,⟨(R u127 Z3245 127),Z7503,(R u127 Z3245 127),(R u127 Z3245 127)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3572,Z7705,(R u1 Z44 1)⟩,⟨(R u49 (R u1 Z849 1) 49),(R (R Z4557 u36 36) u103 103),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u16 Z1618 16),(R Z5268 u36 36),(R u16 Z1618 16),(R u16 Z1618 16)⟩,⟨(R u45 Z2332 45),Z6609,(R u45 Z2332 45),(R u45 Z2332 45)⟩⟩,⟨⟨(R u65 Z239 65),Z3739,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1148,(R (R (R Z4797 u8 8) u20 20) u84 84),Z1148,Z1148⟩,⟨(R u45 Z1879 45),(R (R Z5410 u20 20) u84 84),(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R u113 Z2556 113),Z6955,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4015 u8 8),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1332,Z4930,Z1332,Z1332⟩,⟨(R (R Z2077 u103 103) u120 120),Z5535,(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,⟨(R Z2971 u50 50),Z7275,(R Z2971 u50 50),(R Z2971 u50 50)⟩⟩,⟨⟨Z565,Z4234,Z565,Z565⟩,⟨(R u60 Z1432 60),(R Z5019 u36 36),(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨Z2218,Z5678,Z2218,Z2218⟩,⟨Z3320,Z7524,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3617,Z7741,(R u1 Z91 1)⟩,⟨Z934,(R Z4627 u103 103),Z934,Z934⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5296,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u45 Z2386 45),Z6768,(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨(R u78 Z287 78),Z3818,(R u78 Z287 78),(R u78 Z287 78)⟩,⟨Z1186,(R Z4819 u8 8),Z1186,Z1186⟩,⟨Z1946,(R Z5444 u36 36),Z1946,Z1946⟩,⟨(R u113 Z2720 113),Z7039,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u78 Z486 78),(R (R Z4058 u20 20) u84 84),(R u78 Z486 78),(R u78 Z486 78)⟩,⟨Z1352,Z4952,Z1352,Z1352⟩,⟨Z2138,(R Z5560 u103 103),Z2138,Z2138⟩,⟨(R u127 Z3038 127),(R Z7342 u64 64),(R u127 Z3038 127),(R u127 Z3038 127)⟩⟩,⟨⟨(R u16 Z584 16),(R (R (R Z4282 u20 20) u84 84) u103 103),(R u16 Z584 16),(R u16 Z584 16)⟩,⟨(R u29 Z1473 29),(R (R Z5194 u20 20) u84 84),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2243,(R Z5725 u103 103),Z2243,Z2243⟩,⟨Z3359,(R Z7545 u64 64),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3671,Z7798,(R u65 Z129 65)⟩,⟨(R u93 Z1076 93),(R Z4738 u8 8),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1760,(R (R Z5347 u20 20) u84 84),Z1760,Z1760⟩,⟨Z2466,Z6830,Z2466,Z2466⟩⟩,⟨⟨(R Z325 u8 8),Z3863,(R Z325 u8 8),(R Z325 u8 8)⟩,⟨(R u56 Z1216 56),(R Z4847 u8 8),(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨Z1969,Z5474,Z1969,Z1969⟩,⟨Z2787,Z7115,Z2787,Z2787⟩⟩,⟨⟨Z518,Z4088,Z518,Z518⟩,⟨Z1385,(R Z4971 u103 103),Z1385,Z1385⟩,⟨Z2162,Z5602,Z2162,Z2162⟩,⟨(R Z3179 u64 64),(R Z7382 u64 64),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R Z617 u80 80),Z4351,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u29 Z1505 29),(R Z5214 u103 103),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨Z2277,(R Z5769 u36 36),Z2277,Z2277⟩,⟨Z3464,Z7636,Z3464,Z3464⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3491,Z7645,(R u1 Z5 1)⟩,⟨(R u78 Z715 78),Z4395,(R u78 Z715 78),(R u78 Z715 78)⟩,⟨(R u93 (R u78 Z1529 78) 93),Z5222,(R u93 (R u78 Z1529 78) 93),(R u93 (R u78 Z1529 78) 93)⟩,⟨(R Z2289 u124 124),Z5796,(R Z2289 u124 124),(R Z2289 u124 124)⟩⟩,⟨⟨(R (R Z163 u8 8) u36 36),Z3679,Z7809,(R (R Z163 u8 8) u36 36)⟩,⟨Z1091,(R (R Z4743 u8 8) u103 103),Z1091,Z1091⟩,⟨(R (R Z1788 u36 36) u51 51),(R (R (R Z5355 u20 20) u84 84) u103 103),(R (R Z1788 u36 36) u51 51),(R (R Z1788 u36 36) u51 51)⟩,⟨Z2478,(R Z6838 u64 64),Z2478,Z2478⟩⟩,⟨⟨Z334,Z3874,Z334,Z334⟩,⟨Z1241,(R Z4854 u8 8),Z1241,Z1241⟩,⟨Z1975,(R Z5483 u103 103),Z1975,Z1975⟩,⟨(R (R Z2813 u51 51) u63 63),(R Z7151 u64 64),(R (R Z2813 u51 51) u63 63),(R (R Z2813 u51 51) u63 63)⟩⟩,⟨⟨Z531,Z4099,Z531,Z531⟩,⟨Z1392,Z4979,Z1392,Z1392⟩,⟨Z2174,(R Z5610 u36 36),Z2174,Z2174⟩,⟨Z3195,(R Z7394 u64 64),Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3538,(R Z7681 u64 64),(R u65 Z32 65)⟩,⟨(R (R Z774 u77 77) u80 80),Z4519,(R (R Z774 u77 77) u80 80),(R (R Z774 u77 77) u80 80)⟩,⟨(R u93 Z1581 93),Z5249,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u45 Z2312 45),Z6131,(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨(R Z192 u84 84),Z3716,(R Z7848 u64 64),(R Z192 u84 84)⟩,⟨Z1133,(R Z4782 u8 8),Z1133,Z1133⟩,⟨Z1855,(R (R Z5383 u20 20) u84 84),Z1855,Z1855⟩,⟨(R u113 Z2513 113),Z6887,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z392,(R Z3992 u8 8),Z392,Z392⟩,⟨Z1309,(R Z4887 u8 8),Z1309,Z1309⟩,⟨Z2003,Z5519,Z2003,Z2003⟩,⟨(R u113 Z2921 113),Z7240,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z554,(R Z4215 u36 36),Z554,Z554⟩,⟨Z1412,Z5003,Z1412,Z1412⟩,⟨Z2199,Z5654,Z2199,Z2199⟩,⟨(R u127 (R Z3260 u125 125) 127),Z7509,(R u127 (R Z3260 u125 125) 127),(R u127 (R Z3260 u125 125) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3579,(R Z7711 u64 64),(R u65 Z65 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z4564 u36 36),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1641,(R Z5277 u103 103),Z1641,Z1641⟩,⟨(R u109 Z2357 109),Z6681,(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨(R (R Z269 u8 8) u14 14),Z3759,(R (R Z269 u8 8) u14 14),(R (R Z269 u8 8) u14 14)⟩,⟨Z1165,(R (R Z4803 u8 8) u36 36),Z1165,Z1165⟩,⟨(R Z1920 u103 103),Z5425,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u113 Z2613 113),(R Z6981 u64 64),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4024 u8 8),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1341,(R (R Z4938 u20 20) u84 84),Z1341,Z1341⟩,⟨(R Z2082 u120 120),(R (R Z5543 u36 36) u103 103),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R Z2993 u124 124),Z7310,(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨(R u16 Z571 16),(R (R Z4254 u20 20) u84 84),(R u16 Z571 16),(R u16 Z571 16)⟩,⟨Z1451,(R Z5029 u103 103),Z1451,Z1451⟩,⟨Z2224,(R Z5708 u36 36),Z2224,Z2224⟩,⟨Z3328,Z7532,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3633,Z7751,(R u1 Z102 1)⟩,⟨Z979,Z4655,Z979,Z979⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5318 u20 20) u84 84),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u109 Z2409 109),Z6795,(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨(R u78 Z293 78),Z3830,(R u78 Z293 78),(R u78 Z293 78)⟩,⟨Z1193,(R (R Z4828 u8 8) u36 36),Z1193,Z1193⟩,⟨Z1951,Z5455,Z1951,Z1951⟩,⟨(R u56 Z2748 56),Z7083,(R u56 Z2748 56),(R u56 Z2748 56)⟩⟩,⟨⟨(R u78 Z496 78),Z4066,(R u78 Z496 78),(R u78 Z496 78)⟩,⟨Z1357,Z4957,Z1357,Z1357⟩,⟨Z2151,Z5575,Z2151,Z2151⟩,⟨(R u60 (R u52 Z3060 52) 60),Z7351,(R u60 (R u52 Z3060 52) 60),(R u60 (R u52 Z3060 52) 60)⟩⟩,⟨⟨Z599,(R (R Z4306 u20 20) u84 84),Z599,Z599⟩,⟨(R u93 Z1484 93),(R (R Z5199 u20 20) u84 84),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u60 Z2252 60),Z5733,(R u60 Z2252 60),(R u60 Z2252 60)⟩,⟨Z3382,(R Z7551 u64 64),Z3382,Z3382⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3500,Z7657,(R u65 Z20 65)⟩,⟨(R (R u78 (R Z721 u77 77) 78) u80 80),Z4428,(R (R u78 (R Z721 u77 77) 78) u80 80),(R (R u78 (R Z721 u77 77) 78) u80 80)⟩,⟨(R u93 Z1533 93),Z5228,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R Z2294 u124 124),Z5809,(R Z2294 u124 124),(R Z2294 u124 124)⟩⟩,⟨⟨(R (R (R Z167 u8 8) u20 20) u36 36),Z3684,(R Z7816 u64 64),(R (R (R Z167 u8 8) u20 20) u36 36)⟩,⟨Z1107,(R Z4749 u8 8),Z1107,Z1107⟩,⟨Z1811,(R (R (R Z5363 u20 20) u36 36) u84 84),Z1811,Z1811⟩,⟨(R Z2485 u80 80),Z6848,(R Z2485 u80 80),(R Z2485 u80 80)⟩⟩,⟨⟨(R Z348 u103 103),Z3878,(R Z348 u103 103),(R Z348 u103 103)⟩,⟨(R (R Z1252 u84 84) u120 120),(R (R Z4861 u8 8) u36 36),(R (R Z1252 u84 84) u120 120),(R (R Z1252 u84 84) u120 120)⟩,⟨Z1983,Z5492,Z1983,Z1983⟩,⟨(R u56 (R u52 Z2841 52) 56),Z7181,(R u56 (R u52 Z2841 52) 56),(R u56 (R u52 Z2841 52) 56)⟩⟩,⟨⟨Z538,Z4114,Z538,Z538⟩,⟨Z1396,(R Z4983 u103 103),Z1396,Z1396⟩,⟨Z2178,(R Z5617 u103 103),Z2178,Z2178⟩,⟨(R Z3206 u125 125),Z7491,(R Z3206 u125 125),(R Z3206 u125 125)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3546,(R Z7687 u64 64),(R u1 Z37 1)⟩,⟨(R u16 Z796 16),Z4528,(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R u93 Z1591 93),(R Z5258 u36 36),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u109 Z2318 109),Z6369,(R u109 Z2318 109),(R u109 Z2318 109)⟩⟩,⟨⟨(R u1 Z200 1),Z3722,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1138,(R (R (R Z4788 u8 8) u20 20) u84 84),Z1138,Z1138⟩,⟨(R Z1865 u116 116),(R (R (R Z5391 u20 20) u84 84) u103 103),(R Z1865 u116 116),(R Z1865 u116 116)⟩,⟨(R u113 Z2517 113),Z6946,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R Z401 u80 80),(R Z4002 u8 8),(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1321,Z4923,Z1321,Z1321⟩,⟨(R u56 Z2038 56),(R Z5524 u103 103),(R u56 Z2038 56),(R u56 Z2038 56)⟩,⟨(R u113 Z2934 113),Z7252,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z558,Z4220,Z558,Z558⟩,⟨(R u60 Z1417 60),Z5007,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨Z2209,(R (R Z5664 u36 36) u103 103),Z2209,Z2209⟩,⟨(R u127 Z3294 127),Z7513,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3591,Z7724,(R u65 Z69 65)⟩,⟨(R (R Z907 u20 20) u50 50),(R Z4592 u103 103),(R (R Z907 u20 20) u50 50),(R (R Z907 u20 20) u50 50)⟩,⟨Z1650,Z5283,Z1650,Z1650⟩,⟨(R u109 (R u78 Z2362 78) 109),Z6743,(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩⟩,⟨⟨Z276,Z3763,Z276,Z276⟩,⟨Z1177,(R Z4808 u8 8),Z1177,Z1177⟩,⟨Z1931,(R Z5433 u36 36),Z1931,Z1931⟩,⟨(R u113 Z2617 113),(R Z6991 u64 64),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z459,(R Z4031 u8 8),Z459,Z459⟩,⟨Z1345,(R (R (R Z4942 u20 20) u36 36) u84 84),Z1345,Z1345⟩,⟨(R u45 Z2095 45),(R Z5549 u36 36),(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨Z2997,Z7315,Z2997,Z2997⟩⟩,⟨⟨(R u16 Z576 16),(R (R Z4266 u20 20) u84 84),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R (R Z1463 u84 84) u124 124),Z5036,(R (R Z1463 u84 84) u124 124),(R (R Z1463 u84 84) u124 124)⟩,⟨Z2236,(R Z5712 u36 36),Z2236,Z2236⟩,⟨Z3339,Z7537,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3641,Z7769,(R u65 Z116 65)⟩,⟨(R Z986 u84 84),Z4687,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R (R Z1736 u36 36) u50 50),(R (R Z5325 u20 20) u84 84),(R (R Z1736 u36 36) u50 50),(R (R Z1736 u36 36) u50 50)⟩,⟨(R u109 Z2421 109),Z6821,(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨Z315,Z3847,Z315,Z315⟩,⟨Z1198,(R Z4836 u8 8),Z1198,Z1198⟩,⟨Z1957,Z5459,Z1957,Z1957⟩,⟨Z2777,Z7087,Z2777,Z2777⟩⟩,⟨⟨Z501,Z4077,Z501,Z501⟩,⟨Z1368,Z4961,Z1368,Z1368⟩,⟨Z2155,Z5589,Z2155,Z2155⟩,⟨(R u60 (R u52 Z3067 52) 60),(R Z7369 u64 64),(R u60 (R u52 Z3067 52) 60),(R u60 (R u52 Z3067 52) 60)⟩⟩,⟨⟨Z606,Z4323,Z606,Z606⟩,⟨(R u93 Z1490 93),(R (R Z5203 u20 20) u84 84),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u60 Z2261 60),Z5745,(R u60 Z2261 60),(R u60 Z2261 60)⟩,⟨Z3417,(R Z7577 u64 64),Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3506,Z7664,(R u65 Z24 65)⟩,⟨(R u16 Z730 16),Z4447,(R u16 Z730 16),(R u16 Z730 16)⟩,⟨Z1553,(R Z5237 u36 36),Z1553,Z1553⟩,⟨(R u45 Z2301 45),(R Z5826 u103 103),(R u45 Z2301 45),(R u45 Z2301 45)⟩⟩,⟨⟨Z178,Z3691,(R Z7826 u64 64),Z178⟩,⟨Z1114,(R Z4771 u8 8),Z1114,Z1114⟩,⟨Z1815,(R (R Z5368 u20 20) u84 84),Z1815,Z1815⟩,⟨(R (R (R u49 Z2505 49) u50 50) u51 51),Z6858,(R (R (R u49 Z2505 49) u50 50) u51 51),(R (R (R u49 Z2505 49) u50 50) u51 51)⟩⟩,⟨⟨(R Z352 u103 103),(R Z3975 u8 8),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R u29 Z1267 29),(R (R Z4868 u8 8) u103 103),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z1990,Z5509,Z1990,Z1990⟩,⟨(R u56 (R u52 Z2847 52) 56),Z7203,(R u56 (R u52 Z2847 52) 56),(R u56 (R u52 Z2847 52) 56)⟩⟩,⟨⟨Z543,Z4194,Z543,Z543⟩,⟨Z1403,Z4989,Z1403,Z1403⟩,⟨Z2184,(R Z5625 u103 103),Z2184,Z2184⟩,⟨(R u127 Z3242 127),Z7496,(R u127 Z3242 127),(R u127 Z3242 127)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3566,Z7697,(R u1 Z41 1)⟩,⟨(R u16 (R (R Z803 u8 8) u14 14) 16),Z4548,(R u16 (R (R Z803 u8 8) u14 14) 16),(R u16 (R (R Z803 u8 8) u14 14) 16)⟩,⟨(R u127 (R u93 Z1595 93) 127),Z5262,(R u127 (R u93 Z1595 93) 127),(R u127 (R u93 Z1595 93) 127)⟩,⟨Z2329,Z6541,Z2329,Z2329⟩⟩,⟨⟨(R u65 Z227 65),Z3735,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1145,(R (R (R Z4792 u8 8) u20 20) u84 84),Z1145,Z1145⟩,⟨(R Z1870 u116 116),(R (R Z5401 u20 20) u84 84),(R Z1870 u116 116),(R Z1870 u116 116)⟩,⟨(R u113 Z2553 113),Z6951,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z406,(R Z4007 u8 8),Z406,Z406⟩,⟨Z1328,(R Z4927 u36 36),Z1328,Z1328⟩,⟨Z2069,(R Z5532 u36 36),Z2069,Z2069⟩,⟨(R u60 Z2959 60),Z7267,(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨Z562,Z4228,Z562,Z562⟩,⟨Z1425,(R Z5014 u36 36),Z1425,Z1425⟩,⟨Z2213,Z5673,Z2213,Z2213⟩,⟨Z3317,Z7520,Z3317,Z3317⟩⟩⟩,⟨⟨⟨Z88,Z3614,(R Z7731 u64 64),Z88⟩,⟨(R Z931 u84 84),Z4615,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R Z1657 u80 80),(R Z5290 u103 103),(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨Z2382,Z6757,Z2382,Z2382⟩⟩,⟨⟨(R u78 Z284 78),Z3801,(R u78 Z284 78),(R u78 Z284 78)⟩,⟨Z1181,(R Z4815 u8 8),Z1181,Z1181⟩,⟨Z1942,Z5437,Z1942,Z1942⟩,⟨(R u113 Z2713 113),Z7017,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R Z480 u14 14),Z4055,(R Z480 u14 14),(R Z480 u14 14)⟩,⟨Z1349,(R (R Z4946 u20 20) u84 84),Z1349,Z1349⟩,⟨(R u109 Z2122 109),Z5554,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u60 Z3003 60),(R Z7331 u64 64),(R u60 Z3003 60),(R u60 Z3003 60)⟩⟩,⟨⟨Z580,(R (R (R Z4276 u20 20) u36 36) u84 84),Z580,Z580⟩,⟨(R u29 Z1469 29),Z5045,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨Z2240,Z5719,Z2240,Z2240⟩,⟨Z3353,Z7542,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3647,Z7774,(R u65 Z126 65)⟩,⟨(R u29 Z1056 29),(R (R (R Z4735 u8 8) u20 20) u84 84),(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1754,(R (R Z5341 u20 20) u84 84),Z1754,Z1754⟩,⟨(R u16 Z2450 16),Z6826,(R u16 Z2450 16),(R u16 Z2450 16)⟩⟩,⟨⟨(R Z321 u8 8),Z3860,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1203,(R (R Z4841 u8 8) u103 103),Z1203,Z1203⟩,⟨Z1965,(R Z5466 u36 36),Z1965,Z1965⟩,⟨(R Z2783 u120 120),Z7093,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨Z505,(R Z4083 u36 36),Z505,Z505⟩,⟨Z1380,Z4968,Z1380,Z1380⟩,⟨Z2159,Z5599,Z2159,Z2159⟩,⟨(R u45 (R u29 Z3115 29) 45),Z7379,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R Z613 u80 80),Z4336,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u29 Z1501 29),Z5210,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨Z2272,(R (R Z5763 u36 36) u103 103),Z2272,Z2272⟩,⟨Z3437,Z7624,Z3437,Z3437⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3531,(R Z7672 u64 64),(R u65 Z28 65)⟩,⟨Z768,Z4487,Z768,Z768⟩,⟨(R u29 Z1564 29),Z5241,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u45 Z2307 45),Z5845,(R u45 Z2307 45),(R u45 Z2307 45)⟩⟩,⟨⟨(R Z188 u84 84),Z3710,Z7844,(R Z188 u84 84)⟩,⟨Z1124,(R Z4775 u8 8),Z1124,Z1124⟩,⟨Z1848,(R (R (R Z5375 u20 20) u36 36) u84 84),Z1848,Z1848⟩,⟨(R u113 Z2509 113),Z6864,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z385,(R Z3984 u8 8),Z385,Z385⟩,⟨(R u93 Z1292 93),(R (R Z4876 u8 8) u103 103),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z1998,(R Z5513 u103 103),Z1998,Z1998⟩,⟨(R u56 (R u52 Z2859 52) 56),Z7207,(R u56 (R u52 Z2859 52) 56),(R u56 (R u52 Z2859 52) 56)⟩⟩,⟨⟨Z547,Z4203,Z547,Z547⟩,⟨Z1408,Z4995,Z1408,Z1408⟩,⟨Z2188,Z5632,Z2188,Z2188⟩,⟨(R u127 Z3246 127),Z7504,(R u127 Z3246 127),(R u127 Z3246 127)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3574,Z7707,(R u1 Z45 1)⟩,⟨(R u49 (R u1 Z850 1) 49),(R (R Z4558 u36 36) u103 103),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u16 Z1620 16),(R (R Z5269 u36 36) u103 103),(R u16 Z1620 16),(R u16 Z1620 16)⟩,⟨(R u45 Z2334 45),Z6611,(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨(R Z244 u77 77),Z3741,(R Z244 u77 77),(R Z244 u77 77)⟩,⟨Z1154,(R Z4799 u8 8),Z1154,Z1154⟩,⟨(R u45 Z1886 45),Z5418,(R u45 Z1886 45),(R u45 Z1886 45)⟩,⟨(R u113 Z2557 113),Z6956,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u1 Z420 1),(R Z4016 u8 8),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1333,Z4931,Z1333,Z1333⟩,⟨(R Z2078 u103 103),Z5536,(R Z2078 u103 103),(R Z2078 u103 103)⟩,⟨Z2978,Z7285,Z2978,Z2978⟩⟩,⟨⟨(R u16 Z566 16),Z4235,(R u16 Z566 16),(R u16 Z566 16)⟩,⟨(R Z1434 u20 20),(R Z5021 u103 103),(R Z1434 u20 20),(R Z1434 u20 20)⟩,⟨Z2219,(R Z5682 u103 103),Z2219,Z2219⟩,⟨Z3321,Z7528,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3618,Z7743,(R u1 Z92 1)⟩,⟨Z936,(R Z4628 u103 103),Z936,Z936⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5298,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u45 Z2393 45),Z6771,(R u45 Z2393 45),(R u45 Z2393 45)⟩⟩,⟨⟨(R u78 Z288 78),Z3823,(R u78 Z288 78),(R u78 Z288 78)⟩,⟨Z1187,(R Z4821 u8 8),Z1187,Z1187⟩,⟨Z1947,Z5445,Z1947,Z1947⟩,⟨(R u113 Z2726 113),Z7048,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z488,(R (R Z4059 u20 20) u84 84),Z488,Z488⟩,⟨Z1353,Z4953,Z1353,Z1353⟩,⟨Z2144,(R Z5564 u103 103),Z2144,Z2144⟩,⟨(R u127 Z3042 127),Z7344,(R u127 Z3042 127),(R u127 Z3042 127)⟩⟩,⟨⟨Z589,(R (R Z4286 u20 20) u84 84),Z589,Z589⟩,⟨(R u29 Z1474 29),(R (R Z5195 u20 20) u84 84),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u60 Z2245 60),(R Z5726 u103 103),(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨Z3373,Z7547,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3672,Z7800,(R u65 Z130 65)⟩,⟨(R u93 Z1077 93),(R Z4739 u8 8),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1761,(R (R Z5350 u20 20) u84 84),Z1761,Z1761⟩,⟨Z2467,Z6831,Z2467,Z2467⟩⟩,⟨⟨Z328,Z3864,Z328,Z328⟩,⟨(R (R Z1222 u8 8) u20 20),(R (R Z4849 u8 8) u36 36),(R (R Z1222 u8 8) u20 20),(R (R Z1222 u8 8) u20 20)⟩,⟨Z1971,Z5475,Z1971,Z1971⟩,⟨(R u56 Z2790 56),(R Z7117 u64 64),(R u56 Z2790 56),(R u56 Z2790 56)⟩⟩,⟨⟨Z519,(R Z4090 u103 103),Z519,Z519⟩,⟨Z1388,Z4972,Z1388,Z1388⟩,⟨Z2165,Z5603,Z2165,Z2165⟩,⟨(R Z3180 u64 64),Z7388,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4362,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1507 29),Z5215,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨Z2279,(R Z5772 u36 36),Z2279,Z2279⟩,⟨Z3471,Z7638,Z3471,Z3471⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3495,Z7649,(R u1 Z12 1)⟩,⟨(R (R u78 (R Z718 u77 77) 78) u80 80),Z4403,(R (R u78 (R Z718 u77 77) 78) u80 80),(R (R u78 (R Z718 u77 77) 78) u80 80)⟩,⟨(R u93 Z1530 93),Z5224,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R Z2291 u124 124),Z5797,(R Z2291 u124 124),(R Z2291 u124 124)⟩⟩,⟨⟨(R (R (R Z164 u8 8) u20 20) u36 36),Z3680,Z7810,(R (R (R Z164 u8 8) u20 20) u36 36)⟩,⟨Z1095,(R Z4744 u8 8),Z1095,Z1095⟩,⟨(R (R Z1789 u36 36) u51 51),(R (R Z5356 u20 20) u84 84),(R (R Z1789 u36 36) u51 51),(R (R Z1789 u36 36) u51 51)⟩,⟨Z2482,Z6839,Z2482,Z2482⟩⟩,⟨⟨Z340,Z3875,Z340,Z340⟩,⟨(R (R Z1249 u84 84) u120 120),(R Z4857 u8 8),(R (R Z1249 u84 84) u120 120),(R (R Z1249 u84 84) u120 120)⟩,⟨Z1976,(R Z5486 u103 103),Z1976,Z1976⟩,⟨(R u127 Z2828 127),Z7165,(R u127 Z2828 127),(R u127 Z2828 127)⟩⟩,⟨⟨Z533,Z4100,Z533,Z533⟩,⟨Z1393,Z4980,Z1393,Z1393⟩,⟨Z2175,(R Z5611 u36 36),Z2175,Z2175⟩,⟨Z3196,(R Z7396 u64 64),Z3196,Z3196⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3540,(R Z7684 u64 64),(R u65 Z34 65)⟩,⟨(R u16 Z783 16),Z4520,(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R u93 Z1582 93),Z5251,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u109 Z2313 109),Z6255,(R u109 Z2313 109),(R u109 Z2313 109)⟩⟩,⟨⟨(R Z193 u84 84),Z3718,(R Z7850 u64 64),(R Z193 u84 84)⟩,⟨Z1135,(R (R (R Z4784 u8 8) u20 20) u84 84),Z1135,Z1135⟩,⟨Z1857,(R (R Z5384 u20 20) u84 84),Z1857,Z1857⟩,⟨(R u113 Z2514 113),Z6903,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z395,(R Z3994 u8 8),Z395,Z395⟩,⟨Z1310,(R Z4896 u8 8),Z1310,Z1310⟩,⟨Z2030,Z5521,Z2030,Z2030⟩,⟨(R u113 Z2927 113),Z7241,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z555,(R Z4216 u36 36),Z555,Z555⟩,⟨Z1413,(R Z5004 u103 103),Z1413,Z1413⟩,⟨Z2203,(R Z5655 u103 103),Z2203,Z2203⟩,⟨(R u127 (R Z3261 u125 125) 127),Z7510,(R u127 (R Z3261 u125 125) 127),(R u127 (R Z3261 u125 125) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3585,Z7713,(R u65 Z66 65)⟩,⟨Z883,(R Z4583 u36 36),Z883,Z883⟩,⟨Z1643,Z5278,Z1643,Z1643⟩,⟨(R u109 Z2358 109),Z6683,(R u109 Z2358 109),(R u109 Z2358 109)⟩⟩,⟨⟨(R Z270 u8 8),Z3760,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1167,(R Z4804 u8 8),Z1167,Z1167⟩,⟨Z1924,Z5426,Z1924,Z1924⟩,⟨(R u113 Z2614 113),Z6985,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4025 u8 8),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1342,(R (R Z4939 u20 20) u84 84),Z1342,Z1342⟩,⟨Z2083,(R Z5544 u36 36),Z2083,Z2083⟩,⟨(R Z2994 u124 124),Z7311,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R u16 Z572 16),(R (R Z4256 u20 20) u84 84),(R u16 Z572 16),(R u16 Z572 16)⟩,⟨(R Z1460 u84 84),(R Z5030 u103 103),(R Z1460 u84 84),(R Z1460 u84 84)⟩,⟨Z2225,(R (R Z5709 u36 36) u103 103),Z2225,Z2225⟩,⟨Z3331,Z7534,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3635,Z7760,(R u1 Z103 1)⟩,⟨(R Z983 u84 84),Z4667,(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5320 u20 20) u84 84),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u127 (R u109 Z2411 109) 127),Z6798,(R u127 (R u109 Z2411 109) 127),(R u127 (R u109 Z2411 109) 127)⟩⟩,⟨⟨Z296,Z3833,Z296,Z296⟩,⟨Z1195,(R Z4829 u8 8),Z1195,Z1195⟩,⟨Z1953,(R Z5456 u103 103),Z1953,Z1953⟩,⟨(R u56 Z2749 56),Z7084,(R u56 Z2749 56),(R u56 Z2749 56)⟩⟩,⟨⟨(R u78 Z497 78),Z4070,(R u78 Z497 78),(R u78 Z497 78)⟩,⟨Z1358,(R Z4958 u103 103),Z1358,Z1358⟩,⟨Z2152,Z5579,Z2152,Z2152⟩,⟨(R u60 (R u52 Z3061 52) 60),(R Z7352 u64 64),(R u60 (R u52 Z3061 52) 60),(R u60 (R u52 Z3061 52) 60)⟩⟩,⟨⟨Z600,(R (R Z4308 u20 20) u84 84),Z600,Z600⟩,⟨(R u93 Z1485 93),(R (R (R Z5200 u20 20) u84 84) u103 103),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u60 Z2254 60),Z5736,(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨Z3384,Z7558,Z3384,Z3384⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3501,(R Z7659 u64 64),(R u65 Z21 65)⟩,⟨(R u78 (R Z722 u77 77) 78),(R Z4431 u36 36),(R u78 (R Z722 u77 77) 78),(R u78 (R Z722 u77 77) 78)⟩,⟨(R u93 (R u78 Z1534 78) 93),Z5230,(R u93 (R u78 Z1534 78) 93),(R u93 (R u78 Z1534 78) 93)⟩,⟨(R u45 Z2297 45),(R Z5817 u103 103),(R u45 Z2297 45),(R u45 Z2297 45)⟩⟩,⟨⟨Z172,Z3686,(R Z7817 u64 64),Z172⟩,⟨Z1108,(R (R (R Z4768 u8 8) u20 20) u84 84),Z1108,Z1108⟩,⟨(R Z1812 u103 103),(R (R Z5364 u20 20) u84 84),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R Z2486 u80 80),Z6849,(R Z2486 u80 80),(R Z2486 u80 80)⟩⟩,⟨⟨(R Z349 u103 103),Z3879,(R Z349 u103 103),(R Z349 u103 103)⟩,⟨(R (R Z1253 u84 84) u120 120),(R (R Z4862 u8 8) u36 36),(R (R Z1253 u84 84) u120 120),(R (R Z1253 u84 84) u120 120)⟩,⟨Z1984,Z5494,Z1984,Z1984⟩,⟨(R u56 Z2843 56),Z7183,(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨Z539,Z4115,Z539,Z539⟩,⟨Z1400,Z4984,Z1400,Z1400⟩,⟨Z2180,Z5618,Z2180,Z2180⟩,⟨(R Z3207 u125 125),Z7492,(R Z3207 u125 125),(R Z3207 u125 125)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3547,Z7690,(R u1 Z38 1)⟩,⟨(R u16 (R (R Z798 u8 8) u14 14) 16),Z4531,(R u16 (R (R Z798 u8 8) u14 14) 16),(R u16 (R (R Z798 u8 8) u14 14) 16)⟩,⟨(R u127 (R u93 Z1592 93) 127),Z5259,(R u127 (R u93 Z1592 93) 127),(R u127 (R u93 Z1592 93) 127)⟩,⟨(R u109 Z2319 109),Z6371,(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨(R u1 Z206 1),Z3724,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1142,(R (R (R (R Z4789 u8 8) u20 20) u36 36) u84 84),Z1142,Z1142⟩,⟨(R Z1867 u116 116),(R (R (R Z5392 u20 20) u84 84) u103 103),(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨(R u113 Z2518 113),Z6948,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R Z403 u80 80),(R Z4003 u8 8),(R Z403 u80 80),(R Z403 u80 80)⟩,⟨Z1322,Z4924,Z1322,Z1322⟩,⟨(R u56 Z2044 56),Z5525,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u113 Z2939 113),Z7257,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z559,(R Z4223 u103 103),Z559,Z559⟩,⟨Z1419,Z5010,Z1419,Z1419⟩,⟨Z2210,(R Z5667 u36 36),Z2210,Z2210⟩,⟨(R u127 Z3300 127),Z7514,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3594,Z7725,(R u65 Z70 65)⟩,⟨Z926,Z4595,Z926,Z926⟩,⟨(R Z1653 u80 80),(R Z5285 u103 103),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u109 Z2363 109),Z6748,(R u109 Z2363 109),(R u109 Z2363 109)⟩⟩,⟨⟨Z277,Z3764,Z277,Z277⟩,⟨Z1178,(R Z4811 u8 8),Z1178,Z1178⟩,⟨Z1936,Z5434,Z1936,Z1936⟩,⟨Z2681,Z6994,Z2681,Z2681⟩⟩,⟨⟨Z469,(R Z4043 u8 8),Z469,Z469⟩,⟨Z1346,(R (R Z4943 u20 20) u84 84),Z1346,Z1346⟩,⟨(R u109 Z2110 109),(R Z5551 u103 103),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R Z2998 u124 124),Z7317,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨(R u16 Z577 16),(R (R Z4270 u20 20) u84 84),(R u16 Z577 16),(R u16 Z577 16)⟩,⟨(R (R Z1464 u84 84) u124 124),Z5037,(R (R Z1464 u84 84) u124 124),(R (R Z1464 u84 84) u124 124)⟩,⟨Z2237,(R Z5715 u36 36),Z2237,Z2237⟩,⟨Z3341,(R Z7538 u64 64),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3642,Z7771,(R u65 Z117 65)⟩,⟨Z988,Z4702,Z988,Z988⟩,⟨Z1749,(R (R Z5334 u20 20) u84 84),Z1749,Z1749⟩,⟨(R u127 (R u109 Z2424 109) 127),Z6822,(R u127 (R u109 Z2424 109) 127),(R u127 (R u109 Z2424 109) 127)⟩⟩,⟨⟨Z316,Z3854,Z316,Z316⟩,⟨Z1199,(R Z4838 u8 8),Z1199,Z1199⟩,⟨Z1960,Z5462,Z1960,Z1960⟩,⟨Z2778,Z7088,Z2778,Z2778⟩⟩,⟨⟨(R u78 Z502 78),Z4078,(R u78 Z502 78),(R u78 Z502 78)⟩,⟨Z1369,Z4964,Z1369,Z1369⟩,⟨Z2156,Z5593,Z2156,Z2156⟩,⟨(R u60 Z3068 60),Z7372,(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩,⟨⟨Z607,Z4327,Z607,Z607⟩,⟨(R u93 Z1493 93),(R (R Z5206 u20 20) u84 84),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R Z2264 u36 36),(R (R Z5753 u36 36) u103 103),(R Z2264 u36 36),(R Z2264 u36 36)⟩,⟨Z3418,Z7607,Z3418,Z3418⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3527,(R Z7666 u64 64),(R u65 Z25 65)⟩,⟨Z743,Z4451,Z743,Z743⟩,⟨(R u29 Z1554 29),Z5238,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u45 Z2302 45),(R Z5830 u103 103),(R u45 Z2302 45),(R u45 Z2302 45)⟩⟩,⟨⟨Z180,Z3696,Z7830,Z180⟩,⟨Z1117,(R Z4772 u8 8),Z1117,Z1117⟩,⟨(R Z1817 u103 103),(R (R Z5371 u20 20) u84 84),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2506 113),Z6859,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z380,(R Z3976 u8 8),Z380,Z380⟩,⟨(R u93 Z1281 93),(R Z4869 u8 8),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1994,Z5510,Z1994,Z1994⟩,⟨(R u56 (R u52 Z2852 52) 56),Z7204,(R u56 (R u52 Z2852 52) 56),(R u56 (R u52 Z2852 52) 56)⟩⟩,⟨⟨Z544,Z4195,Z544,Z544⟩,⟨Z1404,Z4991,Z1404,Z1404⟩,⟨Z2185,(R Z5626 u103 103),Z2185,Z2185⟩,⟨(R u127 Z3243 127),Z7501,(R u127 Z3243 127),(R u127 Z3243 127)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3569,Z7698,(R u1 Z42 1)⟩,⟨(R u49 (R u1 Z840 1) 49),(R Z4555 u36 36),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1606,Z5263,Z1606,Z1606⟩,⟨(R u45 Z2330 45),Z6543,(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨(R u65 Z232 65),Z3737,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1146,(R (R (R Z4793 u8 8) u20 20) u84 84),Z1146,Z1146⟩,⟨Z1871,(R (R Z5403 u20 20) u84 84),Z1871,Z1871⟩,⟨(R u113 Z2554 113),Z6952,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4008 u8 8),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1329,Z4928,Z1329,Z1329⟩,⟨Z2071,Z5533,Z2071,Z2071⟩,⟨(R u60 Z2962 60),(R Z7271 u64 64),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨Z563,Z4231,Z563,Z563⟩,⟨(R u60 Z1426 60),(R Z5015 u36 36),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨Z2214,Z5674,Z2214,Z2214⟩,⟨Z3318,Z7522,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3615,Z7738,(R u1 Z89 1)⟩,⟨(R Z932 u84 84),Z4616,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R Z1658 u80 80),Z5292,(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u45 Z2383 45),Z6759,(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨Z285,Z3803,Z285,Z285⟩,⟨Z1182,(R Z4817 u8 8),Z1182,Z1182⟩,⟨Z1943,Z5438,Z1943,Z1943⟩,⟨(R u113 Z2714 113),Z7019,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R Z481 u14 14),Z4056,(R Z481 u14 14),(R Z481 u14 14)⟩,⟨Z1350,(R (R Z4947 u20 20) u84 84),Z1350,Z1350⟩,⟨Z2133,Z5557,Z2133,Z2133⟩,⟨(R u60 Z3009 60),Z7335,(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨(R u16 Z582 16),(R (R Z4278 u20 20) u84 84),(R u16 Z582 16),(R u16 Z582 16)⟩,⟨(R u29 Z1471 29),Z5049,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨Z2241,Z5720,Z2241,Z2241⟩,⟨Z3355,Z7543,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3649,(R Z7775 u64 64),(R u65 Z127 65)⟩,⟨(R u29 Z1057 29),(R Z4736 u8 8),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1755,(R (R (R Z5342 u20 20) u36 36) u84 84),Z1755,Z1755⟩,⟨(R u16 Z2453 16),(R Z6828 u64 64),(R u16 Z2453 16),(R u16 Z2453 16)⟩⟩,⟨⟨(R Z322 u8 8),Z3861,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨(R u56 Z1205 56),(R Z4842 u8 8),(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨Z1966,(R Z5468 u36 36),Z1966,Z1966⟩,⟨(R Z2784 u120 120),(R Z7094 u64 64),(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨Z509,Z4086,Z509,Z509⟩,⟨Z1383,(R Z4969 u36 36),Z1383,Z1383⟩,⟨Z2160,(R Z5600 u103 103),Z2160,Z2160⟩,⟨(R u45 (R u29 Z3125 29) 45),Z7380,(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨(R Z614 u80 80),Z4343,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u29 Z1502 29),Z5211,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨Z2273,(R (R Z5766 u36 36) u103 103),Z2273,Z2273⟩,⟨Z3460,Z7625,Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3533,Z7678,(R u65 Z29 65)⟩,⟨(R (R Z771 u77 77) u80 80),Z4507,(R (R Z771 u77 77) u80 80),(R (R Z771 u77 77) u80 80)⟩,⟨(R u29 Z1565 29),Z5242,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u45 Z2308 45),Z6017,(R u45 Z2308 45),(R u45 Z2308 45)⟩⟩,⟨⟨Z189,Z3712,(R Z7845 u64 64),Z189⟩,⟨Z1125,(R (R Z4776 u8 8) u103 103),Z1125,Z1125⟩,⟨Z1849,(R (R (R Z5376 u20 20) u36 36) u84 84),Z1849,Z1849⟩,⟨(R u113 Z2510 113),Z6866,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z386,(R (R (R Z3986 u8 8) u20 20) u84 84),Z386,Z386⟩,⟨(R u93 Z1293 93),(R (R Z4878 u8 8) u103 103),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z1999,Z5514,Z1999,Z1999⟩,⟨(R (R u56 Z2864 56) u64 64),Z7208,(R (R u56 Z2864 56) u64 64),(R (R u56 Z2864 56) u64 64)⟩⟩,⟨⟨Z548,Z4211,Z548,Z548⟩,⟨Z1409,Z4997,Z1409,Z1409⟩,⟨Z2189,Z5633,Z2189,Z2189⟩,⟨(R u127 Z3254 127),Z7505,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3575,Z7708,(R u65 Z62 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R (R Z4559 u36 36) u103 103),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u16 Z1623 16),(R Z5270 u36 36),(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R u45 Z2335 45),(R Z6625 u64 64),(R u45 Z2335 45),(R u45 Z2335 45)⟩⟩,⟨⟨Z247,Z3750,Z247,Z247⟩,⟨Z1155,(R Z4800 u8 8),Z1155,Z1155⟩,⟨(R u109 Z1905 109),Z5420,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2558 113),Z6957,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4019 u8 8) u103 103),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1335,Z4932,Z1335,Z1335⟩,⟨(R (R Z2079 u103 103) u120 120),Z5537,(R (R Z2079 u103 103) u120 120),(R (R Z2079 u103 103) u120 120)⟩,⟨Z2989,Z7307,Z2989,Z2989⟩⟩,⟨⟨Z567,Z4246,Z567,Z567⟩,⟨Z1440,Z5022,Z1440,Z1440⟩,⟨Z2220,(R Z5685 u103 103),Z2220,Z2220⟩,⟨Z3323,Z7529,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3619,Z7745,(R u1 Z99 1)⟩,⟨(R Z957 u20 20),(R Z4631 u103 103),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5301,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u45 Z2395 45),Z6772,(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨Z289,Z3826,Z289,Z289⟩,⟨Z1190,(R Z4824 u8 8),Z1190,Z1190⟩,⟨Z1948,Z5447,Z1948,Z1948⟩,⟨(R Z2731 u125 125),Z7054,(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨Z489,Z4062,Z489,Z489⟩,⟨Z1354,Z4954,Z1354,Z1354⟩,⟨Z2145,Z5566,Z2145,Z2145⟩,⟨(R u127 Z3044 127),Z7345,(R u127 Z3044 127),(R u127 Z3044 127)⟩⟩,⟨⟨Z593,(R (R Z4294 u20 20) u84 84),Z593,Z593⟩,⟨(R u29 Z1477 29),(R (R Z5196 u20 20) u84 84),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2246,(R Z5727 u103 103),Z2246,Z2246⟩,⟨Z3375,Z7548,Z3375,Z3375⟩⟩⟩,⟨⟨⟨Z139,Z3674,Z7801,Z139⟩,⟨(R u93 Z1082 93),(R Z4740 u8 8),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1762,(R (R Z5352 u20 20) u84 84),Z1762,Z1762⟩,⟨Z2469,Z6832,Z2469,Z2469⟩⟩,⟨⟨Z329,Z3866,Z329,Z329⟩,⟨Z1229,(R Z4850 u8 8),Z1229,Z1229⟩,⟨Z1972,Z5476,Z1972,Z1972⟩,⟨(R u56 Z2791 56),(R Z7127 u64 64),(R u56 Z2791 56),(R u56 Z2791 56)⟩⟩,⟨⟨Z522,(R Z4091 u103 103),Z522,Z522⟩,⟨Z1389,Z4973,Z1389,Z1389⟩,⟨Z2166,Z5606,Z2166,Z2166⟩,⟨(R Z3181 u64 64),Z7389,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z4363,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u29 Z1509 29),Z5216,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨Z2281,(R Z5774 u36 36),Z2281,Z2281⟩,⟨Z3472,Z7639,Z3472,Z3472⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37360 ok37360)
