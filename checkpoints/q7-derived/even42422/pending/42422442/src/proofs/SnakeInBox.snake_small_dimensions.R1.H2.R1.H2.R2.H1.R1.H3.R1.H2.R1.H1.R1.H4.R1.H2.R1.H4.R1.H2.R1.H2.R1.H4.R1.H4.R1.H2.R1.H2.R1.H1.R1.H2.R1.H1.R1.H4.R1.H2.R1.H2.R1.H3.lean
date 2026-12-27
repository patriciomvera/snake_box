import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H2_R1_H2_R1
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
private def s31568 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3408215) (lf 8560118002699601379364) (lf 57349)) (node (lf 6510092317) (lf 954846689523761176) (lf 6510092317) (lf 6510092317)) (node (lf 57730333745223) (lf 954873077803057196) (lf 57730333745223) (lf 57730333745223)) (node (lf 7852564549) (lf 140754334285892) (lf 7852564549) (lf 7852564549))) (node (node (lf 1122313) (lf 918823944382414872) (lf 1153052357631524902) (lf 1122313)) (node (lf 11142112669538808283150) (lf 918820090991149084) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 8707854107422429315212) (lf 112162266251316) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 17248936145) (lf 7674521149379438624776) (lf 17248936145) (lf 17248936145))) (node (node (lf 15944596496403) (lf 109964249595944) (lf 8560262142076933308496) (lf 15944596496403)) (node (lf 9076653869361651925142) (lf 86864505929758) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 8191327264458147414166) (lf 123158993305676) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 13872483031964266987576) (lf 7674521151578461880332) (lf 13872483031964266987576) (lf 13872483031964266987576))) (node (node (lf 31337759301653) (lf 954875284275494988) (lf 31337759301653) (lf 31337759301653)) (node (lf 8389107757) (lf 116553870049320) (lf 8389107757) (lf 8389107757)) (node (lf 6510321693) (lf 1130512368053829652) (lf 6510321693) (lf 6510321693)) (node (lf 3277089) (lf 7305649324896429572116) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1204363) (lf 3228003) (lf 8781541981979301953572) (lf 1204363)) (node (lf 55528357437477) (lf 7527082313574408159256) (lf 55528357437477) (lf 55528357437477)) (node (lf 110514274869385) (lf 1008905279020367918) (lf 110514274869385) (lf 110514274869385)) (node (lf 7047274567) (lf 140754334384208) (lf 7047274567) (lf 7047274567))) (node (node (lf 900803497552822404) (lf 89620667007004) (lf 8707836081472738623544) (lf 900803497552822404)) (node (lf 31339638464533) (lf 918820090991198236) (lf 31339638464533) (lf 31339638464533)) (node (lf 15101206729) (lf 7896107283534492270646) (lf 15101206729) (lf 15101206729)) (node (lf 16443662515) (lf 8560036922513145774088) (lf 16443662515) (lf 16443662515))) (node (node (lf 99516339658901) (lf 1335342) (lf 9076861052532334362712) (lf 99516339658901)) (node (lf 35737953542169) (lf 963857187447603230) (lf 35737953542169) (lf 35737953542169)) (node (lf 5973385289) (lf 1130485978969063432) (lf 5973385289) (lf 5973385289)) (node (lf 9445872513899808129212) (lf 7231952416195958210572) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 84122774184073) (lf 16913031292) (lf 84122774184073) (lf 84122774184073)) (node (lf 12819292319) (lf 900819985864507432) (lf 12819292319) (lf 12819292319)) (node (lf 16980353181) (lf 140754333909014) (lf 16980353181) (lf 16980353181)) (node (lf 3457325) (lf 8560226080294565445652) (lf 3457325) (lf 3457325)))) (node (node (node (lf 9463472261) (lf 3449251) (lf 1153040262869221412) (lf 9463472261)) (node (lf 100066766635142) (lf 7527172385566955733016) (lf 100066766635142) (lf 100066766635142)) (node (lf 8560226109437932765320) (lf 1008916274136809518) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16577781927) (lf 1130538762238869612) (lf 16577781927) (lf 16577781927))) (node (node (lf 10537246853) (lf 1008895937198424092) (lf 7969930296323065118788) (lf 10537246853)) (node (lf 134702591025317) (lf 7896026204447548293148) (lf 134702591025317) (lf 134702591025317)) (node (lf 102762974726248130400632900) (lf 963880277192015936) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 134705544077493) (lf 9002893888271801679880) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 47832447000599) (lf 12214362166) (lf 47832447000599) (lf 47832447000599)) (node (lf 516157) (lf 7527091324072197799966) (lf 516157) (lf 516157)) (node (lf 1008925627905638600) (lf 1107960283042897928) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 3383707) (lf 1153052355886694412) (lf 3383707) (lf 3383707))) (node (node (lf 253979) (lf 7526974227183351070744) (lf 253979) (lf 253979)) (node (lf 97926681115941660810297348) (lf 1008916274136809512) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 141302345474265) (lf 1130512369261789222) (lf 141302345474265) (lf 141302345474265)) (node (lf 3350935) (lf 7305658333195195957270) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1543626759) (lf 3506559) (lf 7674728331454972461094) (lf 1543626759)) (node (lf 10920940896786378440740) (lf 711654505984540700) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 59928820162573) (lf 100067638165556) (lf 59928820162573) (lf 59928820162573)) (node (lf 68726792233005) (lf 1152998479547695112) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 1171593) (lf 10603749406) (lf 9003083072441500418116) (lf 1171593)) (node (lf 65424633159703) (lf 112160655638556) (lf 65424633159703) (lf 65424633159703)) (node (lf 1761367) (lf 1135030259721961536) (lf 1761367) (lf 1761367)) (node (lf 135805928128694) (lf 1153040260990173192) (lf 135805928128694) (lf 135805928128694))) (node (node (lf 118209782161559) (lf 138546787147840) (lf 118209782161559) (lf 118209782161559)) (node (lf 1564843) (lf 7822338308443889827870) (lf 1564843) (lf 1564843)) (node (lf 1810643) (lf 140754333827084) (lf 1810643) (lf 1810643)) (node (lf 3326223) (lf 9002893891570336563214) (lf 3326223) (lf 3326223))) (node (node (lf 1302559) (lf 83565836828696) (lf 1302559) (lf 1302559)) (node (lf 12027736550504384708614) (lf 900818886352863276) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1990887) (lf 1130537659237564472) (lf 1990887) (lf 1990887)) (node (lf 3260743) (lf 9076897045045469675542) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 155659) (lf 3359067) (lf 9076626836764408348708) (lf 155659)) (node (lf 1297089473536049180) (lf 819738698689396760) (lf 1297089473536049180) (lf 1297089473536049180)) (node (lf 57729796874309) (lf 13690830892) (lf 57729796874309) (lf 57729796874309)) (node (lf 16443580645) (lf 1130531063107223622) (lf 16443580645) (lf 16443580645))) (node (node (lf 9740205143286557491204) (lf 954852741401444376) (lf 8560172056890246201400) (lf 9740205143286557491204)) (node (lf 3691405331) (lf 1008892084880736284) (lf 3691405331) (lf 3691405331)) (node (lf 1513262256791060552) (lf 138550545711156) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 1941737) (lf 6125057697579801018376) (lf 1941737) (lf 1941737))) (node (node (lf 46731190509573) (lf 116561319460904) (lf 1153040265822011472) (lf 46731190509573)) (node (lf 1515577) (lf 900806791724859422) (lf 1515577) (lf 1515577)) (node (lf 9076798001593970114710) (lf 8265105227498765598796) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2056435) (lf 7305649320498383061004) (lf 2056435) (lf 2056435))) (node (node (lf 5972893719) (lf 1135019264605519939) (lf 5972893719) (lf 5972893719)) (node (lf 16980091037) (lf 4295344168) (lf 16980091037) (lf 16980091037)) (node (lf 8389369933) (lf 1130533258775068692) (lf 8389369933) (lf 8389369933)) (node (lf 3260709) (lf 6789149498030877360148) (lf 3260709) (lf 3260709)))) (node (node (node (lf 7158066364012550996100) (lf 3211625) (lf 7969930278730879074340) (lf 7158066364012550996100)) (node (lf 98967120789636) (lf 7527091320773662916632) (lf 98967120789636) (lf 98967120789636)) (node (lf 119310502125705) (lf 12214255662) (lf 119310502125705) (lf 119310502125705)) (node (lf 7449927719) (lf 1130537661385048152) (lf 7449927719) (lf 7449927719))) (node (node (lf 11476770955) (lf 85766403784732) (lf 9003056044246666379320) (lf 11476770955)) (node (lf 93089501971846011145191444) (lf 1134992876326207516) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 5839167571) (lf 8265060179407863906358) (lf 5839167571) (lf 5839167571)) (node (lf 7852679253) (lf 7231952413996934955016) (lf 7852679253) (lf 7852679253))) (node (node (lf 117110136316053) (lf 98966985769012) (lf 8781713156148537688168) (lf 117110136316053)) (node (lf 3825639449) (lf 10603577374) (lf 3825639449) (lf 3825639449)) (node (lf 5973286937) (lf 882790748243132424) (lf 5973286937) (lf 5973286937)) (node (lf 210014103650366) (lf 9076626823570268815372) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 119307280507017) (lf 1135023662652096579) (lf 119307280507017) (lf 119307280507017)) (node (lf 581699) (lf 1008906378532012072) (lf 581699) (lf 581699)) (node (lf 6510338079) (lf 936838887815544859) (lf 6510338079) (lf 6510338079)) (node (lf 3391797) (lf 6125057705276382412822) (lf 3391797) (lf 3391797)))) (node (node (node (lf 10000375941) (lf 3375485) (lf 9076843009546522525732) (lf 10000375941)) (node (lf 1035927981061849222) (lf 9298059816646293913624) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1663051) (lf 1008918473160097838) (lf 1663051) (lf 1663051)) (node (lf 7047028777) (lf 140754334629998) (lf 7047028777) (lf 7047028777))) (node (node (lf 918820095354028164) (lf 86865915248670) (lf 9076734940747651481668) (lf 918820095354028164)) (node (lf 9002857885867424759972) (lf 918820090991345692) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 102762974726248130400518164) (lf 954875276826345536) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 1103514964915290292) (lf 8560181037701221892104) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 84022336846697872777953286) (lf 112161125400640) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 516147) (lf 8264961087021922041886) (lf 516147) (lf 516147)) (node (lf 1008925627905540248) (lf 1130484879725854732) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 3260681) (lf 6789140487533087719438) (lf 3260681) (lf 3260681))) (node (node (lf 1302683) (lf 9297861658262689251352) (lf 1302683) (lf 1302683)) (node (lf 125908377247941) (lf 963882476215304232) (lf 125908377247941) (lf 125908377247941)) (node (lf 1153045214564942032) (lf 1130533259983028262) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3473729) (lf 9002839852772854530070) (lf 3473729) (lf 3473729)))) (node (node (node (lf 4764917767) (lf 878287699444989976) (lf 8560226090190170095654) (lf 4764917767)) (node (lf 3020251147) (lf 7379409283991684235292) (lf 3020251147) (lf 3020251147)) (node (lf 100344827939109294114947084) (lf 9297978767246163886132) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 15906676941) (lf 6051198663690790535176) (lf 15906676941) (lf 15906676941))) (node (node (lf 14026907785) (lf 954870333990141982) (lf 8560226107782356140102) (lf 14026907785)) (node (lf 93696104730989123407757334) (lf 9298077833243826683932) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 65426780905495) (lf 9298077857433082495048) (lf 65426780905495) (lf 65426780905495)) (node (lf 7986913385) (lf 1153049057083326472) (lf 7986913385) (lf 7986913385))) (node (node (lf 118208171532423) (lf 13423108168) (lf 118208171532423) (lf 118208171532423)) (node (lf 2056363) (lf 116558836432926) (lf 2056363) (lf 2056363)) (node (lf 1827027) (lf 1130512367651176462) (lf 1827027) (lf 1827027)) (node (lf 3211543) (lf 9003056021156922195982) (lf 3211543) (lf 3211543))) (node (node (lf 999886538786652302) (lf 83567179005976) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 963880284776317062) (lf 1135006070465789996) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 1925315) (lf 1130512371275055172) (lf 1925315) (lf 1925315)) (node (lf 3440973) (lf 7305658340891777351716) (lf 3440973) (lf 3440973))))) (node (node (node (node (lf 1138821) (lf 3318163) (lf 7969876235535350530084) (lf 1138821)) (node (lf 352291) (lf 10200924184) (lf 352291) (lf 352291)) (node (lf 57729259970569) (lf 15033172012) (lf 57729259970569) (lf 57729259970569)) (node (lf 15906676933) (lf 1130538759688732742) (lf 15906676933) (lf 15906676933))) (node (node (lf 9740205152083657170948) (lf 963877532842246168) (lf 7674737348549831868472) (lf 9740205152083657170948)) (node (lf 12282388627) (lf 900805692213264412) (lf 12282388627) (lf 12282388627)) (node (lf 184724396580936) (lf 900819985864589366) (lf 184724396580936) (lf 184724396580936)) (node (lf 17248886993) (lf 8560027915313891016712) (lf 17248886993) (lf 17248886993))) (node (node (lf 83418980840614172431630340) (lf 13086752812) (lf 1153049061915164752) (lf 83418980840614172431630340)) (node (lf 3825655861) (lf 963857187447570462) (lf 3825655861) (lf 3825655861)) (node (lf 48934106603545) (lf 138552827412566) (lf 48934106603545) (lf 48934106603545)) (node (lf 1711436585663037532) (lf 8707601870102859120652) (lf 1711436585663037532) (lf 1711436585663037532))) (node (node (lf 3825410069) (lf 14362632278) (lf 3825410069) (lf 3825410069)) (node (lf 4362592303) (lf 98960341893160) (lf 4362592303) (lf 4362592303)) (node (lf 15101305037) (lf 1130538756333289492) (lf 15101305037) (lf 15101305037)) (node (lf 3227943) (lf 8560117993903508357140) (lf 3227943) (lf 3227943)))) (node (node (node (lf 2483101701) (lf 3162479) (lf 9002947946860493013028) (lf 2483101701)) (node (lf 1026919682161262724) (lf 9297978751853001097240) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 114912455598217) (lf 112155286831150) (lf 114912455598217) (lf 114912455598217)) (node (lf 16040927463) (lf 1130533264412213352) (lf 16040927463) (lf 16040927463))) (node (node (lf 7453250302387237781643) (lf 10940022812) (lf 9076897063737167347768) (lf 7453250302387237781643)) (node (lf 101716973740197) (lf 98966515908636) (lf 101716973740197) (lf 101716973740197)) (node (lf 14295916691) (lf 138550679928886) (lf 14295916691) (lf 14295916691)) (node (lf 7852433461) (lf 8707691939896383438856) (lf 7852433461) (lf 7852433461))) (node (node (lf 6641530511650192507012) (lf 954862087988478004) (lf 1153056760107286632) (lf 6641530511650192507012)) (node (lf 3825541145) (lf 6715425577628246376478) (lf 3825541145) (lf 3825541145)) (node (lf 119311441764505) (lf 936833943771676680) (lf 119311441764505) (lf 119311441764505)) (node (lf 3187075) (lf 7674737324360576057356) (lf 3187075) (lf 3187075))) (node (node (lf 119309428007061) (lf 1135030262339436640) (lf 119309428007061) (lf 119309428007061)) (node (lf 1630403) (lf 116553870213160) (lf 1630403) (lf 1630403)) (node (lf 15101321431) (lf 1130533259848810532) (lf 15101321431) (lf 15101321431)) (node (lf 3408183) (lf 7674584207470803320854) (lf 3408183) (lf 3408183)))) (node (node (node (lf 13221666949) (lf 3473789) (lf 1153051257985663012) (lf 13221666949)) (node (lf 31338833174537) (lf 116558433779736) (lf 31338833174537) (lf 31338833174537)) (node (lf 1053954476615417994) (lf 15033172014) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 7449976939) (lf 140754334695542) (lf 7449976939) (lf 7449976939))) (node (node (lf 1215997189164187654) (lf 878300893987373086) (lf 9002983993249698086980) (lf 1215997189164187654)) (node (lf 9002857885867424645268) (lf 1008892084880932892) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 119311307415701) (lf 14227767360) (lf 119311307415701) (lf 119311307415701)) (node (lf 7986896951) (lf 7969930263337716285448) (lf 7986896951) (lf 7986896951))) (node (node (lf 87421443301523) (lf 1335360) (lf 87421443301523) (lf 87421443301523)) (node (lf 352283) (lf 10603724830) (lf 352283) (lf 352283)) (node (lf 761931) (lf 1130512367516958732) (lf 761931) (lf 761931)) (node (lf 3195149) (lf 7969732108252646506510) (lf 3195149) (lf 3195149))) (node (node (lf 1946329101) (lf 6715326495137909162008) (lf 1946329101) (lf 1946329101)) (node (lf 8412634141899923931268) (lf 14362001448) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 827427) (lf 140754334040102) (lf 827427) (lf 827427)) (node (lf 3195205) (lf 8707800033984021921814) (lf 3195205) (lf 3195205)))) (node (node (node (lf 11208302727) (lf 89620398571544) (lf 8707836071577133973542) (lf 11208302727)) (node (lf 11068316684945203691532) (lf 7895918118056491204636) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 121510062301381) (lf 1008905279020466228) (lf 121510062301381) (lf 121510062301381)) (node (lf 7449960495) (lf 7305577260705321746440) (lf 7449960495) (lf 7449960495))) (node (node (lf 1204243) (lf 1008895937332641822) (lf 1153035867104346182) (lf 1204243)) (node (lf 101717107859607) (lf 138548935098396) (lf 101717107859607) (lf 101717107859607)) (node (lf 103367511432038389123694614) (lf 138551887888456) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 7986815033) (lf 9076897037348888281096) (lf 7986815033) (lf 7986815033))) (node (node (lf 7895918115861830975622) (lf 963880282359513160) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 4362575925) (lf 7896161313535881281566) (lf 4362575925) (lf 4362575925)) (node (lf 2056403) (lf 1071941932995690510) (lf 2056403) (lf 2056403)) (node (lf 3440925) (lf 6051207677487115059220) (lf 3440925) (lf 3440925))) (node (node (lf 2080612377) (lf 963853888912687128) (lf 2080612377) (lf 2080612377)) (node (lf 1646665) (lf 112155286831148) (lf 1646665) (lf 1646665)) (node (lf 8929278100447367282850) (lf 1130522266879852612) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3211601) (lf 8707610890496253411364) (lf 3211601) (lf 3211601))))) (node (node (node (node (lf 1138823) (lf 3490145) (lf 7674737337554715590692) (lf 1138823)) (node (lf 1400995) (lf 1134990677302951960) (lf 1400995) (lf 1400995)) (node (lf 57730333745161) (lf 1135024762163740716) (lf 57730333745161) (lf 57730333745161)) (node (lf 15369543845) (lf 1130533262801600592) (lf 15369543845) (lf 15369543845))) (node (node (lf 10268778629) (lf 1134990677303123992) (lf 8707800052675719594040) (lf 10268778629)) (node (lf 31339638579221) (lf 1008892084880769052) (lf 31339638579221) (lf 31339638579221)) (node (lf 14027432137) (lf 963870381587300406) (lf 14027432137) (lf 14027432137)) (node (lf 1153052362330144976) (lf 6789149491433807593480) (lf 1153052362330144976) (lf 1153052362330144976))) (node (node (lf 99516339626131) (lf 123156241842220) (lf 8707908156658962727000) (lf 99516339626131)) (node (lf 31339772715033) (lf 86865713922078) (lf 31339772715033) (lf 31339772715033)) (node (lf 5973401673) (lf 9298167937122211463254) (lf 5973401673) (lf 5973401673)) (node (lf 14020088509751603462204) (lf 1153011673955860492) (lf 14020088509751603462204) (lf 14020088509751603462204))) (node (node (lf 3825410057) (lf 15033172035) (lf 3825410057) (lf 3825410057)) (node (lf 516151) (lf 963869282075574312) (lf 516151) (lf 516151)) (node (lf 16980353237) (lf 1130517865746268182) (lf 16980353237) (lf 16980353237)) (node (lf 3457321) (lf 7674728321559367811092) (lf 3457321) (lf 3457321)))) (node (node (node (lf 4630618117) (lf 3252619) (lf 8707836070477622345764) (lf 4630618117)) (node (lf 88859811084653856798556166) (lf 954846689523925016) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 119311039013001) (lf 123151745286190) (lf 119311039013001) (lf 119311039013001)) (node (lf 16577847527) (lf 140754334580840) (lf 16577847527) (lf 16577847527))) (node (node (lf 9887797112474035109892) (lf 954848888547205148) (lf 7969885260326791331908) (lf 9887797112474035109892)) (node (lf 103916265447589) (lf 819740898383806492) (lf 103916265447589) (lf 103916265447589)) (node (lf 64327403610181) (lf 9298122883533751631926) (lf 64327403610181) (lf 64327403610181)) (node (lf 139104664576181) (lf 7674728314962298044424) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 7822230220957683957892) (lf 1135006070465912884) (lf 1153056760375722092) (lf 7822230220957683957892)) (node (lf 101717040857240) (lf 7822230222052832739358) (lf 101717040857240) (lf 101717040857240)) (node (lf 123709622493385) (lf 1130533257969762312) (lf 123709622493385) (lf 123709622493385)) (node (lf 3326211) (lf 8707836057283482812428) (lf 3326211) (lf 3326211))) (node (node (lf 972878684850667668) (lf 702645107840745496) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 46734412161093) (lf 918844280247222312) (lf 46734412161093) (lf 46734412161093)) (node (lf 1843297) (lf 1130538757407031332) (lf 1843297) (lf 1843297)) (node (lf 3391803) (lf 8781388851895389683734) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1006706695) (lf 3383707) (lf 7969822193439333613606) (lf 1006706695)) (node (lf 57728185999397) (lf 7896161310237346398232) (lf 57728185999397) (lf 57728185999397)) (node (lf 59928551710789) (lf 1008923970718318638) (lf 59928551710789) (lf 59928551710789)) (node (lf 1941613) (lf 7305541231908302716936) (lf 1941613) (lf 1941613))) (node (node (lf 86871016292486) (lf 918823944785068062) (lf 9076843027138708570180) (lf 86871016292486)) (node (lf 65424767508503) (lf 7822320292945868685340) (lf 65424767508503) (lf 65424767508503)) (node (lf 9003002018649834406084) (lf 963886874261880896) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 7986896983) (lf 9076734907762302648328) (lf 7986896983) (lf 7986896983))) (node (node (lf 100615985504407) (lf 117653516083264) (lf 100615985504407) (lf 100615985504407)) (node (lf 1548459) (lf 1134993975837982750) (lf 1548459) (lf 1548459)) (node (lf 778267) (lf 1130531059214909452) (lf 778267) (lf 778267)) (node (lf 3162383) (lf 9076536752677232869390) (lf 3162383) (lf 3162383))) (node (node (lf 990878240020267148) (lf 7822131139562495524888) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 12027736550504451858498) (lf 1008923970718318632) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 1990885) (lf 1130522266074546232) (lf 1990885) (lf 1990885)) (node (lf 3342661) (lf 9003056025554968707094) (lf 3342661) (lf 3342661)))) (node (node (node (lf 13355835527) (lf 89620398735384) (lf 9003056034351061729318) (lf 13355835527)) (node (lf 90673421238057828838834188) (lf 810733698323644444) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 8707854109071898132676) (lf 7822320306140008218676) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 17248936173) (lf 8707529810309797806088) (lf 17248936173) (lf 17248936173))) (node (node (lf 14161191059) (lf 98966985670696) (lf 9003056051943247773766) (lf 14161191059)) (node (lf 105015642742935) (lf 8265105201110486532124) (lf 105015642742935) (lf 105015642742935)) (node (lf 119311441649815) (lf 8265105225299742343240) (lf 119311441649815) (lf 119311441649815)) (node (lf 7852466233) (lf 5534689831825006821388) (lf 7852466233) (lf 7852466233))) (node (node (lf 7896026205551422750854) (lf 13690830915) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 4094074925) (lf 9298167906335885885470) (lf 4094074925) (lf 4094074925)) (node (lf 1810525) (lf 1130493676355878932) (lf 1810525) (lf 1810525)) (node (lf 3359007) (lf 8707538824106122330132) (lf 3359007) (lf 3359007))) (node (node (lf 6509813785) (lf 819738698689380376) (lf 6509813785) (lf 6509813785)) (node (lf 40136939708425) (lf 123151745286188) (lf 40136939708425) (lf 40136939708425)) (node (lf 7047258181) (lf 1130537660042870852) (lf 7047258181) (lf 7047258181)) (node (lf 3391829) (lf 7231952429390097743908) (lf 3391829) (lf 3391829)))))) (node (node (node (node (node (lf 90117) (lf 3424599) (lf 8707691955289546227748) (lf 90117)) (node (lf 6510092313) (lf 963853888912719896) (lf 6510092313) (lf 6510092313)) (node (lf 48933166964745) (lf 963880277192015916) (lf 48933166964745) (lf 48933166964745)) (node (lf 7852564517) (lf 936857584546742342) (lf 7852564517) (lf 7852564517))) (node (node (lf 40133852209159) (lf 918817891968114712) (lf 9076897053841562697766) (lf 40133852209159)) (node (lf 11142328850567594852390) (lf 10469310492) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 8707854109071898083468) (lf 7822338320538517733428) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 2105583) (lf 8559964864919107715080) (lf 2105583) (lf 2105583))) (node (node (lf 29139004497941) (lf 112163272884264) (lf 8707836094666878156880) (lf 29139004497941)) (node (lf 9076626847213796245654) (lf 810734797835272222) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 9076798002144061571222) (lf 7896161338824648720460) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1693418338057388088) (lf 6125057699778824273932) (lf 1693418338057388088) (lf 1693418338057388088))) (node (node (lf 48929945346069) (lf 963882481382768716) (lf 48929945346069) (lf 48929945346069)) (node (lf 8389107741) (lf 117653515894824) (lf 8389107741) (lf 8389107741)) (node (lf 6241820749) (lf 1130517865612050452) (lf 6241820749) (lf 6241820749)) (node (lf 3178789) (lf 7674584206371291693076) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1335435) (lf 3309923) (lf 9002902910864219226148) (lf 1335435)) (node (lf 29140078338053) (lf 98966247473176) (lf 29140078338053) (lf 29140078338053)) (node (lf 119311039013063) (lf 100059853537326) (lf 119311039013063) (lf 119311039013063)) (node (lf 7047274535) (lf 1130531064315183192) (lf 7047274535) (lf 7047274535))) (node (node (lf 1006739467) (lf 810737553593761820) (lf 9002983986652628320312) (lf 1006739467)) (node (lf 64325255864357) (lf 10469359644) (lf 64325255864357) (lf 64325255864357)) (node (lf 15101206729) (lf 8265042165009354391606) (lf 15101206729) (lf 15101206729)) (node (lf 16577880275) (lf 8707610875103090622472) (lf 16577880275) (lf 16577880275))) (node (node (lf 117108525703317) (lf 123151745138723) (lf 9076897081329353392216) (lf 117108525703317)) (node (lf 4362543157) (lf 1008893184392396830) (lf 4362543157) (lf 4362543157)) (node (lf 5973385241) (lf 1130493675550572552) (lf 5973385241) (lf 5973385241)) (node (lf 9335178535360133824700) (lf 7674674273965792755724) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 101715094462613) (lf 963886874261880899) (lf 101715094462613) (lf 101715094462613)) (node (lf 12819284126) (lf 918834384642424872) (lf 12819284126) (lf 12819284126)) (node (lf 1826911) (lf 1130494776941264932) (lf 1826911) (lf 1826911)) (node (lf 3359023) (lf 9076734914359372414996) (lf 3359023) (lf 3359023)))) (node (node (node (lf 10000343173) (lf 3539321) (lf 8707908128071660404772) (lf 10000343173)) (node (lf 126456052375714) (lf 109961363914776) (lf 126456052375714) (lf 126456052375714)) (node (lf 8560262138234951729288) (lf 1135017065582231598) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 15503777959) (lf 140754334613612) (lf 15503777959) (lf 15503777959))) (node (node (lf 13758472325) (lf 1134992876326379548) (lf 8560226106682844512324) (lf 13758472325)) (node (lf 134702591025301) (lf 8264961085922410414108) (lf 134702591025301) (lf 134702591025301)) (node (lf 102762089264516544363790356) (lf 1008916274136809536) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 1135041812513980628) (lf 1153029265873731592) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 47832446984211) (lf 963877534855512118) (lf 47832446984211) (lf 47832446984211)) (node (lf 499763) (lf 100066161770526) (lf 499763) (lf 499763)) (node (lf 8265118743802991411352) (lf 1130538755527983112) (lf 8265118743802991411352) (lf 8265118743802991411352)) (node (lf 3178761) (lf 6051198666989325418510) (lf 3178761) (lf 3178761))) (node (node (lf 221203) (lf 85772107743256) (lf 221203) (lf 221203)) (node (lf 117111747322053) (lf 1135017065582231592) (lf 117111747322053) (lf 117111747322053)) (node (lf 9445746397716005191888) (lf 1130517866820010022) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 3375425) (lf 8560036930209727168534) (lf 3375425) (lf 3375425)))) (node (node (node (lf 2617368583) (lf 3539327) (lf 9002893904764476096550) (lf 2617368583)) (node (lf 10920940896786378440712) (lf 711654506118758428) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 59928551661581) (lf 7822239241346715402292) (lf 59928551661581) (lf 59928551661581)) (node (lf 13429720636300764741676) (lf 6051171642093026263048) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 14026924169) (lf 13087522846) (lf 1153055658179723332) (lf 14026924169)) (node (lf 93696104730989123407855654) (lf 7822338307344378200092) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 65426915254343) (lf 112163608428616) (lf 65426915254343) (lf 65426915254343)) (node (lf 1112522164304265398) (lf 8707908112678497615880) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 100615985488019) (lf 138551552344128) (lf 100615985488019) (lf 100615985488019)) (node (lf 2056383) (lf 7896125284738862252062) (lf 2056383) (lf 2056383)) (node (lf 1810635) (lf 1130494775464869902) (lf 1810635) (lf 1810635)) (node (lf 3195157) (lf 9002902898769591320590) (lf 3195157) (lf 3195157))) (node (node (lf 2080563215) (lf 83565971046424) (lf 2080563215) (lf 2080563215)) (node (lf 127008023060679) (lf 12080021548) (lf 127008023060679) (lf 127008023060679)) (node (lf 1892547) (lf 1130538758749208632) (lf 1892547) (lf 1892547)) (node (lf 3293511) (lf 1153056754604359702) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 286739) (lf 3391835) (lf 1153022670682914852) (lf 286739)) (node (lf 1297089473536032792) (lf 83567179055128) (lf 1297089473536032792) (lf 1297089473536032792)) (node (lf 44535120437257) (lf 954875276826345516) (lf 44535120437257) (lf 44535120437257)) (node (lf 15638241477) (lf 1130533262130511942) (lf 15638241477) (lf 15638241477))) (node (node (lf 9740205152082650513412) (lf 954846689523949592) (lf 8707746009480191049784) (lf 9740205152082650513412)) (node (lf 7717969971) (lf 1134992876326158364) (lf 7717969971) (lf 7717969971)) (node (lf 1513262256791060552) (lf 7896161325630509187124) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 17248919761) (lf 6789140484234552836104) (lf 17248919761) (lf 17248919761))) (node (node (lf 46732801187861) (lf 98966985670700) (lf 8707908152260916215888) (lf 46732801187861)) (node (lf 35737953558581) (lf 918821190502776862) (lf 35737953558581) (lf 35737953558581)) (node (lf 1777753) (lf 9298122895628379537484) (lf 1777753) (lf 1777753)) (node (lf 2056427) (lf 7674584201973245181964) (lf 2056427) (lf 2056427))) (node (node (lf 31337759301641) (lf 14227767363) (lf 31337759301641) (lf 31337759301641)) (node (lf 138551150149788) (lf 376872) (lf 138551150149788) (lf 138551150149788)) (node (lf 6241755165) (lf 1130534358286712852) (lf 6241755165) (lf 6241755165)) (node (lf 3309861) (lf 7969741118750436147220) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1089541) (lf 3309929) (lf 8560226089090658467876) (lf 1089541)) (node (lf 125356406513826) (lf 100065759117336) (lf 125356406513826) (lf 125356406513826)) (node (lf 128106595147913) (lf 963870381587218478) (lf 128106595147913) (lf 128106595147913)) (node (lf 7986798663) (lf 1130538760896692312) (lf 7986798663) (lf 7986798663))) (node (node (lf 13624254603) (lf 107212853215260) (lf 9076843020541638803512) (lf 13624254603)) (node (lf 93091568025198314593337380) (lf 810733699129049116) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 7718232147) (lf 116560447045686) (lf 7718232147) (lf 7718232147)) (node (lf 68727329415221) (lf 7674674271766769500168) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 99516339626117) (lf 98960543318068) (lf 9076861061328427384936) (lf 99516339626117)) (node (lf 35737953443865) (lf 954849988058660894) (lf 35737953443865) (lf 35737953443865)) (node (lf 103971162662587912732344344) (lf 1130511267736879112) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 17249050849) (lf 1153022669072302092) (lf 17249050849) (lf 17249050849))) (node (node (lf 119309428007063) (lf 1135023667417153620) (lf 119309428007063) (lf 119309428007063)) (node (lf 614467) (lf 109955995140136) (lf 614467) (lf 614467)) (node (lf 778327) (lf 936838892849070116) (lf 778327) (lf 778327)) (node (lf 3424565) (lf 6789140491931134230550) (lf 3424565) (lf 3424565)))) (node (node (node (lf 11074117765) (lf 3391869) (lf 1153049058962374692) (lf 11074117765)) (node (lf 31338833174565) (lf 112160387203096) (lf 31338833174565) (lf 31338833174565)) (node (lf 5167996939) (lf 1135019264605519918) (lf 5167996939) (lf 5167996939)) (node (lf 13282128667113555558440) (lf 1130538762775740532) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 1171471) (lf 107212987269150) (lf 1153035866970128452) (lf 1171471)) (node (lf 9002857885867424759956) (lf 10469507100) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 117112149942421) (lf 963882476215304256) (lf 117112149942421) (lf 117112149942421)) (node (lf 1135041811574325428) (lf 8707754990291166740488) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 84023517438318590189256710) (lf 112155286855744) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 516139) (lf 9297978755151535980574) (lf 516139) (lf 516139)) (node (lf 1008925627771322520) (lf 1130494775330652172) (lf 1008925627771322520) (lf 1008925627771322520)) (node (lf 3293449) (lf 7231862345302922264590) (lf 3293449) (lf 3293449))) (node (node (lf 1269907) (lf 711652306692849688) (lf 1269907) (lf 1269907)) (node (lf 117111747289221) (lf 1008918473160097832) (lf 117111747289221) (lf 117111747289221)) (node (lf 1153045214564909264) (lf 1130534359494672422) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3522881) (lf 7674728322658879438870) (lf 3522881) (lf 3522881)))) (node (node (node (lf 4765048839) (lf 734173610880778264) (lf 9002947947960004640806) (lf 4765048839)) (node (lf 7181017131) (lf 7526983236581629083676) (lf 7181017131) (lf 7181017131)) (node (lf 100344827939107644646129676) (lf 918833285130879028) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 16980484301) (lf 6124985639985762959368) (lf 16980484301) (lf 16980484301))) (node (node (lf 1712269) (lf 963859941058854942) (lf 8707800060372300988486) (lf 1712269)) (node (lf 135802102669491) (lf 116558702215196) (lf 135802102669491) (lf 135802102669491)) (node (lf 103367511432038939215151174) (lf 116561655005256) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 7986913369) (lf 9076861008551869251592) (lf 7986913369) (lf 7986913369))) (node (node (lf 118209782210711) (lf 13422362691) (lf 118209782210711) (lf 118209782210711)) (node (lf 2056347) (lf 117658348077086) (lf 2056347) (lf 2056347)) (node (lf 1827019) (lf 1130517865209397262) (lf 1827019) (lf 1827019)) (node (lf 3277079) (lf 9076861011850404134926) (lf 3277079) (lf 3277079))) (node (node (lf 999903581552459926) (lf 900803493189976088) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1035937878814244998) (lf 100059853537324) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1925283) (lf 936856485035114564) (lf 1925283) (lf 1925283)) (node (lf 3457357) (lf 7674593222366639472676) (lf 3457357) (lf 3457357))))) (node (node (node (node (lf 1204357) (lf 3375457) (lf 8560172045895129923620) (lf 1204357)) (node (lf 417827) (lf 954846689523777560) (lf 417827) (lf 417827)) (node (lf 57730333810761) (lf 963886874261880876) (lf 57730333810761) (lf 57730333810761)) (node (lf 15906676901) (lf 140754334302278) (lf 15906676901) (lf 15906676901))) (node (node (lf 10268778631) (lf 1008895936929988632) (lf 9076689898154307928120) (lf 10268778631)) (node (lf 8929043885775664726162) (lf 10469343260) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1513262256791060552) (lf 918834384642506806) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 2105577) (lf 8707601867903835865096) (lf 2105577) (lf 2105577))) (node (node (lf 86321931657363) (lf 1335340) (lf 9003074071839315427408) (lf 86321931657363)) (node (lf 35737953558569) (lf 1008893184392364062) (lf 35737953558569) (lf 35737953558569)) (node (lf 53332287348809) (lf 138553498501216) (lf 53332287348809) (lf 53332287348809)) (node (lf 1711436585663037500) (lf 8781388846397831544844) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 5972893717) (lf 14362001475) (lf 5972893717) (lf 5972893717)) (node (lf 4362592287) (lf 900818886352863272) (lf 4362592287) (lf 4362592287)) (node (lf 16980386013) (lf 140754333892628) (lf 16980386013) (lf 16980386013)) (node (lf 3260711) (lf 9002839851673342902292) (lf 3260711) (lf 3260711)))) (node (node (node (lf 4630585349) (lf 3285391) (lf 9076734923155465437220) (lf 4630585349)) (node (lf 1368103) (lf 900803493190172696) (lf 1368103) (lf 1368103)) (node (lf 128107668906181) (lf 524334) (lf 128107668906181) (lf 128107668906181)) (node (lf 16577798375) (lf 1130534363923857512) (lf 16577798375) (lf 16577798375))) (node (node (lf 1155085) (lf 10469531676) (lf 1153055657374416952) (lf 1155085)) (node (lf 101716973740181) (lf 7896017197248293535772) (lf 101716973740181) (lf 101716973740181)) (node (lf 14430134419) (lf 7896161326730020814902) (lf 14430134419) (lf 14430134419)) (node (lf 68727329300533) (lf 9076626821371245559816) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 7822122132367603810436) (lf 954862082686738484) (lf 9076870070726705397868) (lf 7822122132367603810436)) (node (lf 101717107974297) (lf 810734798640676894) (lf 101717107974297) (lf 101717107974297)) (node (lf 123709622509769) (lf 1130517864806744072) (lf 123709622509769) (lf 123709622509769)) (node (lf 3195139) (lf 7969930265536739541004) (lf 3195139) (lf 3195139))) (node (node (lf 119309428007049) (lf 5829873772398985314328) (lf 119309428007049) (lf 119309428007049)) (node (lf 1663171) (lf 117653516058664) (lf 1663171) (lf 1663171)) (node (lf 15101321375) (lf 1130534359360454692) (lf 15101321375) (lf 15101321375)) (node (lf 3424567) (lf 7969732112650693017622) (lf 3424567) (lf 3424567)))) (node (node (node (lf 13221798021) (lf 3506557) (lf 9076870031144286797860) (lf 13221798021)) (node (lf 57728185999399) (lf 117657945423896) (lf 57728185999399) (lf 57728185999399)) (node (lf 1679437) (lf 16912449582) (lf 1679437) (lf 1679437)) (node (lf 15906726091) (lf 5460866824533992112136) (lf 15906726091) (lf 15906726091))) (node (node (lf 1215997190170861574) (lf 89620801388574) (lf 1153040265016705092) (lf 1215997190170861574)) (node (lf 1499191) (lf 1134992876326354972) (lf 1499191) (lf 1499191)) (node (lf 134704738771093) (lf 14362001472) (lf 134704738771093) (lf 134704738771093)) (node (lf 974935) (lf 8560226073697495678984) (lf 974935) (lf 974935))) (node (node (lf 100615582834835) (lf 548928) (lf 100615582834835) (lf 100615582834835)) (node (lf 11584834534455200006170) (lf 954849988058808350) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 761883) (lf 1130517865075179532) (lf 761883) (lf 761883)) (node (lf 3244301) (lf 8560027918612425900046) (lf 3244301) (lf 3244301))) (node (node (lf 4093878293) (lf 711652308303462424) (lf 4093878293) (lf 4093878293)) (node (lf 8412670170696942895236) (lf 15033172008) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 106994141370981130044981282) (lf 1130511270958104632) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3227973) (lf 9002947939163911618582) (lf 3227973) (lf 3227973)))) (node (node (node (lf 13355786375) (lf 83567380365336) (lf 9076770953051996094502) (lf 13355786375)) (node (lf 11068532865973856059428) (lf 8264852999531353325596) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 130306155323589) (lf 1135006070465888308) (lf 130306155323589) (lf 130306155323589)) (node (lf 7449927727) (lf 7674512142180183867400) (lf 7449927727) (lf 7449927727))) (node (node (lf 1543675923) (lf 1134996726899245086) (lf 8560262136579375169606) (lf 1543675923)) (node (lf 135802102669479) (lf 7896161312436369653788) (lf 135802102669479) (lf 135802102669479)) (node (lf 119311441748167) (lf 7896161336625625464904) (lf 119311441748167) (lf 119311441748167)) (node (lf 7986683961) (lf 1153056753664835592) (lf 7986683961) (lf 7986683961))) (node (node (lf 7896026205551489900690) (lf 963880284506996808) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 4362575917) (lf 8265096195010743402526) (lf 4362575917) (lf 4362575917)) (node (lf 2056395) (lf 1130534357884059662) (lf 2056395) (lf 2056395)) (node (lf 3473693) (lf 6789077440436839301140) (lf 3473693) (lf 3473693))) (node (node (lf 4362330141) (lf 1008889885857480728) (lf 4362330141) (lf 4362330141)) (node (lf 44535120453701) (lf 524332) (lf 44535120453701) (lf 44535120453701)) (node (lf 1876069) (lf 1130531062973005892) (lf 1876069) (lf 1876069)) (node (lf 3244369) (lf 9002758795676143108132) (lf 3244369) (lf 3244369))))) (node (node (node (node (lf 1204359) (lf 3514795) (lf 7969885242734605287460) (lf 1204359)) (node (lf 1466531) (lf 6715425574329711493144) (lf 1466531) (lf 1466531)) (node (lf 114912455614661) (lf 98960341893166) (lf 114912455614661) (lf 114912455614661)) (node (lf 1892455) (lf 1130534362313244752) (lf 1892455) (lf 1892455))) (node (node (lf 13490004101) (lf 734173611149213724) (lf 9076734934150581715000) (lf 13490004101)) (node (lf 29140480991253) (lf 1134992876326191132) (lf 29140480991253) (lf 29140480991253)) (node (lf 15101206733) (lf 1008906378532094006) (lf 15101206733) (lf 15101206733)) (node (lf 7986913395) (lf 7305658325498614562824) (lf 7986913395) (lf 7986913395))) (node (node (lf 117108525670547) (lf 138549404860460) (lf 9003056061838852423768) (lf 117108525670547)) (node (lf 3825655849) (lf 918821190502809630) (lf 3825655849) (lf 3825655849)) (node (lf 5973401625) (lf 1130480481410842632) (lf 5973401625) (lf 5973401625)) (node (lf 141304224719085) (lf 7231871351402665394188) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 5972893705) (lf 15033983072) (lf 5972893705) (lf 5972893705)) (node (lf 4228243487) (lf 1008905279020367912) (lf 4228243487) (lf 4228243487)) (node (lf 14832803997) (lf 1130522263792844822) (lf 14832803997) (lf 14832803997)) (node (lf 3375405) (lf 8560172037099036901396) (lf 3375405) (lf 3375405)))) (node (node (node (lf 2483200005) (lf 3375481) (lf 8781623046772594769956) (lf 2483200005)) (node (lf 88859811120682653817520134) (lf 963853888912883736) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 128107668906121) (lf 138546787123246) (lf 128107668906121) (lf 128107668906121)) (node (lf 16040911047) (lf 1130534364192292972) (lf 16040911047) (lf 16040911047))) (node (node (lf 10537246859) (lf 954870333855924252) (lf 8560181070686570725444) (lf 10537246859)) (node (lf 103916265447573) (lf 7379517370382741323804) (lf 103916265447573) (lf 103916265447573)) (node (lf 48933972254741) (lf 918844280247222336) (lf 48933972254741) (lf 48933972254741)) (node (lf 139104664461525) (lf 7969876220142187741192) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 7822230220957885309060) (lf 1135014320561684532) (lf 1153056760912593012) (lf 7822230220957885309060)) (node (lf 101717040857240) (lf 8264952079822667284510) (lf 101717040857240) (lf 101717040857240)) (node (lf 123709622493337) (lf 1130534357481406472) (lf 123709622493337) (lf 123709622493337)) (node (lf 3449251) (lf 9003074034455920082956) (lf 3449251) (lf 3449251))) (node (node (lf 972878684850667656) (lf 6715317487938654404632) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 97926681115943860034904130) (lf 13422362664) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 6510288977) (lf 140754334023716) (lf 6510288977) (lf 6510288977)) (node (lf 3473723) (lf 9002749780780306956310) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1543577607) (lf 3408255) (lf 8560118003799113007142) (lf 1543577607)) (node (lf 57727112224777) (lf 8265105198911463276568) (lf 57727112224777) (lf 57727112224777)) (node (lf 59928820162629) (lf 1135024762163740718) (lf 59928820162629) (lf 59928820162629)) (node (lf 68726792478765) (lf 7674476113383164837896) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 9597722761) (lf 918821190502998046) (lf 1153049061109858372) (lf 9597722761)) (node (lf 30239992635415) (lf 7896107269240841109532) (lf 30239992635415) (lf 30239992635415)) (node (lf 8117540287063797563540) (lf 1008922871206674496) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 7986667575) (lf 1153035862943596552) (lf 7986667575) (lf 7986667575))) (node (node (lf 118208171548823) (lf 117660831105088) (lf 118208171548823) (lf 118208171548823)) (node (lf 1548443) (lf 109961766567966) (lf 1548443) (lf 1548443)) (node (lf 680011) (lf 1130533258238197772) (lf 680011) (lf 680011)) (node (lf 3211535) (lf 1153011674090078222) (lf 3211535) (lf 3211535))) (node (node (lf 990895282651873428) (lf 7895918115857467949080) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 12027664485213765386246) (lf 4295344172) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 1876163) (lf 1130531062167699512) (lf 1876163) (lf 1876163)) (node (lf 3162439) (lf 9003074039953478221846) (lf 3162439) (lf 3162439)))) (node (node (node (lf 11208417415) (lf 83567380529176) (lf 1153049059096592422) (lf 11208417415)) (node (lf 11068532865973856010252) (lf 819740897712603164) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 8117504253868195217548) (lf 7896107282434980642868) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1958125) (lf 6124994647185017716744) (lf 1958125) (lf 1958125))) (node (node (lf 14161207443) (lf 100066497314856) (lf 9076843028238220197958) (lf 14161207443)) (node (lf 135801968320663) (lf 9298122869240100470812) (lf 135801968320663) (lf 135801968320663)) (node (lf 135804250415255) (lf 9298122893429356281928) (lf 135804250415255) (lf 135804250415255)) (node (lf 7047159865) (lf 6051198665889813790732) (lf 7047159865) (lf 7047159865))) (node (node (lf 1253401) (lf 13691805772) (lf 1253401) (lf 1253401)) (node (lf 4094074909) (lf 98959536521256) (lf 4094074909) (lf 4094074909)) (node (lf 6510321749) (lf 1130494775867523092) (lf 6510321749) (lf 6510321749)) (node (lf 3178785) (lf 6125057704176870785044) (lf 3178785) (lf 3178785))) (node (node (lf 6510092319) (lf 83567179038744) (lf 6510092319) (lf 6510092319)) (node (lf 48933703852103) (lf 138546787123244) (lf 48933703852103) (lf 48933703852103)) (node (lf 7047258149) (lf 1107993268392067099) (lf 7047258149) (lf 7047258149)) (node (lf 3424597) (lf 7305739405685070168100) (lf 3424597) (lf 3424597)))))) (node (node (node (node (node (lf 155653) (lf 3490135) (lf 8781478931584518651940) (lf 155653)) (node (lf 1297071879068287000) (lf 1008889885857513496) (lf 1297071879068287000) (lf 1297071879068287000)) (node (lf 57729259986953) (lf 1008916274136809516) (lf 57729259986953) (lf 57729259986953)) (node (lf 6778560549) (lf 1130517868967493702) (lf 6778560549) (lf 6778560549))) (node (node (lf 40134926082057) (lf 10201096216) (lf 7674728341350577111096) (lf 40134926082057)) (node (lf 3691421747) (lf 954848888546983964) (lf 3691421747) (lf 3691421747)) (node (lf 1712209) (lf 117659824472116) (lf 1712209) (lf 1712209)) (node (lf 1958097) (lf 8707538817509052563464) (lf 1958097) (lf 1958097))) (node (node (lf 46731190542357) (lf 1335336) (lf 9002983999846767853648) (lf 46731190542357)) (node (lf 9076653869361651826838) (lf 819741997224230942) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9076770979996205891734) (lf 8265096220299510841420) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1693417238545760312) (lf 6789140486433576091660) (lf 1693417238545760312) (lf 1693417238545760312))) (node (node (lf 1677910025) (lf 963882476215304259) (lf 1677910025) (lf 1677910025)) (node (lf 12685058205) (lf 123151745122344) (lf 12685058205) (lf 12685058205)) (node (lf 8389369941) (lf 1130522263658627092) (lf 8389369941) (lf 8389369941)) (node (lf 3195173) (lf 7969732111551181389844) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1335443) (lf 3342691) (lf 9076689887159191650340) (lf 1335443)) (node (lf 88255274378863047984037892) (lf 819738699360550936) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 128107132035271) (lf 900819985864507438) (lf 128107132035271) (lf 128107132035271)) (node (lf 7986864231) (lf 1130533263338471512) (lf 7986864231) (lf 7986864231))) (node (node (lf 2885804043) (lf 85766202220572) (lf 9076770962947600744504) (lf 2885804043)) (node (lf 64325255864341) (lf 963856087935991836) (lf 64325255864341) (lf 64325255864341)) (node (lf 1712329) (lf 112162400469046) (lf 1712329) (lf 1712329)) (node (lf 2007157) (lf 9002758780282980319240) (lf 2007157) (lf 2007157))) (node (node (lf 99516071190661) (lf 138546787147822) (lf 1153055659521900632) (lf 99516071190661)) (node (lf 31339638497305) (lf 1134993975837818910) (lf 31339638497305) (lf 31339638497305)) (node (lf 6510288969) (lf 1130494775062216712) (lf 6510288969) (lf 6510288969)) (node (lf 210014640652350) (lf 8560117989505461846028) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 119307280507029) (lf 963886881576763476) (lf 119307280507029) (lf 119307280507029)) (node (lf 1441187619047702584) (lf 12214255656) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 6510338135) (lf 1130504672546062372) (lf 6510338135) (lf 6510338135)) (node (lf 3457327) (lf 8560262109091584475156) (lf 3457327) (lf 3457327)))) (node (node (node (lf 11074084997) (lf 3187075) (lf 8781695104366632828964) (lf 11074084997)) (node (lf 126455045701766) (lf 7896107267041817853976) (lf 126455045701766) (lf 126455045701766)) (node (lf 8560262142083443769480) (lf 13690830894) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 9076870068535266164902) (lf 1130537662861443182) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 13758603405) (lf 1135014318951071772) (lf 8707800059272789360708) (lf 13758603405)) (node (lf 134702322458773) (lf 9297978754052024352796) (lf 134702322458773) (lf 134702322458773)) (node (lf 102762974726248130400632852) (lf 1135017065582231616) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1135041812513980596) (lf 7674737322161552801800) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 47832447049751) (lf 1135007169977540662) (lf 47832447049751) (lf 47832447049751)) (node (lf 499755) (lf 7822239229252087496734) (lf 499755) (lf 499755)) (node (lf 1008925627905638552) (lf 140754333794312) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 3211529) (lf 6051207674188580175886) (lf 3211529) (lf 3211529))) (node (node (lf 221195) (lf 7895909108658213191704) (lf 221195) (lf 221195)) (node (lf 112713432342661) (lf 13690830888) (lf 112713432342661) (lf 112713432342661)) (node (lf 1013431976714764496) (lf 1130522264866586662) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3408193) (lf 9002758787979561713686) (lf 3408193) (lf 3408193)))) (node (node (node (lf 4764852231) (lf 734172511369134104) (lf 9076689888258703278118) (lf 4764852231)) (node (lf 1400875) (lf 6715326497336932417564) (lf 1400875) (lf 1400875)) (node (lf 100344827939109294114947140) (lf 7896026217641687826484) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16980484331) (lf 6124958618387998687240) (lf 16980484331) (lf 16980484331))) (node (node (lf 1712271) (lf 954852741804097566) (lf 1153056757691367492) (lf 1712271)) (node (lf 93696104730989123407855638) (lf 7896125283639350624284) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 48934106488855) (lf 7822338331533634011208) (lf 48934106488855) (lf 48934106488855)) (node (lf 135805122822326) (lf 9003056017858387312648) (lf 135805122822326) (lf 135805122822326))) (node (node (lf 118208171532435) (lf 918844280247222307) (lf 118208171532435) (lf 118208171532435)) (node (lf 1466539) (lf 8265060166213724373022) (lf 1466539) (lf 1466539)) (node (lf 2056413) (lf 1130504671069667342) (lf 2056413) (lf 2056413)) (node (lf 3277077) (lf 9002983963562884136974) (lf 3277077) (lf 3277077))) (node (node (lf 86441664369572064459407374) (lf 810731499300388888) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 118210990497927) (lf 954862082686615596) (lf 118210990497927) (lf 118210990497927)) (node (lf 1892515) (lf 140754334187576) (lf 1892515) (lf 1892515)) (node (lf 3342663) (lf 6789149506826970382372) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3440987) (lf 7305793448880598712356) (lf 77978150488493595035746308)) (node (lf 303139) (lf 900803493190025240) (lf 303139) (lf 303139)) (node (lf 57730333745221) (lf 14227767340) (lf 57730333745221) (lf 57730333745221)) (node (lf 15638241445) (lf 1130534361642156102) (lf 15638241445) (lf 15638241445))) (node (node (lf 79791760605869319544422404) (lf 963859940656201752) (lf 9076680890955053170744) (lf 79791760605869319544422404)) (node (lf 12282405043) (lf 810733698323677212) (lf 12282405043) (lf 12282405043)) (node (lf 184723389907016) (lf 8265105214304626065460) (lf 184723389907016) (lf 184723389907016)) (node (lf 2105581) (lf 7674584199774221926408) (lf 2105581) (lf 2105581))) (node (node (lf 83417800140907063963435012) (lf 10939269164) (lf 9003056057440805912656) (lf 83417800140907063963435012)) (node (lf 31339772813353) (lf 10603528222) (lf 31339772813353) (lf 31339772813353)) (node (lf 53332287348821) (lf 123159530176596) (lf 53332287348821) (lf 53332287348821)) (node (lf 2072701) (lf 7969732107153134878732) (lf 2072701) (lf 2072701))) (node (node (lf 48929945346057) (lf 14228676692) (lf 48929945346057) (lf 48929945346057)) (node (lf 1564735) (lf 123151745138728) (lf 1564735) (lf 1564735)) (node (lf 8389369885) (lf 1098963531162615828) (lf 8389369885) (lf 8389369885)) (node (lf 3162407) (lf 7674674278363839266836) (lf 3162407) (lf 3162407)))) (node (node (node (lf 872488965) (lf 3342697) (lf 8707800041680603316260) (lf 872488965)) (node (lf 125355399856260) (lf 7896026202248525037592) (lf 125355399856260) (lf 125355399856260)) (node (lf 119311039013061) (lf 1008906378532012078) (lf 119311039013061) (lf 119311039013061)) (node (lf 7986798631) (lf 140754334449752) (lf 7986798631) (lf 7986798631))) (node (node (lf 11476787339) (lf 900827138327379996) (lf 1153049060304551992) (lf 11476787339)) (node (lf 93091568025198314593337364) (lf 7379508363183486566428) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14430150867) (lf 117659958689846) (lf 14430150867) (lf 14430150867)) (node (lf 8389566549) (lf 7969822176946659196936) (lf 8389566549) (lf 8389566549))) (node (node (lf 117108525670533) (lf 12080930868) (lf 9076897090125446414440) (lf 117108525670533)) (node (lf 4362543145) (lf 1008893184392413214) (lf 4362543145) (lf 4362543145)) (node (lf 123709622509781) (lf 891797947497889800) (lf 123709622509781) (lf 123709622509781)) (node (lf 17249042656) (lf 7969876222341210996748) (lf 17249042656) (lf 17249042656))) (node (node (lf 101715094446217) (lf 1135024764781297750) (lf 101715094446217) (lf 101715094446217)) (node (lf 680003) (lf 112155286831144) (lf 680003) (lf 680003)) (node (lf 6376054815) (lf 1130522264732368932) (lf 6376054815) (lf 6376054815)) (node (lf 3522869) (lf 7231862349700968775702) (lf 3522869) (lf 3522869)))) (node (node (node (lf 13221601413) (lf 3416479) (lf 8781713118765142343716) (lf 13221601413)) (node (lf 22542605918217) (lf 7822338305145354944536) (lf 22542605918217) (lf 22542605918217)) (node (lf 15772262603) (lf 14227767342) (lf 15772262603) (lf 15772262603)) (node (lf 15638257865) (lf 140753863868443) (lf 15638257865) (lf 15638257865))) (node (node (lf 25840603750411) (lf 810737553727979550) (lf 8560262135479863541828) (lf 25840603750411)) (node (lf 9002839869819446395028) (lf 954848888547180572) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 121510599237829) (lf 1008918473160097856) (lf 121510599237829) (lf 121510599237829)) (node (lf 2023543) (lf 9002902895471056437256) (lf 2023543) (lf 2023543))) (node (node (lf 84023517546404981246148614) (lf 112163272884288) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 516123) (lf 900806791725056030) (lf 516123) (lf 516123)) (node (lf 778333) (lf 1130504670935449612) (lf 778333) (lf 778333)) (node (lf 3326217) (lf 7305649321597894688782) (lf 3326217) (lf 3326217))) (node (node (lf 1269899) (lf 711652306961285144) (lf 1269899) (lf 1269899)) (node (lf 8412670172896167502018) (lf 1135019264605519912) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1153045214430691536) (lf 1130537658029604902) (lf 1153045214430691536) (lf 1153045214430691536)) (node (lf 3547567) (lf 9076680872263355498518) (lf 3547567) (lf 3547567)))) (node (node (node (lf 9597689991) (lf 711652308504789016) (lf 1153035864956862502) (lf 9597689991)) (node (lf 128654337392778) (lf 86871887822876) (lf 128654337392778) (lf 128654337392778)) (node (lf 114912724082885) (lf 12080119860) (lf 114912724082885) (lf 114912724082885)) (node (lf 1135037413930598604) (lf 6789068426640514777096) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 1712265) (lf 963857187447791646) (lf 9002947965552190685254) (lf 1712265)) (node (lf 105015777091751) (lf 117658213859356) (lf 105015777091751) (lf 105015777091751)) (node (lf 103366625961301253300994070) (lf 117661166649416) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 7986913337) (lf 1153051256106614792) (lf 7986913337) (lf 7986913337))) (node (node (lf 118209782145159) (lf 13423370312) (lf 118209782145159) (lf 118209782145159)) (node (lf 9224227824150015983770) (lf 123155906297886) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 2056415) (lf 1130531059349127182) (lf 2056415) (lf 2056415)) (node (lf 3375389) (lf 1153051256509267982) (lf 3375389) (lf 3375389))) (node (node (lf 999903581552459918) (lf 918817891967893528) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 8486466154191170060422) (lf 963870381587218476) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1990851) (lf 1130517868833275972) (lf 1990851) (lf 1990851)) (node (lf 3490125) (lf 7969741127546529169444) (lf 3490125) (lf 3490125))))) (node (node (node (node (lf 1335429) (lf 3408225) (lf 9002893903664964468772) (lf 1335429)) (node (lf 1351843) (lf 963853888912736280) (lf 1351843) (lf 1351843)) (node (lf 48933703852041) (lf 1008922871206674476) (lf 48933703852041) (lf 48933703852041)) (node (lf 16443547845) (lf 1130522267685158992) (lf 16443547845) (lf 16443547845))) (node (node (lf 13490004103) (lf 1008913529116033048) (lf 7969930289725995352120) (lf 13490004103)) (node (lf 1482805) (lf 954848888547016732) (lf 1482805) (lf 1482805)) (node (lf 123709085556937) (lf 12214337590) (lf 123709085556937) (lf 123709085556937)) (node (lf 1908945) (lf 9002749773083725561864) (lf 1908945) (lf 1908945))) (node (node (lf 99516071190675) (lf 548908) (lf 9076861048134287851600) (lf 99516071190675)) (node (lf 35737953558553) (lf 1134993975837786142) (lf 35737953558553) (lf 35737953558553)) (node (lf 6510288983) (lf 8265105231896812109908) (lf 6510288983) (lf 6510288983)) (node (lf 1711436585662906428) (lf 9002749775282748817420) (lf 1711436585662906428) (lf 1711436585662906428))) (node (node (lf 31337759285257) (lf 14362894422) (lf 31337759285257) (lf 31337759285257)) (node (lf 532543) (lf 918833285130780712) (lf 532543) (lf 532543)) (node (lf 15101304989) (lf 1130504671606538262) (lf 15101304989) (lf 15101304989)) (node (lf 3309863) (lf 9076626827968315326484) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1409392645) (lf 3342703) (lf 1153035864822644772) (lf 1409392645)) (node (lf 30239724216359) (lf 918817891968090136) (lf 30239724216359) (lf 30239724216359)) (node (lf 119310502109321) (lf 116553870213166) (lf 119310502109321) (lf 119310502109321)) (node (lf 15638257863) (lf 1130537662458789992) (lf 15638257863) (lf 15638257863))) (node (node (lf 42333143932939) (lf 13087506460) (lf 1153056756886061112) (lf 42333143932939)) (node (lf 134702591025331) (lf 8264952078723155656732) (lf 134702591025331) (lf 134702591025331)) (node (lf 8929188018558074372242) (lf 8265096208204882935862) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 68727329169461) (lf 1153022668803866632) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 7822230220957885309074) (lf 954870335466537012) (lf 1153052362329145452) (lf 7822230220957885309074)) (node (lf 101717040857240) (lf 7527082316872943042590) (lf 101717040857240) (lf 101717040857240)) (node (lf 123709622509721) (lf 1130522262853320712) (lf 123709622509721) (lf 123709622509721)) (node (lf 3219847) (lf 8560226075896518934540) (lf 3219847) (lf 3219847))) (node (node (lf 828746454143238280) (lf 702645107438092312) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1728707) (lf 123151745286184) (lf 1728707) (lf 1728707)) (node (lf 14967038111) (lf 1130537657895387172) (lf 14967038111) (lf 14967038111)) (node (lf 3506487) (lf 8560027923010472411158) (lf 3506487) (lf 3506487)))) (node (node (node (lf 7231862348606289805445) (lf 3539325) (lf 1153052357497307172) (lf 7231862348606289805445)) (node (lf 57727112241161) (lf 123155503644696) (lf 57727112241161) (lf 57727112241161)) (node (lf 44535388921925) (lf 963886874261880878) (lf 44535388921925) (lf 44535388921925)) (node (lf 15906726059) (lf 5534653800828964536328) (lf 15906726059) (lf 15906726059))) (node (node (lf 10671480971) (lf 86865915412510) (lf 8707908145663846449220) (lf 10671480971)) (node (lf 31339772698647) (lf 7527172387765978988572) (lf 31339772698647) (lf 31339772698647)) (node (lf 121510330671253) (lf 15033172032) (lf 121510330671253) (lf 121510330671253)) (node (lf 974903) (lf 8707800026287440527368) (lf 974903) (lf 974903))) (node (node (lf 118207768879251) (lf 1597504) (lf 118207768879251) (lf 118207768879251)) (node (lf 1564861) (lf 963857187447767070) (lf 1564861) (lf 1564861)) (node (lf 778323) (lf 972862741059141644) (lf 778323) (lf 778323)) (node (lf 3260685) (lf 8707601871202370748430) (lf 3260685) (lf 3260685))) (node (node (lf 85837127663780156267462668) (lf 7379409281792660979736) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 8412670172895966150788) (lf 16912449576) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1892581) (lf 1130512370469748792) (lf 1892581) (lf 1892581)) (node (lf 3260741) (lf 9002983967960930648086) (lf 3260741) (lf 3260741)))) (node (node (node (lf 10134610055) (lf 810737553325326360) (lf 1153040263003439142) (lf 10134610055)) (node (lf 11068532857727317475340) (lf 9297870667660967264284) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 114912724033677) (lf 7527172400960118521908) (lf 114912724033677) (lf 114912724033677)) (node (lf 1648378493627318318) (lf 7969660047360073564168) (lf 1648378493627318318) (lf 1648378493627318318))) (node (node (lf 10134659219) (lf 1134993975838007326) (lf 9002983994349209714758) (lf 10134659219)) (node (lf 135802102669463) (lf 8265096193911231774748) (lf 135802102669463) (lf 135802102669463)) (node (lf 122610110881991) (lf 8265096218100487585864) (lf 122610110881991) (lf 122610110881991)) (node (lf 7852597337) (lf 6051171644292049518604) (lf 7852597337) (lf 7852597337))) (node (node (lf 7896026202252887867526) (lf 13690830883) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 4362575901) (lf 9298113863140357341214) (lf 4362575901) (lf 4362575901)) (node (lf 1663131) (lf 1130537656418992142) (lf 1663131) (lf 1663131)) (node (lf 3490077) (lf 7674521155976508391444) (lf 3490077) (lf 3490077))) (node (node (lf 6509813789) (lf 83565971079192) (lf 6509813789) (lf 6509813789)) (node (lf 48933166964805) (lf 116553870213164) (lf 48933166964805) (lf 48933166964805)) (node (lf 7315726437) (lf 1130533261996294212) (lf 7315726437) (lf 7315726437)) (node (lf 3342673) (lf 9076545771971115532324) (lf 3342673) (lf 3342673))))) (node (node (node (node (lf 1335431) (lf 3162467) (lf 8560181053094384680996) (lf 1335431)) (node (lf 1351717) (lf 810731500105793560) (lf 1351717) (lf 1351717)) (node (lf 119310502125765) (lf 900818886352863278) (lf 119310502125765) (lf 119310502125765)) (node (lf 7449944167) (lf 1130537660848177232) (lf 7449944167) (lf 7449944167))) (node (node (lf 110511187370117) (lf 878288799225069596) (lf 1153035866164822072) (lf 110511187370117)) (node (lf 64324987412517) (lf 819740897712652316) (lf 64324987412517) (lf 64324987412517)) (node (lf 15101206733) (lf 1135007169977516086) (lf 15101206733) (lf 15101206733)) (node (lf 16577896691) (lf 7674593206973476683784) (lf 16577896691) (lf 16577896691))) (node (node (lf 117110136283283) (lf 138546787147820) (lf 9076843038133824847960) (lf 117110136283283)) (node (lf 3825655833) (lf 10603560990) (lf 3825655833) (lf 3825655833)) (node (lf 53332287332425) (lf 1130481580922486792) (lf 53332287332425) (lf 53332287332425)) (node (lf 9445872513900345131228) (lf 9076545758776975998988) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 5973155865) (lf 16912769148) (lf 5973155865) (lf 5973155865)) (node (lf 516143) (lf 1135006070465789992) (lf 516143) (lf 516143)) (node (lf 16980353229) (lf 1130531059885998102) (lf 16980353229) (lf 16980353229)) (node (lf 3391789) (lf 7674737328758622568468) (lf 3391789) (lf 3391789)))) (node (node (node (lf 4630683653) (lf 3408249) (lf 9002983975657512042532) (lf 4630683653)) (node (lf 88859811120685952352403462) (lf 1008889885857677336) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 8560262142083443769540) (lf 954873077803057198) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16040911015) (lf 1130537662727225452) (lf 16040911015) (lf 16040911015))) (node (node (lf 13758472331) (lf 963856087936163868) (lf 9002902928456405270596) (lf 13758472331)) (node (lf 134702859493557) (lf 7527091322972686172188) (lf 134702859493557) (lf 134702859493557)) (node (lf 64327403610133) (lf 13422362688) (lf 64327403610133) (lf 64327403610133)) (node (lf 139104664461493) (lf 8560172030501967134728) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 1237015) (lf 100066497396790) (lf 1237015) (lf 1237015)) (node (lf 12416630936) (lf 9297969747952281223198) (lf 12416630936) (lf 12416630936)) (node (lf 119311307448473) (lf 1098953083653939208) (lf 119311307448473) (lf 119311307448473)) (node (lf 3514795) (lf 9076861010750892507148) (lf 3514795) (lf 3514795))) (node (node (lf 972878684850651272) (lf 702645109048705048) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 97926090784102505085681668) (lf 954873077803057192) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 12986944728738600517712) (lf 1130504672680280102) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3506491) (lf 9076536757075279380502) (lf 3506491) (lf 3506491)))) (node (node (node (lf 2617319431) (lf 3441023) (lf 8707691956389057855526) (lf 2617319431)) (node (lf 57728185999369) (lf 9298122867041077215256) (lf 57728185999369) (lf 57728185999369)) (node (lf 44535388872717) (lf 1135030259721961518) (lf 44535388872717) (lf 44535388872717)) (node (lf 68726792429613) (lf 8559919828922833928200) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 1171597) (lf 918841536971112478) (lf 9003074065242245660740) (lf 1171597)) (node (lf 65424633258023) (lf 8265042150715703230492) (lf 65424633258023) (lf 65424633258023)) (node (lf 9003002018649834406036) (lf 1135023662652096576) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 135805928259798) (lf 8560262102494514708488) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 100615582834823) (lf 123156241842240) (lf 100615582834823) (lf 100615582834823)) (node (lf 2056381) (lf 8265042151815214858270) (lf 2056381) (lf 2056381)) (node (lf 12765570287955020955674) (lf 1130534357749841932) (lf 12765570287955020955674) (lf 12765570287955020955674)) (node (lf 3244303) (lf 8560036925811680657422) (lf 3244303) (lf 3244303))) (node (node (lf 990895282651873420) (lf 8264852997332330070040) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 12027736542807803314182) (lf 123151745138732) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1876131) (lf 1130533261190987832) (lf 1876131) (lf 1876131)) (node (lf 3211591) (lf 9076861016248450646038) (lf 3211591) (lf 3211591)))) (node (node (node (lf 13355901063) (lf 107212584779800) (lf 9076861025044543668262) (lf 13355901063)) (node (lf 61026049810471) (lf 85766202261532) (lf 61026049810471) (lf 61026049810471)) (node (lf 8707800064226900869260) (lf 8265042163909842763828) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 17248936169) (lf 6789077433839769534472) (lf 17248936169) (lf 17248936169))) (node (node (lf 7748434236364146507923) (lf 10939269160) (lf 1153049061244076102) (lf 7748434236364146507923)) (node (lf 7010591510958326464662) (lf 9298167905236374257692) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 135804116066455) (lf 9298167929425630068808) (lf 135804116066455) (lf 135804116066455)) (node (lf 1693418338862825560) (lf 9076464693983683182604) (lf 1693418338862825560) (lf 1693418338862825560))) (node (node (lf 1677910037) (lf 954875276826345507) (lf 1677910037) (lf 1677910037)) (node (lf 8389107765) (lf 4295327784) (lf 8389107765) (lf 8389107765)) (node (lf 6510321741) (lf 1130504671472320532) (lf 6510321741) (lf 6510321741)) (node (lf 3211553) (lf 6789140490831622602772) (lf 3211553) (lf 3211553))) (node (node (lf 4362313753) (lf 900803493190008856) (lf 4362313753) (lf 4362313753)) (node (lf 57729796874311) (lf 918844280247222316) (lf 57729796874311) (lf 57729796874311)) (node (lf 7315693637) (lf 1130538759554515012) (lf 7315693637) (lf 7315693637)) (node (lf 3539285) (lf 7674674287159932289060) (lf 3539285) (lf 3539285)))))) (node (node (node (node (node (lf 548871) (lf 3277145) (lf 9002839860469435924516) (lf 548871)) (node (lf 1297089471254331416) (lf 1134990677302935576) (lf 1297089471254331416) (lf 1297089471254331416)) (node (lf 48933703852101) (lf 1135017065582231596) (lf 48933703852101) (lf 48933703852101)) (node (lf 15906709733) (lf 1130522267014070342) (lf 15906709733) (lf 15906709733))) (node (node (lf 9740061028098481635332) (lf 13087473688) (lf 7969876246530466807864) (lf 9740061028098481635332)) (node (lf 7717953587) (lf 963856087935942684) (lf 7717953587) (lf 7717953587)) (node (lf 53331750395977) (lf 123157382692916) (lf 53331750395977) (lf 53331750395977)) (node (lf 17248919785) (lf 9076473698983914684424) (lf 17248919785) (lf 17248919785))) (node (node (lf 46732801155093) (lf 1597480) (lf 9076770976141740277840) (lf 46732801155093)) (node (lf 9076653868811560468630) (lf 86865713889310) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9076798002144061472918) (lf 9298113888429124780108) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2072827) (lf 7231862344203410636812) (lf 2072827) (lf 2072827))) (node (node (lf 3825410071) (lf 1008918477656555596) (lf 3825410071) (lf 3825410071)) (node (lf 16980091061) (lf 138546786959400) (lf 16980091061) (lf 16980091061)) (node (lf 6241820701) (lf 1130531059751780372) (lf 6241820701) (lf 6241820701)) (node (lf 3227941) (lf 8560027921910960783380) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1597587) (lf 3178857) (lf 1153030367264423972) (lf 1597587)) (node (lf 88255274414891845003001860) (lf 7379517368183718068248) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 128107668906183) (lf 918834384642424878) (lf 128107668906183) (lf 128107668906183)) (node (lf 7449927751) (lf 1130534362850115672) (lf 7449927751) (lf 7449927751))) (node (node (lf 9597722763) (lf 89620667170844) (lf 8707908139066776682552) (lf 9597722763)) (node (lf 64324987297813) (lf 1008892084880785436) (lf 64324987297813) (lf 64324987297813)) (node (lf 1843409) (lf 7822338321638029361206) (lf 1843409) (lf 1843409)) (node (lf 8389566579) (lf 1153012773199069192) (lf 8389566579) (lf 8389566579))) (node (node (lf 117108257235077) (lf 819754099167117364) (lf 1153056759033544792) (lf 117108257235077)) (node (lf 3825639465) (lf 86865713938462) (lf 3825639465) (lf 3825639465)) (node (lf 6510288921) (lf 1130504670667014152) (lf 6510288921) (lf 6510288921)) (node (lf 210014640521278) (lf 8707691942095406694412) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 101715094462601) (lf 1135023665269669972) (lf 101715094462601) (lf 101715094462601)) (node (lf 565315) (lf 963870381587218472) (lf 565315) (lf 565315)) (node (lf 794719) (lf 1130512369127571492) (lf 794719) (lf 794719)) (node (lf 3375413) (lf 9076861015148939018260) (lf 3375413) (lf 3375413)))) (node (node (node (lf 13221568645) (lf 3219847) (lf 9003056033251550101540) (lf 13221568645)) (node (lf 1035927981061849222) (lf 8265042148516679974936) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 8560262142083443753096) (lf 954875276826345518) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 1908841) (lf 1130538762373087342) (lf 1908841) (lf 1908841))) (node (node (lf 112710479093893) (lf 89620801224734) (lf 9002947964452679057476) (lf 112710479093893)) (node (lf 6936804533563976614036) (lf 900805692213428252) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 102762974726246480931749908) (lf 13690830912) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 1135041812513849524) (lf 7969885227341442498568) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 47832446984199) (lf 109964249595968) (lf 47832446984199) (lf 47832446984199)) (node (lf 499739) (lf 7896026205547059920926) (lf 499739) (lf 499739)) (node (lf 977398781112287384) (lf 1130481581190922252) (lf 977398781112287384) (lf 977398781112287384)) (node (lf 3227913) (lf 6125057700878335901710) (lf 3227913) (lf 3227913))) (node (node (lf 1286299) (lf 8264843990133075312664) (lf 1286299) (lf 1286299)) (node (lf 117111478853765) (lf 954875276826345512) (lf 117111478853765) (lf 117111478853765)) (node (lf 1153045214564942040) (lf 1130531060959739942) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3440961) (lf 7674674279463350894614) (lf 3440961) (lf 3440961)))) (node (node (node (lf 2617434119) (lf 702645109250031640) (lf 1153030367398641702) (lf 2617434119)) (node (lf 3154485291) (lf 711654507326717980) (lf 3154485291) (lf 3154485291)) (node (lf 100344237589254090412032012) (lf 8264961099116549947444) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 15906726093) (lf 8559928836122088685576) (lf 15906726093) (lf 15906726093))) (node (node (lf 1155209) (lf 954849988058832926) (lf 7969930297422576746566) (lf 1155209)) (node (lf 93696104703966975552176150) (lf 8265060165114212745244) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 65426915254295) (lf 8265060189303468556360) (lf 65426915254295) (lf 65426915254295)) (node (lf 1112522164304265398) (lf 9076842994153359736840) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 100615985488007) (lf 13422362659) (lf 100615985488007) (lf 100615985488007)) (node (lf 2056371) (lf 9298077834343338311710) (lf 2056371) (lf 2056371)) (node (lf 1810587) (lf 1130511268139532302) (lf 1810587) (lf 1810587)) (node (lf 3162391) (lf 8707908115977032499214) (lf 3162391) (lf 3162391))) (node (node (lf 855771350710796430) (lf 819738698689347608) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1035945575462789314) (lf 1008905279020367916) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 1990891) (lf 891820488761327684) (lf 1990891) (lf 1990891)) (node (lf 3391821) (lf 7231871364596804927524) (lf 3391821) (lf 3391821))))) (node (node (node (node (lf 1106053) (lf 3490139) (lf 7674728330355460833316) (lf 1106053)) (node (lf 319523) (lf 918817891967942680) (lf 319523) (lf 319523)) (node (lf 48933166948361) (lf 14362001452) (lf 48933166948361) (lf 48933166948361)) (node (lf 16443613413) (lf 1130537660177088582) (lf 16443613413) (lf 16443613413))) (node (node (lf 9740205152083657170950) (lf 963853888912908312) (lf 1153029269094957112) (lf 9740205152083657170950)) (node (lf 12148170899) (lf 85766202294300) (lf 12148170899) (lf 12148170899)) (node (lf 184724396580940) (lf 9298122882434240004148) (lf 184724396580940) (lf 184724396580940)) (node (lf 1941713) (lf 7969732104954111623176) (lf 1941713) (lf 1941713))) (node (node (lf 83418980732527781374738436) (lf 4496818220) (lf 9076843033735778336848) (lf 83418980732527781374738436)) (node (lf 31339772813337) (lf 954849988058611742) (lf 31339772813337) (lf 31339772813337)) (node (lf 5973401685) (lf 123159664394326) (lf 5973401685) (lf 5973401685)) (node (lf 68727329366109) (lf 8560027917512914272268) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1677893641) (lf 14362001443) (lf 1677893641) (lf 1677893641)) (node (lf 4362592311) (lf 819754091852234792) (lf 4362592311) (lf 4362592311)) (node (lf 15101305045) (lf 1130537656821645332) (lf 15101305045) (lf 15101305045)) (node (lf 3211559) (lf 7969822183543728963604) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1409359877) (lf 3244397) (lf 8781587017975575740452) (lf 1409359877)) (node (lf 1026919682161262724) (lf 8264961083723387158552) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 128107132035269) (lf 109955995140142) (lf 128107132035269) (lf 128107132035269)) (node (lf 6912794663) (lf 1062977062656868379) (lf 6912794663) (lf 6912794663))) (node (node (lf 13624270987) (lf 918820090991370268) (lf 9076861034940148318264) (lf 13624270987)) (node (lf 93091568025198314593222676) (lf 7527082315773431414812) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 16309199059) (lf 123157516910646) (lf 16309199059) (lf 16309199059)) (node (lf 8389566517) (lf 8560117987306438590472) (lf 8389566517) (lf 8389566517))) (node (node (lf 117110136348821) (lf 13087703092) (lf 1153055660595642472) (lf 117110136348821)) (node (lf 4362543129) (lf 1134993975837835294) (lf 4362543129) (lf 4362543129)) (node (lf 119311441764553) (lf 1130512367248523272) (lf 119311441764553) (lf 119311441764553)) (node (lf 3162371) (lf 1153029266142167052) (lf 3162371) (lf 3162371))) (node (node (lf 119307280490633) (lf 1135024762163740739) (lf 119307280490633) (lf 119307280490633)) (node (lf 1614019) (lf 524328) (lf 1614019) (lf 1614019)) (node (lf 778271) (lf 1130531060825522212) (lf 778271) (lf 778271)) (node (lf 3359031) (lf 7305649325995941199894) (lf 3359031) (lf 3359031)))) (node (node (node (lf 11074183301) (lf 3441021) (lf 9076861023945032040484) (lf 11074183301)) (node (lf 57727112241189) (lf 9298077831044803428376) (lf 57727112241189) (lf 57727112241189)) (node (lf 13758980235) (lf 14362001454) (lf 13758980235) (lf 13758980235)) (node (lf 128108541542600) (lf 140754334679156) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 1215988393071165446) (lf 810734798842003486) (lf 8707836088069808390212) (lf 1215988393071165446)) (node (lf 9002857884217955877012) (lf 963856087936139292) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 134704738771141) (lf 1135019264605519936) (lf 134704738771141) (lf 134704738771141)) (node (lf 7986896983) (lf 1153030365385375752) (lf 7986896983) (lf 7986896983))) (node (node (lf 84023517546408279781031942) (lf 524323) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 417835) (lf 918821190502973470) (lf 417835) (lf 417835)) (node (lf 761939) (lf 1130511268005314572) (lf 761939) (lf 761939)) (node (lf 3178765) (lf 7674584203072756809742) (lf 3178765) (lf 3178765))) (node (node (lf 1286173) (lf 6641539518842936737816) (lf 1286173) (lf 1286173)) (node (lf 7822338331541218279556) (lf 14227767336) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 843877) (lf 1130538757541249062) (lf 843877) (lf 843877)) (node (lf 3178821) (lf 9002902903167637831702) (lf 3178821) (lf 3178821)))) (node (node (node (lf 10134560903) (lf 878288798956634136) (lf 8560262118987189125158) (lf 10134560903)) (node (lf 59926403915789) (lf 7822131141761518780444) (lf 59926403915789) (lf 59926403915789)) (node (lf 130305886871693) (lf 954862082686713908) (lf 130305886871693) (lf 130305886871693)) (node (lf 1957999) (lf 7231790284410349322248) (lf 1957999) (lf 1957999))) (node (node (lf 114358739894408) (lf 963877533244899358) (lf 9076734941847163109446) (lf 114358739894408)) (node (lf 135802505339063) (lf 123155772080156) (lf 135802505339063) (lf 135802505339063)) (node (lf 103367511432038939215151126) (lf 123158724870216) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 7986815065) (lf 1153052355618258952) (lf 7986815065) (lf 7986815065))) (node (node (lf 6715326495144419672198) (lf 954873085252239432) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1548349) (lf 138549069316126) (lf 1548349) (lf 1548349)) (node (lf 1728715) (lf 1130533258372415502) (lf 1728715) (lf 1728715)) (node (lf 3391773) (lf 9076897040647423164430) (lf 3391773) (lf 3391773))) (node (node (lf 8191210140077751713934) (lf 10200875032) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1035945575395639430) (lf 1008906378532012076) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1990819) (lf 972885277557686299) (lf 1990819) (lf 1990819)) (node (lf 3178833) (lf 8560036937906308562980) (lf 3178833) (lf 3178833))))) (node (node (node (node (lf 1597573) (lf 3440993) (lf 9076680879959936892964) (lf 1597573)) (node (lf 1368227) (lf 1008889885857529880) (lf 1368227) (lf 1368227)) (node (lf 57729796874249) (lf 1008923970718318636) (lf 57729796874249) (lf 57729796874249)) (node (lf 16443547813) (lf 1130531063778312272) (lf 16443547813) (lf 16443547813))) (node (node (lf 110511187370119) (lf 1134996726496591896) (lf 8560226100085774745656) (lf 110511187370119)) (node (lf 31339638579237) (lf 963856087935975452) (lf 31339638579237) (lf 31339638579237)) (node (lf 14027432137) (lf 954863182198341686) (lf 14027432137) (lf 14027432137)) (node (lf 2105553) (lf 1153011673687425032) (lf 2105553) (lf 2105553))) (node (node (lf 117108257235091) (lf 116553870237740) (lf 1153055658985029712) (lf 117108257235091)) (node (lf 4362543159) (lf 810734797835304990) (lf 4362543159) (lf 4362543159)) (node (lf 53332287348761) (lf 9298122900026426048596) (lf 53332287348761) (lf 53332287348761)) (node (lf 1711436585126035516) (lf 9076536751577721241612) (lf 1711436585126035516) (lf 1711436585126035516))) (node (node (lf 48929945329673) (lf 15033720928) (lf 48929945329673) (lf 48929945329673)) (node (lf 4228309039) (lf 954862082686615592) (lf 4228309039) (lf 4228309039)) (node (lf 14832804045) (lf 1130511268676403222) (lf 14832804045) (lf 14832804045)) (node (lf 3326247) (lf 7305793440084505690132) (lf 3326247) (lf 3326247)))) (node (node (node (lf 2483134469) (lf 3482023) (lf 8560262117887677497380) (lf 2483134469)) (node (lf 56628003282983) (lf 10201071640) (lf 56628003282983) (lf 56628003282983)) (node (lf 128106595131529) (lf 117653516058670) (lf 128106595131529) (lf 128106595131529)) (node (lf 15638257831) (lf 1130538761970434152) (lf 15638257831) (lf 15638257831))) (node (node (lf 42334217805837) (lf 954852741669879836) (lf 7674737355146901635140) (lf 42334217805837)) (node (lf 134702322573461) (lf 9297969746852769595420) (lf 134702322573461) (lf 134702322573461)) (node (lf 1744981) (lf 8265105215404137693238) (lf 1744981) (lf 1744981)) (node (lf 139104664576213) (lf 7305793433487435923464) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 7822230218758660702340) (lf 1135006073083625524) (lf 9076897092324469669996) (lf 7822230218758660702340)) (node (lf 12416630964) (lf 98966650126366) (lf 12416630964) (lf 12416630964)) (node (lf 119311441666201) (lf 1130531058946473992) (lf 119311441666201) (lf 119311441666201)) (node (lf 3260675) (lf 1153035863212032012) (lf 3260675) (lf 3260675))) (node (node (lf 972861642219094152) (lf 702645107706527768) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 1613893) (lf 138546787123240) (lf 1613893) (lf 1613893)) (node (lf 123160269340830) (lf 1107975676205760539) (lf 123160269340830) (lf 123160269340830)) (node (lf 3359035) (lf 8707601875600417259542) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1105927) (lf 3359103) (lf 7674674288259443916838) (lf 1105927)) (node (lf 31338833158153) (lf 138548666662936) (lf 31338833158153) (lf 31338833158153)) (node (lf 44535388921869) (lf 1008922871206674478) (lf 44535388921869) (lf 44535388921869)) (node (lf 15772246187) (lf 6789032397843495747592) (lf 15772246187) (lf 15772246187))) (node (node (lf 10671480967) (lf 107212987432990) (lf 9003056050843736145988) (lf 10671480967)) (node (lf 65424767508519) (lf 109961632350236) (lf 65424767508519) (lf 65424767508519)) (node (lf 134704470204565) (lf 16912449600) (lf 134704470204565) (lf 134704470204565)) (node (lf 7986667575) (lf 9002947931467330224136) (lf 7986667575) (lf 7986667575))) (node (node (lf 87421443301511) (lf 116553870237760) (lf 87421443301511) (lf 87421443301511)) (node (lf 1548467) (lf 1008893184392560670) (lf 1548467) (lf 1548467)) (node (lf 778315) (lf 1130522263121756172) (lf 778315) (lf 778315)) (node (lf 3326221) (lf 9002749776382260445198) (lf 3326221) (lf 3326221))) (node (node (lf 846763051944411276) (lf 86871619387416) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1630279) (lf 1135023662652096552) (lf 1630279) (lf 1630279)) (node (lf 1925349) (lf 1130517868027969592) (lf 1925349) (lf 1925349)) (node (lf 3293509) (lf 9076770944255903072278) (lf 3293509) (lf 3293509)))) (node (node (node (lf 11208351879) (lf 819744752580083736) (lf 8707908129171172032550) (lf 11208351879)) (node (lf 11068532865973856059404) (lf 85764994301980) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 130305886822541) (lf 109963242962996) (lf 130305886822541) (lf 130305886822541)) (node (lf 16040935654) (lf 8559955857719852957704) (lf 16040935654) (lf 16040935654))) (node (node (lf 12013707411) (lf 1135014319085289502) (lf 1153040265150922822) (lf 12013707411)) (node (lf 100617327796375) (lf 9298113862040845713436) (lf 100617327796375) (lf 100617327796375)) (node (lf 135804250415303) (lf 9298113886230101524552) (lf 135804250415303) (lf 135804250415303)) (node (lf 7852597305) (lf 1152999579327774732) (lf 7852597305) (lf 7852597305))) (node (node (lf 7896026205551489900678) (lf 13691543628) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 8389140541) (lf 9298122870339612098590) (lf 8389140541) (lf 8389140541)) (node (lf 9224371956932425629850) (lf 140754333843470) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3522845) (lf 8559964871516177481748) (lf 3522845) (lf 3522845))) (node (node (lf 4362330137) (lf 810731499300421656) (lf 4362330137) (lf 4362330137)) (node (lf 57729259987013) (lf 117653516058668) (lf 57729259987013) (lf 57729259987013)) (node (lf 7852597349) (lf 1130534361507938372) (lf 7852597349) (lf 7852597349)) (node (lf 3375445) (lf 1153012775078117412) (lf 3375445) (lf 3375445))))) (node (node (node (node (lf 1597575) (lf 3195235) (lf 8707755005684329529380) (lf 1597575)) (node (lf 29140078370853) (lf 7379508360984463310872) (lf 29140078370853) (lf 29140078370853)) (node (lf 128106595147973) (lf 12080021550) (lf 128106595147973) (lf 128106595147973)) (node (lf 7986815079) (lf 1130538760359821392) (lf 7986815079) (lf 7986815079))) (node (node (lf 13490135177) (lf 89620666974236) (lf 8560262128882793775160) (lf 13490135177)) (node (lf 64324987412501) (lf 85766202310684) (lf 64324987412501) (lf 64324987412501)) (node (lf 1712333) (lf 109963377180726) (lf 1712333) (lf 1712333)) (node (lf 16443662547) (lf 7969741112153366380552) (lf 16443662547) (lf 16443662547))) (node (node (lf 86321931657349) (lf 10939269166) (lf 9003074076237361938520) (lf 86321931657349)) (node (lf 35737953542185) (lf 954849988058644510) (lf 35737953542185) (lf 35737953542185)) (node (lf 6510288981) (lf 1130484879457419272) (lf 6510288981) (lf 6510288981)) (node (lf 9445872513900345000124) (lf 1153012773467504652) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 48932092846089) (lf 16912449603) (lf 48932092846089) (lf 48932092846089)) (node (lf 516127) (lf 100059853537320) (lf 516127) (lf 516127)) (node (lf 14832738461) (lf 1130534358420930582) (lf 14832738461) (lf 14832738461)) (node (lf 3440941) (lf 8560181044298291658772) (lf 3440941) (lf 3440941)))) (node (node (node (lf 4630814725) (lf 3424633) (lf 9076770951952484466724) (lf 4630814725)) (node (lf 127005875298439) (lf 1134990677303099416) (lf 127005875298439) (lf 127005875298439)) (node (lf 7969930299079227113608) (lf 963880277192015918) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16577781959) (lf 1108015261108060268) (lf 16577781959) (lf 16577781959))) (node (node (lf 112710479093899) (lf 963877533110681628) (lf 1153030369411907652) (lf 112710479093899)) (node (lf 101716973625493) (lf 100066027552796) (lf 101716973625493) (lf 101716973625493)) (node (lf 64327135043605) (lf 954873077803057216) (lf 64327135043605) (lf 64327135043605)) (node (lf 139104664330421) (lf 8707745983091911983112) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 47830836387863) (lf 100060054945846) (lf 47830836387863) (lf 47830836387863)) (node (lf 12416614552) (lf 819741997895434270) (lf 12416614552) (lf 12416614552)) (node (lf 123709622395033) (lf 1130537656016338952) (lf 123709622395033) (lf 123709622395033)) (node (lf 3547567) (lf 1153051256375050252) (lf 3547567) (lf 3547567))) (node (node (lf 237595) (lf 7379400274593406222360) (lf 237595) (lf 237595)) (node (lf 97926681079912863791333380) (lf 963880277192015912) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 141302345490649) (lf 1130511269750145062) (lf 141302345490649) (lf 141302345490649)) (node (lf 3522875) (lf 1153011674626949142) (lf 3522875) (lf 3522875)))) (node (node (node (lf 4764803079) (lf 3473791) (lf 1153022670817132582) (lf 4764803079)) (node (lf 10920724715757726105608) (lf 711654505716105244) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 59929625501773) (lf 819754092523339828) (lf 59929625501773) (lf 59929625501773)) (node (lf 59930162339885) (lf 9076428662987640897544) (lf 59930162339885) (lf 59930162339885))) (node (node (lf 14026924173) (lf 10940039198) (lf 9076861041537218084932) (lf 14026924173)) (node (lf 34638307581975) (lf 9298059818845317169180) (lf 34638307581975) (lf 34638307581975)) (node (lf 9003002017000365523092) (lf 1008923970718318656) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 135805928259766) (lf 8707836055084459556872) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 118207768879239) (lf 138549404860480) (lf 118207768879239) (lf 118207768879239)) (node (lf 1564851) (lf 112160789856286) (lf 1564851) (lf 1564851)) (node (lf 1827037) (lf 1130537656284774412) (lf 1827037) (lf 1827037)) (node (lf 3260687) (lf 7674728318260832927758) (lf 3260687) (lf 3260687))) (node (node (lf 8117414155484147122316) (lf 9297870665461944008728) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 98531217821732469624815622) (lf 98960341893164) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1925351) (lf 1130534360702631992) (lf 1925351) (lf 1925351)) (node (lf 3227975) (lf 9003083047152732979222) (lf 3227975) (lf 3227975)))) (node (node (node (lf 13356032135) (lf 900827138058944536) (lf 1153051258119880742) (lf 13356032135)) (node (lf 61026049777679) (lf 900805692213231644) (lf 61026049777679) (lf 61026049777679)) (node (lf 8707854109071898132620) (lf 9298059832039456702516) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1958121) (lf 7305586267904576503816) (lf 1958121) (lf 1958121))) (node (node (lf 1220629) (lf 109962102112296) (lf 9076861042636729712710) (lf 1220629)) (node (lf 9076653869361651925158) (lf 86864371712030) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9076798002144061571270) (lf 117661435084876) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1693418338862694456) (lf 6051207673089068548108) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 13745439023113) (lf 954875276826345539) (lf 13745439023113) (lf 13745439023113)) (node (lf 4094009373) (lf 109955994976296) (lf 4094009373) (lf 4094009373)) (node (lf 8389402717) (lf 1130511268542185492) (lf 8389402717) (lf 8389402717)) (node (lf 3244321) (lf 7231862348601457147924) (lf 3244321) (lf 3244321))) (node (node (lf 6509797401) (lf 10200907800) (lf 6509797401) (lf 6509797401)) (node (lf 44535120453641) (lf 13422362668) (lf 44535120453641) (lf 44535120453641)) (node (lf 7315693605) (lf 140750642249755) (lf 7315693605) (lf 7315693605)) (node (lf 3359063) (lf 7969822192339821985828) (lf 3359063) (lf 3359063)))))))
set_option maxRecDepth 524288 in
private def p31568 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1a7438d86c2a0574ad4815520da41a1f4295bc0330a0d4ad63499034a56740c4958c69d0db94aa602892a8a55b1b2425b84cf25594abe107862f0475474e31b91d2a55b0f0480752ab89f61b82954c43307a5481690283dea54f1f8c94a8238a54b0ea431584e307bd4a8e007801f2543185426783d2a53f0954311818d253b023494dc74d0f8220b43255299a3221f72944d2890f2d4a5e007801b09a60b0c09b529590221e52949c17b036606b48148f8309ca03cc0a552918ad611e2947c7cf108a1f6c910528d87ee192a945c74d25131f043f29220a50f179c33b5285a3da209a941c5e70d85141e1d3860109720f02282c5050ad2141a940c07f235549fe25d83c0a4fb0e9c03483f709d249ee936926f029949e630a84cf23f145461d79150a4ef016c0a68005011949d60c2808ca4e70b8492c52718df61bd47fe82c32061052e1d483df029649be92a87e0a4db18ac27483dea4d70234934c8110e95499e0d4926580de0282182c63f00e60fb2181c30306be0c12931c06103c6052a930c6090c9d497e03080a3001949661079258a4bb20e43ae525b89f20fb20b7c013001e05ba92cc62300ce08ea92bc3b107cd4956419876a85a301e41f542cd85a20d5c16652538b1e49462d885c4a31f01fc8c7524f82b616d4281524d8246166c26e524b89ee0f9a5efc17718e60e045ef417786ee0dc41b98be882e705dc00d8172a48f0c7c9235249842a012c114524786620cb450e46cb8b1e14e42e246c78d9617643635245804202fc8ac52438b261284920c72b0b9148fe13b923d90a21e8641b87a0a4771abc3588cdc8463186411844cb899615da91cc69d0d8948de34e835b8c2a1b120f6c35b06aa16cc0f6424987420922918c0f502e10896106803704de0892372c7070e591b8637085e10dc903ee0e480fb0aed173608d92308b9717342af85ca8f7f218c1a987cd0f7d48d6172885d0f6721043d95233875e18541ea859b09ae44f2918c59b227948be36f86dd05f61402916c2f50a0148ae0e381dca45316cc2e25205a40a023a903c05f240d489e16b823aa44b00742f852238c5e48861d483dca43f00b401b8e94a43b0ebc1e8801108a1448e89186f70dea4292891d0b10df6448a90dc3a900d60f7a90cc2cf067d485e37686eb213d48560288132a427083c0c282e1010e08ec908d14f0e85483e31e8071048948364238744a417453c4135209a3da1fba903c3a907ba022c902c7db108a1d0a42bc85710b21fda901c41707fa34ba900cde10542363a8ffc6ad1b1d47f626091fb909e1fee42087faa3f30ebc21a804707a51a8e2f887090d4615da8fbc3a9041e1e343ed823b0dae0f7a8fac391074947ce427883f8dfe1cee39d883ea3e30ddc38951ef874e0efa1ecc3a907b147b642287daa3d7083411251e9958e29a40fb89be9ee7063c0c281991ee5479638491e4a3cf0e9c2fc8409077d479634f8576a3c703d409951538742454a35dc597078611ea35bc6bb0d6e17c28f0c3810cc21c5a0f5c1c903d51c862bd851d0b7904ee2ce8720826b04d4009813aa3bf0024002845d0171477610a80450c2e0b0411751db80a20f3a8ecc00d0e6b1cd439943ef80fa0fba8ebd14310250fbe1d884fd0c7e0fba8eac60b0799474e10b91d2a36b0ec48da51d385e2091a8e8c4d30a89473e27b83eca39b085c31b8244a3970bec8de51c98c7e1a7417a86e2a38f0a3417f51c580a204da883d107212a425c377909aa20f441c88086f3221d441e37d86f1220d470e07a8174a3730ec48dc4d73908e1d8a418c845106135c66b98d710aed470630c805307a146fe40887d68f0b211c3c251bd8d3a1b8a8ddc295067146e627c842307d1109621291b78c6a46ba8dac4f908460fb28d9c4f70dc5073601480b1839a02c2403c833100d46c61d883e8a35f0ec41f551ab876246aa8d6c02102f146ae32183eaa353190412351a7842e092224ac4950b894696096811b0051049e08b81270051076e2cd81daa347165c26d51a18c7e467e1d883eea33b0ec432183ee8ea720e43a9519b8faa46664198764905f20e441751978b26165457447ad8b2211ea39fc73f0f5946562c9838723271c1c3905191908e1f428c7c643048d1ffe42c87fe8f3b21343ce518d909620528c5c7ff10b22122402c81b1009200e39d88028f6b201440d87b4a30f071c8c3518982b606ea8c3c5a1230546163e888471051460e1c481dca3030e541ce8c2ea2ff1abc1be8714a2fb1eac420884ea2f7215c42c87a6a2f3175436f51778c721b7a8bad143109145ce42d884b22df0dec8b751718432086c1b647418e821ebc172516f8b1a1abc38a476f909a1dba8b6d15d074945ae1bb8373180d03ee07d81eaa2d31f143d4c84d0f51459e1d983b50aed459614282aca2c7143c25484c4a2c312a4277515f86461abc1d2871322bb212c3e2515b870a048489e515983ba07641c28136a2af163438a5155825206f28a9c1c902b207aa8a8c61507a5453e422878ca29b218c40ec3a50f971cfc3e547318e6220742e947a5906e1e928a5c5af0e511e8e42c87a2a29303d40145147839207b28a2c4ad09b9212e426884a8ef321643bc514390b2215a8a0c85710b21f0a39ec73d0ee944fe2f385d70712168489e81db0e46048436441db838e048c0ed513d838e076a226c44d08f1) (ReplayFast.packedGroup 6 0x101420c900f203240a41d783d300ae017402d8feb1f62190c92d43d39d1a40ac1e08411201e0ebc20c9029080a40641f8874909a201441e985d50c2a40c41f384f726491d26746902b0782104480784192052101480c83f10e9213e41d793328e933a347c1802f20560f0420c9029080a40641f88fb101e605fc3a484e109ee40cc8c1814d0ed620cc3c9925925023faa3a4d02b1d1a0f0420c9029080a4064208900f07e21e3481987f900fe3fac3a492728ff340ac74683c1080a40641f88411201e0ebc1f4478d875e18fc92547498f1a21143a1808687bb21343fc43c19d1a45dc7f5805d22ee3fac1e092bb07ba27c48148e8d09c240ac37786f5206640c481a84fd1f621d247c192bf201e17e4019929ea2ef0f0495d89f1231e40a23a4c18d0d3a40ac01793390e9203cc3a2874d05a6211c3e091770fa21d8c416902f0c3a1d2c80791bd205a17d432551bd8c2a4ad438d84b7246e0a54088474b874e17e493f43c1a5760f7427089f120523a3481590190752188402f83df0fba1f6c42388450fa21d0c37a903126723e0c81586ef20664afc80785f90066023429183c087bb4aec4f890291d1a40ac37786f5206640c434e92bd1fd6188c02e874b1f620bd48de91770c7e40bc80c92a707523d3c03a91c31f060f7499c474ba0561bbc81986f520624af47f5805d031a1d2c99c808d1f0600cc95f900e8e9740ac95e8feb0c461d343a587c110221f943ca925905a646f431f901907524cda95ec64105e646f295dc9f124ef4cd481451f780fa467226ac07f2339132e26a84caa3070b4c17092ef1fd527c68158e8d230613844f884f7206613e47d892b31fd649cc170878d0f26211441987430ed6061493b518393e23a348fb932d23054a86107827f0471460e95092c71f6247dc746902b1b564aec81986e9206a40c498b81ab01ea134c1618545026e04d436385c10092460a95dd2a113e24b1c7d8807d23ee3a3417a92bb26814a864f892c71f6201f48fb81ab1d1a40ac3a2874d0e964af442387c110223fac3e8882d0f2a083c311823b05a6470c0ba8f83002600bc97d9033076240ac37490312686403c20e92a0a68740ac990c5f90c954bee03e91c31f0640ac31f9311237a1074818900f0bee12fc969c3a707814b1e74692c7030a4d02963d02b0e9620443ca92bd1fd649cc9909258a57b27c4959c21700fe190c12251f7a3ee3ff2945c20f047547de8fb89f0a40b083c31192d2a3ef40ac37890330c7e4aca4f8ce8d2032017c945902b0c420ea44f884e107be1f6c422874323ee1f8c4088795240a13ec9a090330dd240c498f8feb041e08ec16992bd067148167d88e8d203227c42708185205618841d48e8d00be48128fbc17b03624b1a4f8d019251627c47d881ab25f640cc746805f2056188432386e920624c7c7f591f7108a1d0c9a0818f1f060b0c07a84d30a8e4714220531f85e20cf24f8d2fb206640649458e8d00be0ea493684e90fb621143a18185011a27c401781b11f054bee80c928b25f60bd437052bba3864aea953c20f258a09fc95352fba0324a2c97d8feb1f623a340c28fb1268240ac3a588110f2a4c7c92c528b9d1a017c9458ffd1d1a06649a0c08f1d194a2e815862125150f763a687c10fca0f72371c2fb0dc54cfe03d91a9842e0bec8d446e3a0561bdc371869d20614ace81586f725654cf699d902aa66b4cd4815474980b64ce43a49314a657085c995518fa056085c8c782f326771bbc8195339805e065c046533789ca0f7a99ac6fb1ff94cce03e83e8a66313440d88546a65f1bdc818532d80ba4cb410b8feaa65b017402d8feb1f624cae178918ea65302ac2bb532780f2467a992c6e920654c8e17a92aaa6434c7c81952bf8d3a185495f531f85a61b82123c641048d4c6e815862107520f7c270931aa63b1bc4819531ba0561bdc378903120661a7498cc6410db94c5e7c1802f031e023298ac0f303060532982c1ad26094c4e1f891aea59301f49645311876201f427e83eca61f18d41f5c3b100e60faa986c1e102e14c2e05c827f0e9e03443acc8450eb14c2601080d8a60f06bc982c04301414c0e2678546906b19d43cb87c110694aa630584d125514c0642c87b706a51d263b588330e914bfe169833ca5fb03cc0c184bb007a044297cc02f25f2022297dc2f30dc1173e2e79220a5f31d343e087e507b70ea41ed527b89d20b6493d52f7870e0b1a97ac2d5255d4bce34e86dea5e30ec431a842b07d54bbe10b918ea5db068405052eb85ea1b4c81952e982fa3e0a973c03901e612ec0e8810ea5cb3e0c7858dab03a226fc0ec859b0b2a152a971c3af07a54a4e0f19292a5c301ac07380e11e163d3c051827f2442034496fd25d0fbd4b762cd81d8a5b7193c2ec86dca5b3078c58452d78c6e4b0621b92c0a5ab21143b352d385aa08ea968c2bb067d4b3e16184d30d910ace15d82b306d902461078090a59b466c1e052cb852a0aec15e8f83206212fc0798110a59318d41d8842724b54a5694a87e2a58f02340178f82a39f0ec43198427239d4b163139220a587017c952481f908e207c2e9441f8c6a107c960c60b0c9d4afe26b82c30d914af616192bb831e3e0a913c20f00ba02463169226811f023c0008090848f0bcc12352b9874e00cc1e051c38346470a954c3af25514ab634e92aca56b)) (q (ReplayFast.packedGroup 6 0x1cd4002810f205202940388fb100d20b7c80c4735800a043c81480a500e2077416fc64305b710a48d7410f800a0294817933c814b3ec47f5902d0e6a40a40c48fb11fd640b40528f83206a1cd43fc9028814b019c0ee80050ec6108480783a707e21cd481483092056188c1078da901e612ec3a5803d0fae1f3c3ea8811108a20cc3ca872f0ece1d9400692fd021e45dc7a780a505b608f4066814885b70dec16d82df06a61edc42c87a70dea0aaa8bbc0e1000940d6002809f0ec53c2e31f91ae8ec7019c0ee87352052001403991af205618fc99d4735800a019c0ee807308521cd4002930525d11cd60028763000a019c0ee823b20660b841078005036607742148073260a02840738f830056011c78580f3201e078c1d3814924be1cd43b4502da0563ff43a48fb11fd63ff4815806703ba001411d931c8ebb1d7493b474b807a1d2a3aecfb1000a077403984290eba06cc98380e71f0605f49724e8d8c7646ba6d5c07323551d76815800503ba08ec81986f11ff908ee21483b109ee0c120eec005205640640ee823b08020fdc814900f24f240c437b86e91d1a3ff2371c2f5067908ee81590190c4200143ae81dd0dc63ff411d817b263d1b8e0ee823b205640643108331063a0cec7f59289255d0cee81586fb0dc640a20eec23b1f624ba411d817b203200148158dab00861fe4814833b07e20fdc80783af24f2134481883cf0a961bdc2c88ffd260a4b44073801b03ba04ca3fcd02b0df649c419f8ffc8677001481590190c420cec3aecfeb0ff240d219dc0051f620cec3ef883901ce03843ae8f0b1e9e1e5e05187968677406498d833b1ff91ef62d985488eeb1dd41a9881b0f791e5e0f180ce8e67085c907433b800a40bc8198071042e40641d4926d1f620bbe178824084774064002902b047640a420086fb0dde3ff48199035205e40b47f5423b84764064002902b035e0cec1f883f70c92403c1d7927909a247e48ed90310bba184439986f70dd23ff4819833d05de1e5a817c071048d0cee80c833b1fd640d4816d02b0c4200143fcd2e10d0640ba3cbcfb1000a36ac0708f4f03ce078c4e547938f821e5a19dc005047606bc0219019205601c43c98fb10ff23ff41239307206610d4374900f2062134c161833b026e0b4c078927c8ff30014038902b0de21f6c8194793a0561e4c7fe86e38de240cc32084fb0dc51f4612992048e67010c03780f523c600a4062859f05d7113c23f423ba056406431080051f0608ec17584010dde40cc399833d034e3ec4949876381c23d3a399d02b080218841d482d305ea3ec4272931524de0f7a1dfc1d101710bae11d9019000a40ac6d5902903660bac1fb900f24f240c432486e9206603844168f4f067a3ec40f182ef03ce272a175c23b20521fe47f58f83205640641d491771f620efc81886e9206640c400281b31f060cf419f82eb059e1ccc807843501ce4b92399d02b0bee00f425f92cd25950efe00281b325fe083c815800524f2403c079927d206600f42fc862107521ccc91087dd108e1f441df92ad2352183c8164733a05603cc01e85f90c420ea4002829524421f7442387d10e661d8c1df800d021a02d48c751a9800a118c8c7c0e71e15460e31c86dca2ef3e0c0029029105a403c01e902b0c420ea48c183df0fba211c002882d201e0ea48bb9034a307001481481b325d60cf28bbd02b0bf200143e883bf01ce3c2c231868d20593a36991903293e3482c325482d808e10d493347f9847640ac0028071048e40cc3fc8005047601c41239033042e3e0c81590190dd240c493c900f0f263ec407989f124f91e4e0028071048e40cc0d982f10daa28aa11dc23b24ed1d2637d902884773ff48159019000a08ec1fb900f24f24cba11dcffd2056406431087491f621e4c7f5820f04a61bc4819928904760b4c9554793800a1d247d8902b00de3ff48d4931c8e933ff47c19019000a03cc3c990330e923fac03887da8e9340ac12987488fb719041224793875249ea3b5d2850c951d268158621000a481437b879720621f0493c882d201e17e494643c1a5aa209a002d02b1d1a0f0412e8ffd000a017c99690188577190c122414b857606c419f40059d1a40ac1e082551fd64acc8158e8d078209547f5821704ba3ff400287491f61001674681852056406431083a91d1a10140a584e107be1f84419876b0fb621143a183c104aa3fac3c980771e9e022400292628f2740ac80c862107523a34202814b09c20f7c3f088330ed60f0412a8feb042e1e4c002814d13e30b4c1204793a03240ac31083a91d1a10140a584e107a60f7a0a5d02b1d1a0f0412a8feb042e09747fe814b0e930bc403d8240829740ac7469019080a18841d483c104aa3fac7d8879300ee3d3c3a49029031a13941ef87db108a078c3a1814b000a02223a4d02b1f621d247c18e8d078209747fe879303624a5c81882551fd64c941f3c21707cd1e4e7d8902b1d1a0f0412a8feb04ba3ff412390330f261fe637790288f273a340c28792848b085c12247939d1a40ac1e0825d1ffa1d247c181b1203209547f58247206613a4529478d8b3e49123a4d0190f1a1d24819478da0563a340bf840509d24be23a4d02b1d1a0f0412a8feb042e09747fe83e785e6190412143d38fb621143a18088848f085c12343c19d1a40ac1e083f10822) (ReplayFast.packedGroup 6 0x7cc65e52ad8b6607a2955cf0903a23e028bbc005001a45da953c1d11ee11e5e78687971f654a5e00680470f7a06e4946929700e24a145ad925903c63eec37c8fb2a53f078c2dd8fb2a52f1ef48c7800d252e33b45dd929309ca3ed47d582531f514a5e80e901b0df63fea94ac5bb20354a4e7ff903704a63fb2946c4d722a1463e03991b09f7f463c80486ef200100360068fbf25131a4c7ad527780e620da7dfc0931f7d44fe78483fb1e193efe00692d71f7d07360f381e906be0d842b580fd03993efe00680470c164b8c1e885970f7a44fc0d781b324f24b0416686930d1218cc23f83030ad607a47df8b0d24ee402a7dfc1e31f7d44fe023800d106e182c97183d10b2e114c1d787bd000a44fc08b902303c64a240f4856b0d1211fa944c68908fe113c46f8028a0473ecc1fd8fae801b1ef4002902300e601c400691daa04700148118f53238606cc93c8f490dee3d5a811c7bd000a46c442081af036649e490282cd001a49c40f19285251a0ff47c0928920454a368238f8725130a9459b528583ce0e84120527fa3f249f62ea8244a4f7113c05852719f6a0ff47d7400d908206cc90281af02f649c41d483fd00ca3ed47878fef1f0e0b5407981e3014600d4107814924aa003293bc31b064e2cc2939c1e31f6949c6420901d240a49e437b9022a4df078c7d4525983c63eaa911c45d23dd40160328f031fce494c05180cf0eb649748c887df0b9f173c8f747bda4b201bc802801302ea05c41d092230086010400291470b661ef48bb522380de488c41b9005008e004c00289dd035205c40ba83a10f7a451a92fcf4d07e63d2a911d25900de4014009817502e20e8400280470082488c021925f148549b639787cea4bf451c2af85b303b233bc0ff8ad6a4b70fa4067525981324012911c06f2445494e781845d1fcd492e8c29320a48b3fe422e8f04a44746c48dad1b5203a102480651578826101c809500580de00148ab91b12446028493381a71ffe3d247fd85bb07f633bc2e5867d200a48be8e98fb0a44701bc8d89157000a028493381a710823ffc7a490011ff616ec032862123a6488290bd3210bf200f4414919125a5484e28a85271489483e8e987d4a41718849105205a0020ff47fd51db9ea60ff47a651d59ea610247a551d3a41212428e1cf5108263d4a8e0c7d5237b4a543fc51b988ba479a8dac3fd07e6404a80fc45308ba1184806901f232f18441e8518f8de6465a8abc06f2362499c05081a122ae463a8d4c6930b95465e37d9048a2ef33bc2dd8f851e1a074456b81d903ae157c8bb518f97760cb465e517786aa451c6778cbd03f62d6a8accbc1203229fa8abc0051082277430583d108a644fe42080e70cfe47348ab8fe91e9a3e04784902100c644fa8abc1dd07f63d447f68f851e1a40ec89fc0a303a200d49855035817600a2819c0f5246205d4818c3a1205b16cc8a3502b8b2a0e149155029a5c618547ab50198b2a0762420c84120360ff481b500f8c7a09127bdc2a5155927764ee901b07e640424eec40707f6403242ccf7b03a23c0a426c5b90a91211e7c383fd1f01211651e89dd03e6271a41ac6511069210620983fb203920e632183ec906f18d41f648338c8248ba412c05b2425208e0e391589043189c953481b83264b9a40cc70b227d043e1d7810e90230ea4936480f80d64bd23e6c6e9242d089e106822683ab06fc0ea43bb874e0eea1dec3a7077907960e081e4847b083c11e43df87520f7a11cc20f04710f861d483e08e9710343a547778f9a1dda3ddc81b0f751fb640d88188f83206c3f647398f821ce23b0c7c10ec11d5e3e087568e9b1f043a647e390221f8a3f5c8370fd51e6641b87988f5721043d547b9909a1ee239bc84d0e6d1f9e42687e69013216440447af90b21eba3c0c8330f011fce41c87f28eff20e43bf4751908e1d42397c8450e5d174e41285d2901b208c2e9480b9042174a2aec80d0ab92026404855c8f77203c2ae47b9901615721a9c7bb06a51cde3dc8352801b1cdc006472f8e5e003239cc73900193ff60e392dc9fd718ec92b4fb180ca4b127c1c1b1252d3d3e2ca92289b5314b492947f980d64aba182c3b106091f5e20192c285a30ec41684249842e0922118c215046108962ff82248fab01ac911413b8e0e04ea3dbc3af23b51d9e03e91b88ecb0ebc8ea426d80fa46d20e5c591232d03f60e580fc843308641364243842e090a228c3b308a1075e0e381d683b3071c0ec41df838e077a117c215045d08ae10a822a845b08541164241842e09021e7c3af079d0f561d783d48e3f1c1c38f471d8e0e1c721f6c3b107d90a4e10d8292896b0ed425a4229842a08a20f4c1c903d107be0e481ee83cf07240f347238e0e1c8a3b1c38322ad0f461d783d0879b0ebc1e6475d8c7e4c423a4c07b23a50cee03b91cc85df0ebc8e041dd80ca01ac7a3410f88ea0f42052c36506c20bfa002c10f203207740358feb042e0014052806f06760bbc7fe433b814a043c80c81dd00d60cec7f542df82a200a2087c005014a01bc1d8810f205210a416f43e98eb21f3a16fc4f907d1043e052902b0df61bbc37a8ffd206640c427e91c8814b001405280711f620b7c03490190c8646bc815810f1ffa00147d882df00d2406421487488e6b01c412242df821e0014052807103ba1d743219312821f))) (q (q (ReplayFast.packedGroup 6 0x3fe208ec11d01f9213601c91b88f231a748c140098f7a00241f0800d029f150c7a240d18c024b4a004c3e1001a1ef400485431f5100263de800d07c2002493b814f00ca039c3ea87df24ba03442a1ca4319da050409f8c9f258e2d6a068ceff0146034413f867f1f71053e7d78fe9029e078c2a1818920364ad42a4400980123d1c7a987bd1e8a0f8400680050f223d34073814f1dea094c7a487d50fbe1fcc520817d03123d0c7a8884d091611749988f4a948329142728f51109a12424eec4d125c51e4603983051eb21bc47a480e7260a028477a8f43008e3d2c0be81d108ba26fc95f8a408a87275450681e7046a0e84513414f8a864b1c4ee4009801a039c8c783e10f7a001458480611f6e00247f7926f1e06188405192a6801300143de800d07c2463c5848bbb01ce3edc52180610faa1f743ef87e12322497492a8791203e033c06980030012028c11a814f1e1e4aec0be8efb260a3e0c2a393311e2a12dc95585f725a5407e1f0813f19d91e460308791019e028c0c38f049f6f018478481e30146290c067817d03121d647c0901b0fde010c80f884d09152c26073918f07c21ef40028faf1f523bfc03287d501461f7c92e87f301a209fc7dc848d08c219ec7db49e7891a192c22992ca93bb27ac5df813f16111e46939925904a649ba2a1c9eb177e05045d043e1801a00142a183e11e8e01c441c89dd24bd0f863de85431e8a1e44006800500ce279c93b8f4d24be18bc3058b5d08a621042a48f590b7213a41f09209091d279e8ed8f5323aa0c1493c8f590dd23d5a2a1c54313ce3ef603891cc93cf150c0388839001a00148da89dd808e02823afc355060d150e0068543231e1e443de80050a92151c2dc92ad0b1e1d7c1f989dd01ce1a4c344867f0b9215ac23f8b5d1fce078c4f34b5d808e182c1e849e7965209fc82a49dd80ca2d747d480470c164b0431783d1108218c42298fbd1f72123c13f87ef229e47b411e86db07c11d7e00687910a8615243de92ad231e3ebc7f481e30cfe408413f8b288a87463c00287bd001a1e442a192050ebe49c2423c56b0b911d7e3af80e713b91d7e0f18061236a028c067875f0f02152499885b9108e05f40e882068a8746d402380a1003644fc938806105aa279c12980e724e627740c380a3019e1d7c92a814901e6211c26885430266165441149e7a4e20b54938818703c6279c96389caa27f3fa41fe8fee93bb3c3c1fe8f088f23003400289dd0f22470c7a8927707f63d324eec9dd008e408e03880a0908318cc3274791801a1ef48c787908ec31d843fa4791800a408c0f18061108219fc073913f0146033c92e87df0f224b341fd8fed207618bc13f83e1047a050450852cda0364a540c48a55255a275a006c0e700194b2e2f983d0a58f0e840f352c5851e03f2961c63325b53dc6627814518511d6e31992b087d30a4407e400d82f61ef4002800d07d206bc3ad8f711dea3d2c7a1845d03a22b5c67192bf8b3e07627b8c0050f7a00341f481af02f61d6c8c78f7122ed17462e891ee9ee325a44b6809901263dc2936d26d23714aae0308f0720264034051862103c64a9e9109299a5be033a8bbceff1f5e3eb495380a30072117403280b90e9e1d4c8f687d30b9d1d6e3ad91d524ee497a3add18f16ba01848bb83f31e0e3dfc051803503a2078c067875b0ebe1d443c080b9090e081a8bbc061201a3c24955803908ba028c0f180b90e9e1d640674b5d9f5e0fcc7d643e9801a1ef400289dd07d23bd47a58f451ea22d747a6806909ca4a647a9800513ba45da94cc0390c4246e4947d29907bd2d76039883716ba3d4a814c4db0ade11ea1f4c3e924ee001400689dd0f7a40a480d8fb303c633b45ad84e903ce40fc1d086e0a05300141f49277001a27743de928f20524a540f18cef256b4ab45ad528f800a3bfc7d685bb08ba33bc671859108f6466e2b585c492cf00e48dc8621251d206e77f8fb51f5e3eb4310806500724a3c8dc43e9a31e001400689dd0f7a4ad4030881b0086259c81483e892cf403480e8f09252a407c8ab481b800a1ef400689dd231e4ad4030881b2036404481b8f0d1f0a0ea401c91b9014603cc4b3926c903740a4806901d1e123e0401c91b92336206a95aceff1f663ed47d6929f8b764a5e22e9157807246e42458f7b8fe61f4a534c2d504a62e821f4d011206e3c343cb803907d246e24eec9dd00e620dc8ab9011081240da006c047001a29a477a8f7b035e06cc93c8f431e923d5c16681d1054a2ab47fe81d90b3e0f3a7bdc7bd14d200340028f511ef63d4c8bbcf510f7a3d1493b8f4d205313946764f7b9e8a011c0bd8b5d1e9a01a4272862107be1f8440385bb0a561bd425b902896bb0c143778f5894d3003402383af0f7a2d7430592e322ee06bc0d992790a763ff47bd8969012607345345177808e2d7430592e3001a1ef494b81ad22ee3ff495a5297801a2d743058005008e0f4497183af0f7a06e408b8969012600a48d4844f19de02c494f836103ce2d6a5aec00d008e0ebc3de9297035e06cc93c82cd12d231dc0498b5d1ee307340f18b5a839b07a42b481cc96bb3dc47d582a51f7529a60f18a6916ba08045a64f7b859a3dc47d58fbb1ef64a9e9538efea57b0f441e7861509b94aee77f84e51e194a5e00687bd252e06b48bb9019256b4ab456b8b5b255f) (ReplayFast.packedGroup 6 0x1bc42458f488ba30fc499f8f5909c616ec31591d307b1173e32a80a88a5700e422e852a86a71e841a9452b891a1fc43f7919123da173a244c0f523890efe14682c6819b000c03891cd019905ce3698a52819b0efc24481b3001210d4001902f000a05cc03883f1201e039c2959049202e414c78b85f91f621174066452b87ae122c942852b1035122e17882408913000c1df902f02e601c4244903f09163ecc942852b83c613a45b5448b834e4c7a244c00300e20efc8078005205e05cc00483f10b7612249179052891305cc03283a900120fc437792a509c61f7c3f2898f24ba027c0738f8720650efe0018fbd077d0fbe3698cd2877f0024001807102e60fbc21a800500ca0ea41f8900f0912404c8228fb10fba1f7c3f2919124ba0efa244c0710fb60194073862124421f748c88a410de2405c4268f1687df0fbc7ff90370de21f6c81f43ef8fb63efa1dfc3f1013e039c8198f0f1f0e00e422e85d08313135c1ea40a9815208620b9c00902e606241df901d0876406a1dfc429085640da0c4c00902e61d841f880050312039c1f78f0883130fc421480e707de3c320b9c0090006142c038876b077e062480e843720421d240b9819d1ff50fbe426845d01a50efe00486470a16077421e83b709150776001818980e246720b9c005252a05cc806901b000a4a547c084bb14aa29442c786cb0ad2136a04ac0e71de9000e0018f4700120fc400280951ea210ec21484351ea63d347a580e71dea21340a7c7cf23da1f5204ac0031e8e002400285bb012a3d340ee814f1e920fbc1df8f4509ca062452d92ad13b628ec19f81f3138a039c81543bf8b760fc40738ef509123d4c21b8f4b08ba0efa244c14f1e921bbc3718f5887df18bc1f8817b013a069c0d68f451e8613941ef87df0fc21fcc403852b096e12ec25e8f4b1eae18541ea84530911053e37d92891ea50256004842b00e63d4c37791a11eb1000e0028009000610ac0a78fe9086e3f9c21d8fed07e216ec3b5809501ce494c78180a300723ee4802885903c248c4937414f80c60024001843708760fc4002814f0faa1f743ef875124ba0fbc80880e71e1a028c01c845d019e02e40fa83be87df00241f880051efe053e004800308561a4c81340cd8fbe1fcc3ee91910776122425b85b90a89000e004800507de03340a78065013e000c7f78fed24de10d47f3915701ce3c0a001c06500120fc43ea87df24ba19e400180e72065000e004843507e200143ea87df0fe649743ee919100ca0f5c39c85f9109a039c77f81e3019e000c96984b70a8a12462dc84908e9f116c8f347399f5a039c955467981ce1e5a0a7c0cd07de002400287610f7a018c0a78429203a3ebc0f1800522ae039c784414fa06e3ecc0f180e722ae3c32069cf7b091903361f7800907e200143a780e70f2201940a780cd1fde259c78140cd80120edc0328005075201bc07383f1041e18bc3ea87dd0fbe1f948c8925d0f263e1c0668fb7019e034c001827f23ce3c4c22d8f110cf23c620a7c14f1fda10d47f3414f80ca0f5c1d4806f01ce0fc4107862f0faa1f743ef87e524ba1e4c7c3814f086a3c1c0669024829f053c39c92928f231e443decfe908523fb23c8c7610e9e01bc10780630f2210a480e8fb71e111e46031820f206e3edc78647618ec210a47c14761a0361084808474f87e206a40d390371fda4a4c7ff86f70c46018c378903d207e1e4481d882104fe406c11c8421229e1ef480843ef80120fc40028fa909160edc1f78f05000a002407383f100c61d8400280090a160edc21e807301ce0fc4377929f23423c5a1f7c0090a163ea424583b7087a01cc1f8800507de1d3c782d0151fdd1d3e031820f01ce0edc3a786fb0dde3edc78286e31e2d0fbe004850b1f52122c1db843d034e0fba7d4cff50ed63fe47d4917789ca06245295033a4e63c3c812c0a3019d3fd63b58ff91fde1bec3778fe50dc63fd27fcc00500120fc47bfc7d50fbe1fcc77dc5bb09211dae04f80088917142c004848b0ed610f480980730dde468480b476b8a16002400284211f5e078c04f92cc891704f4245842120261bec37786f50ed63fe2245d01d0df61bbc7fd9025034e1b8a1dfc7d52412122a1dec4bb077905ce8198a5481e300f4051845d077d03368c88063041e07840b88173246203c4169823d019a47647bf8f07007a3bea7bfc84d006a3dfa006c3a700c6083c00651578146496c426473980de069c0738f0d0146033c0f08171246203c439c8f849f0f01bc0738f0f0146033c0f08171246203c47c38739806a1ce289fc5930e39408628580051f5e078c966501f86b248aa80ac0e70b763f9c781925322ad1f4603387d08ec33c3c93980a308ba16ec067876109151d3e3a78f0e9f6f0e9c051884d00723edc3e74fb9891602e43ab87f48e9f117401c80a3074e3ee47db84b709761d3c7c380b90086073c8f14fb9874e028c22e8fb71f713c1607385bb1e0a49148ab4fb98f9e0ef27dbc7590e5e033c078930c9f0710d480647bd904e4c823b5cfad202e472480a45438ed648821f7c3ef1f7d0f862c88478829f406c7f68f0d00c6028c3ea91c10fbe0b4c92e817303c2033a006c0a3007249b2004c009001a0f843de814e8013002403883e1001a1ef405080470082010c41c80050a8645da584d209091929068008f0512ce)) (q (ReplayFast.packedGroup 6 0x7742fb8453088a44dc26983d485631d448958e411c7e08b415886170e7242ba26bc4d10f6d03c63a8912b001a3bac0188033005e413c86f8fa70c3211d408783d5085a135c07845438c3a150a217c60b085e043a47fc0512519043e026810e90b30afc11748078546201a40dc07d236d0aee314802d0575201e30182268fe3181491147e58c4e1d4e016920682231d4c088448b83364482219d269010d109e30584330c9d10960068eeb005600c4116904e87a749a404543bd81ba3daa176c62900ba0aee13f808b242208e215cc627240d065e899800d1dd60ae401582bb2256201c0cb8f3d009a012c02490df209e3e9c12682570c0a41f4857863706761d247b58fdd00b20bb404487e50e8a43fc8c892d300c212fc8909137084e49820cbc2bb225600ac007800d1dd6473483e824d209e014c02790df1f4e065c87f818f07a5065e0cb800d1dd601741de8088832f0034775817f032e3f749649120877b1d148c88425236e4454213845d077a448215dc00f001a3bac12a825d04b641f4857904f00a6013c02590df1f4e3cf420882bb21fe1fc42458fdc8fe30034775817f07a50ae6899800d1dd60ae479e87f1100e44ac12a840520fa4acc87f4807801a3bac403869521fe0ffc88a4807801a3bac20f869521be102c88a47f1801a3bac3f888072256082c827824d04ae41f48578749030a3f72403c00d1dd61fc412a825d04b641f4857904f100e01ec7ee817f1f4e0afc1144807848a175411647f1801a3bac3f890ff100e44ac12a92b320f9201e0068eeb0416413c126907d00fe473215dc00d1dd6095415d47f1801a3bac1e9c62700be00b41e992208fcb01643f242b9801a3bac15c904f049a41f412d912b04ae42bc01887491fba0cec31b9133048a01fc87f82ed1ed60034775805901d644541ff87e485db00340c28eea8573003477587f1215e0ae483e825505d91fc60068eeb04ba0bb6105912a8573390471f82b1857208b492485d50bae0ac4122801904860864176836c8fcb0f4c7d842b9857208a23ded1ef230a192a3cbc03d0542089a3c4c06705aa4a2a3c0c4f9231d1d8626287558ff6157233cc617045d13962af8502884317548d743db82aa03f216dc06f034e0282105c60d045903c633c9120814715a42e2406189764b4a006c0ed222a018483e800d00e2028c86f8409239a44aa051c0a3224200341f8806120fa01c402392d7014244ac1fe927f21fe14c441c40a3801a0fc43b0400d80c241f4399913300e203847b5800d21fe3ec43ee87df23221fcc0738f3d01da44548e6824522561754426848d21be114c02383d1086a3bec890400d8f1203b488a806120fa190c038800d0b760b6c890400d801a3e9c0e880e11ed64454030907d006a028c05980711f72114c22e90df008e10841e788391ffa36a456e4061801a3e9c0708f6b00c2139489080ed01ce445479e819303a216ec90790ff04160f6c7ee80f103c61d543c0820684170184076911501ce3cf42729121001a3e9c0c981d10b76483c87f83db01e21d543c0820b22b21e5c0d3832d215d1e5e4df9019148d03c60068fa701ce3cf401a80e11ed6028c0e880ed222a018407880b921be114c02382ef16ba0f3c827912b1ffa093c53f47918d0644e2272c06109ca10d421484390876437c87f911522561f543ee9191109a1e260738f3c89cb01840068fa701da039c88a8f3d09ca42bc0d9875122561e240be8fdd24ce20b402290df08fa413c22e824f17711e267d38f3d03a227ac4df824f03ae413c1c2876b808a08a2272c00d1f4e0644073806101c23dac3a8912b04a624044f588ff012602640d481cd25b23f72030c06107e21394890876188260fec895930f21fd1396272912b0ea31a4c89c44e587e20ff420490ff21be01cc0239279014244dc0d986f7215d0036021800d224206bc27290ff00e610a405044e5801a448402180e11ed6019407680e7222a3cf43a8876120fa1ccc2728fb122651d86006912101da44543a880e11ed6039c79e8065008613943ea475187fa0fcc89592a921bd139605187dd0fbe464492e80cf03c63f74933882d0876437c426912a801b03847b58043001a3f740d084e521fe03b488a85bb07f61d4483e8733245e44ca3a8c3fb241d139603780ed01ce445479e85bb01420f6e88a83f1084210ac86f929722550036006806181da4452006c00d225603847b581e301ce3cf4051806121fe01cc978406180c20fec272929907b500360708f6b03c60184285841301ce3cf4051800d21fe1884953400d890a0384039800d05770aec83e400d80e61d44210800c8ea308cc09e93050ea242ba3a9d1990f111d461818a688e731bdc89b46e382420e142cf913c801b44843718f6b013e437c88a80e71e7a11f4006845d109a27b43e9875323be07f45d646e3849e094c82790af23ba19e637a91368cab0fc420e932121bd174631182550471120e3a287430f0a453c11391eb04724a2c1bc829b04ce0e5c39b87b105c911f623e856309050ef601e83bc83bb18841fe92210fbe47b43f9882713cd0526925884c819b03cc0c08148812b19048e54003819a07747a6876b00063d1404a91771ea102560668009086a3d2c00281dd1e9a000c7a2806907e214ac04a4003819a0024002800303ba3d342e88f5108763d4c99f8f5900e2) (ReplayFast.packedGroup 6 0x16f28dcc273236f0d3c15551ab8af6147c2de51a18c2e184c391519d84ce09da8ccc6610b121c628cbc3892325460e2c491e0a2ef0e240ed5159874a0d24156515781fe130a8a4c4a90a1e13ba89cc3730cc2457a89bc5b10b9144ce1d287c322863d3239fc73f108544ae3fd84c4a2430e541d25115872a43fe2d58f4ca1bf1b4c857c3950e4d41f62d18f4ca0a720ec381504f900a13ba824d143208b169c77a503f8daa1bfa81dc0e1016140ce254850f0da6131442b8726a04b0e7c7a65021893a16442e2501d8ad611fa80dc4550981405e23f901588f6404e30892e2a0231ea4806c7c507491ff639f87fca00b0ddc8b687149ff70a147fcc6b515753fd62c286ff1cf61c527f4c3a522ba1c5a7f3c1f315ad3f768a68ef49f7f3efc35286ad197e04a426e85691f83129c2e24fbf8b1e164c65f86ad19893ee628585350a76330465f85ad028a1b5c8b04f81850a2aee1be8f80955b18541e849d593aa2aec1998aac9f6f12c407e4fb38ffa1cfc1574faf8eee1ff27d6c7cb10853ea63958fa7894e172a56ccadf155a0dc41848ad91f0f45b45194adb8b8a168c2d88adb1e9b1b4c3934add9e9a2b1c0fd8adc9f0721248bf4f81855a1eac42787149eff1ac437f4f6b846a0b8a7acd19b08fd3d5e4298b4d8fda16f2519c58522fd27568f48a3303fa07cc4ea4a33946607c45a64f518b66454a7a6c1f503e6330a7a5d23d04e53d1631f92569e87216c425917e9e7b1614789c6ad0e293c463568762825f04bc89e4f0fa2ea1c52786c6ff1e131cec42e4f058f762182781c7fb09813bfe36d87269df71b540a082e49deb0e6436a87269dd715a426c4e9b86f2160c05b8e8d8216075273fc637048539ee39d884e900b20144304e418c7e0faa71fc84f14d31cec3824a4188a215da4f3c051232d277626986c6937f013c114498f8c1a08aa4b3c59524551e4603e91b08ea71d4c3c8806b00d239ea3c8c7531d36019c73f475380b6017402f8fc08ea3068491847398c1a1a86022822c885710ac93b465580ea45222f3c62f0471174640487f7098d141e25484c089eb01d49848178899b01e474640d1897e0342245c17b067d11c630c8053045911b6025822c8577186415d42938d420a4a20dc04d079d0f4e20e89dc8563186402983d483bb17ec158419784320db2088c033011900363c8800c81e3179c2eb86c8801b1d448959133032e044420d904f0bf6187432581dd1fba04440788f3d22661d44895861d032e0034775882b24d211c47b5807508da0034775819701e23cf408883d2805b00b40454471805a0164045441b88e2448420d9269105604440788f3d22661d44895861d032e003477593210c96437c2f985f700a644dc3a984cf21fe1954971447188e2106e0ee8fdd022203c479e91330ea244ac30e8197001a3bac20d805708db017402f907d011e43fc23691150292437c24584f9083a20e2236c643001a3bac136848a883704442e841dd8222003477580f11e7a00b40cb805b24ea106c827800d1dd6016c08880f11e7a44cc3a8912b0c3a065c3a29269232220ac0ee91150ea60ef442690ff0be617dc86f913700a611b485786fb2242195426792e288db106c827875122561d148c880f11e7a077488a884d21be014c0068eeb2266065c088805b077a17dc89b85f308d9077620d904f03ba4484238c4cd08e2437a266c745232204440068eeb01e23cf40168751225617e403085071f4e44dc162c04f058a19e2238c7512256186402986fb0dea42bc89b846d858208ba15dc05325c507763a191ed229e0034775805b022203c479e8197226603947b58fb1057643fc83e81dd084646aa20dc00d1dd6016c08880f11e7a44cc3a8912b032e17ec1de43d3805a0f4c41543bd805a1874158d29b011504463a8912b077a3f74088904f0bf60ac2088c00d1dd60ef47ee805b01e23cf41f887512256105c88a840521fe1064890841121be00b40cb8e411c7e1864177805308da11c4971811109a23e9c0bf808723621d0c8a781dc877b1d44895800d1dd6105c88a840521fe10643b39120856303c479e800d1dd600b40cb805b0562061404342b1801a3bac3a8912b0822437c20c9121080a43fc20b911507e203c479e802d032e390471f87450e861e148a7822703ba0ac41de811108da46bc2ea85df24390ef623884cd079a1edc30a8fa7054e44da0eec751225644cc0068eeb00fe01e40ee42b1801a3bac3a8912b080a43fc1f891b083bb41f42128f6a822313d4279857681e31d448958197001a3bac07883f1082e101420c8411222a43fc89090df009a11d40ee82ef079e17cc2ea8615209e12dc268826d226e00c47d38fdd054e05fc0798111044d03c60068eeb01e201641de40f181e21d4489582b1209e17ec20d91330c3a065c006929d1dd503c63a8912b0562413c2fd841b032e05ec07885d10e8a1e14113829506520cfc85740f181e243fc0068eeb00b601747ee907d0336448427c91f68ba3106c0cb800d01163baa158c41b032e003477580dd1ed6016404580dd1ed60034775805900961d4489591330e86453c158907d084b09fc2e8441b801a3bac0188033209e437c30c842483bb106c08740f1a2661d44895861d032e003477583d700be488490387df005600c4019802f0fe6413c86f8fa701e2186488a8543091a)))) (q (q (q (ReplayFast.packedGroup 6 0x4a760ac83a105f94a6e8a38008a0270ddc79e44cb80a2132c80952998b3e48aa947c6e51c410ba601985f90c420ba404687450e8646448f692d30a1e465a174c621006617e4291851b251e4b4a173c2e906920b9a124c24903d50a4e07b8292831301440c4529780de03d40d08174a52b0a9c1135293852a1b1a2a1c06b0a8527c625f82a7172d08e64f88238a51b2ebc944ca8303e62c32942c1f3199949fe22e8bc4904301ac410526b8a1217242a45225803e4892701c797032a49ac3c549b3840207ec4d94deb83ea26f26f3cde707f2102c7014de79bce0ffc6f547978c0a1e5a8ddc17b237549de2fc91eea4eb012c8e9527381b203ba938c649001149be0b081b8a4db238c0f988b49ee309fc7b88b28904b01148e9462d8c5a2092216c6150859497e1fc9220a4bb18d4213525b83a22a0a92cc53f0a6a495a929c1c70392492c5658a6d03ee270a925d24516a207c451b524583fa07cc4eb522f801e03627bdcf7b23dd488e0fa8b4ea43f331c90ecae103e62d7a908c5f504aa192a907c07701b147de5da8a8903e62c4a8f2c58d07061c5a8f0c8df12a247560fd8996a2bf21e40f888d28fcb0ffc3f244318c22011c218915e980b041c6025199832a0a8450f442d885a46628dccbf9151e07d458c5199899e0f328cbc05f07bd45f617986dea2bf11cc1e8513380be095c899513984a244ce0cf808ca04b23c40f9895c988b09fc62250178bbe19b2808c2d7171d34b61f98d2c82df0bc40b74fbf89ee0c02334c2c10455199e33386690be102be2cd80af014e15dc1ae922a9f77461c0248ade8d6f05940b4802884f7125c335859d095a14bc1e1827b09b2113435b46bd8b4e06fc2c087b88d731ae435e85f09f730e842da816b03d53dfe2f085d50d913d5e223843f0c6a467a7a6c3a102b2079a7a4c5b502b607a21f1c5b502b607aa1a2c3a102ce079a13dc64d07c610f213ac27b068a09d278ac531103936ae8618ed307f243a2675c1fb10dd339e20584091dd12d6e8658ec3082e436a004cb5b197a07dc0048a42980b161435a871923f6068a56ec3890e3d068e2548511098900265ad800915ba32f40fd8c05034531062d09196980b30146208ce7230e300c3634ce7980a0e4c6208c7d06461a941b980c519ce44e467e8adf01fe2f0480891da95bf168456f4c418d4a0dcc1c2812115b644f405980c50b42310467341a3997a2b740fd8c0506e6068c05980c519ce33ac67b8c4199fa19848cc88510f42310467dc373233933de2d083890e3e1a343914ceb83f633ac67e85a107123d340ed8c7d0d6233d2675c1fb0d5a33d40ed83850d5e31f23face93208609547f841a3980a068c6738bc1230e33f43308c0319ea0dcc3fa81d7070a31f435a831f043e466442788510f561e848dc47f586e603fc0908c7d0d6a0c7c10f919922fa0aba0d1cc0319ea461c67e8c0502f6114c2cf849f03b2047c0908229178231f418f821f0d6a401c78a8005034606b42498fbb1d2a487c3fa805b0e9a0222672c84f0f56476a662c5a11e9932462ad84550985300e0918ffc95b70e148ea4ad98afa3d5c8f0400996b64abc0044ad58b5a4092004c009197927568f284b48013002456b481d8246136a004cb5b0b5e0e4c56a8009103a143c3698ac6903b2d6c1c985af13aa1c9c4318ad506e20c8c40e49d595b2275436686d519da327c0b08505037636ac1814ad980122d6c1c985af15aa142c29a8ac70d9a1b4c36a8ca118062d6c29a837106463f9c2ca89d515b62b6467d4adb92e225cc8c38adf023e044c0d280bb060600a403b8229177e087c92c8f48958f1c9c7848ac680132d6c1c985af15aa0dc419180090a7614d48a68ada80131654004849d018a171480c856b023e048c80b400980120e240ed8cea80132d6c1c985af15aa0dc419185951f8216c4004812319ee33946008adb23d647da004c3711fce16544ea81bd03b2010406d80e90452002456c8c07043e2f0a56acfe718ed2b1e1918f7e95231b4c8a449d596b62b547f38a9106660a542d789d503e633146488ef510b6217442588030ec63ee47df49d596b616bc1cf8309158e275477a916b22993f9e2ca915a95232b5414a830916b6164c7a6839f0b5e4abc5638a9113aa0dcc7ee4f4d82422b7a56acb5b15aa3d3465e8fe720fb03148c34f4d894e164c9028cbd1fce0e240ed8adf01fe06c42e285a307260c246768f4d17c22ff460086b10b0640ca7a6c37322652b7e1c4913c95ab32f41848b5b072605dc56a859515b2129c9028cfb0b5e44ca56ccb5b07260e942ca8b5b07261f0c3e2914310963cf456c8c79094e14ec90285c520fa31ea56cc7c510963cf43e3873b0f86450c5ad83930d5e45fc2a68595094e481456c85c50ad22b6c09184dd09b607640268615018a0f4256dcf4d19e52b66285853b0dfe1b4c6794ad582ee2d6c1c981f3066e0b4c18489d515222b7c253915f074a19843e18ad52286164456c853b15b5482606281d8a40b16c429a85c4a3ef45d48cc51eb8d5e1ac467b51e98c82090a8efc57f22fd477603b8240a25744ac427514b873e452a8edc379043e0c9c15751d58242075a8e9c6130459472e1bf8e9b0d6a1ddc42a91988f7f1b5414287bf0e4d47268f98762a38b1bfc7848726a38701ec12051c18c2608aa3d2c7a5046a0a02234c4690aae) (ReplayFast.packedGroup 6 0x234c0fa88a6a0df07ec100889aa0b74bc484c4deb9bd62c1a81bc04925a13fbe8739101080a3b427f6cfed24462b227f6c1fb040229aa6f5c1f514f926ce4d98deb1366274c0ff8a669367080c4d94deb83f237aa7f2c61107993a4630892aa9d170d7c1aa82ce960b4edc196831716092a6e1ba837306ee2a6a52cc5270a2a147c52c4e899d223a7c745824f04b63a2274fce9104ba094c7444e8b9d1609547f24e919d223a7c12582571d113a7e82d824d1d5d3a468008fef04a23a42747d0371d1e093c12d8e9e9d1f3a3c12a8feca06f40dc76e824d20dd4f1e28a851f19b14f16147811501f94f0e2bf857d16cd4f061b9837712354efe2438ad8a77b17842ea86c2a65f085410d932ea533031494c532f8bde177499753bb83f221e29dcc84b23054ece29393b2a76f2c1c18d8b3e91972374465918311ed32fe292851f197d3dae1cb8f6aa76b15fc2be857b1a0d4ece28f8a38a5c34d4c97053b18afe0ddc80987171402198452653af8b4a13aa953c019254d4eb61ca914d21fd4eae2f685db0d9113be277917ea75311c48e0938fa49211f27c8c285273d3e2630b86c48fe3166c3f84e038066380a7becf891f22093c7be4e8d86f6161c7464f83a71e3e0a063c59f023e031a9d3d14d16b94a761bb830b146645768ae91f486a7051494e4297837e0a5c1a981d4a74b093c76953a38166461a97ec3710559031e06381d884fb450c97e827ca7430ddc38b538f86fa15668a1938f0ab23bd234ed0b521664bcc34e93808d4718fc35141a3820e068a9cfc26706f21cda943c5e1250d0a763ce8737053a09ca9cec6d70a1e1bfa9cdc3cb00a91dce9cd877318e14e6e191831119354e6614282aaa72f0f8c3704abb8d6a16140838abaa72b16ac687538f850a4e3a9c9c14125394e46311928aa71f1b5413e538d8cd61c729c5c6590d4a1c8a9c4c10b0d620ab29c3c6350be14e1625484c28ee70c5c633435385420a641a98270852f0de414b429b853609c214bc76d0ee64c043d0834f052e09c294ec3990db648d45ae4e999e9a056474c929ca70745bc8ba90fe9ff316340858ff883070a1442d885d0f521ecc39d82ad05ca060c37f53818baa1b129bfc25b21594df68b482aaa6f718243624679809619e29bcc04b00920b1a99dc6d526754dde1b98272a6eb17ec113537386e609da9b8d1e326c54dbe37090b4a6db0e1c35f85990e454da61c29368a6d74d8c02282c6a6d304849aa8adaa6cf094c75344ef8a9e13ba9b2c60d0c120b328d1c3c3234548f691e8712a6c70b1c9a9822ca6c312b4297935f8b2e0f0c26c416782ce058c014533da67a20e29aec6a70e614d6e34e91790d854d6640284eaa6af45d498d5355a6a611b41635353858e185c165535187420bfa9a7c38104ee48f438c534d87023cf29a5c59d0cd61c8a16ec39d0f460b7213ec39722861ebc13e9300a693099c138421d843a09c29a3c63f0dbd4d1636b84a90a1e051427753258c821b7a74cd32506013a2674c8e8904b23a8299bd3370fb60c029a1c5710aca136a9a0c55507ba131299ec2c315bd20fe36a883f0f8d4c7e2d08adf05861c8a985d30b267a2ed210ec21d263d4b6e96d8bb5066228f299ec31b066228ba99dc6d3196d4ce61fb8ec4a66f0a3417e533583d601d48a353339092450c5ae532f8d860b22986d30d1d4d4cb66f28e3904b236ea992c64100ee0912991c85b16b94c7e07f82c6a63b18cc36f531b873a43fa98bd05f1d4e095c7fb531380de05d2988c7b305cd4c3e32c847ea3d347a4977824100f61412986ce97049e3ba20b4c16903d14c2e985832b062a2ea2985ca2f062627ca984c28f01ea0b1a97fc3770e294bf62ac87268e4b0dd41b98a9884fb09f4392526f866649ba97dc65904ed1c6e32c871b04e60874164413b8cd604ea97cc1ab03d54bd6094828f02a14b1e10d92c6a5e3118c842501d8abe407216ec2dd05050b7e0ab82de82a305447db52eb8f5e1e8c11a831325d50b8e29884ad249909f61a7827d05c53fd635685231fe94bae7b592e9869e0a02973c31715854b9603d8244a5c31b0c16552df823204ac01452dd8d860b3296dc32d065e27ca96cc4bf242d4b5e1c8839316594b56657831317a54b4608a8028a59b0b2416592cb809e08b2963c28f00514b062cb83c32422136295fc84b0e314aee0268446a56f0e4c1c78b48a56b012c10552af87220e3c61652ab809a0f52953c02102e94a7e0388240a52b0f0c23c525f8b364a7a40ec53d1039484e3d08cfa825f0e1409752118ade11e28b0c38522790ef620b83bc8a570fcc29542e987ee0ba22a1c3fd0a8532463119210815f071c05745518aa2324289cc05d227144ce2019132829310240a4478d80221e32891c5a522c1180e30192949e2b017c92f4c0586fa30123f8c4ad1e29109602e8424806f00dc3f84061807a018277fc5252425355e2d78efe96bb0e646ab45e780d6179a334c6170cd12b7620792b681a300f4068475180de1d42097c59b025d025627d809487a701441e9481180d2204215bd1230dd21bc437790a285270adc14941898c2a062241cc5a115b910de21b8b5c846301fc41c405380a608c294fd13d2456029c8d24eff873e1c9a6abc5ab1dfd35560628c028e53355c6aa857685bb450c39487250ab20b7498051618a1a4582827d04f0e4d)) (q (ReplayFast.packedGroup 6 0x40ee2b98369207651faa44c0e901c602c2a3fc04507e20d9c2b8821500525224a3f548ba84611c4a3c548588260fec704547fa8460fc42b98565104a03b4073847f05de51e6a3c947f1c0e0fcc70a547f880e0fd470254799bd237b41fd8df0a8470fc41b485730aca0d9c2b88215076251e4a11947f008a01cca42882501da039c070847f01620bbc01494372913499c98380fca90f49e4a3e5485a70e5212a11d479270e508ca42c4711be5508ea3c841708325076a2f941d290a1bc437494231f12387434b8e4ea90b15b41d882150aca1c2c2b9836b0c321a8c70f94838d2e3942a2fc7091be25204a2f8dfca9031bc43748dd31f1237e2331c6510cc551fea3c947b88e234aaa3cd479082251ec20486a11a661a5c6a2547da60e06cc165547ba8f210242068411076e0fc430b823d1a6650dc70e804500e602840d987938dee375a11ec6170c2617542fc83a705a2108402b807d00fe01cc6908d251a6a34e469f8d1d0c461a1469d865104fe08f4a348d42847b083c34d82e10ba61e4c11e5479a70e0fc4a3c8d3700e610849c394790d4234da9c3c2150c1a4e1aa3cc40f08160fc470b8e2328d238dc3b38d9d28f24bbc6e382e10d0a03946b68dc71c6609fc6145479a8d20d8c1b39477a5020c1a8d9c7090c7e46ca7dfd2ef1f7e08c2a3ac6811c2551ce6ed8dd31bc24b646be5471888e46baa37c0330e9d3a46385870907623a42a36c6f31c4551ae27d93198e124c62a33d4671b8a3e246e694690dd2373aa34c70928bd519e1d8870b0ae60dac2b68565042a1bbc6e786a30c2e1bd46e6546589f246c29a3c709268d518e1fb80d0a8c334cc2098d34a8bf18fc27b86dca8bb37e437a8df0a8b717e420892b8a8b31ba40065457882237b2a2ac6e91c8d509638594249f131c243838f88a8a71c243838e110dd2383c7c4c2c11f1146f638486dd0dbe138416991bca8a31b4c728544f8da646f68de921aa70f1c2c38483b1270d513607a81a502e9512e385857306d615b42b28dfd1bd20ec435154498e121c1c36154238e0e1ba4a118de1099e4ef2a23c46323dd511634b8e38a887133c361411188220442a1cc05d07621c2c3848215283a17c430b944328721b9c27b87090ada15c436f8502a887510c3848d9d1c6e37cc71a818b0dce00cc04684f70e8a388c8c88adca8871c24a218e371be61b9c20784f71c45510e3848419082237f48d98df0a88310142088de8a87f38041fc8d4492871b4c4a1531d8e124c72a1bd4371be2102470a543d9bb210046ea543b89a61b0aa0ad4151bc650e637b8e4aa82b1bc4a0a5437881a104c6f654359c3e50ce3788dd6a8631bc46e9484593662114a1881f703e22b42a18cb5703fa29caa17cde50de23942a0bc4f90f21504ea0b9412a85b50b41fe84091bd150b670283f71bd9504ea098dd8a857185c36154299baa01ac6de54278b8a1b92a12c63b0ced508e37886ef1bb11e062148780a843175436e541f8c7219daa0ec70b0e1208541d786190be1506e3788e46a8331bdc71e54178df61bbc6f154158dd23782a09c6f11c553dee7048df307f234da2fbc5f90bee37e2249c45b0bfa3dec249400187e6116c2fe9221000247baa08c2bf249108e63118238a81f07ac004540d806617f49694679858219e2976c06f00864bb2a05d40b281a3b3a98bd31704a2092c74b5409a81243c485f840721ed503685f840f21ed502ea058ee107f2434aa05c3f508063b0aa04d40921a60fcc884540987ae0feca0448fd818a11f247cc8fb11fa0c2c47c521b8c5e486aa04d0cb07ea43c2749d4091d263ac41258ea2a813502412b82511fe15026801824d20b945162c7852d2289501e1429392a80b47cc97f43478a3e1ab42c484a90b4a46ac409881507ba212c26087150e220d1c22c8808a8070c2c1d254018c6a495a9ffc37106464eb2895ca330d6a44aa0f2c39f03c94d162d69344903b166c40e42e980be0ba2899c03122651e360e3878c92e70dd44b953958b4e4e520a8c11702a1180e01d8602a7fb00c400244838076120a819c5ab20651efe1cc87be958f0e5456353fb8732308a5c4c395073a2e229fcc4f927dd4fde0fc88d6a7eb4f747f793bb9d76102476e522387021c52837c20310d52fee0fd93ba92e70dfc5fd496fa0de488a289c51312e614344b753f38032003c06445138a2614744d2539d8dba0c0a462cf0927390f6e08a83da917722ec35688c4a7e318541ea53ef80fa0fb2748c6430be111de23b8e90a7db096c1269068a7bf3aec9ef8edca7d7169c85753e986be451a9f3c35f06aa0b22067c059019d4f962d0872297f70e0c5fd411d896204729f1c41121814b7e96f913ca7c30ed42f685e30dbe14229eed3dd219a0fe487953df87ee3b1a9eec405082242e29edc57d0af633229ecc6130cd90f6e25983daa7af0bbc1e687b70c2a0b32941c60f250619b2966d2cd0bc21b0a9eac6090c1a0b2298fc387263d4f4e2bf857b19b94f4602882cc9faf1b5c7eb53cf8b0215f42bd8ae2a79b1b5456053cb8a2a147c5b849818afa15ec4c053c98b3a11e29dbc59f08f14bc60e3872d0dca16842bb46c189b6137436083d08493190499f8248a5a30f4400a85f099831494660428f818600a208ec28f02390f6e14783daa02f175480b52ab86ca0d649b54deb9bd607ec1008a5ea447) (ReplayFast.packedGroup 6 0x53c119845b08ba110c17449018d0e35823f2c60d0bef11b46ad4443809e10e6306846d23a6356a174c45d08b60b14a4982cb058a49d46ee94191c610b2e6a68d5f0dee3562119c14f001651045e39493001651043838bcd0d5a053c00594410c320b141198e350c420b2c71e92750292357a165c5f90c42192c4148827232247b400042339bc2240c385870906c60d9c10a860d0be218dc31982ff1b9a392c16b8ba2829f002ca208d8305d208cc0a78bc70e0e2f347c491fe8467002c6c182e9288218642b2857109be4d0c30b82cb0466361a174c45b08ba362493a8d4885972ee42978bc90eb61b4c6c842338c4211b40a48d48829f002ca208d83029e1c2438386c30016360c1eb86190e161c241ae870706ce08546c782cb293a08bc00b8045009617c468f84411a921f943188d8a829f0d742b2870706ce15c4309861726a636246c784df08b62f1c5e686b51729002e005850b1b2e08cc005850b28ba002c28585710aca1364119814f0d2a0f5c30c82e9087212e4a4f402f8dea00ba119c14f0016142c34a83d70c3215942b88df30466136471a84b908732ef407684428467002c2858d96829f1a540a78df30016142c1eb80ed088618642b287070ae2365c26c8e3523d61be425c86eb18f2376c71b82bf2941053e076800b0a160f5c384856d0ae21bd43778d971a7e392c12a88331b990536074922a805f1bec6f0400b801600bc0a780958d2e1bdc6f2400ba9221a5471b8e231be600bc0a786190e1215b41b180950baa184c36e86df1c62138427d82d31b3a002c69b8439281d002e00586851c65002e6ed818b006601a430083a90c32189c32883df0fba1f843f1919124aa4b4c0a6800b0d52203204ad4910d2a38dc0a7802f2596376c6f986a50e161c241ae856506ce15c410a82cb09be361c11782a5097e005c0228b970be234dc32082511b8d00be0a794910d2a186438483630e0e0d9c0178df31c46376c71a8e370c2e0b146c386c3007a12dc04a8e310bfa4b4c3e791ed046617dc6e38251243634dc27094948bef1c1c30b87090d86186438582150c824c642fb85f10a6214bc0ca887e846700bc34a8e350e0e185ca4880951c620b146f9857306ba15942368d590902077c2318bcd15021bf473d8762812b1a2c71c402f805e17e42fa8df50d163802017c6190ada0d8c1198829104e20ac8c891ed24d2526c0178df9012a526469f40958c423c52017c14f2922186410a8617058a02546f18dfd1ba635fc48084391a56017c0179429832a0232480d1ed0e161c2448085f10c821f546df4de3858a185c30c87090e0e1b0c25b92d328b600f401c8d1f01d235226cac5730ada15942b8868f28f508cea4d8621029e1864119864b012b0b1430b8621029e524430c87090e0e528c6f18dd31afa00f436184b725a61f3c8f69429012a4c646ca84e100d20f7aa14c62107ae18641b18367285236f41ef825509c2349ca4ac6e1292a0bf2a51c6190ada0d8c12e82530bee526469245f7858a185c30c870b0e121c1c10a80ed1a86347c04a86410d864c6469085f10a5e14c40c0887e846718646f0864b04ba527a0a7d4910d2a18647c4814f1c6a392c31085f722fa373411988270c960954a4fc0ed1a7d08ce8be8dcd00d61884384914f23da0f7c27086dd0dc218e41698e450ff23ec412a8d7501c234fa0a7d4912906053c34a86190466527ca498d86a93f527c6f94233a2fa08cc34b8dd0a2fb1c24320917c84671a5c1198f890bee188430c85650ae2524c26f948f2436138437082d329461fe412a94a5294e518c8c88829245a10e40d98546a94f03b469554a581da347aa47d48f0fb9528e3c7948fa322523aa50cdf31b0e527e06887cf23da527c32087d51b8d527e38486dd0dbe1384179921b1b8d524e15f89bea45b524c325414fa9220f5c30c87090ada15c46f88e2b1f1238a40a78d8510b2175436e922d0dbd053e1eb87090ae215b44198dc5029e0342a4ecbc3177a1ad45c9547b9c4a11b4a3d549b9c52365e30b8d96a923524434a9444a93310e4a4a940ea9231a5434b94908387070c0e2872ea92f52046f95495808a10e493354939a8a09546e854918d9a52347c4942ea91f393c70094631b2521660278858a91b38e4a45c6e91c9d489e1289226a91347b478a4d978e121c1c1628d96a8f7118c39454238ada0d8c94d4d97a6861b0a30cc3f10c32365ca3d82ef284651fc348943ea8ff51fc1ff83f91bd951fe69983f31a55508e30c83f128f60bbca118d971a5e37a42058e0528fb1a44709547b88e2365ca2085730aca1a3c95a8480a88315cc2b2847b24ea11e26cbcd970c32508c2388f7aa4071ba46a1503ba88234bc1fb8d2a9ee3480c69984051c09365e30c8d97080a0fdca3d4d97a8461864697841108e237a230cc363207601b42b6806f03de01c4a1183f106ce15c4076861908e251e430688410cfe0c1c2848d9707e635ac6e18d991ee2386a6cbc3630ada07bc6df8d671b2e3dc46fb5479a85a51fa30cc0ed28461a843068619285a382281dc04528460fc4050903b075e176c2f1822f01da0fc41ae836728f250b4a3e9261290f3824a3fcdf307e6385a81dc3f1008a02841b4857306ba0d9ca3f94892076522ca438052a07715cc1b483f1008a51fca4480a128460d741b39479260e06cc81d93550451))) (q (q (ReplayFast.packedGroup 6 0x66408842e98ada15c432192ef00fe4cac17991af233e108c281423d9a6a108c11e42339d2235ea116ce3d0dd251a400640658d1e1a5c721403d800238149c38e170016000470293871c2e0ec4385857306d615b42b282150c2e1a8c7c494348017387437486f51c3e51a470a4001801600f4119800100ca385c1168e1d05d2354c92483bb057e360ca3187cf23da186406e8d6b1f62386c3418e208777375c12e80e71a650ba60059441007a08cc00080651c2e08b470e84431c3218841d4861905d226fc15f879285d317e442c91bf08c638742b287070ae2360c26f84bf181625f4683865b0d4e2032116c617045a19a40228dd704ba34ca032c00b00020ba430680010466002c30c870b0e12085470c80651c36189c32883bb0be218cc31b8e1f1b860f6495a8d5287b3083c2fe83a910b21f3c8f687310d9e486a1ddc00100163864119860d288211b46a9846312f50196000800b0cfa3882000c0010cfe0004119806508b6117401e800b2882186438584430d0610e47188d5b1b9211b406e82532492185c6b78ddd057e523c0a7406580021a0c0328001007a186438584391c720eec1ec80dd1a9609540708d1a87b3358c6a3825501ce3472032c0010d0638e43858001087208cc032884d232220a41ec44398c7a19da1ecc2330bf2188430c8d7701c248b2123d44108850196032852a8003002ca208001048e110c71d4247800208cc01e86190bfa116c1238d3b006647bc3e791ed07b21a4c72443d99a7638cc310825d04aa465c6ef8dcb0da645f472342478466116c000800b288218642b9856d0aca15c41238e3301c235c41ddcb09029d091e30c870b0e12085430684388003002ca2084430016510411983d7048e186434c80010baa11b41ec8d5b08ba0eea1ecc233001651041eb861908b60eee1dd8ce2800308cc005944107ae1864248845b19c625d421e850b161219442fe86270752000491083d90f9e01a42d588310e6219d436c84ab073a413a248c233001651041eb86191c62124430b8e3d0a5e356c22e884d19c61f3c22091ed0faa1cd46e4452f8c321c242b683630dd21bd40068e250dba1b9406e8533253512463858709042a11b42f88d5b08ba25ea123c60d0c321c2c38482150872116c22e85f724ea2402119c2471be608cc6fa86871c0108ce1238df30c1a002c6f694410c321c2c3848215046610e6671897b1791091e0058ded0c32091c6b3814f0fbe1fcc21c448d88c21232221c70b0e0e4f6221cc6191c0212443724247807a091c6e9825d01c234aa123c03d01c234ac12a8dbf00ee091c21c42cb8cee37da0a7c065241500f601e814f1a9e49d46a48df4829f00f40a78d7f009e002c6f6944123a637d42308bc4829f00f41ae856501fe053c6fa92751a9e077c92d414f8016510430c87071b1600f40a78df30c42186400583d708820b2c2ea8617088637f429791bd1b7d14be6fc8df301fe40bc37b9472888700f40a794968597053c01e8df3059610e6a408dfc859700f40a78df30bea002c6f6870b0e12085416585f10c8218e46df85431bed0b2e005803d1bda5104481823388c211b46a7414f8c3208543068bbb0e161c2432689070be100f600594410c321c2c384821504660b2c3068d910596183411985fd029e00f407f800b0c32085421c9449096e4d0c9698f890f9e1f646eb91ed0e9a110c69980450876499c4208d991022387a221c05f285110e607f870b0e1215942b884df1c3a47ac25f890917910b2e119814f007a03fc00594410c3215942b882cb0c2e137c21c862108864b6470e44438e9e46148ff44399c2e38d422d84bf178d0b2e11985fd029e00f400586190e121c1c21c86210c96485c41484b7097e46443a782ca887308cc005944107ae186470b845b17720eee35084408467053c00586190e121c1c1198e190c260ba470b8621242e12dc25f82cb8d863872119c2331b2e053c07f82332686002c1eb86190596191c21e8bbd097612fc71442cb829e03fc1199343001651041eb861924fe3c5425f8bbd121210f421c87e48467053c00594410c3208cc16583bb24fe3c5425f8bbd121210e43f28e3088731c2c384821524ea184c5e48d58877718840a4814f04660b2c310861925b23c52165c7090e0e50aa119c14f01fe002ca2086190aca15c426f8233059614bc5dd42cb85961b4c5e842cb8c2e1c2c383866d1c621d6c0064233896e188490b414f80165104221927f0886053c1628233096e002ca2083d70c3210e430082cb08b62ee41dd8441232220a48ff928f81ce35628ffc62126410b2ea4982c51e2a10e48ff9275059547fe6ee86f71c613c5671e92751abd18062fc86011c6910e602784390c1a18643858709042a364622d8bb912062f2632685f08887053c162800b0ae2159411984d9288218642218e191792354c6a4c0e71b212f262318bb90a724a3a119c14f058a002ca2083d70c321c1c1198e1d1a9247fc6a98bc908823c525e4c2c51c3a1c1c1748bc91c3147fe00592751b2238628f5c7071e2b2ef46f1c6ad17853646005944107ae1864383846d0c1a11046c5cbc317722dfe3308b7e9a9308cc0058d4901ce354a6a4c233001651040a784431c320b1470e87071793118c5e686ad178d216601c944688870b1470e861310b2375c17486f71c2d0ba63438e208467) (ReplayFast.packedGroup 6 0x517c22d80d328dd04466f98e351c6638dc1d3803308b647bc32886250d3646fc4ba880c81a3019400093870072020401e8485288218640688df31b8e00cc2fe845b041e01748f787cf0fb21d3404582511bb63e2471a822d1c6608a43148110845b1a0c71c42299ada371c6228e32822337cc2fe83a7090a01e4a128e330ca21cc434d8e370c7e51a4a3840d180ca00e401e86190e1603446df82551922209c8a7811108c2353c23680dd0baa359c21282ca822300049c38039010200f424294410c322ee4223850b28bd034601e8065000200e430c946f232220a464880d104ba519c6de40d18c3200e4032803d28de46444148c91264218746e886831b9501960009387076200e401e86190e161c2410a8065048e37d4718803308ba356c02581111c7618ec2f886171c7a08b46e4825500ba08a404587452322034437b8d89057e3772116c2470002044471d807f201d04461238001270e38c410a81111b923a4430b8e3d0dea389403f8643233e13dca2c4111848e00f40328df508ba356c00093871c6200e4019861904aa0bb406e8d6e80cb00f4242944100ca110c6fa406580024e1c01e84852882044401c8033010200049c3803d090a019422391e70f9e453c1238233000200e41168dc90c46017494582d30daa46cc006422d800208547488617045908ce0008039007a1214a20825d088637747c4822c80cb00049c38039007a1214a2086191772110c718825525023722000c03d090a510400080650886382a032c0011bd2019470485f9007a121401c808108820e9ca2086190e161c1c22d946f19d225945dc87cf04ba09546ea8dc11f1210e47078e0d0ca218749ae4065800237a401e80651c16116c01c80330c3217f48f787cf229e18341d3870b0e1208544c7820b002e17c43198637046638446e08e0f244e0b046ea406580024e1c3438e12807300e400093870e7234ba01cc03d090a5104000861900ca37a469782471c16039c6a8803908b60d742b683630aca48ac24980e1228e3fb2032c03d090a5104032823d04da110c69c4247807a1214123426d84da00f424294411b2e0ba437a84431c790ba61d8870b0ae60dac2b68565042a389471486130dd21a8c715426d808a18642b683630852499ca07423d80ca00f424294410223110c7184065876200f424294410c321c2c38485650ae208540328111047a37cc719845b0c7617c430b8e3504da388c26c84b91c4612142b685650b8a16ec682426d8ada0d8c174423d8c3215b41b1823d1bee0ba410a87090e160ec431d85f10c2e517211ec073008a0d8c1b3821504da4bbc748861705e6403c11e8e4485e701cc214823b0142499c0d9830084db00f422d8045090a510430c826d1b960bcc71380e71aba00e42dd849285e701cc2148bb90142094c0d98dde84db0854384870b076218ec2f886170c3215b41b1826d05d310a4266929a84db09b43418e2c84db1bd43418e4e822301941d8870b0e12085469b8d3b0c7617c430b80959a7e1ba437a8d4328d234d2032c03d0c32019469b8d2b012a346c42687d30fe6123204ac03d1a56116c242944108da03742ea86171a3a34fc37a8d35012a467c03f8c451a49025627b920280cb1a842ea83eb007a121433786590ada159438384290d321714396403d80ca00f4000809502223822119c61b0c6218cc31b8e0d1c223704328869b041e1cc2088c00128f902560329387288a00f2032c03d012a01946fb86811c01019604a803d00ca03b469d86811a89019604a803d00ca0004a3a8e0c80cb025401e80650c3204447c486850466391211ec6f51c4d08ce38382331b96095464886f51052389c8c884231bc65032119d2ef05e65152088c095007a08cc34284230c8e18641b183671bbe0974088826d1f7e0bf46cf8dcb17420b64a1c4233812a00f43428e270df6377a088c63f2835025601e82e9077603b430e80650c321c1c11e83d923220254088850b0846124412e8bc3283a00cc5bf9276822301942fa80010c320854255825d0c96209c415914f24d204446fc86171d22512c9138dbe822317d430c803310b249dc0888e290c2e3652088c619006609740cf874b2272044402c82331abe03746ba4233842a185c16282328957374c6ec8de10e960b146be4095807a0ba404a449180ca17d430c856d06c6374c42c8d4d01ba4a6a1ecc61d0bea186410a88290c96324412e8dbd1d22185c6f086f52502108c6ec423d80ca17d430c8d27047a20a432586f70de21bec69f94a31a6908f669580650bea18648c888591a3611b437d823c85d30eec07680650bea18642488829104e46448a78f8905d20f646958d3f10b2034468d94111a3d0f667c4919100ca17d430c83d9084a36fc6e6885901a2352ca088d7a87b301948c8861d0ca217d430c84ab041e095402e928b05a60f62255cdbf1ac6216406e8d4a87b3464403285f50c320f647c493471bfa392c1d3940d0d52207a248cf890762019430c870b0ae60dac2b68565042a0f6424886f529061a8ca34917d1b8a324411e945e892334fc7258c9122fa37321eccf890c8e1a5ca4643bb81da01942fa80010c3237a469783bb07b246444148c911b8245f4a2943d98c3221646a886792492383c15f80d11b010eee30e85f50c32375412e9321105220ac8c8926910b2354406e8d6900b2)) (q (ReplayFast.packedGroup 6 0x36e7f68b65250a2b9a013c02703ea07ec547402794c2080458c4017802e178c2f682cb038e036c013843d0a6a16547f393ab0dba0dac7a885b308721a9c8b384231c950dae16580db131a009c00b843d0a6a26541b585af12aa009c21e850b0596005c7f386d3158e24ba1b5c027087a142c16580171fce14d406d895511d223bc37488d084db1b4c56340279336009c4aa81fb11c5009e00b866f132a009c2d390df12a9009e00b866f0b4e0b2c06d8619130225541d883af10ba218439d87ed004e027c13685bd090a110432389070da60cb43814027802e19bc2d382cb01b618644c080270a2616f2165c2cb133610f400b8535132a0b2c4cd88b512aa0e5421e80170a7643fc42d884b24da263421c8f1113410b2e4aa82011169091e8ab8ade829b1fec3f440db825e005c2ed85ed03b6184c3004027890a185c367401f89d2394200bc027002e266c00f8947040621fa00fc0171336009c123836b0a96152400f8679048e071c30c859b0a5605348b386cf0b4616d4340401f804e005c123854913360ecc1da801f25e216d4348401f802e19e44cd4017804e10f4253801f01b610ec00b84ab0fb20b2a06dc43d0b7e129c0e382cb06c60d744b3896d0956036c8a3842489570ec41d787d2803f129c01385e30bb6007c25585950b9216cc004864f0cf912ae00f84a7004e178c2ed864f0cfa10ee4a3887f03fa22b200fc027002f007c00b80a0804f009c266843d0876128c2f4852f095517a621e884d05960d8c070902d084914be30c86d90bd2176c34c80e7230e19b2013c027099b266c443820312a9009e21e802708721f7c2df852f09991f7e251802707620ebc22084ab0d123102013c43d0a72009c3ef44ab887a14cc25584cc90b315942b685c8909b07240e384cc8fbf176c2f686c3087a2554443898d13420cbc35692531bc20b2c859402787620ebc25284410d26009a3a7c6ad2065109642c8954804f0ebc1d884a5087e0cf419f87df004e14cc4264027867e0cf425283af076210fc3ef8027003e05c42f185ed084a1b743a78859910e07dc47147df9f7212ac42c899a895714e42d984390b92165425587de90b315140978678909b1a444cd46798cf222ac0ff887c891b12348224831a61a093412d907a9023097412c8e9684db147c13645258d861492406cedb049a41b23f2c3fd082e3ada3efc5db0bda1b0c2f186dd117e22ec369913a8fb30ec41d78de71a6234b469447d3a8fe3814697840b1bd119f61d7867c8f2745d48c1474f91ae21f409f86d31fc51d362d9874b874207aa374c6d30b562b1a36cc5e90bc619da367c97b090e25b2354d43b058d1a1e84b908507ee4242300c3af076a048c300461787660ebc30b46818d0215fc2de881510961a1c4658ad903f62442292c5250d5244c437690ac8d531ba437b90b48a4b42cc89d86f1225d108e29284228a5720e42698ade899b1334295889c8d4f1b544a1467d8cfa1a8e6738b5a8d3740ec7bd46178b3e185a348c69119d621f2348c20327ed1a1e4a681fb11b91a0647b81fb12c519f61d883af0cfa36ac1fb867f880a3ae233ec3b1075e42dc17990e88a970fc42a546798406080443446758cd63102337c3b10b6a056c7dc93e08c7b165c09484de8c770d242e1463181ba48aa313c5870d62458a2a5c54b048d18661d983af0b3e127c30bc0c508f5184e1c486c483bf0e240ef46018b36137a2fec59f241117e635690048bef1b4c8b98d568b870df47c3452f8e0e071c2d091668a4b1ab4292452b899a235c0fe886e8a4b1abc49a414d8762384c1d78e0106ba0fcca1f814d1c4113660b08500891b475c2de443d891a12848d4843c899b133443e81f1115513360fb81f310d112e619693ac8873164c38383b3076a10e2255c95503fa221a21cc1c9087110f61d883af091a128c21e448d848e25b2236c2851ff10f662d8850086d714942948894848f0f64123848d06d61a4c236424786d6101c20683f5091a091c1d8869301da43a2246c3d9091912462d985950b8d12361d883af281111b61d883af08da42ec20990b688db10041fd90c28887164c2d885c2887316cc2bb44259122256c0fb88ee87b303b4123436b848e0ec41d7836b07b242e487980ed0812439a1ecc0ed07b243041fb910087b30ff41f990cc86d70fc42f185db0c9d091e1d783b106d6091c1dd869128150eee9ee84030832103c85d436b848e0dac34883d907620ebc1dd82ed87ea100475e4247848e0bb2211c9ab0d6224ea1ecc3b1075e4f7a1ddceb7081a3b221b5c3b1075e502a176c3b1075e0bb475d8ec707e63b42176c3b1075e0bb41ff840b21710bb61d883af21820fe48734247848e0ec41d782ec85e7104499c42ed85d23adc1fd8eb885d3101c1fa8ec4848f103c12342118422084c39b42cb8b8216fc8b342c18ee21fec261426d8a2a2692123c3b1075e105420190b68083010495d423d820e040c542408b972e29e408289e480b3016420b808a845b016c11642338bf6192a116c0310316095c04642299ea24e5a107c1f303fa272a088c4db155a1372069c58f0b8903466f591f680cb379437d8e38805f1bdc0178e28807b389437d8ddc807315b42b29426800311c430c8215007a1214a208039010200049c3806501a2190c03f8e910be6185c8079281233e111c27b850b0222) (q (ReplayFast.packedGroup 6 0x503a07dc0011b7606340b68e39049e03ea0b6c18d00da364c0b68e51000236ec1ae83630aca0d9c2b8863524c2393c16782a7045a380426f84bf0dd638b496486d528ee318a116c0171b2600046dd8e4f054e0d9c1ae82cf0e161c242b285710c16109c2f88e2d09ba12f4498418d845a38b411f818d24ba38e20c6c23f045a38b40b68e510c8e10ac0c68e21082e351493c948c831b08b4716823f000236ec2fd818d1b260d6c3c3882f02da39443428e49085a11d41e98d60885b191c216948c87a700046dd85fb08a611cc721826f0cc506360008dbb0bf608fc1168e2d0ae615941e984d10c221edc7218453031a358423f826f044a1e1c41786630d0a39220c6c23f045a38b426887b707a6175421584751c42105c0c6442b8ada0d8c215940e86b700046dd803b0e121c1c1138603052a0d6c727442b845a38b4215823f02da394427c9303291510ae032856d06c606aca07423f845a38b411f842b085e1d9c6d0442f8ada0d8c09e940e8857388411f8e0102da39443858707085e2ee422d8e430cda1a24215442f847e00046dd8e010c0a00fc0b68e510ae6159422984790d1238e430f87bc8857183ca46423f9c0208fc71c841108123514212c0ed1c4108fe700823f1a8a102c1f5c6951c4108fe31a8e01045a38b40008dbb06ba15941b3857100e64c1c9308d93059e393c26f89f0845b05b4728856d06c60d9c2b8850b045a380411f8da10a06139c1188dd1060e0b84650840d081e38e42158d44847f05b472886ef103638e2116c16d045a18d411f42fb8dde394211fc23f1ca108b60b68e51045a08fe3778e38845b1c2c384860b244a46ba0b6c56d06c61d74a07816d1c7251a4716863f1e161c2c3848073244a3514305840f1c0105b631f816d031b0fac6a2416d8eba368403294691c5a00046dd803104b6016c0c68419011a1d0c8a7917d268e3744169939081f74a046e8406581f63794032931d1ca21bb43798e4f087238b2032cde500021c241ae870706ce38e403286f7285e38b472786df26b6175421740fb847e08b4709823101f638e4032942f09ee38b207dc23f042e08b47098e910c8605b46f280011b7603ec6a2825700620d8c1b386090c16393c70088070f1646fc56e8e2d239e4fe4180422d802e08fc10b870b0e1208b471c863708c617c2116c3d7047e37940008dbb01f6351412b80310e1215b41b183670ae210142fd82fb1b420c0411687450f0a20cc212822685f708fc17d942e847f0b4c6f280011b7603ec6a2825700620d8c1b38dd105fe0bf43ae8e130ff21e3c3ca878524d2201c8998e4f1c5a109427d82270eb617ec71c416d9bca00046dd80fb1a8a095c018836306ce10ec169843d047e374417e816d00fa384c3fc878f0f2a1e1493488072266393c716875b084a4dd471c423f887637940008dbb01f6351412b80310e161c2403f823f1c2648942318e39080a188490344639bca00046dd80fb1a8a095c1ae83670c12182c9ea8e4f287e0a8c5c9443d86c60d9c17f807b060110ee6f280011b7603ec6a282570ada15c421d807f00f6384c6d0843d1ca2142416c84e9174d10f63849324887710ec728843d268e384a21ec43b1ca237446f280011b7603ec6a282570e1618bc21e87950bce1e246d080751aee09fca0f8e48887b3744317843b1ca237940008dbb01f6351412b80310e1249a48df91331c5a10f472788070f06453c2f387891b4201d427d8d770dce09fc31c8e48887b1c1c9ad92a3263a12dc700945b1c7110ee6e880571bca00046dd80fb1a8a095c01880910f1e1e543c287e3100e393c21e807d1c2610ec3ea443d9bca00046dd80fb1a8a095c0188dd100ae02443ca92691b42062c043443b9a8a1f5ca1f92a31c5910e6000870906ba1c1c1b386090d524dea218cb8f062e2e42217d23909a60b1a212c0011b761c1c14a82a30542393c4ee8d928847005c10b870b0e1210041fa8e391c0218dc30585f0829300046dd83fb08020fd47108e391c0210bc2188d61044a390a07dc0ed1bca00042118425265a38e4a1780171c421c2c38484391ba2085c07387330c8217c46b080fb1c92184430e81491c0110e621c86fb1c5910e60008dbb0bf608ec70985431c9210de31c91bc884b108c073868901f5108e7108de5000236ec2b983630aca0d9c2118dd10496109421b8e01080e0fcc7168e13259208ec3448da106023944721847905b2116c5d144379c4210942b98565086e1a24073847e884b38e41fe84131c2638b411d942e884738841b1836701ce108c71c83fd082610247098e2d1c0220b47df44239ac238840008dbb0ae615943448e4308fe09bc2308c0880db00046dd806d1bca4cb412b824b1a8a3ef46e8406d802e00046dd870b0e1201b46a2825b049a38e46e882170e9218dc2f8860b076b1a54700856d06c63884205940e80db0d742b683630aca06b4982806f01da01b40f780e72456216442240fb9c8638840008dbb0ae6159423f8d6108c209bc5fe40f981f203ec1aa913c87670d941ac82c6804f009c8dc8a9903e62c8a147d1b5000909d610f8274817b005c05e828e8763005c0609034875f3dcc736817d1cf908f611e89e90646279211ec329065e2e42045c23d01150dae4e589e903e626d2165c2cb06d63ccc22d8f2c86d7118423190c08597440c79c845d219d) (ReplayFast.packedGroup 6 0xd9c17e8dc705aa061c50d400b800e03b470b80011b5e376c1ae856d0aca0d9c00581a103520b1c6c3913d1c46171415085bb156a0744947400b86c615b4a0781eb1b3a001c0768e17000236bc6ed835d0aca0d9c01c8df300b2388c2e281b90b7623fc1648e350546002c59d4059800e15b41b181eb1b3a00046d78ddb06ba0d9c0d782c71b0e0a840708d6d03c62cda01ccd9d1c2e00046d78ddb06ba0d8c1b383b7080e05b4711823b035e38dc18082c71b0e0b641508b310017078c0708d6c800f007c34b801f000200e400385fb0bea0892003c239003e0524341800b00720ae402c800700ba0b4c00081dd059e20a4413882b0f0a47b493482f505c236e217ac05d00024d1c37084e12436369c170c031044e46ec04642cf8c46192a0eec149007208e415c86d500b1001e16982b90002368c6e5820d0bf6077430e8233000e017c4148dc1268e373c368881f0ca20bd215cc00104aa096c6d14059847200e4005801f02921a0c00080591b66372c311805d0571016611c80390016007c000861d00b2017494582cf229e209c64882258d1a36c202cc0390c3a08e40058149003e00046d18dc3006208cc414882b0f0a49a402c82e11a96089417ac68d1b910b860a480dd1ac507760008da3006218740ee42cf8c3a0ae6945914f104e08ca11cc2390072002c00f81490d0600046928d3b1a46188c2fd824f046620a43c280751a3a03740008d231a3608943468d388473002c2b68363012b038494d407584fe018c11c403980c2007c0a486831c66371c0058039000236bc2b683632536503c07080751a6e093401882b928ca3822005c01f00c20524000835d06ce002c6d78e171b8e0254167816f1a6e51a4205824d006238dc6f9862d047e36740d584f92662486204ace170ae615947118407082a52146f98d3700e6011c170400b8292018400f8039059e002c11f8095082e10246954095a8ae34ca005cf71012a105c00542cf836600042b9835d0aca0d9c073833f067a1a3423f82f502da011c11f83cf09a20b3a17ac36306ce51a48c784f9060d0b86982868d01f7039c07d423f8e121c1c30a9442845b518420b84191c29052600f806102920c2411680dd284508b600f85730aca1c1c6788cbd0d1a45ac1ca847f17fe0e94671818da7721f120a4c149250205b6a16948682931a34940814902de039c023816c82df3dc470b8d3707fe38220b6c5730aca11fc07783d100e249f20a4c5730ada0d8c2b280dd00ee11fc12282410baa0bc41e881eb0022036207dc47f0aca15c495e406d8c4208ca032c227096e4a4a030c693003f00046dd80fb1c2605b471c814900da364c0c68e010c0a08b471683f500c21f3c8f6801f1ba201ac90d92a509c208fc728401f80ca03ec709816d1c7205241168e2d00da364c0008dbb031a380430283f500c21f3c8f682e11a8a12ec2b8856509b61d240b7902f1b42007c67942e1800236ec12687d71ba245f4728422d831a05240b68e3900ca00046dd822d1a8a09346e88749076908b6032816d1c7206cc0a4806d06ba15b41b185650d2a03848a38859227a21120c6c14902da38e407d8065000236ec2b685650ae2182c420818d084e18dc6e8824d1a8a20b40d9869524d5063600b80fb1c2605b471c814900ca182c4208e510c5601b46c980011b761c2c384856d0ae238b427f84e3031a08b44b887e10be2495431b8dd1049a01ac6a2804705b636841709314831b38b40b68e3901f6384c1fd83ea82932eec0b68e3901f6384c03280011b7615b42b881490c6645f498e823f1ba20b4c17a87f90a021e3c3c28841084e181c700943f1c860fcc1128e2101d235820a4cbbb02da38e407d8e130ada15c40a484ff0a12063470083f307d506364168d4507fe0faa0a4c06501f6384c0b68e3917760d6c7288149031a38b41b183670daa2e9c1838637084e3804a1f83f3036638842538548831b3684728836306ce108c0c64149977605b471c80fb1c2601943a48dd10daa1fe43c7878505f638b420181491a890bee5dd80fb1c2601940d5854905f638041f984a71c410bee032800105f636ea1adc16d1c72138411f945085f74c0c9988e4f0c06364a11fc7090c661b720b7c56d0ae205ba116d21b07be374403487491b4105be3a4917d0a1105b60b68e2d05f601940008dbb02de093c12d8dd1205e35120b7c06522fa374407d8e1302de39240b68e2d080220846bb80011b7617ec2a180e51c4105be07d8e1302da38b4384856d0ae205bc6e8883302da0bec716416f85f600046dd824f080210da0b6c0fb1c2608b46a2816d07fa10920b6c22d1a8a01940b7917d1ba205b407d8e13237a18e4724882101c235da116c06502de05b407d8e130c4215b41b18405045a465c27086e105ea503a116c001047e36ea0b7c16d01f6384c2b685711ca205bc6a28405045a368428484e9177d08b60b78d451ca205b41168dd101f6384c202944f080a00046dd86210dae465c11fc7e3105608ca116c0fb1c26019417884050daa2e820b7c16d0c8e01940d9816f01f6384c076882d28f22eea0b7ce5101f6384c2b6836306ce15c46d0850909d205bc0c6cdd1060e0b845d3416f81f6384c0388bbf01420fdc0238e0082db03ec7098065000236ec2b68363049e096c6e88d4501c201c40d980ed014238848a3816f07fa)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xfcc73942b9861a0c7c49e42a7854e0c3c1858878854f21d418a8928854b179410b85ef27390a8e13f89208543242c357891a84f70054012859f1045065649b86b1134d062e3568930830306047408fc7032a3dd20c0c1811ce6062c7c64181830205fc755424987764fd417482ed1d6d08b600c800f045908fe233855b098508ee2d9814e847303fc8b042338d6240ca116c5b300ea035c0f44229946646348d54225a03620220f7c5b3205a005c0f541dd8d5e0c8ca0241cd8946172a04bc09d012e007a0cfd147030f0d54915416f88e2209423e416d80f246c20b3c47d00a600120a7c591093a17220a4c15302ba02f2093c04d08ee0f5407dc6150e4502ae32980ab08a1005e00b8654812b005c9684091802e4b7a046c017258d01ee00b903680ef005c0b34075802e0b7a039c01724bd01c600b86b680cf005c0934065802e09ea02fc0170ccd016e00b86b8805b005c8d24029802e073200fc0170051002ea448742800f1cac2958fa88003007c003800b005a016c000869700bd018626881a50911017e02f941700be0d8c1b382fd2366018411f80651c3e10246fe406580ca1024a194065847e50c2030c05f06c60d9c17e91b32829017e1b38f710c8e05b493c804706c6499c17e94150e121b9436f86e10baa36a48fc4001800e002c02d8065005a00042b2835d06c615b4a078bc100be2eaa000c3630ada503c004800106ba1c1c1b38061034a14ec11482c70d8e5052030c56d06c64a6c1ae856513d62eac0fe863114fd017e101820113d629fc0d2913c80b7001c02f805b001600b4030806728d65052030c00106ce0d7416387090ada0d8c38386c50baa4b94a07405f80b6001c016800106ba15b41b1870706ce017c16484d3277a018403b929a80c315b48d3800922a63ee42a3405f800e002c016805b0e0e27742b6836300124cd4124941480b7007c003800b005a4a04323805b0d2e3dc202dc36306ce01c401c882d01da05b202cc4a90b0a44aa01ec047079d00e63ed8301048100de018805b011900b6016800b000e00dc384856d0ae220cca094037a50200b60058007003e00041ae836700ca0184016822d007200f401b805f1a4634d469f840d1a56185447f868b021e0b1c68f8d3900b2346a02fc0010ae60d742b6856506ce15c420c84111b5a38a46f8861511fe1a2c08782c71b0a38943948059854209bc5bd403d9bb2106469340399a4a10646e2403780020d9c1ae86a5059201941b180371a4634d4151840100b234bc3ae82fd1a420b545c7403780020d9c1ae86a50592019420c84051b5a381c018805f100e00e43c1875d229e1f446cd402f8ec645d46ab402d8016001c000806100ca007c016868d0d2e1a0c01e85f5005e36946938dbd1bae377c039805d077a359406e8d4c805f00f42b98565005e1bec47f8e151be211e401b402d8016001c0008065005901ce3118233104e47b48a785fb00c601d49458ddf05ae0b540a78e471b3e1d747064061803e1a5c3468007001615b41b1806101290196000807300ca3692039c00104b2094c6d140678ada0d8ca074061802e0da42b98565286e011c03388ff00c2028407080e7016211fc1e783d10bba049a030c07300c1019e02385730aca03ea016c35d06ce0b1c5c98067005901ae720850080cf1c242b287070ae21b14363861509b5019612c824f1b790186017943c80bf37641518e2880730d9c1b182ff1bb2371401c8e2a80b3350c0008d231a4e0d8c1b38d2505fe00e6125901080170184005403788b62ee2016c001005a36946da82a51af100b690082a3054e35f2005c0011b5e001c6ed801f06c60d9c0058d3704ae00b46e380370072016471b82ff05ae2e9202cc70906c60d9c3ae863f05fa1b7a01bc0071bb6002c0008daf1a6e095c5dd402d8ada0d8c016940f1a6e00b401c80371be6102c34b8e16806f085c7488ddb1b3a062c02d80011b5e00c412b86151c6a201c219878a805b376c016875d046213e4a368e36805b01ec10b80011b5e34dc0188ddb04ae1c1c704805f007200b40bd808d0e8a46443c288071c6a00dc6f9860500ca4ae201bc0010e120d74383836711fe185416386c4805b376c01c8d37006e00b201cc69702dd00de0008daf1bb60d741b38039006e23fc1648e350546287c0288137033e13447114037800236bc6ed835d06ce0b1c01b4039800236bc6ed835d261203d401bd1991b0d00b600b8d371c12017c0008daf04ae15b41b18df30d36380c6c380f5005a35640248029014e4a6a016c0011b5e095ca11802d01ca385a016c037241a00b2005c0070ada0d8c005803900b2038481180ed2502011c0b6929a80b300046d78ddb1b8e092c93280130086011c6c38df30f2e1e0c8a791ed00b24c4c0338e37012201ac3798e090f02388a033c4e10eba13ec7048e2307ea486a02ccddb000236bc6e3824b06c60d9c16982ff0ff21d747044039801600046d780071bb60d741b183671b3a00e414a82c9058e23fc0218df32046181401f82fd1b8e092c03382270f06453c048880f1c6e4d1c70440399b3a002c0008daf000e376c2b9856d06c615941b3803905460a8471a8d8711fe010c6f9902305fa371c16a80ed01c2039c70b8d6d03de356423d81e308ba2d0201cc00b000e00e403880ed25020284023816d18ed00e66ce8ddb06c6) (ReplayFast.packedGroup 6 0x4b8c0048699051e19ac10f80c901de06bc0d9821b0ae607cc49444e98fea10d621a9077049a3b8a21ac25b049e3a8a124c38919ee17942ee8217002a00742f78215230e41f456f80e701d60b849198e89259e111c8d7824900110b7e56d838512ce13a2152c435054a19642ee82170bde085427b86930e563a2416f842e89ef10d410b821509c6196415284f7188210be217895089ef17942ee85ef1f52164c32791930e3a14e41c386c8886b0a9432c85eb0bca17742f780ed086a1cac7d4859323261c7433b83870d921a6429c9260886b254415280e7230e10ba152c2a512a10e2e23e85dd002a007416c91f9086a14ec05042a587161a4c34b8217042a0a9427b80e701ba10b47448503026203142ca82a10b8a451c0f483a1054d140e21780c50bda244a274c54b09d223c2217c42f116113de1c582a50e5a052e3498697042e007410a813112ce40642ca83850b8a156c983814b1d110a961c586970cb20074011855f09ee407428181310b6616c44b3901901b20a841c280ef06120ae43a882a48a071cb41c544f78abe0e2c3498217042a039c2168e8909ee03140c685b30e5913de4588131085d13a62a48bfb03ee224a213c015003a172c29a853301410e2e2f585e5084e19dc10a90550a06039c1c58f40884f109c07084e901ce196410a84f71dee174c48944f7842e0a8c27b891289d3085c10a8ff705463d6a213c659042e007410a802309c61a542f48ff705463d6c06e80d909d2085410b84e30d2a178c2f2897708fa08ec21389970b7614aa2f4c9130bd217b64ce866112ed17a64898571843e254449685711162179e1c292988bc7085c10a880d0009176e10b91351eda0a8c83f45d39eda09bc7ad4573913e228c10f88a08ae308040f989970476237a2b6cb5b0d4644442088eda8ab7005401286cb0a7e04da2a5cbfb20dd15264698bfb12b9150e98b905f2016093475a452f842e085483f9051049a3bb226fc217042a42b482f824f20150636059868d0bba00542f780230192063416fc36b263e2b7c29781230d9106362a493c10542150c0c688f311b2137c33082de831b0e4c0fd83a5130e06344d84543918e07ec48c42a1a7820e541d287c30f8a450c425854b09be07dc2a1858923064014438915b0541150e2a184cd1101152e9e088f303ee4eb444b84cd1359152648f890d12be252413383810cc248fc8c1454391b22b544c1452f8d1a144a295c217042a41d4820824d1dc1144e98f833e8a07085c10a908120aa093477744fb8702460c3308f4a89ef09bc78f44e9800a3c64230905089cf085c10a868d0d12138e418930d1fee095482544df91b2460c46344db865a17e2248c59524521a5c24844d389360b6434685ca899b16c49028535092d12fe809884922864452255cf0f15a9125e34b85c68913213c42a87ab0f96456223ac32320090be6299925085ef0be417b836c80db10140364473801e46c2237c57f0d5e47cc8bf436b87124f920c3c1e903ce157c0c341758026003c0ba420f86d611bc52f820f160d11be0f881f714f9118e24f88fc887b0e5c975430d8b2e0c3221dc5a721bd10e6085862685e7102417942b9857223e221bc30f280d07962d781e4815711bc055429d86f20a7214bc37f052d060e188818284fb0e5c13e4091870a0242219c31d1df510b61848e9e884b1b5413e436986d21094216442f8402265a216c89b03ee21921b4d15f114d0bee1b482fb10f10fae18b93ac877b0c2c14292fc871709bc48942e18d121a4c62042b9857224a418989268437086c10a92f685af12d452042cf8b0e042c11942a783560cf20c5c6b30d56174a099d0490f8504c616b82e1116210b409883eb0bba005401285ef042a04cc96e4131885a0b5c17088b10bba005401285ef0d8a04c41c583bd228a0a9c0c582cf1b1a363c8b883a108490fae1f58424877b177400a80250bde1b14098914503160ef2216c30905ae0b8445881fd084a3ee444b88770b1a0e3c1f585f911110b5e17085350b6217942f7842d1ea2056c36f85050a06158416b9228885b22c40f982e10a6a17742f788f3094e48146d485cb0b22239436186ad0d1a236400a8023118e032433080b71e7510960fe81f310d50ef61678f9285ff16cc0f542e1916210942f785e50dba085c10d842d06120c8c18182ff05c20d541d083bd03e623321dec21b042a0ef2216c42d03fa07cc4468f5111d510b61ba93ac884b109418b832d11f510ae2c7853b07a510961ca842521fe2642212c39511620dd48a64423894248a21f5c58f0a5a0f4a1efc5850d5a143ca0243d3894e48a21dec2c702524cba1ddc5330b950ed6069858f1dd50da617d88650402224a1b3c28515750bd62bf92fe85d3212c8ef42cf859e0bd444442cf859e0ba449841df8b42077a190cfad0e050a9e1538927127a0c8443b435b8eea3a6a1a5c3790f7d0c3624b9294832b128c365418b832a1abc0c5430792de409446042f585ea21d217dc2fb040607fc45342fb918207f44ae42f582162192176c2ed0326066c0ce8e6c85db0bb475681911ce90bb60cc818f1f1d0ba608188b685c3085c00e8025043605c49a8817485bf214442a87a10f964dcc1a583a485b316447ac42d78bca007425091ae859f041408388a285930b241678f9d08163e5a167c3f907fe3e62164ce711cde)) (q (ReplayFast.packedGroup 6 0x18fc16844218b6610842c7814b092e034a210c421131508e62c982388843131c210872b098e0bec4cf44218296114c02f83a70752434c87b83cf079a003c21044e7874e0eb451986b523f9137e17d8898898f131c4c544d380be25aa263c05f0a4225aa11cc72b0b8d052e285839509be14d4296814b11160cbc0fb88e7004626a448b8377098d052e2d8814b0b2a160c1ca83a7075a007426982fb11ea226448e8fb9065e0dcc4a28925074a1f0c3e2842507ba0a1426182391271052e00e82fb0295137e28584a11325134e1d683ab038216bc0fb8809113221cc4249182898f45b48c144b1894223b2257c75509850ae628d84a08297230c0fe889880bf017c47084a302960e9c1d685b300461b2c4cf898b0b0a0bec80986ad0a16143c291884f132622143fd809f02b60ae426344a1872a10d61d683a908691256369935921fd10d636990ff0b564d62186c7b90619109e8fe87188763460c33088510fd611aa0a5c05f074e0eb446a84a30b661b2c4ab814b11523d3c285890f004625842c283810d5a47f479e414b80be23540a5802312c1052e251805f11aa16cc36589570b0e0e9c1d683b110f614fc04f86ad1e22213c3fd84c701fe13040db850f02950ec6251805f11aa16cc3658957020a161c1d383ad0a463c448fd84c287171a9438b865925810da635691fc854716cc2ca85c88297056c4ac405f92a6052c02f81f3116641f44bc414b86d2017c2c984a305f216bc0e0899312a6221456a81f310b622cc0a5838903b6160c4c540bf8e56172a02fc05f054616541c580bf13250e2e25182f8854707c445940bf8752146c05f82a286d307dc4a9430d90b643fa16fc83b0dfd0a8e0e083ad075616b428d87b910020a8a16dc5950b89017e4cf82df0382017c250887b0b5e0c3416d8956861b0eb41d585850a1e20244ac884905f23c442ca88a885b70b6c18685af0382034c1b4856915aa468c42d894b0b12052a186c5af03820eb41d580ff061a255c091836911522b542c68f04861b0e9c1d683ab0b0a1ab42e8405f8b5e017a183c5910929017e4cf82df09420b6c18385790b1a16242c282f90b8a15a41d8830d0cb247c4424914315aa017c447430d8ad61284186842680bf26144d1805f11790c362b584a1061a22e44bf80c520390c36250839305b60eb41d4830d071622bc36990ff0246217440184f1027a10be04f81b6884f219c441888b07864eda1d8c6a50d5e0ec4213888326be222a213cfe7249a24ca1d8c8af26be22e2183c1c1075a0eac40487b91092216c97f86eb1aad0b7e4cf82df060d0e2e6d48984860f0c1c25183699b52264a183c1c1131616bc15242fb874e0eb4356858523fa404a15cc0ff036d02fe15c80be812f1ee404b42db8a1614cc29f82db05be223a152c58505490b7e2d683ad07521b4c15c84ea85b714cc4c9850b0b5a0a8c15cc80310ba2b52152c3a7075a0eac3568f030ab90a8e1d683a9027e13b204bc801012d0a868568ee904a241ea11ed2470479052e1d583ad0f7102fe2a7854d012f1b4c275405f878614f42cb8123103a052c81484b1095e017c05f80970c9a111a147c317063a0c4450e427b842a407c05842498226085201bc5b300ee07aa005c62f001600da116c57f1e86411210dc1591e9a06d406a80d700cd03e60e380f90aed085e0ba82da802b00541164097802a025a0a4c015029107be00a81ee842b00541d840bd802a02f200bc015002d024600a809080f7005403d4077802a01da03ac01500e901ce00a807280e300540384067802a019a032c01500c9017e00a805e80b7005402d402d802a00b2014c0150051007e00a801e831b04a429e814b861a15bc8d1413183ae07641aa855f03d502562ce938c804b165490240238b6600762c984a72481005648289130bd6177400a801d042a008c012868d0d1e04c40a580e1012a19b40c680a11e9215c4001418d81ce038404f82fb04f6167c35d856b033d02560a580e701c2008c01281310d121a3c34685eb0bca177400e85ef230e19ac17d8f4d1e92027c8cf8095031a50240d781b309be086c15c418d804a052c01180e7230e04c417d809f12d1052e273802482631a3c34685eb0bba08ec2d985c90b2619b2012c2a5004a085c10a8ff1043e2544490892d06e60e4483f8693086a41dc0738259074a1f144258131133a47948c188b10bce25da098d1870e5610ba012c2a50262032c2f585e50cee0da4151824f004a44a2098c2a502620a3c1834131854a17ac2f2821501c23d5412786771ece009634985da804704c40c680250492237c4a880e701da007401180d9054a17ac2f2821503f607cc4cb88b10716165433b85db02960a842d8824b000504c60c680e7004a09241528217042a3fc410f895123c224b416f8130831b009415283070d2a06321b4c217042a3fc47aa82a320990c1e10b821509d106360128249031a4782147c6930a5d063600e802301b203bc14780c50b2a085415282171d260c240c6852e851f04c44a8402589ce039c2ee85eb049219b400a801d004a0a3c2cf85fd12a20c1c26981af260e14e44114307a3aa237a147c0e70bba17ac33686890d1e1a342f285ef060e0da426984270a7606cc36e85248493237c00e802301b217ac2f285dd002a0854124830706d2129c7d4872b0a7614fc92c86770c9e) (ReplayFast.packedGroup 6 0xa3e2f7828f0bd917be147832f0646286a2f6ca250652317a2f5d23b18e61ab463742e385c61fc2272c56109c90b8e55682e284bb097415044cb88f6132c23f44c58d5a13122f4cdab05e619fc85b45e5872a0e749fd45e38ac602c2259c021096629022cec15f0b390f061e093208bbb411464a45db8af615f45b045d38d6a2d822e8c31b1ed50b7e36a82de8b8f121c390459d82aa007a2b9c3e5087d15c682286d506223c321b3c30f06cd065e36a9235208904de00d800f026d03de01080f7032d15be52c8d0e8abb148435887048ab7147c609429b8f3a0dc41c8826705364e7a2a9c6d51931153e36a8ba6891b169c246454ba62221722a4c53f060d034e29d80d28a5f1abc3568c8a878b0f1423e44a187221282295c22d1959097612e9366875b03f400f418b87260eb202fc05f0315070e02f81c28a4b017c397450380be202a27bc05f103d13c602f873089cf017c8ec44d3819604f495644c788361edc80c44c3876e130214ec84b274247c42a9829c89430e3c6154475865211ba1e1cbd1043e32121d6c38f168d0e2e1c5871487571b545a3434d8a461ab471f8f10829b1abc23a40a7851a3a62024d17b1aad00de2ca8967227a01241d08037014e40b204bcf3d22ea411202fc05f029a0eb41d583c30d7a025c42d83a1208a250204bc3c3012e0d341f18992812f017c0a685810a2a025a1e1c05f029a08040fa88d4875314f404f83c30932111a098c1030652459202fc05f026226621d3c07703cd0bee8b483bc826304c4459424788e23a22098c2fb0262130c28f84a1074e091a17dc3a90262142c26382fb0a4e22644b082e30fe212b40979237249e07ec47a42fba2ee0bea263c4c70a4e14548bb888e898f14544d742478a4e091a261c51f12ad128628a84a0875304c41d484c282a3076c601835706aa030405d8150898714544c942398bfa03142cf80c7022608e2250c51f13450ea617d85a70afe0eb41d583a903b60b8c1aa836f0d4a0f8c38a88491012070447043a98262147c1d443b182420f6c56d821502be024c0db43a985f6255c1d3c1fb09da239a17dc1310a4e2212152c5b5095a166c0e381e9228e067c03883632651091e28f888a82630bec459814d048e264c1d883a7110a17f42bf85a7075a0eac09883a9038207ec4048849054a0dbc38b890f0cc2252a152c131075215fc1d583ad0b4e070440488490bfa076c26382a512fd0ea62fe857f075212840eb43a98bfa0e1426988cf0752239a098c15b07c63d24098835f06aa13c21d3c5a701fe0e9c028850309ee0ea426181c1110a048408984e7119d140e2cd811b0246140a1d3c0ff074e13dc2cd87f1023604b4281c87b03f621b426fc5b5086a07a426f819e874f1c3402f83a709861cb46ff44f792ae222c0fd811f0226239c273c4351e910ec60fc899309ee0ea410188d5125616d41c284672532252c1d8922b03ae158c09584e6876315fc05983b1121d13de27b820312ad13de0fc8993040604bc46a892b1f7208b449f4247848e0d360a6895304062212123c14d11660bec4c9824709ee048c07f85a703820d344c544f795be267a123c5a7074e13b447a8adf22ee41f407f88e7024e236c1a68def048e121c29b800889db056c1f18f4906be0d54276813109e344f4060856101fa10d2276c11f022610d2273c435030e451c03883610161130e1d683ab0b0a1d541d383ad0b0a130a26fc0bb00e1134e2cd857f03b2128605984a0896345748c144678966059408c92c4848f15f41d383ab048e4e8c2334247874e0eb43f487fb048d12be0a9815d042905460a8843500ea079a0c3c435030d0ec61d383ab076112861d383ab11920ec446d4239a4560d5421a81e7033e055c11c8074886b035c21a449b9e9a0d1421ac0d5003d0ea62c284e6869b0e9c1d683ab0af612ba13dc3450742166c0f3914702c615ac10a827b05710d1606b834485f712844a942e786ca02c215cc02d1ff908e62b5827a83df035c28141278712168409381df00a206241ea861106d5053602f8998821f08d41734097812e0d3421a4097875a0ea41d585ab012d02fe233814d0985017e4a9805f021e134a02fc5b1017e164402f84d303de142c2968535047222e424d82fb0b921cac4614239817e164424d85c90e5607f426f41efa04202fe05f8978821f0e54278899280bf08e426981ef05f602fc02f839509e20ae424d897f130a0b8c3f88c030c2a043a15cc595240a264a11cc4d303de0bec05f82391106222c24d83951b5213c4447423983de134c17d870d0b2a02fc02f83a707520ae411c897f1346126c2d885c5253217f41aa838513ba24cc35781f711ce07aca0b8061217908e611c84ed1b5108e605f82b9130a134c294929906aa07dc25885b3205a4cd428141ef847213dc2fe868d09ee1cac2ca849b09a60e5427889af240a22646d4878d253223f41aa805103de07dc47a44f78936165426985c90b6219d427b89ae847316540e384d3017e017c1d383a913120e54278872b0e0e461c56f8c41130a02ac4f385b10aee42fc279823885f7148417d450381aa00b42fe44f78a32128226fc4df111513b605f849d12f11086026915082970d544b340bf894e10840a580be88431084276899e89e3146421a44ed91c216241d683ab038216bc3dd8853098f460c48a44978a02))) (q (q (ReplayFast.packedGroup 6 0xf2c227801e8cbf0d3c9c591da89e307f4577449783fa2a62025c3890b4246840254425892e3d2216ec6d31e1a4c6a144d3ad15f1087636a839506e245346ab403b80763142109c39504262a9c0f98b2d1f724ffc62c421397ba0dcc2d09177071244f462b80ff0d622e34348916923b500ee6088037043a1b743848caf062e1c2c27080b704ce0dd42c586d501be1f0c3e287af084a0b743b7879d04260a2c14486730ce2075467d82710cbe00ec27b84f10ed21e0c113843d24c6043a385c375275a343a384c70b0dda2bbc662877306e61b549d680df191a1f0c27691431aae2cea376cac3198a319a36ec21d0dba2fbc185828506e210943e191f48d6f2fbc185828506e210943d386b68dbb087414dc3710646037c3e18559195d0a5e3d48708843b00dc3768297182207cc05b826706ea162c1c88c87070e0a3419986dd0d221f143b7879d04390a5e608858b0722099c05b829705361c263e280de85370dd40df876f05360752376c6ed0e111c2e54c8cc517cd1c2601b8aef0df7331464346ed98222bbc8c380b30646099c1b880df0f8a1e74138821f17a51b9613383710646037c3e2879d04e2087c37246e986ee0c2c14e900c86a70d4c1a186de8dbb2c4c36e8b9a8dcf0dd425c46e5a75a2f6236fc395274d1b761d080a68db307cc57746d18dae0c6c0a293450f6a043a367c37b27111b2e66f8e8d1f5e10e2364c31f0b851b161bb85891fd11af6049801e8d770a349b446b98dae4d1428787ff20a51ace08586b2822b0454092801e8d6f30545f786b38d620ef2355cbf9016e2b42354c3111f051a9e2d586d32292462c79e469b873a11aa33fce8913dd131625484c4897743fc42d884b22fe2874097874f147100de01b8a3688d71e4c87f41df897226d201bca4b14aa19fc01180371536129c34d89b913ea28642c580b70cc24794424885110a6450c3f5873d03aa0e5487f8a151f7236a450481df14261b5477a86ad0aae472425d846a8d3719fc01b8023138627fc34d8a568d2b198434a9182806f008c0f08a1113fe0e5452b85890962053418b8a23070a00da33fc67f248a270a348c32d074919fe50886a706ee19fc42887a113fe198467d8691016640ac511467f8b12460c38a86ad0d5e19fa353ca570e5600748c38c410b4616c4059865902e6216c3ce8cfb13fd05ce0b990ae8d474ccc8c1469b8cc2460c05b8695a4262142348c5890d1f0e440a6466fa1fe215c3374653838216b428784a90ca51a2e92589c28d0b1a9453445d1863608d408785d103c64ba210ec21d03a91a0650486db142913762c784dc8cff280409789f682330e148b08119042a48aa186c4a9061919f62ac87c28cf30dec3df466f8a1e4e1201bc9d7006e28aa336d0c32202103c7694667944e1b5c5224663937a28e40858a1c8caf28ac18b8a3683bf077c5054517a11e3cac22e909c825704ac21a447588ea2abc0838ae288eb040c0828c8285731a9467b427b8406050466340778a2e11d2039c22f19fd00b61a2827b01aa01cc15c802d06ae030410a80771f6d068e35a81a28c831db43b886411011195606e91868ca7406c3dd4141840605021a7c371043e4ddc1a782a88ca34bec1b546418ff615420a0c22f0c82334c25985a702821944048c707012105062ee885d100632543698141086e4524636812f19a11946619935701e111d6369847481ef2d7498d8a9c81e3335c8c18bf28123461c05d8adf071216840e383a1068a0854016809101ee1994078464d871e0e4c5a040978702025a282c5050c9a275a282c1fb0a09193610184b288d315f43f687c108d1191e18d810e8c5b0e747c846118c5a114227fc61109fd18b632b836c832f0e640cb4217834e085a178c2f123d104c61bd813080db096c0364425872e1092045c17b011508be323822f040607ec4eb422f8c8e18b4117820104063ee44e08a29009e28841168a4e8c5b191c11782010406284431689c2845f191c1008203045e270a325ccc7090e32f2323c5050c8e3ee451b81ff19ae3254565822d009e31b2323c505146e08bc320c1ff1595016e1c3805b0e3d18e664e918317d518d62be857b14990d6e133835a8c630414637462f862e41148a080de8c5b295c0278fb90c5718ac515830b144518ae25889fe81bf0dcc8fa40af8b6a12b423380af01ae037c15c422f8b7208bc07c46278406166e10089c289630ddc25844678b3616d415280c1033d013e2da8467009e030405d84350bc701c40f4404f8b6a119c095818700e210d4027435b86fe06fc142835a8a0b28dc259c1f916a104ae1c2812b03ad03e62da8707188216848c38fbb015603e426f422f8b6a071c39686e50b420e248c38adf1f76137c08c85cd01f212cc05580f083bf0c5c504404fa28e0d842f1819e809708bc027804b03bd0df654d837d17bd0f9e15b911a85e34acc1f382f10a09188e4088ee88c3f1ac45ba46198abe4a4230bc5d922f1184e31f92f28c234cfc280460fa502390418142a1808e4fc212ec2a104ba3ad412a905e8c1300143048259049641a2304d097049e415a303c57f0afa293a1bec37d06f62b4a206c419081a3ae2301c561242118062bd8aea8a130b4428445fb8afe160456945f58b0215ec566449782b616d424b924e8be3011c02881b68bdf014409c45ed8baa0f52078c0f106d5) (ReplayFast.packedGroup 6 0x344c608831f072a00ec0bb91210f921e643e2879d0f861e8c172849f08a6087c029826726920a7405986590cb619740b3805f16da0704108939f050e123c3f9850280bf08dc141861d04c1014e10f831f072a170c01d817722421f1442587c322860b9424f845312462cb462b8d572296189401a865900a61cb4805916f067e3554553403590961ea43ce831f053a0d3c13a871323ca09ac134803500be1d5c05c4497a47a09ca206c40d1d2a411c12a8ff285cb2f4c6088c871a020de401d82e5063e44843e2884b0076460c68942e597f2087c5fc82e519990c3e200830e88970d5c3af44338026003c0bc4275a33a09d4610440d881a093c12d8ea4881b41e41268ee484a710341298259049641da129d04304a63fc2206d0a72006093c82e4401880210343364401880e104c20a8ebc86973b4c7f784011d890c3e9dd8ed085cb30e4670826709f50b3e008922e857303d490a42ada3ba4a7c077403980720bf2154d1e303d50a960bd86dc853707f455342898126129429b857284fb075407f81b9036a027c2a0427188c23ca2121d0fb21b2443c10cc3f30011070e39f855c80f73d241ed8434809301d42b0855f03d607a41af80d7086a01ec07e403b8076070c0248bf903fa41f454c404999aa012401d866b038605ec10c930b070e4d2c352936d20fa07f45618af50a4640fc42187cb01be2a9a10cccd5038601241c3803b26961a94121907d1f7207f41ca8af90da6146c87f832f1e19070e6088cd5048601241c3803b26961a941b9839514aa08640e1815b07b63d2406a80d7086a045404c81b725aa142c657883f0749070e02483870486295410c81c306e6012401d866b26da09c465a83eb1a2909c60df8049007619ac1ca838726961a9424f8587044632dc18b870a838701241c3824314aa08641ca803b25324d2c352866b26da0a5457a81c325ce2be446290fe84873354138803b00920e1c94c8aee844716ac28784a921fe0c3442d844907ba130c9e441c38dda28ba01dcc1100763352084c6d507321c9c42e88030b1606fc548830d0212051c22584e6807700ec0e181fd04462bbc0bd930b06e60124027812f0dc24cec2a293ad0ade0cf4852422383fa0dcc0488fb915f2087619793ac84330a347a68159068a0ccc06a8115042500ee01d8d008387070c66a4213a6d606d20e1c049038605ec662803b01b5070e2e8803681f30e1c38d40499822321c66a80f90432070c3b98049042619ac24f833700a60194370933b2012087c5d482931719019629884ad00ca1092109c17b04260a4c628421999aa070c14d80f9009245dc0e182190439070e02480f902f6070c0ac8fb9068a045c121822319a9090e2cc824280a7014c9c741c3838609c466a41178522045c7db427183e62db20e1c0f9009245dc577413184ce02dc1bf82770b5e1e6a024cc8703861dcc09880f906f201241388cdb15a2326c358810b037e0a1415686cf0f4e337c1f1838d1872099c980427198a2070c3b98293195d01261bc81c30ee604c41388cdb16ae2b4464d86b102160a1436a8049055909c60e18131043a4adc1bc81f316922dcc35987a90f8a1a44589421d8ee62b0c10e8a728387321c09881c304e23ee45538c3918ae31641ca82ce84e3070c0988c39154e08660f98b2c838704c407c817b04323d348a98fb9038619ac24f826581ba40720e1c22319b6070c666422380764ffc68442198262335436c8a7316e6042c358832301be1f143d491db1625070e56886ab0d9504c607c81cf0262070c63887091841070e62880f902f641f409882130ee60e641428379230e2b7c124805701fe41f40e7817b04ce1ca4103877b043213b436a939504fa1c9c3d3885b055218b4106822303850866397803b16ad084e64d803b195104c607c86fb02f641f48c38adf042602cc07f83790262099c10f832704e21e7c3d582b9055d084e5da803b179504c61098c3881f303e40988bf9092e2812098cc8704ca28f407c82891936086461c86d507322b4408181bf050a0c3c1bc82670c5a4c043d8876d0f4e10cc17287250262337c09e8ccd0d4a16d40f583552695099607c828904ca4c2c52a81fd154e0a4e1bc867d01bd099651781fd1585090e335849f08fd086642280f981f22f9c1448bef050a28145fc930b071216845ee821915be3eec07f86b72726173426f8c16843328145fc81f7164503e602582890432461c05d8fbb2616195407c8c7106e64eb42f18c8c81f3461c0738cf707124a6401b8adf06724c2c12180f90dc2474499d8eb303364292121d18701ce19541c49299006e02cc56f80ff1f760ce4985869304860a941328c9b086e337a132c3790712168495783a50dca1f145c6879d0f52197a121c13704821c7a10cd18701762b7c144833900960e240e3870719ee039c14983a306da099410c85cf0bbe310412186931d120d2a2f1c5b50bc50a2666a92db0e6621147dc82888e670e2494c8733006d11fe05e847e8e4b2b44355858b03a90a26392873d03fa0a2239ed3ad14b51cce04885d183ee2db22d7c7a30f5e17421a5cb1317362ea40e085af06951cc604f853d03791cbe5b28ca90e5307042d787be8e3f3a245e943a787420e9a38bc51b05b90d0e1a187408dbb146c2b7448180a6470424040a78666029a367c4390ffa1b3a23fc47d08fe)) (q (ReplayFast.packedGroup 6 0x4247f64261852a0424013857922b615ec2c0857f08b20984013857922b617d222cc1fb08b1098613085fa88b329d41308a6e804f0a5401380f888ab1f2c12a409784f6166c51b4027804e0a54084402788aa13fc0978cc5004e2dbc013809688ab009c1e2c4c316a10c3621993f3235a032204ec125013a06f212ac3730d2107d62a58b5c828f47cc911402789ce04bc2f3830d03f607e401389fb146a28fc51c822f070207d40a2c6ad0955009e273812f0bce0c340fd85a9052a13fc1cf8481004e1b4c393885b10ba212c3d983c504aa05140a34255828a0952186c1fb03f216a40e084e70bce2b7c662812f230e03fc51a822f14724ecc05981f5073e0c3456a866f10c2115422c84688a070e3c5a5408d812602349b5405b8b423104332805a89ff0ccc35d44f18a2a156a277c6ad1599134697791a70c6e1112267c51f161d095e12b86231d69095e12b937f2015095e12b8811209512669ea864e8763133c1d8448594f60c5c53e44678a3e2fd21d8c47109a20b321b5c2b127a10d1e1ff90f2850745d49f5425d96ba27e2105c283175d050612e820b0a8503e601384810212050407c41d7828a3f5a07cc5b9136605cc09780f90c0e075c0fd8a35147228fc56a86ad068e216c233886081f326cc56f80ff09c204bc52c85b902e6169407c81c1073607ec9ed8a3514722b54337830d10c211545a640f993a6176c4ec89cd073a43fc819826706e618bc42d86a5275a27443ce883906d60c2414680f883af274c4ec84bf13bd050610181f90b7205cc0a08b4e812f2c745a1809716d103c604c86bc804f009c24c84810212075c1d8848503f608045388cc515b62c840788b76890b050452943b1804e334a0fac1411475075e013849919fd03c60598694804f009c0fd80f082434bbc27f40f1804e03c40fa812f159503c601385a90932042424280f109de0e14117812103ae4f6c1ed83b1042a142c29b809302be00240da848706122b642de8b7d17ea205c32486ad14d113be1c2822f0242075c9ed83db1992147c35683b1042a14dc5f8809302be32ec91181b5109e0c2439d87050c922eb2078c22f198a333c66e83b10a6e00242438721102a212c078402789e212641178481021216e4281820109de14c4094812f24de3fb453283170962009a277c2010a0613bc9e18a6d045e149c1c2812103ae0e441ed82150126057c0da8309096217e458f4527870a04840eb83db16c2404c10a88551636024c0af87cb036a0c2406f450396de13be27784c289e304245a844ef998a08ba24cc4990bce139e0fa81fb1595137e29389bc8933042424c8b508987080453644998402179c536448f8afe15ec5ba448d96a212160fa8aca8903042461981fb1651119e1ee865282e7179c422410982e6042461944578dc2449a229c5e127010d3e01681ef0236079c13ed31301dd088e34b86930c110426084817318d9074e2a1898f04b904260b98109069d055e28a8cc0828f325c3238bb082871b4c2a94109814e114c370839d009216e45658c9519a617742c085150da6123442d885d0ede0f7442588030e76042409481430c96027c29e8baf036e08d48e1907282874bd4094848500922b2c13085970e5a335c89391e50a7a196465e847f0126055c0da8ef30612105c38141098b02334c28a848d090a1b4c0df894f0b4e16e466884a9061a3c448a493af19ae04f40a18147070e088c3258cc707e2154422b81d3021209f43ee830924161c0a111c66b26961a9411144539e92032c1ce8c9517e617745d782670f4a217a1e2c63919250d3e0b9834f07890f7e3568a84878b28dc13d85e715950eb618e903e869f05cc172c1ff146d0a7664a829b9f72334a0b9c1730536307a135c31704d50a6e0b9829d04020a6c558809117c618bc630429b85ca320414d8391191232142358be285cb08e4558429d82e6080c511429b89da2ac20b9c17304020a6c0248aa285370a6c13d8a108537179c1008aa285070cbc32b417382e6029c1008049152618bc55f40a78742029a0efc6d50da632b20b9c1df04f608040b989c3012228ac31789fe83bf05cc83e862682e7077c13d8391045e080414d812f045e0a0c52b817310b6212c9d8429b938227244db846b1389077e2f38a9b0536080410181df13890a6e10082031f7226dc31789ba850f126406b8435017a0f12141c5a514a50a060b1811c84eb142c1394049a2b62b6c06080bb009109ce03d812500f6056c04c81b684d71b5c1ef426986e62a4a132c5810c0109861c386bf2695097e396936e84ab1b6c5ae8805224508de35786ff107620f43ff884b09dd08461bc91b7092d07160a481170179059e24f93a8819f02640d683ac817349242404053800a47040b3405184aa3d1a00bcc8719aa304401d8d1300a6005c5e9403583de119a00bc03b02ee0784172849f08a60c7c10f91210f861f143e487a30f3a1e6401a839104ce4d2413980b30cb2059c24787ef0eb20144657805f002e13c452a405184ce087c11a862d0502097c0e280ce806b00ec0bb831f22421f144258a330f52087c172849f08a6248c62b8395006a0144616805f005a0a6c50b40518d5e4e6201ac21f0cb219ec344868d238200d482a861d2095005e1d080c5005a23f42fe901d0f1a01440f58017228d017e8a982651e99014e66a8bd30076) (q (ReplayFast.packedGroup 6 0x12dc28f86b10d8e08e43828649001214dc04f81b7137e40f211cc32306e620f442187a90f960aac1a48254845300c40f380b900ce02ac013815502c2057c5a58215071e0a146018b750d620c8c1b98b1502664df412a421b890e15f41dc85c70aae11920f3c1fb00ce014c055803102ce45dc8c38adf038a02cc07f8009017e2da20e2cadf230e09248bb8127051102fe2be8487077214740e288150b7a155c2aa80be838b1f9c1ee823e832f1ad41b9821f063e18ec155416783f6014c0188b5e82b70bec1c794028157019c0298031004e07ec055917727862dbc5b5815b230621248a1819682b72cd40acc6d30a2a0772055c1fb0062169c02980270b72176c055872d0d8e4f2c0ad85bd02ce07140ac8849109e21548a187fb0f96079c21d8b7083cf1ab4726822509520e5412a8b10838b2ddc59e826d16e9059e0b38b60832f10ec5b54167966a09b45b1415b902620548a1884b02b210ec5bb4159a3060bd42e98b3482672cf410f8b148157014c01880670b7201968c380bb15be044c1c485a10e0e071c2db80650e46206422889d50aed019656f91870226168438381c7015615dc25a869f19ed014e0998bf300ce41f46aa813327a617f407f8031004e127c0298c6d00ca16ec0ac83b702b62ec42f58ce522fd056e35a8a3323f613220acc0c5018e17f4089929906b2127c08b859f08c611ec227801f012601e4344868d088215b400440658266019c2d380c51aaa009c114806480a7009c0338167093e04cc83e80c50bfa35546398bb7043e014c2dd85eb0d8e40f419381b1200d04ce033929906de17f407f907d1aaa00c401381fb02662c5c5928b1f15fe1ad4519831f091104ce01881fb091e056409981fb0062009c59c868f165504ce0ad86b5026628ca0adc1fb004e120458183911e26115442a415983f600c40138b3d16ea2cbc58a821f063e037c3e287a90d620aba099c3230911045e93d86bd01dd03de0a98116817300c40138b36812300c458e40678062015a032cbf51762087c0294057891a07ec1e2403180620224032805700ce0a6c64c406780620544044805704022bb202bc06500ae00c42d282650122160405c8f4d068a056406a811700ce007c04c821b036e0c24285853d0c9616f4409881722861cec36990ff0e0646043248b88817304242c08ca50a2a0dec0df85e517d6308c87f80b704ce216c39b876f03aa0a7c14c82dc81230994018815115950196018808902a201942d38091037e042433c8c0f04ce313a048c091159d02267a480d701aa019c044409185d22a92044c15b0a6210bc044406583ce01940df810909c20b4c16f8c3280cb00c40a8810905a603da02fc311050a065a02bc031004e0424032805f012214ac018802700ca017c08480b900ae4c6a05cc22d185101962cb91531e9a0d140ac856b01aa071408b80b9003e019c04c939a80bf00c4084823900be314c03280910b4e0f8c57d40918b6a056c29884ad0a02493c044861326c1019602f81090472335c270802702ee024202fc031021208e409980650b4e0a5c1858acf19322fdc0df805e861732b4174c2010c5e2a5a14bc03100ca169c084823904ca0e740a1872710b6325456581bf0c5a2fca132d3ff0211079e02c8108826730cc11c8395040204ca048c09104022bea048c20104c22b12044c4ad084901661b8826080af0ba442d40318122334402c810909da08e4013803100ae022467f86b1181e34441bc82670cc20f0c24b408980b200c402b81090a1a1ac498d82dd10b60c9c4258a3317a9015e2768c4f0212143462986d317160c9c23740318af6024402c810909da169c11c81cf03c205ec0138adf1f76461c093804b022602ec124849b086a01d402b80930dc2079c1c693c7186632545f981430e4e081442d88610efe18b43f687471a8236dc6fd85bd081600c4044409180b204242768239052e313404893b507224ffc0a68d16812301642768297189a042456f918701fe02cc0488c0d04ca4ffc659429780b213b414b84f10212169c1368c0e852f0c2c1c8857b00b2042427685a706b60a5c0a68d1086b70c2c02c810909da169c56f918701fe02cc0488265052e32b2185c059021213b42d38c4f052f1434136426584ce0dc4185829701be0ef43e286a50f3a194202cc26504020164668426580b22baa130c30b0dbd016602c93cf04c208041324233873a08ca132c26502120a6c6638bf30bca32541ad8c3284cb009c636810b095214342d281bf04ca331c5f986411d3509962de8815198e2fcc3b78e9a81ef03dc43187cb15260de45658aa3157e0c2c8fa405984ca01621f1c1bf1972306402fc2670cf1016602f810904c2080461983e319a23ee4100810b19ae334c286805887c708042d38bf30986042216fc45917e50986565810904c23ee49ff8aec80bf017c100810906f6169c24f866b05be454c7dc834502b215a480e8619016602f41db829101fa03fc9e381d50eda1dc48a187fb07c60e741f7872687c730d49c28c3685bf169c084837b186612ac1f1835526961a942618beb08ce0c442ac82de898706fc1338679192912ae5f981bf08b33254669862d2645017e22c849f0cd6017a22ccacb04c30e54130413382120dc40998a9c84c32afc084837102670c2c09983a4804f0a5407c80270af2456c2be829504c2) (ReplayFast.packedGroup 6 0x24600b80b91ea2065c0ab80231ea2034c215832309420dcc10880df0f86024465c85c31965034e7a884a10b66319464783170b1a401425380d30a5d055e5598ac102be2a9205cc205002f009c00b93ff0452065c7a883730856008c0ab80b884534ffc55881f3166d08962048008832f065c10dc027002d065e0cb821b190a089454681f3162d089625385b301a62fa425f8be48437065c19184a727fe2a5c60c858d03e62c847a885b317da034c7c1821198aa316c2368c2a840b2dac0f98aec832f009c01d801d00463ea42d1853b032d025633580950c32108480e419797c6081410881f3032d08460f98a94832f065c54b42059642065c58f42039faa078c7b2420184022ce43568b3c84031abc30f41ff83fe0f9c15b90a90de644b20ffc6a50f9a0adc88e86f9215503e618780f903fe19b420590cc83ff105c9f141fb804e2f4a0fcc02719dd07d60fa8bd70d5e2e5a0fac6ad0d622e720adc37102b507be0138b6c83d314fc21140b981724eb20e6c53f039906e6369839f2389055e1bb84bf275a0c5c63141098a1e47ec0ab409788d63322048c3110ab1017e0138cae801709340054059804e344a02bc0272675012e2878156806b1cac33a403199aa009e0138201040600c44e18031004e080c0fd80910096017c02c80570062009c1018a1114a600d47dc8a51253a28aa02fc0310a09016604b8031004e080c52b4027804e00c41724027959600c4013805f0212012c02c8057093e01dc0dc805719b23ee41168c9683730d9c14e405f89660162013c1e915a607a42dc80310096015c26f88450cd62b3c0138fb90b6a2aac55c857100be06e409e835503d507a604b8cd680ef00d403b41e78726140a0edc49f02cd076636993cc830f49244df81d882e73dfc9304117813203b4070811682b3198c081863080eb01d40f4415382160b0474d41038206041c566412d951e2aac10f8a7c82371ad43b040ab97d62e7c10f8c5e80e7054c1f44059806228da02bc05900e602ac02581f90406015c2f38b32815701cc0844077a5320d542fe80c5069d01ce02c807700e5025e83e804a80e701640ff820303f20a540398ad318762d641948717086e17ac0168c9c80e701640ff8203009641f4565405980b2012c01885b9021205cc4e781fb1439019e83e8a5680b3012c02c8067093e16e4396804b0bfa03fc06284e1006201cc04b812d02360564055802d03de09f40c341598afe07ec1cf84ba815715fc0ac89d2812f0a542dc86c714b21514357912480e74ffc51f405980620162033c031009641f402cc1db27fe26f2025c04b03f600c40338a36809700c40338091012e01644eb803100ce02ac025807303ce29345278a35072a1b244f641e78062019c52b8a3713fe27bc18f84b080e7284c50589e314320e5418f86b52009012e0188067004e0b848c38adf1f76012c32a80bb01ce04dc1d38241066a19fa02cc03100ce024404b822f00b2276c9ff89d280b300c4033802d004e0814039805903ce08440fa4059946a01645144211804e019c3158a36840b0cd411785b919ee0b841c4918715be3eec91991d101d6039c14786e1088e3bfc84f9087212a4294204866683cf019c0f38a0e812f00c404b41f5940e28c451f837304c1079e1178067141628644fa86810506460a039c22f00ce285451d8a0314ba01cc1ca8a2d04ce198437441db840228da048c0910212273a0e2c6d30a9d070e54184b915d906e635286b10e46166456641a38db607d20cbc50f04d9059e2cb847e82bf0c8c14941578b0a13120aac5851ff504ce2d58a9081f3142c20040bf8b0a068a055c635006d024614a80f880cf05ec13d400b87f2002a032c4330369014e0a481b4806302445f9809100a6019c018802700ca1c340b38661026602fc05586c70bd605542dd84a522261a3488b4155815617ac3638537223e1a3489240bf8012055405f8cbe82ab460c42887eb10a61fb4330821b090e2b6423485a90166300c5a9413382ce019404880670062009c0ab8155278e04ca0aac09f02bd04ce013803100ce0244032870d0afe059c8c18849109e1fec0aa815715b2027c1f888510f42073c0bd86c70bd604cc6689183109e1fec429865319a504ce0aa8661070215fc599820516aa2d4c099877f095211743a3822506a234f413c821f011d055e0aa800902ae4efa0b3c0530122331a032c09100ca335a05fc1231ffa0304171406582ce0194048805300ce00c48bb8adf230e071407f80b3001202fc668416780ca024402980670062009c6358ccf22ee2b7c0e28cc901fe00245d686b1064e19240e191da80cb02440328cd682bf048c7fe853d0e6206dc257833680cb014c03380310b7245dc03241558b4a16a45aa413396662d5435a850d0a0d02460fd80908157048c3f881b91ffa0f1c05d859c812302440fd80aa81730c5c63440ab804e00c403380ab02ce079c05c81332306213c3d5866102aa06e40af8b0f06461abc10f821082bf460c42787ab032e2c320aad18310aa1f2c0aa816102be2c1419b821518061b1c0ed8b0f168a0e3c12a41dba306214c3f688510fd6213c3d586610d5a065c10d84cf001214dc85141338172079c03380ab006208a40dc8b750062009c58a8133047106e60918531095a076c7fe81b9036e0d5c05d8093019d08e61918031004e))))) (q (q (q (ReplayFast.packedGroup 6 0xcb418d8a2482770e1c395813a810b021400441b9888a0d1c004419388e24ad40b3418385de3c8422d8f2282cf1104179800882ab0ee400441518b561b4c28d91c480ef16b40dc404f8a5200260048cbc80470e6418e400983f200240118f51193e16cc00e804e8047008c56b81fd03f200242d98037204208ec1f3804f1492327c7dc854702a22912011c009004601da0a8c70d00ee0e5487f885b10961c3456b81fd23ca4e0c15b80370cb2287c24e804f193e0a041a2816680ef00240278c9f005a00240278c9f1f7201dc2d98f510b2a151c7e04077847e0bd425f830e809f0c5c1698009072a01dc027815102aa060c56b819302be1aa44fe8585085630020c9ca0d085613b421d4183850a16349c18ff90d5230f45068089187d054603b804f02a20556621815f180d02be0578da882a30dc436a8317072a1abc0c18ef50a9a07740c98f8080ef1b5418b82d300121cb411f837700ee0adc0fe8ff515ae0c3c097833906521a7203bc23f062e0b4c03b823902a20c3c16e815509da136a0a8c08902a2005a03bc6d5062e0b4c03b808909d60a0a03bc23f061e0b7413a8422809f002436a8317009e01dc50f8c7f0856129c63c84bf084631ec28580a3084901de0048a43085609cc27584e6809f00240bd81fd15ae165403b812f009e151c1e94077a2d605ec63f8c1d17c23fd425384b118f201dc63a4023804600ea18ec31d0daa0eb48e2883d0a9a4d0204ac72b012a0072275cced22d612e221dcc43187a10ec61f44e797862ef425f8bbe8937126c2738f99082e3e6a273c41108163e8226fce53030a3be216bd1b10032006c16b44db84720c3c0858ad6899f436c93880d088af163413685850b120c1c6aa8278888704e40db43c78e56110a19ac3c705bd098625982a504c10b0619a823504d90a9638681cf009e04bc16082a50a8a1cb402b845689570ddc1c082ae82d316d406b816888070ccc10d434b8d5a143c8e440cf8126033a1a3c34b08060d1c2558ec68993061473c44c58bb25082261c45325610d462858350897718a495041598daa2ae2081c15902062aaa07dc3cd1fca03ea1a1cacd15720d0c56944b5872a0e74132432984721abc11f42c186520b02259c03b00b112561c88494895b429c84b84611e4901460288e671eba09347a9405180a239941278e6280a3096c02844ab88060ff476e4419800a4fb49d28e9c88070d2c1a3841307f63b221a3c417082a0d1a1a5c34b1fde106420190e888532b840f881fd169d08be9258a6d03ee2b2a114c429231d028e2b080a2832308bc0c9819104523ffa117c22f033a3df2252c32f175d066e0cd8e8e89130e4424642f3891217a417987e489432eb40fe8a80893739bc73984091ced117617780090d0e118422d8f208497118422d8f1b1e0e092c79042efa116426422e8f26840b08141774497867a0b1a24ac3931601066e0c9819b1cd639dc1278e68851f0a5c0fe828e892717e457143c187822d42247c027091b161426d44898bd2122420583f31d91122675e83ff2175121e21a92ac890303b4231922888ff2c2c53586e716c50896237822488f7158c423446f802e17aa112d117225e0894871446d8b22053c80e856b202911a62b1919a88cf139490242f785ee470a1e0cc9518662ebc66886d119a504ce2ea92cc819b143c254849480d30e5487f885d100604cc28785ab09521b4c27580690e76216c1ee9033238a130437e8317065a033431083f7078111967f383298bce00da11bc329046d0986018826103fa09f2231c093013206a40d780e701c200a222cc0b101e1115660c8f3d182511462d9819486870c741a1443b985e09ac6124437984e312c618826b188d09ce29a8272885f07f401b42378b561b4c28d823688471ab42c2940486871b541cc86ad075a3fd41a1883a88431abc3568be486a338fc38842e3857e061a124c24905c607cc1a8440186260cd218fc31b06210b7611f82f505ba0c7c135830e87df099411a8310819f069c0674219a20243cc10c90cc864f0ddc7f44289864e0c4c14443c588160f121f3c72b056d0f8e24e8166804f009c96b403b804e00ea01bc027006d0f1e01386aa878b009c24943c3804e4c2a1dec02725b50e9e01392d4871f009c9574389804e2f721bdc02716590d9e0138a1686b7009c62e4351804e2bf21a7c0271a010d260138c2c866b009c5614327804e32a218fc02719450c460138c9a861f009c67a430b804e32d2183c02718ad0bee0138d0e85eb009c67c42e9804e337a104c0270411081e013820685cb009c5ab42e3804e338216fc02719990b760138cc28583009c4e342b7804e291a158c02718210abe0138bf88557009c4f9429f804e2f6214ec02717190a6e0138b848533009c5d44297804e2ed2149c02715a10a3e0138a888513009c5e54283804e2f0213ec02715dd09ee0138d0c84f3009c624426d804e2a9a132c027187109860138a548493009c5bc423f804e33f211cc02718f9048e601812301ee14ec05d84af01e206da017c6f70de200ba117cfa51f16093c7c2422d80fa01bc2204229a13e093c82c4211888a1104102c5390561065e66b81f703fa29d20abc5330b620c1a069c3cf0836011c72d40b9a182106c79940918b2a458200bc027032e005c048803b191a2be468c832322de21543e580df18b1) (ReplayFast.packedGroup 6 0x3ae86490ef063a3b62072cecd05e63b5a06dc5352311018e314806304fe20d2068c2310605030e97085e1093102fe1bb8cff097e12e45e340b7801216542d980eb01ca067a054c5c50af20c9c0cc819d1dbd029e163834c80f74fcc077405f8702087c19281070d6a3ecc05f40599da6118472e404b8b0a0512024c47107c249d43d6403b858e1c0a018ca87091a2bca013c1fd13fd002601d80590062012410d8009014e13fc158804b01b609f40f980b70d2a0dea004c04b006e00242c28031077a07f402f80270bf1017e15880310092012c10d812b069e12c413640498096086c02f84b3095601ec16f82af05ca19848c1885104ca1e841338277066a0124152407b874e12cc0048585071e17e202fc2b100be012c10d80310966078403d83c305121a540f980b315b61004068407b896612c41a7405f85620784025800909660a74132802704f20d242c2831300af1984193404b80760164018821b0012012c02f839100ae01ec24682aa80f70e44004848d051d017e132836703fa179c136404b8012086c025829d04ca017c053838f0919017e247829c8097012c07f84ab0012014c018821b0096049437180090912034403d829e80a7042479e404b84361b8c00484b701fa017c14680a7066603440a0839b091a012c17483db02c206d410980e706b2045a025c0090956086c24f86e3018612dc2c280fd00be0ccc05380d102820e6c2468f3d10a21e8442787fb0d5a0a4c254804b0a1e13040e883b7233a1964054805308f9050624482e480bf0c4414c839100bd03f60048031072e0b4c2c282190bf1030e00482af09120a6a054c009096e086c073816f013e026423e9151059902260da81b706120d4202bc5e70435002613d800903f6086c097805700620bec01d8a9b0971015e10d85b5011209840b5874a8013086c097800901a20d3c25a82b10076092425591830cc2214442a87a10f96095413283352339002610d803b093e0024073816f015204a401483b3022e0f6c07b821900ad02a610d812f1089002601d872d043604bc422800907521a240c64009843604bc42280d1093e49c40f780090152133c1df8ee88153000410d849f0b2e1a2423e844d0c0611e406180a90c7a15d4930863702820ccc07e4009a222432c76d831d001243c48848531280107be10d812f01a249c424f847107960f240f79111000a193c31b880c83df11c410d812f01a249c442282570c9e18dc0a0833305063a9c1f782c103e607ba141c347052d095e141833304ad0a5e20f864f204e18dc126906685073ba41df834721b643f423892ef09c508661d38219052d098e1c18381152504ae1d083450232157c0f5914702c603740954219874e0c7a0d6c661003a2b4a08ecacd02aa2b4c27785850a1612a426087f70ff6450c42790ff06821c52088c3692025033e29a8016817b13141e840818ac2139472083d8808f011c08883ce805302f40678029036606b404f80990102047414284a70146463c088846f007a1b1c0edc1db0432431c17a910484330ca417990d083b743d485e828321d904462c7811083af027c237803d0d8e069c87a82c921d9069e19c830f218d02e623786c721ae446c17a90f8810303b404f811d0366069c014918f01720ccc04c80bd0102033c0d685cb0146098c01e8693050a1b840eb821903e607640ed42198dc2050c0edc2c70485075e37081d703e6335c5d98bad16fa1a8c5cf41d7950e29ec1cc81d6823b06cc0d3809f023a00a205cc09f0052069c0d980b9023b03b4035c5b1014601ac15b40b981022d4401481b30172129c05140b98132027c05e8081019e00a40d981ad1f4e098c8c784a70d26047401e821903b602cc05c90b90772439a05cc30f067202e2131c58f0d81076e08e803d08fe1a34165411d87320f145b840bd805206cc24e85cb204215a40498591034e06b407480f1017a1a3417540fd866e0e8c15a82bd06d903a69e283e9066d033e01481ad0b2a44f41ab9019036603a405d80a3019d020601481a7036606b404040e395d617e457840818b6607ac1af92ad0132038c21a80a301f900a6201802880bf12341854029806206b40d381fb013e024c19b803b01320c240408395023a039c0708adb00522a6c02f8235074a1f243cc927104c5047601d838906b6123422b8307064e047432c866103b609e2047c3f1011d0026207800887a7104400443c58a4200221dfc40b00110ee620480088107020c00443ad882a00221ccc51900110dc62028008868f0ffc004433987fa0022194c3fb00110c761fc8008861f0fdc00442f587ea0022179c3f300110b7620b80088593104c00442c78c9200220a9c58b02a50ade29a8466819b0e5406641038206198a019c0330789018e03184ba803b007401d4007800e00ea142cfa9007504ee09d803a82630e5c09840438b2a40640218822811b06bc0d9808c8507101c0044281a6120b1c1df93e902f109d630692ca837b18442bb41719f9a00242058e8680ff190c03f85b1233d02865d88a7d02162e42037c06f262640c40b8401b837a0bb401b40138026006c050425f8c8618dc0b3423f8042006c06c40f981f2111c004423b8012151c07c423988c2416a105c009093620dc164410382f6040a045c6c7011607d47c941f98b664be4914405780ae097a0eec20b0662)) (q (ReplayFast.packedGroup 6 0xb201dc02d001216cc00e8973029e1a34810803b0a8e08642f281dd074a1f0c3e29143109611540fe825c807700242d9814f093a02a43468693004e40840ca80e9067a0ec423e816701ba505c9564027801216cc810802d039e2fcc0678026805b002401d8a93016e0a8c7a7814b0d1a00b42fe85e700c223f2016c03b17e60e5401d8c09001200ec54980b705461a34349814b1e9e015ca0b802d00aa0a9c057816909da059426381dd042a060a02bc00900762a4c05b85950b66007422881e905f200dc1978057001200ec5498595016e0be4151869302963d3c2d9812b02320244153929700fa4cd4116818904224f9a02bc177043616242109004807700242d98097007612740a7902100ae052ca0b86930425015e02b808b159503a62d9902107420d147a881eb0a8e058c1f140df858e0954196832081170dcc0e14057801216cc01d9021093a3ee429a8da90bca00740ee804515a62b3413181591fea26f2022caf115d61614071403b812e002425380450d2600ec248814b282e01546d4816909da059426382150086059a02ac14b001200b48e182a70b2a1b8402a842b025e07740ba818724ca3a240e2807080ab00242ca8547098e12040b3402d9f723d440168546807700242d9801d00aa0e5401d8fb91ea200dc02b8a8b150211ac543405786e60cac9d68aec807701541ca80090b66007401d8a9d15522a8453b83130b12015a01dc055001216cc00e803b15162a0424284b08077015400484a7065a037c3e187c52286212c01d918320262af45718b5d1b522b9201dc05500120cb406f87c70e760dcc2d9801d012e2b1436f86d502be2bec55b803b04e600da02ac0450d1a1a4c00486830b66007404b81e1153e22945698ac914fa06b4133839d04c6460c27d82c708d621241108e2f22522b3c98082090ce219cc7dc877d09ee0a2c55c4045801216cc00e84a7054617242bc858f008a02cc02a8a9f15a62b240d6826709de4d3a02ac0090b66011406e914706be07b495684a70b960a8c02a8037035606949aa80ce80d34a9c0ba80c880ab002425382a30b66011406e9147074201541c685c9003a15e403440458012129c2d985c90af20a8c00e80451ea200dc565808b06562a0a045c39500d301a402bcaa900ae2a82034caf109622b8202ac05514fa0c6455c405586560c5453d40458012011425380ef01ae16cc2e4858f0ac2172c151801d012e078402a853500d20764370816d011601c41968aca813709441a39064811707840bd8009040e1df46b98535094e16cc153833725f206c4074829502de082c24380eb00560434079817080e3426c75983472125015600484a7055a01142d985c90b1e0a8c00e8037067a077402a81d30115015602a847103ba0cf401b85e50012011425380ef0b6617242c785cb0546007404b807105fe0ebc1af835504ea04cc168816680ab077419e8009094e16cc2e4858f0b96025c2a382ad0bca011407780d50ac20a8c00e805500e20bfc1af835527ce04cc9ad850880e3163c19e93d703ba00dc2858579027a505c1a181670d12060c24981ca80ab00dc09a808b075e3a24038876500a9011600484a70b96142c2d985c90b1e0a8c00e809701c2039c01e8463255a07b48a38037027a499c976835f071a0e84022849706860cf40ee85170af2072c0a68aae812f00242d981c909461144921809701c2039c04d809f255a07b48a3813d12ce0d7c1b08363071a0e848f182f7067a07749b5876b028202a401b808b02a2172c1dd850b00620d0a0a8c6930d1a088c0c88f7d04a620b412584748153002407092ad01ce16cc0a790210d1a20b423e4097801216cc92184510946078404b814f0a92055c349868d04320cf40ee86e1015201a40ec909b001a3acc855803304b642342389008815300242d990210946084c20e88fc812f00242d9924308a2128c054859503d20be401b809706e60cbc0a8821ba75a34420cdcbcd0972342a0a8c00908a216cc92184a30b2a0be40f48037012e0dcc1ca832f074a1f1442587c32286460c87f90131a05025e0a5813d19ae025c2f2839d171204ac61a8c3700be306a04bccd307021a9c04b40a9801216cc921845103c202a429f8533006e01a40cd8a9f15a613bc567839d066205420cdc373072a0cac018c031275a2bea018d3ad006101a653e8a8b150a2a1c1ef858500d102a600485b32486114425185cb0d261a340dc80f9256611c410d803704720e540cd8a8b09421984054419b88e20024123819b067a0ae43a64239959229f40d684e884372b2c00485b322a6179425185cb0d2606e495980f90b8a15e4921845106e6086c18480e2843706ec12380db027a2a2c54286a7150d060e17782390305084e0a58009253217f42f3821303d9052e00492ad05fe03740a542198b660e8481681eb02c60a1a109c0e100c2059a0bec4df031e05f472a41fb83f6063c0be8e8483f713247bc41ef86ea09a20cfd10321d64fe47e8419d80b23b8a0c6c355238d05be10283cd09ae1854745408180123ee42c8808102de06320cccb6903e207dc566418d845e00da040c0090a6a05841998081037505be2ca800882d70ccc146821306aa00e201dc04f0075008e2918022828b0c74878414186f22f7a045c1350115045e29982ec82132ec43568bb681fb3d8c7b4830f1ec1) (ReplayFast.packedGroup 6 0x3b40738009005a172c349868d0bca015c035836f12ce07ba035c6e100d6441c0ef808b001a0c5c138406b99fe0fac652402d813e039c0048015035e14ec80c802d0e720174032c017078101769b282cd277a193a018c01516d22c645a78b3316aa05542548152805b002400a80ed013e039c0d790190a7600f4016805d078220942f281ef00ca07cc018832d09090196582845d08fd01762f28009002a03b404f929f01ce06bc80c853b007a00b4070800300ca01741e08017059a4a0c34c806b03b207140f9822304a6092c23f406b83de1b84121806b1f2a00c40e88f2880d72c1412c81f30909017600a86830cee4a1c2eb86c300b9019637080150c8a4ef4341805d859a0892016c00901ce06bc80c853b03524a7c049809f01da038418283ed0baa4ef43508003059a005c2378143015642c47f082d5210500669ff8b8f08620d4c581400b802a00dc0048023005a14fc29d805d094e002c0b3803f0b7e17040008473236205b492b801901de17842ef80c9038e0b5a02ec3cf0f6e019201fc009094e46c40b68feb24ae006400780ef0d32032480b84651efe33da005c009006e00b429f8023280200dc73f869300ba06d413a8543001200dc02e81b504ea1a4c016853f0a761d943448e7f094e008c00586e1038a2f14006845b21c9002e002803f00e201ac14a800b0b2605cc38e40718bfe1814862403f800a4ff401f8eb880d71d4c11387830f16453c93480871d023a74762880f1d55002e36381f51fa63b5c876906b0016431a02ec693001200dc016853f0a761d9473f84a70046005427a80ef061a119417086c70dc2074c0fa81c501d6015602a90bd068e3b0202ac3bf01c900b60118009006e00540dd801b01ea05e403e84a71f4e009e34981b8804700dc0048535094e3e9c3498023004e06ec00d81b901f213f40c481fe804f0f6c004853508d20384073809f01e201ac05892ed2555008e00485351f4e1a3434984a7004a36a42d8801d002a008c073809f00d600f40138183243d009e582802703e60c8c1968a78804f1b1c2f581db0eba07fa011c1bb003603e407a85ee802b002401380151f72008c01b82731e920cdc07080da804700b40fe80228067311c6538235178d008e0048015094e36a42d9801d1f72009c0168cd70066332464981050d5a008a019c009002a3ee40bd81dd067a129c6d485b3003a009c01681cf006601bc02a805d03061a3428b405d88e20172037c103026a17ac7c9405d86d60b349f382a88067002400a8fb902f6077419e84a71b5216cc00e80270d8e4a0c019805503064f5c0c4811680ab002400a8fb9067a129c6d4802d039e16cc06e92ad03da451c1af937926e100ce00485b3003a009c00a84a71b524a0c7dc81dd067a039c1508182802b00b40138009002a3d4401b81fd015100560198015028600242d9801d19ae1144013802d00aa2eb46658cc919260c6c1a5401580661b8401680090b6600744b984510946009c0e781bf085e05ec00a809f002e14fc0e684d10d261a340dc80f9233e11c430d85d5277a0f542f8804d024a027409e830900de0034038807500ba07442308fa280bb3bf478b8f1d1cbe17fc02e8483011d01d620c84611e2e3c741268e5e80e302fc0cd406f81f211c40e28e8f0dd61032019c03300d3129c004403b8f22059a019c027005a073c00485b300664ab48a383a1007601a40048033255a1e44013803b001210ac20d802d039e4fcc07380330b66451c1d0806f02860d8c0f692ad03920d8417b86e1003a064c0b380eb0d26172c153944d00e20a0410586c708de028404d8ef0807700242d98033228e0d8401d80ef090202642b180b100e901be00485b30066451c1d0835f03da4ab401681cf00de039c10b92ed00764dac00b406f801216cc019914707424ab4013802d039e03bc037842b00d101be01681cf004e002401980ef27e601bc2d9914707420d7c0f692ad083603e411d82a7289a4d5400b406f801216cc019914707420d7c0f692ad003a00b40e786930b92172c2c782a7289a151c061801680670024013802d039e038406e80d701aa05b4037842b0152005c08a80af0d261d94344820b03a2398479b8f3f00663cba057c5b302ce06e49eb816f25f102a60138cc7001216cc00e809180aa335a037c0090b660074013802d006e07f402bccd7198e01566698c330d362fca01dd2ad01de004c0374027801216cc0a7868d00aa00ec00485910bca16cc00e802d004e0dfc810850b093a022c18b86d500ae0e949d6854d0f86025c06f809105f2313a04bcbd517a217e46d48bce81231ebc08784d30879022e6588ba5091a12e46558da91959015e18b8fdc80772ebc004849d015216cc0a786932042164401d82f902d23ee429a82c704820cf40ee9097048e3abc1df9088807700b400485b3003a335c2c6814f093a02a434686930b22009c810850b0076050c370805708a207a40ee814700c31ab46684057858e443c773834721f6505c0b692ac804f009c5f940559f7200ee10c80e8804f00242d9814f005a00744b9849d01521a4c2c88027204200ec2159153002a14fc26685e5236209040b3847100aa2e1c5c184bf1701015629f850b065a0b1c74483a503f206c43e386851d1500ee004849d0b66007401d8fb91b52179402a89e1140e1234500405583fa))) (q (q (ReplayFast.packedGroup 6 0x3e200fc00901c2039c07680990126259c0118469003e0d6405840038012129c00480370a7614fc00d800b002a000c01880370016006c0138033001214d4044815d000614fc01d80090a6a14ec29f8173106e00fc344913f08dd00ce00485350112005c0d581a502ba000c29d853f0d2600cc0b3820b04624fbc05085d504563a22019c003001214d429d803908de00ca01cc0090b7e0072019c0090a7614fc1e686150baa08143498535002e00cc66b8245073e103453e8b9127062eca013c0370016006c00180090a6a14ec29f850b004e00e42df869302ce081426b83cf098e0f340da800f002e175430a8309003a00cc2378245081a01dc5d94039806e002c00d80270006002429d853f002a00e40b381730d1244fc01f820103ea015403582f3068e3b0a035cecf077e42fa02ac167131e001476d824d028a3f2c83081e306763d7a01fc05521da3b5c18e90c68073002429d853f002a00c61e7841b059e03ba017c04b1765009e00480270b2a14fc29a8231005e06c489e8f45089500462068010805f002429f8535046200ba008c0111dca44341df90d68023004401890e120c6018c7b0403187720f4c76b401180224372017cf450605009e004853f0a6a01ac001c0090a6a14ec29f850b01c2039c01480930ed606a40d7803d0006406400b812d0062009c01c8361007e01cc017830501a101ce8e692c3060500be23786c7005e03f40f18fd8807f1cac00e847b0ad20fa422c402f8d8e11bc0d380fd03c63f3a013c0090a6a14fc07381af2032005c29d850b006200f40d480e106ca0a4407880b10ad611ec114801d0d261b1c2378cd701fa078c7e4802f1fb1006e00580370036024c01381a9035e05aa013c09301da039c0708009014611a401380f1022a01ca013c333051a02c41b0835926d6068499b401b806e002c0048465007e002425380090b96009c19981bb02ba006c092816122aa01ac7ab807507a900fe01b800b06660a3400484650a7e14ec29a93d7094e01ec03e8167007e01e439583ed0c7e023203ec53b0a7e0ccc146807d011618cc046c18d0265022e199828d0932193c1aa9365034a0bf203dc23104be059c122833b00f501e603c807a81130694257901880230ee41e98ed4801b1b4c87f8f090df9002e01b800b001a00440048593036614d429d853f066e01f41c380fb094e1cac01f816680fb1a4c34491948023004401b800b001a002429a853b0a7e142c184801500fa0224045808d0cc22a4c0478015013607cc5b4409b8b1205542548110811f062c5c1848d182502360448015011a2bec0f98b76811b07bc9d6408b806e0024006853b0a6a002c008807d011200540458ae903e62d9a045c0370012003429d85350016004403e8089181200540f783090c9a022c5b4848d1615022e1d287c510964d340f98ae28113005466b80890cc2332c5a78c9319922eb4368843681132fdc5fa8beb16322df43688bda810f2a4c3308ac880fb06c40d980090a6a14ec0d5853f0a1601f40438089159e04745644089810e335c1318cd70b1a0224047808d01162ec2047cc9319924d1435692bf1001023666b858d011a022c5fa408d99ae16340458c970dae04c461a408b895205543568426811316345d98cd90d5a0b1c0444087861207cc0438afb15162bdc56282c70d71021e1c980870d8a2b8a043c3930b0a0c9a03ec1b10366002429a853b035614fc2858309002a2da403e808714e229d41358a64810f005404381e716ee2c545928b4b0dae037a043c587002a1ab40448327058e125203ec01519ae2d545338b07167e098c2c682c70dae1ab43808e7b0e3100ce00a80090a762da40678cd714ce2d3c58c91cb16650046005801100110036004800b001a00462328336801b002c01b801100660032034cb690bf22dba020c015152607cc5b4848d164900ce00484a3013e0eec34981b907ca03e4238868d0bca028c2d88121240a164c2bc81950612005401980b300824fc4946801509d2103402c921d01c607cc58e8b6f0d2a2ca2019c0f908e20cdc00a83a30bca00242c985790ace159418480ef01960b3c06c80ad27e20acc0db813d0066106474784e9081a01640f783a50f8a1dbc02281f316d212f40ea84612439016666b80590d5a2fd202cc6610d5a3322019c07d175d00360088009001a16c400e400d8022002c01b8069006600242e58da9061200a4349868d23d2179407c84710f6e106c1e684e9036e03bc30b813d0196003403e86d5173d00ce00485cb1b520c24014869323d2179407c84710f6e106c1e681b701de185409e80cb010e1064747840d05920eb473b80591d4212f4019408780fa335c5d6866116f901f600a81ef074a1f0c3e28779109607945b48aff269a2c52008c00b001200dc04384a7002101ae8d8816d00f5004600a80090052172c008806b079e01f2043c00b001200dc251809f010e17540458071087d022e04385d50012128c04f860b00e206e2043c0150012128c04f85cb002201f41ea806b802a0cdc094806b036d01f634980f8802300440078433036e045419b40758baa01c68cf932700f50196032909880d70c3427a80ee80cb3ac41df908a805b006c3db80f88047044c80c400b801200dc00a802300160384073802d003a461c142856b0a7601940d78099070e4d8c173808c805b) (ReplayFast.packedGroup 6 0xb7419c803109f200cc23081fa806713e40be40319cb211847654021801214cc0018021033900a60048533000605ec00a820f048a0214274841908c2394a012c48b0005008e004852d0a66000c0128765007a4f5c26b83cf079a3f9420d800f0baa185401484ad00623aac0c08371004500c616e8e5708c23ac2014c003048a091c5e38b95020e1ac47c94025801214b429985b1000600540149085004a00bc0aa8013033100be0018015006100a601780288063004c214402f800605ec00a8013045d00a60018029005e000c0bd80150012083c2ca85c90d261a34032845b1d520b74844402f810a3aa41dc845b1d5e1a2475840298006005400484290b2a17243498027010a3abc1dc8ea8804f2eb40fb8b0a804b3aac8428185063a3f1c011c4f9212100860c781851f423ddc1a384f91f3d007e06285fd0f1a04dc9394013800605ec00480e70026010a00dc33d067e020489b4019802a083a00bc00719a500362528002801707f42448a62800f000c006800706ee0872003c00d0012129c00a80190016005c39580070cea0b848c38127003a2da407385a302ce0f5c0664019800607dc0064017964a2c541b984b8801b002400b8595001a000c00f85ad0382129c66885110952006400d8035018a179c66b8c6d0b0a046c6028449261d006e00b800d19a213845f98baf198e006c0108c6d0122002481580e7094e1cac67b82e1024e4cf402d82c504be3a22010c009002e16540068003003e04fc270817b002a0a5410f8325030e04dc918833f1f55006e5d78bf30012005c2ca800315be458466b805f18d9006607f810722c231b200bc003003e07c4565400d803e000c0f88acb0006007c09f8007025e335c11b8c6c8017000c00a817b045d000e0068019002a000c0f784b92511000e004801b0006164424e9205002a00341ca801903de005c005853b0a7e142c01085c908f6012494482c7065a008c1d283330f8e1cec0ef8702804742b409d868900ba4aa430c40218036003400480030b2212749028019002e00541ca81ef001614fc28586930d1a4a24163832d074a1f1c39d87050e06008435286cd01ce077c199828d02920c0418193e70462064a010c0150012006c0018591093a4814005853b001a006400b813b25120e540108333008a07cc1d540218012000c24e847d08e2006c0068591240a006400b813b001614ec7929001214e09bc0204019801a0024005801b0a7614fc0018591093a481400a81c708ca41f494c85fd018a00841ab835506ba03fc0d781b1034a16fc07784cb0d2605b42278167241e091c17e81f500322e9c0ad8b98801b0024005801b0a7614fc0018591093a481400a800d038e41f494c85fd018a008466b836f06ba06bc0d885bf01de132c349816d089e059c9078247160e00bc5d8400d801a000c09d8cd704c60024005801b0a76000c2c8849d240a00545a88cd300963342006c0230012006c0018591093a4814669839f0012002c00d853b0a7e142c0128aab159a1ac453e82c70019009656a885b10960f74004800b003614ec29f8003093a009463785f7012a335a012c0090016006c29d853f0006127421c8f11012a31ca011c0090016006c29d80030b221274902801516d22d545338b330b0e042c1198b268043127406380c508d9006e51b80210036019c001402180420e4c001800906ee27fc0f989c308ca17f411e80ff074a1f143d489ef14461abc8ed400b8012002c001849d0b96031434682d8804300544eb400b8016006e00a868a80170024001800b08ca006a00fc01516a1006e004849d0b9611a48108591240a0054142868d0d26012480e80e70372135400d81ef072a4a2421683a50f8a212c00f804503e62dbc79e8b68803f0ea40948791036d006e5d78009050a335c1318591093a48142e5869320421a3480e80e70372135406e861908d201242d18015048e3a3c21680510666050c6698c950bca2d440f187270346216c11a884b153e3cf42c68399071630d2005c009000612742e58469204216449028015050a1a343498049203a039c06281b9002e0df426a8cd700160ea47a2925708a6006c7478419081a0eb416486eb1dcd006e5d98a7d172217dc583400b8bd61b1c2068bb30142014c5d84003801200dc005801b0006129c011801f0012009407380f9009a0324010802702c236a42214027804a007c01180e701f2013492480b3002e06e407c80090b96028c00a92b3050a1a341be8cd700e2175422983d509ba03fc5d78e8f09d21034043870f03aa1db43bb914310aa45fc3758d571665009600f8023004a002400a80e101f2009c00b828500ad009e0b08da9036e17c411f8138804b03bc04f8029004a183c0b0918e804b002405180250b621362012c0990052027c00480a3004a011c1e880bd0342175439a8302804b00a4004828508d2008c00f802701ee0ed401284c308a61cd40524027813e075c05c402581c2116200fc01f0047002425391a8803f007c0048595030e048c00a80230946009416d85cb01f206e4093807f004e03740608477095e0f549f884c50d0600c40fa8039040600cc7b786ef1ed100ce0f1803280732da45838b11097e2c52019cfdb1f8a018c7ef40319d1e0144206820103c61bd47da8e83049a3f0a013c02501de4064993811f0bd9008e00484c7094e)) (q (ReplayFast.packedGroup 4 0x401180090a66000c0bd868d003500060028023001214b429985b1000605ec00a800f004200940e385950b92000401386830d260cf419f8167051a40ac8b0838509e64acc05980dd01760afc16181bd00220e34014802b00c2335a015c003002a00ac27481f708be01a2015c00700122f3c2c180968053059c9598419021207dc57f8b010d2a2c52013c00302f6144a012c023004a000c0bd8009067e1cac8ca4025800a003c01080090a5a14cc001817b002a06640cb8155041e02140058ebf014e021a010c00f000a008c004852d0a6616c4001817b002a004c19e833f0332083c040801d02aa17240cb869300160b1c1a6808721a9002e0fb800a801f00242968533005e0024001817b00460cf4299833f0102003c3499136801f0024001817b00460cf4299833f0102001429685b1002a059c95984292056458498f85c901ba0b8c16186830022009c274805903ee2da43568b66800b00242968533000600542638429001214cc29683cd1fca008c01282bb09ae0a5426385d50be60f3c015800f083600f43b28003005200840028031010a020c0bf82270f061e14414803500da3cd4019910a806b142c0cf80331e0213e47984033841a09bc54980b502021492018c2bb000a3f9401e80d31daa09bc0e88a928043002429980030042) (q (ReplayFast.packedGroup 3 0x39c6d4803d0852013c165400d8002002425385cb0012129c00085b1000605ec34985c51b5200b419f80810679001600080090b62129c2e280090b1e000400485b1094e0b6c1e3800302f600540cb8199041e172c198868d0d26148c35691192142447c178866920e2093c81c40018012129c00480010a5a14cc2d8800302f60014006833f001e004400e86c7001601ba008c00302f60064007c00302f60054009801e801b00042f3813b001a0024296800b00120014299800319ae003c0538aca801f000c004852d002a0662006c0152519002e00180150332002c0cb4005800a000a000c00300020016198800c8003) (ReplayFast.packedGroup 2 0x140008007000600540fb8b6a800b005c000c0090b62000481080090b6200340ca8001001216c425382db000605ec00a820f000200242d884a705b60f1c00a8003000a002c66b8087001e1984214400f83e22c62006c0050cb2000400485b1094e0b6c0018015001a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31568 : (runProg 6 (evenMask 217) (s31568,get4 s31568 0) p31568).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H2_R1_H2_R1.H3 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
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
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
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
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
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
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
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
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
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
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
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
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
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
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1480 := (m.upC 28 0 [20, 12] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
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
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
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
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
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
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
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
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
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
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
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
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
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
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4145 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4339 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4521 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4557 := (m.poolC true [35, 38] [16] 0 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4589 := (m.poolC true [37, 38] [16] 0 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4625 := (m.poolC true [38, 42] [16] 0 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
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
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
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
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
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
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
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
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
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
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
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
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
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
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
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
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6017 := (m.poolC false [3, 57] [12] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6021 := (m.poolC false [3, 58] [12] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [12] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6393 := (m.poolC false [17, 58] [12] 0 0 (by decide))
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
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 58] [12] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6565 := (m.poolC false [33, 63] [12] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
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
  have Z6653 := (m.poolC false [51, 53] [12] 0 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6705 := (m.poolC false [57, 63] [12] 0 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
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
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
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
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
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
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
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
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h16 h39 h60 h63 h64 h72 h80 h84 h88 h103 h120 h124 h127
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u24 := (R u88 Z1201 88)
  have u87 := (R u120 (R u88 (R u72 Z1237 72) 88) 120)
  have u86 := (R u120 (R u88 (R u72 Z1243 72) 88) 120)
  have u96 := (R u120 (R u88 (R u72 Z1247 72) 88) 120)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have good : Claims4 f s31568 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3718,Z7516,(R u1 Z3 1)⟩,⟨(R u16 Z793 16),(R Z4959 u86 86),(R u16 Z793 16),(R u16 Z793 16)⟩,⟨Z1826,(R Z5466 u86 86),Z1826,Z1826⟩,⟨(R u49 Z2530 49),(R Z6568 u64 64),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z141,Z4086,(R Z7629 u64 64),Z141⟩,⟨(R Z1169 u24 24),(R Z5079 u84 84),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z1975,(R (R Z5617 u39 39) u103 103),Z1975,Z1975⟩,⟨(R u120 Z2874 120),Z6771,(R u120 Z2874 120),(R u120 Z2874 120)⟩⟩,⟨⟨Z460,(R Z4276 u84 84),Z7797,Z460⟩,⟨Z1409,(R (R Z5194 u84 84) u87 87),Z1409,Z1409⟩,⟨Z2237,(R (R Z5791 u39 39) u103 103),Z2237,Z2237⟩,⟨(R u60 Z3076 60),Z6924,(R u60 Z3076 60),(R u60 Z3076 60)⟩⟩,⟨⟨Z568,Z4596,Z568,Z568⟩,⟨(R u29 Z1509 29),(R (R Z5320 u84 84) u86 86),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 Z2333 45),Z6200,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3472,Z7206,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3769,Z7535,(R u65 Z28 65)⟩,⟨Z896,Z4982,Z896,Z896⟩,⟨Z1848,(R Z5516 u87 87),Z1848,Z1848⟩,⟨(R u49 Z2578 49),(R Z6628 u64 64),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R Z191 u84 84),(R Z4130 u86 86),Z7713,(R Z191 u84 84)⟩,⟨Z1321,(R Z5106 u87 87),Z1321,Z1321⟩,⟨(R u120 Z2073 120),Z5666,(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R u113 Z2928 113),Z6812,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z497,(R (R (R Z4390 u39 39) u87 87) u103 103),Z7825,Z497⟩,⟨Z1425,(R Z5216 u86 86),Z1425,Z1425⟩,⟨(R u60 Z2256 60),Z5968,(R u60 Z2256 60),(R u60 Z2256 60)⟩,⟨Z3208,Z6982,Z3208,Z3208⟩⟩,⟨⟨Z593,(R (R Z4644 u39 39) u103 103),Z593,Z593⟩,⟨(R u93 Z1591 93),(R Z5353 u84 84),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u109 Z2365 109),(R Z6292 u64 64),(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3531,Z7266,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3861,(R Z7551 u64 64),(R u65 Z62 65)⟩,⟨(R (R Z983 u84 84) u87 87),Z5012,(R (R Z983 u84 84) u87 87),(R (R Z983 u84 84) u87 87)⟩,⟨Z1867,(R Z5546 u87 87),Z1867,Z1867⟩,⟨(R u113 Z2616 113),Z6684,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u72 Z284 72),Z4170,Z7741,(R u72 Z284 72)⟩,⟨Z1348,Z5132,Z1348,Z1348⟩,⟨Z2157,(R Z5711 u96 96),Z2157,Z2157⟩,⟨Z2992,Z6845,Z2992,Z2992⟩⟩,⟨⟨Z522,(R (R Z4483 u39 39) u103 103),Z522,Z522⟩,⟨(R u29 Z1468 29),Z5249,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R Z2289 u124 124),Z6021,(R Z2289 u124 124),(R Z2289 u124 124)⟩,⟨Z3341,(R Z7033 u64 64),Z3341,Z3341⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4912,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1736,(R Z5377 u84 84),Z1736,Z1736⟩,⟨Z2473,Z6416,Z2473,Z2473⟩,⟨Z3613,Z7323,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3885,Z7589,(R u1 Z99 1)⟩,⟨(R Z1011 u24 24),(R Z5058 u86 86),(R Z1011 u24 24),(R Z1011 u24 24)⟩,⟨Z1940,(R (R Z5590 u39 39) u103 103),Z1940,Z1940⟩,⟨Z2754,(R Z6730 u64 64),Z2754,Z2754⟩⟩,⟨⟨(R u88 (R u72 Z385 72) 88),(R (R Z4223 u39 39) u103 103),Z7763,(R u88 (R u72 Z385 72) 88)⟩,⟨Z1380,(R (R Z5157 u39 39) u103 103),Z1380,Z1380⟩,⟨Z2189,(R Z5745 u96 96),Z2189,Z2189⟩,⟨(R (R Z3048 u124 124) u127 127),(R Z6868 u64 64),(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩,⟨⟨Z548,(R Z4547 u96 96),Z548,Z548⟩,⟨(R u93 Z1490 93),Z5278,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2314 109),(R Z6100 u64 64),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3390,Z7134,Z3390,Z3390⟩⟩,⟨⟨Z724,(R (R Z4937 u84 84) u86 86),Z724,Z724⟩,⟨(R Z1791 u39 39),(R Z5433 u86 86),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u113 Z2512 113),Z6524,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3647,Z7395,Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3733,Z7520,(R u1 Z12 1)⟩,⟨(R u16 (R Z801 u8 8) 16),(R Z4967 u87 87),(R u16 (R Z801 u8 8) 16),(R u16 (R Z801 u8 8) 16)⟩,⟨Z1830,(R (R (R Z5473 u39 39) u86 86) u103 103),Z1830,Z1830⟩,⟨(R u113 Z2550 113),Z6580,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R Z163 u8 8),Z4094,Z7691,(R Z163 u8 8)⟩,⟨(R u29 Z1266 29),(R Z5083 u84 84),(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨(R (R Z2051 u39 39) u56 56),(R (R Z5630 u39 39) u103 103),(R (R Z2051 u39 39) u56 56),(R (R Z2051 u39 39) u56 56)⟩,⟨(R u120 (R u88 Z2879 88) 120),Z6793,(R u120 (R u88 Z2879 88) 120),(R u120 (R u88 Z2879 88) 120)⟩⟩,⟨⟨Z477,(R Z4288 u84 84),(R Z7802 u64 64),Z477⟩,⟨Z1413,(R Z5198 u84 84),Z1413,Z1413⟩,⟨Z2241,Z5802,Z2241,Z2241⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6950,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u16 Z572 16),Z4615,(R u16 Z572 16),(R u16 Z572 16)⟩,⟨(R u93 Z1536 93),(R (R (R Z5329 u84 84) u87 87) u96 96),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u45 Z2337 45),Z6216,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3493,Z7216,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3794,Z7539,(R u65 Z34 65)⟩,⟨(R (R Z930 u84 84) u86 86),Z4993,(R (R Z930 u84 84) u86 86),(R (R Z930 u84 84) u86 86)⟩,⟨Z1853,(R (R (R Z5524 u39 39) u87 87) u103 103),Z1853,Z1853⟩,⟨(R u49 Z2588 49),Z6644,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4147 u96 96),Z7720,(R u65 Z226 65)⟩,⟨Z1328,(R Z5113 u87 87),Z1328,Z1328⟩,⟨(R u45 Z2084 45),Z5675,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u60 Z2949 60),Z6829,(R u60 Z2949 60),(R u60 Z2949 60)⟩⟩,⟨⟨Z501,(R Z4426 u96 96),Z7833,Z501⟩,⟨(R u60 Z1429 60),(R (R (R Z5227 u39 39) u87 87) u103 103),(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u60 Z2262 60),Z5990,(R u60 Z2262 60),(R u60 Z2262 60)⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),Z6990,(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨Z600,Z4667,Z600,Z600⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5358 u84 84),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u45 Z2386 45),Z6369,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3564,Z7307,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3873,Z7555,(R u65 Z66 65)⟩,⟨(R Z988 u87 87),Z5019,(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1871,(R Z5554 u87 87),Z1871,Z1871⟩,⟨(R u60 Z2648 60),(R Z6700 u64 64),(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨(R Z298 u86 86),(R Z4195 u86 86),Z7746,(R Z298 u86 86)⟩,⟨Z1355,(R Z5139 u96 96),Z1355,Z1355⟩,⟨Z2162,(R Z5718 u96 96),Z2162,Z2162⟩,⟨(R Z2996 u124 124),Z6850,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨Z533,(R Z4518 u96 96),Z533,Z533⟩,⟨(R u29 Z1473 29),Z5253,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R Z2293 u124 124),Z6036,(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨Z3355,Z7084,Z3355,Z3355⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4919,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1755,(R Z5384 u84 84),Z1755,Z1755⟩,⟨(R Z2485 u80 80),Z6432,(R Z2485 u80 80),(R Z2485 u80 80)⟩,⟨Z3617,Z7350,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4052,Z7606,(R u1 Z103 1)⟩,⟨(R u29 Z1050 29),Z5063,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z1948,Z5596,Z1948,Z1948⟩,⟨(R u120 Z2772 120),Z6750,(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨(R u72 Z392 72),Z4228,Z7770,(R u72 Z392 72)⟩,⟨Z1385,Z5163,Z1385,Z1385⟩,⟨Z2209,Z5759,Z2209,Z2209⟩,⟨(R u60 Z3054 60),(R Z6873 u64 64),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨Z556,(R (R Z4558 u39 39) u103 103),Z556,Z556⟩,⟨(R u93 Z1497 93),(R (R Z5285 u39 39) u103 103),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2318 109),Z6136,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3424,Z7160,Z3424,Z3424⟩⟩,⟨⟨(R Z772 u80 80),(R (R Z4941 u84 84) u96 96),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R Z1813 u103 103),(R Z5441 u86 86),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2516 113),Z6536,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3674,Z7492,Z3674,Z3674⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3756,Z7524,(R u65 Z20 65)⟩,⟨(R u49 (R u1 Z849 1) 49),(R (R (R Z4971 u39 39) u87 87) u103 103),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1834,(R (R (R Z5483 u39 39) u86 86) u103 103),Z1834,Z1834⟩,⟨(R u113 Z2554 113),Z6596,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R Z167 u8 8),Z4100,Z7697,(R Z167 u8 8)⟩,⟨(R u93 Z1292 93),(R Z5092 u86 86),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R (R (R Z2055 u8 8) u39 39) u56 56),(R Z5653 u96 96),(R (R (R Z2055 u8 8) u39 39) u56 56),(R (R (R Z2055 u8 8) u39 39) u56 56)⟩,⟨(R u120 Z2883 120),Z6800,(R u120 Z2883 120),(R u120 Z2883 120)⟩⟩,⟨⟨Z483,(R (R Z4328 u86 86) u96 96),(R Z7807 u64 64),Z483⟩,⟨(R u60 Z1417 60),(R Z5202 u84 84),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨Z2246,(R (R Z5826 u39 39) u103 103),Z2246,Z2246⟩,⟨(R (R Z3179 u61 61) u64 64),Z6954,(R (R Z3179 u61 61) u64 64),(R (R Z3179 u61 61) u64 64)⟩⟩,⟨⟨(R u16 Z577 16),(R (R Z4626 u39 39) u103 103),(R u16 Z577 16),(R u16 Z577 16)⟩,⟨(R u29 Z1555 29),(R (R Z5341 u84 84) u96 96),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2357 109),Z6228,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3501,Z7242,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3818,Z7543,(R u1 Z38 1)⟩,⟨(R Z934 u86 86),Z5000,(R Z934 u86 86),(R Z934 u86 86)⟩,⟨Z1857,(R (R Z5533 u87 87) u96 96),Z1857,Z1857⟩,⟨(R u113 Z2602 113),Z6656,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z244,(R (R Z4158 u39 39) u103 103),Z7730,Z244⟩,⟨Z1335,(R (R Z5119 u39 39) u103 103),Z1335,Z1335⟩,⟨(R u109 Z2116 109),(R (R Z5685 u39 39) u103 103),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u60 Z2962 60),Z6834,(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨Z506,Z4442,(R Z7842 u64 64),Z506⟩,⟨(R u60 Z1433 60),Z5235,(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨Z2272,Z5998,Z2272,Z2272⟩,⟨Z3318,Z7001,Z3318,Z3318⟩⟩,⟨⟨Z607,Z4702,Z607,Z607⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5366 u84 84) u96 96),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u109 Z2409 109),Z6384,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3574,Z7312,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3877,(R Z7560 u64 64),(R u65 Z70 65)⟩,⟨Z997,(R (R Z5029 u39 39) u103 103),Z997,Z997⟩,⟨(R Z1920 u103 103),(R (R (R Z5561 u39 39) u87 87) u103 103),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u49 Z2682 49),(R Z6712 u64 64),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R (R Z323 u8 8) u39 39),Z4204,Z7751,(R (R Z323 u8 8) u39 39)⟩,⟨Z1359,(R Z5143 u96 96),Z1359,Z1359⟩,⟨Z2177,(R (R (R Z5725 u39 39) u96 96) u103 103),Z2177,Z2177⟩,⟨(R u60 Z3003 60),Z6856,(R u60 Z3003 60),(R u60 Z3003 60)⟩⟩,⟨⟨Z539,(R (R (R Z4522 u39 39) u96 96) u103 103),Z539,Z539⟩,⟨(R u29 Z1480 29),(R (R (R Z5260 u39 39) u96 96) u103 103),(R u29 Z1480 29),(R u29 Z1480 29)⟩,⟨(R u45 Z2299 45),Z6068,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3373,Z7088,Z3373,Z3373⟩⟩,⟨⟨(R u16 Z682 16),Z4925,(R u16 Z682 16),(R u16 Z682 16)⟩,⟨Z1761,(R (R (R Z5391 u39 39) u84 84) u103 103),Z1761,Z1761⟩,⟨(R u49 Z2494 49),(R Z6448 u64 64),(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3633,Z7372,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4062 u86 86),Z7613,(R u65 Z117 65)⟩,⟨(R Z1116 u24 24),Z5067,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1961,(R Z5603 u96 96),Z1961,Z1961⟩,⟨(R u63 Z2802 63),Z6755,(R u63 Z2802 63),(R u63 Z2802 63)⟩⟩,⟨⟨Z406,Z4234,(R Z7775 u64 64),Z406⟩,⟨Z1394,(R (R Z5170 u39 39) u103 103),Z1394,Z1394⟩,⟨Z2215,(R (R Z5766 u39 39) u103 103),Z2215,Z2215⟩,⟨(R u60 Z3061 60),Z6881,(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨Z560,Z4566,Z560,Z560⟩,⟨(R u29 Z1501 29),Z5292,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2323 109),Z6154,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3454,Z7174,Z3454,Z3454⟩⟩,⟨⟨(R u16 Z778 16),(R Z4946 u84 84),(R u16 Z778 16),(R u16 Z778 16)⟩,⟨Z1818,(R (R Z5455 u86 86) u96 96),Z1818,Z1818⟩,⟨(R u113 Z2521 113),Z6544,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3690,Z7496,Z3690,Z3690⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3762,Z7531,(R u65 Z24 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R Z4977 u87 87),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1838,(R Z5497 u86 86),Z1838,Z1838⟩,⟨(R u113 Z2558 113),Z6612,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u72 Z178 72),Z4115,Z7707,(R u72 Z178 72)⟩,⟨Z1310,(R Z5097 u86 86),Z1310,Z1310⟩,⟨(R u72 Z2069 72),(R Z5657 u96 96),(R u72 Z2069 72),(R u72 Z2069 72)⟩,⟨(R u120 Z2887 120),Z6807,(R u120 Z2887 120),(R u120 Z2887 120)⟩⟩,⟨⟨Z491,(R Z4350 u86 86),Z7818,Z491⟩,⟨Z1421,(R (R Z5211 u86 86) u96 96),Z1421,Z1421⟩,⟨(R u60 Z2250 60),Z5855,(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨(R Z3183 u61 61),(R Z6958 u64 64),(R Z3183 u61 61),(R Z3183 u61 61)⟩⟩,⟨⟨(R u16 Z582 16),(R (R Z4631 u39 39) u103 103),(R u16 Z582 16),(R u16 Z582 16)⟩,⟨(R u63 (R u29 Z1566 29) 63),(R Z5346 u84 84),(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R u109 Z2361 109),Z6264,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3512,Z7249,Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3854,Z7547,(R u1 Z42 1)⟩,⟨Z959,(R Z5005 u96 96),Z959,Z959⟩,⟨Z1862,(R (R Z5537 u87 87) u96 96),Z1862,Z1862⟩,⟨(R u113 Z2612 113),(R Z6672 u64 64),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R Z269 u8 8),Z4163,Z7734,(R Z269 u8 8)⟩,⟨Z1344,(R Z5127 u96 96),Z1344,Z1344⟩,⟨Z2150,Z5696,Z2150,Z2150⟩,⟨Z2979,Z6840,Z2979,Z2979⟩⟩,⟨⟨Z510,Z4463,(R Z7848 u64 64),Z510⟩,⟨(R (R Z1462 u96 96) u124 124),Z5240,(R (R Z1462 u96 96) u124 124),(R (R Z1462 u96 96) u124 124)⟩,⟨Z2279,Z6012,Z2279,Z2279⟩,⟨Z3327,Z7017,Z3327,Z3327⟩⟩,⟨⟨(R Z614 u80 80),(R Z4907 u87 87),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1723,(R Z5373 u84 84),Z1723,Z1723⟩,⟨Z2435,Z6396,Z2435,Z2435⟩,⟨Z3591,Z7316,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3881,Z7581,(R u1 Z89 1)⟩,⟨Z1004,Z5036,Z1004,Z1004⟩,⟨Z1930,(R Z5572 u87 87),Z1930,Z1930⟩,⟨Z2734,Z6722,Z2734,Z2734⟩⟩,⟨⟨(R (R Z352 u87 87) u103 103),Z4218,Z7757,(R (R Z352 u87 87) u103 103)⟩,⟨Z1370,Z5150,Z1370,Z1370⟩,⟨Z2183,(R Z5732 u96 96),Z2183,Z2183⟩,⟨(R u63 Z3011 63),Z6861,(R u63 Z3011 63),(R u63 Z3011 63)⟩⟩,⟨⟨Z544,(R Z4531 u96 96),Z544,Z544⟩,⟨(R u93 Z1486 93),(R Z5266 u96 96),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2305 45),Z6080,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3382,Z7093,Z3382,Z3382⟩⟩,⟨⟨(R Z719 u80 80),Z4930,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R Z1786 u39 39),(R Z5403 u84 84),(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u113 Z2508 113),Z6508,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3641,Z7385,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4078 u96 96),Z7620,(R u65 Z127 65)⟩,⟨Z1120,(R Z5075 u84 84),Z1120,Z1120⟩,⟨Z1971,Z5610,Z1971,Z1971⟩,⟨(R u120 Z2868 120),Z6759,(R u120 Z2868 120),(R u120 Z2868 120)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4262 u84 84),Z7784,(R u65 Z441 65)⟩,⟨Z1403,Z5178,Z1403,Z1403⟩,⟨Z2224,Z5774,Z2224,Z2224⟩,⟨(R u60 Z3068 60),Z6901,(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩,⟨⟨Z564,(R (R Z4591 u39 39) u103 103),Z564,Z564⟩,⟨(R u29 Z1505 29),Z5305,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨Z2329,Z6180,Z2329,Z2329⟩,⟨Z3460,Z7183,Z3460,Z3460⟩⟩,⟨⟨(R u16 Z784 16),(R Z4954 u86 86),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨Z1822,(R (R Z5459 u86 86) u96 96),Z1822,Z1822⟩,⟨(R u49 Z2525 49),Z6560,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3708,Z7512,Z3708,Z3708⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3719,Z7517,(R u1 Z4 1)⟩,⟨(R u16 Z796 16),(R Z4960 u86 86),(R u16 Z796 16),(R u16 Z796 16)⟩,⟨Z1827,(R Z5467 u86 86),Z1827,Z1827⟩,⟨(R u49 Z2531 49),Z6570,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z150,Z4087,Z7630,Z150⟩,⟨(R Z1170 u24 24),(R (R (R Z5080 u39 39) u84 84) u103 103),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z1976,Z5618,Z1976,Z1976⟩,⟨(R u120 (R u88 Z2875 88) 120),Z6773,(R u120 (R u88 Z2875 88) 120),(R u120 (R u88 Z2875 88) 120)⟩⟩,⟨⟨Z471,(R Z4280 u84 84),Z7798,Z471⟩,⟨Z1410,(R Z5195 u84 84),Z1410,Z1410⟩,⟨Z2238,Z5796,Z2238,Z2238⟩,⟨(R (R u60 Z3077 60) u64 64),Z6946,(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩,⟨⟨Z569,Z4598,Z569,Z569⟩,⟨(R u29 Z1510 29),(R (R Z5321 u84 84) u86 86),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u45 Z2334 45),Z6204,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3488,Z7207,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3773,Z7536,(R u65 Z29 65)⟩,⟨Z900,(R (R Z4983 u39 39) u103 103),Z900,Z900⟩,⟨Z1849,(R (R Z5521 u87 87) u96 96),Z1849,Z1849⟩,⟨(R u49 Z2579 49),Z6632,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u1 Z195 1),Z4138,Z7715,(R u1 Z195 1)⟩,⟨Z1322,(R (R (R Z5107 u39 39) u87 87) u103 103),Z1322,Z1322⟩,⟨(R u72 Z2074 72),Z5667,(R u72 Z2074 72),(R u72 Z2074 72)⟩,⟨(R u113 Z2933 113),Z6813,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z498,(R Z4401 u87 87),Z7830,Z498⟩,⟨(R u60 Z1426 60),(R Z5217 u86 86),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u60 Z2258 60),Z5976,(R u60 Z2258 60),(R u60 Z2258 60)⟩,⟨Z3209,Z6984,Z3209,Z3209⟩⟩,⟨⟨Z594,Z4651,Z594,Z594⟩,⟨(R (R (R Z1604 u87 87) u96 96) u127 127),(R Z5354 u84 84),(R (R (R Z1604 u87 87) u96 96) u127 127),(R (R (R Z1604 u87 87) u96 96) u127 127)⟩,⟨Z2382,Z6352,Z2382,Z2382⟩,⟨Z3536,Z7270,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3864,Z7552,(R u65 Z63 65)⟩,⟨(R (R Z984 u84 84) u87 87),(R (R Z5013 u39 39) u103 103),(R (R Z984 u84 84) u87 87),(R (R Z984 u84 84) u87 87)⟩,⟨Z1868,(R Z5549 u87 87),Z1868,Z1868⟩,⟨(R u113 Z2617 113),(R Z6688 u64 64),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u72 Z286 72),Z4183,Z7742,(R u72 Z286 72)⟩,⟨Z1349,Z5133,Z1349,Z1349⟩,⟨Z2158,(R Z5712 u96 96),Z2158,Z2158⟩,⟨(R Z2993 u124 124),(R Z6847 u64 64),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨Z528,Z4492,Z528,Z528⟩,⟨(R u29 Z1469 29),(R (R Z5250 u39 39) u103 103),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨Z2290,Z6024,Z2290,Z2290⟩,⟨Z3351,Z7039,Z3351,Z3351⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R (R Z4913 u39 39) u103 103),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨Z1749,(R Z5380 u84 84),Z1749,Z1749⟩,⟨Z2482,Z6420,Z2482,Z2482⟩,⟨Z3614,Z7326,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3886,Z7594,(R u1 Z100 1)⟩,⟨(R Z1014 u24 24),(R Z5059 u87 87),(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨Z1943,Z5591,Z1943,Z1943⟩,⟨(R Z2757 u56 56),Z6734,(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨(R u72 Z386 72),(R (R Z4224 u39 39) u103 103),(R Z7767 u64 64),(R u72 Z386 72)⟩,⟨Z1382,Z5158,Z1382,Z1382⟩,⟨Z2197,(R (R Z5753 u39 39) u103 103),Z2197,Z2197⟩,⟨(R Z3049 u124 124),Z6869,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨Z550,(R Z4548 u96 96),Z550,Z550⟩,⟨(R u93 Z1492 93),Z5279,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2315 109),Z6120,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3413,Z7142,Z3413,Z3413⟩⟩,⟨⟨(R u16 Z729 16),(R (R Z4938 u84 84) u87 87),(R u16 Z729 16),(R u16 Z729 16)⟩,⟨Z1799,(R (R (R Z5435 u39 39) u86 86) u103 103),Z1799,Z1799⟩,⟨(R u113 Z2513 113),Z6528,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3649,(R Z7397 u64 64),Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3735,(R Z7521 u64 64),(R u1 Z15 1)⟩,⟨(R u16 (R Z803 u8 8) 16),(R (R Z4968 u87 87) u96 96),(R u16 (R Z803 u8 8) 16),(R u16 (R Z803 u8 8) 16)⟩,⟨Z1831,(R Z5474 u86 86),Z1831,Z1831⟩,⟨(R u113 Z2551 113),Z6584,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R Z164 u8 8),Z4095,Z7692,(R Z164 u8 8)⟩,⟨(R u29 Z1267 29),(R Z5086 u84 84),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R (R Z2052 u8 8) u39 39),Z5632,(R (R Z2052 u8 8) u39 39),(R (R Z2052 u8 8) u39 39)⟩,⟨(R u120 Z2880 120),Z6795,(R u120 Z2880 120),(R u120 Z2880 120)⟩⟩,⟨⟨Z478,(R Z4318 u86 86),Z7803,Z478⟩,⟨Z1414,(R Z5199 u84 84),Z1414,Z1414⟩,⟨Z2242,Z5805,Z2242,Z2242⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6951,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z573,(R (R Z4623 u39 39) u103 103),Z573,Z573⟩,⟨(R (R Z1552 u86 86) u96 96),(R (R (R (R Z5332 u39 39) u84 84) u87 87) u103 103),(R (R Z1552 u86 86) u96 96),(R (R Z1552 u86 86) u96 96)⟩,⟨(R u45 Z2338 45),Z6220,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3495,Z7220,Z3495,Z3495⟩⟩⟩,⟨⟨⟨Z35,Z3799,Z7540,Z35⟩,⟨(R (R Z931 u84 84) u86 86),(R (R Z4994 u39 39) u103 103),(R (R Z931 u84 84) u86 86),(R (R Z931 u84 84) u86 86)⟩,⟨Z1854,(R Z5526 u87 87),Z1854,Z1854⟩,⟨(R u49 Z2589 49),Z6648,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4148 u96 96),Z7721,(R u65 Z227 65)⟩,⟨Z1329,(R Z5116 u96 96),Z1329,Z1329⟩,⟨(R u45 Z2095 45),(R (R Z5680 u39 39) u103 103),(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨Z2953,Z6831,Z2953,Z2953⟩⟩,⟨⟨Z502,(R Z4427 u96 96),Z7835,Z502⟩,⟨Z1430,(R Z5228 u87 87),Z1430,Z1430⟩,⟨Z2264,Z5992,Z2264,Z2264⟩,⟨(R u120 Z3304 120),(R Z6991 u64 64),(R u120 Z3304 120),(R u120 Z3304 120)⟩⟩,⟨⟨Z601,Z4668,Z601,Z601⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5363 u84 84) u96 96),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u63 (R u45 Z2394 45) 63),Z6370,(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩,⟨Z3566,Z7309,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3874,(R Z7556 u64 64),(R u65 Z67 65)⟩,⟨Z991,(R (R Z5021 u39 39) u103 103),Z991,Z991⟩,⟨(R u45 Z1880 45),(R Z5557 u87 87),(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨(R Z2651 u56 56),Z6704,(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨Z300,(R Z4196 u86 86),(R Z7747 u64 64),Z300⟩,⟨Z1356,(R (R (R Z5140 u39 39) u96 96) u103 103),Z1356,Z1356⟩,⟨Z2171,(R Z5719 u96 96),Z2171,Z2171⟩,⟨(R Z2998 u124 124),Z6851,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨Z534,(R Z4519 u96 96),Z534,Z534⟩,⟨(R u29 Z1474 29),Z5256,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R Z2294 u124 124),Z6052,(R Z2294 u124 124),(R Z2294 u124 124)⟩,⟨Z3357,Z7085,Z3357,Z3357⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4921 u84 84),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1756,(R Z5385 u84 84),Z1756,Z1756⟩,⟨(R Z2486 u80 80),Z6436,(R Z2486 u80 80),(R Z2486 u80 80)⟩,⟨Z3619,Z7354,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4054,Z7609,(R u1 Z104 1)⟩,⟨(R u29 Z1051 29),Z5064,(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z1949,(R Z5599 u96 96),Z1949,Z1949⟩,⟨(R u120 Z2774 120),Z6751,(R u120 Z2774 120),(R u120 Z2774 120)⟩⟩,⟨⟨(R u88 (R u72 Z395 72) 88),Z4230,Z7771,(R u88 (R u72 Z395 72) 88)⟩,⟨Z1390,(R (R Z5165 u39 39) u103 103),Z1390,Z1390⟩,⟨Z2210,(R (R Z5761 u39 39) u103 103),Z2210,Z2210⟩,⟨(R u60 Z3055 60),Z6876,(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨Z557,(R (R Z4559 u39 39) u103 103),Z557,Z557⟩,⟨(R u93 Z1498 93),(R (R Z5286 u39 39) u103 103),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2319 109),Z6140,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3427,Z7165,Z3427,Z3427⟩⟩,⟨⟨(R Z773 u80 80),(R Z4942 u84 84),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R Z1814 u103 103),(R (R Z5443 u86 86) u96 96),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2517 113),Z6538,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3675,Z7493,Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3758,Z7525,(R u65 Z21 65)⟩,⟨(R u49 (R u1 Z850 1) 49),(R Z4972 u87 87),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1835,(R Z5488 u86 86),Z1835,Z1835⟩,⟨(R u113 Z2555 113),(R Z6600 u64 64),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u72 Z172 72),Z4102,Z7703,(R u72 Z172 72)⟩,⟨Z1304,(R (R (R Z5094 u39 39) u86 86) u103 103),Z1304,Z1304⟩,⟨(R (R Z2056 u8 8) u56 56),(R Z5654 u96 96),(R (R Z2056 u8 8) u56 56),(R (R Z2056 u8 8) u56 56)⟩,⟨(R u120 (R u88 Z2884 88) 120),Z6801,(R u120 (R u88 Z2884 88) 120),(R u120 (R u88 Z2884 88) 120)⟩⟩,⟨⟨Z486,(R (R (R Z4338 u39 39) u86 86) u103 103),Z7809,Z486⟩,⟨Z1418,(R Z5203 u84 84),Z1418,Z1418⟩,⟨Z2247,(R (R Z5830 u39 39) u103 103),Z2247,Z2247⟩,⟨(R (R Z3180 u61 61) u64 64),Z6955,(R (R Z3180 u61 61) u64 64),(R (R Z3180 u61 61) u64 64)⟩⟩,⟨⟨(R u16 Z578 16),(R (R Z4627 u39 39) u103 103),(R u16 Z578 16),(R u16 Z578 16)⟩,⟨(R u29 Z1556 29),(R Z5342 u84 84),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 Z2358 109),(R Z6232 u64 64),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3503,Z7245,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3823,Z7544,(R u1 Z39 1)⟩,⟨Z936,(R Z5002 u96 96),Z936,Z936⟩,⟨Z1858,(R (R (R (R Z5534 u39 39) u87 87) u96 96) u103 103),Z1858,Z1858⟩,⟨(R u113 Z2603 113),Z6660,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z247,(R (R Z4159 u39 39) u103 103),(R Z7731 u64 64),Z247⟩,⟨Z1336,Z5121,Z1336,Z1336⟩,⟨(R u109 Z2122 109),Z5687,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2964,Z6837,Z2964,Z2964⟩⟩,⟨⟨Z507,Z4443,Z7844,Z507⟩,⟨Z1442,(R Z5236 u96 96),Z1442,Z1442⟩,⟨Z2273,Z6000,Z2273,Z2273⟩,⟨Z3319,Z7009,Z3319,Z3319⟩⟩,⟨⟨Z611,Z4904,Z611,Z611⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5367 u84 84) u96 96),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u109 Z2412 109),Z6388,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3575,Z7313,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3878,Z7562,(R u65 Z71 65)⟩,⟨Z998,(R (R Z5030 u39 39) u103 103),Z998,Z998⟩,⟨Z1924,(R (R (R Z5564 u39 39) u87 87) u103 103),Z1924,Z1924⟩,⟨(R u113 Z2713 113),Z6714,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R (R Z325 u8 8) u39 39),(R Z4210 u96 96),(R Z7753 u64 64),(R (R Z325 u8 8) u39 39)⟩,⟨Z1360,(R Z5146 u96 96),Z1360,Z1360⟩,⟨Z2178,(R (R (R Z5726 u39 39) u96 96) u103 103),Z2178,Z2178⟩,⟨(R u63 (R u60 Z3005 60) 63),Z6857,(R u63 (R u60 Z3005 60) 63),(R u63 (R u60 Z3005 60) 63)⟩⟩,⟨⟨Z541,(R (R (R Z4523 u39 39) u96 96) u103 103),Z541,Z541⟩,⟨(R (R u29 Z1483 29) u61 61),(R Z5261 u96 96),(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u45 Z2301 45),Z6072,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3375,Z7089,Z3375,Z3375⟩⟩,⟨⟨(R u16 Z683 16),(R Z4926 u96 96),(R u16 Z683 16),(R u16 Z683 16)⟩,⟨Z1762,(R (R (R Z5392 u39 39) u84 84) u103 103),Z1762,Z1762⟩,⟨(R u49 Z2505 49),Z6496,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3635,Z7374,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4063 u86 86),Z7616,(R u65 Z118 65)⟩,⟨(R Z1117 u24 24),Z5068,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1962,(R Z5606 u96 96),Z1962,Z1962⟩,⟨(R u63 Z2805 63),Z6756,(R u63 Z2805 63),(R u63 Z2805 63)⟩⟩,⟨⟨(R u1 Z408 1),Z4246,Z7776,(R u1 Z408 1)⟩,⟨Z1395,Z5172,Z1395,Z1395⟩,⟨Z2217,Z5768,Z2217,Z2217⟩,⟨(R u60 Z3062 60),(R Z6883 u64 64),(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨Z561,Z4568,Z561,Z561⟩,⟨(R u29 Z1502 29),Z5293,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2325 109),Z6156,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3455,Z7177,Z3455,Z3455⟩⟩,⟨⟨(R u16 Z780 16),(R Z4947 u84 84),(R u16 Z780 16),(R u16 Z780 16)⟩,⟨Z1819,(R (R (R (R Z5456 u39 39) u86 86) u96 96) u103 103),Z1819,Z1819⟩,⟨Z2522,Z6548,Z2522,Z2522⟩,⟨Z3691,Z7498,Z3691,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3763,Z7532,(R u65 Z25 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4979,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1845,(R (R Z5510 u87 87) u96 96),Z1845,Z1845⟩,⟨Z2575,Z6616,Z2575,Z2575⟩⟩,⟨⟨(R u72 Z180 72),Z4122,Z7710,(R u72 Z180 72)⟩,⟨Z1315,(R Z5100 u86 86),Z1315,Z1315⟩,⟨(R u120 Z2070 120),(R Z5658 u96 96),(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨(R u49 Z2895 49),Z6809,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z492,(R Z4362 u86 86),Z7820,Z492⟩,⟨(R u60 Z1422 60),(R Z5213 u86 86),(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨(R u60 Z2252 60),Z5956,(R u60 Z2252 60),(R u60 Z2252 60)⟩,⟨Z3195,Z6961,Z3195,Z3195⟩⟩,⟨⟨(R u16 Z583 16),(R (R Z4632 u39 39) u103 103),(R u16 Z583 16),(R u16 Z583 16)⟩,⟨(R u29 Z1567 29),(R Z5347 u84 84),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u109 Z2362 109),Z6268,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3527,Z7251,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3858,Z7548,(R u1 Z43 1)⟩,⟨Z960,(R Z5006 u96 96),Z960,Z960⟩,⟨Z1864,(R (R Z5540 u87 87) u96 96),Z1864,Z1864⟩,⟨(R u113 Z2613 113),Z6676,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u72 Z275 72),Z4164,Z7735,(R u72 Z275 72)⟩,⟨Z1345,Z5128,Z1345,Z1345⟩,⟨Z2151,(R Z5708 u96 96),Z2151,Z2151⟩,⟨Z2989,Z6841,Z2989,Z2989⟩⟩,⟨⟨Z511,Z4464,(R Z7852 u64 64),Z511⟩,⟨(R (R Z1463 u84 84) u124 124),Z5242,(R (R Z1463 u84 84) u124 124),(R (R Z1463 u84 84) u124 124)⟩,⟨Z2281,Z6016,Z2281,Z2281⟩,⟨Z3333,Z7028,Z3333,Z3333⟩⟩,⟨⟨(R Z616 u80 80),Z4909,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨Z1733,(R (R (R Z5374 u39 39) u84 84) u103 103),Z1733,Z1733⟩,⟨(R u16 Z2453 16),(R Z6400 u64 64),(R u16 Z2453 16),(R u16 Z2453 16)⟩,⟨Z3594,Z7317,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3882,Z7582,(R u1 Z90 1)⟩,⟨Z1005,Z5042,Z1005,Z1005⟩,⟨Z1936,(R Z5575 u87 87),Z1936,Z1936⟩,⟨Z2743,Z6723,Z2743,Z2743⟩⟩,⟨⟨(R u72 Z380 72),Z4219,(R Z7758 u64 64),(R u72 Z380 72)⟩,⟨Z1374,Z5151,Z1374,Z1374⟩,⟨Z2184,(R Z5733 u96 96),Z2184,Z2184⟩,⟨(R u63 Z3018 63),(R Z6862 u64 64),(R u63 Z3018 63),(R u63 Z3018 63)⟩⟩,⟨⟨Z545,(R Z4532 u96 96),Z545,Z545⟩,⟨(R u93 Z1487 93),(R (R Z5269 u39 39) u103 103),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2306 45),Z6084,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3384,(R Z7094 u64 64),Z3384,Z3384⟩⟩,⟨⟨(R Z720 u80 80),Z4931,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R Z1787 u39 39),(R (R (R Z5420 u86 86) u87 87) u96 96),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u113 Z2509 113),Z6512,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3642,Z7389,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4079 u96 96),(R Z7622 u64 64),(R u65 Z128 65)⟩,⟨(R Z1121 u24 24),(R Z5076 u84 84),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1972,Z5611,Z1972,Z1972⟩,⟨(R u120 (R u88 Z2870 88) 120),Z6766,(R u120 (R u88 Z2870 88) 120),(R u120 (R u88 Z2870 88) 120)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4266 u84 84),Z7785,(R u65 Z447 65)⟩,⟨Z1406,Z5181,Z1406,Z1406⟩,⟨Z2225,Z5777,Z2225,Z2225⟩,⟨(R u60 Z3072 60),Z6903,(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨Z565,(R (R Z4592 u39 39) u103 103),Z565,Z565⟩,⟨(R u29 Z1506 29),(R (R Z5314 u84 84) u86 86),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 Z2330 45),Z6184,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3469,Z7202,Z3469,Z3469⟩⟩,⟨⟨(R u16 Z787 16),(R (R Z4955 u86 86) u96 96),(R u16 Z787 16),(R u16 Z787 16)⟩,⟨Z1823,(R (R Z5462 u86 86) u96 96),Z1823,Z1823⟩,⟨(R u49 Z2526 49),Z6561,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3710,Z7513,Z3710,Z3710⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3722,Z7518,(R u1 Z5 1)⟩,⟨(R u16 (R Z798 u8 8) 16),(R Z4961 u86 86),(R u16 (R Z798 u8 8) 16),(R u16 (R Z798 u8 8) 16)⟩,⟨Z1828,(R Z5468 u86 86),Z1828,Z1828⟩,⟨(R u49 Z2532 49),Z6572,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z161,(R (R Z4091 u39 39) u103 103),Z7689,Z161⟩,⟨(R u29 Z1255 29),(R Z5081 u84 84),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2030,(R (R Z5626 u39 39) u103 103),Z2030,Z2030⟩,⟨(R u120 (R u88 Z2876 88) 120),Z6774,(R u120 (R u88 Z2876 88) 120),(R u120 (R u88 Z2876 88) 120)⟩⟩,⟨⟨Z472,(R (R (R Z4282 u39 39) u84 84) u103 103),Z7800,Z472⟩,⟨Z1411,(R Z5196 u84 84),Z1411,Z1411⟩,⟨Z2239,Z5797,Z2239,Z2239⟩,⟨(R (R u60 Z3078 60) u64 64),Z6948,(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩,⟨⟨(R u16 Z570 16),Z4599,(R u16 Z570 16),(R u16 Z570 16)⟩,⟨(R u93 Z1532 93),(R (R Z5322 u84 84) u86 86),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u45 Z2335 45),Z6208,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3489,Z7208,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3774,Z7537,(R u65 Z31 65)⟩,⟨Z906,(R Z4991 u96 96),Z906,Z906⟩,⟨Z1850,(R Z5522 u87 87),Z1850,Z1850⟩,⟨(R u49 Z2586 49),Z6636,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R u1 Z206 1),(R Z4145 u96 96),Z7716,(R u1 Z206 1)⟩,⟨Z1323,(R Z5109 u87 87),Z1323,Z1323⟩,⟨(R u120 (R u72 Z2075 72) 120),(R (R Z5672 u39 39) u103 103),(R u120 (R u72 Z2075 72) 120),(R u120 (R u72 Z2075 72) 120)⟩,⟨Z2946,Z6815,Z2946,Z2946⟩⟩,⟨⟨Z499,(R Z4415 u87 87),(R Z7831 u64 64),Z499⟩,⟨Z1427,(R Z5220 u86 86),Z1427,Z1427⟩,⟨(R u60 Z2259 60),Z5980,(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),Z6986,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨Z595,Z4652,Z595,Z595⟩,⟨(R (R Z1628 u24 24) u64 64),(R (R (R Z5355 u39 39) u84 84) u103 103),(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u45 Z2383 45),Z6360,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3540,Z7272,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3866,Z7553,(R u65 Z64 65)⟩,⟨(R (R Z985 u84 84) u87 87),Z5015,(R (R Z985 u84 84) u87 87),(R (R Z985 u84 84) u87 87)⟩,⟨Z1869,(R (R (R Z5551 u39 39) u87 87) u103 103),Z1869,Z1869⟩,⟨Z2626,Z6692,Z2626,Z2626⟩⟩,⟨⟨(R u72 Z288 72),Z4184,Z7743,(R u72 Z288 72)⟩,⟨Z1353,Z5136,Z1353,Z1353⟩,⟨Z2159,(R Z5715 u96 96),Z2159,Z2159⟩,⟨(R Z2994 u124 124),Z6848,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨Z531,Z4507,Z531,Z531⟩,⟨(R u29 Z1470 29),Z5251,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R Z2291 u124 124),(R Z6028 u64 64),(R Z2291 u124 124),(R Z2291 u124 124)⟩,⟨Z3352,Z7054,Z3352,Z3352⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),Z4915,(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨Z1751,(R (R (R Z5382 u39 39) u84 84) u103 103),Z1751,Z1751⟩,⟨(R Z2483 u80 80),Z6424,(R Z2483 u80 80),(R Z2483 u80 80)⟩,⟨Z3615,Z7329,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4050,Z7603,(R u1 Z101 1)⟩,⟨Z1042,Z5061,Z1042,Z1042⟩,⟨Z1945,Z5592,Z1945,Z1945⟩,⟨(R u120 Z2762 120),Z6735,(R u120 Z2762 120),(R u120 Z2762 120)⟩⟩,⟨⟨(R u88 (R u72 Z389 72) 88),Z4226,(R Z7768 u64 64),(R u88 (R u72 Z389 72) 88)⟩,⟨Z1383,Z5159,Z1383,Z1383⟩,⟨Z2198,Z5754,Z2198,Z2198⟩,⟨(R (R Z3050 u124 124) u127 127),Z6871,(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩,⟨⟨Z551,Z4553,Z551,Z551⟩,⟨(R u93 Z1493 93),Z5280,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2316 109),Z6128,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3417,Z7155,Z3417,Z3417⟩⟩,⟨⟨Z750,(R Z4939 u84 84),Z750,Z750⟩,⟨Z1800,(R Z5436 u86 86),Z1800,Z1800⟩,⟨(R u113 Z2514 113),(R Z6532 u64 64),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3651,Z7490,Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3737,Z7522,(R u1 Z18 1)⟩,⟨(R u49 (R u1 Z840 1) 49),(R Z4969 u87 87),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1832,(R (R (R Z5481 u39 39) u86 86) u103 103),Z1832,Z1832⟩,⟨(R u113 Z2552 113),Z6588,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z165,Z4098,Z7695,Z165⟩,⟨(R u93 Z1281 93),(R Z5089 u86 86),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R (R (R Z2053 u8 8) u39 39) u56 56),Z5638,(R (R (R Z2053 u8 8) u39 39) u56 56),(R (R (R Z2053 u8 8) u39 39) u56 56)⟩,⟨(R u120 (R u88 Z2881 88) 120),Z6798,(R u120 (R u88 Z2881 88) 120),(R u120 (R u88 Z2881 88) 120)⟩⟩,⟨⟨Z480,(R (R Z4326 u86 86) u96 96),Z7805,Z480⟩,⟨Z1415,(R (R (R Z5200 u39 39) u84 84) u103 103),Z1415,Z1415⟩,⟨Z2243,(R (R Z5818 u39 39) u103 103),Z2243,Z2243⟩,⟨Z3158,Z6952,Z3158,Z3158⟩⟩,⟨⟨Z574,(R (R Z4624 u39 39) u103 103),Z574,Z574⟩,⟨Z1553,(R (R Z5335 u84 84) u87 87),Z1553,Z1553⟩,⟨(R u45 Z2339 45),Z6222,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3498,Z7240,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3800,Z7541,(R u1 Z36 1)⟩,⟨(R (R Z932 u84 84) u86 86),Z4996,(R (R Z932 u84 84) u86 86),(R (R Z932 u84 84) u86 86)⟩,⟨Z1855,(R Z5527 u87 87),Z1855,Z1855⟩,⟨(R u49 Z2590 49),(R Z6652 u64 64),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u65 Z232 65),Z4152,(R Z7722 u64 64),(R u65 Z232 65)⟩,⟨Z1330,Z5117,Z1330,Z1330⟩,⟨(R u109 Z2110 109),(R (R Z5681 u39 39) u103 103),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u60 Z2958 60),Z6832,(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨Z503,(R (R Z4438 u39 39) u103 103),Z7840,Z503⟩,⟨(R u60 Z1431 60),(R Z5230 u87 87),(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨Z2269,Z5994,Z2269,Z2269⟩,⟨(R (R (R Z3313 u96 96) u124 124) u127 127),Z6994,(R (R (R Z3313 u96 96) u124 124) u127 127),(R (R (R Z3313 u96 96) u124 124) u127 127)⟩⟩,⟨⟨Z605,Z4686,Z605,Z605⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5364 u84 84) u96 96),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u45 Z2395 45),Z6376,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3570,Z7310,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3875,Z7557,(R u65 Z68 65)⟩,⟨Z992,Z5022,Z992,Z992⟩,⟨(R u109 Z1905 109),(R (R (R Z5559 u39 39) u87 87) u103 103),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u120 Z2660 120),(R Z6705 u64 64),(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩,⟨⟨Z314,Z4202,Z7748,Z314⟩,⟨Z1357,(R Z5141 u96 96),Z1357,Z1357⟩,⟨Z2173,(R Z5720 u96 96),Z2173,Z2173⟩,⟨Z2999,Z6853,Z2999,Z2999⟩⟩,⟨⟨Z536,(R Z4520 u96 96),Z536,Z536⟩,⟨(R u29 Z1475 29),(R Z5258 u96 96),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u45 Z2297 45),Z6060,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3359,Z7086,Z3359,Z3359⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4922 u86 86),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1759,(R Z5388 u84 84),Z1759,Z1759⟩,⟨(R Z2487 u80 80),Z6440,(R Z2487 u80 80),(R Z2487 u80 80)⟩,⟨Z3620,Z7360,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4055,(R Z7611 u64 64),(R u65 Z115 65)⟩,⟨(R (R Z1091 u86 86) u87 87),(R (R Z5065 u39 39) u103 103),(R (R Z1091 u86 86) u87 87),(R (R Z1091 u86 86) u87 87)⟩,⟨Z1951,(R (R (R Z5600 u39 39) u96 96) u103 103),Z1951,Z1951⟩,⟨(R Z2785 u86 86),Z6753,(R Z2785 u86 86),(R Z2785 u86 86)⟩⟩,⟨⟨(R u88 (R u72 Z398 72) 88),Z4231,Z7773,(R u88 (R u72 Z398 72) 88)⟩,⟨Z1391,(R (R Z5166 u39 39) u103 103),Z1391,Z1391⟩,⟨Z2211,(R (R Z5762 u39 39) u103 103),Z2211,Z2211⟩,⟨(R u60 Z3056 60),(R Z6877 u64 64),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨Z558,(R (R Z4560 u39 39) u103 103),Z558,Z558⟩,⟨(R u93 Z1499 93),(R (R Z5287 u39 39) u103 103),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2320 109),Z6148,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3451,(R Z7166 u64 64),Z3451,Z3451⟩⟩,⟨⟨(R Z774 u80 80),(R Z4943 u84 84),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1815,(R Z5448 u86 86),Z1815,Z1815⟩,⟨(R u113 Z2518 113),Z6540,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3677,Z7494,Z3677,Z3677⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3759,Z7528,(R u65 Z22 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R Z4973 u87 87),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1836,(R Z5489 u86 86),Z1836,Z1836⟩,⟨(R u113 Z2556 113),Z6604,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u72 Z174 72),Z4104,Z7705,(R u72 Z174 72)⟩,⟨Z1307,(R Z5095 u86 86),Z1307,Z1307⟩,⟨Z2067,(R (R (R Z5655 u39 39) u96 96) u103 103),Z2067,Z2067⟩,⟨(R u120 (R u88 Z2885 88) 120),Z6803,(R u120 (R u88 Z2885 88) 120),(R u120 (R u88 Z2885 88) 120)⟩⟩,⟨⟨Z488,(R (R (R Z4339 u39 39) u86 86) u103 103),Z7810,Z488⟩,⟨Z1419,(R Z5206 u84 84),Z1419,Z1419⟩,⟨(R u60 Z2248 60),Z5838,(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨(R (R Z3181 u61 61) u64 64),Z6956,(R (R Z3181 u61 61) u64 64),(R (R Z3181 u61 61) u64 64)⟩⟩,⟨⟨Z579,(R (R Z4628 u39 39) u103 103),Z579,Z579⟩,⟨(R u63 (R u29 Z1557 29) 63),(R Z5343 u84 84),(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R u109 Z2359 109),Z6252,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3505,Z7246,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3825,(R Z7545 u64 64),(R u1 Z40 1)⟩,⟨Z941,(R Z5003 u96 96),Z941,Z941⟩,⟨Z1859,(R (R Z5535 u87 87) u96 96),Z1859,Z1859⟩,⟨(R u113 Z2604 113),Z6664,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z256,(R (R Z4160 u39 39) u103 103),(R Z7732 u64 64),Z256⟩,⟨Z1337,Z5122,Z1337,Z1337⟩,⟨Z2133,Z5688,Z2133,Z2133⟩,⟨Z2965,(R Z6838 u64 64),Z2965,Z2965⟩⟩,⟨⟨Z508,Z4444,(R Z7845 u64 64),Z508⟩,⟨(R (R Z1460 u84 84) u96 96),Z5238,(R (R Z1460 u84 84) u96 96),(R (R Z1460 u84 84) u96 96)⟩,⟨Z2275,Z6004,Z2275,Z2275⟩,⟨Z3320,Z7010,Z3320,Z3320⟩⟩,⟨⟨(R Z612 u80 80),(R Z4905 u84 84),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5368 u84 84) u96 96),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u109 Z2421 109),Z6392,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3578,Z7314,Z3578,Z3578⟩⟩⟩,⟨⟨⟨Z87,Z3879,(R Z7563 u64 64),Z87⟩,⟨Z999,(R (R Z5031 u39 39) u103 103),Z999,Z999⟩,⟨Z1925,(R Z5566 u87 87),Z1925,Z1925⟩,⟨(R u113 Z2714 113),Z6715,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u72 Z328 72),(R Z4211 u96 96),Z7754,(R u72 Z328 72)⟩,⟨Z1368,Z5148,Z1368,Z1368⟩,⟨Z2180,(R (R (R Z5727 u39 39) u96 96) u103 103),Z2180,Z2180⟩,⟨(R u63 (R u60 Z3006 60) 63),Z6858,(R u63 (R u60 Z3006 60) 63),(R u63 (R u60 Z3006 60) 63)⟩⟩,⟨⟨Z542,(R (R (R Z4524 u39 39) u96 96) u103 103),Z542,Z542⟩,⟨(R u93 Z1484 93),(R Z5262 u96 96),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2302 45),Z6074,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3376,Z7090,Z3376,Z3376⟩⟩,⟨⟨Z696,Z4927,Z696,Z696⟩,⟨Z1763,(R (R (R Z5395 u39 39) u84 84) u103 103),Z1763,Z1763⟩,⟨(R u113 Z2506 113),Z6500,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3637,Z7380,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4070,(R Z7617 u64 64),(R u65 Z125 65)⟩,⟨(R Z1118 u24 24),Z5071,(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z1963,Z5608,Z1963,Z1963⟩,⟨(R (R Z2810 u39 39) u56 56),Z6757,(R (R Z2810 u39 39) u56 56),(R (R Z2810 u39 39) u56 56)⟩⟩,⟨⟨(R u65 Z434 65),Z4247,Z7779,(R u65 Z434 65)⟩,⟨Z1396,Z5173,Z1396,Z1396⟩,⟨Z2220,Z5769,Z2220,Z2220⟩,⟨(R u60 Z3066 60),Z6887,(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨Z562,(R (R Z4589 u39 39) u103 103),Z562,Z562⟩,⟨(R u29 Z1503 29),Z5296,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2326 109),Z6160,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3456,Z7180,Z3456,Z3456⟩⟩,⟨⟨(R u16 Z781 16),(R (R Z4952 u86 86) u87 87),(R u16 Z781 16),(R u16 Z781 16)⟩,⟨Z1820,(R (R Z5457 u86 86) u96 96),Z1820,Z1820⟩,⟨(R u49 Z2523 49),Z6552,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3696,Z7499,Z3696,Z3696⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3765,Z7533,(R u65 Z26 65)⟩,⟨Z883,(R Z4980 u96 96),Z883,Z883⟩,⟨Z1846,(R Z5511 u87 87),Z1846,Z1846⟩,⟨(R u49 Z2576 49),Z6620,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z182,Z4124,(R Z7711 u64 64),Z182⟩,⟨Z1316,(R Z5103 u87 87),Z1316,Z1316⟩,⟨(R u72 Z2071 72),(R Z5661 u96 96),(R u72 Z2071 72),(R u72 Z2071 72)⟩,⟨(R u113 Z2921 113),Z6810,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z495,(R Z4363 u86 86),Z7821,Z495⟩,⟨(R u60 Z1423 60),(R (R (R Z5214 u39 39) u86 86) u103 103),(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨Z2253,Z5960,Z2253,Z2253⟩,⟨Z3205,Z6969,Z3205,Z3205⟩⟩,⟨⟨(R u16 Z584 16),(R (R Z4642 u39 39) u103 103),(R u16 Z584 16),(R u16 Z584 16)⟩,⟨(R u63 (R u29 Z1568 29) 63),(R Z5350 u84 84),(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u109 Z2363 109),Z6272,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3528,Z7257,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3859,Z7549,(R u1 Z44 1)⟩,⟨Z962,(R Z5007 u96 96),Z962,Z962⟩,⟨Z1865,(R Z5544 u87 87),Z1865,Z1865⟩,⟨(R u113 Z2614 113),Z6680,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u72 Z277 72),Z4167,Z7738,(R u72 Z277 72)⟩,⟨Z1346,Z5129,Z1346,Z1346⟩,⟨Z2152,(R (R (R Z5709 u39 39) u96 96) u103 103),Z2152,Z2152⟩,⟨Z2990,Z6842,Z2990,Z2990⟩⟩,⟨⟨Z512,(R Z4470 u96 96),Z512,Z512⟩,⟨(R (R (R Z1464 u84 84) u96 96) u124 124),Z5245,(R (R (R Z1464 u84 84) u96 96) u124 124),(R (R (R Z1464 u84 84) u96 96) u124 124)⟩,⟨Z2283,Z6017,Z2283,Z2283⟩,⟨Z3337,Z7029,Z3337,Z3337⟩⟩,⟨⟨(R Z617 u80 80),(R Z4910 u96 96),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨Z1734,(R Z5375 u84 84),Z1734,Z1734⟩,⟨(R Z2456 u64 64),Z6408,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3595,Z7318,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3883,Z7583,(R u1 Z91 1)⟩,⟨Z1009,Z5045,Z1009,Z1009⟩,⟨Z1937,(R Z5579 u87 87),Z1937,Z1937⟩,⟨Z2752,Z6725,Z2752,Z2752⟩⟩,⟨⟨(R u88 (R u72 Z382 72) 88),Z4220,Z7760,(R u88 (R u72 Z382 72) 88)⟩,⟨Z1375,Z5152,Z1375,Z1375⟩,⟨Z2185,(R Z5736 u96 96),Z2185,Z2185⟩,⟨(R (R Z3046 u124 124) u127 127),Z6863,(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨Z546,(R Z4534 u96 96),Z546,Z546⟩,⟨(R u93 Z1488 93),Z5272,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R (R u45 Z2312 45) u61 61),Z6088,(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,⟨Z3385,Z7101,Z3385,Z3385⟩⟩,⟨⟨(R Z721 u80 80),Z4932,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R Z1788 u39 39),(R (R Z5426 u86 86) u87 87),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2510 113),Z6516,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3644,Z7390,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4080 u96 96),Z7625,(R u65 Z129 65)⟩,⟨Z1161,(R (R Z5077 u84 84) u96 96),Z1161,Z1161⟩,⟨Z1973,Z5612,Z1973,Z1973⟩,⟨(R u120 Z2871 120),Z6768,(R u120 Z2871 120),(R u120 Z2871 120)⟩⟩,⟨⟨Z455,(R (R Z4270 u84 84) u96 96),(R Z7786 u64 64),Z455⟩,⟨Z1407,Z5185,Z1407,Z1407⟩,⟨Z2235,Z5781,Z2235,Z2235⟩,⟨(R (R u60 Z3073 60) u64 64),Z6915,(R (R u60 Z3073 60) u64 64),(R (R u60 Z3073 60) u64 64)⟩⟩,⟨⟨(R u16 Z566 16),Z4593,(R u16 Z566 16),(R u16 Z566 16)⟩,⟨(R u29 Z1507 29),(R (R (R Z5316 u84 84) u86 86) u96 96),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 Z2331 45),Z6192,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3470,Z7204,Z3470,Z3470⟩⟩,⟨⟨(R u16 Z789 16),(R Z4956 u86 86),(R u16 Z789 16),(R u16 Z789 16)⟩,⟨Z1824,(R Z5464 u86 86),Z1824,Z1824⟩,⟨(R u49 Z2528 49),Z6564,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3715,Z7514,Z3715,Z3715⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3729,Z7519,(R u1 Z11 1)⟩,⟨(R u16 (R Z799 u8 8) 16),(R Z4964 u86 86),(R u16 (R Z799 u8 8) 16),(R u16 (R Z799 u8 8) 16)⟩,⟨Z1829,(R Z5471 u86 86),Z1829,Z1829⟩,⟨(R u113 Z2549 113),Z6576,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R Z162 u8 8),(R (R Z4092 u39 39) u103 103),Z7690,(R Z162 u8 8)⟩,⟨(R u29 Z1261 29),(R Z5082 u84 84),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z2041,(R (R Z5627 u39 39) u103 103),Z2041,Z2041⟩,⟨(R u120 Z2877 120),Z6777,(R u120 Z2877 120),(R u120 Z2877 120)⟩⟩,⟨⟨Z475,(R (R (R Z4284 u39 39) u84 84) u103 103),Z7801,Z475⟩,⟨Z1412,(R (R Z5197 u84 84) u96 96),Z1412,Z1412⟩,⟨Z2240,Z5800,Z2240,Z2240⟩,⟨(R u109 (R u93 Z3141 93) 109),Z6949,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u16 Z571 16),Z4602,(R u16 Z571 16),(R u16 Z571 16)⟩,⟨(R u93 Z1533 93),(R (R Z5325 u84 84) u86 86),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u45 Z2336 45),Z6212,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3491,Z7209,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3793,(R Z7538 u64 64),(R u65 Z32 65)⟩,⟨Z907,Z4992,Z907,Z907⟩,⟨Z1852,(R Z5523 u87 87),Z1852,Z1852⟩,⟨(R u49 Z2587 49),Z6640,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4146 u96 96),Z7718,(R u65 Z221 65)⟩,⟨Z1327,(R Z5110 u87 87),Z1327,Z1327⟩,⟨(R u120 (R u72 Z2076 72) 120),Z5673,(R u120 (R u72 Z2076 72) 120),(R u120 (R u72 Z2076 72) 120)⟩,⟨(R u60 Z2947 60),(R Z6817 u64 64),(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨Z500,Z4422,(R Z7832 u64 64),Z500⟩,⟨(R u60 Z1428 60),(R (R Z5224 u87 87) u96 96),(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R u60 Z2261 60),Z5988,(R u60 Z2261 60),(R u60 Z2261 60)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),Z6987,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨Z599,Z4666,Z599,Z599⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5357 u84 84),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u63 (R u45 Z2385 45) 63),Z6368,(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩,⟨Z3563,Z7285,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3868,Z7554,(R u65 Z65 65)⟩,⟨(R Z986 u84 84),Z5016,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1870,(R Z5552 u87 87),Z1870,Z1870⟩,⟨Z2628,Z6696,Z2628,Z2628⟩⟩,⟨⟨Z291,(R Z4194 u86 86),Z7745,Z291⟩,⟨Z1354,(R Z5138 u96 96),Z1354,Z1354⟩,⟨Z2161,(R (R (R Z5717 u39 39) u96 96) u103 103),Z2161,Z2161⟩,⟨(R Z2995 u124 124),Z6849,(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨Z532,(R Z4516 u96 96),Z532,Z532⟩,⟨(R u29 Z1471 29),Z5252,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R Z2292 u124 124),Z6032,(R Z2292 u124 124),(R Z2292 u124 124)⟩,⟨Z3353,Z7082,Z3353,Z3353⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4916,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1753,(R Z5383 u84 84),Z1753,Z1753⟩,⟨(R Z2484 u80 80),Z6428,(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨Z3616,Z7345,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4051,(R Z7604 u64 64),(R u1 Z102 1)⟩,⟨(R u29 Z1044 29),(R Z5062 u96 96),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1946,Z5593,Z1946,Z1946⟩,⟨(R u120 Z2763 120),Z6742,(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨(R u88 (R u72 Z391 72) 88),Z4227,Z7769,(R u88 (R u72 Z391 72) 88)⟩,⟨Z1384,Z5160,Z1384,Z1384⟩,⟨Z2199,Z5756,Z2199,Z2199⟩,⟨(R Z3051 u127 127),Z6872,(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨Z555,(R (R Z4557 u39 39) u103 103),Z555,Z555⟩,⟨(R u93 Z1495 93),Z5283,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2317 109),Z6132,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3422,Z7158,Z3422,Z3422⟩⟩,⟨⟨(R Z771 u80 80),(R Z4940 u84 84),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R Z1812 u103 103),(R Z5438 u86 86),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2515 113),Z6534,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3672,Z7491,Z3672,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3739,Z7523,(R u65 Z19 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z4970 u87 87),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1833,(R (R (R Z5482 u39 39) u86 86) u103 103),Z1833,Z1833⟩,⟨(R u113 Z2553 113),Z6592,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R Z166 u8 8),Z4099,(R Z7696 u64 64),(R Z166 u8 8)⟩,⟨(R u93 Z1286 93),(R (R Z5091 u86 86) u96 96),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R (R (R Z2054 u8 8) u39 39) u56 56),Z5641,(R (R (R Z2054 u8 8) u39 39) u56 56),(R (R (R Z2054 u8 8) u39 39) u56 56)⟩,⟨(R u120 (R u88 Z2882 88) 120),Z6799,(R u120 (R u88 Z2882 88) 120),(R u120 (R u88 Z2882 88) 120)⟩⟩,⟨⟨Z481,(R (R Z4327 u86 86) u96 96),Z7806,Z481⟩,⟨Z1416,(R Z5201 u84 84),Z1416,Z1416⟩,⟨(R u60 Z2245 60),(R (R Z5823 u39 39) u103 103),(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨Z3175,Z6953,Z3175,Z3175⟩⟩,⟨⟨(R u16 Z576 16),(R (R Z4625 u39 39) u103 103),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R u29 Z1554 29),(R Z5340 u84 84),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2356 109),Z6224,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3500,Z7241,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3813,Z7542,(R u1 Z37 1)⟩,⟨(R Z933 u84 84),Z4997,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1856,(R (R Z5532 u87 87) u96 96),Z1856,Z1856⟩,⟨(R u49 Z2591 49),Z6653,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u65 Z233 65),Z4155,Z7725,(R u65 Z233 65)⟩,⟨Z1333,Z5118,Z1333,Z1333⟩,⟨(R u109 Z2115 109),(R (R Z5682 u39 39) u103 103),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u60 Z2959 60),Z6833,(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨Z504,(R (R Z4440 u39 39) u103 103),(R Z7841 u64 64),Z504⟩,⟨(R u60 Z1432 60),(R Z5233 u87 87),(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨Z2270,Z5996,Z2270,Z2270⟩,⟨Z3317,(R Z7000 u64 64),Z3317,Z3317⟩⟩,⟨⟨Z606,Z4687,Z606,Z606⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R (R (R Z5365 u39 39) u84 84) u96 96) u103 103),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u63 (R u45 Z2398 45) 63),Z6380,(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩,⟨Z3572,Z7311,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3876,Z7559,(R u65 Z69 65)⟩,⟨Z993,Z5027,Z993,Z993⟩,⟨(R u109 Z1906 109),(R (R (R Z5560 u39 39) u87 87) u103 103),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R (R Z2678 u84 84) u124 124),(R Z6708 u64 64),(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩⟩,⟨⟨(R (R Z322 u8 8) u39 39),Z4203,Z7749,(R (R Z322 u8 8) u39 39)⟩,⟨Z1358,(R Z5142 u96 96),Z1358,Z1358⟩,⟨Z2176,(R Z5723 u96 96),Z2176,Z2176⟩,⟨(R u60 Z3002 60),(R Z6855 u64 64),(R u60 Z3002 60),(R u60 Z3002 60)⟩⟩,⟨⟨Z538,(R (R (R Z4521 u39 39) u96 96) u103 103),Z538,Z538⟩,⟨(R u29 Z1477 29),(R Z5259 u96 96),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2298 45),Z6064,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3372,Z7087,Z3372,Z3372⟩⟩,⟨⟨Z671,Z4924,Z671,Z671⟩,⟨Z1760,(R (R (R Z5390 u39 39) u84 84) u103 103),Z1760,Z1760⟩,⟨(R u49 Z2490 49),Z6444,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3632,Z7367,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4056,Z7612,(R u65 Z116 65)⟩,⟨Z1114,Z5066,Z1114,Z1114⟩,⟨Z1960,(R Z5601 u96 96),Z1960,Z1960⟩,⟨Z2787,Z6754,Z2787,Z2787⟩⟩,⟨⟨(R (R u72 Z401 72) u80 80),Z4232,Z7774,(R (R u72 Z401 72) u80 80)⟩,⟨Z1393,(R (R Z5167 u39 39) u103 103),Z1393,Z1393⟩,⟨Z2212,(R (R Z5763 u39 39) u103 103),Z2212,Z2212⟩,⟨(R u60 Z3060 60),(R Z6880 u64 64),(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨Z559,Z4564,Z559,Z559⟩,⟨Z1500,(R (R Z5290 u39 39) u103 103),Z1500,Z1500⟩,⟨(R u109 Z2322 109),Z6152,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3452,Z7170,Z3452,Z3452⟩⟩,⟨⟨Z776,(R (R (R Z4944 u39 39) u84 84) u103 103),Z776,Z776⟩,⟨(R Z1817 u103 103),(R Z5449 u86 86),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2519 113),Z6541,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3689,Z7495,Z3689,Z3689⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3760,Z7529,(R u65 Z23 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R Z4974 u87 87),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1837,(R Z5494 u86 86),Z1837,Z1837⟩,⟨(R u113 Z2557 113),Z6608,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z176,Z4114,Z7706,Z176⟩,⟨Z1309,(R Z5096 u86 86),Z1309,Z1309⟩,⟨(R u120 Z2068 120),(R Z5656 u96 96),(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R u120 (R u88 Z2886 88) 120),(R Z6805 u64 64),(R u120 (R u88 Z2886 88) 120),(R u120 (R u88 Z2886 88) 120)⟩⟩,⟨⟨Z489,(R Z4343 u86 86),(R Z7816 u64 64),Z489⟩,⟨(R u60 Z1420 60),(R Z5209 u86 86),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨Z2249,Z5841,Z2249,Z2249⟩,⟨(R (R Z3182 u61 61) u64 64),Z6957,(R (R Z3182 u61 61) u64 64),(R (R Z3182 u61 61) u64 64)⟩⟩,⟨⟨Z580,(R (R Z4630 u39 39) u103 103),Z580,Z580⟩,⟨(R u29 Z1564 29),(R Z5345 u84 84),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2360 109),Z6256,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3506,Z7248,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3830,Z7546,(R u1 Z41 1)⟩,⟨Z943,(R (R (R Z5004 u39 39) u96 96) u103 103),Z943,Z943⟩,⟨Z1860,(R (R Z5536 u87 87) u96 96),Z1860,Z1860⟩,⟨(R u113 Z2605 113),Z6668,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z267,Z4162,Z7733,Z267⟩,⟨Z1343,Z5125,Z1343,Z1343⟩,⟨Z2136,Z5693,Z2136,Z2136⟩,⟨Z2978,Z6839,Z2978,Z2978⟩⟩,⟨⟨Z509,Z4462,Z7846,Z509⟩,⟨(R (R (R Z1461 u84 84) u96 96) u124 124),(R (R Z5239 u39 39) u103 103),(R (R (R Z1461 u84 84) u96 96) u124 124),(R (R (R Z1461 u84 84) u96 96) u124 124)⟩,⟨Z2277,Z6008,Z2277,Z2277⟩,⟨Z3323,(R Z7015 u64 64),Z3323,Z3323⟩⟩,⟨⟨(R Z613 u80 80),(R Z4906 u86 86),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1712,(R (R Z5371 u84 84) u96 96),Z1712,Z1712⟩,⟨(R (R Z2433 u103 103) u127 127),Z6393,(R (R Z2433 u103 103) u127 127),(R (R Z2433 u103 103) u127 127)⟩,⟨Z3589,Z7315,Z3589,Z3589⟩⟩⟩,⟨⟨⟨Z88,Z3880,Z7580,Z88⟩,⟨Z1003,(R (R Z5034 u39 39) u103 103),Z1003,Z1003⟩,⟨Z1928,(R Z5567 u87 87),Z1928,Z1928⟩,⟨(R u113 Z2726 113),Z6720,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u72 Z331 72),(R Z4212 u96 96),Z7756,(R u72 Z331 72)⟩,⟨Z1369,(R (R Z5149 u39 39) u103 103),Z1369,Z1369⟩,⟨Z2182,(R (R (R Z5730 u39 39) u96 96) u103 103),Z2182,Z2182⟩,⟨(R u60 Z3009 60),Z6860,(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨Z543,(R Z4527 u96 96),Z543,Z543⟩,⟨(R u93 Z1485 93),(R Z5263 u96 96),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2303 45),Z6076,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3380,Z7092,Z3380,Z3380⟩⟩,⟨⟨(R Z718 u80 80),(R (R Z4929 u39 39) u103 103),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨Z1765,(R Z5401 u84 84),Z1765,Z1765⟩,⟨(R u113 Z2507 113),Z6504,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3639,Z7381,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4074,Z7618,(R u65 Z126 65)⟩,⟨(R Z1119 u24 24),(R (R Z5074 u84 84) u87 87),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1969,(R (R Z5609 u39 39) u103 103),Z1969,Z1969⟩,⟨(R (R (R Z2839 u87 87) u103 103) u127 127),Z6758,(R (R (R Z2839 u87 87) u103 103) u127 127),(R (R (R Z2839 u87 87) u103 103) u127 127)⟩⟩,⟨⟨(R u65 Z440 65),Z4248,(R Z7781 u64 64),(R u65 Z440 65)⟩,⟨Z1400,Z5176,Z1400,Z1400⟩,⟨Z2223,Z5772,Z2223,Z2223⟩,⟨(R u60 Z3067 60),(R Z6900 u64 64),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨Z563,(R (R Z4590 u39 39) u103 103),Z563,Z563⟩,⟨(R u29 Z1504 29),Z5301,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2328 109),(R Z6168 u64 64),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3458,Z7182,Z3458,Z3458⟩⟩,⟨⟨(R u16 Z783 16),(R Z4953 u86 86),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1821,(R (R Z5458 u86 86) u96 96),Z1821,Z1821⟩,⟨(R u49 Z2524 49),Z6556,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3707,(R Z7500 u64 64),Z3707,Z3707⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3767,Z7534,(R u65 Z27 65)⟩,⟨Z894,Z4981,Z894,Z894⟩,⟨Z1847,(R (R (R Z5513 u39 39) u87 87) u103 103),Z1847,Z1847⟩,⟨(R u49 Z2577 49),Z6624,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R u72 Z185 72),(R Z4126 u84 84),Z7712,(R u72 Z185 72)⟩,⟨Z1317,(R (R Z5104 u87 87) u96 96),Z1317,Z1317⟩,⟨(R u120 (R u72 Z2072 72) 120),(R (R Z5664 u39 39) u103 103),(R u120 (R u72 Z2072 72) 120),(R u120 (R u72 Z2072 72) 120)⟩,⟨(R u113 Z2927 113),Z6811,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z496,(R (R Z4378 u87 87) u96 96),Z7824,Z496⟩,⟨Z1424,(R Z5215 u86 86),Z1424,Z1424⟩,⟨(R u60 Z2254 60),Z5964,(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨Z3207,(R Z6970 u64 64),Z3207,Z3207⟩⟩,⟨⟨Z585,(R (R Z4643 u39 39) u103 103),Z585,Z585⟩,⟨(R u63 (R u29 Z1569 29) 63),(R (R Z5352 u84 84) u96 96),(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R u109 Z2364 109),Z6280,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3530,Z7259,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3860,Z7550,(R u1 Z45 1)⟩,⟨Z982,(R Z5010 u96 96),Z982,Z982⟩,⟨Z1866,(R Z5545 u87 87),Z1866,Z1866⟩,⟨(R u113 Z2615 113),Z6682,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z282,Z4168,(R Z7740 u64 64),Z282⟩,⟨Z1347,(R (R Z5130 u39 39) u103 103),Z1347,Z1347⟩,⟨Z2156,(R Z5710 u96 96),Z2156,Z2156⟩,⟨Z2991,Z6843,Z2991,Z2991⟩⟩,⟨⟨Z519,(R Z4471 u96 96),Z519,Z519⟩,⟨(R (R (R Z1465 u84 84) u96 96) u124 124),(R Z5247 u96 96),(R (R (R Z1465 u84 84) u96 96) u124 124),(R (R (R Z1465 u84 84) u96 96) u124 124)⟩,⟨Z2286,Z6020,Z2286,Z2286⟩,⟨Z3339,(R Z7030 u64 64),Z3339,Z3339⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4911,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1735,(R Z5376 u84 84),Z1735,Z1735⟩,⟨Z2467,Z6412,Z2467,Z2467⟩,⟨Z3596,(R Z7319 u64 64),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3884,(R Z7587 u64 64),(R u1 Z92 1)⟩,⟨(R Z1010 u24 24),(R Z5057 u84 84),(R Z1010 u24 24),(R Z1010 u24 24)⟩,⟨Z1938,(R Z5587 u96 96),Z1938,Z1938⟩,⟨Z2753,Z6729,Z2753,Z2753⟩⟩,⟨⟨(R u72 Z383 72),(R (R Z4222 u39 39) u103 103),Z7761,(R u72 Z383 72)⟩,⟨Z1377,Z5155,Z1377,Z1377⟩,⟨Z2187,(R Z5738 u96 96),Z2187,Z2187⟩,⟨(R (R Z3047 u124 124) u127 127),Z6864,(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨Z547,(R Z4546 u96 96),Z547,Z547⟩,⟨(R u93 Z1489 93),(R (R Z5277 u39 39) u103 103),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2313 109),Z6092,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3386,Z7129,Z3386,Z3386⟩⟩,⟨⟨Z722,Z4935,Z722,Z722⟩,⟨Z1789,(R (R Z5432 u86 86) u96 96),Z1789,Z1789⟩,⟨(R u113 Z2511 113),Z6520,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3645,Z7392,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4084,(R Z7626 u64 64),(R u65 Z130 65)⟩,⟨Z1167,(R Z5078 u84 84),Z1167,Z1167⟩,⟨Z1974,Z5615,Z1974,Z1974⟩,⟨(R u120 (R u88 Z2873 88) 120),Z6770,(R u120 (R u88 Z2873 88) 120),(R u120 (R u88 Z2873 88) 120)⟩⟩,⟨⟨Z459,(R Z4274 u84 84),Z7789,Z459⟩,⟨Z1408,(R (R Z5193 u84 84) u86 86),Z1408,Z1408⟩,⟨Z2236,(R (R Z5790 u39 39) u103 103),Z2236,Z2236⟩,⟨(R (R u60 Z3075 60) u64 64),Z6918,(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨Z567,Z4595,Z567,Z567⟩,⟨(R u29 Z1508 29),(R (R Z5317 u84 84) u86 86),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 Z2332 45),Z6196,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3471,Z7205,Z3471,Z3471⟩⟩,⟨⟨(R u16 Z790 16),(R (R (R Z4958 u39 39) u86 86) u103 103),(R u16 Z790 16),(R u16 Z790 16)⟩,⟨Z1825,(R (R (R Z5465 u39 39) u86 86) u103 103),Z1825,Z1825⟩,⟨(R u49 Z2529 49),(R Z6565 u64 64),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3716,Z7515,Z3716,Z3716⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31568 ok31568)
