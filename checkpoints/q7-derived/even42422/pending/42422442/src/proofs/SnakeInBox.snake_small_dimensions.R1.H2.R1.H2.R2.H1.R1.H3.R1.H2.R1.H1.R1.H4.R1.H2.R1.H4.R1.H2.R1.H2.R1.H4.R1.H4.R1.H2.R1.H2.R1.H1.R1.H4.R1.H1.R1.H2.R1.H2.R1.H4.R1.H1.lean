import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H4_R1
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
private def s40542 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3547567) (lf 8781388847497343172622) (lf 57349)) (node (lf 100617059360903) (lf 95668450738216) (lf 8560226106682844512324) (lf 100617059360903)) (node (lf 8523358271) (lf 900825483422728222) (lf 8523358271) (lf 8523358271)) (node (lf 17114603743) (lf 882790748645785614) (lf 17114603743) (lf 17114603743))) (node (node (lf 1138699) (lf 3408183) (lf 8781388851895389683734) (lf 1138699)) (node (lf 61026184060971) (lf 1008911880586788928) (lf 61026184060971) (lf 61026184060971)) (node (lf 1035937878814244998) (lf 13690830888) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 7047274535) (lf 1130494776941264932) (lf 7047274535) (lf 7047274535))) (node (node (lf 46731190542357) (lf 3260777) (lf 9002839860469435924516) (lf 46731190542357)) (node (lf 93091568025198314593337364) (lf 9371648634557661675544) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 12322920488879407022094) (lf 7379562419573154644020) (lf 12322920488879407022094) (lf 12322920488879407022094)) (node (lf 16577896691) (lf 1153018272033013808) (lf 16577896691) (lf 16577896691))) (node (node (lf 12416393367) (lf 1008895936929988632) (lf 8560118009296671146032) (lf 12416393367)) (node (lf 94298575369917379513745432) (lf 900805692213231644) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 5839167561) (lf 8265105225299742343240) (lf 5839167561) (lf 5839167561)) (node (lf 2056315) (lf 1130534364192292972) (lf 2056315) (lf 2056315)))) (node (node (node (lf 1204363) (lf 3375389) (lf 7305793436785970806798) (lf 1204363)) (node (lf 57728186064937) (lf 1597480) (lf 9445669823322025230406) (lf 57728186064937)) (node (lf 70922862534705) (lf 14362001438) (lf 70922862534705) (lf 70922862534705)) (node (lf 942181) (lf 698140415546802196) (lf 942181) (lf 942181))) (node (node (lf 9887797121270128132100) (lf 3522881) (lf 7231952421693516349462) (lf 9887797121270128132100)) (node (lf 105015240155303) (lf 1008918477656555596) (lf 105015240155303) (lf 105015240155303)) (node (lf 13490512069) (lf 7084369473998944649260) (lf 13490512069) (lf 13490512069)) (node (lf 9076870068535266164902) (lf 1130533259848810532) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 117108525703317) (lf 3252619) (lf 8707800041680603316260) (lf 117108525703317)) (node (lf 9002839869819446395028) (lf 954846689523728408) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14430134419) (lf 123157382692916) (lf 14430134419) (lf 14430134419)) (node (lf 139104664576213) (lf 1153022668266995739) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 990895282651873428) (lf 819744752848519196) (lf 8781541988576371720240) (lf 990895282651873428)) (node (lf 499739) (lf 100066027552796) (lf 499739) (lf 499739)) (node (lf 104576584825608356753915930) (lf 139652204838996) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 141304224719085) (lf 7231763265011608305676) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 1613957) (lf 3178789) (lf 7305649324896429572116) (lf 1613957)) (node (lf 59926403964965) (lf 13087637548) (lf 9445795942803289505896) (lf 59926403964965)) (node (lf 565315) (lf 900815587817930792) (lf 565315) (lf 565315)) (node (lf 1990891) (lf 1044920335634071572) (lf 1990891) (lf 1990891))) (node (node (lf 1171471) (lf 3440973) (lf 9076734915458884042774) (lf 1171471)) (node (lf 35737416622121) (lf 1144030864524427348) (lf 35737416622121) (lf 35737416622121)) (node (lf 59928551710789) (lf 8265096202707324796972) (lf 59928551710789) (lf 59928551710789)) (node (lf 16040943819) (lf 1130512369261789222) (lf 16040943819) (lf 16040943819))) (node (node (lf 47830836387863) (lf 3408255) (lf 7305703377987562766374) (lf 47830836387863)) (node (lf 93696104703966975552176150) (lf 7896026202248525037592) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 117112149942421) (lf 8265105215404137693238) (lf 117112149942421) (lf 117112149942421)) (node (lf 13798732086116386258998) (lf 936857584546742342) (lf 13798732086116386258998) (lf 13798732086116386258998))) (node (node (lf 1297089471254331416) (lf 10939072542) (lf 8560172056890246201400) (lf 1297089471254331416)) (node (lf 1466523) (lf 117658213859356) (lf 1466523) (lf 1466523)) (node (lf 1810525) (lf 747682759690207244) (lf 1810525) (lf 1810525)) (node (lf 9445881521099733975230) (lf 8560036924712169029644) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 1368199) (lf 3506477) (lf 8707691946493453205524) (lf 1368199)) (node (lf 103915728511141) (lf 1144013272338382900) (lf 103915728511141) (lf 103915728511141)) (node (lf 125908377247941) (lf 900825483422728232) (lf 125908377247941) (lf 125908377247941)) (node (lf 6778560549) (lf 1130511268676403222) (lf 6778560549) (lf 6778560549))) (node (node (lf 1712305) (lf 3277145) (lf 6789194542823244169252) (lf 1712305)) (node (lf 12282388627) (lf 17046986878) (lf 12282388627) (lf 12282388627)) (node (lf 8707854109071898132676) (lf 105564793733166) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1135037413930598572) (lf 1130511270421233712) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 7896026202252887867526) (lf 107212584583192) (lf 8560181054193896308774) (lf 7896026202252887867526)) (node (lf 9076653869361651925158) (lf 116558433779736) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 7986667543) (lf 116561118134336) (lf 7986667543) (lf 7986667543)) (node (lf 17249001717) (lf 1130534362313244752) (lf 17249001717) (lf 17249001717))) (node (node (lf 88255274378863047984037892) (lf 112163272884254) (lf 9445669815625443835960) (lf 88255274378863047984037892)) (node (lf 8389107741) (lf 1008900880973791262) (lf 8389107741) (lf 8389107741)) (node (lf 16980353237) (lf 1130534357749841932) (lf 16980353237) (lf 16980353237)) (node (lf 17249050849) (lf 8707754992490189996044) (lf 17249050849) (lf 17249050849))))) (node (node (node (node (lf 155655) (lf 3260685) (lf 9445480641351349747726) (lf 155655)) (node (lf 1035923583015338118) (lf 107215269134376) (lf 9445669822222513602628) (lf 1035923583015338118)) (node (lf 4228243487) (lf 1008911876090232862) (lf 4228243487) (lf 4228243487)) (node (lf 8657838161) (lf 936833944174329870) (lf 8657838161) (lf 8657838161))) (node (node (lf 5033287691) (lf 3211577) (lf 6789149499130388987926) (lf 5033287691)) (node (lf 34637904994319) (lf 13087801408) (lf 34637904994319) (lf 34637904994319)) (node (lf 44535120453701) (lf 14362001448) (lf 44535120453701) (lf 44535120453701)) (node (lf 7986798631) (lf 1130504672546062372) (lf 7986798631) (lf 7986798631))) (node (node (lf 83418980732527781374738436) (lf 3195245) (lf 8560172045895129923620) (lf 83418980732527781374738436)) (node (lf 101716973740197) (lf 864774695634059288) (lf 101716973740197) (lf 101716973740197)) (node (lf 6510223437) (lf 105565196386356) (lf 6510223437) (lf 6510223437)) (node (lf 9224480056519836713138) (lf 891813891691561016) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 253979) (lf 10201096216) (lf 9076626843361478115376) (lf 253979)) (node (lf 106115288719541) (lf 10469310492) (lf 106115288719541) (lf 106115288719541)) (node (lf 5839069209) (lf 139651399532616) (lf 5839069209) (lf 5839069209)) (node (lf 2089211) (lf 1108015261108060268) (lf 2089211) (lf 2089211)))) (node (node (node (lf 1597587) (lf 3490077) (lf 8560181040999756775438) (lf 1597587)) (node (lf 7181033515) (lf 819749701120606252) (lf 9076843028238220197958) (lf 7181033515)) (node (lf 141300197744825) (lf 783720896249823272) (lf 141300197744825) (lf 141300197744825)) (node (lf 942183) (lf 747682760227078164) (lf 942183) (lf 942183))) (node (node (lf 95118293049483) (lf 3227973) (lf 8707691947592964833302) (lf 95118293049483)) (node (lf 131403384971431) (lf 13691805772) (lf 131403384971431) (lf 131403384971431)) (node (lf 128107132035269) (lf 7896071249239915102252) (lf 128107132035269) (lf 128107132035269)) (node (lf 13282128667113555558440) (lf 1107975678689460260) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 117108525670533) (lf 3449251) (lf 9445669804630327558180) (lf 117108525670533)) (node (lf 31339772796967) (lf 6420241640352802766872) (lf 31339772796967) (lf 31339772796967)) (node (lf 5704933445) (lf 139650057355316) (lf 5704933445) (lf 5704933445)) (node (lf 16980549813) (lf 936856485035114564) (lf 16980549813) (lf 16980549813))) (node (node (lf 86441664369572064459407374) (lf 918823944650850332) (lf 8560226095687728234544) (lf 86441664369572064459407374)) (node (lf 417835) (lf 7896071240443822080028) (lf 417835) (lf 417835)) (node (lf 2056413) (lf 9372081014206750490710) (lf 2056413) (lf 2056413)) (node (lf 9445872513900345000124) (lf 6493920523659648335884) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 11074183301) (lf 3309861) (lf 8781388850795878055956) (lf 11074183301)) (node (lf 59926672416781) (lf 954870335063883822) (lf 59926672416781) (lf 59926672416781)) (node (lf 1614019) (lf 819754091852234792) (lf 1614019) (lf 1614019)) (node (lf 1990819) (lf 1130534358286712852) (lf 1990819) (lf 1990819))) (node (node (lf 11745222795) (lf 3408207) (lf 9076861016248450646038) (lf 11745222795)) (node (lf 1369129474381414440) (lf 14362632278) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 59928551661581) (lf 117659287601196) (lf 59928551661581) (lf 59928551661581)) (node (lf 68726792478797) (lf 1130531060959739942) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 84023517438318590189256710) (lf 3539327) (lf 9076590809066900946982) (lf 84023517438318590189256710)) (node (lf 105015777091751) (lf 7896071238244798824472) (lf 105015777091751) (lf 105015777091751)) (node (lf 990909030104334484) (lf 138550679928886) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 16577880279) (lf 1062958374113345606) (lf 16577880279) (lf 16577880279))) (node (node (lf 319523) (lf 107213926793246) (lf 9445615772429915291704) (lf 319523)) (node (lf 2056347) (lf 94560953106462) (lf 2056347) (lf 2056347)) (node (lf 6510321693) (lf 1130504670935449612) (lf 6510321693) (lf 6510321693)) (node (lf 70927023841377) (lf 8560081960708442816524) (lf 70927023841377) (lf 70927023841377)))) (node (node (node (lf 13355835527) (lf 3457327) (lf 8781532965983954173972) (lf 13355835527)) (node (lf 130304007577741) (lf 1008906383028650038) (lf 130304007577741) (lf 130304007577741)) (node (lf 7822338331541218279556) (lf 1008911876090232872) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15638241445) (lf 1130517865746268182) (lf 15638241445) (lf 15638241445))) (node (node (lf 3422740499) (lf 3391835) (lf 8560081973902582349860) (lf 3422740499)) (node (lf 1482805) (lf 702645106767003672) (lf 1482805) (lf 1482805)) (node (lf 8707854107422429315212) (lf 7896125293534955274286) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1135037413527748780) (lf 1130517867491098672) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 1677910037) (lf 819744752580083736) (lf 8560226090190170095654) (lf 1677910037)) (node (lf 9076653868811560468630) (lf 139648178307096) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 103367511432038389123694614) (lf 9298122889031309770816) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 17249001657) (lf 1153035864219058256) (lf 17249001657) (lf 17249001657))) (node (node (lf 810742502000967812) (lf 117658683621406) (lf 9445777902016500924472) (lf 810742502000967812)) (node (lf 16980123837) (lf 963865983540641822) (lf 16980123837) (lf 16980123837)) (node (lf 16980353181) (lf 698140415144149006) (lf 16980353181) (lf 16980353181)) (node (lf 1157564759124213952) (lf 6051207674188580175886) (lf 1157564759124213952) (lf 1157564759124213952))))) (node (node (node (node (lf 1106053) (lf 3178773) (lf 8781442890692871716878) (lf 1106053)) (node (lf 31338833174565) (lf 112163272884264) (lf 9076861041537218084932) (lf 31338833174565)) (node (lf 12953575599) (lf 1008916274136809502) (lf 12953575599) (lf 12953575599)) (node (lf 141302345474257) (lf 1062927584632987662) (lf 141302345474257) (lf 141302345474257))) (node (node (lf 13624270987) (lf 3391803) (lf 6789194535126662774806) (lf 13624270987)) (node (lf 61026049777679) (lf 918844286085726280) (lf 61026049777679) (lf 61026049777679)) (node (lf 57729796874311) (lf 7527055302971760164908) (lf 57729796874311) (lf 57729796874311)) (node (lf 15638257863) (lf 1130512369127571492) (lf 15638257863) (lf 15638257863))) (node (node (lf 86321931657363) (lf 3285391) (lf 7674737337554715590692) (lf 86321931657363)) (node (lf 103916265447573) (lf 1008889885857398808) (lf 103916265447573) (lf 103916265447573)) (node (lf 14027432137) (lf 8265042163909842763828) (lf 14027432137) (lf 14027432137)) (node (lf 68727329169461) (lf 1044936279022436408) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1286173) (lf 89620666892316) (lf 8560172052492199690288) (lf 1286173)) (node (lf 12953526455) (lf 94568469331996) (lf 12953526455) (lf 12953526455)) (node (lf 6510157849) (lf 9298113888429124780108) (lf 6510157849) (lf 6510157849)) (node (lf 70926889558125) (lf 1130537662861443182) (lf 70926889558125) (lf 70926889558125)))) (node (node (node (lf 2483134469) (lf 3440927) (lf 8781713106670514438158) (lf 2483134469)) (node (lf 15772000427) (lf 918828892922937388) (lf 9076870049835984470086) (lf 15772000427)) (node (lf 141300197695665) (lf 900814488306286632) (lf 141300197695665) (lf 141300197695665)) (node (lf 1925349) (lf 1130504671472320532) (lf 1925349) (lf 1925349))) (node (node (lf 13758472325) (lf 3162439) (lf 7305793441184017317910) (lf 13758472325)) (node (lf 8781505959783715651750) (lf 963886881576763476) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1044949476249747652) (lf 7896107278036934131756) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 15638257865) (lf 792724797103849499) (lf 15638257865) (lf 15638257865))) (node (node (lf 7822122132367603810436) (lf 3391869) (lf 8781713118765142343716) (lf 7822122132367603810436)) (node (lf 65424767508503) (lf 6715398552731947221016) (lf 65424767508503) (lf 65424767508503)) (node (lf 64327135158293) (lf 7896071254737473241142) (lf 64327135158293) (lf 64327135158293)) (node (lf 139104664461525) (lf 1062957274601717828) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 4362330137) (lf 963859940924637212) (lf 9445777897618454413360) (lf 4362330137)) (node (lf 1548459) (lf 7896107269240841109532) (lf 1548459) (lf 1548459)) (node (lf 2056415) (lf 138004682096667) (lf 2056415) (lf 2056415)) (node (lf 70927023792239) (lf 6493992581253686394892) (lf 70927023792239) (lf 70927023792239)))) (node (node (node (lf 1543626759) (lf 3260711) (lf 6789194534027151147028) (lf 1543626759)) (node (lf 90673421184014633310388236) (lf 864790095440904244) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 1613893) (lf 954862082686615592) (lf 1613893) (lf 1613893)) (node (lf 7852597349) (lf 738675561106538518) (lf 7852597349) (lf 7852597349))) (node (node (lf 11879440525) (lf 3539279) (lf 6789149506826970382372) (lf 11879440525)) (node (lf 12953460909) (lf 15033720928) (lf 12953460909) (lf 12953460909)) (node (lf 100344827939109294114947084) (lf 138550008840236) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 139104127639757) (lf 1130534359494672422) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 118207768879251) (lf 109962102112323) (lf 8707691956389057855526) (lf 118207768879251)) (node (lf 135802102669479) (lf 7896107267041817853976) (lf 135802102669479) (lf 135802102669479)) (node (lf 1098999269653250196) (lf 8265042170506912530496) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 17114783927) (lf 1130537660177088582) (lf 17114783927) (lf 17114783927))) (node (node (lf 1368227) (lf 100066497314846) (lf 9002902921859335503928) (lf 1368227)) (node (lf 4362575917) (lf 112155286634526) (lf 4362575917) (lf 4362575917)) (node (lf 8389369933) (lf 1130512367516958732) (lf 8389369933) (lf 8389369933)) (node (lf 1729453183866994784) (lf 8560117989505461846028) (lf 1729453183866994784) (lf 1729453183866994784)))) (node (node (node (lf 1253511) (lf 3244337) (lf 8781695095570539806740) (lf 1253511)) (node (lf 8707709976289488486564) (lf 900825483422752832) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1630279) (lf 918844280247222312) (lf 1630279) (lf 1630279)) (node (lf 16443547845) (lf 1071941933532561430) (lf 16443547845) (lf 16443547845))) (node (node (lf 14161191059) (lf 3318163) (lf 9076590807967389319204) (lf 14161191059)) (node (lf 64324987412517) (lf 6641530511643681980440) (lf 64324987412517) (lf 64324987412517)) (node (lf 7449747527) (lf 117659421818926) (lf 7449747527) (lf 7449747527)) (node (lf 140203773452463) (lf 1130533260654116912) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 204823) (lf 878307490654584856) (lf 9003074048749571244070) (lf 204823)) (node (lf 31339772813337) (lf 864776894657314844) (lf 31339772813337) (lf 31339772813337)) (node (lf 135804116066455) (lf 139650862661696) (lf 135804116066455) (lf 135804116066455)) (node (lf 16443580601) (lf 1071984265065775208) (lf 16443580601) (lf 16443580601))) (node (node (lf 8412526040113556504708) (lf 123158389325854) (lf 9445804923614265196600) (lf 8412526040113556504708)) (node (lf 12684992669) (lf 1008905279020367902) (lf 12684992669) (lf 12684992669)) (node (lf 6510338079) (lf 738668412469018638) (lf 6510338079) (lf 6510338079)) (node (lf 3219847) (lf 8781325797102559870990) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 1138823) (lf 3162391) (lf 8560117990604973473806) (lf 1138823)) (node (lf 57728185999399) (lf 123156241842216) (lf 8707800060372300988486) (lf 57728185999399)) (node (lf 17114325167) (lf 13690830878) (lf 17114325167) (lf 17114325167)) (node (lf 1153045214564942032) (lf 1130534357884059662) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 24740957888523) (lf 3522875) (lf 8781442895090918227990) (lf 24740957888523)) (node (lf 91277957943850287122169870) (lf 13422362691) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 7047028805) (lf 7379508371979579588652) (lf 7047028805) (lf 7047028805)) (node (lf 16040911015) (lf 1130517866685792292) (lf 16040911015) (lf 16040911015))) (node (node (lf 117108525670547) (lf 3309941) (lf 9002902910864219226148) (lf 117108525670547)) (node (lf 134702322458773) (lf 810731499300388888) (lf 134702322458773) (lf 134702322458773)) (node (lf 1728595) (lf 112162266251316) (lf 1728595) (lf 1728595)) (node (lf 13724936101521842143284) (lf 1071957876786708536) (lf 13724936101521842143284) (lf 13724936101521842143284))) (node (node (lf 85837127663780156267462668) (lf 774708756574732316) (lf 9445615768031868780592) (lf 85837127663780156267462668)) (node (lf 12416622745) (lf 7822230220953321111580) (lf 12416622745) (lf 12416622745)) (node (lf 1549291054145536024) (lf 139651667968076) (lf 1549291054145536024) (lf 1549291054145536024)) (node (lf 114852675792889672658419772) (lf 1130538762775740532) (lf 114852675792889672658419772) (lf 114852675792889672658419772)))) (node (node (node (lf 4630814725) (lf 3178785) (lf 6789077440436839301140) (lf 4630814725)) (node (lf 8633859947400709554314) (lf 963877534184423468) (lf 9003074071839315427408) (lf 8633859947400709554314)) (node (lf 1153027620231151792) (lf 1008900880973791272) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 1925351) (lf 891797948303196180) (lf 1925351) (lf 1925351))) (node (node (lf 95118293049477) (lf 3293511) (lf 7674737329858134196246) (lf 95118293049477)) (node (lf 8781505959233624260750) (lf 14228414548) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 13758980235) (lf 7822338316140471222316) (lf 13758980235) (lf 13758980235)) (node (lf 7315742763) (lf 1130504672680280102) (lf 7315742763) (lf 7315742763))) (node (node (lf 7822230220957885309060) (lf 3506557) (lf 9076870031144286797860) (lf 7822230220957885309060)) (node (lf 65424633159703) (lf 7379508360984463310872) (lf 65424633159703) (lf 65424633159703)) (node (lf 7852433429) (lf 109963377180726) (lf 7852433429) (lf 7852433429)) (node (lf 9298262528114529304756) (lf 1098986071620747332) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 6509797401) (lf 10940022812) (lf 9445831940813982957616) (lf 6509797401)) (node (lf 1564843) (lf 8265060165114212745244) (lf 1564843) (lf 1564843)) (node (lf 1728667) (lf 666609718919331852) (lf 1728667) (lf 1728667)) (node (lf 141304358953199) (lf 8560027917512914272268) (lf 141304358953199) (lf 141304358953199)))) (node (node (node (lf 4764917767) (lf 3375405) (lf 9445525680646158417940) (lf 4764917767)) (node (lf 97318390292645) (lf 1008905283517022260) (lf 97318390292645) (lf 97318390292645)) (node (lf 97926681079912863791333380) (lf 900819985864507432) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7315693637) (lf 792718756635082774) (lf 7315693637) (lf 7315693637))) (node (node (lf 14027202703) (lf 3408215) (lf 8560036937906308562980) (lf 14027202703)) (node (lf 7717969971) (lf 1144037461594194016) (lf 7717969971) (lf 7717969971)) (node (lf 114912724033677) (lf 100067235512366) (lf 114912724033677) (lf 114912724033677)) (node (lf 139104127590573) (lf 1153059504457252902) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 118209782145171) (lf 89620398456856) (lf 8560172046994641551398) (lf 118209782145171)) (node (lf 105015642742935) (lf 112160387203096) (lf 105015642742935) (lf 105015642742935)) (node (lf 5839151127) (lf 112163071557696) (lf 5839151127) (lf 5839151127)) (node (lf 140204310421687) (lf 1044949473161969744) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 29140078370853) (lf 109962102112286) (lf 8707800052675719594040) (lf 29140078370853)) (node (lf 4094074909) (lf 138546786926622) (lf 4094074909) (lf 4094074909)) (node (lf 15101305037) (lf 1130531059214909452) (lf 15101305037) (lf 15101305037)) (node (lf 141304359002305) (lf 7305793435686459179020) (lf 141304359002305) (lf 141304359002305)))) (node (node (node (lf 1646725) (lf 3473717) (lf 6789140491931134230550) (lf 1646725)) (node (lf 8707709976289488437388) (lf 954868679756505152) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 98531217821732469624815622) (lf 13422362664) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1892455) (lf 1130538756467507222) (lf 1892455) (lf 1892455))) (node (node (lf 1220629) (lf 3228003) (lf 7674674287159932289060) (lf 1220629)) (node (lf 64325255864341) (lf 7822122132363240767512) (lf 64325255864341) (lf 64325255864341)) (node (lf 7449665551) (lf 139649654702126) (lf 7449665551) (lf 7449665551)) (node (lf 139654017663150) (lf 1130537658700693552) (lf 139654017663150) (lf 139654017663150))) (node (node (lf 3825410069) (lf 954870333587488792) (lf 9445831935316424818726) (lf 3825410069)) (node (lf 35737953542185) (lf 10469228572) (lf 35737953542185) (lf 35737953542185)) (node (lf 1108003719927611542) (lf 112163608428616) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 140753999134904) (lf 1130538761970434152) (lf 140753999134904) (lf 140753999134904))) (node (node (lf 88859811120685952419553314) (lf 139648916504606) (lf 8707755023276515573828) (lf 88859811120685952419553314)) (node (lf 1564735) (lf 918834384642424862) (lf 1564735) (lf 1564735)) (node (lf 1040479) (lf 792718756098211854) (lf 1040479) (lf 1040479)) (node (lf 3318163) (lf 7231862345302922264590) (lf 3318163) (lf 3318163)))))) (node (node (node (node (node (lf 155653) (lf 3178765) (lf 9002749776382260445198) (lf 155653)) (node (lf 127005875364007) (lf 107214061027368) (lf 8707800059272789360708) (lf 127005875364007)) (node (lf 4228309039) (lf 918839882200645662) (lf 4228309039) (lf 4228309039)) (node (lf 17114587351) (lf 1130511268139532302) (lf 17114587351) (lf 17114587351))) (node (node (lf 1006739467) (lf 3424567) (lf 9076536757075279380502) (lf 1006739467)) (node (lf 34637904994343) (lf 1008913531800387648) (lf 34637904994343) (lf 34637904994343)) (node (lf 8486466154191170060422) (lf 963886874261880872) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7449927751) (lf 792723704772952100) (lf 7449927751) (lf 7449927751))) (node (node (lf 46732801155093) (lf 3309929) (lf 9445561718239270469668) (lf 46732801155093)) (node (lf 93091568007182266614972436) (lf 83565568311320) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 12322920488879004368910) (lf 7822284277342989189172) (lf 12322920488879004368910) (lf 12322920488879004368910)) (node (lf 16443662515) (lf 1153059505128341552) (lf 16443662515) (lf 16443662515))) (node (node (lf 12416393365) (lf 1008889885857701912) (lf 8707691961886615994416) (lf 12416393365)) (node (lf 11511025036863824265240) (lf 918820090991149084) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 5839167513) (lf 117661166649416) (lf 5839167513) (lf 5839167513)) (node (lf 1024123) (lf 1099008061853302892) (lf 1024123) (lf 1024123)))) (node (node (node (lf 1335435) (lf 3391773) (lf 8560172033800502018062) (lf 1335435)) (node (lf 1400875) (lf 783720904101576748) (lf 8707908146763358076998) (lf 1400875)) (node (lf 8657575993) (lf 15033171998) (lf 8657575993) (lf 8657575993)) (node (lf 827459) (lf 1130485979774369812) (lf 827459) (lf 827459))) (node (node (lf 10537246859) (lf 3547567) (lf 7305739397988488773654) (lf 10537246859)) (node (lf 97318524477583) (lf 1008918479804039244) (lf 97318524477583) (lf 97318524477583)) (node (lf 128107132035271) (lf 100067101294636) (lf 128107132035271) (lf 128107132035271)) (node (lf 1908841) (lf 1071946881670430756) (lf 1908841) (lf 1908841))) (node (node (lf 99516071190661) (lf 3277175) (lf 8781587017975575740452) (lf 99516071190661)) (node (lf 9002857884217955877012) (lf 963853888912687128) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 16309182611) (lf 9298167918430513791028) (lf 16309182611) (lf 16309182611)) (node (lf 139104664576181) (lf 1153059505665212472) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 990895282651873420) (lf 864780749122306076) (lf 9002902917461288992816) (lf 990895282651873420)) (node (lf 1007677) (lf 7379562406379015110684) (lf 1007677) (lf 1007677)) (node (lf 1827037) (lf 123159664394326) (lf 1827037) (lf 1827037)) (node (lf 141304224653533) (lf 7674485122781442850828) (lf 141304224653533) (lf 141304224653533)))) (node (node (node (lf 10000375941) (lf 3195173) (lf 7674584206371291693076) (lf 10000375941)) (node (lf 59926403964941) (lf 864786796906020910) (lf 9076870070726705397868) (lf 59926403964941)) (node (lf 581699) (lf 918829986595848232) (lf 581699) (lf 581699)) (node (lf 1925315) (lf 1130531059751780372) (lf 1925315) (lf 1925315))) (node (node (lf 25840603750411) (lf 3457357) (lf 9445669796933746163734) (lf 25840603750411)) (node (lf 35737416605737) (lf 1144030862041055299) (lf 35737416605737) (lf 35737416605737)) (node (lf 59928820162629) (lf 116559775957036) (lf 59928820162629) (lf 59928820162629)) (node (lf 15772246187) (lf 936839992360697894) (lf 15772246187) (lf 15772246187))) (node (node (lf 47832447000599) (lf 3441023) (lf 7674638259462424887334) (lf 47832447000599)) (node (lf 93696104730989123407757334) (lf 100065759117336) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 134705007206597) (lf 117659958689846) (lf 134705007206597) (lf 134705007206597)) (node (lf 13798700558169410289718) (lf 1130517868967493702) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 1297089473536049176) (lf 13086556190) (lf 8707746009480191049784) (lf 1297089473536049176)) (node (lf 2056371) (lf 123155772080156) (lf 2056371) (lf 2056371)) (node (lf 6510321749) (lf 1130494775330652172) (lf 6510321749) (lf 6510321749)) (node (lf 9445881521099197104318) (lf 6789194529629104635916) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 1630343) (lf 3522861) (lf 7305793440084505690132) (lf 1630343)) (node (lf 97318390243469) (lf 864791194952532022) (lf 97318390243469) (lf 97318390243469)) (node (lf 117111747289221) (lf 918839882200645672) (lf 117111747289221) (lf 117111747289221)) (node (lf 15906709733) (lf 891797948437413910) (lf 15906709733) (lf 15906709733))) (node (node (lf 114361021612172) (lf 3293529) (lf 7231916400593078714404) (lf 114361021612172)) (node (lf 16308953267) (lf 17046683715) (lf 16308953267) (lf 16308953267)) (node (lf 8117504253868195217548) (lf 7527172397661583638574) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1067481769849749676) (lf 891809493645049904) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 963870386017198214) (lf 774708756306296856) (lf 8781541983078813581350) (lf 963870386017198214)) (node (lf 9076653869361651925142) (lf 117657945423896) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 47834326425623) (lf 9298113881832055013440) (lf 47834326425623) (lf 47834326425623)) (node (lf 16577896681) (lf 1098992668690514000) (lf 16577896681) (lf 16577896681))) (node (node (lf 88255274414891845003001860) (lf 116559171977246) (lf 8707908139066776682552) (lf 88255274414891845003001860)) (node (lf 12953559221) (lf 11543085086) (lf 12953559221) (lf 12953559221)) (node (lf 14832803997) (lf 1130537656284774412) (lf 14832803997) (lf 14832803997)) (node (lf 17249050817) (lf 8781587004781436207116) (lf 17249050817) (lf 17249050817))))) (node (node (node (node (lf 548871) (lf 3293453) (lf 7231916388498450808846) (lf 548871)) (node (lf 1035927981061849222) (lf 109962102112296) (lf 8707908145663846449220) (lf 1035927981061849222)) (node (lf 8523341871) (lf 12885426206) (lf 8523341871) (lf 8523341871)) (node (lf 794705) (lf 1130517865209397262) (lf 794705) (lf 794705))) (node (node (lf 9597722763) (lf 3277113) (lf 7305658333195195957270) (lf 9597722763)) (node (lf 61026184060943) (lf 1135012670153392192) (lf 61026184060943) (lf 61026184060943)) (node (lf 4899528773) (lf 15033172008) (lf 4899528773) (lf 4899528773)) (node (lf 6912794663) (lf 882795697320525860) (lf 6912794663) (lf 6912794663))) (node (node (lf 83418980840616371656237074) (lf 3244397) (lf 8707745998485074772004) (lf 83418980840616371656237074)) (node (lf 101716973740181) (lf 900803493189894168) (lf 101716973740181) (lf 101716973740181)) (node (lf 53331750395977) (lf 9298023803242437673012) (lf 53331750395977) (lf 53331750395977)) (node (lf 2007157) (lf 1130512370469748792) (lf 2007157) (lf 2007157))) (node (node (lf 1286299) (lf 13087473688) (lf 9445561724836340236336) (lf 1286299)) (node (lf 101717107974297) (lf 7084324429206577840156) (lf 101717107974297) (lf 101717107974297)) (node (lf 6510256201) (lf 9372081006510169096264) (lf 6510256201) (lf 6510256201)) (node (lf 2056435) (lf 1108015258960576620) (lf 2056435) (lf 2056435)))) (node (node (node (lf 7158066364012550996100) (lf 3522845) (lf 8560226076996030562318) (lf 7158066364012550996100)) (node (lf 90068884478223274941366282) (lf 864785690951942188) (lf 9445777909713082318918) (lf 90068884478223274941366282)) (node (lf 141300197744817) (lf 810742494416699432) (lf 141300197744817) (lf 141300197744817)) (node (lf 942187) (lf 1130494775867523092) (lf 942187) (lf 942187))) (node (node (lf 112710479093899) (lf 3260741) (lf 8781478923887937257494) (lf 112710479093899)) (node (lf 131404458746023) (lf 1144026466477916236) (lf 131404458746023) (lf 131404458746023)) (node (lf 14027399365) (lf 8265006130714777223212) (lf 14027399365) (lf 14027399365)) (node (lf 13282128667113555558440) (lf 1130538757407031332) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 117110136348821) (lf 3187075) (lf 8707908128071660404772) (lf 117110136348821)) (node (lf 65424767508531) (lf 7527046284777389129752) (lf 65424767508531) (lf 65424767508531)) (node (lf 7852433491) (lf 7379562420672666271798) (lf 7852433491) (lf 7852433491)) (node (lf 16443547861) (lf 1130517868833275972) (lf 16443547861) (lf 16443547861))) (node (node (lf 2080612377) (lf 918841536836894748) (lf 8707908134668730171440) (lf 2080612377)) (node (lf 94905178124558540946620442) (lf 8265006121918684200988) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1810587) (lf 138553498501216) (lf 1810587) (lf 1810587)) (node (lf 9445872513899808129212) (lf 6051207673089068548108) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 13221666949) (lf 3326245) (lf 6494001592850987663380) (lf 13221666949)) (node (lf 59926403915789) (lf 1008901984982138926) (lf 59926403915789) (lf 59926403915789)) (node (lf 1630403) (lf 864790088797028392) (lf 1630403) (lf 1630403)) (node (lf 8929278100447367282850) (lf 1130537656821645332) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 11745222791) (lf 3440975) (lf 9445804904922567524374) (lf 11745222791)) (node (lf 106114751783085) (lf 14362001475) (lf 106114751783085) (lf 106114751783085)) (node (lf 100344827939109294114947140) (lf 123156845821996) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 68726792233005) (lf 1062940781927301158) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 84023517546404981246148614) (lf 3211649) (lf 9445525690541763067942) (lf 84023517546404981246148614)) (node (lf 105015777091735) (lf 8265006119719660945432) (lf 105015777091735) (lf 105015777091735)) (node (lf 1098999269653364884) (lf 139650191573046) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 16577880247) (lf 1130533262130511942) (lf 16577880247) (lf 16577880247))) (node (node (lf 352291) (lf 95668450738206) (lf 7674737348549831868472) (lf 352291)) (node (lf 9224227824150015983770) (lf 95660598951966) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 6241820749) (lf 882790748511567884) (lf 6241820749) (lf 6241820749)) (node (lf 70927023841345) (lf 7231952416195958210572) (lf 70927023841345) (lf 70927023841345)))) (node (node (node (lf 11208417415) (lf 3506479) (lf 7674737328758622568468) (lf 11208417415)) (node (lf 103915460010125) (lf 12215148598) (lf 103915460010125) (lf 103915460010125)) (node (lf 8412634141899923931268) (lf 12885426216) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16443613413) (lf 1044920335768289302) (lf 16443613413) (lf 16443613413))) (node (node (lf 5570224147) (lf 3473755) (lf 8707655926492527198244) (lf 5570224147)) (node (lf 31339638579237) (lf 702645107438092312) (lf 31339638579237) (lf 31339638579237)) (node (lf 8707854109071898083468) (lf 8265060175009817395246) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1957999) (lf 1044931880975925296) (lf 1957999) (lf 1957999))) (node (node (lf 31337759301653) (lf 819738699561877528) (lf 8707800042780114944038) (lf 31337759301653)) (node (lf 1515577) (lf 85764591566876) (lf 1515577) (lf 1515577)) (node (lf 118211661586583) (lf 9371909865326282195008) (lf 118211661586583) (lf 118211661586583)) (node (lf 16577798329) (lf 1153059507275825232) (lf 16577798329) (lf 16577798329))) (node (node (lf 1026919682631049378) (lf 117653516083230) (lf 9003074058645175894072) (lf 1026919682631049378)) (node (lf 12685058221) (lf 11677319198) (lf 12685058221) (lf 12685058221)) (node (lf 1826911) (lf 1130485979371716622) (lf 1826911) (lf 1826911)) (node (lf 3162371) (lf 6124994650483552600078) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 1204357) (lf 3195157) (lf 9445525677347623534606) (lf 1204357)) (node (lf 57727112241189) (lf 116559171977256) (lf 9445795923012080205892) (lf 57727112241189)) (node (lf 17114341567) (lf 13422362654) (lf 17114341567) (lf 17114341567)) (node (lf 1153045214564942032) (lf 1062934733740933134) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 13624500363) (lf 3440955) (lf 7305703369191469744150) (lf 13624500363)) (node (lf 91276186993368266130636814) (lf 918844288233209928) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 7047028807) (lf 95669054717996) (lf 7047028807) (lf 7047028807)) (node (lf 15638257831) (lf 936838887815544859) (lf 15638257831) (lf 15638257831))) (node (node (lf 99516071190675) (lf 3482023) (lf 8560181053094384680996) (lf 99516071190675)) (node (lf 101716973625493) (lf 10200793112) (lf 101716973625493) (lf 101716973625493)) (node (lf 15101206733) (lf 109963242962996) (lf 15101206733) (lf 15101206733)) (node (lf 13724936101522781798484) (lf 1130531062167699512) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 1946329101) (lf 107212852936732) (lf 8707746005082144538672) (lf 1946329101)) (node (lf 12416639129) (lf 9297933718055750565916) (lf 12416639129) (lf 12416639129)) (node (lf 1549291054145634376) (lf 117661435084876) (lf 1549291054145634376) (lf 1549291054145634376)) (node (lf 70926889558109) (lf 1108016360619688046) (lf 70926889558109) (lf 70926889558109)))) (node (node (node (lf 4630618117) (lf 3473695) (lf 9076861011850404134926) (lf 4630618117)) (node (lf 11745452171) (lf 918841537910636588) (lf 8707908152260916215888) (lf 11745452171)) (node (lf 869299194305118384) (lf 918828887084204072) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1990885) (lf 882786895388696596) (lf 1990885) (lf 1990885))) (node (node (lf 11611119757) (lf 3211591) (lf 7674728322658879438870) (lf 11611119757)) (node (lf 8781442908838841073806) (lf 1008922875703066708) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1663051) (lf 109962706092076) (lf 1663051) (lf 1663051)) (node (lf 15638241481) (lf 792724804284579878) (lf 15638241481) (lf 15638241481))) (node (node (lf 7822230220957885309074) (lf 3416479) (lf 9003074047650059616292) (lf 7822230220957885309074)) (node (lf 30239992635415) (lf 7527055291976643887128) (lf 30239992635415) (lf 30239992635415)) (node (lf 6241820693) (lf 105565330604086) (lf 6241820693) (lf 6241820693)) (node (lf 139104664461493) (lf 1130533261996294212) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 6509813785) (lf 963877533110681628) (lf 9076861030542101807152) (lf 6509813785)) (node (lf 1548443) (lf 8265042150715703230492) (lf 1548443) (lf 1548443)) (node (lf 1826971) (lf 698136016963354636) (lf 1826971) (lf 1826971)) (node (lf 115457138711704186634616894) (lf 6789140486433576091660) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 2617368583) (lf 3309863) (lf 7231916391796985692180) (lf 2617368583)) (node (lf 90673421238059478307651596) (lf 864790088998453300) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 46734412161093) (lf 1008905279020367912) (lf 46734412161093) (lf 46734412161093)) (node (lf 7047258181) (lf 1130493676490096662) (lf 7047258181) (lf 7047258181))) (node (node (lf 14026924173) (lf 3244369) (lf 7231871364596804927524) (lf 14026924173)) (node (lf 105564995961004) (lf 15033172035) (lf 105564995961004) (lf 105564995961004)) (node (lf 100344827939107644646129676) (lf 139649520484396) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 139104127639725) (lf 1130537658029604902) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 100615582834823) (lf 734172511369134104) (lf 8781478932684030279718) (lf 100615582834823)) (node (lf 135802102669463) (lf 8265042148516679974936) (lf 135802102669463) (lf 135802102669463)) (node (lf 1761367) (lf 109964048269376) (lf 1761367) (lf 1761367)) (node (lf 16577781975) (lf 1107994370387132486) (lf 16577781975) (lf 16577781975))) (node (node (lf 1400995) (lf 105564055535646) (lf 9076689898154307928120) (lf 1400995)) (node (lf 4362575901) (lf 117653515862046) (lf 4362575901) (lf 4362575901)) (node (lf 6241755165) (lf 936833944040112140) (lf 6241755165) (lf 6241755165)) (node (lf 1729453183866765376) (lf 8707691942095406694412) (lf 1729453183866765376) (lf 1729453183866765376)))) (node (node (node (lf 1646727) (lf 3375413) (lf 9003074038853966594068) (lf 1646727)) (node (lf 8707655931444491223180) (lf 918839882200670272) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 5839069255) (lf 954873077803057192) (lf 5839069255) (lf 5839069255)) (node (lf 16443547813) (lf 1130534358420930582) (lf 16443547813) (lf 16443547813))) (node (node (lf 12013723795) (lf 3514795) (lf 9445525689442251440164) (lf 12013723795)) (node (lf 64324987412501) (lf 6715317487938654404632) (lf 64324987412501) (lf 64324987412501)) (node (lf 5436399631) (lf 123156980039726) (lf 5436399631) (lf 5436399631)) (node (lf 139654017663206) (lf 1071953478740197424) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 3825410071) (lf 900809545872900120) (lf 9076861025044543668262) (lf 3825410071)) (node (lf 35737953558569) (lf 900805692213149724) (lf 35737953558569) (lf 35737953558569)) (node (lf 1108007568553951430) (lf 7822338331533634011208) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 17248886969) (lf 1130534363923857512) (lf 17248886969) (lf 17248886969))) (node (node (lf 1368103) (lf 1335326) (lf 9445831945212029468728) (lf 1368103)) (node (lf 16980091053) (lf 12080021534) (lf 16980091053) (lf 16980091053)) (node (lf 778327) (lf 1130493675953225742) (lf 778327) (lf 778327)) (node (lf 3260675) (lf 6125057700878335901710) (lf 3260675) (lf 3260675))))) (node (node (node (node (lf 1204359) (lf 3211543) (lf 8781478919489890746382) (lf 1204359)) (node (lf 31339370061861) (lf 123158389325864) (lf 8781587036667273412678) (lf 31339370061861)) (node (lf 1144019871287656622) (lf 1135019264605519902) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 140752589668560) (lf 1107970730014720014) (lf 140752589668560) (lf 140752589668560))) (node (node (lf 42334217805837) (lf 3350935) (lf 9002803823975835500566) (lf 42334217805837)) (node (lf 91277957943850287122137102) (lf 13423370312) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 7047094345) (lf 7822230229749414133804) (lf 7047094345) (lf 7047094345)) (node (lf 16577781959) (lf 1044925283906158628) (lf 16577781959) (lf 16577781959))) (node (node (lf 117110136283283) (lf 3342709) (lf 9076689887159191650340) (lf 117110136283283)) (node (lf 6936804533563976614036) (lf 864774695634141208) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 5839167571) (lf 7896161325630509187124) (lf 5839167571) (lf 5839167571)) (node (lf 16980549875) (lf 1130534360702631992) (lf 16980549875) (lf 16980549875))) (node (node (lf 103914386137229) (lf 878296495806578716) (lf 7674737344151785357360) (lf 103914386137229)) (node (lf 12953526425) (lf 7896017197248293535772) (lf 12953526425) (lf 12953526425)) (node (lf 1549291054011318296) (lf 117661971955796) (lf 1549291054011318296) (lf 1549291054011318296)) (node (lf 114852675792889672658288700) (lf 1153059509691744372) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 1155205) (lf 3211553) (lf 6125057704176870785044) (lf 1155205)) (node (lf 1417261) (lf 1008900885470511148) (lf 9076861048134287851600) (lf 1417261)) (node (lf 1153027620231119024) (lf 11543085096) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 1990887) (lf 1130512368053829652) (lf 1990887) (lf 1990887))) (node (node (lf 112710479093893) (lf 3342663) (lf 8560181045397803286550) (lf 112710479093893)) (node (lf 1450033) (lf 14227767363) (lf 1450033) (lf 1450033)) (node (lf 15772246155) (lf 8265060173910305767468) (lf 15772246155) (lf 15772246155)) (node (lf 109412288176133265261412394) (lf 882796796832153638) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 1237015) (lf 3539325) (lf 9445804912619148918820) (lf 1237015)) (node (lf 93694038668630720082395158) (lf 98966247473176) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 64327135043605) (lf 8265060179407863906358) (lf 64327135043605) (lf 64327135043605)) (node (lf 2023543) (lf 1130537660042870852) (lf 2023543) (lf 2023543))) (node (node (lf 6510092317) (lf 10469531676) (lf 9445840948013237714992) (lf 6510092317)) (node (lf 1564827) (lf 112160655638556) (lf 1564827) (lf 1564827)) (node (lf 2056395) (lf 1130484879725854732) (lf 2056395) (lf 2056395)) (node (lf 141304358887615) (lf 8707601870102859120652) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 4765048839) (lf 3391789) (lf 7231952420594004721684) (lf 4765048839)) (node (lf 130304007577771) (lf 12080930868) (lf 130304007577771) (lf 130304007577771)) (node (lf 97926681115941660810297348) (lf 918834384642424872) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7315693605) (lf 1130500273559961622) (lf 7315693605) (lf 7315693605))) (node (node (lf 1450125) (lf 3178841) (lf 8707610890496253411364) (lf 1450125)) (node (lf 12282405043) (lf 16912769148) (lf 12282405043) (lf 12282405043)) (node (lf 130306155323533) (lf 7379562416274619760686) (lf 130306155323533) (lf 130306155323533)) (node (lf 130307497500845) (lf 828759098861748272) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 819738705199775878) (lf 83567380250648) (lf 8707745999584586399782) (lf 819738705199775878)) (node (lf 135802505322647) (lf 9298077831044803428376) (lf 135802505322647) (lf 135802505322647)) (node (lf 6376054807) (lf 9371864829330008408128) (lf 6376054807) (lf 6376054807)) (node (lf 140204310323415) (lf 1130531063778312272) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 29139809902597) (lf 109955995164702) (lf 8781587028970692018232) (lf 29139809902597)) (node (lf 8389107765) (lf 783720896249823262) (lf 8389107765) (lf 8389107765)) (node (lf 16980386013) (lf 1062934733606715404) (lf 16980386013) (lf 16980386013)) (node (lf 17249067233) (lf 8560172032700990390284) (lf 17249067233) (lf 17249067233)))) (node (node (node (lf 13490135173) (lf 3506485) (lf 7305649325995941199894) (lf 13490135173)) (node (lf 1433647) (lf 963875884313002048) (lf 1433647) (lf 1433647)) (node (lf 127008023060679) (lf 1135017065582231592) (lf 127008023060679) (lf 127008023060679)) (node (lf 7449944167) (lf 1153006726825377814) (lf 7449944167) (lf 7449944167))) (node (node (lf 29138736029715) (lf 3178857) (lf 8560118002699601379364) (lf 29138736029715)) (node (lf 64324987297813) (lf 7895909108658213191704) (lf 64324987297813) (lf 64324987297813)) (node (lf 12322920488879407054918) (lf 7084369478396991160372) (lf 12322920488879407054918) (lf 12322920488879407054918)) (node (lf 139654017630382) (lf 1107982275759226928) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 466969) (lf 963859940656201752) (lf 7231952435987167510576) (lf 466969)) (node (lf 35737953542169) (lf 774704900767809564) (lf 35737953542169) (lf 35737953542169)) (node (lf 1108007568553853078) (lf 7896161336625625464904) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 135256306679992) (lf 1153059508886437992) (lf 135256306679992) (lf 135256306679992))) (node (node (lf 88859811084653856798556166) (lf 139646432993310) (lf 8781541999571487998020) (lf 88859811084653856798556166)) (node (lf 4362592311) (lf 963870381587218462) (lf 4362592311) (lf 4362592311)) (node (lf 778271) (lf 1130500273023090702) (lf 778271) (lf 778271)) (node (lf 3350935) (lf 7305649321597894688782) (lf 3350935) (lf 3350935)))))) (node (node (node (node (node (lf 286725) (lf 3195149) (lf 9076536752677232869390) (lf 286725)) (node (lf 819750800901554310) (lf 100066497314856) (lf 8781587035567761784900) (lf 819750800901554310)) (node (lf 4228309023) (lf 954868679756480542) (lf 4228309023) (lf 4228309023)) (node (lf 1843297) (lf 891797947900542990) (lf 1843297) (lf 1843297))) (node (node (lf 2885787659) (lf 3473719) (lf 9445471638550141501462) (lf 2885787659)) (node (lf 26941189316623) (lf 12886237248) (lf 26941189316623) (lf 26941189316623)) (node (lf 1035945575395639430) (lf 14227767336) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7449927719) (lf 1130500274499485732) (lf 7449927719) (lf 7449927719))) (node (node (lf 29139004465157) (lf 3342697) (lf 7305793448880598712356) (lf 29139004465157)) (node (lf 93091568025196665124454420) (lf 774702701744472088) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 1712209) (lf 7896071253637961613364) (lf 1712209) (lf 1712209)) (node (lf 16577880275) (lf 882806692436803640) (lf 16577880275) (lf 16577880275))) (node (node (lf 101165338640532) (lf 1008913529116033048) (lf 8781478938181588418608) (lf 101165338640532)) (node (lf 11511056563710617518104) (lf 963856087935942684) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 6510272585) (lf 123158724870216) (lf 6510272585) (lf 6510272585)) (node (lf 1040507) (lf 1130537662727225452) (lf 1040507) (lf 1040507)))) (node (node (node (lf 1597579) (lf 3440925) (lf 8781532962685419290638) (lf 1597579)) (node (lf 3154485291) (lf 783720897659125804) (lf 8781695123058330501190) (lf 3154485291)) (node (lf 8657575985) (lf 16912449566) (lf 8657575985) (lf 8657575985)) (node (lf 827427) (lf 738675560972320788) (lf 827427) (lf 827427))) (node (node (lf 11610988683) (lf 3178821) (lf 7674674279463350894614) (lf 11610988683)) (node (lf 131403519221927) (lf 13691543628) (lf 131403519221927) (lf 131403519221927)) (node (lf 14027399367) (lf 7527136367765052981292) (lf 14027399367) (lf 14027399367)) (node (lf 1621353597059760200) (lf 1130534359360454692) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 117108257235077) (lf 3309943) (lf 9002947946860493013028) (lf 117108257235077)) (node (lf 9002857885867424645268) (lf 1008889885857480728) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 8929188018558074372242) (lf 9371954894725486215220) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16980549861) (lf 891820488761327684) (lf 16980549861) (lf 16980549861))) (node (node (lf 8117414155484147122316) (lf 878307490923020316) (lf 9076689893756261417008) (lf 8117414155484147122316)) (node (lf 516147) (lf 7527136358968959959068) (lf 516147) (lf 516147)) (node (lf 1810643) (lf 138552827412566) (lf 1810643) (lf 1810643)) (node (lf 9445872513900345131228) (lf 8559928838321111941132) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 11074117765) (lf 3227941) (lf 8560027921910960783380) (lf 11074117765)) (node (lf 26941055082509) (lf 900815593925050414) (lf 9445804952201567518828) (lf 26941055082509)) (node (lf 614467) (lf 963865983540641832) (lf 614467) (lf 614467)) (node (lf 1925283) (lf 1062934734143586324) (lf 1925283) (lf 1925283))) (node (node (lf 3154370575) (lf 3490125) (lf 8781695096670051434518) (lf 3154370575)) (node (lf 11215908654132681343016) (lf 1008923975214694486) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 44535388872717) (lf 9298113870836938735660) (lf 44535388872717) (lf 44535388872717)) (node (lf 9224444023324234301610) (lf 1130517866820010022) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 47832447049751) (lf 3473791) (lf 8560081975002093977638) (lf 47832447049751)) (node (lf 101717107957927) (lf 7379562404179991855128) (lf 101717107957927) (lf 101717107957927)) (node (lf 134704470204565) (lf 9371909859828724056118) (lf 134704470204565) (lf 134704470204565)) (node (lf 13798732086115580952630) (lf 1044943975603830854) (lf 13798732086115580952630) (lf 13798732086115580952630))) (node (node (lf 1297089473536032792) (lf 94568939094046) (lf 8781532985775163473976) (lf 1297089473536032792)) (node (lf 1400987) (lf 138548935098396) (lf 1400987) (lf 1400987)) (node (lf 6510321741) (lf 792718755963994124) (lf 6510321741) (lf 6510321741)) (node (lf 9408965512754617893054) (lf 7231916387398939181068) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 10134610055) (lf 3359023) (lf 7674728321559367811092) (lf 10134610055)) (node (lf 130304007577765) (lf 900819991971561526) (lf 130304007577765) (lf 130304007577765)) (node (lf 125907840311429) (lf 954868679756480552) (lf 125907840311429) (lf 125907840311429)) (node (lf 16443580645) (lf 1130512368188047382) (lf 16443580645) (lf 16443580645))) (node (node (lf 1204243) (lf 3342681) (lf 7305703376888051138596) (lf 1204243)) (node (lf 16308920467) (lf 17047249022) (lf 16308920467) (lf 16308920467)) (node (lf 8707800064226900869260) (lf 109962840309806) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1135037413930401964) (lf 1130512369932877872) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 963870385950048390) (lf 783715955561054232) (lf 9002902911963730853926) (lf 963870385950048390)) (node (lf 9076626847213796245654) (lf 123155503644696) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 65426781003799) (lf 9371900858127027437632) (lf 65426781003799) (lf 65426781003799)) (node (lf 16577896633) (lf 1130537660848177232) (lf 16577896633) (lf 16577896633))) (node (node (lf 88255274414894044026257412) (lf 116553870237726) (lf 8781695115361749106744) (lf 88255274414894044026257412)) (node (lf 12953559213) (lf 819750793317302302) (lf 12953559213) (lf 12953559213)) (node (lf 16980353229) (lf 1130538755796418572) (lf 16980353229) (lf 16980353229)) (node (lf 141304224555201) (lf 9076861010750892507148) (lf 141304224555201) (lf 141304224555201))))) (node (node (node (node (lf 155659) (lf 3162383) (lf 7305703364793423233038) (lf 155659)) (node (lf 8486322024707295297670) (lf 109964249595944) (lf 8781695121958818873412) (lf 8486322024707295297670)) (node (lf 8523341855) (lf 1144019866924613662) (lf 8523341855) (lf 8523341855)) (node (lf 1056865) (lf 1044920335231418382) (lf 1056865) (lf 1056865))) (node (node (lf 11476770955) (lf 3309881) (lf 8781397859094644441110) (lf 11476770955)) (node (lf 61026049810471) (lf 1144019869408149568) (lf 61026049810471) (lf 61026049810471)) (node (lf 57729259987013) (lf 16912449576) (lf 57729259987013) (lf 57729259987013)) (node (lf 16040927463) (lf 1130511269615927332) (lf 16040927463) (lf 16040927463))) (node (node (lf 83418980840614172431630340) (lf 3309933) (lf 8781532974780047196196) (lf 83418980840614172431630340)) (node (lf 134702322573477) (lf 918817891967811608) (lf 134702322573477) (lf 134702322573477)) (node (lf 1513262256791060552) (lf 9371810779537410097204) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 68727329415221) (lf 936849887965347896) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 1269907) (lf 1144003925751349272) (lf 7305793455477668479024) (lf 1269907)) (node (lf 12416639157) (lf 7527046286976412385308) (lf 12416639157) (lf 12416639157)) (node (lf 6510256153) (lf 8265096220299510841420) (lf 6510256153) (lf 6510256153)) (node (lf 2056427) (lf 1130538762238869612) (lf 2056427) (lf 2056427)))) (node (node (node (lf 1089541) (lf 3359007) (lf 8707800029585975410702) (lf 1089541)) (node (lf 11745468587) (lf 900814494413422636) (lf 9076861042636729712710) (lf 11745468587)) (node (lf 141300197728441) (lf 819749693805658152) (lf 141300197728441) (lf 141300197728441)) (node (lf 106994141370981130044981282) (lf 792718756500865044) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 10537246853) (lf 3293509) (lf 9076626829067826954262) (lf 10537246853)) (node (lf 131403384938639) (lf 1144026463994478659) (lf 131403384938639) (lf 131403384938639)) (node (lf 15638012101) (lf 105564659515436) (lf 15638012101) (lf 15638012101)) (node (lf 1621353597059530792) (lf 1153011673150554139) (lf 1621353597059530792) (lf 1621353597059530792))) (node (node (lf 117110136283269) (lf 3219847) (lf 8781695104366632828964) (lf 117110136283269)) (node (lf 31339772698647) (lf 8264916047727113371672) (lf 31339772698647) (lf 31339772698647)) (node (lf 64327135158341) (lf 7527136373262611120182) (lf 64327135158341) (lf 64327135158341)) (node (lf 16443547829) (lf 1044942876092203076) (lf 16443547829) (lf 16443547829))) (node (node (lf 4362330141) (lf 954852741669879836) (lf 8781695110963702595632) (lf 4362330141)) (node (lf 1564861) (lf 105563585773596) (lf 1564861) (lf 1564861)) (node (lf 1827027) (lf 139653010145376) (lf 1827027) (lf 1827027)) (node (lf 9335178535360133824700) (lf 6789077436038792790028) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 13221798021) (lf 3162407) (lf 6789149498030877360148) (lf 13221798021)) (node (lf 90671650296583557193433100) (lf 11678277678) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 1663171) (lf 900818886352863272) (lf 1663171) (lf 1663171)) (node (lf 1876069) (lf 1130538756333289492) (lf 1876069) (lf 1876069))) (node (node (lf 95667109314694) (lf 3457359) (lf 9445831926520331796502) (lf 95667109314694)) (node (lf 11879702701) (lf 1144031961552699459) (lf 11879702701) (lf 11879702701)) (node (lf 100344237589254090412032012) (lf 9298167914032467279916) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 13429788191944845590572) (lf 1130533259983028262) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 84023517546408279848181766) (lf 3244417) (lf 7305739406784581795878) (lf 84023517546408279848181766)) (node (lf 135802505339063) (lf 105563317338136) (lf 135802505339063) (lf 135802505339063)) (node (lf 1098995421161226388) (lf 7822320312737077985344) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 17114783975) (lf 1071965573368102982) (lf 17114783975) (lf 17114783975))) (node (node (lf 417827) (lf 98966985670686) (lf 8560181064089500958776) (lf 417827)) (node (lf 1548349) (lf 105557411561502) (lf 1548349) (lf 1548349)) (node (lf 8389369941) (lf 1130511268005314572) (lf 8389369941) (lf 8389369941)) (node (lf 70927023611969) (lf 7305739392490930634764) (lf 70927023611969) (lf 70927023611969)))) (node (node (node (lf 13355901063) (lf 3522863) (lf 8560181044298291658772) (lf 13355901063)) (node (lf 130303739076749) (lf 1135007172595253302) (lf 130303739076749) (lf 130303739076749)) (node (lf 8412670170696942895236) (lf 1135012667535654952) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15906676933) (lf 1130531059885998102) (lf 15906676933) (lf 15906676933))) (node (node (lf 10134659219) (lf 3490139) (lf 8781442902787499622436) (lf 10134659219)) (node (lf 64325255864371) (lf 6346382606463792283672) (lf 64325255864371) (lf 64325255864371)) (node (lf 5436432455) (lf 112161863598126) (lf 5436432455) (lf 5436432455)) (node (lf 8523735087) (lf 1130531061630828592) (lf 8523735087) (lf 8523735087))) (node (node (lf 1677910037) (lf 864780748853870616) (lf 8707908129171172032550) (lf 1677910037)) (node (lf 35737953558581) (lf 774704900767727644) (lf 35737953558581) (lf 35737953558581)) (node (lf 135804653068487) (lf 123158187999296) (lf 135804653068487) (lf 135804653068487)) (node (lf 17248985321) (lf 1062977065811017832) (lf 17248985321) (lf 17248985321))) (node (node (lf 1026915284114751620) (lf 117660831105054) (lf 9076861034940148318264) (lf 1026915284114751620)) (node (lf 12685058205) (lf 1144009971319816222) (lf 12685058205) (lf 12685058205)) (node (lf 794719) (lf 738668406630473742) (lf 794719) (lf 794719)) (node (lf 3187075) (lf 6493929531958414721038) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1335429) (lf 3277077) (lf 7231952417295469838350) (lf 1335429)) (node (lf 31339370061863) (lf 116561319460904) (lf 9076870048736472842308) (lf 31339370061863)) (node (lf 12819292335) (lf 954875276826345502) (lf 12819292335) (lf 12819292335)) (node (lf 123709958095056) (lf 1130533258372415502) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 7453250302387237781643) (lf 3473723) (lf 7674638250666331865110) (lf 7453250302387237781643)) (node (lf 91277957943850287122169894) (lf 963880284506996808) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 5436416069) (lf 9297942734051098345516) (lf 5436416069) (lf 5436416069)) (node (lf 16577847527) (lf 936838892849070116) (lf 16577847527) (lf 16577847527))) (node (node (lf 117108257235091) (lf 3195253) (lf 8707755005684329529380) (lf 117108257235091)) (node (lf 134702591025317) (lf 774702701744554008) (lf 134702591025317) (lf 134702591025317)) (node (lf 15101206729) (lf 7822338320538517733428) (lf 15101206729) (lf 15101206729)) (node (lf 13724936101522781667380) (lf 1062950677531951160) (lf 13724936101522781667380) (lf 13724936101522781667380))) (node (node (lf 4093878285) (lf 89620666974236) (lf 8781532981377116962864) (lf 4093878285)) (node (lf 106115288703129) (lf 95667980976156) (lf 106115288703129) (lf 106115288703129)) (node (lf 1549291054145634328) (lf 123158993305676) (lf 1549291054145634328) (lf 1549291054145634328)) (node (lf 70926889558077) (lf 1130538762373087342) (lf 70926889558077) (lf 70926889558077)))) (node (node (node (lf 2483200005) (lf 3490079) (lf 9445795893325266255886) (lf 2483200005)) (node (lf 15772016811) (lf 954857689941966892) (lf 8781695128555888640080) (lf 15772016811)) (node (lf 9445602264933595545776) (lf 954857684640038952) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1876163) (lf 882790749048438804) (lf 1876163) (lf 1876163))) (node (node (lf 13758603405) (lf 3227975) (lf 8560172038198548529174) (lf 13758603405)) (node (lf 8781505959783715651726) (lf 1008922877850550356) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 630859) (lf 9298059827641410191404) (lf 630859) (lf 630859)) (node (lf 128108541542600) (lf 1130500274633703462) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 7822230218758660702340) (lf 3441021) (lf 9076861023945032040484) (lf 7822230218758660702340)) (node (lf 65424633258007) (lf 95667712540696) (lf 65424633258007) (lf 65424633258007)) (node (lf 7852433477) (lf 9371810780636921724982) (lf 7852433477) (lf 7852433477)) (node (lf 139104664330421) (lf 1071964473856475204) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 6510092319) (lf 1008895937198424092) (lf 9445795912016963928112) (lf 6510092319)) (node (lf 2056381) (lf 109961632350236) (lf 2056381) (lf 2056381)) (node (lf 1728715) (lf 1130481581190922252) (lf 1728715) (lf 1728715)) (node (lf 115457138711704186097745982) (lf 7305649320498383061004) (lf 115457138711704186097745982) (lf 115457138711704186097745982)))) (node (node (node (lf 4764852231) (lf 3326247) (lf 7305703368091958116372) (lf 4764852231)) (node (lf 90673421238057828838834188) (lf 954862087988478004) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 97926681115943860034904130) (lf 12080021544) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 7047258149) (lf 747682760361295894) (lf 7047258149) (lf 7047258149))) (node (node (lf 1450127) (lf 3375445) (lf 7305658340891777351716) (lf 1450127)) (node (lf 1466419) (lf 15033983072) (lf 1466419) (lf 1466419)) (node (lf 100344827939109294114897932) (lf 98967723868206) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 130307900154029) (lf 1130538757541249062) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 118207768879239) (lf 702645109250031640) (lf 9445561719338782097446) (lf 118207768879239)) (node (lf 100617327796375) (lf 109961363914776) (lf 100617327796375) (lf 100617327796375)) (node (lf 5839151175) (lf 7822338327135587500096) (lf 5839151175) (lf 5839151175)) (node (lf 16577781943) (lf 1130538759688732742) (lf 16577781943) (lf 16577781943))) (node (node (lf 1466531) (lf 105557613084702) (lf 9445624779629170049080) (lf 1466531)) (node (lf 8389140541) (lf 123151745089566) (lf 8389140541) (lf 8389140541)) (node (lf 8389369885) (lf 1130517865075179532) (lf 8389369885) (lf 8389369885)) (node (lf 17249067261) (lf 9002839847275296391180) (lf 17249067261) (lf 17249067261)))) (node (node (node (lf 13490135175) (lf 3391797) (lf 9076861015148939018260) (lf 13490135175)) (node (lf 8707709976289488486540) (lf 918841539252813888) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 56630687899719) (lf 963880277192015912) (lf 56630687899719) (lf 56630687899719)) (node (lf 15369543845) (lf 1130537656955863062) (lf 15369543845) (lf 15369543845))) (node (node (lf 14161207443) (lf 3162467) (lf 7231952429390097743908) (lf 14161207443)) (node (lf 31339638464533) (lf 7084252369413516525592) (lf 31339638464533) (lf 31339638464533)) (node (lf 7449747471) (lf 9371954891426951331886) (lf 7449747471) (lf 7449747471)) (node (lf 1144045712696983726) (lf 1130534360165761072) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 3825410069) (lf 918841536568459288) (lf 9445795906519405789222) (lf 3825410069)) (node (lf 35737953558553) (lf 963856087935860764) (lf 35737953558553) (lf 35737953558553)) (node (lf 999917328870719638) (lf 7896125307828606435400) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 140753999134952) (lf 1099005862830047336) (lf 140753999134952) (lf 140753999134952))) (node (node (lf 30239724216359) (lf 548894) (lf 7674737355146901635140) (lf 30239724216359)) (node (lf 16980091037) (lf 1135006070465789982) (lf 16980091037) (lf 16980091037)) (node (lf 8523604055) (lf 747682759824424974) (lf 8523604055) (lf 8523604055)) (node (lf 3285391) (lf 6493992582353198022670) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 1335431) (lf 3277079) (lf 9076626824669780443150) (lf 1335431)) (node (lf 57727649128485) (lf 327715) (lf 9002947965552190685254) (lf 57727649128485)) (node (lf 1581121) (lf 963886874261880862) (lf 1581121) (lf 1581121)) (node (lf 140752589652176) (lf 1130538755930636302) (lf 140752589652176) (lf 140752589652176))) (node (node (lf 9887652997285959254020) (lf 3375425) (lf 9076590800270807924758) (lf 9887652997285959254020)) (node (lf 97318524510375) (lf 1144024264971190339) (lf 97318524510375) (lf 97318524510375)) (node (lf 114912455614661) (lf 98967589650476) (lf 114912455614661) (lf 114912455614661)) (node (lf 16577781927) (lf 1130531060825522212) (lf 16577781927) (lf 16577781927))) (node (node (lf 86321931657349) (lf 3162487) (lf 9445624768634053771300) (lf 86321931657349)) (node (lf 9002857885867424759972) (lf 900803493189976088) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14430150867) (lf 116560312827956) (lf 14430150867) (lf 14430150867)) (node (lf 16443662549) (lf 1130537659237564472) (lf 16443662549) (lf 16443662549))) (node (node (lf 846763051944411276) (lf 783715955829489692) (lf 8560181059691454447664) (lf 846763051944411276)) (node (lf 864792845495992472) (lf 8264952078723155656732) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 761931) (lf 123159530176596) (lf 761931) (lf 761931)) (node (lf 114852675792889672121417788) (lf 1153059509825962102) (lf 114852675792889672121417788) (lf 114852675792889672121417788)))) (node (node (node (lf 1220741) (lf 3244321) (lf 6493992585651732906004) (lf 1220741)) (node (lf 26941055131685) (lf 11544059948) (lf 9445795929609149972560) (lf 26941055131685)) (node (lf 1153027620096901296) (lf 1144008871808172072) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 1892547) (lf 936833944576983060) (lf 1892547) (lf 1892547))) (node (node (lf 112711552966797) (lf 3375437) (lf 9445624760937472376854) (lf 112711552966797)) (node (lf 26941189365801) (lf 14228676692) (lf 26941189365801) (lf 26941189365801)) (node (lf 1053954476615417994) (lf 112161729380396) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 16040960235) (lf 1130511269750145062) (lf 16040960235) (lf 16040960235))) (node (node (lf 17044108140563) (lf 3359103) (lf 9445831934216913190948) (lf 17044108140563)) (node (lf 93696104730989123407855654) (lf 7379517368183718068248) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 102762974726246480931749908) (lf 112162400469046) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 69826975031351) (lf 1130538759554515012) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 6510092313) (lf 13087506460) (lf 7305793459875714990136) (lf 6510092313)) (node (lf 2056383) (lf 7896161312436369653788) (lf 2056383) (lf 2056383)) (node (lf 1663131) (lf 738675560435449868) (lf 1663131) (lf 1663131)) (node (lf 9445881521099734106334) (lf 8781388846397831544844) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 1171591) (lf 3440941) (lf 7674674278363839266836) (lf 1171591)) (node (lf 130303739125925) (lf 12080144436) (lf 130303739125925) (lf 130303739125925)) (node (lf 117111747322053) (lf 963870381587218472) (lf 117111747322053) (lf 117111747322053)) (node (lf 7852564549) (lf 1130504671606538262) (lf 7852564549) (lf 7852564549))) (node (node (lf 1712269) (lf 3211609) (lf 8781397866791225835556) (lf 1712269)) (node (lf 12148170899) (lf 16912449603) (lf 12148170899) (lf 12148170899)) (node (lf 130306960629957) (lf 7527136368864564609070) (lf 130306960629957) (lf 130306960629957)) (node (lf 139104127393965) (lf 1130504673351368752) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 963853893275631750) (lf 107212584501272) (lf 8781532975879558823974) (lf 963853893275631750)) (node (lf 135801968320663) (lf 7896161310237346398232) (lf 135801968320663) (lf 135801968320663)) (node (lf 7986667591) (lf 7896161332227578953792) (lf 7986667591) (lf 7986667591)) (node (lf 140204310192311) (lf 1062963871671484496) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 88253503491431971867082756) (lf 112161125400606) (lf 9002947957855609290808) (lf 88253503491431971867082756)) (node (lf 4094009373) (lf 864785690750451742) (lf 4094009373) (lf 4094009373)) (node (lf 15101304989) (lf 1130533258238197772) (lf 15101304989) (lf 15101304989)) (node (lf 17249067201) (lf 8781532961585907662860) (lf 17249067201) (lf 17249067201)))) (node (node (node (lf 1646745) (lf 3522869) (lf 7674584207470803320854) (lf 1646745)) (node (lf 26941189349415) (lf 963875879145463872) (lf 26941189349415) (lf 26941189349415)) (node (lf 1035945575462789314) (lf 1144024264971190312) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 7986815079) (lf 1153059503383511062) (lf 7986815079) (lf 7986815079))) (node (node (lf 29139004465171) (lf 3211625) (lf 8707691955289546227748) (lf 29139004465171)) (node (lf 93089501971846011145191444) (lf 8264843990133075312664) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 12322848423588385046542) (lf 7896026217641687826484) (lf 12322848423588385046542) (lf 12322848423588385046542)) (node (lf 1144045712696983726) (lf 1130538758212337712) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 10268893333) (lf 963853888912908312) (lf 7305739412282139934768) (lf 10268893333)) (node (lf 31339638497305) (lf 783712100156768284) (lf 31339638497305) (lf 31339638497305)) (node (lf 9076798001593970114710) (lf 8265096218100487585864) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 140753999036600) (lf 1071986461069115419) (lf 140753999036600) (lf 140753999036600))) (node (node (lf 88859811120682653817520134) (lf 94568939094056) (lf 9002902928456405270596) (lf 88859811120682653817520134)) (node (lf 4362592303) (lf 12214255646) (lf 4362592303) (lf 4362592303)) (node (lf 8523603999) (lf 828747553117241358) (lf 8523603999) (lf 8523603999)) (node (lf 3482023) (lf 7674584203072756809742) (lf 3482023) (lf 3482023)))))) (node (node (node (node (node (lf 90119) (lf 3244301) (lf 9445471634152094990350) (lf 90119)) (node (lf 1035927981531652258) (lf 105564055535656) (lf 9002947964452679057476) (lf 1035927981531652258)) (node (lf 8523341879) (lf 963875879145439262) (lf 8523341879) (lf 8523341879)) (node (lf 794719) (lf 1130512367651176462) (lf 794719) (lf 794719))) (node (node (lf 2885804043) (lf 3178809) (lf 6494001593950499291158) (lf 2885804043)) (node (lf 61026184060967) (lf 12885450816) (lf 61026184060967) (lf 61026184060967)) (node (lf 1646665) (lf 1135023662652096552) (lf 1646665) (lf 1646665)) (node (lf 7986798663) (lf 828752501791981604) (lf 7986798663) (lf 7986798663))) (node (node (lf 46732801187861) (lf 3506539) (lf 7674728330355460833316) (lf 46732801187861)) (node (lf 93091568025198314593222676) (lf 783709901133430808) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 5436448841) (lf 8265006135112823734324) (lf 5436448841) (lf 5436448841)) (node (lf 16577880243) (lf 1130511270958104632) (lf 16577880243) (lf 16577880243))) (node (node (lf 237595) (lf 10939990040) (lf 9002839867066505691184) (lf 237595)) (node (lf 11511056563710483300376) (lf 1008892084880736284) (lf 11511056563710483300376) (lf 11511056563710483300376)) (node (lf 6510272537) (lf 138551887888456) (lf 6510272537) (lf 6510272537)) (node (lf 2072827) (lf 1108015258624950299) (lf 2072827) (lf 2072827)))) (node (node (node (lf 1335443) (lf 3473693) (lf 7674737325460087685134) (lf 1335443)) (node (lf 3020251147) (lf 878297596391964716) (lf 9003056051943247773766) (lf 3020251147)) (node (lf 96718788228421268288241712) (lf 17046683678) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 876647) (lf 1130493676355878932) (lf 876647) (lf 876647))) (node (node (lf 13758472331) (lf 3195205) (lf 8560117995003019984918) (lf 13758472331)) (node (lf 131403519221903) (lf 13690830915) (lf 131403519221903) (lf 131403519221903)) (node (lf 15638012103) (lf 7822284272944942678060) (lf 15638012103) (lf 15638012103)) (node (lf 1621353597059760168) (lf 1130537657895387172) (lf 1621353597059760168) (lf 1621353597059760168))) (node (node (lf 117110136316053) (lf 3342711) (lf 9076734923155465437220) (lf 117110136316053)) (node (lf 1499191) (lf 10200875032) (lf 1499191) (lf 1499191)) (node (lf 1744981) (lf 138550545711156) (lf 1744981) (lf 1744981)) (node (lf 16980549845) (lf 1130512371275055172) (lf 16980549845) (lf 16980549845))) (node (node (lf 2080563215) (lf 900809546141335580) (lf 9445624775231123537968) (lf 2080563215)) (node (lf 516139) (lf 7822284264148849655836) (lf 516139) (lf 516139)) (node (lf 1810635) (lf 139652339056726) (lf 1810635) (lf 1810635)) (node (lf 9445872513900345131196) (lf 9445372553860781031436) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 13221601413) (lf 3260709) (lf 8707601874500905631764) (lf 13221601413)) (node (lf 59926672416805) (lf 918829992434565166) (lf 9076897092324469669996) (lf 59926672416805)) (node (lf 680003) (lf 11677319208) (lf 680003) (lf 680003)) (node (lf 1990851) (lf 1130533258775068692) (lf 1990851) (lf 1990851))) (node (node (lf 9961448981879698046982) (lf 3539277) (lf 9076843001849941131286) (lf 9961448981879698046982)) (node (lf 1369121227842879528) (lf 1008923977362178134) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 59928820162573) (lf 8265105209906579554348) (lf 59928820162573) (lf 59928820162573)) (node (lf 1941613) (lf 1044926383417786406) (lf 1941613) (lf 1941613))) (node (node (lf 84022336846697872777953286) (lf 3506559) (lf 9002803832771928522790) (lf 84022336846697872777953286)) (node (lf 135802102669491) (lf 7822284261949826400280) (lf 135802102669491) (lf 135802102669491)) (node (lf 1098999269653364932) (lf 123157516910646) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 17114783987) (lf 1130531063107223622) (lf 17114783987) (lf 17114783987))) (node (node (lf 303139) (lf 94562496643102) (lf 9002893914660080746552) (lf 303139)) (node (lf 2056363) (lf 139648446742556) (lf 2056363) (lf 2056363)) (node (lf 8389402717) (lf 1130500272888872972) (lf 8389402717) (lf 8389402717)) (node (lf 2105473) (lf 7305703363693911605260) (lf 2105473) (lf 2105473)))) (node (node (node (lf 11208351879) (lf 3408175) (lf 8560172037099036901396) (lf 11208351879)) (node (lf 130304812916909) (lf 918834390481076278) (lf 130304812916909) (lf 130304812916909)) (node (lf 8412670172896167502018) (lf 963875879145439272) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15638241477) (lf 936833944711200790) (lf 15638241477) (lf 15638241477))) (node (node (lf 1543675923) (lf 3359067) (lf 7674638258362913259556) (lf 1543675923)) (node (lf 8929043885775664726162) (lf 1144052854756982908) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 8707854109071898132620) (lf 7822338317239982850094) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 9298226494919463764140) (lf 936845489918836784) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 1253401) (lf 810737553325326360) (lf 9076689888258703278118) (lf 1253401)) (node (lf 9076653869361651826838) (lf 138548666662936) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 65426780905495) (lf 117660629778496) (lf 65426780905495) (lf 65426780905495)) (node (lf 17249001705) (lf 1130538760359821392) (lf 17249001705) (lf 17249001705))) (node (node (lf 125906229502117) (lf 116561319460894) (lf 9076843020541638803512) (lf 125906229502117)) (node (lf 12953559197) (lf 864786790262095902) (lf 12953559197) (lf 12953559197)) (node (lf 14832738461) (lf 1153059502712422412) (lf 14832738461) (lf 14832738461)) (node (lf 17248821441) (lf 6051198666989325418510) (lf 17248821441) (lf 17248821441))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3244303) (lf 8707655914397899292686) (lf 77978150488493595035746308)) (node (lf 26940786663461) (lf 112161125400616) (lf 9445777908613570691140) (lf 26940786663461)) (node (lf 12953575607) (lf 963880277192015902) (lf 12953575607) (lf 12953575607)) (node (lf 141302345490641) (lf 1130531059349127182) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 11476787339) (lf 3359035) (lf 9445480645749396258838) (lf 11476787339)) (node (lf 61026049810447) (lf 1144019866924638272) (lf 61026049810447) (lf 61026049810447)) (node (lf 5436416071) (lf 17046683688) (lf 5436416071) (lf 5436416071)) (node (lf 16577798375) (lf 891802896575283236) (lf 16577798375) (lf 16577798375))) (node (node (lf 83418980840616371656237060) (lf 3342701) (lf 9445615761434799013924) (lf 83418980840616371656237060)) (node (lf 103916265447589) (lf 963853888912605208) (lf 103916265447589) (lf 103916265447589)) (node (lf 123709085556937) (lf 7822320306140008218676) (lf 123709085556937) (lf 123709085556937)) (node (lf 68727329300533) (lf 1130517868027969592) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 1269899) (lf 1143997876692082712) (lf 7674728336952530599984) (lf 1269899)) (node (lf 106115288719513) (lf 8264916049926136627228) (lf 106115288719513) (lf 106115288719513)) (node (lf 5704851481) (lf 116561923440716) (lf 5704851481) (lf 5704851481)) (node (lf 2072701) (lf 1153059509154873452) (lf 2072701) (lf 2072701)))) (node (node (node (lf 1409392645) (lf 3408159) (lf 8781695092272004923406) (lf 1409392645)) (node (lf 11611234443) (lf 900814488306475052) (lf 9445795924111591833670) (lf 11611234443)) (node (lf 141300197728433) (lf 864785690750451752) (lf 141300197728433) (lf 141300197728433)) (node (lf 1892581) (lf 1130500273425743892) (lf 1892581) (lf 1892581))) (node (node (lf 11610988677) (lf 3342661) (lf 9445561710542689075222) (lf 11610988677)) (node (lf 7010555477762724118670) (lf 963886879429279828) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 15638077641) (lf 7527172396562072010796) (lf 15638077641) (lf 15638077641)) (node (lf 1621353596925313064) (lf 1153059504323035172) (lf 1621353596925313064) (lf 1621353596925313064))) (node (node (lf 6641530511650192507012) (lf 3375485) (lf 9445777891021384646692) (lf 6641530511650192507012)) (node (lf 65424767508519) (lf 94568200896536) (lf 65424767508519) (lf 65424767508519)) (node (lf 46734814781461) (lf 7822284278442500816950) (lf 46734814781461) (lf 46734814781461)) (node (lf 16443416757) (lf 1130531062973005892) (lf 16443416757) (lf 16443416757))) (node (node (lf 6509813789) (lf 954870333855924252) (lf 9003056039848619868208) (lf 6509813789)) (node (lf 1548467) (lf 9298023790048298139676) (lf 1548467) (lf 1548467)) (node (lf 1827019) (lf 139654889193596) (lf 1827019) (lf 1827019)) (node (lf 2089087) (lf 6125057699778824273932) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1105927) (lf 3211559) (lf 8560036929110215540756) (lf 1105927)) (node (lf 90673421238059478307651620) (lf 1144009973803499566) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1728707) (lf 918833285130780712) (lf 1728707) (lf 1728707)) (node (lf 7315726437) (lf 1153059503249293332) (lf 7315726437) (lf 7315726437))) (node (node (lf 1171597) (lf 3490127) (lf 6494001601647080685604) (lf 1171597)) (node (lf 12953460911) (lf 15033172003) (lf 12953460911) (lf 12953460911)) (node (lf 100344827885064449117683724) (lf 9371954890327439704108) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 13429720636300764741676) (lf 1071947981182058534) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 100615582834835) (lf 107212852977692) (lf 8560118003799113007142) (lf 100615582834835)) (node (lf 101717107859607) (lf 7822320290746845429784) (lf 101717107859607) (lf 101717107859607)) (node (lf 9003002017000365523092) (lf 7896107289032050409536) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 17114783959) (lf 1130534361642156102) (lf 17114783959) (lf 17114783959))) (node (node (lf 1351843) (lf 98960543219742) (lf 8707755016679445807160) (lf 1351843)) (node (lf 4362575925) (lf 109955994943518) (lf 4362575925) (lf 4362575925)) (node (lf 6241820701) (lf 891797947766325260) (lf 6241820701) (lf 6241820701)) (node (lf 70926889394241) (lf 7674674273965792755724) (lf 70926889394241) (lf 70926889394241)))) (node (node (node (lf 13356032135) (lf 3178801) (lf 8560226080294565445652) (lf 13356032135)) (node (lf 6936768500368374268044) (lf 1144014371850010678) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 8412670172895966150788) (lf 1144019866924613672) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15906676901) (lf 1062934734277804054) (lf 15906676901) (lf 15906676901))) (node (node (lf 12013707411) (lf 3539291) (lf 9002803831672416895012) (lf 12013707411)) (node (lf 29140480991253) (lf 6420169582758764707864) (lf 29140480991253) (lf 29140480991253)) (node (lf 6376005703) (lf 116559910174766) (lf 6376005703) (lf 6376005703)) (node (lf 140203773485231) (lf 1062946279485440048) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 3825410071) (lf 864774695835664408) (lf 9445777892120896274470) (lf 3825410071)) (node (lf 31339772813353) (lf 783712100156686364) (lf 31339772813353) (lf 31339772813353)) (node (lf 122609976533143) (lf 138551351017536) (lf 122609976533143) (lf 122609976533143)) (node (lf 17248985273) (lf 1130533264412213352) (lf 17248985273) (lf 17248985273))) (node (node (lf 1026919682161262724) (lf 123156241842206) (lf 9445795916415010439224) (lf 1026919682161262724)) (node (lf 16980091061) (lf 918833285130780702) (lf 16980091061) (lf 16980091061)) (node (lf 8523620447) (lf 738675560569667598) (lf 8523620447) (lf 8523620447)) (node (lf 3195139) (lf 6789077437138304417806) (lf 3195139) (lf 3195139))))) (node (node (node (node (lf 1597573) (lf 3326229) (lf 7674674275065304383502) (lf 1597573)) (node (lf 57727649128487) (lf 117660831105064) (lf 8560226107782356140102) (lf 57727649128487)) (node (lf 17114325175) (lf 1008918473160097822) (lf 17114325175) (lf 17114325175)) (node (lf 140752589668572) (lf 1071941932995690510) (lf 140752589668572) (lf 140752589668572))) (node (node (lf 1155085) (lf 3506491) (lf 8707655918795945803798) (lf 1155085)) (node (lf 91277957880799342247591950) (lf 13422362659) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 57729796874309) (lf 7084360466799689891884) (lf 57729796874309) (lf 57729796874309)) (node (lf 16040911047) (lf 936838890701586468) (lf 16040911047) (lf 16040911047))) (node (node (lf 99516339626131) (lf 3277173) (lf 8781541981979301953572) (lf 99516339626131)) (node (lf 134702591025301) (lf 783709901133512728) (lf 134702591025301) (lf 134702591025301)) (node (lf 123159329734856) (lf 8265060178308352278580) (lf 123159329734856) (lf 123159329734856)) (node (lf 13724904574675183108148) (lf 1130533261190987832) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 6241361933) (lf 107212853018652) (lf 9002893910262034235440) (lf 6241361933)) (node (lf 12953526453) (lf 7379508363183486566428) (lf 12953526453) (lf 12953526453)) (node (lf 1549285556453179416) (lf 138552156323916) (lf 1549285556453179416) (lf 1549285556453179416)) (node (lf 114852675792889672658419804) (lf 1153059509289091182) (lf 114852675792889672658419804) (lf 114852675792889672658419804)))) (node (node (node (lf 4630683653) (lf 3522847) (lf 9445804900524521013262) (lf 4630683653)) (node (lf 15771984011) (lf 954857684640227372) (lf 8781713142954398154832) (lf 15771984011)) (node (lf 1153027620231151800) (lf 963864884028997672) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1876131) (lf 1130511268542185492) (lf 1876131) (lf 1876131))) (node (node (lf 13758734477) (lf 3260743) (lf 9445615753738217619478) (lf 13758734477)) (node (lf 8781505959783715618958) (lf 14227767331) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 15772262603) (lf 9371846803936382615596) (lf 15772262603) (lf 15772262603)) (node (lf 7449976939) (lf 828753601303609382) (lf 7449976939) (lf 7449976939))) (node (node (lf 7822230220957683957892) (lf 3473789) (lf 9445795905419894161444) (lf 7822230220957683957892)) (node (lf 34638307581975) (lf 6715425574329711493144) (lf 34638307581975) (lf 34638307581975)) (node (lf 5704818709) (lf 7896107283534492270646) (lf 5704818709) (lf 5704818709)) (node (lf 134705544077493) (lf 1130534361507938372) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 4362313753) (lf 1008913529384468508) (lf 9445804919216218685488) (lf 4362313753)) (node (lf 1564851) (lf 9371846795140289593372) (lf 1564851) (lf 1564851)) (node (lf 2056403) (lf 698139315498287116) (lf 2056403) (lf 2056403)) (node (lf 115457101795695841518534718) (lf 7674584201973245181964) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 2617434119) (lf 3244331) (lf 8560081965106489327636) (lf 2617434119)) (node (lf 90673421238059478307602444) (lf 963877534721294388) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 97926090784102505085681668) (lf 864791188308672552) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7852630117) (lf 1130494776001740822) (lf 7852630117) (lf 7852630117))) (node (node (lf 1712271) (lf 3424597) (lf 7674593222366639472676) (lf 1712271)) (node (lf 3691421747) (lf 1135030262339436640) (lf 3691421747) (lf 3691421747)) (node (lf 130306155323589) (lf 7896026214343152943150) (lf 130306155323589) (lf 130306155323589)) (node (lf 139104127590605) (lf 1153012772662198299) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 118209782161559) (lf 878287699444989976) (lf 7305793449980110340134) (lf 118209782161559)) (node (lf 135801968418983) (lf 8265060162915189489688) (lf 135801968418983) (lf 135801968418983)) (node (lf 7986667603) (lf 7896125303430559924288) (lf 7986667603) (lf 7986667603)) (node (lf 16577650871) (lf 1153059506604736582) (lf 16577650871) (lf 16577650871))) (node (node (lf 1351717) (lf 107215269134366) (lf 8560226100085774745656) (lf 1351717)) (node (lf 4094074925) (lf 327710) (lf 4094074925) (lf 4094074925)) (node (lf 15101305045) (lf 1044920335097200652) (lf 15101305045) (lf 15101305045)) (node (lf 141304359002337) (lf 9445561705045130936332) (lf 141304359002337) (lf 141304359002337)))) (node (node (node (lf 1253509) (lf 3424565) (lf 6493992586751244533782) (lf 1253509)) (node (lf 8707709974640019669132) (lf 954868685058244672) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 5839052807) (lf 1008916274136809512) (lf 5839052807) (lf 5839052807)) (node (lf 9003074085041038983332) (lf 1107970730551590934) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 7748434236364146507923) (lf 3195235) (lf 7305739405685070168100) (lf 7748434236364146507923)) (node (lf 64325255864357) (lf 7379400274593406222360) (lf 64325255864357) (lf 64325255864357)) (node (lf 7449698319) (lf 138550143057966) (lf 7449698319) (lf 7449698319)) (node (lf 131407344877742) (lf 1098975076504469552) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 204821) (lf 954852741401444376) (lf 9445804913718660546598) (lf 204821)) (node (lf 31339772715033) (lf 1008892084880654364) (lf 31339772715033) (lf 31339772715033)) (node (lf 1108007568553951382) (lf 8265060189303468556360) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 1153056760913526968) (lf 1130537662458789992) (lf 1153056760913526968) (lf 1153056760913526968))) (node (node (lf 30239321546759) (lf 1597470) (lf 8560181070686570725444) (lf 30239321546759)) (node (lf 9298023808193998979228) (lf 864791188308672542) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 6376054815) (lf 1130494775464869902) (lf 6376054815) (lf 6376054815)) (node (lf 3293443) (lf 6789140487533087719438) (lf 3293443) (lf 3293443))))) (node (node (node (node (lf 1597575) (lf 3326231) (lf 9445561706144642564110) (lf 1597575)) (node (lf 57728185999397) (lf 1335336) (lf 9076734941847163109446) (lf 57728185999397)) (node (lf 4362543153) (lf 14227767326) (lf 4362543153) (lf 4362543153)) (node (lf 843877) (lf 1153059502846640142) (lf 843877) (lf 843877))) (node (node (lf 9887797112474035109892) (lf 3408193) (lf 9445525681745670045718) (lf 9887797112474035109892)) (node (lf 131403519221931) (lf 954875284275494988) (lf 131403519221931) (lf 131403519221931)) (node (lf 128106595147973) (lf 9297969755648862617644) (lf 128106595147973) (lf 128106595147973)) (node (lf 15503777959) (lf 1062939682415673380) (lf 15503777959) (lf 15503777959))) (node (node (lf 99516339658901) (lf 3211639) (lf 8560226089090658467876) (lf 99516339658901)) (node (lf 9002857885867424759956) (lf 918817891967893528) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14295916691) (lf 117659824472116) (lf 14295916691) (lf 14295916691)) (node (lf 16443662517) (lf 1130538758749208632) (lf 16443662517) (lf 16443662517))) (node (node (lf 990878240020267148) (lf 810737553593761820) (lf 8707755012281399296048) (lf 990878240020267148)) (node (lf 499755) (lf 98966515908636) (lf 499755) (lf 499755)) (node (lf 614427) (lf 138552693194836) (lf 614427) (lf 614427)) (node (lf 114852565098911132447113276) (lf 6051171644292049518604) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 1351813) (lf 3277089) (lf 6789140490831622602772) (lf 1351813)) (node (lf 24741897609229) (lf 11543273516) (lf 9076861061328427384936) (lf 24741897609229)) (node (lf 1597507) (lf 819750793317302312) (lf 1597507) (lf 1597507)) (node (lf 1892515) (lf 1130517865612050452) (lf 1892515) (lf 1892515))) (node (node (lf 7527046286980775231620) (lf 3391821) (lf 8560226081394077073430) (lf 7527046286980775231620)) (node (lf 35737416622125) (lf 1135023667417153620) (lf 35737416622125) (lf 35737416622125)) (node (lf 1679437) (lf 9371864818334892130348) (lf 1679437) (lf 1679437)) (node (lf 15906726059) (lf 891803996086911014) (lf 15906726059) (lf 15906726059))) (node (node (lf 30238650343447) (lf 3383707) (lf 6789194543922755797030) (lf 30238650343447)) (node (lf 93696104730989123407855638) (lf 7527091320773662916632) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 134704470319301) (lf 116560447045686) (lf 134704470319301) (lf 134704470319301)) (node (lf 13798732086116386390102) (lf 1153059506470518852) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 1297071879068287000) (lf 1144003926019784732) (lf 7674728341350577111096) (lf 1297071879068287000)) (node (lf 1466539) (lf 116558702215196) (lf 1466539) (lf 1466539)) (node (lf 9224371956932425629850) (lf 1130493675819008012) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 9445881521099734106302) (lf 7674593209172499939340) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 1237127) (lf 3457325) (lf 8560117993903508357140) (lf 1237127)) (node (lf 130303739125901) (lf 1135006073083625524) (lf 130303739125901) (lf 130303739125901)) (node (lf 117111478853765) (lf 12214255656) (lf 117111478853765) (lf 117111478853765)) (node (lf 7852564517) (lf 882790749182656534) (lf 7852564517) (lf 7852564517))) (node (node (lf 14027202701) (lf 3227993) (lf 9445480653445977653284) (lf 14027202701)) (node (lf 16308936883) (lf 16913031292) (lf 16308936883) (lf 16308936883)) (node (lf 130305886822541) (lf 7822284274044454305838) (lf 130305886822541) (lf 130305886822541)) (node (lf 1135037413930598604) (lf 882802294390292528) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 963870386017198226) (lf 89620398538776) (lf 7674737338654227218470) (lf 963870386017198226)) (node (lf 7010591510958326464662) (lf 8265096191712208519192) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 5839052823) (lf 8265096213702441074752) (lf 5839052823) (lf 5839052823)) (node (lf 9372058511608756486326) (lf 1130533262801600592) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 88255274414894044227608610) (lf 112155286855710) (lf 9076734934150581715000) (lf 88255274414894044227608610)) (node (lf 8389107757) (lf 963864884028997662) (lf 8389107757) (lf 8389107757)) (node (lf 14832804045) (lf 1071941932861472780) (lf 14832804045) (lf 14832804045)) (node (lf 141304358772929) (lf 8560181039900245147660) (lf 141304358772929) (lf 141304358772929)))) (node (node (node (lf 109961364422788) (lf 3359031) (lf 8560027923010472411158) (lf 109961364422788)) (node (lf 26941189349391) (lf 963877535526600768) (lf 26941189349391) (lf 26941189349391)) (node (lf 963880284776317062) (lf 954875276826345512) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 7047274567) (lf 747687708499165220) (lf 7047274567) (lf 7047274567))) (node (node (lf 29139004497941) (lf 3228009) (lf 8781478931584518651940) (lf 29139004497941)) (node (lf 93091568025198314593337380) (lf 85772107743256) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 12322920488879407054862) (lf 100067638165556) (lf 12322920488879407054862) (lf 12322920488879407054862)) (node (lf 7986913395) (lf 1153018270220419099) (lf 7986913395) (lf 7986913395))) (node (node (lf 101715094462613) (lf 963877532842246168) (lf 7674674293757002055728) (lf 101715094462613)) (node (lf 35737953443865) (lf 864776894657396764) (lf 35737953443865) (lf 35737953443865)) (node (lf 6510272597) (lf 116561655005256) (lf 6510272597) (lf 6510272597)) (node (lf 140753864818872) (lf 1071986464089030764) (lf 140753864818872) (lf 140753864818872))) (node (node (lf 88859811120685952352403462) (lf 107213926793256) (lf 9445624786226239815748) (lf 88859811120685952352403462)) (node (lf 4362592287) (lf 1144014369366392862) (lf 4362592287) (lf 4362592287)) (node (lf 15101321431) (lf 1130504671069667342) (lf 15101321431) (lf 15101321431)) (node (lf 3514795) (lf 8560027918612425900046) (lf 3514795) (lf 3514795)))))))
set_option maxRecDepth 524288 in
private def p40542 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x15e62bc85ad0af54eae03792c8a75314742bb53a78e0219c432553a58a6e116a9ced399273a052a92fc44924bd4e8e19c9394a743226c48286a6a73f110c23c8149273b4e2445b539b8abe2d429ccc6870ace11e21b3c69b00c6120a1b2c365076e0d9a9cbc051034e052298ec1c726394e560e4938ca7271ebc13d86f8a723004c008815aa71f00440ae538d8d02015c0fe447d889611f20b5c1c901ce05ac19681fd02964e2e428938992222072192c06909010c8619283af06414e1e2eb93858bfe185294fc06f253d342e09085e30a95247e316873f11ee24b448f4c97993e342c1ef8c96993f0f541e783d1193d058e2d485a3082e1f020afc1630036057a982c75126094e0e0e7804503d14e06076812e8dd3175c30a46e58dd218c4372537f8bb213aa9bec93710bf244c42f537b833e03b493248639146218a9bcc67f0d554dde3b09128a6eb1d842a55373844a0a629b8c67503e10d361258c9a868f0d341a383caa6df10541af536d81da05729b5c7890df1496e14c878524b541760bd817720b94da63369286a6cf19fc340915e83c3071c018824b03c14d96076813490971aac0e3824b0062212a999c3ab266624ba9afc11926bd18763f3861b8c3a168c30d53638756228c44c5361867e250c441c92911054d7e2f1924a8347062c0d1535d91664d6e4968914a6b3074c117802aa6af0cbc0fe5355882210ca9a9c27b0ded4d4600e864aa69f0a9437b534d8886016c23c534b908e245e4888916a6930ecc1e2826ea68f074434c864aa68b1a640308208a6870174071534191fe21c64908870a67f1aa499ec1fb26771bec47d486f925621ba99ccf1d05ea392a99bc93511af24a446b5335808211b2382c64b0f161c142df5333927e223a998c3fd084d11662208458a65f24ac458532d8b5616f4271532b865e3162994cd53182606c45aa5327838e0782992cba316e606c457b47998f061e623cbc7830f2d4c8e3c183db0f314c862208653092e116257cc19315f14c7e0bb853716bd4c7617a8655006a078a98dc65309321aaa98cc383109a24ac443531781da04c23aec5df08ba138a398c7890c061d743e047218e621c8432547ab87be1b2c3ce41398f12104c30087df0f821a541f485db0f561af409c44d58c024c5a267c4cf0b3a135298bc7890fbe4c5620987c2a62735b46d687cb1b554c462f287aa82731e1c3d487ab0e0219ac32541338266004c09c530f801a000c262809e887b073c01f8673062a07ba21dc43d075a10ea3f8c04b08d11fbe00787f10fdd4b56036930e85970b2c93c400b8016000496a530f889615c434d8484a61b10643e2530b8cd21ad2984c65503c14c1e0e8834f04154c1620b87be8a8714fc2a185bea6071a4c105530183a21a4c10447f58cf61ab23f6c88711161fb43fa891d12024bfe3a186210d554bf617183caa5f71cbc3bd52f98896128c3488482a5ef0b6c1b052f5809604d2979c84311114bc649588faa5d31fd447085968013002400092e907054b460c592d0a5df03b40b047c58f121f12976c91111154bae22481cf009a00aa974c10d10262222973c5270b2d137633684dd08dd4b9697186aa90fb0024000887c902724b440947f98ff2246270bce191c2e16fa971c84311f94b8633a804d08d54b7e47888ac90fb043443e8596908724b442152dd89464b6e34892cca5b303bc1e5484b920a07843fdc7fb10954b5e4728109102f1fec40b42a1831e025214ec2a1053a0f2a96ac5972522116a969c91111c14b462df83b503494b3e225847ea59b112c24052c988964b22186c30d0ce61c0c39c44fd89fa49663fe8832919b496446652cb8d7a1bca964c69f09014b1e34e820a841b074410652c581da056a961c50f0c294b061f881a0a57f04a408c802aa57b0454092802a8343178c0d052bb8bbe152294cd29915d54ae634d92b78896121295ac44b0d3e1212959c18b25314ac60e8869f04194abe1f38438a55b176428784e2a55722a4403c921100d4aa62f181210aa14a5e0c59296a54f22ac952c9111029242e490890aa51f1764271487da51e204a400c80110f92536490894ca5471e1c3d552a1925a229a94fc69f04154a76485892111511ff63fe88cc90b724cc42d529b910624a4465528983164a2294cc5e7252f0f9c0d15295915a23c442452938b2e4a46453928f925a237205ec5e70179209643b892910494a262f492888f7f1e243df528d8d564a2e453892d11f94a261fa81a2a50f1af4370528590ee24a449a52838d2a1bca940c22d056149fe31d86410de549f631786310de549ee49e892ea4f30f942195277872a493293ac1d303aa0f2a939c22d04e949863c19260a4c70fec93148239266208a938d269084d32d61ea83d1196921d64998874a4df112c34b806d090149b616d926b845a0fac1e552699262227a933c3ed023e492a932c1a3033e0fb409a526385ae0cfa930c5d50f35497e338846c8df724ac42646f98df218e437d525d9292109c450c801114121b6400886c91eb1fb447a862ca4b749543da52599226251292bc29924ab2514434c91310d1219649f8864a4a703b401552518a3a152a498c933126120b649f882ca49f251c41ac8f3106924f649f893ca49b0f8c21940bd831602f41f881a28fff1ffc41441a1831604840d0524b83160682924c4b709c1) (ReplayFast.packedGroup 6 0x110432993a4a8c3157463a42698aa209a426f94610dc5519e3289453a24e1d9489245438886514a004ce991d2a149c00482f90a864492a32c06f2569518e2a886ab277219448909125274e518635e87f522454bfe33e92fea8bf110422d545d839207f2a08c1c90d025042a07c0470892154433f937927721934a079120a8b71a040e481fd10aa226c97fc905124e4bfaa2cc7ed27b951460e89450a8af1dbc89454558fea2404488888b27b9514e2af8478a75b07249d65451869e4a7aa27c6530cf61aa2a26c65126f14f8e34e93e2a8974a2c9bc544981ce05b40a55439830650e2a23c691288b121c966543b889601b42b88482a763015c0b5511f8bbe152a562c69126051546562911f0d22154424393038896018c2404d418d1a1ad2562d111158a01747fe911f276251148884909925a2422562d1110aa2121c88f943b0ee61dac894912709161574883804100fe06041c9907d0af2186c3068d41158a0ce498190d6a87744442a88487223e122c8838667287603547fe86b527631a349d8543ba23e15442459107090e010487c90e7288a1a4c34790d7224e01fc02d8215065e4d5c0b3943aa88b447c2a8848b220e121ca20544382f60e12a20c6670d6950fe32e853b0e2d4c66197931926ad2036495880ca87b092432c84c9280d21be43782c6a8772134495888727b950e601e807ea817180430c53ed801a051a447c93f111e0eaa2a8c55100c61544027911f2222502c02f806120fa435c345876b0ee2449c892855f27961bfc19c93eca86f05c4a13543581ce05b429b8037021950c60a18478a8174444221804f21f2017c030805d20fa435c7fe832d0d1605cc2af8479116e244440e81a702994f9633193e4a73b190437b4d4f8ace0cc49ce4b51865a4f4a471c44111c5154688f85511673112c34884a709012a560e8929e922b1d5c1b2471382fa01fa2a8d11f222215443b9876b0ee244a489391250d0e157437f8a9520fa06049e890d700b64f2c45988b9116224b4478892b114e245449288db0e7e2ce403f84ad220e197429a87130f92164a59cc02d00824cd48834a958d0e110c02c9399117223c44928743064e0ce486b81d12605154688890f91a9e2ce435884ad220e2d4486b817b220e2a5487c940b21f21d9c3b19129224a14d430d84230c1a166c5a588dd087624b406d88a71f6e00cc99a454d8a9a16942a84b51a1f205ec0e8820b06ba449c2ae8687064e082454a844311c6410c076803d286211e402a8ffd0192262c01548e38a6e00dc2cb88dd11c624b447888a7124a116c3108742967344446a78a9521f22d4486b807f007a410c0bc8b390ec6502ea1a91269a23016ca054b51a2220744349820b00fe0d74020803d224e441c821855d0a6e05e45a78b510a3a15242d18572952b43e40b3817d152a435ca1a912700fa3442a1ac68b00b6157419794312795344682190f90ece1d8c894861b224a0c8430682f91a212a560b3844303a21a4c1058209064e0d740a78157224e1a1c2ae943108f201547fe807d152a01dc064802aa86322e445888f11256249446d874327f21bfca1b4d4fa1f24444221907d00b205cc2af8d4f21ae1a2c19694309a9f50d4888907d1a9e157c87c81730d620744105942d16c550de892876d225150d603e8d4ea867039c29b814b0b2e207c44d88e49a9f41f487c816f20fa44446a790d721f20cb434580590886157ca18c479117222dc478891110a620749e9814d042a439ca17c0d527ad353e83e911103a21a4c1058d4f285a4e6a59cd04321f2449419082f91671353e34981d104164444a16907d0abe2a5434981d10416082420a90f900ee0614a1794010192439c015841f01de353c1b18767087550be83e8ffd181f069c607542d8eae15e2a15c17720854ebe2a9855d275e0582a14c03301ce14dc0c98108a84f0154221855f034e11e49cf88b5001a248440780c6a84b11242365423a77e11e29eac0d527a950862f1819ea83f18c437b541d87ce0672a0dc3bf055d21be437884ca8330ec41575417806e14dc073845b02965056452941392562062312c6250c3e504619681fca81f137c23753fb8892011c9fd540d8c46188430f856727320cc49f6c8b927da1d0a185c31106160f2aa05d3cb277e4d5e0e49356a7b70cbc19693db224d50264538537125a23742cd54078d6e1b3aa02c3170265500e45693ed0e8150061519300a7ff18f431f802aa7fb110c19c939927a64efe9df88b8a7f7137c23553f98c1a16629fbc7470c954fd63a193f3864e082a24fc49f0d694fc62a98484a7df226c49348f7925a23dc31653ed91e224929f5c1d104151fe63fc88ac923b24ac48e53e98eae12129f3c021017d4d5e3449356a7cb1af437153e386a2082a9f0c6bd0ded4f7e0bf92eea7bb107c1c253db8ae241f29ecc23507951d160cd81368e831d143148740a7af069c7fe53d589f23ff29e9c1c90d1607f29e8c693260d4f3e13d80cca79b0ab489153cb88861a1c2ae8478a7930ce43b49126a7434e8442a53c7a6324e529e2c681065a4e5499d93b8a7874a8445953c1862e04d29dfc8f110a54ef645c93b5a76a1a929ddc5af09c14ee632786aaa76f1a543af86410df94ed64788902a7674cbc47d53b189f2448a9d7c353224d4eb614381faa66b110432e853508b515ee22584a12669)) (q (ReplayFast.packedGroup 6 0x165a45ac037274922c610b9472901f018c26fc6972599137633e946d2745082e105942b27f641f42a8820b02ce3a5401e80ed101e1934328864f0ca6449489091070a8a1124098846f09ba137c932480fa7f641f4076803d00be4fd42a8911109264bd410581670cfe110c3518e9525e2086403f90f909624f5406d80d5275e448c7db8ffd08f2020c45c88b1116a23c44958921124a236c407937b0a4e164c0d9860d018e44a40fa888d0ed21d04893537b889203b409a8131071a4dec0b085a50b46179c2b9874f24fa11ba978c67f27e64bc49bc53fb82e2082a9fac20b28564bd42a890e7042e4fd483e805f222219fc249820b02ce03b49f9892b11f651da9fac5512222124c97a820b02e64ddc9fe946721f14f5e33693faa6ef072433f844326f223ec495884d116250c40fe526d882a49b2414c82907564d164798896a5eb435c10593d720864bd4a17473fa792449c2a8873f22521dbc9bb52f580c2059c0b892f520f91cfe03081d10aa21cfc35291230c421a649fa42ab80c207449a2869905520aaca29542f8416509e0bd90f8a84708ec04e54118d321bcaa06c2e902694f5e0bb820aa79301849f153b991362152446c27b0f5e1bb4134c6f92245082e4468551222219fc221849304d2060c0be90f920fa157c23c88b911e2214c10590d70feb0864a08420b911a09a4888817d20fa157c2a884930cfe110c23c88b11256236c2cc860d225222e44788903030643e410587f521cd082e03081d10aa2444433f844309262234134817d20fa157c23c88b7122220749dc869d0416082419382a327ae05329dcc5512222124c446826902fa41f42af867f088611e445b8911103a060c87c9127066250bc0a647f58aa2124c110841f289a51ac8928761224d09a63fa85512222124c33f844304d24ee483e855f08f222e445888b711e224ac488890311b620742cc940d21ce03547fe81a70c1a05349e49128a81b51dc2a853b984d215448888493111a00f433f844300be03b49d78479116224ac46d85970a4e04d41c692c4911716942b942698fea154488884930cfe110c87c821904d241f42af9423282109a687c91110aa2124c3fa8219111a00f433f8e9500be03b444590e727e624ac47d931b26f251349dc91070c9a4494890844904d2151426e9265262d4fce0e48443109a22c49f981fc91172234076805f21f244442a884930fea08646889127007a19fc22186a3267a448c03f895f12c21a54258888b28c54fce23c83270aa605823fad0d700c2154488884930cfe1fd49f191270aba4f2c45c88f112062494352806127c6449c2a886210ca21d0c892832727e54bd61a792c48feb01840e885512222124c446867f088643e4a2b907d0abe11e445b8911103a1fd487380d51ffa509c0d3827b029a0c9c10247f58aa219fc22184930abe11e445c88f11206074411092f50fea4c6c9bc80292246441ca06869928c6449aa2bd0f900c200f488885510d463a540769457117223c448192f521ce01fc96384b10ef6036c22486710a8a4c5c23785e724c94bd62a884930cfe088498d9379289a4ee43fa91070c9a449489091230892151435e92f50e3e4d1aa2bc0610aa2124c33f844308f24f2c2a9912706ba0582a29c20b27bb0d141e5488b91f6240449589111162222c23c855302c20c9c9ee533d842e07243fa828726792d7e0c9809e911b515c86b888d20864444a29907d03022d7aa29c551092619fc221855f08f222c445b892b1222236c40e8597289214e419c945296bf4444a2b90d7111a410c74a9479224e1da43b29129224a14e4a3d90e701b6186c7db860d03262d7ca108afca8f71544249867f28ee240448888e10c1a166aa3cc551092615749e588b11256236c2cb8539224a4fe63b793f9225151de10b86aca7df0ce49f7547581aa3ff2a39c1c9050e4cfaa38c443006e14ec22d93b5a76a22b2a2bc88d20861544888867f00c24f8c89384930aba4f2c45c88b1116e23c449589111206249446d881d0b2e14e489293f3064e0d3ca24907ca7e701849f1912703a2154410586992246515c39fc7b10d4a188439f5377a24a353e32886a4911b44446a790d7111a154487c82190926410c9bb912506420be403e8c4ca6ef154433f849304321ab42a8867f2086124c10c9299220e19c402084491a22449c480891111c201f49bb846c9a9f44442a890f90926410c33f844303a20184a38907d01ce157c6a78479224e22dc34e93f2a8e30184888888d0aa2124c82192c7224e15749e588b11256236c2cb85270a7214dc89291070ce21124020807d08d922362a8849321f2223486b82191a22449ca3887612252186c3068b24a8e343e4821912506420be458c53778a4e166c3069376911b154487c8493208619fc22181d100c22234893869d28e241f42af8479116e4fce488881d27e65122a38d04321f22234893940f80c24b1a94cc03726364a2c9d2488d8aa2124c2ae93cb116622e4458892d11e224ac4028903111a236c2cb85270a7214dc89291070ce21124020846f097e4a6487380db01aa3edc7fe802f0326020c04f52998a4e154474a8221083e503c1c38b1b020e4a629f7c14b0e864fbc40f546f84324d5ca36d33b0d554b1e0e8835d258d353e2218d4ea8d719fc19885670fda0e12a34d41311f54f8e0e893e2a74b) (q (ReplayFast.packedGroup 6 0x441c24390d70d020724004816725324c6c82188fd11f624b449588a7109a030c87c8089000200cc0fd8fb701b6439c14280cf1ff9030e0bd800881230024006805f02f643e4a1c942a80130244006805f25920244004856b21f10256020807e80130034048805f0aa2435c3408219090a025486b80910896003402f847f27b6154410c80c3001a05f482180910896017c23f8151090218bc31f856f008215ec235802b0972002204ad0d70122112c006805f08fe4f6c2a8821909021a5c891862f0aa64b54893868126ae516c42a884d0932226c495910711ca249c443857b0e861d041c285270dfe1ebc3d8841d0b2a44948948605012915ae006818100be3a542a8807f2872010401d9043220e3edc29b849903262d3ca108af6890b01fc020803d220e410c22dc4992531030e88384990185025639387e8812300342e490d728a243e439f817d01da00f434f845b0aa212848838653090e112c02f92d5090a449c2a9867d01221aac3f689010706244417488e125ce04d2048c48708b6172486b869f0e7e003402f844b007a0744076802b28a243e496a9127090a154c2b5856f012205f474a855104420824873823301b60b3c04a85a70c2a2d345b281b5162502462a8867d001a05f4076803d1d2a3a64151809121ce16fc11087ed07060ba49c085e302691cfe2e490d70d3e15442509107090e112c006805f208614dc45a88a7125a237489047018e021d7a2e4c5510d02116c25091070ca6121c00680c325aa449c2e4803d01da09a439f85530016149c29a8135224a0ba418b90f904321fb41c14269801a4b5489380c30aa21a040e4865303fa51bc10b90f921ce035406d8ffd1f6e00cc39f8553011222b44788853124a07fc3a0827b05221ebc1344089801a03b401e85510ca61104044473f801a017c9b645c98aa21a0425091070ca6121c13c904283fb1a040e4946d03f9116e193845b152a435a22dc4870942441c061845b20860c9c006855980be4b1222dc4870942441c2a88681066f194c13cd3b5116909ce06a90e681871544340800d02fa060482190f904324a62006d07d018643e40b7800d00c241f4139805922221a7c966827920fa09cc02c9111090e00340288ffd0d3e0a8c87380c321f201840e892f5279a0822151c06103a20a8c1044279a0fa09cc02c9111001a0c9c54a427381860034030820b120a1a7ca22416b84e60ec413c41478eae1dea061d07d02e2154483e80c3001a018402c91110d3e4f2489385610cfa4b3424384a1220e194c00586a50a6a2404892891111c24fe2061d07d02e241f400693c9224e15840e8820b253e0c9c030869f0412030c2a89395090e12848839433208600f433e8653028e3ff40d3814d103a207c488889b1202249c39f41478416112c006806103a241f42a880c90056039435294690295030e00681d104164a7c19380610d3e4f24893907d0ac215440c1904302d6441c043c4a12599003683e817120fa435c00680570416154434081c926f6121c25091070ca6051c04390e7042e51b49c64087828e41f486b800d010e3ff402b85510d02072406191270ac2069c0a6881d103e244444d8851124e07fc4468740828f41f486b800d010e3ff42a8805704164dec25091070ca6121c34081c90672449c06190e7042e0a1499f40c3a0fa435c006805704164dec2509107090e036c3b287691f6e449489480330a6a1834045d3352522166a043c057041615449bd84a1220e194c243868100c64ebc043904301aa439c10b81c90d5223f447d892d1256229c42681fb04f6033401e85510ca61104010808b1f6e00cc044c45b266a149c9e09124810f015c105937b0942441c22084870aa21a040e48e971d26039c29b88b5006e22b445288a7115623c4495892d1222214c3f5881911ba2054007943502124f547fe8089010e0cdc0ff80c3028d0cde1ec8333066e0eac44c88a311de165c2cd855b0ab217242d053d580ae082c9bd84a1220e154424388b5115a23c448186530d02035487382170d514ebe03e937aa72f018c95b53458b420eac9a288eca6f7015c10580630aa24ebc9ea818320864dec873821727e24e2e02b81c928924e2c9c6537ba7aa060c821947501ce015c10593af00c64e5c40e891110a24fc49bd53a589324e929bdc0570416018c2a88681039207fc148937aa7ab015c105806327aa4fc619c912727d31a6c96653d580ae4e5610593af00c61544a1c807f20860104883816b8882194c24c9416801b41f486b80570416018c22585510d0243e44828219065a121c9ca884f10aa2134428892d113624ac488880511ca221c40e817309320e141c1910705d201049d7816b029a052c82180e5000600340da81ad0b2a149c234857b026e12fc31b809f005602ac7db53af88964eba9bdc4df2245241683e820b0896154487c817326f6435c0e4868104320cb49c6885511362394482931b0d56441c32684a10af6149c2cb93af8aa615841b39126a6f7082c031869f259a15449d781d104161a7c0318209054a448c33d82a31ffa4a7c193907d21f205cc25091070ca64dec8938561034e053440e891112021a929bdc1d104161a7c031937b253d4ebe2a890f921ce0884105869f03a241f40b9929f064e4ebc893867d0ac251629d7c06326f7112c9f452f58aa20884a2a5121a7e2) (ReplayFast.packedGroup 6 0x448e02f92cea2434cec873510789361254884491180be4b3c4888009220e01fa888d1131ff64354872868121f21bec47d86a921ce193c88293d72229441e0c08ff709e643da87cc053050a1a040fd50e78ca61aa286cc6970905435e2629320a08b12fc26284c7220a4454821c66d08d5244602f8009259e3a5c4889043208a186c495907d8d1a1ad43ed927ca08b4b3c82284f31fea182c63b8d81042a15747f9940f200941161b590e51ff6107c27a860b1aa2445c21d868d0d6a1f7493e5043801240ec2798ff51ffe088463c503b98f23ee68728d7d8442444a490c60b18ed244602f92cf00fe05f474b800901b624446be861b16961db43ed8921127e3ebe93e8d4092430dac19090411f6a248488c4d7d9f5e24fc2798d411fce199c332860b1ff2153429b8d7c9f5f3fec8208fb509ea182c0c991171766350440f86651afa14e488c4911a59e00244888925125524460048fb9122213cc7f98fff1f3e3f9c10c81931f5d24467dc8911103e067c2f3846909e63fcc7ff8fe71ff21a2c7fec21908b53ee686a911320823ed410c860b03263ede63b8faf96962e0274bce9700113a6634994409d2f23e448986671a8224aa74ac0a300553a4e3f3843a972f1a349654b51898a00cc329928d26412d3e3ed861a969717740cf492b925624fe27984f1200124ce967892d91f20022495cffb09ea445a494c5ad0a95249e49390e9042a4362493c2190442433a492c2a512471a64104492183260be45cb4913892a123c88249118c1623e463b8bb31222086482281931f71244681d81931f5d241e32786a6801f4a94007490596962c440d68afc91f3126c247911291e71a7c24148f18d22120a105c05b041523be0b6943291db01649cf48eb83164992458c681116123a6340933c91cf1a04a3748e582ee50a2470c2192789022622480888c4b015c31248d388924e9a467c4432731231602d8b509187071c98447ab8f061eaa09cc13909a91e7e3c1879e83bf071c0ef41e5838e07920eec1c703b9078e0e381e28333061c0cc44558882115222bc44108ad22d61b69262835306240d441ff839207fa23cc44308f107ee0e481fa83f307240fc47b78f0a1eda3d9c7850f651e6e3c1879a8f3b1e0c3ce47b58f0a1ed2451c499116920de45188369057228c415489191e6224245fc8f3119d22e647988c48fef23c43fb48ad91e222e2405c8f11015229e48988c290ef24a443b488d926622323f9c9330fe5226e49988be912724fc449487f927e21fa44cc911124520fe488883e8457248411548979242234a41ec9211079201649688048fd724ac3f546bb920e1aea316c8f90c59168647785a0912b23ac2d0489391ce1682448c8ed0b41223647485a08757225c1d5485791260eaa42ac89507551fce44883aa8457215c115400f8fe6003a3f5c7eb001d1fde3fb800e909b1904370481f8316508240ec05b27a50d9e2258366864b112c1924819839e4dc20f0c65b03c120563c393108fe3087c98e47ed88921fc2165c41105951f0e3c493148f8301ac98347bd8d264c2a07bc18d01ed1c263c587088473074c11c47ad8f121ef23d4c7890f811e9e3c487c284130744104420783a2081a25ec44d097906760c5819c833f062c0cf41a5831606920f8c1cf03e107be0e781ee83d7073c0f541ed839e07b2102c1d1040911a6224846888df112423746c58f1a1b123d2c7870f511cfe3c387a68e631e1c3d244838896120a173c1d505cd1496227852483d3073c0f445c98f0e1eb22b5c3e124c111ae224846a88cf112423345518d3650ea242c06b27a11206033940088ff105c398446d80de4ac2139c44925c1082e224849327a607f442a864d113611b447285270b35030e02a805b1fe5022626c846a801b0efc1dc836080131544006805f00124444105805500b63ff486b808901860354873822121f20d3c962904302ee0024888820b00aa3ff40678fb70112003402d90d70aa2030c06a90e7044243e41a7805f258a410c0c9815b01ea11fc9638e950ae6168c139447f8186022400491110416016c86b80551ffa00342a880d502be439c1a7822121f109ce0cf8afe8187022400491110416016c86b800d00be030c87c834f258a410c0bb80092222082c02a8ffd019e3edc044800d00b6435c06190f9069e017c96290430326056c07a8273258e3a5457585730b46067a061c089001a017c23f80ed01860c9c0ad40c3801a0024888820b00aa3ff406a90e7083e016c86b82730aa6030c243805f258e449c2a8867f0fda510a23fc0092222082c02a8ffd01aa439c20f80cf1f6e022474a9043032605d458d941d15d509ce00491110416022402d90d7001a017c139815f069e43e40ba936d208511de015863d041109ce23b8b2284d3010425840c381120024888820b00aa3ff4006805f1d2a154403f80cf008200f47db91072086064c2468b81163a50840ce8c7307da040c62640918a3a15ca044c0092222082c02a8ffd001a15440c090f901120884139408980fa154400491110416016c86b800d02fa410c33f84932532441c020844903a201547fe805f011205440ab802b01920812044c47718e90026004800d01125144a1340898aa2435c044821721ce51d400690d70122128488384870012059c02f805302ee410c1348327258902262a880910942)))) (q (q (ReplayFast.packedGroup 6 0x53425387f7122243523fbc9110fed40ee30581710b3123be01b8083098a2d7a3fbc053039223e40a684ad094e121c004910500f201f403980db0c163ed40418033098a1fdc9b6907b02e2446c477933520761dc488c511b8066110445288a911561fac40392d30b3603949878527032204c281dd0f720f6446c1b28b4091df4cd43b191188fef3ed4019904125ce14dc04f92ab08ad05360a687f71fe63ffc7fd903b018623e424380090c1623bc7f481710abe4b82888d2d3116d23be02f80090c1623e424388ef1fee060406d8f9f22224b560bb92a5a6da3f9a888d2a5200a4f2c2ae9110a54b0d4c9ef81610eca3f9c0729003005e064c29c92a491df017c004860b11f208640bd807d01b62c947cf936d1fce2d2c0c98aea8fef053400492f511f205342588009207623bc3fb92d4a243176c39849558c9e4ef23fbc7d111f2121c00484f30c161fdc83d8171034e2554480912125af4c74587495582e24b4c2cc931d0ed2186c58847f78082017c06d936d09e63ed4041860b25ce41040bb802f12aa1fdc0e0883b107a201446f809f0b3612fc26392d68fef014c0e480c502ba057c07283270fee214c0ff52d78a4e11bc3368671208e14e489951398762068a890c7651a9e4462477c14d00124b540a687d111dd3ef632786a491df002427990f704321fd60bd8b268fa301f447c414d8012018c0a690dd1fe5053647c84a1090e00240a68fff1ff21a0432980db1f3e4ed4489427980ae1fd20a6c7d111f2018c2438009224223bc06d8279225a014c27a92b70d361a5c84091391f7a05c40d383390ac2244ca0a814c84f3018c9b68278a0930c5c2a3427980c613d489692b70d02194c34b8279209141fe47e86a49307182c0bb907e91df23e40318487001206040c1805309ea4adc34d86972092420489c83390ac223ba4aac9551696260a952d2d70b35448647c84a100c64dc4004507fa812228a6f8d07f254a37c2883c697256d37c60b88b029bdb0ce42b0938a8fa323e42508063090e00243cac05309ea44b495b869b0d2e44e4886910721fd1e4e2eb85488d77014434086af21c6194c98d84dd03fa240487892d30eca43bc29a876921e618242cd81430b25155689090f885b30c9c23c9001088637b46f893cb0aaa40149db87650f5e1ee480190070ca218243e887910f2a1e4c44883ab0d760b6447b53958d5e4e5487146af8d5e43e29cac68100a6194c98d845b03fa23ec19386fb21f241dc9ef903c968305cc198856116814bbe19392eea71b176427050dd89ea4adc34b90dc8d5f1bec357512d89ea4adc34b912ca6ff194c0fe537ba54223f498d537189ea4adc34b910ca1af194435549138066435a488c4f3001123e69b889111fd223e448989331ff605c49cd8fe8a6e3244c49988f912220024279907b034e05c4585533f8ac243c25e7cb1d18ea05045e75315850a07ea985c041260f199c23552f589e6435281dc6810d16444a6c0c2db06393046030807e96e70f9c925491392662dcc7fd89111fd2157c48988f90012182c6c0861b20fa24fa607c03726692dce489893311f22dcc488800901b6303c00484f3001241ec87b90e51822069c20f861b0fce3002607c4f30ed6303a489c93311f2059c488800912263fa49838ffe9227244c49988f916e6244400480db20764f242798c0ea10715748414c0fa0f64c74607503b801213cc81d90f6922724cc47c8167122200244898fe91ffe3fcc7fd868100b6157c97a52e188f2444645b92d30b31244e49988f916e6002406d84f3224e444247cc00911f2244a87dc1d10d324fac015904585c203da6bac7710a95249e49390fb21a2085c8704b7396e624440048913208a3e7c7fc8fe925c23fec02c855f262a3ffc00489131ff23e7c2628d752616182c331937f1b014c56019867f21ae4f0c23c5045801241144958b731226244498a9117182241f430d5315a62a002299ec5af0c294a9e0308924a08b24cc0048b7312264a9c01e84f3220a444c7da860b208a00cc86b933b9152225c28652a7801224445b98933262a13cc88291131f6a410401990d7254e239298ec55f0ac2446a98ac4f320f54c4644b88a8a6130cb410c8c58a20f194c4734c11834e182c60849139226018c478910696e724445b988f900124c247ff8667261724ac7fd80091a8224fa984cfe902ce4b84983cffb00b2157c33f92f588f222dc969860b0b314b867f4806306ce23cc8028ff30672158469b839306c92dce5b98667001224ac6a091169aef11ac23486710a951abe47d861f8d5e187c3564b73926623e4488800925c2060c6bb8b4b09e641ec97381a716e54b9e7da8193208135de00488f9008213cc7da860b25ce41140cf85e71aed4b9e7da860b2082064c5d952e1801224cc970806101c6249488b52e1808224440c28545001224cc47c84f320f6444c87b90d52232014419682190ca207f288bc4f509e6445a2a2c54524bd24ce03192ce9257018c47848f99266018c47c86671a8224ac0044e978d261ad2499c8f911e23a5a47cc0091266018c47c52d589e6444a963c4b905414ac67478e910b7d4a960d3907ea53f0cb41979082a4cb5174931c7f710a5498633186b4a253017c0ae5125a1aa43dc10a90e492232444009805f224a05727dccfb921ed449e88990d5042e4392892c0771221) (q (ReplayFast.packedGroup 6 0x3f940b584e5048a131459541c5a42223bc8d9805f21ce449c8968fe5019e0374819923b092a182c94a91ed083e05ec952883b111207140c892ab20ea05f41c052ab8072198489282f5115e1fec0f14381a7024b14174832707014a9647791b321ce00e433092a110864494a2f81e320ea149c174911b26c94a560c092112476125402f929522e6514424284b100fd4a5647791b30aaa13cc91f922d094e01fa0e2c41f02f60712896c8ef2366439c893805f007219841229327108a212440392df129a4494a2f845920ea149c262817d262e48ec0c880d7013a020c819512783ae23bc8d9803d007601dc83a8fe502d609140bb8b14a24b14dca2f511b82fa06048f682f520e9445e397854ca1cf0874107821b247e45cc24291eca1bb4b6c91f50d585ea1fc4979838691f3121c47791b30942129c2529211247e48ec10b88f8a107157c24784789f731984993929528bd353e47791b3044208748f69135087a353c9234fb7a5ca230a5c0c6930cd22d4e9f5820903de49b40f64af78cea07ba562c3e50866260e1dc8274924719d40f648ef81c20354819923b1306248c83a80d52066038406d923b1fca05dc0c9860b09e648b45628fb9219223bc0d38809107e0702562c0d520662b14070923b01b63f94491907502ee064c30584f3245a017c7dc88ef10124b4c7db8af7030247b410c8599247e154c4784af795ee2d2c5a948ef924641d406d8fe5005e035481980830326038491d8ac511de027c90884bf008209cc9858469226a48fc40f8213170140ee13181eca00b157c0d388ec9fff09f42af8ff9a5d222da6f8c03f03d12b165628df09fef137c9214ff3806e1104073800f28692b16243849b091e48fc562922c9fcf210c47e86a692470354819803d124643240be8fe7245a03847f4c4f324753f9e02f80e100fe3ee691d80d52066121c25084a7247e13ac4c14923924637c6070923a9247248c91f80d5206613cc9168b3980c62ce2491c0d52066126c4918b2389e648b2491c50501aa40cc4918983a2e64a9c27a92429247018c49184a109d5248e0f9813b2872248c8f6494d893248fc24a848b24764b74916492586d60d941968c5c92470d949844911823e0fb42f3924a91f31a0406788e396a23f92275d23b242213ac81985552366194c34086ab11fa4a8448980db1fc91f4601c945f03c6149ca0645558d021552275c217042608648d9913523da00fc4c190750626036c06a81e91fca40cc11d80330106131448992ab0141139627285a709d5150e15689228507157c841427d80b2150a0a5c71b0c95030e13e80c311f2121c00482831ff61f444718fe900b2157c48893c9200a233c45b9389127e37cc6f780610d324a9c15593eb064e51247f3803d0622038c0b8819b02960394097491184fa0a0c7fd88e31fd2157c3e88ff702e62d8a471c7d104fa0a0c7fd80c311f20024a0790050d0e0184243855d12223ffc34984ad090a4fac7fc8ff7064e05ec47192a49223503c802855d00c224fc34c92a727d63fd41a78ff702f6088459148c5871e10ca277c55f20f1097e12f86bf09dd1fd634e82088f7308d4325472181ee00aa357c5610e8509f6488827c8d5b18e436f44ef811a08e213ec0c304fa0a0c88987d10d5a13bc87b46ad890a4f2435644ef8fa209f4004860b0506444c0bd84ef20f6069c5878b11263a1d9c30d44ef84fa002447c860b050605ec3e880c3222601842569105090e1c8488b427d8fa2030c004827d0d460a0c15d806109de4f2488b869927d60d3c356d07b034e05c496b44ef9f721fd487b42d9a63a41ea13ec0c300c209f400480c300c2249488b8283a8ca030a13ed2b521c9053610a88c48187002447c84870d5e3fcc0a68ff51be23fec06184ed09e224fc277827d1ffe00243058283200a15746448da3042a186c3b98ff685071dac3b38ff70c360854645427d842e182c34581c90d5a23f447d88ff0df64cbc4a6945d03f64f2c193827b04fa0a0c80282d9276e3fdc3d787b9083e1f4c8034f9f842a34426f8cff5090e129c03184a11ffe3fe4340821721ce23f447d92a10df6228c7f392b70d361a5c802900127460a1c7f481f902fa4bba357c9110d5d2c9634693e08f2b196404180330492028495584588d5f002435790d500c6437235dc5ad0a911abe47c814d0fa21abc25386bb0012182c3ca907b02e2069c58887730c351e5647c87d10d5e129c004805f222e2c940bb8794964b017c47c84a7095a4414004860b090e1c863908795a6da4102390c68d0a6e00dc2cd911b11ba12fc26192a1222a4cd433186bd2232261c4c58b610e421b7a35dd0e50012182c87b912502f62c92357c6af0fa2053447c848700123e7c03184a10f2a40ec6f886bb27291e5602f814d11f2121c00484a10f2a40ee27a912d256e085c34b90ec8f2b04ec004939522591abe0a6892711f2121c00486af00c612843ca4b25883e2c9430e8b1a9f3f449c357d0e50d5e444a3fbc4c32641053647c814d094e1fdc7f98ffb01861a2c7cf50038a6e05b42cb4f9f91f2129c7fd848700123e7c7f4855f2076444423c4f9f801223e430584ad1ff2129c7fd848700be400c06d8f9f0066131496a805f223614dc952511b8b364a4422b500382ce05f47f380370a6e166c46e88db25424cbc99a93cb20061d8c80247f791f2) (ReplayFast.packedGroup 6 0x12a435a44b7896e1b12251c4a30649203634886b48c471a7c10444eb890e1ad21a2c08303260272155d28d08b10a260188245264d09fe01b82f503c5077602b832d28b906fe33981ee81d700e4246827f03c503a67c68f8901d244d401f80eb00c60a240df9173152a077434f820924da07b4339877b01d607740df9173071a2a52135c2c72682187a0eec28901d244d401f81ef0ce606fc8b981dd0ef506fe07582ab094a1284144923f037e23e427541dd81d6018c0749135007e07bc31792b7055612849088673248e14d425281e903ba48ec7c68f8928a22a541048345069208b41e5826b1fca13146c7851d0a8e0e062d18576855703ac03180e9226a00fc15581ef061f18bc96642ab91de46cc0758063051248fc0749135007e01fc0df8c790442085c8f6917307162a52144cb3901d5077605b84e4837f03ac031848721ba03ac03180e9226a00fc243807f089623bc24c849b242248ec33a942501ba07bc0f6812707d624cc13a851d077e4d64084c15101ed03ae075922d019e03747f4903281d706fc0749135007e3f9408481ef07d603aa084d22d03ba48fc249867f021203a489a803f0cea19cc90892470ef600cc99a88a5265e09f40e290c881d706fc477927304ea3f9491681dd247e124c33f810901d244d401f91b303ce0aac8b9821705122834819805d01ae4d6491d88e3242203ac30f42ab87720efc030820500fe08241c583630c7a053c9ac4289842e0a1462041dd821248b407491350cd20774247923b01ae40cc35a868d09f2490a0eecf891f1a03a489a81c322e606fc01f866903de0fac08488ef23660774819805d019e01fc13a83b924ee0a248f6841f042a3182144cfe5037e0fac084922d01d244d4189818120ea067486485790326157c5d841dda45a3e247c680e9226a070c8b9868b037e00fc33481ef07d6042447791b3050a2c8c91d80dd24e63104a1b8215219247b40e2c05f030201fa0e1c03f00c22e020e0c66903d906fe084922d01d244d401f81e903da19a433981bf00fe0e643bd41bf81d244d4334923f0cfe19d4908848b11de46cc030805f00ba45cc8649033050a50da084d22d01d244d401f88ef23663e347c4848700fa042490881c12476035c06e84af20663f9491f80330106194c0df81e903da19cc9239335254223f427c93792486088410b91ed22e60c3c15541bf8cfe48447f2803301d244d401f823b037e07bc3399247266a2294454932f100e09f404e90c90322064c9c09074837f3f9490880e9226a23bc1f582750772070c21e8313248e41d42a6819d0a7606fa0e1d1b323da10cc110817b083e2c6a0e0d22d0212484403e807301d244d401f88ef23663e347c4850509622e04334917303de07b41f581c123da08542799033019e3f94272817b098a2c7a0e0c109242201f40749135087a0c4c92390750a9a14ec2799033019e06747f281bf82ee2be2084c4ab247604240e09032821312b491f867f11de12ac91d80e9226a00fc33a81ed03de0fac2248073090e033c7f2827526b203ac6a7861e81d7039430588fd11f623fc409932f112e09f428690c9097e03b423790750a4e05dc0c9802f021103a647791b303ae03a407580d7019e48ec7f2816b006209140e1922d091e06fc256923f043a195413f88c2837f03ac06b923b01d2033c47781d702d646cc7f28245038648b424781bf2192439c61841c380ba128496d923b247e126c65940eb81d223bc8d9903301d6432402f90e7038a48ec06e8fe5006209140ee922d051248fc4618841108a1bec43890f9059245cc20f81c2851312ac96d41dda066071491d80dd1fca020c47791b3048a00c407484ab01d64324873805f00820a2491f930b097e0284405884903ba446c03f42898caa230c249827f908623f49bc41c581d6432481980e900be070427984f51fee48b20e1d45123d903ae074903301d648ec0e084f3245a018c27a8ff68383128459141bf827648b42bc855f091e32c2075d03303ae23bc8d980dd1fca05ac1228171034e031c83a8b05030647b410d8bc8818f069c0418245006201440e380e7032602744018809101620343f5883f1092031c31181bf05824c9a074c1c711de46cc90881c5219203a410e820f043648fc8b991ed00c203ac06b80dd095e40cc7f294390ee201440419075248e0bec7f940eb838a4324908817101d223bc8d9820f22e6018410e923f0d264fac193820904f6086c8f680390cc2075c91d849501d640cc0678fe502d613941c08245098a01f465740eb8c1612540b881a701d620e445281c1224a517c99a819120ea149c9238183280903ae028880d28264fb406340e9a42203ac038894d242203a483a853701d601f401c88ef23663ee41228fe501ba48ec0e1892081d303ac0c180e88387484483a853718e6175c0cbc549032b16b430a40eb838a4324075923b02e220ea075c1c52192075c47791b301ba3f940b5824502e22c52074c1c52192484401c86610882071c47791b31f0e3e2c8f6817318ee48ec06b80dd20663f940288083034e091420f93271082211440687eb100e20f406380eb01d2027405081c3096a0a2413f8197032a181c9a24c77838a43248f68173242223bc8d98495107601f420f860b18c23a4c63b483b838a43244778381019e40cc0d38b028703141490881d72366))) (q (ReplayFast.packedGroup 6 0xb3c208843883ef104415a40fd8e1634f468c8cbd1b320b5c3f781f710e621fc298861681a74bcc289851509aa03f40698d3d1a32365c6cc82d707ae1e0c20387e70fde09040fb887310f621dc43f87ff126a14c41138d8f0b9a1e7c30b85dd1776061c3e9888f04860662298c4070bfe30646c9873d028a0cfa120c70b0e22363c2eb82270b5a17fc2a3854b009611ac319862f0cce1d7c3ba41f787ae07dc1808bbb01f208fe2ee8b7281a703f426a85130dca4bcc25a823f1a92349c6d782d707ae17e41208bc50bba0f9c0d1924b01a6037c07c853110e61f9c1eb8daf087210ec208836b19ee1be461282fd0dda03148088247206114c620387850fce10e42088cf7184a08940c4888e84834bcc6a484070f0a0f5c28a8505030e06442e9809b2536367c2eb853109a2133422882411042066407c85490a3216b428e888d0c2e36944a087c7104b1cf43d942418bae061c9798d49080e1e141eb82d71126223c28c82410a92151c07c870b0332209418245318bae061c1eb85130a2a22f44638893105614640cc80f901fe2d9c2a585490ce201dc235423f896a03f426a85050f06174436583df047e34a42fc88c1173e061c04d84d1117a231c4538893105624dc28c81990f3e14c43858d1d0bae232a460c4d501fa08fc36585d1096a144c37285050bba0f9c0d1809701a6037c26888a7126e1eac3e3843908224b945f9423f87be1b2c2e884b50a261b9497985150a0a252c94d88c10f3e24bc49a893710ee229c26884cb013611445d08bc7177e0b5c20387e70bae0f7c3c182270b5a152497080f9111e08fc18248c187be12d43858ab7059e3a4c1b5937117422efc2eb87e70c2e4b5c5c485ad118207642a5887701f20b5c17e537187be1b2c2e8809b09a2231c453882b126e06643d580ff0f8e0e6c9b88b60956f1c2c1ef86cb0ba22adc1128b9519de1f9c04d93718bae089c2d688ca956f0f7c36585d1096a2adc9b8809b09a2231c415886303320bec12a53719742100c5ca4ab787be1b2c2e88783096a4b849b8809b09a222f455b82f1111d4dc69708ba1178e2e545bc82d70bf21bb406283ab117e13fa970c18703122de296bc6cb0ba21344265809b08a22efc7bec5d7044e38462d68546956f0f7c3658783117a231c431825501364b9c5d0818905ae223a4a5c3df0d9617443c185050bba0f9c0d1924b012e034c06f80f909a2230446388a7117221dc43189370f3e1eac3e3843908760fe420886f912960ea4178825492970dac17e81d9188e08941d582531efa0a2c70849218bfe185a465c5470a96114407c88cb099d209e2299259104e133a07ec105082618043ef87a90e761ebc26a851325e6107428a86050a0a1d3c113894b096a24846cf8d3f15762adc5df8d1d01fa3212490c4b50b964a6c6898b9f1a4e347c22981870f061b2c2f9851b1242132a94dc5cb07ae4a6c36587110f3e24dc49c88a70ffe132c92c845317694a6e2e58d87178a114c04d9259104e133292cc3d70b96026c0838198929735e46c985811b1d1fbe1b78c808fa7041c6c782278bae185a0fbc3dd05fe076464041058fbe104c2ee83e70346037c21c40fd83b20dbc36585d107ae0b5c04d84d1117a230446388a710fe21dc431893705fa09543d5810501fa0e9c11387d3067a252c0fb87ee9197209c0cc486da4b206a226ac513197a4bcc65187e7193a30ec1b782d70a0a21b426a84130c021ea4375873b2536232c21d529b8a2632f425a92f3194614141678c9317c610240fa85fb25ae0cf494d84fe90db144c65e92f319461f9c61d84b50a0a334c203937911960aec1678c9325c22f8c0fa92d726e20a6c43688d0a6f3038421d48cb91962f8a9b8ccd325c217e427f48cb9946327461d836f05ae33442e88783096a062420285fb26e2104420992e125ae324c27f81f51192232c44688830a320cec19e813b028a1cec66485ff0aed4dc61cd8b2f0fce10e41f381ab1721209e4538826a6cb1a6c9815353917224e29a2c4bd0b7d4d0605981a2a61f152c2a393098096410a926c40f0712493297ac04903d14bce07092ef87223a4a974c40d03521ecc09d873b06c54b9e5f1809b16f14b9637c8d2919aa327469380c50dda1b2c81852e199261bb466952d7818a324a96ac0c519ed4aae33481eaa54b177494b5295818a311a946c5dd03454a2e207838f086d494e3308288a48f14dc2cd92d3006e22ac892524382fa4db291fc1790a6e00dc949945ea47719a4916c03f03d9484610d82889257129c49551ed80ca494a8d9c68b03f545ce07782e6a26b0a644348854a25b18043d4406980d2137a893d32f04f9150e0338542a2371a0435550e7911e216412950dda6a607ea864c63b273941d602281eca06719cc0f542c5850a0b1224fc667093d2c8e33a8b2291df012447747d18cc21f42381c70305cd1d1602187449fef19d40268b529fd3082493693ea9fcb0124339831903dd3e362848b649f17011c234456f8ade4ada7c3c6550511353e33a804d08dd32c643882c698ef195433d92e505113186076831302692e0618a81ee96470134a124af9a5161162044c667095202222a2c04b0a8902260238088929b1344490c8a7112923e634293ac91df19a4471c31303dd20ee17b883a907f01b496d483d8cc21162251c691094520ee32f81e29073) (q (ReplayFast.packedGroup 6 0x4d649ca93fb81aa0a829fcc4b511254fd628985d90c294fce05780a500554f560d68bb4a78b16bc2734837835a4f5443693c5106d4fc627393ed89c64f7e3369424a7b7224449c53d597464f429e9d2710f354f460da8d84a79b109c934879ca78b2e8c5da53c3a6a6132a9e0c4b509954ede093854a8faf18043eb8616a5cb0f6c972879a9063220c41853af8ce211aa9d6c699040d4e9e2ee924a97470fc45d1539f8a2618529cec6010c294e6e28f80f69767080406582ae974717749a04837906e2e8c0da8bb2a72b02cc9ca53998676069c1495395833a09d4137811d264521e62fd8878a64b09bc991c66f03dd4b8608f831ea5ab14742ba486d90da4b5443692e107ca1f1c9ca839b1b0e361416881af08662ed41dc840f034202cc13a826f1a7235fc0ce86c703ae03e408f8d1305ae0f6c388932526454e566c281af176a4e260599288a64b24d443b8304a5e707d419e52e190da1f9c96ac39b1aa30b4421d4c018606186a585c5db124113fe25a84fe956f4cf4273494b824e0c7a468c33b034e0a6a463c39b087521b64368b5491830174066488590d22212436c167036206ac0d9886d1b0a23045da4879818a06a2436c86d10f217746a848c181664a9244dc40f10f70e44219487990f24d04436487987ca0fc4436d32510da06dc0d68b0a90db2d140d58c00906f06bc0d68d508b9f4df412745c185ae07d442a8869052915962078391086d14c61f4824088fb03142fd87850dda13fc46488d10ffa223441b8945035215943db43038a26141497980d307ca0b444a585310b824d041818d3d1a92352c5d084b50fca1e142fc81870ba6090421c8cd917fa0fe406286ed09fe232446887fd111a20dc4a281a90f6e15944908d428607034c1f285c1268214c4289830308fa1f946cb85d3178911f628980d307ca17049a083030b9e14c4168851508f9173e4368bbb0b9e363a436c5cb0ba62efa181c0d307ca170416885130a2a141418187e7048210e41fc886d1b1e35fc6778c1f096a031427e89211b3521b606983e50a2a144c16885310b821f9c23ec505048210e41fc87d31b2e361c67b8c25096a248406284fd1b490c0e06983e505a20c0c3f384388607170429880d307ca0b444a585130a2a14141fc8411060636646d78d89184e33e425a87e5118d0c0e20883f90a62144c28283030f8e1f946cb8c2508fa4b5426ac5f9096a1b0a181c4110b82145426a8303182616044908c2089ab13543768581124233c2181c0d305a210ec1f2894b08220ee42e0853125e6144c28a850501ba0c0a297d2a30a5b1b1c26843038bfa4d04970826f04ea1b1c2968303096a14ba181c78509fe2324181852f92422302296d2d5087a1e92181c1d706d621d444d888d0996114c297852d1b0e1e9418a8d1305ae0c0a2e0c53101a60f94168894b0a26145428285c10c22175c2ed82410872367c6cb8d871b5e309423e83b90bf212d422992d509fe232444d84cb156e1332298c0d307ca0b444a592f30a261454282886d0b8218442eb85dd048210ec21c836b077221e429893891a522f1c6a58da105ae21ea9c4c36b07ca17f49c48d3d19fe2e8469f8cd9096a0f6c38881070dda031427f88c9104621d40cc8307012e075c137538986d60f941cd93891a2634742c78b3aa7130b5c9c48bb515fe163c5df538990f606ac5b0487b87b61c44083830110f621dc3ff893503321e7c55bc0970d8e09d243cc6f90876309c5fe8beb0dda0e5c60c84b516f20f846098c1f08a60dac5f982d70e22041c1808879114e0e6c55b813320d121b63f3886ca6e31bb43da486d81a60f949a082d112964bcc28985150a0a090421c83f910da36646c48d4b19f2309c25a88c7818a13f44908da689fb17ec0a2847309fa06a2436c3e508720fe421d894b26e22484460886d17fa304c5f58c2108e612d42fc86ed0e7a231c27d486d91820e6c2fe8b3516862d8c25a86ed018a051443684fea6e324849b881ab176a16245e053719826162461052e5a50a0c02361c7b5119a13fa049c27501261b0c25e52d78a3a151a94dc3b904e12ade2288ab70d8e132a55bc45104e6133404b816a9297104c3ef84388a63034c16887e70a61034e3f380d29197114407c8548918f23343db48c19b3234f46bc8ced1b26306420285f90dda11cc39e80c50f6e233428047ef8256492a069c7ef01a5209e3658bc48fdf0e5c9bc4531872e10ea23ec6ed19ed04e639487a481fb22444a340d3a5e6144c28a80d30bb61f941f487a5254619ac37186430c8a18e435e813901fa09042988d391a96336437687271a7e119c229892108fa350c23991fa8a63145428980d30bb61f941f487a5254619ac37186430c8a04e42988d890e4e368449085811b4d14c606987e507d2090428a851325e6176c3d292a30cd61b8c32086430c8a04e435e86390fde248423e875f104e10ec1cd88c10e7a14c2460cd831b36163c5b14531918e16042988cee904f034c2ed87e507d21e94951866b0a261b8c321864502724bcc32086390fde24843af851508fa090407e86bd0d8e141406f92a50d6a1df41cd88270e7a2302413ccc91b06347c6cd8827178123064608531118f35fc2c18b54918333bc6498cd519ca2e54413c09b104d1fbe06983e90fca176c3e9c7270f4914c63768473246113563768ce48483) (ReplayFast.packedGroup 6 0x29040154a33831a063c5188a33005552e6a5c84c70986372aa5ccdd309923ca2a5bc18d031e52d64fe89ff0055272651989c9018a38042648db2a96712b4a56d4ad043a085c73f54ad9d36083c76354a9831a063c6ed94a90056073c74f8245295952c63b687a8a95b0ecc1e28275147952a61d983c504ea52a47658ddb031e11242258f311e9200cc345805b29623a7c1228661041e4c9ca568840a96318d40f654ad8df64c540fd93cf1c2552a62de818d0b56063c0e8802b089218d427494a91bb652b40f68e9ea95b112479886350d32091451984c51eba52b47b694af895e1ad2a56c21d13fd52a6a5694a89f6f08747db54ad848e2902a55c21d1fce230aa54c6352952092452054a983da36f2513c18d031e289c511802aa94f091c6de4ff98aba3fe49e554a5862a07aaa51c44f089615d288bc1d303a20aba096c12d222d52869448043196d527e18c81f0a83b08cc15a47338b8a5072391c7230e66192a1cfc40b0dda496a12bc5b50b5e15da128c257073e0942a4ec1b512b9526e4ac81b513014f462f187e10e4e14ba994c3ed012e4a32297c3f50f49034e069932901a6304c29793d0a86b17a4a1a4cb78bd232da9e8d3d11aa5515608f8320a7b70f4415f94548f574f6c3d55499a50a0c1a0f8c67303e12ede2f48bb6a92f106415bc74f0c061ea2159c2b707720acaa3ac121103d50de1f694748a5f034c60994370a5d522e15e9455844a094aa1bc1ad1aa550a63e3861a8a5f034c2978d52a7b712d49ed53f18a36224a297cbb50a5e1774a198d88996b00ac32284bc906f13248e445c382421522297c8371826170c297861b0fc2177430a85af27e232d43e394550bfa1e141ff8189196635e46c384b50d9617443ce892f127a224c2ab87b2a7e3177405a93f1169514be65985130bba50dc09087ed0a0a51549ea85fd0f0a06246bf8d790a36172c25a8895114e14bc3728d870f9650a2297c5dd07ea4a243f080970a5d51562ee94550fc224846c154559b0617749ea8921270a1f1c28986e5286e04843f68cb31afe361ca14c5cd0bfa1e140c49429083e344c6bc886d0d9612d449791c30a52224aa14c5cd1a2621b449a893b10ee2284a148c78a86f03740cf53f1823a04849f8542b88321e9a2e1c3990b854f562ee9266976f047c65b45c381a6304c41b8bb70b854b8605a9288a4af1f8430d4cb787ea492a5dbcd530fc2344c0d685db06d60e4ca198921176e0fd45da4bb7a5461e94363870b1b0634e40a28bb701f2492c5da4bb785ae0f3c180887310fe22d439e8c7d176e32dc1619289012e50aa14cc0c50dda0a622e1c39301a6304c41b85c31aa617741b5943324ae1b1c6598d870d9635e428980b5156d495e64f83ff1b0e32cc6898d3918f2362416b82c303b21f2c213889f10b621d412b82fd012e03e45a54d8b816a067a2e1d3d51aa50caea269436849b21fc43940d3906e304ca2a824d0fce034c30d43058dda495c3db424da92e0f9c1cd81890342093421d8433118a1f1c3ee87e307f2104469c8cb31b0a31e46bf8d871b12362c67285f10b860f7c11282bd288235e437287ab0d9624bc8c1893d111e0cac3d9424d99660aec0d0824d012e4a240ce92b3023e31e4a458d13044a0f5c0ec8d7f1b0e35e43658711049e4df4a1b424d860a492c2f481892916102412683df1b0d0936a45822518f2492c2f385e9033a0aec1cd824d1a26361c6bc80ad0f061b2c87382d525c20c6c39681ec849b522c11282bb03420764126885f126e35fc6c38d790e2250da182c0f9023e361463c8d1329160f5c1128304a9170b3c6724305857606840ec824d10ba217c43b89371afe170c18282d71a72103c945948f0f8e21b46c3430585fa0c141b787111a72522c6c354979b0a06bc5da54958d3a081aa49c2bd2855524629080f6a91f0e6ca46c7e3086d522e3f1928aa9130fa43f2928aa88b0e6ca22548787d24a8aa35c5fd081a1cf4a35548587c60e5421b548380ce0812a40c40d0bfa1ed2a3fc6010c2d51f643b82fea8f7104c3ec8436a8f3180c3e1547788220b3c2195475823e0672a39c66f03d950ee208943aa8df0f7492c8711105624eca1b5173844a439a082c5dd020a502a383c70722e551ae0a287b7249e06a2a05c7df2815515660994550fce36140d98b54a8af223c42c824ea8ab31e441b945719660f9ca2a82bb057a10e42088ce4a8ab304c5aa81b328ae0f9c2b28d85060634e412085dd0c32101409f8ce50bd608940fa80c528a951a61cb8436a8cf42a48a8946380d60812a15c3d705ae0dbc0ec82fd2856095aa2bd45716a9516e33781eaa8af515c60954598ea21ea2a2bc1ab17694e660fa88549b171e143c18d8a90ab10140c4885710aa220c4349398a8ab0a4c0d49453906a21aa177c2ef0331513694282fea893175c490544587ce10daa20c0b5256550ee1679276a86f1b2c2e8879ea86b0fd495154338c021f6c30b54318ba21eaaa17c3f5034150ae43b885ca82b216c43a9414847b0ea411e82fea8530f441bc81d90e22109c1d282fea84f1da42bc54218e224b92a0ec4b509a1505e2ff8618a82b094c1d48300a8271f8409c540d84024dbaa04c4010f6550161bc9330918b103c462540187363a4a436c3db0e221e6a41bcc1310da20dc6a953fd87e202cc0ce8111023a4d042d380710056))))) (q (q (q (ReplayFast.packedGroup 6 0x1ec06941c7831a16cc2dc834f02ca51442b9409988ee3bac016818d013205740ad8327069e0d4c7598efb12e64e440e38c911dee2a8a4b9c5b90b6615cc2258efb0d02154c0c6818f27fe00ac0e78e830caa084c0fe92ff00a64ee46fc93cf03f102660c6818f1cb23c044a88449013200ac0e88eb292a306342d585b9031e3b7c09e8e2d0a9214dc0b6897912ee00aa09ec18d031616ac2dc8131209204ba04cce5900ae11dc7758681005a3c049ff8dc5078a06341d9818f08924bac015826f1d0600c432a82130132257c25093771dc5026602b81c9031625cc4a889a7145a276404c813d027e49929ffc4870932126c76f8ee7274b19b454f4f0188ee3bac7808eb325334a649c8c49903c94a660e3868119221aac77bcef711f9071e10981c69e033c04771869f0b6616e4908d3e30aee4ada780ce591dd619fc249827d11663bde9508041007a3b7c4518e2c9ae718e43714cb9834e2ba2648c6530caa3b7c0268e82954719f43554a9f89ae11aa275c5bd0b56312223bcdc5005a16f40c685ab031e11dc275802b08923b7c6488ee709c613142248edf0c86198c2d585b915461b7c3d08ef70a8e14d454f4aa39dce16cc2d58f010c2618245514c9188ee2e340168c778cc652ba624c4e30dc513ae23b8b8d005a198c2758ee3094e1ad2275c477171a00b433184eb1b8a073c741803103a23acc1d983c504de11dc01686631866229462482111db631dc76f93350ee23bda63bc5ab0b7212b43b894252872152a624c5bd031616ac4fe89951416026c25684af09c6283a619c1d11d66016c34581cf1d06063437d932f04fa4f2c23c8e591df6154c0b28353064e3b6c108881c971b06340c793fe8e8f1d1ca588708939313e46fc480b8c1236521a2c3451dc5200e1e283bb031e1a3434982b1019911de020802d1dbe00f47168dc50b5616e429b854908ee3b9c99684c5092a01e46b944778cc616cc2dc84af0d6a1a443478ee31df615cc245855d1af50d1677384f31bf103ee1978c48805b11dc01680fb03cb010476f40fb805a3714777847701f6092c0e3c03f1d0503ee2d585bd08a213a40168dc51dde132423b83b3078a09d40c58b8d007a064c716402d88ee0ecc1e282750b7a16ac1a28ddb008213a4798803f294e272403c8f49005a384c06b8f5d098a1224657402d9e9200fc74f8661038e00f47228441005a062c04180550326027403b880310162bb43f5884901f607924e4c477139201e426f4a2780f201a24e4c34508ee00fc74f94a700823cc46ed8f7f144e494c4e4884510e231dc7b684971eba30cc06b8e1298ef0d1423b803f1d3e376c5138f7f288e2722063c169018d289e1e283bb041e08747658f6d0d26082425383250569272663b8f6d094e034a41cc67b2531196e1c693ea868b11dc1d983c504ea20e403c85ab008200f42de84e9144e09241a284c919224e4426f8e38868b16e42d58041007a1524124802d139238d41a294b9195e32e42c7807716550d1632d824909be3c944258f2d068a079490882fb1e0a1dc479c4345908a201c06b83451c01212e32d821d0cfe124c42540a1810602829c8c5bd0b56114424584e9195d32fe97181e09923062c65f4a27805a16f42d58041007e00f42748dcb294e36f46db8a271bae3244a5c8db71b9616ac2dc85490a6e32e2648cdb71b9616ac2dc84af25ba373c2a4848b0a6e35fa513c21d1186212496f93a48f2b13243ca490d921a4b7c22c483987660f1413a8477077620e415a85bd0b56010401f84e9294e035ca5c8cbc9393010401f8e8a921f0d3c9c8483987660f1413a84771392289ca5388391b7a243c10e820f1bae4c046e0490f8cb6010435b802d264e211448588710d9e52e406b8c331b6520e62d585bd08ee010427483b3078a09d44e48a270d6e529c41c890f0cb60784422890b10e250f436794b91866035c7004c3385160b1a487c04129523a2a41cc041121e3a2c2648c91050e20e473f490f80820874107890f09923cb49808eba921f083c32d803d0d6e00b40c58b8d0d9e243c3fd80771072079459580ff1c51289ea5385bd0b56377c751804109d23cd42648c33043a083c51354a9899230ca65fc1931719289e76793011ee1272601f8476907332442d983bb04121a743e286ed197d11de1d983c504ea52f441c83b3078a09d40c683bb031e52a4a5f94a708ee0ac40e894ba88ef529c0c6818f144e27247bf82871d96074423b49c9944e063c066818d031e531c0e8802b08922722a53d4c9294e376aa5fd4a910720ecc1e282750b7a06341dd85ab031e13a4224802b03a20ac4a6194c7144e5324a5f8ddaa99309141248e9ea98f531c14582851d9d531e2de85b30b5616e46fa94c5850e385aa61c18f019952a641c83b3078a09d42de818d077616ac0c78eef1b8a3bcc74194c5049613a4224802b03a20ac47598a27052203346fc483987660f1413a85bd031a16ac0c794a91dde3714a618e830496531427384e9089200ac0e88eb30c7e18dc4fe821310723baaa62ce83049606340c78a33098e13247738edf089200ac31b84ab08d5530e1d983c504ea52f2a60cebb050a3802a5fcdc11b6636f41428247144d52f60c6818f297d52a6a5483b3078a09d40c6818f297a091c1248dbd297f07b40e78635005552f61d983c504ea06340c78a3d2977) (ReplayFast.packedGroup 6 0x266c4c98957044209bc0d88f0d03de0e244d249e1831a062c2d981931c7a04c409786e9249a071a4d5c08703a23bdc016818d031e28cc337803f03de2e3401593eb089649344d589e1098a4bfa4f0c44b148926ae2de85ab09c6062c4d589e1035a29d2519c099010e200c41c85bd0b56074477b84e3005a0f141d9826f1466291c34f80792599291e2de85ab09c6291a541cf2d043a3a2a523d2ff148a131403c8caf0912125c7a24a45a5323c92519c18d031e00ac31a86430dc520e611d899d107228ca4cec03f297920e60e88ef7144e20e424b8dd7048a3a6a41cc1d11dee289c0c685b30b72063c522899d08961a7c015803d1072091474d8ea30cf62d441108e8728a2484241ccdbd1bae377c6db821d1071291623892ff048a13c47514a339ba609140044a27a93e372a511c69324c125d603e86b490f70e4c0ab875706c5200e043869327d616ac0e8818d0b66063c401807900fa00ac30a887b109321240e3c975036e071a4bac84913ae24fe0d78a8290f70ecc1dd887a9093062c4c989b7036a2692401c0870d2649840164087810e3244043893f07660f144ba826f0132200ca568849144626745194a23894201a2424c08701323d8c4ba83b3078a09bc49f8803295a16f42d584e3288e06340c78849133a289c03494a90055257e0c5895e933b16f42d985ab0b72373c12292b09093062ca5b803d144e38e49e78dce9007200c043c3b3078a25d41378f63013200b41dd82af148a021ca638b25295a26741228a2309d6212496f8a3312265302519c041296d288e70682851d8d267673f82851bdd021e04c8a4507760f14157893f076625d4137818b146618fc511899d048a026c7478a47010e4cb2519cf63013229141dd83c5055e24fc1d9897504de16f40c685ab031e3bdc2718a93288e121c0158a33295a30a41228e8b092e3a6a519c5bd0b6616ac2dc8a3325b6312277bc18d031e1124020802a95273d8c04c8a4507760f14157893f076625d413785bd031a16cc2d585b9031e138ca23802b152652b477b84a71893312475f4ef7a95a16f42d985ab0b724b6c77b8c49841e4ac2549c079188129161dd83c5055e24fc4ba8f630132373c6e08db31b7a083c142844b031a063c5198a01005528ce2de85ab0082138c03c8c410a0e310a49fcf6329622a4c1dd83c529620abc2de8c49076625d41378f63013216ac49f8a4509c63ce42628a33296a091403c8cae946752ec5194a4587760f14157893f031a063c0208b8d0056191452286f7298d52ee12294b589e637ba522ca452966280249fc18d031e122479c8041171a00ac32286f7298e288c122893ea96331244ba8f630132324440194b5296212442448f2ca96352c4a5cc07901a552c60c6818f296200aaa5ac18d031e0104015848f2963034ca5694a9831601f44afc95f132a06ac4e04803805a0ecc1e2897504de198c40193e5265a12b435a4c91878a0eec6484c4987660f144ba826f005a16f42d584490c6a190c624549f848a3a2a79cc4f31c012a4e2798db292eb3d8c0c7818d25d616f42d584e3039e00fc0159447013200b44ba8dcb0912034c03e818b0b6616ac30a860b135f26144db81ab13e125d60c7818d039e00fc01592eb0cde25d475d803f031616ac2dc8a93087a3ce40f783131c6a153c0c98539135d2a4e1d983bb08663c1410a841f141125d60c584c5091226ac4f08a9300fa06ac4ba544788960ecc0c583bb1b9e3c9426289ab13c2064c0d581ad1c7225d453a818308654ffe0e7803f00553d8e7618dd3013206340c585ab0b72063c9ff8217041e08547ac80091e1a073c975803f11de10f40158f291c7a3d8c2a7853b032626ba9ffc02d031a062c1dd818f27fe073c337803f005607bc4cb89c3035606b44b0927714114ffe6e98099078a06341d9818f04de002412294b5031600f471e93cf83262dea9c8c6f30ee61ea29bbc2f718554bfe6e784f11bbd4a662788f34a4cb1c6c3d250498e361c22405c4c510153e1e13786e49e031dac2bb4efb8cc60f042dc86bd0c961dc43b587089def3b0c75d8e7f098a0914657449f8d22127a6e2cecf1d7e13e46fa4c918562530a619ccab171606bc5ee4a2d8092527a4ecc68d0de525e629a8a1492ef062c5dd8c19035e3652275c21d1f0d1376025938088ef06340c580490261079635e9346813311dc77580991db6371401683c50766079426e81cf03a209bc7418eb30062195410f868112ee282c35589fd11fa23ec04d92a11866116477184a11dbd137604c84eb1db60ecc1dd843309b913ae23b8eeb005a034c0f2c49903ca4ffa26ec17b031a063c03e81c700f200aa0e3c18b12ae25740d68970813311dc7758dc5005a06340c5818f0132071c9ff84dd1df6060472c84eb2792060c7598e2d032625dc015844b1366157c77149778316073c4ca897384263a0a275c4771dd6026401681c727fe06040c685b30b72063ca5185750056073c1d983c504de191431b802d01a6128425284ea89bb3bac0c6818b0b6616e40c7873b09ba05fc7168193072605942b9844b0056073c0e88e831d66084c4ca44dd9dd606340c78e5912e600ac0e781d11d063acc32a821309b925ce0b3844908963b7c77180591ff2060c29b8e2c838f026423b8eeb0b6616e494c8eb327c6071c2bb8973090e124c4798ee292e7)) (q (ReplayFast.packedGroup 6 0x291433186b50ee21dcc31c87a50dc12916a5680d31dd63acc6ed848d1c25013e06e80e10132018c030807301ae071c1b585ab0b7219bc21e81ef0a9e013a075c1931971013e04c804f027616cc2dc857508ee072417480eb1c0a3c9471c8dcf01063fca075c0eb146638d2075c55f031605b40758a4515f539062dc85ab0a9216cc09d857516ba376c0758e139e8a084c7474ddb9d16084c7964b5d9c82084c712465b84ca51ca23bc5b90b5615242d9813b0aea3afc75d8e2901d7157c29b816d16b900b66ed8f5d005a11dc74f84af1eda03ac10e80e11ddd03ae0168ddb1eba12947a484af1eda384c79884771d3e1984243944b005a376c7ae84a51e9212bc7b68e131e6211dc74f86610072121c0c6818b28be44942938e45007a04dc17480ea88ef00fc6ed8f5d005a11dc2578f6c88ef073c7098f31005a376c7ae818d0b6616ac2dc818f094a3d247658f830a8e14d479a847700ea05f40158e6f2946196a79acddb1eba00b47658e131e6212947a4867f0ca6073c243818d07660f040c78e45006e4494452932f04fa39bc02f802b0c6a07bc18f8f1583020e340ad4ecb805a376c7ae84a51e9219fc7098f310ca6121c21e8f151fca391422d923f043215742af8ecb1f12503c7374e13805a376c2558f5c805b00b479a805d1c253cd60168f3500be39ba79ac0c11e723b2c79a8f31005a00446ed8f5d078a0ecc1dd80dd01c23bbc1578275050a248c0d394a717b53ce6030802c9e6b034c016806309163d22016cddb1eba0374070802c9bb748447098f751efe3ce46ed80470942018c79a5299831a063c0e8806f00553dfe7bf85050b5616f42708f391bb60f141d9818b031e00ec06d8271017d484679c80cf1bb53dfe79c8ddb019e3ce46ed818f008a06347bf81cf0056112c9084f7f80c63d2402e8f7ea4233dd47094f7f89e6384a79ccf391c26025c02e80d500593d8e0c6818f27fd3ce60c6818f1ec63b2c27a84f31efe3d24225869700c64b342538f6d00f200ac0e78e9f1e72084c4af4f63812e018401692a71ec5449e035834f04093dd62798f489ec713d47bf4b81970207bc189854a9e7301dc03e8f35971a4b325ead31108b12e1e6348b87035a2f5277dc5d507c21e72751c1c700c625826efce0d09223812549cb15152536de6db84f51b97383424b8e009b6f3dc424b8f34996306340c780d300f201f4648802a935326a4069807300fa3bdc648c18b16f72dec4d18953037a26d24d4c5bd031a062c2d5818f09c6034c039807900fa21240158b7b135214244da4b7b96f631264b681ab13a52dee0db949a8c4701bc3114b1589ea13cc7a64a9fa7c615da549c5bd0b6616ac2dc8e091c2e13c47024a839c1a085c6fa4a759c1a20e47ac4a49850e3362523c01d003e1a3477d486f850e21bc47c4a27a24e23ea507c49301a528061af821513fb0cb461f400f801e04324f0c7a50dc90b1e12482c693571d3c2b94099805a021c0e380989337034c4b0c99b093225824cdcf2509263cb24b0c48b1e891cd631a86370055071e336804109562a7a04cc7351356021c04c83c50766071c0e781d104de52b44fe8a2712c2091406b81d11b820eec88b8db3050a28024b0c18b132a18fc0e78dbd0136283c28892cd13c2282a0e3c73501320f141d981c7007e09bc4b0899b144e01e44f3c49901a5266e0c58bc916f606ac03b8b1492c3071c01f873513560264a5c84991505196e2af8ab0838f1cd404c818f031a00ac5108217044218d42258b8d1356021c01683c507660eec4cd89610a2a01f413781ef148e291432d8433038d196e2d585b9087a0c4c2a3865b263e14dc0d789e68cb7196c7144a459b963c140c983131c69266e10b8221171a01fc0698a4503de29242468ebb13363c12524cebf13363c22522c21d150627862468e8e93370e2c9f549618c8618d428886e28e6b258477b873492c326ac6eb8099078a0ecc0e7801503a209bc74d94ad048a52da39ac9ab1bae021c04c802d078a06341d9818b031e278406b8e0d12c21cd4523826f1d3629141228e41133600f40154a47831a062c0c7803f137a00aa522d4ad1d361a6410d80c71e221f047354735831a063c0c98e41007a00ac22586351e8a00f435e8f2d031a062c2d585b9148a01fc098812f0a22151c39a86de948b01f4519c48b01a525864d58dd7010e035c706802d078a06341dd818f1466064c720803d171a00ac9f089c3055e069c0d593eb1cd625840ab9242946726ac6eb8099078a06341d9818b031e265c015803f04de3a6c1228b7a93c326ac6eb8099005a278452283c507760ad45194a4581ae021a519c9ab1ee2021c06b86231c1a13e47a249e19ee23cb41e2818d077616ac2dc818f1d8e0ac414389e1295a0854337803f03de3c44015843d06263dd42a78e410a7629224f0c18d0316063c5be8a03005600f40c98e409357021c04c802d078a0ecc1dd8663095e1ad431c868d0d262e34158803f01ae09bca6386e1188e0f141dd82b119260ecc1dd82c319c2200e3f18438810f021c401854301c520e62798f449007200c04381d1013206340c788391356374c7ac89e10896188c015827b007e002410e84eb196221124f0c80313563d6404381d11dee3ca46e9809910720f140c683b30316063c7a0848d01a601e403e8b8d00564fac31a89e1132e) (q (ReplayFast.packedGroup 6 0x26da49fc93f134927864d981ad14fd26762d589a9270a27b24cdc04f133a3c22043c18d031e017c04c803b101a021c4b981d1281e3bdc015844b1336112c02f818d0b6616e42b9815c933701f44cd408780be026401d818d13c205740ad807f0eae021a4f0c05f013200ec39a8b8d12e926a60c589d7132606ec4f8499d8b7a16cc2d585b91dc6026410d880d256125de72a82150422396423b8e5091db3afc10a8ee290733a6c1088ec6827b04f410f82191cfd04f674382131d6d03ae11082171d6d013e2d985b9009e0604075813d03a24f8c77b8577107201f4479899a90731a4c1c993ea827b013c0c085b30b7204f441c8f01125520e6075813d08963d8c027897311da20e403e80e101a6125424c8f5891db03ac0278181030616cc2d585b90cda0104250857b171a152c24187650aed20e66ed8eba827b03ac09e87c5819e035404c413d81d6013c09e807d00ee2e34930413d81d6013c0c0818302ce04f4243807b0f8a071c41c865b101a026241cc5bd0b6616ac2dc88391ca237bc74d92b11c4a39fc07381a70abe1a0447648398b7216ac2a485b30aea373c41c8ec71caa3afc714867f01ce401241cce1316ba084c6ed8e6b0a6e069c2af8c1c8f8b06340c784b125d620e209ec04f030216cc2dc857501d606340c7813d01a625840e392eb0186384c2478a7481d7013c03a80d3009e060403a805d00c2018c0758011030616ac2dc8ea312c220e49ef843d0a9504f67638a0f1d7d03ae2d985b90aea0f141dd83c1148e1dac15c836901d6371409e8e051ea63d3414883390ac2335a09ec3bb0b661f142de85ab0b7204f47c98e170672159c0d38bfa827b13e470d855f0672335c3768d4481d737a44bb8e62809f013c075813d00ba0184031805f1caa39646f48e63042e278209ec0eb009e063404c803b00fe2e3406e880d133a12b409e89a902ba056c1a98086935316e42d585490b6618547338e5f1c42182c98f499d92e61f047288e59043a39aa406c26d133903ae027818d08ee2034728805f02ba056c1a980db0aa60c9c7548dbd01d63a6c070800913521af452286970936034c25086f31d161ebca018912948b16cc2dc8572935316cc02f818d02b6036c2d5861500120e4464880d51dee36dc4d4480d901a013c02e806100c6017c6f48e551cc6084c4f0ce6b148e25de27c8e70901b013c2d985b901d620344f08a4506a625dc2b94849890e01e46ef87350dc60b444248cb092ef013c075880d13c229141a780db08ee25dc586807f01a603840208a75092a376a586c2131bae16f40c585b30b56129425084e30c2a29d46ed84c50c162ee460b81ab16ad25de763897701a6038424d8ec292ef37042de85b30b56129425084e31d86185475d84c512ed29162d985b91cd6084c54f8e5493c306342d985b902b639ac1098e5527c62a542be480d831a057473582131caa4ad40e88ef71cbe4a9c7388e63091a034c4f082a31019278603c8b8c901b13e46f440eb831a1dac075892b02ba398c73b85b30b561dcc73d86170c1a15746d14477807e196a075c5b30b72021c1a28572810f16cc2dc84a70ae5013e02780870c6218e4008804100f2034c35a92cd12c1021e0278087002200ec04c80eb01c216cc2d5861481d7004401d8099007a01042de85ab00f2034c07080d509c605c4406847701d638f2406c6630dc503ae0b4818b1ba603ac70444779b96069c588850b16190d16331880c810f013c008803b013200f401f80410b7a16ac070807905a20b3427180870c5e1b7c23b813b07760f043b887650e520d141ce447782760ecc1dd85ab07820c8c3d2839d0ed21dcc1a2c3690d3e266a043c04f007a00fc020801102760ecc1dd83c104124984043866b06460e741b4875706ce390423b4087802a005c1d985ab078216e432586df0e361e943b48708809f013c522808701aa0d1403f80db171a377c4f0818f031a16ac71a802b0b66383271ac5b30b5618544244735831a063c39a4e0d8c2a32424f0c13b0b6616e416782d1086208244f08e0d265a12842ba80c327c229d458a8dce9c1b0ecc2d586e50dc619ac3d24ddf831a063c3218645005527862de83b30b5612b4271877113c120e641c8a751b9e13cc7098ebe9b9f38341098df4907316cc2de85ab0b720024a5a92b0868b018c030808701aa291402785bd0b6616ac2dc8073068a20e400492b11d361244069483994ea034c6ef88390426124475f4a759d86084c7ac4345876616cc1dd85ab0cc6291c3b586b50f8a1dc43b986390c2a1e9437082d1068a3da44a8c60d26250d160c581710c162412043ca45009e373c043805d00c2018c4b98345027616cc2dc8575027a11dc10780c2868b291c031805d1c69021e6e78a45009e04ec2d985b900fe021c067834512e6129c2ba813d08ee030c1078950868b2e3409d83c5031a16cc1dd85b9031e07449f1820900560ad422586430afa030c1a2821d272229d26e7ca45009e38e403f8ef703a2373a71cc13b0b6616e402e806100c625cc523876b0afa030c71a820f1d862c546fa4e359dce2c546fc4973a95a25ca6e7c4ad296625ce77589731d652916027866f0cb629140f64a83950637e265cc6950ded2bee2a593de948b09b49a18098809f071c06e80e1013201cc0308063148a19bc0f78313009d29161d985ab2692) (ReplayFast.packedGroup 6 0x134274dc5df09c13a5e10f91449d1f061c4144e8b9cde1fd41b14e878b6e16a42a44af989922be273fc317196d1b0e2fc86c29cf7242c47f4e7782a65032136c26d034939ae94d843486130fac1848e6a9ce31a6437a4e6f85b60d7a735c25d0795399e497893d1049398e7918f7b043e3aba72fc661248d058602f81609cab220c1a04e45856a0abc34c8e4180c24faa71ec4870d5538e692794809a7714d48e44ceb99d607d469d4e35a92a11b4102806b0af138a61ea879a9c431cbc70dc127064115a627c856897f70fac5fd831a9c2f1bc49864e138d1a192a087c5f926e1042e54a85788007043c001810a9c1b07546e04e09899246fa702c13b06c538062d193c48e5b0fac0f3872d063937f628e8d0a9bf3063416e926a83af075c18d4df58dfe021a6f7c06b041137a694e86ce9963177c6584ddf8c5e507a6edc3bf07620f143dc4dd7877e0ec418e4dd3822600aa6e7c5cd0f3d0b7e16f8708810f021c6074dcb863a0c7c02481ec9b8b2b54568864a9b830b740154dbd8e5a1dea6dbc2b11b6e0ad23dcd2750f720f2a6dbc06727d535169cb84b0997301841024cb5817a2f0a658c45d09c13246378864a896f08c425b4c4590be4f6a620c04520751fbe1f687ee983b049c2a64c1788ba15325fdc3bf04ed2f3e3a587550c952ee61f6924a89fb101427e4b8d93924ff2086c03502192df62578e9692bf1a2c4af4b5d889a32d211ec3d704792d4624b8b508aab125c2aa49978932265a5abc67b1f7922c632f88b0962f0fa4a4745c38a3a170a399c5090e652c5602c9082962300e47dc4037806e4492587c053262908ae0e5822a93e317f44f84825880e20923e8c3ef0fa120f601c883c961b016c8d94a938ce65292436c5cd10d92a0e1f4947a8adf1a5c2b74a7f80be490a53ac3f126811fbe2f187ee8faf176c3eb4a47842e43e2467c059119d29161f381a092470134491452f8bd214ba479c4ad261501be03788f29033013440c4a1b84e64f5c13749f1881a1eca412c5f51049278630084170f5127260599436938702d4a3a400f810600bc00749b7896a172c2d049a98b4616b44d2c72f276d1f46394873e8e8b179c0d146dd8dba20521a1c74d27ed0d061a183a506810e8e1d183a11129043629c82fb0219066e021819b27ce1d12255d2a110861f4204ac4ab0129267601c866128bd265e10c937e92ef017c076817d02c1257e13e93bf03b923b634b86f291630bec0f147c5a8da07ea39ac32d03f90f06329849911610eee0d38bca805b1cd4027802d078a062c1dd895f12ee018c0308071055e1f142288961078223b4a638b1716fa06ac5e547c587760f14016895f12ee0184157807100be018c02787c5038e3b7c7008ebb1cbe0a140b88b168f8b16cc2dc857507760f14157804f132e3d043e28e670abe31124cbc02d091e126c7028f45078213d47a64977890e25dc04c8b8d01ba4f5c96689971e82125479249978916123c794495f809e16cc2d5899d0132037430a80d312ee06340c5818f00fa257c0158997138606bc50d499d878a16cc1dd85b900c601cc030805f00e20abc2ba8c41179e396472a82851bd123b603188ec933702dc36f4977802200ec04c47c58f8a3b9a4b9c68b00b61bec86e493f88422a22476cee31de601744e44747803e4d421e0c01d003e198c35e868d0c961bcc2d983bb078216e43a344a989524e92424c1bb036a2ba241cc1af15e909fe330827e901b194c22c47f9893a4e923e2cec3050a382232dc38d0732057a240c045127d013e027802c827b0ce42b08d4281d7013432d40878ff250fa027c48101a6013c51181d100c23bdc9648960809f120406980eb010e11dc027813d10720d143e28ebf091e122c76181c71d751f162d9808708ee03ac027813d107212041a280d30b7a16ac2dc82112562123c2458009038e3a2a240c0eb010e11dc02785b30b56120409e8839095e12b430a85bd0b56036c03e807309c62122240c08700c2121c24085b30b5603844064481809e1f12075c087009e03ac9538f19090223b406989731e1203842788f0c92e7112c03c929891db3c4403081d11dee126478247c580c20ecca3b8079171a0822240d2a70cc61a4c24086b51bfa12bc2538b151e1903ae02780eb1bfa1cd602e87c481d7013c0438477027a3c4433185b30b56038439a8d4101d6121c03982d110191cd678684f51e3103ae06d80e10cc635049f284ad2659021e39a80710e6a018c030805d009e266c0438a8301d623b427c8ecf04323dc2075cf1101d63b6a043c73500c601744cd804f010e37f478484f91e31021e2d980870e6a018c2dc8973095e4984347857d01a6017403089771bea08546fc499b8d7a0eec39a805d078a01841578063010e16cc2dc86f719721a342be899b00e6034a4cdc73500c201745418973038e018c02789771e223c242468f0492ef1cd40318061010e23b44bb8473034e05bc587497387761cd402e83c500c20abc0318011009e038c49f897313362c94549499b9d863c3410a8ee6927f19bc13681ec8e6b0eec02783b3086616cc2d5809900761cd403f848701ba203630a818b196224fc4d44735813200ec39a8b8d101a06340c7899b005607444ba8972933702641dd804f076610cc22580dd00fa034c4cd8473031616ac4ce89e1270a24fe49f81ad036a)))) (q (q (ReplayFast.packedGroup 6 0x480a675c58b198518263048008901710eca51947d059e0b449bc80d501b6186c675880b1f76456c1be8b59165e2d540ec850b0011456e689859116753eee9898d209017470c40591ee99d74de430d947300e21fd48ba8ceb22b645c4405d1d910163f4a675d10b1f76002406190db098a18343ab8ceaa2e345c410882f722d6182469054a388764de406d84e4a9431394a4fc0db087539ae1688e6aa2e347ac1089170a2b7470c108915aa2eb47bc89b821122e9022e29a808a9e13006c78454598a265162735c3e51cd5526e359948d293631e46428c8b0b222c9c5228b89035e2f5aa4dcc79291f162c645548d86061872a3ec3e3276e10daa3dcb27190a16242eb85470a3a3222a39d3b7290951b62eb92d6a8b317649dd8612a23b4474245910ea8970fa439f54478fc214ba928c5d724a150563f19486a65b0db421352438fc6490a94cc4190f7d22c635884b080cf019c9804309881a06a20f5c1e903d6004431793ea84db062c18485a904d9155610b85548adf0fcc94c4523880a4cb2087c40b021d0f1601a88b085cb0b94291406d80da15ba1d9c3c5005a1b1c1d98274a5e3016c97852e98bfa4ba22e0c4030b814e561eb941488fb103423e4b7187e24e52492c13b1249264e032936c92bb0874107916892af255c4c981b912b9255e0d781b312ad04c609880be88bf1cbc22f8b710a95275e0d989d6a87f0c742a2831aa83f0f7c3cd4131804204c24acc1bd12b14bce0da92f2a81b055ca164e2187323882558c5850b162ac2084c1130211500e338846ea7ff106c1e553fd8d3e192a9fbc04708d54f9ea078572a7b308dc36253cf8f3a24c4200889f084d09b61f5831304d94f163178482a77f16d42d3854aa76f0edc1d6831ca6ab03c40984edb839e4eda16ec3e326a9046e00982dd02363b6a9dbc1d304e14e9633786e6a72f1b1c01641098a4204229c8c27308ce1fb43388320a6ff1994334831ca6fb199ca125371a6e22d1c2c38d5ca6e316342bf8b488e470fbc39185c8816302c4015503b8cde48b2084c2dd02110c6613983189c13248c18cc5490632151a5b8c11b0055212642481b503762daa584ce0923b121265e681af16fd20e6424883910922c240dc8b70909306f44244839836620e26e9c66d08cd2f9e01e8dd300fd2f265e48be68eb3105c3ac903aa6c3053c7375351899232ba5c9c3d307a20f545c9534985ba044c07b534380ca019c7374dc187da062c93a8dc107951d1605a8744a5e706cc4b64be7979a2f9c15e8bdc867b0fec19e4bdb88064bca5e4cbdb17960afc5e44bdb85820b0c5ed53418bc629d2996c5f7028a06a2792c71d1e493dc62f08f70a0bf0eb43d44fd19fa2064c82f4295857a0a52991c66b0dc54c7e16892aea62b09d40249322852b089414a48d190ca21fc468531399160df45b2438f871e10ea36bc5ab0dae013a596cbe103562cb2986d27b0f394c2e16b90f8a5ff1bac3d652eb82a608041b24357a7064bd40ce429d86ae0a72972c6630cd61dda2e1c5e30b854b262f181a2841b01ac10652b5844a44d294ec68d283d4136826905f042640fa94dc1d5004e00740ae836885cf0b9c1e552998db21c9439f526b830e06245bb52658cd61ce208ec19d0e2203e497240bb8bce047405d525da4ba2092931d2692661252e397894a9ec705147b14ec7880e3b1a927cc8b03b2332a923d03328b61cfa7c9c40f1f25490e1f487d2a47f0a448a55211879e0c0205dc0bb033d46ce1ea879ca24b148407b83c30b7d1c1634d8704a1f308941eb87f2a1cf0f6c3cf42f1996e528409a424f90b61fcc178824ea1bb36ac77bcef719951b761f986dca1070fcc932507584de1af4759c66f0dbd0a4e1d482d51d660a4a81dc2e306c1403e16b82fe8a47148c3845005880e3b1c39e814326c11c063be87010efd3fce2a4854b0e5611aa7e1c63f0c8a1bca7dcc7110b9a040c9724ec78bea3b1a798c73b1e613b9e38688f695af3b9c56b4f93872210d23e9c5e10fa53e266d686ed19e50ca619482949f0718bc37a4f7f85c20d8a7b6c4431ed9215ea3e88568da3179436848158e4e1de236bc6c7290d1b4636b87250e61052e2f288150f4a1b4436b814a9eeb1a443254f718e4e1cc27b6c05b24c62c327b4c1f301820aba7b1c4070e7a4d844124f5d84de19bc7a44f5984020aba7a9c2e107953d3633481ee9e9300fc0f7429b8dd64c1214bc29b074e0a5a7a2c75702ae3ce648a86230af13cd6334816a9e631c2c3bc4f2d8baa041ca104f298e9a1ad257bc04d15ed3c96395864a9e3301140df4f118b5e138a09cc3ef027139fe022804306351c661f78e7f086d1c561f783972919188638c86210e293c361e8824e99231bbc648425387a2094a784c01102613aa61f68ea89e0b3b6c01f831a907b121c41e4ea9823e3aa4a1b4f01899e4d4ca184ef78d963652779c23301564b1a777c4a723a93bae33586e09dcf2a043e58ad89dc7074c0e882b09dbf460c870824b1f8520c6418833a9db70c6c74f81ec9d9f4df412a4ecb8cde1b82763c73d0f6d3b0e3c693d89d7f18e43704ebb856a0abc75bc69927d539fe73f852e9d6707cc1af4ea99d3e41d418d4ea3882e516274fc31b0ce60c7a1d5c8350755372e18e866f1b950c162fc83049173403c1258ff490c300f4098459f84a6439c430859f1172) (q (ReplayFast.packedGroup 6 0x1254245853522020184031916504224462880d2db2232487410d80e1234543d62ec943296ab0c043b38b549fab199c331876728b12d562298c810b1616046458c890bb22482180c1db0cce19a43b1849509162d546428e2106012d56334880b03b604b4260837316aa34fc71088b496ab1d9c3b1876b0d6619a433186671016066c6c381db025a13041bf87570ea20b6c18e8e6b16aa1f2c6d08e2116d12d5688e9221043603848d3437586e60dd459348b598be0dfc5a144c198d635847108b4d06ee34cc3ab85891acd04b645a87670ec61dac33186670d6619a4405819b1b0e51f40ed873b1aa604b46bf8d3b294a1f2c6c294a31b12526c2c18b5528aa2ed41fd8d3b0f963624300851b0b9a0f5419080f90a6a47ac2608d790ab7176430b44c1830e1e0c36584c1099232cc0cc872d10420b5443f88930ab60cfa69dcd3b23e522d63b1876b0ece1acc333868f116a52d4a5448b5a3921b46245948e86032c9ca3d8591191504b633381db025a1d8c3b58669064204ac71086b30602471c368848b049a4742180c66703b604b43b1876b0cd20c840958e210ece198c359880b0336361c8ee8301296a1b42180c3010da32d540db8bb48603122c8ea824d80c601fa0edc7670ec6199c40581db1a12315418088b50da2093245ac54d06fe2cec0908b9f03763df469046d18ec6199c18094730d66076c689880b0ece1dac33486630336361c8ee94b5092a47bc8f090f501ba34642ef84e88603076c62a880b1a121d9c3b1876b0d6619a433186670336361c68e86d1060214d48ee43019a3a0c0468946d18d66076c6898c5510163424126830186e633fc3ab85811a3d093635981db2472344a0edc7670ec61dac35986690cc6199c405819b1b0e193439d83db0da231e46a9837903b635fc38891c723e614dc3e58d8929461d443a78d3905ae0c04439887f116a157c49591d083b70de41ed873b0a4e153407c8fd5238e44048f981db0f9e1f2ca2f8d89294622ac3a892d31a72166c16b81430602093445a4fd58a4e0de4a5d94a70f22440c0ed933511564b4c7ea8593037a165a7eac54d1faa161c5aa812103762ed2a53c37923de1f3c7eacf7d1b091b463b387630ed61acc33486630cce202c0cd8d870da252b4a598fd52976529ca5c90fd092a07648ec8cad01ba52daa53c7670ed619a433186670ec61acc405819b1b0e52ec3478791294e1d9c405836f05ee34cc3ab911ca977477417b910f0f22442a7eacfd529730dbc69987571ace16147be8d6c9fab51cc7ea8d590bbe3a6c06e84e8a96752b43b1876b0cce0de4a5487670ec61dac33186b30cd2199c405819b1b0e52b41bc868f296a52caa5bc0e102d552d63b387630ed6198c35986690cce202c0cd8d870d1e1e448e1848b2606473aa56c7630cce1d9c3b586b30cd2198c405819b1b0e1a3c63594ad296a317c1b694b30f9e3df464554b5901631ac3b387630ed61acc33486630cce066c6c3868f0eae1d4464787cb223a0bdca59d1c923de529e24594a6a23b199c334892b223952b64058c6b0cce1d8c2a687670ed61acc33486630336361c39d923906da0dec62f8b270eae1d440908c89191e2e242fa87cb0ad649eca0452398cce1dac3b194a88da31d9c3b1876b0d6619a433186671016066c6c386d118d63214388923918be0db4a54d1c7091652b291cc7570b023222368c7670ec61dac35986690cc6199c405819b1b0e1a3c36892391ac21c44a54836f1a661d5ca58c5811acd52a624594a8a4731d9c3b1876b0cc6199c40586b30cd2066c6c386d10d1e0de424594ad294e47bc8e787cb12561d3c91c54ad8ec61dac359868f29534c0c8e854a78f22523e98191d48da31b446b0837928fb471c8eed1c90f22470a87ac7910992478406e8fd69fab47ac8e384950992477406e8fd48da31c448e3858106f20dbc6b387571a65066ea1a87d11ee215bc39f86d10e62176c0cd8d6d19d7354c2c58d60833733ac63c8bb51a2635fc6598d7906f2041c0ec809b207e066c7d94ceb99d6523c6424ceb99d60de4a3e8d2099d743d4675924f28fb162c68e50f5a202440c87a85350c1a3672927d24f1a4133ae0ec8ceb249d39ae1d683af0aa201bc1af4d878ece1d8c3b586b30cce202c6b78e6b1b0e3234a3e8d9f0b1616046d58da50eae1d3c6a483731b0e199c331807128b2186c6cb80d708a649f496d91bd202a528627c91c4a8fb15340908bc51efa06ec6d54ef7835a3092735cd8716ce16442c4858f1b563694a368d9e9017198c35987630ece202ca258d87289630046d58e6b1b3e16445b38a45184a06bc5e24e6ba89630042c58daa9017199c33186690ed61d9c405947d2942300473593790876036c272858b1ded52863b3876b0d6619a4331866710164de47358cb30d9652846bc54a58afe1f24a51cd890e9e360aa4dc7511a7151f640586670cc619a435986370c6a1dac3b1876729464de4a4d947d0c363672a51c80b0cce198c33486b30c6e18d43b587630ece526ca3e8d7f0b222d82a3ec54d007a01fc00d843b01b651f409792c987ce4b22a4dd37900e210ec16880d501b61394989854d257a51cc15083b9076210daa39c5b50b4e151a989ccc30d96363a405d49b0cce198c33486b30ed61d8c3b3880aa47334a43888da0a2eb17fc96a51718b5a184a8add2390a6a) (ReplayFast.packedGroup 6 0x73c0d38333050a0a447768ef50cd2384a199d413077a0f1c1578b0714023bb40b7833294032f2c2d483b503462dbc10a83331bb228040c983131c850cce3c483bd0b622fb43c6878b078616dc0e786690c961a3c1b4857d17ca2fa427c83332009504e2d483b503460ef41e382af1c0e3b047328dd11dca0a140d38b6f160e2f2c0c9816f042e38ec78588ef1e8d50460388a489ce739cc27c8dea940339b476483bd078628047894a49861e121c52484490c6a18f47ea86b51e8e122c79753fd9e8e455679784891eb529261e385bb22aa4cec524534d865a107c62b533b81ba035c1505155807e121c03f8167061e0f1c1da83bd078616dc0e7802b01ca4cec52480dd01ae48841748be701ee06040a78f051d7609d465c81c7269a3b046e88e071e4e38ec0e48053088245529a6c48b1b9a380c75e8ee11c6e3c1c0178f6d8106072414282151ed92926243803f00fe0c3c2d485b714922bdc4d28b22a697126c2478f46a6770c3c24385bb0b5211dc07080db2473139c1398a49949212542458f4294933c9c2478f2a861f121c2dd85a9061e484c524847701c2036c273827317552926243803f00c601fc22583c70b76073c52480dd01ae0a840159221021224ca910c3c7076a07a40f7866f04e92926243830f24262eac243830f242600fc031807f08961e342dd83c90b6216a42db81cf0cea2bdc69d857b223a1c1434b81270a9610f424d8a48a42700fc031807f1eea0f1c1de81cf1e5e248c33a8af71a7615ec13989c9223a1a5c09380b71d923dcc7218dd924263bb4158828703262e52909c0e1241316ec2d480eb0b26139a8f9cecb1dc147ae19791e182f20e0a8eec21700a621ba187c499061d459622583c70b760ed40e780dd00fe03841508275005604240f4430f890e018c1879164a3a30a2c64951659eea121c031803f0896073c88e81ef1d9245948e3c4951eb545960e482e900fe059c22083c70b76035c06e8e0f1bb20a84029802b17ce039472191558a6e003a7bac1cf0cd23dd288ec78d0f16112c9fe51198f121bca866c78d0f125042630c04918c1375e3c687891bad3dd63c6878b08963dd2857c28719c9116626484589d971e343c38ecaa10b1e34476c78911d93b2e1328eca96ef0ce42b38b7699af1cf478f8ed5065a39e2604c4931e152eae24c849b1e552dde1438cd6920b20e44828b77036206ac5d54b77981206dc5bb4a49878e0ef415883c306c23d9c7748ec51e1e3d841978a48a03f407c24884971e4d407e7a1848d1e553f5624984991e4d3c660e38f849ddf3b1402d8f429baf1a5c37e4d878d2a1bf269dc78d0f16073c22486750c95195e32b8535098611525eac27b0df92d5633f86811d812c467a581c71e85257e78b81c71e1d245e32986511e752436261865917aa143246ec21700b61f12457c053042e0a143e248898ce24942443c7cd281120ee1f3819c901714d432e87168d0f157434387428f8b1a043e243ef87de176ca0947fb862a3c62389c21112bd165e7ff855f0c52165c38b935b11b91b462a6851d0c4a151c2d192d48c4b017c01e871283bb0cb41c1888703ba1bec31241dd9112221c9ad86fb03b915b62b683668d9f107c1c340038326000a2b8c487025a15c2251c4a3244212548ff462b8a723142251c471091e128a313c2112295066e0cd812d095a15c22c9c263124515c634786b483371b443b387630ed634ec8e491f3025a1a3c0cd918b0ae252bc8f045718ae2154c49591d509e6035480f45718ae2182c2c945718cba23749508455266a130c262803923de3f5c240910283371dac3b3880b23c2182c0cd43758d164d320cdc7670ec61dac69d91f323921974368880b23c2066c7eb84c5267611520cdc7670ed6202c8f086d10ec6472469d803b033647bc8f98481220600e499a88af0ff6197436783750c56078a1bad1f30902440c01c9335115e1fec45286fb0d1e07643139155107647c427888f923aa015c495857106e920ee35e926112e63bba367c039162218ae10791550c4f503c857860b02e2022a0cdc7670ed6202c8f086d10ec647cc8e4865d1a76130c22a88a91156242c48b883b0d9e18ac38b82e903363d34881419b8ece1d8c3b58d3b23e6472432e86d11016478426184551152242c41d86cf0c4e2294997868f1622083c8aa940f1c8242bc3ab8b15033520ee11d82472476440a405c12d0d1e52ba396c4c900662434a1e46d18ed61d9c8e4868f090e1b42260d1cb091646fa251d209091648821bad0cd215e0dd484241dd8e2e18a40ee4375807220ea180d34b03c5076e8c3853522f5066e49591d4825b1acc069812d03b61d9c3b1876b0cd2199c4058375094613041bf8b551bae16140cd8b611efa2d920cdc7670ec6198c333876b0d6619a4405819b1b0e0c040ed84a3025a0dd4260837f06e62d546eb85851c4234fc6ce8fd50ea20b6c6d0872d0f964c4c9094dd79b3638845b14b558b022d8ca2a8bc1116b06b461044c1a9621302251c7670ec61dac334866710161acc0ed812d06ea375c19086370c6a1d5c45a84c10b16163c6b68b4d0bfe05f430b861b0b4a169c2ba8063094603741508be6916b0dcc45a9455174206b45fe437598d62d54644875718be0dd4a2a9101971206b45eb4b558b021614645947b1c423212180c12d0cd21d8c359830116aa))) (q (ReplayFast.packedGroup 6 0x25c26281a518fe2e0c29d810702023ddc6278b1f0732240a1c4c5a90b6e0e247f28547116131867c284811bc528465088488916322c4630838898db0ed42d48313030604cc06d81a298c3003c7f28f6518b714d464242c9883e31b463186cb059111660198458960f1e343c38eb291630e247f2800f06661e343c388b109862c1c33486df12f319a43c6878b039e3e144bc864b0d1a2c862788f80960f2be418780d295f3003c23884b0944f13cc70a491789e636d2481cf1d14221e343c583bd0786073c334864b0d261a3c1b08ed31f320cbc62d48b1801e0ccc508830f18e211c43c6878b039e12c433484888713003c1998e3f11623a1c1c48c7f0a6a10f472548b189861314343ce47090236ea1c4c00f08e20c3c1da87870786073c74383890ce619a474f8e4b096239c21c4c4710f1a1e2c2d885b7071215cc726855d142e31d42cbc8b10c950e2671f878d0f1213c49418e48801f003c339878b0f0e3f947438739062a0f0c1da830f1e0a034c3c687870a221b7c23b400f871219fc007830f0b5216dc2a389170b2e3cec35588fb265e09f473089030a721a1c71b49039e7616dc2d48547076a0f0c3438e37144e240c7834a27830228060bb8b208b2f0e2400785b70b52151c33f830f0b2e14d429b8e4b0d0e4c6c5138e748b2f16dc2d48547001e32121c4c00f160e11c42d885a90b6e3cbc2cb85471eee14d41c48a010d0e15d4736855f190528067898f77076a0f0c7218903863e0be46284597960e0c3c3c587870ce63f94743873905d20c542cb48e78ce63f94455c3151d0e1ce2007cb07061e00fc00786731fca10f40df81ed05d2165c4738653115638c410c82211c5638bc76592a704c6391c7248dbb16ae00cc57c48e7861e2c1c01f800f1fca19cc21e81bf05d2165c0f690050d8e11da455c30f160e00fc0078fe5087a06fc17485970cfe0cda2cbce871e5e390c789853710fa3de43b0859690fb05e42ae887d1ff1165e78983b50b620ef42d48f7b086e185c30684231abd003e01f8b07061e0ed42d483c30b6e151c0078f2f1eee0e242cb8e6d0d0e0c7c0f781e90cde11da343c03f076a16a40be931701ba068a2cbcf130a6a197423883b50b620ef42db813b0abe3ffc0b985750d161a0c2cb8ec91ee60de495384331ab90e2632e830f0546390c01b88a511564cbc96983891cda157c8014389807e0c3c1e383b5077a16a402f90af03023b2403f80dd01c20dd428a81a32442154c0af83891209003e18783c7077a19fc48b800f1e761a1c13e8e7511ce42bc76980e1042e3be2473c00f1e3a08840708ef88d0f0c3c45988ad2542240c01b8e4b05463c7410c82211da63be476592a71f0a2d5c7c842a391c60c4c337847725e9003e48b867f061e003c9de827c801f1a1c15185b70b52151c473800f14023ae411080e11d69280610c821701c23b72007c00f1cae085c0708e5a801f00fc1e383bd0f12017c1a9818118c2035c06e80e124420abc0ad82e90df203940078a011bed003e22181c900b6085c6fd8e2f1b8e05dc00748e78a6a14e47308ebd1c6e08640be8c611e0d1a1e15189170b6e16a42a3830f0d0e455429a85391e7a398471b88e7030231828aac2a30b6211c42db85730b52151c583830f0ef645542ae91f2a2ab3b5410b80e11df939ce2ae8ed48d0f16dc33f85a90a8e2c1c187827d116e2264343853522a91a1e79e8ebd0dfe0ce434342a3922e19fc2db85a90a8e2c1c18782a31ce609f445b889922aa14d429c8f3d1c6e1bfc343832706623904783862f11c545562af85b108e216dc2b9830f1af645543bd4e738b6211c42db85a90a8e245c1518573160e0c3c1e383bd1ce642bc73c8e610aba14d48f9cd7b22ab1dd40709154801715740058ff8a2ab00fc3c387890a2a03743f48397244142be030834f01ae038475d8cb89ce7245c1518b070ef50a8e33f830f27921a74a0790af04fa39741108e5b254e0a8c73950af8cfe0c3c9de50059e0e3ccc11091f29fff05cc7ff4e7198f631cc3888c4c9c334ef44674e1391fa2d5a473cebd1e0e016c4734d898f1a1e245f6c2a51ce1238e02488e295cb2b7c57287c91b892f963768d88960f0c3c25780d294930ac48574477878e0ed423b44898d62192a1ddc78d0f0e1b7a199c5bb0b52138c24084e0861f0c3c01f83331e9a2bdc1dd8fd51e8d11de06e80e104e90eee1998af7007e3d34524805d00be018423b848b1e5e0eec7304477861e0ccc57b803f1e9a03845f2433394920174187848706662c1c23b8be917ca19a46a08bed0912382c27c8f6097db380c27c8f3697d348241394be5a03e455223bc333061e11dc3348675203e3d1a23bc30f160e11dc199803f090e16ec2d481ed04c648e2583c30f14920ccc1de83c700ba018415787890df22c1c7a18e0709ea3d3a583c3bd078e0abc3c486f9160e382c5bbc4f11c312c1e3c486f909f213cc7b043339492017402f8061061e504406e80e12826124c19943bb877a0f1c1578ebd1c063b84142821707750cce1878a4900ba018402f941101ba0384a0983c7003e0ed41998e6d247609d40e3848b1cc10ccea09878d0f16073c1998ec91bee19a4325868d140313e47684333a8260ef41e382af0f1a1e2c2d883c30b6e073c1998e0f1bf619a4325868f0d1a0da42be8e1d16ee3862199c78d0f16) (q (ReplayFast.packedGroup 6 0xc4e0078045061e193c793872d010f03746e84045801e0c3c0f38f271e9619bc7658ee507123d1c01f81ef05d201141108f0b087a0c4c7a880871c7501162408dd100660e247a383bb1e9e0c3ca2788fd254201121ddd03b047612046e8803307123d1c3298ecb1dca0c3c58384bf101a22a4950880711fa028470385431d82085c88d43899d9619bc772830f078e0ef42578b7d1a823b045248f4e86a34dec99a41e7861e12940694045901a12fc58340058f1a1e1c19988b1008a08ec795800f1e863dd47ad86530882112c187878d0b760f242d885a9039e0e247b283511e1e00147b086b70cf62d5c47e88fb12124a8436684591baa098c7748221143a23d437f870d1ece31540f38704800b01140e7878b0f1a003c7a1844b0d2e192c0f38f751eb60d447878597071208ec7958653061e187c47e92a108b237541318ee9000a1a0476286290c4500167b28f2b25423d6c32984410b521e1c2db8547266a14d40028455190e31443648ee686a3003c7a18f751eb60e247b28f2b0ca60c3c1dd8ec5152a514419383511cd23d9c238c6ff0cfa1a9447d891d0d5d0eee0078f431eea3d6c1c48f65008a08ec795865308820c3c0e4868107763d8435b8b5711fa242447b86cd0dfe1e4423843bb84763dd47ad8653061e0eec47e92a108b237541318ee9042e375c314c27b04d50eee34086a48713003c7a18f751eb6112c795878d0f161e1c0e786731fca44743258e3f0cf222ac7628ffd1e1d01160078f431eea3d6c199830f076a0f0c0228dd509123d7c1c48f651fca2a4c782903287133cac3298459254223f438583bb1e1e2d5c7b083890b2f088410c8ee9254e3b12244c78d0f0e4e921ddcf2b09920eec3858f2b0b521e1c2db85470a6a36421ddcf2b0ca6116495088fd0f223dac3b48f670cfa1a92022c00f1e863dd47ad8f2b061e01149c181ed05d219cc7b283bb0626021c71f44719ece1da47b543bb801e3d0c7ba8f5b008a07b433984811ebe0ccc48b83899eca3cac2d487870b6e151c29a8c7f186a1b2c64340878ca6303c04392a10c5241fa007c30f001e0ccc1c4859709120eec7ad867f0ca61fec7b288cf08e2240c6ea9383122e0c4ca388e3e922f3c3c11080db1dd1240e00783330712165c24483bb1eb61fec7b288cf1ebe19fc1878653276a1162467c30f090219bc5088ee90442085c7878ec5007e4f2447192211ece240c71f44718476165c007848907763d6c329830f1ebe233c7b086b7122e12240078f5f07763d6c4678f610d6e11c419983890b2e1fec7b286530cfe110c18782631dd2088410b8f0f1d8a4f247b386ff16ae23f447b84b1152d233e244800f0712165c1dd8f5b0ca619fc18788cf1baa098c7748221042e3c3c76293c90d323d9c3e08e191cd1233e244800f1ebe08ec2cb83bb1eb6194c18783c7076a025c01984c908b209d4454880701aa028470547fb8ca60c3c3c687890ce6233c7748a1118823d7c6ea84c908b222a448589790476501c7b08bed1d8a08643fd49798ce648b2467c2210ff710f478743bb801e0ccc33483bb0cd212242cb800f08e20c3c3c6878b039e3d7c4678f610ff6192c34786931ece3bbc4bc8dd5019e13e470549798cb2116449fc8a5265e4f2a3fdc489001e3d7c4678f610d6e165c32c8669061e005c0e0823b0ff6310448bcdd5099223be6f484588ff7005c0e08489001e233c1c483c7076a09d43fd8f6b11de1dcc78748ef9dd2007c1e383bd042a3b1406782b526011fee244800f1ebe3ba400b81c1078e0ed413a83bd0f8e1fec7878435127d1fee2448597001e16a43c385b711de1fec71f854f1eca14ec3c88abe919f1e34346911889131e343c4848913b2165c4bc84c3098a233c7b784811bb1233e51384890b2e25e42628a15119e120448b48cf8912289c2cb8979098a233a513c59712f2130c262800f066628446ee80d1144d25e6007833308e20c3c4bc49558f1a0f1c1de87890de61be434c82ae919f0e2450a84f30cfe0c3c70a8a0d1bf61a641108dff27921f0470e8deb12aa233a50ac3890a86033c6e382171b8528367078dfb042e37da244c4f1001e165c199830f0f1a1e2c0e78b071f02130c5068f730cd22aa42448d78941b165c278800f06662c1c7c084c308e20c3c3518979896235e2481c2e91be9165e00783330f1a1e1c5068f2f0cd225e40078f2b1206165c5068f2f0cd2003c79583330f1a1e2c0e7868d0c96033c6e684c71551165e00785971e5528463c687870cde09943734a0d801e3cac1c484f109e63cdc70185431d7a085c06a8ee085933b841da83bd0f0e3c1c21982c892f31b7c7994389861e31e41c48af88b2f13cc70143898712003c18781cf0cd2165c795878d0f162834325868d120713c479b45978cd21e343c581cf144212221c4c00f06660c3c3c6878b039e165c48186690712130c5088c708713240c334838901f2003c18789791d0e1e2c3c387390ec61dc41748f671e1e14dc43e497981f216a42db854f1eca14ec6424903801e11c418784b118f1165e00783330f1a1e1c2cb88b19d663d7a2cbc38901f2003c238830f0f1a1e2c0e78e87116219cc29b8c73142a165a458c38901f23a1c0078471061e22c435184b10a6e31ca458c38901f23a1c007833308e20c3c4588c610a7631cc2588b0712f122c607c83b50b52) (ReplayFast.packedGroup 6 0x34ec57b8675124611242d883bd0b5216dc238804d095a3dbc7a3848101d63764164843d11c609b47bb854b1c8614e402284550d2a3de42b9855d03262ef222acec91dda0f1c1de82b11ee60a1c67740459e8e1e343c580448593001402684ad058e3dbc0758eed08e23d1c69d867508920c3c3c6878b1e2612247648045a68e0112026c4710a0a001469d8af7009a0c3c1de83c316462fa416484551e8e3c2c34786931eaa0d84760832f1a7111562cb812700fe01744aa84548b2f0ed41e1872f063d122610a8d1109e23de434a8f728593001459182730cea16dc21e82c888e3001422884a124250f262788ed0858f001449186c7078e0ed41e48275058e11660678954858f001449186c7078e0ed41e48275058e033c22a42c7800a248c36383c7076a0f2413a8459058e3d3a22cc0051246128422c42c787921b1c0028923078e0ed413a800508e212841634471800a117e4918459816e09ca22ac4f316ed0f2600285052412353c2c98be915ee11241e385bb0b5216dc0e780d500e60a8422f43c1a5f62bda1c4c2191a210cce2ae8c888593238c88f42a3800a19d402685a90b6e2e020a3cf47008b13c47b9400f9dca13c477a4005800a1414199800f078e0ed40e780450cd23dd4793923b05460b247a5827509860f043c6878b028d0a8e022800f1eea48ec11d8f270cd200142828333061e073c5088c411e96374432c84c308b222a4485878d0f16501c7a781478d1a2aa43254045800a003c18780451e4e0b247a58147071237420a3c0db000a003c7938f4705923d2c1878ee5028e37441518ec10aaa033c70342a3801e0c3c0028f271e8e0b247a58ee5028e374415183c19e9e0b1e06784f51c0d0a8e2a18954828f194c3968795028e3d3c2a18e06828f3b045aa82c6808b01140a382a305921e344768f80859300142828333160d0b1e10b8b50854700142828333061e073c1518f330cde2844244911d1dc208ec75e8217050e09aa151c67b000a0c3c32986a511fa4a8448988a3054631847f2868685470c3c33d80050ca61a9447e92a11226141419981cf266a000415184810cde284488e8dc70782370a151cddd019e079e27a8e14828f011422580050a0a0ccc187878d078e1e2c1de85a90b6e073c7b78f2f090219bc5088dd9223a192c77684c51d921a5c7b982b1050e338c621847b00fa08546748b331e26160c1e4854719cd011622580050a0a0ccc3c6878b0b5216dc0e78045028e3cbc7b984c30d2e192c3398f770a8e14d428285b10b5218543058d8c828f051c79b81cf0f161e3422586970c9619cc79d864f00c600fc18783c70b7616a42db854703ce3af434086a511fe240443892d305463b841638f070432238473082c901da036c9fd802a85933c1c1da83c31c6e3a7c17c862a858f00141878c6d1c6e182c29c81770b350a8e32788af042e380c6eb80cf04f60b1c6e641e7839e1e2c3c6844b0d2e192c3398f3b0c9e018c1878a95254e0c9c0f3945127c639842388f3c83cf3b84002850506660c3c78382210c3e23fc43882c8828f079c03181cf223a19cc54a869f256e051c2d885b728a22a7a0f3c0050986112c2828333061e1e343c585a90b6e073c15184550d2e192c339859703ce3b4a2cbc6810b2e085c1898ef88b2f1a0434b864f0f1a1e2435488fd25421fdc0008bd50f8911567688ef5042e3202151c005061e0a8c06d8de1071300cc305890c85470014261864f08961414199878d0f16073c34b864b0ce60e241518ed287131a040e7878b0f1a112c34b864b0ce600141878389276a4c821c4c30f00664ed418784550a6a18a2189cfbd11fa4a8432b426384f6375a022c0050a0a0ccc18780450c9e098c18984c30e5a188406785970ce60e246f1462199020aec37583c7077a0ad43118ced05162832189c2bb0c9e1bac1e383bd0626033c15a8e030c4622bc75e431385761b1c1e383b504ea373426382491979098e00285050666098c33986210626035427a8e0286270c3c00285050666098c3398621008a19ec189830f000a0e2495089130c53036c6f143898712195a310c5a90b6e3b8477c84c303cd098e022803f000a1bac2828333077a1e240e7911d03da165c1318ee12502130c6cc86ed19d9165e01f81ed0476193c002830f0b2e37342638b571cf6501a2cbc03f03da08ec33d864f000a0c3c261940712120c4e47e8fbc808b00fc00286b7061e3cbc32c84c3008a3bb418981ed188208ec4778dd8862719cc7bb80051e5e130c2828333054716a42db81e6808b3cbc0028505066616a42db80450ce63ddc0f3c5470a6a363a022c0050a0a0ccc15d86eb077a073c88e922d1d924a041438cec800b003c00280450d8e0a8c18981e71e8d0c4e23b923a8547003c18982a31e4e0eee8428f3685470c4c002800f061e16a42db82a303ce3d3c78583bb0c3e23f495088a31c763f947a8854718b50eee110821907750a8e0f380450c9e003c18782a3254223f4352867d16aa4f247aa43bb9dca36247604313800a0c4c1dd43c98f161e1c47343bb808a193c007830f0b5216dc0f38f271dca2d5c47e92a126b611644518dd11c76098c7f293831c123d4417485350c4211543658cc287134a847094313800a01143638313007e018c25280d708ee45949e281ec8547003c793830f087a3d4460782a31c75)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x12640a4843f01c2467221fc44b24a603747ef4149889618a4343848b0932125490b402f887e11342518493087e121c31e86350892038401786b5083e4642017c4870c7a18d401786b5098100be00b801f090e01fc0b380dd01ae03842518493087e18d42248629038a50e48c890231fb642d483380550106157c0d380e70326031c01781492212206c0f688052845128e21f84870c6a112c00f80170892128c03f80dd01c2035c3548fd9231a40848de81c5287242c483180c7220a0e640f746a988961124070841f2319128e21f844d890e1134343443f887e125424c848b090e112c22680e1242d10fe2458499090e18f431a844b087e107c35a919c887f125424c848b0946112c21f92170ee6472a21fc43f0932122c2258629233910fe06e80d70932122c243844b0d5218a4028d02908963f7c04180330c6a10fc00f801700fe0714a1c90bb20da239402880e70326031c40891130fd607bca1b894e8d53126424584870c7a18d422586b52399128e25180e10c521aa435784990916112c354842523391abe22584490d5e124c212918c8d5f10948c846a988921aa42458493241d1aa6225844923fe126491546a58bba185a260c4490982122c24991c08983112c22491cd093246f2251c4c10932112c2458495242e112425186a50846472a260c44b0892128c34386a508461302352c017003e121c2258449038a50e43b8876b0af2153430d862a8d0f112c224868723ee126c8fa46878926123c90044c188961124260848f2379195e4ab89ae8c9f190c31e86350c8e2b92315cab1158e160455a45978c06165a314c487089b18f431a86b4839b1134227860f0c2216fa0e5c1cb039a1fca310c5d527863bea30fc2cf2499165e225844f1355164e2848aa88a6720ac4db44ed836612260d78afe88ef244c24b93b4866f19f424c833688432eec60c81ad1ab10d261a493dc87831af435f82b4871318bc6b94387865e0a1c0fc43018cbe00e4180880a86670184a1c4315835a06dc581430f849221ba163c07d01a503ae10e80ea85470a8c247849b2176069c81442a38546069c8158493204d0a8e85f8493217109b64248b8681d7011410f917e808b475c10d91a8801f1af47c186de800b00e4a2f40038b6e16c418780050cea34ec00782a3058e3c3c00185271a9e482477480451eb60884075869f0d3a3d0c7b38573066503ae2bd8ec504423d0c7778d1111d23d9c34a8f60808b0a8c00780050006149c6a792091dd20b1c7878d3b061e3dd434786931e863d9c7cf8ec480070a8c00782c71e1e001469d867915ee0ba418785b1077a0f0c2db80031eb63dd434786931e863d9c2b983611ffe21f473489771c7d000e151800f058e3c3c0028d3b061e01147f28e3f02f2000c7b086970d321a547a18eef1ff23d9a001c00f05460b1c78780451fca38fc0bc800515ee0ba418787870f12000c77482210c3e240497692d3070e166c20e84210c0a1fa47b54003801e0a8c1638f0f008a3f9471f8179000a2bdc174830f0b2603ac6ea8f5f16ae23f44098002808b0a8c00782c71e1e001469d867915ee0ba41878f650ca209b47b0831521ae2d5c11080451ebd0c5600782a3061e001469d8af705d23d9432883b5058e0f0c18f8f0f0cf223f447d935b265e1c5c37f8f670d361a747a18ec51dde3ffc10c81fd06ea39a4193855312ed0b1e00782a3000a2bdc33a85a90b6e0c544718f650a9638fc29c839902ee2d82136c6970d321a547a18eef04da3d9a151c0051246071c23b404581d63ba2007c045058e001469d82a307821a74007838901d61152007c00f000a0f0469d86950d360b1c1878489160e117463c448996423d2a1e0c2a3001e011435183c1000911562cb8eb504323b721c4cecd04323c5a151c2a3001d09ae2508932801f01142828005124608ec69d867508920c3c3c6878b0b621e242db857b1a9e482400793470d3a15cc22a8c8f191201341c486ed04d511562d880050cea15ec2db8d3b001e1a742b980450a0a353c904878d08921e2c9a384551b36122477a82211e3610f44718f910a723922244c5b1000a19d42bd85b71a76003c34e8573008a14146a792090f1a11243c593470f1211546d38af70b521e1c2788ee51eaa08843d88f0b1eae0e5c238c6150fd111562d885b70ae60134110838909e23c2c7aa85611cca0f261a7818102bd0e267a7855d1f290136772855d1df9003e28280051a9e482433a857b008a1a8c69d83c7077a013415886a107120f2400743898e761d4c1c443c9800a011402686750af6085c1e48ec087131e043c38789190a323c6468c47191217342fc86ed0816146c7a78db10f6e13b407e404d8b62001433a857b0b6e34ec34a85730a0a353c90480450d46013424484711fca238c3bd404d8b62001433a857b0b6e34ec34a85730a0a353c904804515ee0ba41878455087a01341c444898b62001433a857b0b6e15cc2828d4f2412011435182c7061e0ef41e185330a72122421e83610efa1f1c31083899dca3b7475a83891df918863c387890b2e322462f8c8f191a209493d87968b2f085c1108eb888e338ec7178e4d08e238aa244cf511df23e6476984718aba085c644445588aa013477c44558ca201347728eb51dfa0b2602d826d8dfe4f2c9ae8716809b32146cd82171ce63b02022c2c7000a) (ReplayFast.packedGroup 6 0x2144976884f108607cc0018eaf04360ed41de8435078e3d5c40383871f2e0ac41438811083e336a408c0031d5e123c249848b1ed63dec79f8089038e379c0f08f8e900f07cc79180031d5e16c41de83c30b6e3e741b08573065e25dc72782f523c10e1e02d868b00063abc781821b04c60c9c20f944284c71a543c587890ebe154c23c84930ae23dea0fcc0031d5e086c3c6878903f23d5c02d8b0d11f24d5c13d8f971b0e3e720fcc0031d5e086c2a88f9d0d120cbc1c381f904c63e5a1a2c0e11e46000c1a288111cc63dec3be80171ed61e343c5881b1db2074406d92a70d3a192c6f388071f2e19b433d8b511e7d206e0018eaf0caa1a0435588fd11f6210c37d87f104f2393c73e80ed00be15440be92f11ead204600b83451e46000c757878d0f160ed42d48787078616dc4088ed90422282c40d8f9d0d1e192c332937f0cce3e6c2a38e7090370ef41e1873b06c24caa408c0db1446201a1a2cf6b068a125479f43459ed620442dd85a911e6123c7ab83451027036c273481189363dea406c0031d5e20347918e630422086c76c8f031446036c74c80e1100e3cfc24a8f6a901b2034781943900c6038402e8f571ed613cc70f480d80063abc10783331db1202e79f8f8f00063abc1e385bb076a16a46f3827709d2092c9a848079f1e3dac0018eaf078e16ec1da85a909ce379c13b84c7049632ba3fdc017082a08b416d926d1bf2063c1d98e7f00564d0c7ac47d1877e0ec418d46538ca630cc5c781ad17c109460ec82508163005c05380b08f7f005c0568e948f2f005c01e802b014604ba3c0cb03163606b45754759802e19bc0f2472d80264e3a382c0170eb23242329c653035e06d45c5465396da06ec5ee443f887e2db40dc8b04887f06bc0d98aec802f10fc56a872d002d193e49e810e8c8708b416682b48c7b18043d644778ca611da00bc017151118d62d485b10c31112e20b87a6802f005c21f8ad508961c1200bc43f15aa255c00b82d10c8618d40599441271220ec36f8ac511c605aa225c44b002d164e3f188c688970b443218635016651049c486df07362b12017d013247e46da014c0b304dd00963e49430802f005c4de802f087e2b540dc898a803f1f8c3e84017a882112c21f80250a2e0f9c44d8593005e009431e86350052007c00b84af01ba20ec0f693eb026a0e5c2278a208b2700942f180dd252d113e493844f04360874107914e889f1e5c1088e9688970384012444988261efa0a4c1810af100960a4807d004a10fc56a944112ad07361f388c4804b0524224844b0962190c31a86e30b26121c21f844b089248ec004844f039a009490c92030ee61db43b3866123b2456c074817b0015113e21f8ad50b26112c91d80090c8618d4371844f0fc6490ca0a87d12896168c3b18abd0ae615fc3c040258c8618d43718ad5039a48f4012864e8b2710fc2c98ad48fef000c74685351d4d1fae0018009048e3ba2173c3c705cd1f1605b84e28f2f44fc10991808f2b03540614781942e295c0ec8a388c8f43cc897821721bd0aae3298039043a0aaa21bd30d290107360e68ade85cf000c13842398fc615920aec3e708650096017802502ba52744b8415d837a275a012c7dd005e104c15b8029003e05743c087890c8600a4323802512ae062c1f392af048210dc168839704720b9a3c0c4130ea20e441b183af0fba190c31e8751260a0e447c9934f06c91cb60da89f6805f00bc03e8a9a8d9b104c366470593ee06bc4de46cd8fba511227dc47309f51b2604b873281d71f3c714404581d6011235fd13d2372083c8bc46af80062d4a354c7290fc614ba343c72f183918ae3a293890c55195e9c486e28c571b8ca1a46298bce362a2f0c3d527a5165e1ed927110d916462f08548898324bc43644a38bde221a226c515169d10fe0178a9b0a2a01f44c5861d151206c44fb42c5895e186a104c5ff0ae5073655486cb148105260178a9a818f17fc2ba402f803e005c243807f029218f431a94af058a082401784930916052431a844b002e11244b08f2f039a038406b80dd26f246448118fdb0302060c1ca90b520ce07bc0639108841308242c2843f0c5611341628a45136606bc4f64209887e0824563444d889a26142c48ac6889b16142c8897e887f165c1628149090e190c31e85170de6510432b814901ae0384162802f0926122c243863d0c6a112c00f84490736503435a93eb09824644906915905660a1c10a8a02841311cc017c629005d01468cf90e504963f1a017c149005e112c224896100a20822162c02f15110826224844b23ee3c9c243863d0c6a007c00b80e101ae03748c690211fb201fc104910503de2d4c8ab8217050a2824501839505b90826224844b231a18f400f821d09d60914504884113fe1bec1f28a47118a4fac8ab4051890e007c00b807f089612647a3844912c2052431e8635003e005c02891cd041203848ce821b042a444c5a991608413112c24c8f47089225840a4802f0c7a18d400f80170412444c07080d7233a40a450481ef16a650ec8b0828514050826225849900a20b148b0802f029218f4225801f01c203748ce8fdf1412082412282cb13fd014624c8149090e112c070919d0896035c06e8050858b12640a4802f089610fc4228871089a467406e80d71fbe40a412282c4889b03840a4443f8896)) (q (ReplayFast.packedGroup 6 0x10415d827d0b760ef42d483c30b6e0714a1c80f700d2139c05880cf222e0a8c4e089cb057a2712034c5a90b6e35da02cc34500820aec13e83c7076a16c41de85a90b6e0714a1c807f24960d4403781e700d20abc02c90d90ed215da037c5b10b6e4f242bb806e86a316a42d8861505760ed47ad8f6f048e182c3298c39118a083c54a8ec883cf126c762405986a20da46498059048e079a1b4c5bb0b6216a42db828529890d4615d82e71ec24744705406985760f1c1de80690562033c2dd85a909ce07e465e8c93050e3e047b084c71bc10d1600180091d3a0c4e24d80d2828f051c7ad42e78fd63d7a0fcc00305ce07e475042e7848e09146ee42ab8cda1b8213ec003078e0ed413793d705cd00ee0fd803b1eb63cbc0fec49501a500ee0fe82bb00061e343c3803b00123cac01c821d04fa3d8433d831317560aac25f86e70cd60d447b243138006002410e8f2b007208ec461884311fa2eaca27427d88b2000c1e385bb076a16a43c3827c807700ec24b80d284fb138c7c3403b80063a3413e82451b9a00ec75e80031d1a19545d588af019e380a01dc0031d1a09f41228dcd0076018403f8bab058d09f61e382bb076a000c13e826f06263cdc1a28ebd019e47747014345802e00ec1e185b703a20ccc03081c501ee4fca189c017078e0aec1da800304de00ec2db936b06261a643e0833300c2029487d43139d7a000c746865505760f1c1de827b055e01a4793901f11b909f60018e8d04c7087461d41fd83f607f47978bab00063a347998247078e0aec1da8271196507f62d485bb09c20aec0fd8005000607f432c827d0cee0d141b4826300121fac01c94aa84c70da4001849704c60c4c753436980060f1c15d83b504e23a747ad8247098632f21a2c0170b5216ec2708003078e0aec1da82710f1a1e2c33c864b068a3a747ad8247098628c21a2c1d10d022eac76284c3152109f63b7800484c7196401c82471f6d07f60018f5f1d423dbc10e84970ede005c7b780030f1a1e2c33b8f8503fa19e4340864b03a23b320fec0031d4200e41a841fb8ee600120fcc2491b7d069661f8c2d050e01620a6ccf10dda369a032cbe519c901660018ea5048e3e0201bcc3108e630da002c0031d5e05341a28f5700ca3dec002880d1c9e069479f8661091600dc452932f070e3b6402c8374834b01947bd8667000a20340a685a90b6e01046ba9424800b01947bd83451eae05342d885b7000a1dac02c8573034a122c3a18f3e834b39f47ce83bd078607e476c836906723172002c0651ef60d147ab814d000a01663b5855d1f3900160328f7b068a3d5c0a68d83000a3e5c341805911764ee40d28ed900b607ec3c486ed18f906962d885b7090a15d202cc37508f23b6402c84851cf9001600b8d8300ca3dec1a28f57029a000c757878d0f1616c43c385b70d1a282c63d87710c963e6c32686671e7e001445983751db21214096857c800b00e49508843000a1c440f14065868a3d5c2d885b7092601947ce85730aba31d403283451eae3e742ae84930b6e16c42b980031d5e0ed42d4880d043a393c78180db1bce06940c98bb080cb05340018eaf00ca084c131406583fa3e5c1a28f57029a124c33f80031d5e19543b286ab1f3623f447d8843265e0f1413e84f91c9e39f470f817f01da01949788263a7923b620fec3451eae05340fe8ed92792005c3c5878d068a3d5c0fe8ed9268e1a640e884930d4616c42db8f9d0ae615743ba8f250ce235ec79f85371c9e203463a41fd8926000c75786550426016c0fe8f9d15464ecc9e541fd80b6000c7578213092619fc32a911b03fa23ec193932f04c50d160018eaf068a12ac7bd8213086912ae1a2880d1c9e05340018eaf076a16a41e185b70d221dc47cd832305f612ac79f854f0a763472255c0171c9e000c7578f9b05f60f0c1da83230f1a1e2c2d485b70cce192c2a5853914a90d169b28f9d0b620ef41e185b7068a3cfc2558e7d0aee15840378ed906d20ce469b849912563dea255c34526ca3e74255883f1ef512ae0018eaf1e7e198401c814d0f161e1c33e849906a2116c98d8f9b1c9e23f418b80ed02fe4a8425580050086149c932880a868b4d942b8869f0d221d1c7ce8f7b1db239f42b0833927160d143ba4571a6ca3e740018eaf0b6216dc2b88f7b0caa1c4c55188fb0df61d1c73e8577274601bc76c4747829a1d0e02081c48e274d947ce85711ef619f40a685b10b6e126c7b5806309be071c19284831f2e3e3c70f8577120e514447d8ed90df60a4402981fa8ae31e343c586670e8e4b3221ad3ab1db10d162a28e4e829b3c8c0018eaf078e0ef41e183451e06086c0a6805d00c2017c70f82af1db239f41af828513f905360a68ed9070f4eac7ab80d303f3005c0e8878d0f16124c2458f7b1e7e1a4c333864a829b000c7578f23068a3c0c10d81f91cfa0e1c7ab814d0e26213c4218810870f005c73e80571e460cb41de83c303e60d7c3c6878b070e1a6c21a8571025a2994325443580063abc7918f0304361e347bd877f132e28144698f3e870f39f40f980031d5e3c8c781821b0b6216dc7ce85770ac224920fcc1f31e460d1478183b5077a10d41e181f910a222641c385511f3a0d84344832f0efa005c3c6878b11e21a442a987430dfe3e6c332864b083e298a1c3cf23068a3c0c0fc8853115a) (q (ReplayFast.packedGroup 6 0x3452045cd27193a1b2c68c4089842203ea032cf0f05ee3d9201cc04d006e001400183b5078600e43b6831c8073001401b804d01121db41da85a90b6e00e4333804111e650942a5817d0e8a4e0201cc3bd076a10cc3b3805f0f0e1db409e87890fd216dc2d48547028e00e40458065083e3c72045c41f1e0d019629a8d0f09164b6c20f8f0a807318140018edd1d0a3be477e8ee102f61bfc01c83010116084424580651d69051e2db85a90a8e0ef41da84331a060ef41da84331a0216c42db92db0ae6160468240898f0e001401b813d077a0ed421985b10b521e242db87670aee1fa430a80891a3e16dc3b685a90a8e000c1e383b50a26051c138816101ba02720b0cc990b02326a0a3c78d0f0e198c36f4089811209f40e3809d193904f6174876d014200f41da85a90b6e1d9c09e817d01da4e0409a874511e6151a09ec76d077a16c41e185b706c615dc49580870b6e16c42bb83c3077a0d8c0a383b50866000c09e81611ca63a0498e841f253e34c209ec5b70b6215dc1e183bd06c6397475c813d1e3d05862db85b10aee0bdc73a8ed31f32107c19685611a61051e0018edd1d0a0bdc77c40a1800602847448ea705f2389a050d33905ee0bec718409d800607e47428dc704963bc2043c6931c8101be1988ed480a7000c75582f51c99013601b8005009a014c797806f01a5014e0018e9d1e263bb410d83b50786021ca1f8052810f000c74e82f705ea3ddc2a28e4280df01bc2458f4680df000c74e8f131dda086c1da83bd0786021c03782f51c86189473693ab08663b241af934c810f018c0018e9d1e263bb410d83b5077a0f0c18d803d0c4a01fc736927727563b24737934c80df000c74e8f131dda086c02993ab00de1d8479785a90b6e3ddc2a3853518a101be7648f13077a0f0c7bc836101f5014e77680031d3a09f46158247048a01ba026c037009a014c0438c1101c24eac020838701a5021e0018e9d1e263b241088083002600f40208e431e5e0bd413f8841108e1bec99792ed010e058404e91eb1ef102762a985511e8e122c1ba40879e26000c74e8ec904220ef41e1832706c220742a88f468107017c03f4053809a000c74e80371e2600141da83c31cda014c174831d0636151401e8f2f1822198401c8ec90422015c0f188410df64d5c3b08f7880a739b402680031d3a00dc78985bb077a16a41e1805305ee0bd47bb8e430a8a00f47978c1106be3b2419680e101aa036c7ad8e0f1bb2138c0d384c517f1014e026803700a64a9c07093ab028d014e7368f13077a0f0c1af8ec9065a05bc59b404d806e03847ad80031d3a3c4c1da85b10b520f0c026817d0636390c925861505ea182c5ce819301b63762026c5b101a600dc0708f5b00063a7478983b50b520f0c8e38f2f0c2a06143058545063a3ddc17b8d20806f07ec01b804d00a6038406b8eed1e8e000c74e83c7077a1e24707805501ba376412280d309163cbc1558ec9055e016443786f91ee5014e01b80e1009a07ec01b80d71c1e42147b980031d3a14141e383bd1dda4eac1588059068a3b2406e8eed0d0a2c3c4278843100a014c0018e9d078e0ed43c38dd904de00c4041824501420c3c92984b5013a188464a406f9bb24f5c7b7404d80de013401b8005010e07240694289887e2cb45c741c988e2000c3b7876908b203740e48de51daa0d4475541c9a10a116415d83c7077a0ac423880030cfa1a9c47e81c910860da474041c98cfa0f1c15d83b5000609bc22c908511fa23ec42186fb148e0a240fc83c5039213ac9938de1000223e20e4c1c900063a9475382870d6e1bfc51288f685130f1c15d83b5000609bc3c68787038e10d437082890c5e0c946f94435893237321e2c0031d4213ac06e8ddc810f01340378037000a0f143b7845916aa11c400184931d221a9c47e8843010d0f16026806f006e0014238876f0ed2116421a88fb0df60f1476a8a4701ae38721e2c3c508e3000c10e82171d010f162db85b10ae6000c21a88fd10865184748808789d6021a1b4c4eb1b8501be01b82ab06d201bc7ea80d28667080c379404d806e00141e2804d1d6a0ccc1b4c181121e0712199c5a90b6e16c406e85bb06664b4471783c301ee005c72d806101ba371c0e883c70b76035c99d8dfb0056069c0c9816900ee2ba2155c017066601840e883c70b760ef41e185b7008242bc99d872080cb4eac772404d86d2084c34082ab08e21aac47d8065265e1e348428ee512e60dd434a804c80cb0da423881f3078e0ef43c48ef505620192238c2130d02126477081c71de2241c47e884303c203746e343c581c200da1b4c00301c23a12155c76f08b100de00281fb006e0da41558eed1dd2126c1558eed00063a1432a8eb504261a043b787690d563be477e88fd11f6210c37d83c5274638bc3128e5a88b3000c32a86511d4d10d688d86ab0cfa3b521b4c00503f600dc1b480d2870f407c9fe436985564eac01d42ab8b6216a43c38789086211c201dceed1dd2124477240378f1a1e1c15d803b04fa0aac01b435189d61a047f3434585160da46fb4037806e034a02cc21d041e3b2201bc1fb007601641a2806300c2079c10783c705760ef402e82af0b62017c13e85b706a215d46148037050a381a02cc00503f6016401d41e79d923b042488ec480b301640f3435185760b9e9a582e683cf) (ReplayFast.packedGroup 6 0x144c28a8d3d1a7212d4365835188a6132a1a6cbfd03622d0a105c5e9286a14bc1059322868b1b1ca0a43438bb617fc3098f710e4e494496b92d500961fe2198c5ff0d490c9628c854a861f1774a3f43018afe16046a38d3905cf145430d42ab8c021be213fc331065a452203dd09d065e421a03ac07b00ea00aa13ecc8b18d61f3c646427987c651da13bc92320761392105c3f3210615bc95186d300a507ee3a889e0812317fc04841f987d2200a0f3c929044d07960a781530161005e00b91ec83c7005c39141e1802e38320efc0171b81077600b8be68393005c792414b802e052a0d2c017192105be00b87b882c3005c6ed4147802e0d0a07dc01703c9028600b8bce813b005c95e4089802e4afa041c01727e501be00b8b8c80d3005c9ac4053802e192a015c01700550136301874f0f5900ee1c692f68073010423440378fea0d8c10240078c9e24ba000c0d3000200e4003803700720004029803b0e16000c1e183b5063a1944249849b27563a440268f43043e071c7a580691e9e19ec48388fd108607840ef8dd1048e036c772406980063a446c48ee504fa091c64e4053a756302201dc1d10076302478e8499223a19c4783403b83a2124c24d849900a600ec034806f223a2c447ea406f8ce219ac79940699eca3c6479d40538932124c0e88053223a0eec33890851f21014e00b878d0f163f547a88f4f0ce24d1a01dc493000619ec9d58fd51ea23a442a2821f1c76241c97187f0800f4eac7ea400589ae4c22000c039006e0014000845500de31e41de83c3000e0d7c22a85b10b6e014c3b0803b00cb4d942ba403b8786010413e83bd06be11543c6878b0f0e1e241b3875f0c5e1a5423586e100761364044403b878e0ef41588c0907860d7c00186a308aa079c01d81a5065a019472940538d461dec2db85b10aee010413e86a300061e341da878707861514775831b00d224cc6048053013a136417340538f1230b461e8c3718561cf4029406f806e001401c8001000e000c22a878d078e0ed43c3806f0ec2020c5d580dd04de3bac044c09d1875020e3c48c7d077a0f0c1af8c590b6216dc2bb8cd718e901be01b83bd0786001401c8001000e0d7c0018455076a16a43c385b7063a151c0378c591ce23c74769832d1ce901be01b80390d463f540318160800f000c22a83b50b520f0c2db86250636001c2a4806f014231346288fd50aa20222037c003078e0ed43c3878b0786189418d85b70b52001c2a487390cd609c4317805f0b620ef43c484330fd2185406e92cd013a3f5461840078c4a0ed42d883bd0b521e1c3c4804100d210cc9cf87e8800300e401b80050f0e1e2404180010caa051c00386250ec201bc76a8eb91c5619f43f8817908b6211c42190d51d7a4b4c47e841d008219c435587e9284a124c30285271d8205bc2ca406f800e189400081470d0201bc0e4804100d2034c24d8f0f12be13646e48cbf120d01be1e183bd000e189400183b50ec20d840008147078e01bc07d81dd008201a4069849b1c7e071c26c8e4704ee36ec1258ca283bb38dc24c8d3881f70cbc3b08e4c80df1a0432a87f102f20bd422d884710864bb447e838322360cbc24d87611ece3cf40e3890701d1001e0008147000e3ae472b817300de38ac2a289e71d7901be3f882f5108e4bb41c1876100dd001e0008147000e397407d8e310ec237b478f41c99c62116c78340fb8a8a279c7834007800e03ec711854513ce398207dc7f102f20bd442392ed07061d841978e78800f19542d885b700ae09e439a884f0926210c3f887610aee001c2a289331c75001e0708baa8003000c74086811d1208642dd85b10b521e1c3c485b701f6394c3128e2702f2116c746804100d219c425f94250a4e1d84755832f03922144480880928ba000400389071d424f5c5af8dbe8393086497692d3070a10743f4860504161654958816f8aa6448a07dc6810432000c1968057132e3a342a28e2727621d842b08eaa810700e401b800308b2020c7448e8104321a0407d80a10c4a394c9d0827881f7000c7448e81043203ec7298173065a4f1a07dc0031d4e0f0c1da831d0d4616ec2d885a90b6e18942a58e270a72343c249877b0aa24ac2041c03700721a8c07d862501421dec2a88039006e03ec00183c3076a0c74689800307860ed418e83c70b5216dc7ea849b092601047a18f510106071c0be8f4b0a9601a471d84d90a72374413b834c81f700dc01c80fb00c61a8c0b0d3e90ef503ee01b80fb0071051e10f82131d7103ee06980658b6216dc2ba83bd07860d7c00183b5063a302410f804d092605ec7a88ec11cca0774196858119f901362498160807300dc00285b10b6e013401c876d0ece03ec05086250aee24ac0a3816101a6123c070806482c33d4417b8f0a828f000c74880d3091e04f6070800881f7013401c80050b7616a407d88f3027a0384409413d8b6216a433380410f1a1e1c3c486e10952185416887e881f70f0c026800500721d9c01b876d01f6000c1da831d0b5216dc2a38d1d01130f0c1de836100060ed418e87f7027a14d478e8ed301123e6209ec3c3077a0d847838ebd01123cf207dc00307860ed418e83c70b7616c41de85a90f0e16dc34980db1c82288c35a827706c6199c312854709d20284968808b1e66377407d85351f0903ee64d8b990136)))) (q (q (ReplayFast.packedGroup 6 0xb64385802d0822103c20983f9075a1f8c92187a50a5e179405f8a3b15b229a45258a59136a49ac5598aa10f0a0b5c11283d71052496205fc70b0fc614bc00a8023005a0eb43d285e5017e009c92181370822103c20983f9068a0ed45308a6f13f2293c55589bf15820f5c16b8189044a496404d8107104236e444743b5876a27340d7899e876b1e141eb83b513ba278c4e889cb1322496416b82251d1d0ed60d788c70366254a1a2c9c5035e2662016c02d076a10e41a2802d0ee6016450f4345805a0ed4219405983a2073c02c8eed1d0a084c75a405983a2073c23880591d3905a62728a3c805b074c0ea816907d20f2c2d58345005905d60d78a1882d305a41f183e702ea0b64271417589ba05a421688c682d328f426e81750d8e18dc00a81d3003a075401183cb087216e42d5818b0b7a026405f80dd09c20e5c280876f02d201f488f942482d3073c0c58501003a009c1c8815b130e14b41238e2502d23942296ce2d02d23962280c015004e060c09744eb83a2073c35f44dd88660f9c50f843b039e074422786450c7e18dc32486b50fce01f426e44e595b61b2c5524175805a49d41f383e302ea10b416c88c709c7191431f86370c9213766e28987037226e226dc1d1039e191a1bad0fd230609147e9417582ea287c322863703a2073c37090fd22a2083c8c1417583a2073c26b843b0c8a18fc31b86e10eda25d400a8027025e0dd40e7817512ce0bd417c913286eb073c1ba906120e60bdc82344d7889e287a259c1d303aa0f9476d9397079512ae322863f0c6e19246e243a78c7e18dc35a42d985b20e9c24d8015003a01fa254c46b0a91126e28a861c892b3b6c4cd826e874f125454281b113e5094e49b893b10be228412983a7084d125616c898688b3191431f87a908b21eb21adca8506b62b6a22dc5d9156d0b6650f82d908b60e6c542445b8c7e18dc0e881cf00fa1ad422780e10c3a2a1216cc2d915b627cc22d8a5b06f2287a22dc45b035a0ffc24a848587aa109c44f893114b626e42cb8ba3090a2ae224aca1f13720b0c5d18a3c88b706b422d44918bae50ca242c9c3147a50c4552445b8f8e0d6c18789b888b3106437b435b8f962b8216cc7e10bb60b641fa94350c36068c26d87e1286a191431b865685b30b644f9835b0356261a1adc027002a0b64097835b0fc2176c4a9845913590d6e3f085db0e4e152c1ad917088b3163c2c189a713621454a0b435b8fc211643f0835a88b33dc439384d70a990d6e32286370fa63dc41f986e285b3176c1ad943313e60b641c99489077a116c20a845888b72a34322863f003a008c52186fd019a1bb4062901a877b27cc0d689b885b30b643f085db12422b2216cc7e10bb62484a19845b073618fc324875f004e00740b286170b66186c52d878703a6073c16c83f324ea106c16680dd04dd0b660e7801d0fc2176c490863f256e0a0c30d85130a2a034c1de8581146a0764509428385060b621adc9f306d60d6c22c445b8c7e005400e80270c9205943af8185102a04da22cc7e10c7e18dc0e881cf0c362c5c28a80e10d6a113c50381ad13290d6e1b587e10bb618fc00a801d004e0eb43e992a3026e10fc30d818502ca0d6c63b877c88ab055c48a443f8fc22c2a21ac4a10ae50dd60bd89668173143c30d40a9882a08b415a818b07e20f2c17082e306ea02a405c802a878b18147c68b5881f70ad407d82ae87871a1c1398e20877b175c39387e10e62079c9848f7c870b1e0c2e6888c860f11cc280419797fa065c6a38307036a34ca1a6c74d0de24a62180c2bf2661065e0cb8307069a34ca0cbc197060234fc2ee87c7060e34cc30d8617061e141428985eb0bfe352c69e8bfd1a861e143e585cb096a062428d8d49112a4a24a1a88a7012e14b2180c7c7060e34cc0d083f5061e35243e58d4a832f2e8c65185dd060234fc0d094750242270c1fa80971a7a35242e894310d9612d449b88a709a2134c2828451032d0c061808d4b06af1f6c18743018bba0d5c6a483011a8617fc1b3c7e10c2d0c061ab8d490fc20c021abcbfd0bba2e8c65193d519fe21b449b88a706ce350c28d893511ae24bc38885cd0f0a06242fd8357112634f425985130c5202d407c84e308a214f21b3c5ff06cd0d5e2fd81890f0a146c9fc4307870a0f9c1cd947719b20d5c3f18d49077a352c5228d3f060e0f0ca1b83bb19fd0f0e1c283e7073651dc66c83570fc635241de8d4b288234f418380b31946001ca1843bd8fba0d5a1c2cb4317fa0e143f38357860e2ff41f38357168606cc6a38105060609042ee8d4b0c32336415585ff1a86057c376814121950d5e1cd843b05a20d5a1ddc00710d90d5e5fe8357293e50dc9528b43070b06cc6a3435787ce51046518c5f08760c1c67f835703b20e141c3c0db25110e1669e8ca31a921b943659136860f1f1c1c387c7070a14bc38594350d8e17a41f38cb7251203e404b8241271233646518a2d027233fc62f83d703b2522c42e8877060e0dac21d80df0c110e166a487c7070a104c6a587c9070f30046a343858f8e0f9c1208cd9288234f46a48bfd08720b4465186e50d960e146a38105251a352c37c80d10dda0314818438597fa1f246a586cd03662d0a127c24f21cd0dd61168374870708b432182cd06eb0abc939875904dd0da62a584dd0a8d0d9e2e686150a0a) (q (ReplayFast.packedGroup 6 0x13c3b8909b232e13940b68e5e821b294452f87cf14b100d650f804f002a00740e7905921e6136c09b80350ee21dac27591bb05f614e432f86ff0e2e246c48c881725be121403f81c502ce427c073810c890b121c2569335233110c6205925a861f0c3c35b442f8bba4e12215c4170a010c3e35f89ef0d6e4bcc0d8898082eb0fb43a2404f890a0b4431b864502ea1b8451e82cf149a18fc37b830f039e038406a80db0aa21654027857d09ea4914125913a809f036c070848505a218dc3228a1f02ea1b84217842b08621a942de804f09ce05a22bed0350496401a218c485143e0b3c52686450c7e1bdc0e88431085e10ac2be927515c21bb432a459581b60354242830f0b2a3e9c6da8db3085e10ac93a4595890a0b3c52680c513e515460e881cf001215441258fa31fc60a447df4551a46e45ac148902c82eb05d4242ca850dae154454286450c7e18dc00a81d3003a192401184850f1216546e283bd17460b4c20c869e890b12142dccad10b2b16545424485950a2b8420089f3090a06c44c34485950a0ef40c88a1f15b60c3c15d93d514b60de4242454f87ea191a255c2d927aa0ef2187c30f0f8e15bc26e84aa84ff09fc2a8835a861f15bc187450188fe1d44280430f8f8e191431f801d039e008c18782cf05a21bdc3e18a3d0b66180c066857d07c6287c07085b901850c3e3e386fb061e153a13fc6450c7e18dc324827f1b8912ae35384aa8df7191431f86370c9213946e246d78c8a18fc31b864913e606d46e246bfa5e6256235bc9d325e62a022e7c3df28621b2c2e744e589ca2a12355c37306fe25a205fc0bf15ad1a9e56d87c915c11a962d485ab24e91a7e0ef82d88cab195478d82111da102fe05f8a8d0f922a2a34cc9230d0f01242a64685952a4f9a33cd3ad292a1eb21acc7e122410186030803f0ce61aba1aac35906aa0f2a335c2e12921168633a88e28783174425a85a087071b2c78043158a1e3a6a136c6650cc61cc2054c415059a445c11682af04020e0c335867907660f2c1f280a90c86080c136831500ee1a140b583c103f61bca342c6af03f649f233cc415059a445c11682af04020e0c3358083031a0f2c1f280a917ae19e4635467b81f2066233cc1ad17110c563c0867916d60c545e64679835606c45bf466b882a0b3411682af219a190a022c04500110e0e20a83af05c20b8c04183828cc3105411682af04021e1c1f98661010606347a9466187e61e1c20a822d07664bf41c1465993922dc222ac39308a90c262fe830882c30ee40b041c38006070a32bc197174107ee3ed81fa896f1b5425b44a5894a203a32ac0031d49194e0018e848c9f10244684293874a0a4a23ec18908f90c1620583048c9b34ec7fb43c78732252a0b0c3c702c1192e17187088c8f1f543e9462b88261f7415b46278a3e1522304ce2112461a1a280c1d503a214022f2c2e1029e4dba2ddc93510ee15c22dbca3d03a6073c15d85b70052153a2dbc3e5057605d424a402f857600bc81b828522ed15f60e981d50f12104c1e5402987e200a224ac6450c6e074c0e784948ab70b5c7b144b382ea2a12238c4710965136e0e884db0ab6452c10991b08ab7083c10e916e896731244d141758fc605d221cc4b3005905d61f487870c8a18dc0e981d50afa16dc1e584390b5616cc36b82d1290e1b8c4e089950ab605d22dbc5310c8a18fc20986f5081e29345708a6b0b6e07d450f45b78ade074437691768adf1f1c2db856f150a0fa42be89f3035e26e22dcc1d914b516de322863f0c6e19242ca85511b8916560da89f289c3180c270457d8c8a18dc315457186da0b5c908456f8aa212aa13fc27f150915461f782d88a9f0ef4542454587263d1229dc6450c6e4e2405e86de8a5b1f244124501a5360e4c1b044e58f9e2b6a271c5ff08b113863a7845889bb038430d44d78a26116a238c987036e26e2216c6e90bae38421a2c2d71f7103ae2e380ea863b17bc3da427f8f9a2b8205fc7cf0f9a2b9a016c0bf072e10ec01683ad017e07540e78397063a07443b684d680f70d1413f807b212109fe19c827f227d0d168c4827f213904de0e881cf21e6189c8c540bf805a103c53589f3026e02fc016841108260fe45708a4d05b2062451e8a5b05ae0f6c3c186450c7e18dc324822526c624ec6e285c70f92507a09bc13713e50a0637680c528d504de16c8137130e191431f86370c9206cc6e24137918e1f8c56d40bf817e2b6c09b802d08260d142168281118e06cc4c64281885a0d1409b802d0502231c20881b312c90a0609b87c9085a17c41a285c7005a103c1fc801d004e11c43d9948114b6231c0ad8281036625a2140c3db03a20b5c140914b0672427a140c1890f0607440e782870502437c8479363027e24ec4b182470f3900be375802f05160a1c8044471885a0d1409b8471118e06cc4b34471928224c43c1802d081e11c45148025118e299c4b4944103722682238c941031200b41fc82d721f2231c0d98962885b0d1409b85c70f0600b4208840f08260fe40e881cf138a27344fc89d113960f7c2f787c905ae0894216892f0f3a1bb43da894121f23ab41238efe885b24f444787b51dfe0a1c76b434593e628f452d802d08260d1457043b5844a4cca1a2c02d081e29ac0c4802d0f8e104452682d70f060fe487c8941021d04de16c84aa817f) (ReplayFast.packedGroup 6 0x11142148a4503424b04a3a8dfd079a025c385879b125e224c0c480b503f510a61b382c715750ef6084943700e2039a163c58b058d0e9e4368a5c86cf0d9c4c4438d8b1a2aea1b3c1b313e90d6e112843085f71b2c17d4341a8620afc9314339829e054c07341fb888211144ea89c713be1f3c0fd432380c64f142bd431b83be2b4a18bc1f506810bee22084450ba24f0ca1841df83be5234543427f8bfe4ea2105c053004e118c2a441df84fe077c17d820b062e2a9c011c0bb00450c5e13f8513154d0c463938368861f00042df427f84fe0d5c10542d988d651b213fcae305b21f8430d85050f0a0b6413f8447088a27d40c485fd061e1f4c9e88f7107e626ec3638a3f0ba6026c4a6430f8fc20b6616c82fb93ea06c44c442d984fe2b8c10594752582025c56e81df08821f2c16c89db138e141c1c142d98ba21e140ef8441088e11140c485fd1122225449c88a7286213342838a2e8593176c1b3427f95c62aec3c28447088a172c10585dd13ea06242fe8893117a2e8c2e581df0882111454c8a3f0b02141c56584cb12421b2c3f08adc841727d40d689ba83bf077c4fa41fba8621b2c49b88a709a50056166801483bf145430d87e703be06c454341e58bba18520f1c5d92585077e03e898883bb141430d41db896a11f20eac5db0b91074e9db8e6e83a3039c89c82a0839f044407341c98ac2157485141c584660a820d2c5cd06de05a616b942082974e2497083892869051e3ed863c826f428c2ae90ac802b00543304075802a01d2097c01503c904ae00a820a821b00543fd40e7802a1efa05fc0150f2d02c600a80b0814300543824017802a005a04ec01503c5022600a81dc810700540e4407b802a052a037c0150349016600a814680af00540504053802a0272027c015011100d600a8082805b0054037402b802a014a013c0150055008e2ec86150b5e270c05a801da7da135a00ac01d002a00b41c682d8803b00b402b85b8802b009c016803500ae005403d80bf08361f6c1874015809e287c013802d006a015c3b98059073a00540e9801d0046077c23840bf83a2013c1598ee3075a00b402b8035061e11c4067928c80f701ec7e1802d006a015c1ce812b08e101ee00e8035143e00540278027005a015c3b98059073a191431f81d300461bd43ed87bb03be2dea016c0bf006a009c02781d103aa04bc1b0807b01ce043401687e302d104be02781d1143e073c22780270eda00d49db82d9061e013c01383ad005a1f8c24a40e7809e074450f81cf089e009c3b680bf006a005400e90e1227e462403f84ad094e076c243917b038a267402d893e817f013c0e88a1f039e113c3b3802680f7013c2db80e7047600b201ac04f03a2287c0e78035089e18fc31b8974806b0e6402b80e70069015e0138a1f009e015c3b98058806b009c3b9803514a2009c3b78183009e07440e781fb030201ec17d87690726433c83b90f10672298a03dca1f009e07440e790ef228e084c8d74057804e013c2148438806b0b6436b4027943e013c1648027062202fc13f40278592015c50f804f002a009c18884db017e04dc01a877100f614bc09743118ade015a164c4b300ad09fe09b8183006907ee50f804f03a2073c81e904b0426415a02bc04f00ae00b40b4c3e5092902fe05f8a1e825700540e9801d00461e2420c81de80af015c073ca1f150a02fe16185b680af05a40958057017e10ac07386fb0e9e138a05fc1690256015c50f804f0c7e18dc00a8027017e0d6c26d807b0ee21ad4256812f026a178c96b40bf82d2015c1c9839901ce0b6405f4169943e013c09b827f09c204aa086ca1f0d560434531412b83f60b2416c8399025625ec4f481b114f504ae013864905920b6402b81fb062e0e641c6807b0cb60c6c1de812b0a4a17740c583110c7e007495b804f0c8a18dc00a81d3039e008c3a2802916ba1b9c0b4804f0c7e19247789097233e16fc2b386010ebe03a218dc04f0c8a18dc54589d314c6051484d8791212e11c429d86e0859307ec02b8183061d07ee31f801d256e287c0278137038a0b2437d8a1f009e074400e8027039e0d6c0fd816514d60dcc53d855f20ee084484342c9809e015c50f8a7f212218fc00e92b7038a04dc37d855f06b6013c0e88a1f039e113c1d384ad095e180422c86130ec6175c0ed8aae838b287c02781d1039e43948a0821122f904361bb896c81cf01ec0c1839c80f70c5c174836b143e013c0e8801d039e43cc8a584db033613ac32f9439095a129c8dd84872332469c29a82c880af00d437d8057003a009c16c8f1505b200d450f804f03a207540e7844f06360c841d68763225a09fa02bc057143e073c0e8804f089e005400e807b05b20e64173807e80f71bec01a4057806a287c02781d1039e015c81e904b042241443b8876b0645015e01a804f039e071483b807b00ae1dc4877405782da039c3b581cf009e07448678057267e43c434486ff27dd01ee0e7804f20ee05b4870807b064243bc17c810c838b00d402781c5090a01ec0b68179212112160e78321090a0bec086c2d9021901ee02781d10ec60d9403d896914c629b425587cf14d1121650f804f03a2451c1089186864707540e786fb06b60b64300905f0645071601a81d5039e0e9c25681c50e160bec29c854d14aa29dc19183ed077907161d384ad090e))) (q (ReplayFast.packedGroup 6 0x1e0de81b503f22d343e38007082214c43e382b7096507e60da81bd169a18ac0da81bd169a001c2088205059e07e2102c1b5037a2d340038411037a0b3c244815d072e08145978b6716d20f143659431126e24e445387850be206242e284b50e664f0444880970a524b245b044cd8f8e525a1b3cbe30d9630920dec1bd03660d9a255c129023210c606480cb004d0e0e22993c086cf302c0038411059e1b4c957815d0f8e07e41cb876f040a06cc280851d0bc64b242a3809708a22f8c612850907050816167822d0051001e330862b000d04d63658366819b100c0fa8294805f03142184007805e001c5ac402f800e06cc60c4007800e2cd40d98bea800f001c5b480070cc21b641f3802f0f8e12ac2b285e90d522c4c5a18a75167606240628b2f0d661bb446484fe805f001c18d8b12800f06cc61381b30cc21b641f380070f8e1334a1a852f196e4a2436387290aca03e404b938917e62f5c0cb949317c5001e36c80072512028c3309389012e32dc2f4840b0f0a06cc1f385c517c608943f192430d5250542b28bf3026a1be406686c7040a065c1eb82d70a1200bc2cf400783661b7c00386a68dbf06cc36c93410a011b663698aff035e2c4a36bc1b316f11b4e0d986bf83722de235ec1d90b9d1ade1dc802987ce02cc014931510751ace205878526151ac61f282d111351ab639b854c8d571bb461346a7984a50c45f146a58eae0e4479c459587c2165234fd169042a475a34ccb2f28622d9a344c3b71b9511b65ca86ed178d0836236820c8d0f063489243c18f060f0227fc50909fd0c5622e831486871f841a1432389420c8a0fdc74b03f50e9e1f183a684a70f44129400b8916002a0f3c5d703cd04361f5810c815f02bc0b582730d0d19ae15f8b2e823b0db416b811c8cc3196c32fc1b5037a2c4a180c3d106010d061ea83408cb72d340d98c0a8107178c2a385490106013c25d93d88aa32e4c2a88c968cab151471a46498c8a0022323c04108dd17b63a986a084e309cc50d827089ff17b427f464592ba450c10991a88c7f1e8c36993448b2314742c846378cc63cd2316c5a32775184e1df80f700d108c69f082308c0f08bc15040498f4201222f3c041007a1522118c2310ded172602f806325a9171e13a85670dbd16f69d5936506c905660ac866a82ab1cfc0aa87788b7312c402094028b6f3bec3ce859587b62e7a2c6cc251df62de22bec62f0d59042e3e0810a8aef063496c44a98e5612a22b7c68d0eed159e13a866f04dd11b631186931bde50b2106c46d0ece1a4c10685788aa30f6c1ec8bae8a7b5134873453b9a5e34b42298d2a8a4b14d46b045019626163460f4231846209d2024c27502d6012403444eba81a4eac22a44e789ce170a1c0c5a50701139e9d78dfc89cb01a415044e38d621acc015448595ee06fc2a341558e9212120a8c15502a113863888c1489b714742ef89a482a3054401344d5984e13363e48c2486371024062831a899701a41e544b396d212ae3e48b66868b0dc41a2449d8aea4d942bb41358036004409a449587e61f4a242c6d90da600aa238ce5512851166319884c84c349ec436425984b209841e5444781ee009a222c7cb1b4d01d603a862c888701d448f410181fe040468d444189621a6c6a244399f161fb45a5442b85ae2f6a214c7c91b4d0e9e20987dd28d10e8e3e48da4874307641b79102871b1f744634367a6a61cca18dc6ed0a121352171c1e920661a6203ac075063606bc4fa41fb85c641220efc7530ef101d60ef8ad3137601d456e81fb071a0bee9448cb700e2073a03dc3f50faa013403d86bd025507ee03a8add03f650bc4c441fba4860d9a03ac1fb00ea0bea1c6c38d13110bee30682fb07ce1104221860b0742263c31587dd12fa15942c280d312b625ac0af8145216e42f424e90c28743161c0d989eb0c5627ea17dc2fb06cf06f40d989d485f725bc0da895a80eb07ec2e38783088e11143038075125e224c0c482fb058e279217dc5c7088a111c3c1860703f601d4497889303120bec1b3407585f618342e38075148a068409083cd0f361c2c6fe83a114e629f460b858514e10e8603a82fb036a0d9e4e189de80eb0bec3068075036a277c48889e510da273a17dc60b0c1a181c2e387830882111c222836705f6224c45e84cd012e10aa17dc3a30c1a182c1b382fb097e062421c8d4f13ca171c30683a10f361c2c4368a5d023e10a21d1c6070c1a182c1b385c705f61e0c2208447088a116404b84cd117a229c44983a30f361c2c9548441074e047c7198539139228da1d3c3a715751166306860b06ce10aea1b83a728ea2aea1b3c5c705f611042228937114e133404b9475286e2aec2e38a5d06ce03e40ce83f1147d10a61cc832086cf1104223871110da02ae99b853c80eb0d9c03a80ab0be218ac4ea40ab8c06171c3c18441088e11143158a7914e627542f380bd122206245158a5311261d3c1ef871111aa24bc29e879b01f21f1c82f924a80eb2ab45478ac30bce4acc2c58b73015601d454e436786ce1b34566857f158507ee0fd8acb085215fc305842a88734b044e3442b8f922a9c17d8a3f26822aea214cacb0afe161c2144075822201d2214d441016a10a40da8a7928ea25ba214c42928ea256a214c9eb0afe27921b3ca7d0afe29e20fdc3670f9217bc2e38783088e) (q (ReplayFast.packedGroup 6 0x1be47c48df1249e44c20b2c013002205922dfc5bf05a237c406a80e1249e1b7210cc6e10432087c108916c843344ac10c90da8dc3478c87e821322a11b7631580c28b7f18fc03d425f8b7e097c63446d3a192377c39c463f9ada06c461145f180f201cc01345bf86fa0dfc683425187aa0dec12845639ada33cc1608c8a8207040c9c485f10ac62f0a049c5bf0c7e024a361c6b302d517c62f8810327121b743f18bc3184606b46b646b380ee07ba2f8c103010601ec16885928a634954066452f8be24b321e0c0c928390b86170811527350a666f8879484bf0dec629423988160a62081c1030a5e007c6b6410384be36b42978d6d07d234843f1810307364a2c2988c8b249e491c6a38cf30df20dbc1e041038a5e35b43f192431b3a332c69083d704be36b45b281031916493c7dd82391a8e0b5c17e887310ca14c467986ed0199097e2978d6d08262c5c2978d6d04be2f0c5b285638356308a00fc39707d21c54394801e8a5f308c2b18d9525c214ba327c81928b613a218fc1e102460c7a2b8c4272662100467a45639846107425f81b100f513ee76388cd09f50ff625a81a287831bb487f43bb859a08b432c43398716158a03dcd951ada01ec611432b883e47c20efc379279901ee03d84010f5e0cac4a8808303be0f046d585d107aa437466581ad1786322c16193cd06d60dcc1bc8d470ac634820efc07b0f5e0cac4a880831b5633cc0ef852f268227246ce83bb1a41077e6d590dd03be332a195cd6d0656020a07ec7850a3603f4763432b85f6052a175c40124b907ee16b836d1ec505561f9815480f701ec6b6411da8ea048419c818480f7020c03d81fb05d636b4195811c87830b3411686590a5d04766d5811d0f22308c08e87c70782351c6798c8b0a5e0b040fa837314ea0fc44e480b3033a168c69080f905ae15c4439887f067a1cec97f864e823b308c1e08d471b56174408e43c198460ff43e383c087fb308c67983fd1b56322c160852f268227246ce8d210b770de42cb42eb9b5a308c17587c71b5617441e08d470a5e0f549a083f1139202cc6ce8d21033a1c4407c85bb0f3d0f063a8816314ea14ba175cc8b1b5617441758cf3065708b4166865902950bae1ea83fd05824f341bc8d211392052a08ec52f26820fc44e480b31b3a047469042518ba24f320fdc07b21ba1b940418ccb1b560f442e88c2303120ffc1758d4719160b0c1b993cd035a17ec5e181fb0732348492782d706561c2c3888d9d28ea025c68582510a32218c1e041fb9996322c2f981fb1a42036ca1b45f3884a1aca1a0c5f323690bae041807b0dca43746658c23072606b46458bc30ac607ec69041df8312089415f83fd0ba21e0c1e883412366173c0d6892f126e2f0c447885f05d64f6c0ef8d208d67108c8c145f3883e47ba2c3c071004d158e16d8ea883f70ba40ec83791be243f20efc097286d01ee03d9389029505560ef8154825701f41e1407b810636b403d841918461f540fd812b0a5f06b45e1407b80f6052e5e181ad184501ee3ea8ccb19e60afc2f49289196e499c2b1814b286a14bc611809701f234846a3807b0d8e1c2c062836d1b464e5441785228257062c2f48cb724ce0fd40a5852f025604443818ec28247044c09180268ac7052ca1a93e1260907ee7518751260a0e4c2d685a30de21bbc0fd802b0e4a4b9439844d18dda1aca1cfc5630a05020e041948d16c90bc611282bf073d05be365816f28610ae611282bf005f17f401742039cce50c20b7cc45126d020e5b2816f0105068e2f993f082df2e8c3698b1281072d640b7878f0dca2d941788b4d165e2c4c3698b350bba020ca1985868107177458981890d960f542e88783286224bc49a8937127a21dc45384b50bf6224c28c86c30a0a145426893c101a6025c228845303462d2c5b083ad07620fb407c84ab167650cc2a38b690e1610dc2b886eb16860ae4100820301051b0e9ce938516d22d8c335c55713e10bc63c787830cd60bc42058529169a2cbc58986d30d320f5436582250b9e0d040c4892f126e223c175885f16764ca49ed42f196262da41ab86d282df2d645b38b650d861e1437087870bb62d3458986d3166a06242fe81ad03160fd465b80f90fc20fbc49093d1288e052c59d82f116c62d8438587250e3603bc28d816f136e105440085710cad1b863618b670cd62c4c3708b2f07de1f842058b4d0da62cec21186ed018a4a2465b9447286a4dcc04b80f90e161b1c9ca88668cd719ac5a646e1965e1b7e2fe8225005f1bb401746d3969a06b457f46c396d21f5c5b344fb8be612d428384fa8a67061c92c851b0a651ace06286c28d531f7427f425f8fb2097a34bcaeb06f22bc2344c5d70a95045e1f68bb9022e198607381a28be31a5c9d582b28b3f1d3c0a3458796d214a65a687cb16cd140644280cc826308cc0134043808604c212fc4130e32097a27fc3e7048112ce2c18c1e88530f8c2b243cb978e1f245e243a3874610a46d4401f8d12007a1a3cbe305862f5a12fc3e70826062c3c487d9286a32dc94485311506052c9f0825f08920f2c1a38706820304045cd810317791226168815c87530f3c16181d91e1a0ea417e43c587ce226a11cc3e904710ade1c882ca840b15fc60f41f9836606f42c38c20837b001c5ac81b3000e306209cc7e30271001e00381bd1625) (ReplayFast.packedGroup 6 0x1fbc0dc8175003e06d41ee8339077a04d46538d551ac634bc14d8d5c826b075c00f81b907ba0ef4a1b809702ea06d409a847f0afe00946ab41358afe35a2012c13500490f763f781b51aca0ef42bf8d6a819708cc36e80cb00ee009a0ebc1b5035e2eb40dcc2e907c60e5c295801f09b60e5c3f783e303120ba408f89111076025ca1d81b9000e10240eb87850afe367c66183dd1b1d075e04b8cd3044a36bc3c181d71b31136e1f182e9072e136c295d47704a9136e0d78609177e0ba4a1d857f000d007e0da81b3003e136c0ba8bb70fde06f45a3857f0a55136e00f856c89ab1a9c60c44b980e20784782447f8afe32a2232cc1f0afe30821e5ca9507964faa119c233019212e405382a087971a742bc43a3a4921bca13cc39704f10e560fc81bd16c50dce58e8b3d06e62d12098c1311d750b5611992c684ab001c16a81af04aa2bfc12a87ef05dd0e160da8b4c85ab2c4c12ac1b304aa0b54a2081f885ab181423281f882ab18cc317875e800f001c2b8847f184206cc0d7815516c627245e04155984206bc0d9840903120f8c5b18395003e05546648da517821e0c488811f286e364c04b83dc82ab1f1ca4284130745001e2b8847f05aa12fc0038385035e0ef431581550796173a1eec22503ad0e1625f8007072a0f8c1de815507ba0b446a884330f8e0edc209838487bb055425f8007072a0ef41f1862b16f22f8c1ee8403081615145ff43dd830e13542e2822501360f743538c2512721e0c3ff867b03ad055625f8155000d075ea1883df0d96075a1c2c3c716f230946138c1f0bde0e1216ac2d50d7e06bc26d83bd1775136e0d7891109b601f42ef46dd81c601c405846bf85aa15c40de944109d90b5616a86bf183105561ca87e30e52055400f4531881614c418e46bf89b6193e03e80d30c7f162c60f458780ee161a16ac571037a510412ac6bf1625075e4978937111e217c16a81d704a914ae0fc8b48870b061c25a810f128224c41c2852b0ad516fea2980cc8b772304071456d836a15b22b8c5711ace06d461045718ae216fc0da85ba8bbf2efc2c58bb48b9f2eec18d8bc68b7706f41de85ba8b7f15c40da857102ea16ee0dd8b788ae3302c2b881bd077a15b22b8cc0b02ea15b60d78bac89d3048c190447f99aa06e60dc8beb035e2e541de807d01a6161467841b999aa2cd40fc8175036606e45b7446582ea2412224c1f91675111e64e8d192862349a183cdf1089d0c166b3857f1ac10bbe2bf8b60854f0afc5c842a58afe2efa14dc02524f614b214cc03d27010a4e972928682ff1b9487540bb817618a43a28111075e39dc0bf40d18baa1e0c1eb809b01a250c44978939111e1ffc177424f881221e2105c5df041508e609782e101610346365809b1d9e50c2050c0770306111a03dc0a100f6034416782d10576332c6798dad0dbe308a06fc86d0e22041ca4c407b9a42035403d40d982760a4a03dc0a100f651045e18187059e0b4415d810301b2144406f87dd0549036605082d1249e18ac14c40d181420b3c03d944105a20aec081829b01820344690926b1f12332c6d58c2319e6322c6d683d7044a1e0c20483050472170489a873b10d6351c16a8835081e0e44702830881a3348414d80d101b201ec0509441059e0b4415d81030826030493587c7199636ac9278c2319e6322c5e183d7044a1e0c2ea8409049e1b1c70087c30f521bac2e087511a8d0a6e05082cf00f6510416882bb02060a6c690926b0f8e3e2437c8ccb1b56493c6118cf3191636b41eb82250f06031418285c120021cec6a3903325560e443bb429b9a4201ec050944124d61f1c16782d10576040c14d851101be0a962828ccb1b56308c6798c8b1b0a0f5c1128783081203142fd82a50dd617049b98d4710d611fc45f83071b450a966c2924f089251e43e1856d1b46168c2d784730c9e3fea14dc07b0142510493587c7059e0b4415d8103199636ac9278cf319160f5c3c18225053617046a3847f05310a6e16886eb28f20a62127c2250f060f5c127945710ce0b5c9b9829b1a8d02860508d6c853f4a746a0427d828a20c4291425f829e3dfa127c3db0f0624c412741e98d8e3802050cd21020636ac0f480a082ff009c0648ef281430aec050807b191616ec0bf41e987fe308a0bfcc231b3a18fc0d68b6513862f0a050cd21014201ec6658c23035a32d2050c1031b5616fc08189510f8e08ec169949704fa07641bc807b184605fc75193050b4616bc152829f054e15c43a883930bca4bac05080b109d24b1c232802682ff0ffc0c48da30f0608ec1e7807b1a8e06c412f82d7028a2d943c881ad10ae2f0c12180b5017618a40f48fb302fe3eaa2dfc103047609f40ec83791b561b1c08189510f8e308c12f8751260a4a1c97283930ae306c45b2425f879e01ec6a381b105ae2d940d68bc3138618a46ce80f904be4a1417e425f8e22373a03dcc8b0b9e01ec1688cca80f7348403d825f0b9e1b742df82bb020615c416690dd199a32ec6678cab07b61b822b8c2d30dba16fc15d807b04be35b41e78571113e24c437781031b551bbe4368d9d036e4d045e145cf8dba16fc15d86ef1a420b3c08182bb03b236ac6ca85cf044a33ca377c10304764374372807b0fd2097c6f8913703b2348c68b8d071a4a325c370c5d1279d1b762df810312a20b4416786e521ba))))) (q (q (q (ReplayFast.packedGroup 6 0x67a102c745120907e65808ae915e60a0457741dfa1f220bc12741d79942315c0ec8cfa837b11cc6a641bb818a07e20dac14f208906be25a81a3117a0e0a075c3b528e903460d781df01a21aa418240d1800e03440758b3b03be06bc2098255036a034400384ed07ce06ec5998b5b0f060f6c3ee8565263e4abc58f8b3f16560aec11284b88377077c00381b504aa06bc276841301a21f7498f92af05762d9c0eb8b34835f001c0de80d116c6077c18283e7035e0b3c09e889b072e0dac0da80d1000e0bbc5b441af800e03440758b3b000e03445ac830501a2001c0dd8b6904aa06d40c480d1000e1e142068b6707b606bc18d8b43165e081434c431b9652080c59841af800e034412a8b6703be0f9c44d82bb035e075e59381d7165d06ee1828007268206ea182c1b5000e13b2177c0d10892156c5a1425583be001c068825524860bba12ac0070729077e0da80d1000e0e120ddc0d105dd06d600380d1162506be0688b34803f0b0c0ef4007800e06bc00f81bb05a20f941cd84330772095405b82750d8e0fe42c9838d036a001c6128efb125e24f413e831d184d0bfe0c2807100a509560dd801f05a20e341f281b5000e06bc13e86f9073610cc1dc807d04a90a96498882307c23bec0cc86c7012e2b1212ac60504aa034c28b8271240a126424592351672486a13ec6ab17d506ee0dd81af000d09662da85a709524efa0ddcc0b0376001a12ac509183108363768ce083f335546978d5d096a13f20e8c1f5005104361c5810c83730f3c160940480530b5c1b78168800f007c0dc8029003e06e41f282d1071a0e6ca3b8b7908660edc0038b95178e074418d8bba83a30f941cd82d108660ee405b826f0ace1aca003c007078e0a920e7c2d1255e0ee432c402985a227241cd815d077200a20dcc01f005a06e45d641b38e7a06ca0b4c40504f9037e1ec80de82b317340b4402985a200a2017c019005d055e1e7857e808f270c02340038006096209ec3e728ed03ae1748254800f0ba400340d182ce07e2017c02103a1008e2898022804b106c265401f803e00940d78be2804b007c0758157148a2e4200fc07d004a06bc0758157148a007c3158bb50b0a2f0200fc01f035e009200fc0eb02ae29145da8b8902ae007c171801f01d6055c5228b9f03b20e6c0178585178213ac32b836f0742182c00480d108220b3c0da83b105fd03465ca820d03ea4342017c0eb02ae2914012801f173e2f1c1cd81d9005e2e5420882cf036a0c1c1d88585178213ac54a8e4501ae24b2012c02508fe2f5c075838d003e37c40ec860b0279009623f8bd703b2055c0ac8c2501d629145bc8187184e00945f5840b044a034460c801f1be20c140e78c210c161614004851118250c165eb8beb184e2ff43558530804b11fc5eb81d901d605640da83b1184e30940ab8a45003e37c43058009060a144460c92e700490c1616784111826161461081cf05ff035c722415981d6490c0abc1570c9e056407586cd07ce0e6ca209477197a334c18d8c92858f0ec40fb41d7844a1af20abc07d02b20b1c07583e7073651dc3669441003e075c6cf8d1d1b42307c6bf8d8f19de1e0c1ef840d03121614a1882251b3624ec9b182d7032e055c35242c781d60e1c2c94159858e056432741cf88aa503403e93aa836b0e6ca3b4159835e2efa075c15901d632b20acc3dd09b6056402380eb0a55056625184db0dca0f740ac80eb003e06d4090811d103e4e0c6b3809718160ce46848d6f1a6631aca188405028a0b5c1b781d9125e24dc87e9137208e21fc45387730c160cfc2678337225506d6075830482df0f5c0ec856c82b3136c6ac80eb836a2f8c0da807d003e2fcc069807101d6142c23284a307ba007c17f8097015a028c0e780e702a252440ac80cf01b603746f883b7077e0024722852d03b205bc5e542ff87ba51d431f40eb8946136c1ee801f08ca06d407580478242170c40f804700fa139a075cc1b17de3054075893510ee2f4438883d1058607641bc82ff074a165a251c2fb07b911960da83dd08ca048440f8097003e128c2b885c50a9e064408e8c250d4e195c365836d068e094a2e2c54f17ea50c449b88a70d960484364881e8b17073c65b43a986f20ea22bfc3fb265915c626d8c1889c30b0c623411d87260472075d43101d613845f7452d97ea07645ec44a3836a0f7426d8465024250bc40f80ad0146309426a892f127a025c0da8c19184e30840b784a30a5a2fac39d847117f911960da84648adb0dbc80744db89b60f744e1852b80fa33aa26dc3dd138606d432744b985ae0dbc9cc42e1829e0b82017c225057a00ba23fc01f17e511c61c992eb082a097c01343dd87ba06e60da81b887bb2eb40d781b8876b04842f18d0b0a921cac9fb43398d9635ba175d0c10abe487a092c12508c6153214dc3cf05350a9e15f829b86da0baa102c2d7076904d61538b94803f081409a81f9003e2c4a09ac205026a05d441c4279904e2eea102c205286e02b4051811f07da0e6425c4205803e04d40dccb790376302a09ac2e9026a09e412a41b388e2209209ac60905d250ec0038205003f06bc0d981b5003e06e457a81750fde04d20dcc01f036a06e43f782c7077a01f46ae858501a5075e2c580d2837306d40d78bad003f0e9c0da81b903ae05d43f7801f026b06f49b8401f83ae) (q (ReplayFast.packedGroup 6 0x1e0038f8889ab001c2b1407b800e01ea081c0070205020e003808289a7001c7dd44cb800e493a260c00724d5125600390dc88e3001c5674465800e1662231c0070a191146003859a888f001c663442b800e368a1fec00717e10f760038b6487a7001c57e43c7800e33021a8c007173907a60038d9481fb001c6a340df800e3612045c0071a42177406f8d1f0bfe185c3f3808a81bf001c69080df06ae34a206fc1e916760bec0f48b3b07a603f408e83c71a120d4464e81891a4e037c3e582b919a9037e69387cb0f0a34742e6839301be02ec23240fd800e0f1c6848d2103d22cec1a88c9d19fe03f41fa8d270f96080c68c80b91386132a07ec73d028a1e140f48b3b0bee06240d087451a3a34642e5851b096a223407e882f11b215a418443c7800e34840f48b3b020a0f9c27f8d2925160f1c66a41e9800e0d4464e8d210bba06c4684810507ce0c0c694840d03d2186412085ff19aa347c06282810dda050467f824f081e20cc957886905764dca0f4c0071a4206c40f44351800e2e8c690408b9a12022c0d88b3a835f0f4c1a881ae87a7001c6908bf30fce022a1a8c0070fce34820f4c7e71a1106be0a58d088117001c69087db1a521f8469387c70bba29d40458c9d023a011c4e18cff035e347a045c0071a421f846938d1d0b9a17743c187db1a5234240c487c714ea327415c8cd5011617fc3078d1f01be24bc22391b3016a07a206fc93d01be209468c8cff072602ea045c0071a42349c2e693f50c2a3464223808b0a0a145425a89371a26229c1a843d18bae135c029842a879f13bc87b43ab800e020c1c2c1b70356302a1bacbad068f06c45bc433d845a41d493943338eb6385a192c5ff03c505860b082b4858b1f6c1624305883244b2152c3ad13050a6e2ea82a4851f0aec1ba824704923eca105c28f10a90806003814b1ad9076e0a2882d10fe0f720a9c2bf22e5052e003809b029502be0038bc28137026c3ed861b0a2a50cc2eb80af1842304c2c08c1e815f06b404d87db2866175c30d85150195026e01a809b0bb61f8430d86170a2614542d685eb060a032c057861b0a261e140d68c211832307c2998bf281bf0ff468e40cb97822ed42c08bbe813700d406580af006a032c45a81ad0bea1e141e8823b03b630945f987cb0136037c5fe83470535037e119815317ae307c0ec837901bd026e61285d5030e08ec60c84d528de12d449c8c1f1122175c28c809a83b706b461284010f0a061c1e8823b0f962fcc5f58bc9021e25044a4893121f222842b582ed084d06be1018d1881972f1c0658bc082a70e4c0a940cb96f210045cf8bc50f960ae40fd8b950cae0e4c065823317120de40a982c30b2e2efa0a9c51305c21ba417f85ad02a6082a065cbc50f9606242fa8785177612d42e89431125e24f43358892806b032c01a88b4815703747ae4035819600d405781db0bb2144c30a85af0c361f843e380b709b2135c22886c7035e08040d68c25183e16342ea81070a3602aa0d7c0b709ae1b1c28985d90c2a16bc26c84010bd6186c3f087c707a6118c10081ad184a2f5c2c685d506f224bc9e6893d05760b04a04882501c62fac39d8bfd019211c201ac0cb006a02bc3c281ae860b1c9c9878f70835f06bc0edc1ad17c506be3f0861b0a2a14142ed849507e64a8c36381ad1826307c60c81870ba606ba01ac0cb006a02be0d68c26806b032c0ed80350f963bda01ac2010bea1e141e98187035a30945f18c190baa00d45fe836d05ae1cf414d882507563cb44a089430e16307c43a88830bae0cf45eb820f05fa12d407c8325111900d61c98c19096a30942ea85f50f0a061c01a892f127a224c2ab9408806b0b34612858d0ad621b4363870b183e0b8403e80af0069076e18287c70f96186c6128d9719ee14142e981da860b08040d68beb021e25244508384840306b45f940cb97822de40c480cb0bb61f8430d85050a2614545e38b9117762ed43c283f3092a4a8c5df86c70b9606ba065c201173e2f141e785130c361f1c5e38b9103f602dc32b84d707261b1c36d86d500ae0c145ca82cd082a097c06543058bee0314376810f086e25142ce87fd0a0601f42398bb484032e7c2698bc5177608043e58bc6840317440c48bc7172207ec32b8393060a0b8403b8035859a08b42188201006a0ccc01343058f062efc18284c089a72eec5e28b95178e1f2c5e385d10f0617dc0c484b5073f043c4a08945128e22343fe8835073d026e2ea809b28621b2c25a89371272229c3ff84d31196066226cc5d90f890e7e2fa824f0dda03141cf44cb9a3a160468944a9983e06b45df44a388ba32c43d0854688ff43140d3902e834b34d46378d0d034a3592130c26113e102ae38880aa88cb24bc22344559a5e160469544499ac216046a9442ba23e15342d684d90c290fe63a5864a8667105415082af056a1b041994201882a0804a0d8e7687bb148c7b4833a87b3001c66543c7850233fa1dac0071b550eae733879a874b001c69043a1800e322a1cac7cb184d0e160dc8bd68707001c611433f83120f6c3c182d70756148a0eec7c703b90cde0038cf2863b001c6ce431b800e36b2068cd6d000f001c32f800701a2064436c40d1800e034436b8afe81a3034432d80078c1a001a182cbbf07fa2eea068c60d28820342177c50106de10aa12ad38325ea) (ReplayFast.packedGroup 6 0xe568ef901d09e6474a1c2c3852452158485d43858aba157c86343758df247948e691e70aba05321a3c003010602dc36d84d686830e145d64331870a0dd218bd1c323b213147e942b9810606dc1a341a9981635c420485fb018a06a43768e38854752c46a94241872a30920eac67103a908be6708c0b0482359a0eecc0b0bf607a425a8bad0ba6359c6708d71045e077423e42419ae20a04699422f83d22eb46708c0b1ae2359c0c385d3096a1e141cf4207829631aa0d2c08b1816044e6b88d330ab6359a078cc6f0e7a315a001c20700061f8411740038572081c06a80db01c201f403b80710c360fb430385870006014c2eb851f0a9615243b7872b030a11ac18b84d68007036c06a80e1040e0fb43038587057201f41208001005a01dc16682d10006044c0c180ed01e24f7c12d8267062215dc276841b0a8a16f40a580d30546302a078c20701aa036c07083ed0c0e161c001811300fa00b416682d101e2151421040f180fa036c10380d501c20fb43038587000603b40788113057200b411d81a5068200d20d2c0db01aa038410383ed0c0e161c00180ed059a0b4415c807d01e2044c07c82411ade069419883418bfe1272198c4d7072e354c1068d6709f61152001c0db01aa038410383ed0c0e161c0c682b9005a0b34168834109ae0cc40c2814f01e6106c0018bfb01aa081c070807d05a20b3401680db05720d0426b8331030a01dc1f6860702a210860a583a487db169c99e43a58a56354a1cbcc031ab633746ab82811a590cc630d807d07320e4c3b4877303020d540a5893306610d561c093848683081c070861b0572035406d807d005a01dc03882cd05a24f7c188857d09da4b3418b81850726509c198839902950cc66a982a3180e09f46018bf709f6303218bc26704b601f4120800101aa036c16682d10662169c2d583168663099c12d807d0482000410380d501b6038416682d10c2a16bc2d983178c0e161c0a780f327fd0c462ec8f1127e90b9e1aa94628573081c0708b4e8483081c0709428845f1374103c02d05a213f209cc22f014a0a8425d85c6820b01c403b80dd01ae13942c340cd8be60d02007c1ab0362003c06680af01a2040c27f8429066e195c1d081f5027e0ddc15c40cd819a003c09c81b103560c0c5d683311acd03360078139036206ac10380cd0c3a02ba066c1ab001e06c409c82070852195c09f83e3048203342158c8919e204145d1814d199216fc12740cd8356003c0d88139040e10a432b813f07c6090406685e90bba0e8419b837703ea0ae61cb843b05a21b9424a9466819b07a494b8a75012e505c081851907420cdc24a83d907be0ddca45885910be219443f8937019a0c5ca18862b0f620c6a103cbad01a2359c2ee9416801f04e40d881ab03d21f1c0078bad01a2359c3f783ed251a358404b82070f1e1442103c1b101a206ac5d68ba3195a17746b78339286224dc45382070a0a145426784531aa5081e9c280d0801f04e40d587e70f8e10ac057810307c60e5c3159477066e0ae4358848905a202cc32b82a50afa003c1d0820706ee07d40039152857318ac18d83e3072e51dc0f485190ba2040c24a83d907be142209cc1b1035607a409c82b9015e1fbc2c1831c85731f9c3e385f703122eb406887ef17463584656851b0b9614443c187aa827306c40d5831105ce0ae428c813907de35ba09cc51907c610a41208657074a04142ee81391b5e0a0467b43a5978a176c09c43118fde02bc5d683030bae0f8c21482412816195c5ca8281178d0b9e18e8d61177e04141f1842904820e946d042b983620ae4068858105ce354a15cc1410aa606ac0b3842902be10a432b878f03d20e5c21d82d106861b9436590a906ee0e845c480db254907a6023853083470fbc2ed851d0621011e023808303623062023c1e9008e022c9ea852d0841011e60c8531083a07a40c483ff08422e8c65e80471b2617dc1ab8d990f0a14cc6cb87cb03f60ae469e8ced023a10541c98d8f0b9a21b4497882d127a068ca0487b509ee1cec974825f25d60ebc073928c8a6707a46c987e127a2186c6c785150b0235e2023c531083a10840f485dd0bfe185c02387e11b2d011e0f48531083a10842ee85ff0c2e1f1c5d18cbd07fe14cc69e836d008e363c2cb82c3190114ce0f48531083a10842ee93850a2a13aa298c1e9291a3562296d48d03d114ae6b385811ac1148e9ea81750105146608183b48a2f1f843e945118a2203443f183b48a231f9c3f08d6e86872f8c1a18b910a2206b46564511a91a0f621a1c3d90bba33242fb81892866334c3c28343165e4f54045948d195a14443e387e103f633440cb8393023a330c28d85cd10da24bc49e8893021e12d464980bb197914461ec8cc90bba186c30b85130a2a16b40758cb30b02330a1a1c3d903621442188c3110685144628887e7195914466008cac8a1b4c4c662415981f2056214ec18d0bca0a7412f450b859e0cda284c007086d140e3178ebe87474b2c1d1436786ce306213cc2791721050e0a0814317f9140680881a72131047e16d811f13920fb4782433d883208b405e80b307e20cf46db439d82960e7227ec383015e06b406844efa382456410a919089db15f493040a183020282273c4992526228a1d2ccef0502195a045cbf301162e7c0d68d09291a0e9226dc5130c35))) (q (ReplayFast.packedGroup 6 0x4f4165808b0b2a02bc1ec82d7030e175477d856b0fe6090c1c1819905f2156a023c2810705001e28c8103063600b421585f5001603f439e84070f0a03444a883d5281225044a2894910d22284060833701b20f641538225057e080c180808b008e244405781870fe6001c19440d98182040c4a887e901a2000c37c8007065646da060c10312a20c6c016842b01a2030405781ad070503062fa800b01fa1cf4a048941126214641dd83d900ba080c0458175008d00b600580fd0636101c3c2801f066e040c28c8383031217f401680d10fd225441ea84fd077a0eec045807b07b20b5c1b6918b00ba24bc49a893d111e21dca048f310479017628c943110da011c4e1831c805b0c6c00f8337070617f400580fd080e50ec2858411027a51dc16580bb076200b4497882d127a1ed437581f70562030402e830902760f2a016c519015e175404581030b6e15ac43684950e160c74119812502a20bfa00fc01f018a0e0a00fc27b003e0aec05d8007005902ee08187c7118e2542016c01f005a0f6415e83a0805b007c13d831b0df2043c4a08947106a0e0c08182bb06360c2409d802d01a21fa4195402d8a320b341dc81850cb203e414d80ae803f007c016810307060ed418d85fd0312002c07e84070f0a02ec3e3843b0742000c0fa83d9052a08941ef886b10d244d441a894506120cd43db40bb863617f413d800b01fa52041ad8945128e0f64434883500060a5c18486f9065a4612016c01f04f60c6c06881030fd2254437c85f905e246dc00183d8803f09ec003400b803e0f74162801f0a3200b404583db00f61e0c1ee82ad081e10ec35887dd001605743e383d906360cdc057840b030e03fc2ea86f9000e043c4a08823126243e40cc8efb0ad609241769184805b007c1ee82c5003e0f74007c3830356003ca2080ae803f0ab400f87c702061464016808b00f610ec068895109fa108c2128751260a04740b1831d14ea1c441499187019a0b3c369402d855a10a408f84fc803f007c156811f070613f403a8429249a1ac43ee833705760f6436f831a803f022c03d82f3005a146408e831d10da24bc432893d105a073406883db0f060ab41ec8347082e0e0c0c483ff003e0cdc15f8225018a093c06c888e803f0e0c1ff83d90a32047418e85cd07b6040c15680bb092a007c1d04347839a034408182ad06361fa408783370176125437280cc85e7022c28c83db0f0601ec15680af030e175427e86b1071a002c1ec831b066e1be4003840b021e2504411893121f23bec2b582f305da06641249184859f02ec24a42b781a202bc0a581ab07b90ab6156839105890ab61c983dc84c345f42af9090814301c4050422b82f60a220e5c46b08d219c40f3408597ae323c6428261191901d616792ef00170b3c1e282b707420b3c00587c7071e0212005c00b0c3e0e44167807503361d5c2088433039602161ee8085015d072e183835d1be201f473584cb079e10aa042c1ab070501d615682cf08220dac21983b1068e0f3421d87c70596057428c800b0e76187c3aa87510eae37c4045831b0706130420689f1128202bc498886d0f06072c411810304f617542b58efb05da0be417b870d0e1e12543f9819904661ae40428243045601f422383c700ea034c241805308ea4102156c61f09a50a660458bd703b22f8a147c5db0205002e1c8800a84bf1cb403f400b859e10540ae843b00161f9c057400b859e10ec3f382cf001610541e083830356097c1ee400b859e002c21d4289851e3b7a005c2cf082a057430f9477075e0f941b18df1001608cc3f3825f05320e8414483dd055a07641be903f01fe02ba156c3fd03560d4212fc25f0b0d002e3f3800a855307a461d86cb1919002e1d082cf05520d1ca3b83e907ca1b9424a80e90c3e10541d78361055a37c4005834906d243ac110912a86d3087c10d91aa80171db400584cb21f9002e47984cb221644cc32e817b0a6a020c005887b222a4be40614349a306478c10e90fc868f10545d942a98552003216cc4c512264c44231404b85b251b4025925086830d04831849920d90d06249848b20cd0b9e445861685a33f247d48fc50a6e139a166c00324f1081694a8bd68057112c33c4003805601ec1f5800305a2081404182c581a20ae60d8838284d70b147948146805709ac01542838a261362135c2d117460cc2106c20d1ae1099e132827d03620d02132c17b02e242aa12dc2b9068106562d2819484274f7c26b421187560ae45d641c982ee05ec826402b8006020c05b802b04ca135a015c0030106144c05b8311068e000c04185130bb202dc5d182d10056127c9c2861b0c2a116c5938b630eda1d9c3b985ad04ce12b451181c906ca1cb4a128d8106d107260af8283039208441b9847321162d048b341c9839207e4069848f23bd07e60e491d28057000c04185130bb24e7416882cd0006020c289802b169a17645d1938516c607e402bc1ad162500ae001808327ea000c04182cd0df212dc12d83470a2602dc5d182d10b5a17fc30d8b63164e015c37c80d5018609ac350802b07f21dbc38f871d02662d34173837504260e542ae914c85cf087c34b8211209e064c7e0425b859a000c5938623068e020c28985d9016e4e149ce86f9096e185422d85b10b66096c13382e701aa32e4061805706922d8c1c2821f0392) (q (ReplayFast.packedGroup 6 0x34c5d18100802b0594081813d0a26020c147815707e61e940ae87d70a2a047c06b814901a62e8c00a81630ee204061f7810082cb040c09e851502c904061a085890201059602f825e82c71be4133415d820604f43eb83f30a26145408f80dd02922e8c147800302ba15342a486270b221e842da810524e605ac04191290df210f4133411f8082047a0aed2a30c2e071c35d4159a462122c90a41578fc2040a0a9c2c902050526a4681028037000c06e843d04dd004e009801b00fd024e00183b3051e0fcc3c380210a3e024a0a2c27d0282053209ed257020504e660581411acd04962638b08823f410c0ea846a821f16d42908607004d042e01f8063126617fc08583eb00fe4fd408480270fc204e2085d3030c5e3d2207fc47301a5014602880ff1f6a091c7f040ff848a092488a40fd82aa36f207ac3171f96130c7e740df88a6034a06cc7e7000d0346a468006818b124400340af88ce374c05740c18b5e185a05dcc0703562ea2059cfef214613cc85240058fc21c9c7b881e71efa001430d40af8e4a0d6203dd385000d01ae235888908d101360ca8006808f1854003402987920d3c0148685005b17fc0034029869e01ac0c080f502b5007e5a78006801f4c94152400b875a0ad2003c51900520f6400580fd000e0f741c1813f080a062400f800f05ae1e0c01681ab015e13fc0ef8336805b003c01483d907ae002c07e8383003e001c1ee837105ae0ba43e38345063a06ac057944107ce178c92581e901f250c449a887709960bf2014c00707ba0e0c01481ab015d00a601487c7001603f400383dd001e0dc40604029800e0f741c1801f001e0ba403d81ab015e1adc957401f81a2001c15c83dc801f001c1ee82c5000e0f74007808a800f001c00f839b09f9007e003801f0732022a00fc029003e14643c18103001603f417482d707b601ec016831d148a4d040d089c328ea03441c183d9075a0ec424a809707f606241588153066d00b6003836b005a02cc0e787c7018100b602383370052040c003836b017603041c187c712a20314026802d085502ee068800b01fa14641ed878307b2089415f83a109720e0a023c5190e220eec059800b01fa00a4174807b070610140c483bb0a320f6c16b87830206001c1b584cb008e215c3e38951044610641a68db68167146438885cd07b6002c07e82d705d2040c003836b2882132c24a853c805300a428c87830206001c1b5800b01fa0e6c1cc80d1011601ec1d083fb07aa02cc4a884cd083210ac1ce838307760f6426582c301b21c4405d831c81b3062416b885702de088c0ed8872817701ec08189c305c612540bf40b3800e0e6c014804709f9017603e93030291011e00383a10732022c1cd80d1001603f41dd83d905860174934815680531be401486950e760cdc3758007001603f41cd83990e9e022c03d83a104020bbc1ec83f1016608c2014c7af001603f419b84030dd6007c28c8783000e0dac23880290f8e0e6c1cc87730ede0344045807b074213541ea82d703ea06e48a38eb12292451444e870d0e1e170433e887f04520cec2b0844280530cdc1c180290c0610ac062802d800e002c07e8399011607441d040298706062419b85190f06001c00580fd0f520ee420980d107aa0e64045807b074213542e0822507b2196427e401f803e00a432a842a8053146401680d107aa007c26a800b275a520c003912707420e0c19b81f30f060dac07e8399011601ec16b80290416140200fc01f000e002c023860306661d3c0854047801603f41c1840503e6001c1b5842b008e02ec1cd839901a2022c15b82d707760cec1ec88811262017205dc7c70856011c00f83830206001c005839b07320d34068807b056e0e8419e87c107b207ac26582c320ed007e0f98103000e0dac00580fd0636007c215804703660e6c4a84047801603f40a28382803f007c32a402d8736001a00fc00707360c6c08189510a3203441ea800b01fa101c003836b09fa0ef41dd808b07b2017449d88a1084e0b0c1d04007800e007c03d80db286e13f2003c01f00f60e9c003401f803e13f4016808b0206007c06889c90fde05d4a1b831d03d2125437280ad00fa037c23484532326107c8e1402d803e034428c83d50f06002c07e83fb000e0b5c1b6802d015e011c3e380c107b201744978935127621dc450815706020cdc20c83830312223c111823d03b61c2c388842b1bfa0c72023c383003e034400580fd06da00b4057804701820f64790918b0176001a060c519001603f4059934107e206740ac831c8177002c07e836d05ae14641ea878307f60afc02e8337125e1064a4b888f0856088c0ed4047803e0344212800b01fa001c00f80d1005a02bc1c18103008e525c215814507760f641b682e90a3242440b280bb019a1e4424a9187016a07c476f40bb803e00b405780d1001603f41b682e90a32040c372845913860c749328711230d011e003801f01a200b40578383066e062400580fd06da0b5c174851907f60314023804d08560cfc0b48425051a4612023c3370a32040c00580fd07f61bac02383d901664d041f882310da61d342b7404787aa1e0c15f92b4805b064427e401f871a001e18d802d0856002c07e8007003e02ec023850a803f001c28c802d0856002c07e831b080e1e144128941104624c400f83372876) (ReplayFast.packedGroup 6 0x1f4040817b02e205dc8709077207a03b42f880bf011a067496240818106062425f88df112e061a019c325000d005e03590e30066079c00484c502fe40f404b81db01c607cc87284b10396005c83b8b1502e2075200bc06b039601f401e81e70012131401981db01da005c218808100ce433c02d817511664a844028185013e149c0c8886083e7079c03590e30012129c0ac90e883b7079c004806b0aa6030c03e80cf1f62076c8718033098a05fc81e899320ee157c87284a728ca43a4867868108ed05fe29b817702fe4a440c241db83ce154c06180cf1f6201ac03e84ad094243a4872855d0abe43c483b8993281e40f486781770326020c3148aeb03b60f4a0f1c1e3000d07c60bd808283d705dc81e41e783a201aa0efc17120ed01ae003806b21ca283c8748a3321c623cc0b18513001101ae003806312664b6c9b2930321d218bc4f3806b21c609fc2bd406b800e077c00485130c4a079c87489e721c601ac89141e783be002402f92dc83bf07f418990e3093e43a20edc6a31f62143c00481f30d02113c0ed876921e2157487284a108ee438a0edc00f0172020a0ead1110311074628a800683971a0c34581afa1da150c86741a389e243b20cec34b061500de03e80368307060c0ce828b050a42320cecfeb050e3fc20c1d08721320a447f64137826e157c0fc40358bfe175c30b851d24a215243388761086a00d2087c10f1acd0606491938d09024a3a089d2191466480a07dc3e107be2e42007c39b001d01ae020806a81ef010402c8468814302840b18a33240d02868fe81fd243901662eb8ff28093444c5199108801f001c03e8113001e0a3c0ab801500921dc4136835907121ad2024c0070226012402c8393001e005407b828f02ae185c2d6861b01ae037407080c103460e6404d87750e4a1c6c0ee81c501420ebc1db83bf01f64a8a07bc1550eca0d641c486e30c821d7a007c007072601640d183990092026c1b5800f0c361f1c0d2400f800e0e4c02c81a30732012404d807700fa044c0c180dd01ae003c12c80f70b0e07140ee40f78bae147c313854b0ede072a007c0d701ba03846b781dd00ba003c1168e4480b30e6403e80070fae1f6c24880f700b21dac0a38305053d03de3ed8765028e0c14369405980ee060c03e8113000e1f6c0e594330b4e16942488049003e035c06e80e103460e6404d87d71ade18040c0877527921d3402c80f7075e0edc1df87a7055e08c402ec1e90196022c656946f1ac1016606b80dd0b0e04141508df10dca08dc33b80588093012403e8007030201940ce811300fa001c0c1807700d617fc038818101c2035c96e84df26ca4eac297825707021a1c082805d179209f48ca89e72359067600385ff030215d42d29427124104d61f5827480bb0604003807d00ca035c06e80e10b0e044c0c1807700d6154c03881a302ce095c2bc805d020a06bc26f862f071207b40ce813518d6083423f89e7043a085c8694135835a04d20cec19d05a2140410681ad172222e412581a7212d01962ff819500ca0d52060c5a7018106be21881c48227068c00393f50bfe044c60583990291044e00385130c361f1c9fa85ff0c02068c1b5839307320e7408981ae839f084c0ad41cd8a26186c9fa85ad0bb2056c26b87a115f506ee8c88a33233906e6507918c8367090460541a3800e060c2ee924b075e2d2c06e80a3032a0282007c3b9075a003a0d0c649062607f48ac9191041e44220ced077034e3fd406b80090626058c0fe90e921ca127c871419981a64f020c4c48708c9061e2438462830b121c22b417f890e11420bac48708f1034e28380d282d3162406941658b02034a0b1c48f01a5057624680d282b7144c188409b883a026a0acc49705b1054e9e881a2805750ac0154149883a052a04ec28f0139047e2ee8b4b007a23aa087c4451b49041e0d88d6680930124003410380060b4a024c59f0fb61d3c4908049089a49bc1c0401b80363212080c58f01a503be30d800681cb157c2ae909c8157143c0034093a12615848d2405581da056c3ab936c809317fc173403784e64e4470d853f0e6e00d62f3846a806317640034015820604f428a8015087e24ca00ac10307e6145c00a804914fe040c09e87d707e6144c28a811f01ae03740a480d30a0a2e8c14780030476054c2d7860f0c0e4a8c3d2805500e2060c08281231fca039407780ab006a0ee4116820d006e0aac1af839702c6114c8e28fdd232a40948ae91fb221a00c47b64055820600545d183ef0265012600a803d027a035c06e81030a2a2e8c2ff804900aa3c2403f4055807a01c40be810f0ae90126081813d051e17fc30b83f30a26145408f80dd00061724a36809300910056081843f0029006e1608cee802b0574081813d0fae0fcc2898515023e035c0a480d30a0a2e8c14780030476055c95187a50c2e16b42d7801502ce041400d8181029e0404116825d0fa20aac65c8035041a0e5c083876302b2058c22991c5232a40948ae91fb221a086c83482f500aa4c620b1ccdf03763012083c341089e31945bf81071895040609e8103051e055c1f992a300060fbc055401b80e201dc0c2861300350056081813d051e055c1f987a525461f5c06b81490a262e8c001808302ca005408080870ee2058c5cb82b28203040c09e851301060fcc0ae8515023e)))) (q (q (ReplayFast.packedGroup 6 0xe4107c1fd2379082e001917d01ba3f3410591bd038e23cc13991cd21ee0a240b582628417279c8e682010332473a104c00727ea003c03e800302c6283c519820301ae037410491c1202a025ca504209800e283c01c81c711e609cca3a8289203205ac5c88fd102fa45d485381a70abe2f7a101c007001e01f43748039237d080600a92608137001c03e807700464fd40e789a9013500561c480150af905fe0038513000605fc13980dd00a107fe00385d90d1a2c9492486f683f7001c2ec868d074507e600384ad02b507de00385d7090907d6104800683e705a402b41eba866001a060c0d7000e2e8c656851303d2145400180dd16964a24946803d06721b941d683b1056a030421c846b092249f2000c00700021f1c31a41e7a74e001a0edc063220d074e1908a7f03a5075e10a915e839b466c8e5821b044200240e19216837719b432341b580120c4c0fe9108834b0c4c0fe84ee805f00bc2c3419f881a0692094c5e301ba51d40cf812900fd05768f491c902ba4752034c3eb04ea0a949b08068834b12d4268411da0aa28cc82940f981f207f44f391a881f3463c189919081cb000c07c84230239024e130876901ca024a0ccc4c903d1065e2f1935f0cc1044e08981fd02c647e204bc68d012d03060608195895e05be3468007012f1ad47d7907d025a025a085c513000d030625281d1017900fe981862f1266018c001803f245a07bc03f810b0212030408240bd817a079c50791f8823b466451991a6820f464c519919e82074684519919481f345ec519917c81e3402c519900c81c31f1c308830e812f18f41828dde803b308400e948d020d00761ab85dd14ea148c5b18cc9011600746d280e1023a270ca3a8a451a8607a404b8d67021e0db4365943104a60b0c0cb40e196c600746d28d9b0b9a148c04587110bba29d466483d706ae000ca00810f0f3624dc453807d0b9a008c0f486cb01be066200ec2fb16c5000e0708003003a03c40d88c2081e3000c06880e11acd02ee05d81b1036e2dd2057c0af1add0386068801d01e20cc206dd449000d035694486e480bb31ac0d88bd68007007400181b101f2017400385dd003a035406d80e116960fb408c802f0be205a202ec05d0b06007207cc1cb003901760688d60800701740018b79070e3092001c05d16f21e3c081801d00060aec0b780f906ce065420087cb011609440f44195803a309c2c180c5183d03e600385dd0a264e7461380070c5203e426d87c7016a000c3c7816f193e154c00e82bb08020d0c045837b084e227c26b885b10ea1b1c1d48bd6820701745bc801d0fde12ca02ec01d01a206dc605401d80ae01740818195000e144c1f685d901b601f403b801c832b000c304416f81a2302a081c05d00fa040a08acc6b1a66022c1b781a48207001c2ec8513270a008c0a4861b0f8e0654068800301aa036c13b807700e2030c081845b039e0b54363858700a60b8434481cd03ae1c2c2a88d6f0f3224d443b8cad18d605bc045405d8106017408a80e1000e186c3e383ed036a034400183930fc2040c1fb80db01aa10540e2807d0b0e000414e41b5800e035406d80e100ee01c4946808907da009c1d882a0822b0174041807101c2036c06a8007000606541f681150b0e048c0da411587160b6c15081c507720ec4782817d1d1502be3658c2e800b0014057405d8106003c041805d01a2040c07081da81e3001c070842e80bb036c0018083000e07cc37280d102060354070807d00e206541f681c50b0e077c499808900ba021c08881bb01e1044637281ad01e307ac18981e6811304445a5405d8006001c0708b4f01e201f4038819501a2040c06a83ed038a077c30d81f30dca02243c9805d01360c843b69101035a086202ec00301e203446b781bb00b903c66f8923b01fa48b202ec6e500ba0c843b68761043203c2044c07d01a2040c06a800701c20fb40e2858700e2000c0448115029201746b740f181d203c463341f3800e1f8426e41eba466283c90c41e7817a482a0efc03900a603da0cbc19701162f5c6358c8903f6323a0d6c1ad06cd076e00383ed01aa036c03e8077038a054403241ad835a09e2092d385068503d618b812501e9075631884610979072e06883308377034400181b9995a06be19c81e88347307c0d581b1174d067609386ac8323037c8df40bd93ce28cc9114057833a020c02b80d1169a14a458981ad25c22bfa02bc007291a001c04193f50346020c02b8aff017a2cbc0038523011618a407c8b4d25c2327c05a84010a2638043638b2706f20644213405780ae2d320d1cb4d0346015c57f41a3969a020c05e8b2f05862c9a0cecb69000e43d40414191913e216c43a83a8830b06ec0bfc9e7037105d61d69418817f0bac2b0855d2171027e5d380df174902361bb8d32810b02140454081810240ac0b1902881030c4c507902680d701ac81089e7205101ae5198a0f2045016e7d089e71f49005e05f8081064e023403580170942439425690e90cfe076c0f3800900520d4c86790f100b605d40d188b7117622649dc8741272607fa040c081013e07aa05fc1df0101027e04081df0102059c2ac408d810205ec870408180d6005c25090e5095a43a433f81db03ce00240c488db265e13cc0ba8ff509e2016c0d7401783b6079c004806b0ca63a0c00b8fb100e6) (q (ReplayFast.packedGroup 6 0xac1898a0f243500ae91281632469009600f8003000e038c00680c901de000401682250b4616b400782430ece1db403389a504fe05240be8365045d007e001800701c60034064808f01de01c403e8001005a4b3c112800f00ee073c01c825d0466055c00f8201022607740168003029204d40d6401f830a077420f84a903d2037c0b2814d2389005e0298058801b000c1288587000e03bc3e38001005a08942d185ad00fa01dc038800d039e0b84029854b0e5e026c08a400d800200b42d6807d00ee01c4006814b0246016406588b502ca12a2006cd67004a014c224400780e201f4000802d259e08942d785a30b5a003c03b810b020e035c06e9379001a001c00f81c50b0e077c03580171816359c0d380ff004a05f4029802b2161009602c8448802f005c0a5814f2691001e06e80d7000e00ba00fc00d001e00040839379021601c403e802d259e08942d1800303ba052c01b8185084a107c0ae401783d2000c3be815508d61c040c2801f002a0332006c10b03d2003c000810726f2037403b807d01ae01c401692cf044a16bc001930702de080400b86b50d261a3c159800d045e0334072801f884a107c41b8fd6802f19940968778801b037406b800f001a0d94150814f0b0d0006007807d00ee01c40018275002e022400080d701ba4b749d593030a5e00fc3178015089e11ac0b5820518d6311c61d805b057e22e2000c27500fa000c11b803900ca03e4032827500fa08dc01c8089001e07a40008c6b190a107c06f820306264702000c27503d2019400780690ef6007c03e801700a24eac00180e3008e0a3c2d5823700720004044807700e206841868673245a06fc0128483002a03d420f8221005613ba012c3eb00fa01dc03884eb021210c4012406980fa4d9400b40659672005a030c0af18c501460678047051e000c13a807d046e00e400b807700e22ce49d593030a5e01443178639014a48b437381a1055208140f480d320590146967815100c900ae6b080df03d1005e13a800f00fa000c104801702c6283c519802b046e00e4900918f0486107c02680ef0ece35842b982a28057005c1048275001e01f406b80dd00a200e404e937903820a3c015841f01c900ae001807100fa003c01c80991466283c635806102de00ac03480f0805701f40b78003043608546b0816500560acc869915d0cd209ac106402b810e1ef401584eb021e443a030c1850efa1dfc02484ef0d3a018204ec20900fa09d400b80d700a200e404e841f0006094404f81650379027e0018251041201f413a801700ee035c06e80510072066404e841f02ae35bc0f587c71466058c03881e918d6359c6b884b5181613ac0cf8d3319c20dbc060808b175a042431081310d8e06bc1528cac813b000c0c280f102de01a627c810280a3037403b807d002e09d4a3a8051011204ac0a480ff1acd0146142851d02fa016200bc07100ee01f410480030142037404c806904ea005c0288015038e027420f808918d5027611082150092458433786ae8113000c1284051841209d40508069002e107c06e807d01ae003c001808900d602f4082809f013a0144024817f26f230ba04ecdf1245a18bc3188673013a0aa411091f71fbe489c12485350a19027e20f800f00fa000c1258ac51816069c0c990bb02fa027a0c9c22118d5027e8fb8fdf20da064c04f412798ca0594633410584ea03740348017083e022403e80770006089c0ce816b024e06fc0fb94730a3e0412093c22900fa049c18c86270b6a04120cec17f1be20674916417f817a01440248c2f04460aa2024c21b04420122044c07d000609cc0b580511876086c6be401781ba003c03e8077000606148ce8039038e09cc235817f045205ac00b8671006e087c9bb91a2800f0224003403f807e001a070c0e1000d0496092800683bf077c003401d803a001a002c005000d00d601a8006850b45d400341818302001a063c0c7000d016602c800681ef03dc003411f823e001a032c065000d0a0e947800685034e34003427f8d12001a0e7c1cf000d012e025800682a7054c00341e583ca001a135c26b000d056e0ad800684f70fb400341dd83ba001a13bc3d1000d09d69fa800684df0a0c003426d8872001a0a3c147000d099e18a80068047008c003426388b6001a130c42d000d097e24d800681230244003425d8556001a05cc0b9000d08fe11f800684b33df40034257a7aa001a129d2a5000d089e113800684a35004003424f8606001a125cba3000d090e749800684832d2c003423da0fa001a11dd387000d08de3748006846718740034231a55a001a114c5d7000d0896300800684471f9400342198fbe001a109c7db000d070630b80068333184400341078c1e001a04bc5dd000d01a600380dd00ee01f49fa8003260e080403481071f8e06648c64069800e01f41008003001e3a4c06e807701ae107c03483c31e9a05ac0288cac80d3001c03e82010006003c7498077260e358403481c100a2329461780df04364412034c00700fa080404b8003001e3a4c03b930700e2026431b816b054a1b0c35a826b0386190c034868f041a47ec8b19231065e14ea050c00704124fd4007807d0006186c3748039042607f44f3919b242e107c749876d0a4a0282109c03923ea082e06981e88413001c9fa800f00fa082410586e92396) (ReplayFast.packedGroup 6 0xfe27884f9202d00f60a18d43027e308201cc0d9017100de23681ab04f900d60b990b8801b000402b800d000a03bc06c802b000207ca013c51d26a90036006802d004e09d401c4027800a08ea00cc00501dd003600c800d004e000402b8005006e41940bc8034806f006400680271466000402b8177000a2ce48354027801a00640008057000a05dc013400d80320004002803d006e09340064037800a2ce401f8625216628cc85c401983fa058c01b8019167200fc31290b0807f00040b88056803300dc01e831303fa0004002800d00ae00640b8809704524c5c85a4037862607f40008057006e05dc83340378002015c0bd81fd006b000402b800702ee416a003c005000d009e83289e720dd006e01892bb0bce03b40134019800a011c0168932802305dc83840058022001408581d1008200e423580c524f900560db82788023004401a8195000900462528005849e0014025800100ae074400887c7002a036c0b48d66802b042c0e88038800b012c000805702160744008824f000a00e406281b10365004e67084e11925004602580150026006c00880010129004600080570216074412780dd002211a400c854104820cc200cc1d1021600442348229003211ac0ea86712086000402b824f007e012408380372482283c917404b802a006c00980358216000402b824f01ba00d40118330803707449814015803607449d5810b002a18bc0098035008211aa01ac1d10002015c12780dd006a02f200dc1d10006006c000805701ae04040b8818300be015c12781d1066204a4012401b8002035c00d403586624a24029401b80ae004c00182b3003633c42f680030566042c0f48057188e006c678824f19c20dfc31781d10d360404677814702a6012c67c8cf70e1610043e585d10bc20b0c0db8c9304962e5200dc1d102d1004e08580590d261a3c348824f03a2000c06b88f30566000402b8013020205a4677809119e1004e00982b302ee04040b881832252189401a811d0036358202cc1d10d6a199400180dd0c6e19a43338b3903a2042c100824f01ba000c00080570026016412c86d10ee608ac1a14059823e0cc2029c10b00a3003c1258330809303840e0403f83160cc201bc24f0216041c19887310496003a017c20d036209f2015c01d0175008601080a3023d009660f81b11ac1008e12580d4803f05ec02b400f86ce06c40dc400d801e0c4c006400f801e058c0fe91f6801f48045199216801b283c4f391f48017061c988883c800f1dcc077400180e201f400780010b5a168c01692cf000e002c12582570046095400680170dca007c136812101ed007e0018185036a00bc089821b0551005e03e800f00e2000401692cf000e002c0118077260e00bc0018243001a007412585ad004a059420f8d6f0dca03ac9898112801b162c944400b80020894001801700160034128820c801b002c003807d001e00340678071000200b4967801f0102005c3758003005600dc63584f5008900de00182c728ed00ae00180170dd6003406782b3005601dc0f78df10c5e190c20a8e408057002c003807d001e00340678071000200b4967801f0102005c37582250b4616b4001802b030a00bc1458037009212043168319007e0b741d2403f829a0594677403780fa01c4000802d259e001c00f800d0016033c0408c6b28760812015c00f019e01f403b8071000600dc22f80b7014e02c40f0812326923c143e8812f075a0f8c15a822e8017007c00b86eb001e0034067800700e201f4000802d259e168c2d6807700060524015845f007e00dc05b80a70162078409193491e0a1f44097800b28c500fe03e800d0006003c0388001005a4b3c003801f0056117c0a4822500ee26a4a12925f03a603f2015c185083e00ba00fc00d000e03bc03e807700e2007c47993d726fa029c3b68276803f000c03e800f04860034067800700e2000401692cf003e0094635802b0186086c017c02f02c6083a017d1bf1466472a015c001001e00340678017003e000c12186eb044a16cc0e182b30419007e000802d001a001c077807100fa4b3c2d7800f00ee000c00f8025804a058c0fe918c804b466c519918e803f05240ab876d003e02dc053818109d1007e10080250225005e006800701de000401682250b5e003c0018017048601f411e87c700e24b3c03b81570eda007c983820b243628cc90240258292009405283eb063d009615482c30685007e00780cf00e201f496780b7014e0604061801f09d2052200fc0031ade03ec5d68c0b195a35c46b385d5086e03fc12391a0802f003c00680cf000e03bc038807d000200b496782250b5e01dc001802b0466055c12e927d003e3adc0ba8017250e48b42278025050202c4a12811b040d005e001800f001a033c000825d00e2007c75b8175000e08cc03e802d259e16b403b80b7014a08b41388017030a00bc880841f034a07a40c884a8805f049c105869f0442283c4f391bc803f0004112927d04ba001c007800d019e16c403e8077000600bc05b80a9021a07bc00f402f8002089493e800701de055c119800f001a01c403e802d259e16bc03b9287245a009411c942505010096001846b0222044c030801f84160112006c01f0006001c071800d019201c403e8001005a4b3c11285a30b5a0974012802b046626940a4820c8057))) (q (ReplayFast.packedGroup 6 0x1c0278cb704fe4dd4028876f00a5000e0048007000a00340e5809700f6076c00180e3048201e40f2822504ba003c93e84ab08de12c2004c0070396092c05a92e100124da40ad4009800a098a003c00d04be000402b800d000e001413d84ad0012004412d801504de012c22c4011801a092c00580b503f1002e02586e48013000402b800d000e001413d84ad00320a0412d809703ca01ec11287730eda1d9c13080210be20b9427186c5076208d40f3802f14fe0992003c0090002015c068802b000e00340399465000a005c00c800300ba0cc404b824b022e0c1c3b7858304c20092004c001001a00cc0418005005a07940e54007801a00643e38001000a001c016803300f608ec02684b103ca020c2dc828f018e07d46a7825b0012002c39d940f043207241908084800f003412f800100ae004c0088007001a00640398005000600ac19880970496045c12a801b048229fc00f817b0125007e02e8125043a13c416181392101006e00280cf0186017409281d90115004e00080570662000402b8011001a01cc00180970496045c12a817702e2006c009909314fe415200dd07b14fe4102009c21d00b900460088013001a01cc000805700ba0cc404b824b022e09540459113053207640d88cac8027004491280190002015c10c801300ea051401b90bb14fe08fa009c15f007a42ea008c00d04be00040038057002629fc27880108027000400380570056157c27890c48013001402680ef0ed207d2003c01b000a001c009800902f64292004c013000a0134063801b0012007c2af801d170a06ac5e94013800e006c002905d0017003403c8073000200149b6802d03ca015401340098012092c003801b02f600d2004c0070036007c004817b003208640028029007e00d406782528013001c021801b003e0034002800300461ebc004803106fe45fc0148079058200fc009843101da4172004c005007248ec004821b001500c665680230f5e001c02180190f8e006c018801f000a04ec02081a919c200ec014923b007e002406782451f9d00ee024837d04361d9c20a808b0012070c01d4043801a001400184b112460112014c00d000a000c8ed807924fa49fc0f68015001e0112011c019004600a2020c01b000a000c0bd917e80730014001917f02e64252014c2131ae1008e003801b000a000c1bf917f00320b0c1098cd2800f003400d8041000e001401c8023001201340fa801b0006191401480bf00b1010612f805c804700e40068005000e09a42588af70b4210f433a804d004500d600680790002001482e800b01da4c5c11d9128806300340c7818d0be1008e13f82df002a11ba00fc01f000a00c490b800d096201cc001919b1e8200040118217043a457c00480290c9a168485c863b20d605b400a8082804700340028031242e008c90f867d006a48743288e3d12024b4c000804d03ea010489480ed20d609fc29c8a008083001400690b9017e05c40c44035800a006401a876f239500d60bd801a8047001400c80230ec24872011c0050032008c3b491ca80470014001919b0062485c00684b100462bdc004821d00020bdc0208b19281e00d2011c00500020ba401c91cb00460104a0790b902e6015a020c0050062485c3288003233600349b38e3d12024bb40bd86ce80731da400c403180321dcc00fc0050002007c8e54023800a472c001919b1e8207340eb401b8002015a00ac001001a008c002801b0962117400a8031000602d401085ba806300040e58056803700340218005007200540008043000a016c02680ef0ece01cc05a8057014e02c4980803102be006c079877306c20104207802a80830d8420780408063000400a8043000a07fc0188047044a015c05a8007006e099202dc02d04e90056001801480930dfc0464015801a000402b80d1002a1174019802b0b06009200ac023002a0014258800c802b001400a8043895a003200ac0150086012415980870d2610540b04049819e00e200ac6630029010e03781fa807309ec14140238046003401c80ab04f608c201cc00d167202dc01c84a1015600c400080b500ae02e40f1803304f601343168d450a0602ec25180418b06068a01cc0390019008e031801789420104000807e8017008c005800d02ce000c0028073009a005c016807b0aea079459c85a90b5611ec250817702e240e484890a52142429c09981591f5a033c0218fef1fd215548444017800a000c011804900b2160c09b83231256307c0a09091214a005c85090a70cfa11dc7d69465019e42242aa8fee80b3001402c80ee8093001407787c7033600140b880032122003403980230016429c95c8441214602cc6a781bb019e41e4854884b1f59008e00680730016059c0bb81712072034412d8119032e039c1fa802300a242a2005c00d03c616bc02480ab0eba099c22e8033097e033c24080c302e2429400590a08093003401980b90092016606c802a8093003405c8583183e06c406c8d60802f05ec856401584f60a02007c017010601249f2800d04be001402580ef0ece1dcc00a809703ca01ec007801d00a703a40bd81710aba42a403691ce802b001407787730eda005c041800d04be014c0b88015215212b403c826102ee4c5c8304015802a06e2029c01703e1012e002813c804f009c0fa4049801a0004125825f0421) (q (ReplayFast.packedGroup 1 0x97c0038005039600340f2822524fa000c0568009012e01ec0ed801108de003c2584011801a01cc00281cb03ca013407780030146002404b807b003a) (ReplayFast.packedGroup 0 0x2015c00180090396092c0054003801a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40542 : (runProg 6 (evenMask 217) (s40542,get4 s40542 0) p40542).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H4_R1.H1 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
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
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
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
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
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
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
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
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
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
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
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
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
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
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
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
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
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
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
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
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3902 := (m.poolC true [13] [16, 32] 0 1 (by decide))
  have Z3935 := (m.poolC true [35] [16, 32] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4297 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5938 := (m.poolC false [54] [12, 60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6113 := (m.poolC false [6, 17] [12] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [60] 0 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6149 := (m.poolC false [6, 53] [12] 0 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6193 := (m.poolC false [9, 33] [12] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [12] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6397 := (m.poolC false [17, 63] [12] 0 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6401 := (m.poolC false [18, 23] [12] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6445 := (m.poolC false [18, 63] [12] 0 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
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
  have Z6489 := (m.poolC false [23, 63] [12] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6529 := (m.poolC false [27, 63] [12] 0 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6673 := (m.poolC false [53, 54] [12] 0 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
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
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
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
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h16 h39 h44 h56 h68 h72 h79 h80 h84 h103 h108 h120 h124
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s40542 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3339,Z7091,(R u1 Z3 1)⟩,⟨Z979,(R Z4258 u84 84),Z7742,Z979⟩,⟨(R u29 Z1557 29),(R Z5258 u79 79),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u109 Z2411 109),Z6130,(R u109 Z2411 109),(R u109 Z2411 109)⟩⟩,⟨⟨Z194,Z3574,Z7316,Z194⟩,⟨Z1152,Z4534,Z1152,Z1152⟩,⟨(R Z1814 u103 103),(R (R (R Z5386 u56 56) u84 84) u120 120),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u49 Z2579 49),Z6352,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z472,Z3797,Z7519,Z472⟩,⟨Z1330,Z4920,Z1330,Z1330⟩,⟨(R u39 Z2002 39),Z5598,(R u39 Z2002 39),(R u39 Z2002 39)⟩,⟨(R u113 Z2921 113),Z6490,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u68 Z599 68),Z4102,Z7637,(R u68 Z599 68)⟩,⟨Z1434,(R Z5078 u84 84),Z1434,Z1434⟩,⟨(R u44 Z2244 44),Z5774,(R u44 Z2244 44),(R u44 Z2244 44)⟩,⟨Z3105,Z6676,Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3451,Z7128,(R u65 Z28 65)⟩,⟨Z1007,(R (R (R Z4300 u56 56) u84 84) u120 120),Z7775,Z1007⟩,⟨Z1624,(R (R (R Z5299 u56 56) u79 79) u120 120),Z1624,Z1624⟩,⟨(R u49 Z2492 49),Z6170,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨(R Z270 u8 8),Z3619,Z7343,(R Z270 u8 8)⟩,⟨Z1179,Z4602,Z1179,Z1179⟩,⟨(R u68 Z1848 68),Z5443,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2626,Z6384,Z2626,Z2626⟩⟩,⟨⟨Z498,Z3854,Z7541,Z498⟩,⟨Z1357,(R Z4945 u84 84),Z1357,Z1357⟩,⟨(R u109 Z2122 109),(R (R Z5643 u56 56) u120 120),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2978,Z6529,Z2978,Z2978⟩⟩,⟨⟨(R Z720 u80 80),Z4142,Z7656,(R Z720 u80 80)⟩,⟨(R u29 Z1471 29),(R (R Z5134 u56 56) u120 120),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u45 Z2312 45),(R (R Z5849 u56 56) u120 120),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3195,Z6891,Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3488,Z7206,(R u68 (R u65 Z65 65) 68)⟩,⟨Z1102,(R (R Z4356 u56 56) u120 120),Z7836,Z1102⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5330 u84 84),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2515 113),Z6210,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z300,Z3674,Z7375,Z300⟩,⟨Z1206,Z4670,Z1206,Z1206⟩,⟨Z1930,Z5489,Z1930,Z1930⟩,⟨(R u113 Z2719 113),Z6416,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z519,Z3882,Z7569,Z519⟩,⟨Z1384,Z4996,Z1384,Z1384⟩,⟨Z2171,Z5693,Z2171,Z2171⟩,⟨(R Z3022 u60 60),Z6570,(R Z3022 u60 60),(R Z3022 u60 60)⟩⟩,⟨⟨(R u16 (R Z799 u8 8) 16),(R (R Z4190 u79 79) u84 84),Z7691,(R u16 (R Z799 u8 8) 16)⟩,⟨(R u93 Z1494 93),(R (R Z5179 u56 56) u120 120),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨Z2329,Z6050,Z2329,Z2329⟩,⟨Z3260,Z6965,Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3533,Z7243,(R u68 (R u65 Z117 65) 68)⟩,⟨Z1132,Z4466,Z1132,Z1132⟩,⟨Z1755,(R Z5363 u84 84),Z1755,Z1755⟩,⟨(R u49 Z2532 49),Z6256,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u72 (R u68 Z398 68) 72),Z3729,Z7501,(R u72 (R u68 Z398 68) 72)⟩,⟨(R u93 Z1292 93),(R (R Z4718 u56 56) u120 120),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z1971,(R (R Z5538 u56 56) u120 120),Z1971,Z1971⟩,⟨(R Z2782 u120 120),Z6456,(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨Z562,(R Z4060 u84 84),Z7599,Z562⟩,⟨Z1408,(R (R Z5038 u56 56) u120 120),Z1408,Z1408⟩,⟨(R u44 Z2199 44),(R (R Z5734 u56 56) u120 120),(R u44 Z2199 44),(R u44 Z2199 44)⟩,⟨(R u124 Z3079 124),Z6616,(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨Z906,(R Z4220 u79 79),Z7711,Z906⟩,⟨(R u29 Z1510 29),(R Z5217 u79 79),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u109 Z2361 109),Z6088,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R u124 Z3302 124),Z7004,(R u124 Z3302 124),(R u124 Z3302 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3376,Z7106,(R u1 Z9 1)⟩,⟨(R Z985 u84 84),(R Z4272 u84 84),Z7747,(R Z985 u84 84)⟩,⟨(R u29 Z1567 29),(R Z5263 u79 79),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u44 Z2452 44),Z6138,(R u44 Z2452 44),(R u44 Z2452 44)⟩⟩,⟨⟨(R u1 Z207 1),Z3582,Z7321,(R u1 Z207 1)⟩,⟨Z1156,(R (R Z4540 u56 56) u120 120),Z1156,Z1156⟩,⟨Z1819,(R (R (R Z5404 u56 56) u84 84) u120 120),Z1819,Z1819⟩,⟨(R u49 Z2590 49),Z6360,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z481,Z3811,Z7525,Z481⟩,⟨Z1335,(R Z4926 u79 79),Z1335,Z1335⟩,⟨(R u39 Z2032 39),(R (R Z5604 u56 56) u120 120),(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨Z2942,Z6498,Z2942,Z2942⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z4107 u56 56) u120 120),Z7641,(R u45 (R u29 Z634 29) 45)⟩,⟨Z1440,(R (R (R Z5084 u56 56) u84 84) u120 120),Z1440,Z1440⟩,⟨(R u44 Z2251 44),(R (R Z5785 u56 56) u120 120),(R u44 Z2251 44),(R u44 Z2251 44)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z6682,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3456,Z7139,(R u65 Z32 65)⟩,⟨(R u29 Z1057 29),Z4322,Z7785,(R u29 Z1057 29)⟩,⟨Z1639,(R Z5313 u84 84),Z1639,Z1639⟩,⟨(R u49 Z2496 49),Z6182,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z281,Z3635,Z7348,Z281⟩,⟨Z1187,(R (R Z4608 u56 56) u120 120),Z1187,Z1187⟩,⟨Z1856,Z5458,Z1856,Z1856⟩,⟨(R Z2651 u56 56),Z6394,(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨Z503,Z3861,Z7545,Z503⟩,⟨Z1362,Z4952,Z1362,Z1362⟩,⟨(R u44 Z2138 44),(R (R Z5649 u56 56) u120 120),(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨(R u124 Z2985 124),Z6538,(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩,⟨⟨Z750,Z4154,Z7661,Z750⟩,⟨(R u29 Z1477 29),Z5142,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2316 109),Z5862,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3207,Z6905,Z3207,Z3207⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3495,Z7211,(R u65 Z69 65)⟩,⟨Z1111,Z4396,Z1111,Z1111⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5340 u84 84),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2519 113),Z6220,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u72 Z329 72),Z3682,Z7390,(R u72 Z329 72)⟩,⟨(R (R Z1227 u8 8) u56 56),(R (R Z4678 u56 56) u120 120),(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨Z1943,(R (R Z5495 u56 56) u120 120),Z1943,Z1943⟩,⟨Z2742,Z6428,Z2742,Z2742⟩⟩,⟨⟨Z534,Z3886,Z7576,Z534⟩,⟨Z1391,Z5006,Z1391,Z1391⟩,⟨(R Z2184 u108 108),(R (R Z5703 u56 56) u120 120),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u124 Z3028 124),Z6582,(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4196 u79 79),Z7696,(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1498 93),(R (R Z5193 u79 79) u84 84),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 Z2333 45),Z6060,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3267,Z6976,Z3267,Z3267⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3540,Z7253,(R u65 Z127 65)⟩,⟨Z1137,Z4494,Z1137,Z1137⟩,⟨Z1760,(R Z5368 u84 84),Z1760,Z1760⟩,⟨(R u113 Z2552 113),Z6264,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u1 Z420 1),Z3735,Z7506,(R u1 Z420 1)⟩,⟨Z1307,(R Z4904 u79 79),Z1307,Z1307⟩,⟨Z1975,Z5553,Z1975,Z1975⟩,⟨(R Z2786 u120 120),Z6464,(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨(R u16 Z566 16),Z4074,Z7606,(R u16 Z566 16)⟩,⟨Z1412,(R (R Z5053 u56 56) u120 120),Z1412,Z1412⟩,⟨Z2215,Z5741,Z2215,Z2215⟩,⟨(R u124 Z3085 124),Z6626,(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨(R Z930 u84 84),(R Z4230 u79 79),Z7722,(R Z930 u84 84)⟩,⟨(R u93 Z1530 93),(R Z5229 u79 79),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u109 Z2365 109),Z6106,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨(R Z3314 u120 120),Z7054,(R Z3314 u120 120),(R Z3314 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3412,Z7114,(R u65 Z19 65)⟩,⟨Z991,(R Z4280 u84 84),Z7761,Z991⟩,⟨(R u93 Z1581 93),(R Z5272 u79 79),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2475,Z6149,Z2475,Z2475⟩⟩,⟨⟨(R u65 Z233 65),Z3591,Z7332,(R u65 Z233 65)⟩,⟨Z1167,Z4554,Z1167,Z1167⟩,⟨Z1824,Z5422,Z1824,Z1824⟩,⟨(R u113 Z2604 113),Z6368,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z486,Z3823,Z7531,Z486⟩,⟨Z1345,(R Z4932 u79 79),Z1345,Z1345⟩,⟨(R u72 Z2069 72),Z5612,(R u72 Z2069 72),(R u72 Z2069 72)⟩,⟨Z2965,Z6510,Z2965,Z2965⟩⟩,⟨⟨Z671,(R Z4122 u79 79),Z7646,Z671⟩,⟨(R u124 Z1446 124),(R (R Z5098 u56 56) u120 120),(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u44 Z2260 44),Z5800,(R u44 Z2260 44),(R u44 Z2260 44)⟩,⟨Z3169,Z6692,Z3169,Z3169⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3463,Z7163,(R u1 Z41 1)⟩,⟨(R u93 Z1077 93),Z4334,Z7792,(R u93 Z1077 93)⟩,⟨Z1650,(R Z5317 u84 84),Z1650,Z1650⟩,⟨(R u113 Z2507 113),Z6192,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u72 Z286 72),Z3642,Z7353,(R u72 Z286 72)⟩,⟨Z1196,Z4652,Z1196,Z1196⟩,⟨(R Z1865 u108 108),Z5467,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u124 Z2662 124),Z6401,(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨Z507,Z3874,Z7557,Z507⟩,⟨Z1370,Z4967,Z1370,Z1370⟩,⟨Z2146,Z5657,Z2146,Z2146⟩,⟨Z2989,Z6550,Z2989,Z2989⟩⟩,⟨⟨(R u16 Z783 16),Z4166,Z7677,(R u16 Z783 16)⟩,⟨(R u93 Z1486 93),Z5151,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2320 109),Z5938,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3216,Z6947,Z3216,Z3216⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3503,Z7227,(R u1 Z99 1)⟩,⟨Z1118,Z4426,Z1118,Z1118⟩,⟨Z1712,(R Z5345 u84 84),Z1712,Z1712⟩,⟨(R u49 Z2524 49),Z6238,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u72 Z382 72),Z3688,Z7490,(R u72 Z382 72)⟩,⟨(R u72 Z1241 72),(R (R Z4694 u56 56) u120 120),(R u72 Z1241 72),(R u72 Z1241 72)⟩,⟨Z1948,(R (R Z5504 u56 56) u120 120),Z1948,Z1948⟩,⟨Z2768,Z6436,Z2768,Z2768⟩⟩,⟨⟨Z542,Z3935,Z7583,Z542⟩,⟨Z1395,Z5015,Z1395,Z1395⟩,⟨(R Z2188 u108 108),Z5712,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u124 Z3032 124),Z6592,(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4206 u79 79),Z7702,(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1502 29),(R (R Z5199 u79 79) u84 84),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2337 45),Z6068,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R (R Z3285 u56 56) u60 60),Z6986,(R (R Z3285 u56 56) u60 60),(R (R Z3285 u56 56) u60 60)⟩⟩⟩,⟨⟨⟨(R u72 (R u68 Z172 68) 72),Z3547,Z7279,(R u72 (R u68 Z172 68) 72)⟩,⟨Z1143,Z4515,Z1143,Z1143⟩,⟨Z1765,(R Z5373 u84 84),Z1765,Z1765⟩,⟨(R u113 Z2556 113),Z6278,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u65 Z441 65),Z3756,Z7510,(R u65 Z441 65)⟩,⟨Z1316,Z4908,Z1316,Z1316⟩,⟨(R u39 Z1983 39),(R (R Z5573 u56 56) u120 120),(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨Z2831,Z6476,Z2831,Z2831⟩⟩,⟨⟨(R u44 (R u16 Z572 16) 44),Z4080,Z7624,(R u44 (R u16 Z572 16) 44)⟩,⟨Z1416,(R Z5062 u79 79),Z1416,Z1416⟩,⟨Z2235,(R (R Z5749 u56 56) u120 120),Z2235,Z2235⟩,⟨(R u124 Z3093 124),Z6658,(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨Z934,(R Z4236 u79 79),Z7729,Z934⟩,⟨(R u93 Z1534 93),(R Z5242 u79 79),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u45 Z2386 45),Z6115,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3320,Z7064,Z3320,Z3320⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3422,Z7122,(R u65 Z24 65)⟩,⟨Z998,(R Z4294 u84 84),Z7771,Z998⟩,⟨(R u93 Z1594 93),(R (R (R Z5281 u56 56) u79 79) u120 120),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R Z2485 u80 80),Z6156,(R Z2485 u80 80),(R Z2485 u80 80)⟩⟩,⟨⟨Z255,Z3596,Z7339,Z255⟩,⟨Z1172,(R (R Z4575 u56 56) u120 120),Z1172,Z1172⟩,⟨(R u44 Z1832 44),Z5433,(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R u113 Z2614 113),Z6372,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z492,Z3848,Z7536,Z492⟩,⟨Z1353,(R Z4939 u84 84),Z1353,Z1353⟩,⟨Z2083,(R (R Z5621 u56 56) u120 120),Z2083,Z2083⟩,⟨(R Z2972 u60 60),Z6518,(R Z2972 u60 60),(R Z2972 u60 60)⟩⟩,⟨⟨Z696,Z4130,Z7651,Z696⟩,⟨(R u124 Z1455 124),Z5120,(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R (R u44 Z2267 44) u60 60),(R (R Z5813 u56 56) u120 120),(R (R u44 Z2267 44) u60 60),(R (R u44 Z2267 44) u60 60)⟩,⟨Z3180,Z6704,Z3180,Z3180⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3469,Z7177,(R u1 Z45 1)⟩,⟨Z1091,Z4348,Z7809,Z1091⟩,⟨(R Z1656 u80 80),(R Z5322 u84 84),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u113 Z2511 113),Z6198,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z290,Z3649,Z7362,Z290⟩,⟨Z1200,(R (R Z4658 u56 56) u120 120),Z1200,Z1200⟩,⟨(R u109 Z1906 109),Z5474,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u49 Z2688 49),Z6408,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z511,Z3878,Z7562,Z511⟩,⟨Z1380,Z4981,Z1380,Z1380⟩,⟨(R u44 Z2152 44),(R (R Z5668 u56 56) u120 120),(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨Z2997,Z6558,Z2997,Z2997⟩⟩,⟨⟨(R u16 Z790 16),(R (R Z4174 u56 56) u120 120),Z7686,(R u16 Z790 16)⟩,⟨(R u93 Z1490 93),Z5160,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2324 109),Z6035,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3242,Z6953,Z3242,Z3242⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3527,Z7237,(R u1 Z103 1)⟩,⟨Z1122,Z4450,Z1122,Z1122⟩,⟨Z1735,(R Z5353 u84 84),Z1735,Z1735⟩,⟨(R u49 Z2528 49),Z6246,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u72 Z389 72),Z3718,Z7495,(R u72 Z389 72)⟩,⟨(R u29 Z1267 29),Z4706,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z1963,(R (R Z5528 u56 56) u120 120),Z1963,Z1963⟩,⟨Z2778,Z6448,Z2778,Z2778⟩⟩,⟨⟨Z554,(R Z4054 u79 79),Z7591,Z554⟩,⟨Z1403,(R (R Z5025 u56 56) u120 120),Z1403,Z1403⟩,⟨(R u44 Z2193 44),(R (R Z5721 u56 56) u120 120),(R u44 Z2193 44),(R u44 Z2193 44)⟩,⟨Z3038,Z6606,Z3038,Z3038⟩⟩,⟨⟨Z894,(R Z4214 u79 79),Z7707,Z894⟩,⟨(R u29 Z1506 29),(R (R Z5206 u79 79) u84 84),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2357 109),Z6080,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3294,Z6992,Z3294,Z3294⟩⟩⟩,⟨⟨⟨(R u72 (R u68 Z180 68) 72),Z3568,Z7309,(R u72 (R u68 Z180 68) 72)⟩,⟨Z1147,Z4527,Z1147,Z1147⟩,⟨Z1789,(R (R (R Z5378 u56 56) u84 84) u120 120),Z1789,Z1789⟩,⟨Z2575,Z6288,Z2575,Z2575⟩⟩,⟨⟨Z459,Z3769,Z7514,Z459⟩,⟨Z1323,Z4914,Z1323,Z1323⟩,⟨(R u39 Z1996 39),(R (R Z5583 u56 56) u120 120),(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨(R (R Z2837 u103 103) u120 120),Z6484,(R (R Z2837 u103 103) u120 120),(R (R Z2837 u103 103) u120 120)⟩⟩,⟨⟨(R u44 Z581 44),Z4096,Z7631,(R u44 Z581 44)⟩,⟨Z1424,(R (R (R Z5069 u56 56) u79 79) u120 120),Z1424,Z1424⟩,⟨(R Z2239 u108 108),(R (R Z5757 u56 56) u120 120),(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨(R u124 (R Z3101 u108 108) 124),Z6668,(R u124 (R Z3101 u108 108) 124),(R u124 (R Z3101 u108 108) 124)⟩⟩,⟨⟨Z958,(R Z4250 u79 79),Z7736,Z958⟩,⟨Z1553,(R Z5249 u79 79),Z1553,Z1553⟩,⟨(R u45 (R u39 Z2396 39) 45),Z6122,(R u45 (R u39 Z2396 39) 45),(R u45 (R u39 Z2396 39) 45)⟩,⟨Z3326,Z7085,Z3326,Z3326⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3372,Z7092,(R u1 Z5 1)⟩,⟨Z980,(R Z4260 u84 84),Z7743,Z980⟩,⟨(R u29 Z1564 29),(R Z5259 u79 79),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2420 109),Z6132,(R u109 Z2420 109),(R u109 Z2420 109)⟩⟩,⟨⟨(R u1 Z195 1),Z3575,Z7318,(R u1 Z195 1)⟩,⟨Z1153,Z4536,Z1153,Z1153⟩,⟨Z1815,(R Z5397 u84 84),Z1815,Z1815⟩,⟨(R u49 Z2587 49),Z6354,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z475,Z3799,Z7521,Z475⟩,⟨Z1331,(R (R Z4921 u79 79) u84 84),Z1331,Z1331⟩,⟨(R u39 Z2003 39),Z5601,(R u39 Z2003 39),(R u39 Z2003 39)⟩,⟨(R u113 Z2928 113),Z6492,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u68 Z605 68),Z4103,Z7638,(R u68 Z605 68)⟩,⟨(R Z1437 u60 60),(R Z5079 u84 84),(R Z1437 u60 60),(R Z1437 u60 60)⟩,⟨(R u44 Z2246 44),(R (R Z5775 u56 56) u120 120),(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z6678,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3452,Z7131,(R u65 Z29 65)⟩,⟨Z1042,Z4314,Z7782,Z1042⟩,⟨(R u16 Z1625 16),(R (R (R Z5303 u56 56) u79 79) u120 120),(R u16 Z1625 16),(R u16 Z1625 16)⟩,⟨(R u49 Z2493 49),Z6172,(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨(R u72 Z275 72),Z3620,Z7344,(R u72 Z275 72)⟩,⟨Z1180,Z4604,Z1180,Z1180⟩,⟨Z1850,(R (R Z5450 u56 56) u120 120),Z1850,Z1850⟩,⟨Z2628,Z6386,Z2628,Z2628⟩⟩,⟨⟨Z499,Z3855,Z7542,Z499⟩,⟨Z1358,(R Z4946 u84 84),Z1358,Z1358⟩,⟨(R u109 Z2128 109),Z5645,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2979,Z6532,Z2979,Z2979⟩⟩,⟨⟨(R Z721 u80 80),Z4146,Z7657,(R Z721 u80 80)⟩,⟨(R u29 Z1472 29),Z5138,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u109 Z2313 109),(R (R Z5853 u56 56) u120 120),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3198,Z6893,Z3198,Z3198⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3489,Z7207,(R u65 Z66 65)⟩,⟨Z1105,Z4378,Z7844,Z1105⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5331 u84 84),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2516 113),Z6212,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z314,Z3675,Z7376,Z314⟩,⟨Z1212,Z4671,Z1212,Z1212⟩,⟨Z1936,(R (R Z5490 u56 56) u120 120),Z1936,Z1936⟩,⟨(R u113 Z2726 113),Z6418,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z522,Z3883,Z7570,Z522⟩,⟨Z1385,(R (R Z4998 u56 56) u120 120),Z1385,Z1385⟩,⟨Z2179,(R (R Z5694 u56 56) u120 120),Z2179,Z2179⟩,⟨(R Z3023 u60 60),Z6572,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R u16 (R Z802 u8 8) 16),(R (R Z4192 u79 79) u84 84),Z7692,(R u16 (R Z802 u8 8) 16)⟩,⟨(R u93 Z1495 93),(R (R Z5183 u56 56) u120 120),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2330 45),Z6052,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3261,Z6971,Z3261,Z3261⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3534,Z7248,(R u68 (R u65 Z118 65) 68)⟩,⟨Z1133,Z4470,Z1133,Z1133⟩,⟨Z1756,(R Z5364 u84 84),Z1756,Z1756⟩,⟨(R u113 Z2549 113),Z6258,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R (R u72 Z403 72) u80 80),Z3730,Z7502,(R (R u72 Z403 72) u80 80)⟩,⟨(R u93 Z1293 93),(R (R Z4719 u56 56) u120 120),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z1972,Z5542,Z1972,Z1972⟩,⟨(R Z2783 u120 120),Z6458,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R Z563 u79 79),Z4062,Z7601,(R Z563 u79 79)⟩,⟨Z1409,(R (R Z5043 u56 56) u120 120),Z1409,Z1409⟩,⟨Z2204,Z5736,Z2204,Z2204⟩,⟨(R u124 Z3080 124),Z6618,(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨Z907,(R Z4226 u79 79),Z7718,Z907⟩,⟨(R u93 Z1527 93),(R (R (R Z5218 u56 56) u79 79) u120 120),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2362 109),Z6092,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨(R u124 Z3303 124),Z7012,(R u124 Z3303 124),(R u124 Z3303 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3378,Z7108,(R u1 Z11 1)⟩,⟨(R Z986 u84 84),(R Z4274 u84 84),Z7754,(R Z986 u84 84)⟩,⟨(R u29 Z1568 29),(R (R (R Z5264 u56 56) u79 79) u120 120),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u44 (R u16 Z2453 16) 44),Z6140,(R u44 (R u16 Z2453 16) 44),(R u44 (R u16 Z2453 16) 44)⟩⟩,⟨⟨(R u65 Z221 65),Z3585,Z7323,(R u65 Z221 65)⟩,⟨Z1158,Z4546,Z1158,Z1158⟩,⟨(R u44 Z1820 44),(R (R (R Z5408 u56 56) u84 84) u120 120),(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R u49 Z2591 49),Z6362,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z482,Z3813,Z7526,Z482⟩,⟨Z1336,(R Z4927 u79 79),Z1336,Z1336⟩,⟨Z2041,Z5606,Z2041,Z2041⟩,⟨Z2946,Z6500,Z2946,Z2946⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z4108 u56 56) u120 120),Z7642,(R u109 (R u93 Z654 93) 109)⟩,⟨Z1442,Z5091,Z1442,Z1442⟩,⟨(R u44 Z2253 44),Z5788,(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6683,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3458,Z7146,(R u65 Z34 65)⟩,⟨Z1065,Z4327,Z7786,Z1065⟩,⟨Z1641,(R Z5314 u84 84),Z1641,Z1641⟩,⟨(R u49 Z2499 49),Z6184,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨Z282,Z3637,Z7349,Z282⟩,⟨Z1192,Z4618,Z1192,Z1192⟩,⟨(R u68 Z1857 68),Z5459,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R Z2652 u60 60),Z6396,(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨Z504,Z3866,Z7552,Z504⟩,⟨Z1364,Z4957,Z1364,Z1364⟩,⟨(R u44 Z2139 44),Z5653,(R u44 Z2139 44),(R u44 Z2139 44)⟩,⟨(R u124 Z2986 124),Z6540,(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨(R u16 Z778 16),Z4156,Z7673,(R u16 Z778 16)⟩,⟨(R u29 Z1483 29),Z5143,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2317 109),(R (R Z5864 u56 56) u120 120),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3208,Z6918,Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3496,Z7215,(R u65 Z70 65)⟩,⟨Z1114,Z4402,Z1114,Z1114⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5341 u84 84),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2521 113),Z6224,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u72 Z332 72),Z3683,Z7394,(R u72 Z332 72)⟩,⟨Z1229,(R (R Z4679 u56 56) u120 120),Z1229,Z1229⟩,⟨Z1945,(R (R Z5499 u56 56) u120 120),Z1945,Z1945⟩,⟨Z2754,Z6430,Z2754,Z2754⟩⟩,⟨⟨Z536,Z3888,Z7577,Z536⟩,⟨Z1392,Z5007,Z1392,Z1392⟩,⟨(R Z2185 u108 108),(R (R Z5704 u56 56) u120 120),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u124 Z3029 124),Z6584,(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4198 u79 79),Z7697,(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1499 93),(R (R Z5194 u79 79) u84 84),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2334 45),Z6062,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3268,Z6982,Z3268,Z3268⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3542,Z7257,(R u65 Z128 65)⟩,⟨Z1138,(R (R Z4498 u56 56) u120 120),Z1138,Z1138⟩,⟨Z1761,(R (R (R Z5369 u56 56) u84 84) u120 120),Z1761,Z1761⟩,⟨(R u113 Z2553 113),Z6270,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u1 Z421 1),Z3738,Z7507,(R u1 Z421 1)⟩,⟨Z1309,(R Z4905 u84 84),Z1309,Z1309⟩,⟨Z1976,Z5554,Z1976,Z1976⟩,⟨Z2787,Z6470,Z2787,Z2787⟩⟩,⟨⟨Z568,Z4075,Z7607,Z568⟩,⟨Z1413,(R (R Z5057 u79 79) u84 84),Z1413,Z1413⟩,⟨Z2230,Z5742,Z2230,Z2230⟩,⟨(R u124 Z3087 124),Z6628,(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨(R Z931 u84 84),(R Z4231 u79 79),Z7724,(R Z931 u84 84)⟩,⟨(R u93 Z1531 93),(R (R (R Z5231 u56 56) u79 79) u120 120),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨Z2382,Z6108,Z2382,Z2382⟩,⟨Z3317,Z7055,Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3413,Z7117,(R u65 Z21 65)⟩,⟨Z993,(R Z4286 u84 84),Z7762,Z993⟩,⟨(R u93 Z1583 93),(R (R (R Z5273 u56 56) u79 79) u120 120),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R Z2482 u108 108),Z6150,(R Z2482 u108 108),(R Z2482 u108 108)⟩⟩,⟨⟨(R u65 Z239 65),Z3593,Z7334,(R u65 Z239 65)⟩,⟨Z1169,Z4556,Z1169,Z1169⟩,⟨(R u44 Z1826 44),(R (R Z5427 u56 56) u120 120),(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨(R u113 Z2605 113),Z6369,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z488,Z3830,Z7533,Z488⟩,⟨Z1347,(R (R (R Z4933 u56 56) u79 79) u120 120),Z1347,Z1347⟩,⟨(R u72 Z2071 72),(R (R Z5613 u56 56) u120 120),(R u72 Z2071 72),(R u72 Z2071 72)⟩,⟨(R Z2967 u60 60),Z6512,(R Z2967 u60 60),(R Z2967 u60 60)⟩⟩,⟨⟨(R u16 Z682 16),(R Z4124 u79 79),Z7647,(R u16 Z682 16)⟩,⟨(R u124 Z1449 124),Z5100,(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R (R u44 Z2263 44) u60 60),(R (R Z5803 u56 56) u120 120),(R (R u44 Z2263 44) u60 60),(R (R u44 Z2263 44) u60 60)⟩,⟨Z3170,Z6694,Z3170,Z3170⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3464,Z7165,(R u1 Z42 1)⟩,⟨(R u93 Z1082 93),Z4336,Z7803,(R u93 Z1082 93)⟩,⟨(R Z1653 u80 80),(R Z5318 u84 84),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u113 Z2508 113),Z6193,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u72 Z287 72),Z3644,Z7354,(R u72 Z287 72)⟩,⟨Z1197,Z4654,Z1197,Z1197⟩,⟨Z1871,(R (R Z5469 u56 56) u120 120),Z1871,Z1871⟩,⟨(R u124 Z2668 124),Z6402,(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨Z508,Z3875,Z7558,Z508⟩,⟨Z1374,Z4970,Z1374,Z1374⟩,⟨(R u44 Z2149 44),(R (R Z5659 u56 56) u120 120),(R u44 Z2149 44),(R u44 Z2149 44)⟩,⟨Z2990,Z6552,Z2990,Z2990⟩⟩,⟨⟨(R u16 Z784 16),Z4168,Z7680,(R u16 Z784 16)⟩,⟨(R u93 Z1487 93),Z5152,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2321 109),Z6030,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3234,Z6948,Z3234,Z3234⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3505,Z7228,(R u1 Z100 1)⟩,⟨Z1119,Z4427,Z1119,Z1119⟩,⟨Z1723,(R Z5347 u84 84),Z1723,Z1723⟩,⟨(R u49 Z2525 49),Z6240,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u72 Z383 72),Z3691,Z7491,(R u72 Z383 72)⟩,⟨(R (R Z1249 u84 84) u120 120),(R (R Z4695 u56 56) u120 120),(R (R Z1249 u84 84) u120 120),(R (R Z1249 u84 84) u120 120)⟩,⟨Z1949,(R (R Z5505 u56 56) u120 120),Z1949,Z1949⟩,⟨Z2769,Z6440,Z2769,Z2769⟩⟩,⟨⟨Z546,Z4050,Z7584,Z546⟩,⟨Z1396,Z5016,Z1396,Z1396⟩,⟨Z2189,(R (R Z5713 u56 56) u120 120),Z2189,Z2189⟩,⟨(R u124 Z3033 124),Z6594,(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4210 u79 79),Z7703,(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1503 29),(R (R Z5202 u79 79) u84 84),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u45 Z2338 45),Z6070,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R (R Z3289 u56 56) u60 60),Z6987,(R (R Z3289 u56 56) u60 60),(R (R Z3289 u56 56) u60 60)⟩⟩⟩,⟨⟨⟨(R u72 (R u68 Z174 68) 72),Z3563,Z7284,(R u72 (R u68 Z174 68) 72)⟩,⟨Z1144,Z4519,Z1144,Z1144⟩,⟨(R u39 Z1770 39),(R Z5375 u84 84),(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u113 Z2557 113),Z6280,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u65 Z446 65),Z3763,Z7511,(R u65 Z446 65)⟩,⟨Z1317,Z4909,Z1317,Z1317⟩,⟨(R u39 Z1984 39),(R (R Z5577 u56 56) u120 120),(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨(R (R Z2834 u103 103) u120 120),Z6478,(R (R Z2834 u103 103) u120 120),(R (R Z2834 u103 103) u120 120)⟩⟩,⟨⟨(R u44 Z575 44),Z4082,Z7625,(R u44 Z575 44)⟩,⟨Z1418,(R Z5063 u79 79),Z1418,Z1418⟩,⟨(R Z2236 u108 108),Z5754,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u124 Z3096 124),Z6660,(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩,⟨⟨Z936,(R (R (R Z4238 u56 56) u79 79) u120 120),Z7731,Z936⟩,⟨(R u93 Z1535 93),(R (R (R Z5243 u56 56) u79 79) u120 120),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u45 (R u39 Z2393 39) 45),Z6116,(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩,⟨Z3323,Z7082,Z3323,Z3323⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3424,Z7124,(R u65 Z25 65)⟩,⟨Z1000,(R Z4296 u84 84),Z7772,Z1000⟩,⟨(R Z1604 u79 79),(R Z5283 u79 79),(R Z1604 u79 79),(R Z1604 u79 79)⟩,⟨(R (R Z2486 u80 80) u108 108),Z6162,(R (R Z2486 u80 80) u108 108),(R (R Z2486 u80 80) u108 108)⟩⟩,⟨⟨Z267,Z3613,Z7340,Z267⟩,⟨Z1173,(R (R Z4576 u56 56) u120 120),Z1173,Z1173⟩,⟨(R u44 Z1835 44),Z5436,(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨(R u113 Z2615 113),Z6378,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z495,Z3849,Z7537,Z495⟩,⟨Z1354,(R Z4941 u84 84),Z1354,Z1354⟩,⟨(R u45 Z2084 45),Z5632,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u124 Z2973 124),Z6520,(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨Z714,Z4132,Z7652,Z714⟩,⟨(R u124 Z1458 124),Z5121,(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R (R u44 Z2268 44) u60 60),(R (R Z5839 u56 56) u120 120),(R (R u44 Z2268 44) u60 60),(R (R u44 Z2268 44) u60 60)⟩,⟨Z3181,Z6708,Z3181,Z3181⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3470,Z7202,(R u68 (R u65 Z62 65) 68)⟩,⟨Z1095,Z4350,Z7810,Z1095⟩,⟨(R Z1657 u80 80),(R (R (R Z5323 u56 56) u84 84) u120 120),(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u113 Z2512 113),Z6200,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z291,Z3651,Z7364,Z291⟩,⟨Z1201,(R (R Z4659 u56 56) u120 120),Z1201,Z1201⟩,⟨(R u109 Z1917 109),Z5476,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2705,Z6410,Z2705,Z2705⟩⟩,⟨⟨Z512,Z3879,Z7563,Z512⟩,⟨Z1381,(R (R Z4987 u56 56) u120 120),Z1381,Z1381⟩,⟨Z2156,Z5675,Z2156,Z2156⟩,⟨Z2999,Z6560,Z2999,Z2999⟩⟩,⟨⟨(R u16 Z793 16),(R (R Z4175 u56 56) u120 120),Z7687,(R u16 Z793 16)⟩,⟨(R u93 Z1491 93),(R (R Z5161 u56 56) u120 120),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2325 109),Z6036,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3246,Z6954,Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3528,Z7238,(R u1 Z104 1)⟩,⟨Z1125,(R (R Z4454 u56 56) u120 120),Z1125,Z1125⟩,⟨Z1736,(R Z5354 u84 84),Z1736,Z1736⟩,⟨(R u49 Z2529 49),Z6248,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u72 (R u68 Z391 68) 72),Z3725,Z7496,(R u72 (R u68 Z391 68) 72)⟩,⟨(R u93 Z1281 93),(R (R Z4714 u56 56) u120 120),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1966,Z5532,Z1966,Z1966⟩,⟨Z2779,Z6450,Z2779,Z2779⟩⟩,⟨⟨(R Z559 u79 79),(R Z4055 u79 79),Z7592,(R Z559 u79 79)⟩,⟨Z1405,Z5027,Z1405,Z1405⟩,⟨(R u44 Z2196 44),Z5724,(R u44 Z2196 44),(R u44 Z2196 44)⟩,⟨Z3042,Z6608,Z3042,Z3042⟩⟩,⟨⟨Z897,(R Z4215 u79 79),Z7708,Z897⟩,⟨(R u29 Z1507 29),(R Z5208 u79 79),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2358 109),Z6082,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R u124 Z3296 124),Z6995,(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩⟩,⟨⟨⟨(R u68 Z182 68),Z3569,Z7311,(R u68 Z182 68)⟩,⟨Z1148,Z4530,Z1148,Z1148⟩,⟨Z1799,(R Z5380 u84 84),Z1799,Z1799⟩,⟨(R u49 Z2576 49),Z6290,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z462,Z3793,Z7516,Z462⟩,⟨Z1327,Z4915,Z1327,Z1327⟩,⟨(R u39 Z1998 39),Z5587,(R u39 Z1998 39),(R u39 Z1998 39)⟩,⟨(R (R Z2838 u103 103) u120 120),Z6486,(R (R Z2838 u103 103) u120 120),(R (R Z2838 u103 103) u120 120)⟩⟩,⟨⟨(R u44 (R u16 Z584 16) 44),Z4098,Z7633,(R u44 (R u16 Z584 16) 44)⟩,⟨Z1425,(R Z5073 u84 84),Z1425,Z1425⟩,⟨(R Z2240 u108 108),Z5768,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u124 (R Z3102 u108 108) 124),Z6672,(R u124 (R Z3102 u108 108) 124),(R u124 (R Z3102 u108 108) 124)⟩⟩,⟨⟨Z959,(R Z4251 u79 79),Z7737,Z959⟩,⟨(R u29 Z1554 29),(R Z5252 u79 79),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u45 (R u39 Z2397 39) 45),Z6124,(R u45 (R u39 Z2397 39) 45),(R u45 (R u39 Z2397 39) 45)⟩,⟨Z3328,Z7086,Z3328,Z3328⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3373,Z7093,(R u1 Z6 1)⟩,⟨(R Z983 u84 84),(R Z4266 u84 84),Z7744,(R Z983 u84 84)⟩,⟨(R u29 Z1565 29),(R Z5261 u79 79),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨Z2435,Z6134,Z2435,Z2435⟩⟩,⟨⟨(R u1 Z200 1),Z3577,Z7319,(R u1 Z200 1)⟩,⟨Z1154,(R (R Z4538 u56 56) u120 120),Z1154,Z1154⟩,⟨(R Z1817 u103 103),(R (R (R Z5399 u56 56) u84 84) u120 120),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u49 Z2588 49),Z6356,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z476,Z3800,Z7522,Z476⟩,⟨Z1332,(R Z4922 u79 79),Z1332,Z1332⟩,⟨Z2030,Z5602,Z2030,Z2030⟩,⟨(R u113 Z2933 113),Z6494,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R (R Z614 u80 80) u108 108),Z4104,Z7639,(R (R Z614 u80 80) u108 108)⟩,⟨(R Z1438 u60 60),(R Z5082 u84 84),(R Z1438 u60 60),(R Z1438 u60 60)⟩,⟨(R u44 Z2247 44),(R (R Z5779 u56 56) u120 120),(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z6680,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3454,Z7133,(R u65 Z30 65)⟩,⟨(R u29 Z1044 29),Z4315,Z7783,(R u29 Z1044 29)⟩,⟨(R u16 Z1626 16),(R (R (R Z5308 u56 56) u79 79) u120 120),(R u16 Z1626 16),(R u16 Z1626 16)⟩,⟨(R u49 Z2494 49),Z6178,(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨(R u72 Z276 72),Z3632,Z7345,(R u72 Z276 72)⟩,⟨Z1181,(R (R Z4606 u56 56) u120 120),Z1181,Z1181⟩,⟨(R u68 Z1851 68),Z5455,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R (R Z2649 u56 56) u60 60),Z6388,(R (R Z2649 u56 56) u60 60),(R (R Z2649 u56 56) u60 60)⟩⟩,⟨⟨Z500,Z3856,Z7543,Z500⟩,⟨Z1359,(R Z4947 u84 84),Z1359,Z1359⟩,⟨Z2133,Z5646,Z2133,Z2133⟩,⟨(R u124 Z2983 124),Z6534,(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩,⟨⟨Z722,Z4148,Z7658,Z722⟩,⟨(R u29 Z1473 29),Z5139,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2314 109),(R (R Z5858 u56 56) u120 120),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3205,Z6895,Z3205,Z3205⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3491,Z7209,(R u65 Z67 65)⟩,⟨Z1107,Z4382,Z7845,Z1107⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5334 u84 84),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2517 113),Z6214,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u39 Z320 39),Z3677,Z7384,(R u39 Z320 39)⟩,⟨(R Z1222 u8 8),Z4674,(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨Z1937,Z5492,Z1937,Z1937⟩,⟨Z2731,Z6420,Z2731,Z2731⟩⟩,⟨⟨Z531,Z3884,Z7572,Z531⟩,⟨Z1388,Z5002,Z1388,Z1388⟩,⟨Z2182,Z5697,Z2182,Z2182⟩,⟨(R Z3024 u60 60),Z6578,(R Z3024 u60 60),(R Z3024 u60 60)⟩⟩,⟨⟨(R u16 (R Z803 u8 8) 16),(R Z4194 u79 79),Z7693,(R u16 (R Z803 u8 8) 16)⟩,⟨(R u93 Z1496 93),(R (R Z5188 u56 56) u120 120),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2331 45),Z6054,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3263,Z6972,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3536,Z7249,(R u65 Z125 65)⟩,⟨Z1134,Z4474,Z1134,Z1134⟩,⟨Z1757,(R Z5366 u84 84),Z1757,Z1757⟩,⟨(R u113 Z2550 113),Z6260,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z406,Z3732,Z7503,Z406⟩,⟨(R u93 Z1299 93),(R (R Z4720 u56 56) u120 120),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z1973,(R (R Z5547 u56 56) u120 120),Z1973,Z1973⟩,⟨(R Z2784 u120 120),Z6460,(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨(R Z564 u79 79),Z4066,Z7602,(R Z564 u79 79)⟩,⟨Z1410,(R (R Z5047 u56 56) u120 120),Z1410,Z1410⟩,⟨Z2205,Z5737,Z2205,Z2205⟩,⟨(R u124 Z3082 124),Z6620,(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨Z908,(R Z4227 u79 79),Z7719,Z908⟩,⟨(R u93 Z1528 93),(R Z5223 u79 79),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2363 109),Z6096,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3306,Z7029,Z3306,Z3306⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3382,Z7109,(R u1 Z12 1)⟩,⟨Z988,(R Z4276 u84 84),Z7755,Z988⟩,⟨(R u29 Z1569 29),(R Z5267 u79 79),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u44 (R u16 Z2454 16) 44),Z6146,(R u44 (R u16 Z2454 16) 44),(R u44 (R u16 Z2454 16) 44)⟩⟩,⟨⟨(R u65 Z226 65),Z3586,Z7328,(R u65 Z226 65)⟩,⟨Z1161,Z4550,Z1161,Z1161⟩,⟨Z1821,(R (R (R Z5413 u56 56) u84 84) u120 120),Z1821,Z1821⟩,⟨(R u113 Z2602 113),Z6364,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z483,Z3816,Z7527,Z483⟩,⟨Z1342,(R Z4928 u79 79),Z1342,Z1342⟩,⟨(R (R Z2056 u8 8) u56 56),Z5607,(R (R Z2056 u8 8) u56 56),(R (R Z2056 u8 8) u56 56)⟩,⟨Z2953,Z6502,Z2953,Z2953⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4118,Z7643,(R u109 (R u93 Z663 93) 109)⟩,⟨(R u124 Z1443 124),Z5093,(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u44 Z2255 44),Z5797,(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6684,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨Z35,Z3460,Z7147,Z35⟩,⟨(R u93 Z1070 93),Z4330,Z7789,(R u93 Z1070 93)⟩,⟨Z1645,(R Z5315 u84 84),Z1645,Z1645⟩,⟨(R u49 Z2505 49),Z6186,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u72 Z284 72),Z3639,Z7351,(R u72 Z284 72)⟩,⟨Z1193,Z4619,Z1193,Z1193⟩,⟨(R u68 Z1860 68),(R (R Z5460 u56 56) u120 120),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R (R Z2653 u56 56) u60 60),Z6397,(R (R Z2653 u56 56) u60 60),(R (R Z2653 u56 56) u60 60)⟩⟩,⟨⟨Z505,Z3868,Z7553,Z505⟩,⟨Z1368,Z4961,Z1368,Z1368⟩,⟨Z2144,Z5654,Z2144,Z2144⟩,⟨(R u124 Z2987 124),Z6546,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨(R u16 Z780 16),Z4162,Z7674,(R u16 Z780 16)⟩,⟨(R u93 Z1484 93),(R (R Z5144 u56 56) u120 120),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2318 109),(R (R Z5865 u56 56) u120 120),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3209,Z6921,Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3498,Z7216,(R u65 Z71 65)⟩,⟨Z1116,(R (R Z4406 u56 56) u120 120),Z1116,Z1116⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5342 u84 84),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2522,Z6228,Z2522,Z2522⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),Z3684,Z7396,(R (R Z352 u79 79) u103 103)⟩,⟨(R u72 Z1230 72),Z4691,(R u72 Z1230 72),(R u72 Z1230 72)⟩,⟨Z1946,Z5501,Z1946,Z1946⟩,⟨(R Z2756 u56 56),Z6432,(R Z2756 u56 56),(R Z2756 u56 56)⟩⟩,⟨⟨Z537,Z3889,Z7579,Z537⟩,⟨Z1393,(R (R Z5008 u56 56) u120 120),Z1393,Z1393⟩,⟨(R Z2186 u108 108),Z5710,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u124 Z3030 124),Z6586,(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4202 u79 79),Z7699,(R u49 (R u1 Z850 1) 49)⟩,⟨Z1500,(R (R Z5197 u79 79) u84 84),Z1500,Z1500⟩,⟨(R u45 Z2335 45),Z6064,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3274,Z6983,Z3274,Z3274⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3543,Z7259,(R u65 Z129 65)⟩,⟨Z1140,Z4506,Z1140,Z1140⟩,⟨Z1762,(R Z5371 u84 84),Z1762,Z1762⟩,⟨(R u113 Z2554 113),Z6272,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3739,Z7508,(R u65 Z434 65)⟩,⟨Z1311,Z4906,Z1311,Z1311⟩,⟨(R u39 Z1978 39),(R (R Z5555 u56 56) u120 120),(R u39 Z1978 39),(R u39 Z1978 39)⟩,⟨(R u39 Z2807 39),Z6472,(R u39 Z2807 39),(R u39 Z2807 39)⟩⟩,⟨⟨(R u44 Z569 44),Z4078,Z7618,(R u44 Z569 44)⟩,⟨Z1414,(R Z5058 u79 79),Z1414,Z1414⟩,⟨Z2232,(R (R Z5743 u56 56) u120 120),Z2232,Z2232⟩,⟨(R u124 Z3089 124),Z6654,(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨(R Z932 u84 84),(R Z4232 u79 79),Z7725,(R Z932 u84 84)⟩,⟨(R u93 Z1532 93),(R Z5234 u79 79),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u45 (R u39 Z2384 39) 45),Z6113,(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩,⟨Z3318,Z7056,Z3318,Z3318⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3417,Z7118,(R u65 Z22 65)⟩,⟨Z994,(R Z4288 u84 84),Z7764,Z994⟩,⟨(R u93 Z1590 93),(R Z5278 u79 79),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R (R Z2483 u80 80) u108 108),Z6152,(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩⟩,⟨⟨Z244,Z3594,Z7335,Z244⟩,⟨Z1170,Z4568,Z1170,Z1170⟩,⟨(R u44 Z1829 44),Z5429,(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨(R u113 Z2612 113),Z6370,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z489,Z3843,Z7534,Z489⟩,⟨Z1348,(R Z4937 u84 84),Z1348,Z1348⟩,⟨(R u72 Z2074 72),Z5618,(R u72 Z2074 72),(R u72 Z2074 72)⟩,⟨(R Z2969 u60 60),Z6514,(R Z2969 u60 60),(R Z2969 u60 60)⟩⟩,⟨⟨(R u16 Z685 16),(R Z4126 u84 84),Z7648,(R u16 Z685 16)⟩,⟨Z1451,(R (R Z5111 u56 56) u120 120),Z1451,Z1451⟩,⟨(R (R u44 Z2265 44) u60 60),(R (R Z5807 u56 56) u120 120),(R (R u44 Z2265 44) u60 60),(R (R u44 Z2265 44) u60 60)⟩,⟨Z3171,Z6696,Z3171,Z3171⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3465,Z7166,(R u1 Z43 1)⟩,⟨(R u93 Z1083 93),Z4342,Z7804,(R u93 Z1083 93)⟩,⟨Z1654,(R Z5320 u84 84),Z1654,Z1654⟩,⟨(R u113 Z2509 113),Z6194,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u72 Z288 72),Z3645,Z7356,(R u72 Z288 72)⟩,⟨Z1198,Z4656,Z1198,Z1198⟩,⟨(R u45 (R u39 Z1873 39) 45),Z5471,(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨(R (R Z2677 u84 84) u120 120),Z6404,(R (R Z2677 u84 84) u120 120),(R (R Z2677 u84 84) u120 120)⟩⟩,⟨⟨Z509,Z3876,Z7559,Z509⟩,⟨Z1376,(R (R Z4975 u56 56) u120 120),Z1376,Z1376⟩,⟨(R u44 Z2150 44),Z5662,(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨Z2991,Z6554,Z2991,Z2991⟩⟩,⟨⟨(R u16 Z787 16),Z4170,Z7681,(R u16 Z787 16)⟩,⟨(R u93 Z1488 93),(R (R Z5153 u56 56) u120 120),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2322 109),Z6032,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3235,Z6950,Z3235,Z3235⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3506,Z7229,(R u1 Z101 1)⟩,⟨Z1120,Z4442,Z1120,Z1120⟩,⟨Z1733,(R (R (R Z5348 u56 56) u84 84) u120 120),Z1733,Z1733⟩,⟨(R u49 Z2526 49),Z6242,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u72 (R u68 Z385 68) 72),Z3707,Z7492,(R u72 (R u68 Z385 68) 72)⟩,⟨Z1254,(R (R Z4696 u56 56) u120 120),Z1254,Z1254⟩,⟨Z1950,(R (R Z5517 u56 56) u120 120),Z1950,Z1950⟩,⟨Z2770,Z6444,Z2770,Z2770⟩⟩,⟨⟨Z547,Z4051,Z7587,Z547⟩,⟨Z1400,(R (R Z5017 u56 56) u120 120),Z1400,Z1400⟩,⟨(R u44 Z2191 44),Z5718,(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨(R u124 Z3034 124),Z6596,(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4211 u79 79),Z7704,(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1504 29),(R (R Z5203 u79 79) u84 84),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u45 Z2339 45),Z6072,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R u124 Z3291 124),Z6989,(R u124 Z3291 124),(R u124 Z3291 124)⟩⟩⟩,⟨⟨⟨(R u68 Z176 68),Z3564,Z7285,(R u68 Z176 68)⟩,⟨Z1145,Z4520,Z1145,Z1145⟩,⟨Z1773,(R Z5376 u84 84),Z1773,Z1773⟩,⟨(R u113 Z2558 113),Z6284,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u65 Z447 65),Z3765,Z7512,(R u65 Z447 65)⟩,⟨Z1321,Z4910,Z1321,Z1321⟩,⟨(R u39 Z1987 39),Z5580,(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨(R Z2835 u120 120),Z6480,(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨(R u16 Z577 16),Z4088,Z7626,(R u16 Z577 16)⟩,⟨Z1419,(R Z5067 u79 79),Z1419,Z1419⟩,⟨(R Z2237 u108 108),Z5755,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u124 (R Z3099 u108 108) 124),Z6662,(R u124 (R Z3099 u108 108) 124),(R u124 (R Z3099 u108 108) 124)⟩⟩,⟨⟨Z941,(R (R (R Z4239 u56 56) u79 79) u120 120),Z7733,Z941⟩,⟨(R u93 Z1536 93),(R Z5245 u79 79),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u45 Z2394 45),Z6118,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3324,Z7083,Z3324,Z3324⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3427,Z7126,(R u65 Z26 65)⟩,⟨Z1002,(R (R (R Z4297 u56 56) u84 84) u120 120),Z7773,Z1002⟩,⟨Z1606,(R Z5292 u79 79),Z1606,Z1606⟩,⟨(R (R Z2487 u80 80) u108 108),Z6164,(R (R Z2487 u80 80) u108 108),(R (R Z2487 u80 80) u108 108)⟩⟩,⟨⟨(R Z268 u8 8),Z3614,Z7341,(R Z268 u8 8)⟩,⟨Z1175,Z4587,Z1175,Z1175⟩,⟨Z1845,(R (R Z5439 u56 56) u120 120),Z1845,Z1845⟩,⟨(R u113 Z2616 113),Z6380,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z496,Z3850,Z7538,Z496⟩,⟨Z1355,(R Z4942 u84 84),Z1355,Z1355⟩,⟨(R u109 Z2110 109),(R (R Z5634 u56 56) u120 120),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u124 Z2975 124),Z6524,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨(R Z718 u80 80),Z4134,Z7654,(R Z718 u80 80)⟩,⟨(R Z1460 u84 84),Z5122,(R Z1460 u84 84),(R Z1460 u84 84)⟩,⟨(R u45 Z2299 45),(R (R Z5843 u56 56) u120 120),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3182,Z6712,Z3182,Z3182⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3471,Z7203,(R u68 (R u65 Z63 65) 68)⟩,⟨Z1096,(R (R Z4354 u56 56) u120 120),Z7811,Z1096⟩,⟨(R Z1658 u80 80),(R Z5326 u84 84),(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u113 Z2513 113),Z6202,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z293,Z3671,Z7369,Z293⟩,⟨Z1202,(R (R Z4660 u56 56) u120 120),Z1202,Z1202⟩,⟨(R Z1920 u103 103),(R (R Z5477 u56 56) u120 120),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u113 Z2708 113),Z6412,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z513,Z3880,Z7565,Z513⟩,⟨Z1382,Z4992,Z1382,Z1382⟩,⟨Z2161,(R (R Z5676 u56 56) u120 120),Z2161,Z2161⟩,⟨Z3018,Z6564,Z3018,Z3018⟩⟩,⟨⟨(R u16 Z796 16),(R (R Z4176 u56 56) u120 120),Z7688,(R u16 Z796 16)⟩,⟨(R u93 Z1492 93),Z5172,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2326 109),Z6046,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3258,Z6955,Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3530,Z7240,(R u68 (R u65 Z115 65) 68)⟩,⟨Z1128,(R (R Z4455 u56 56) u120 120),Z1128,Z1128⟩,⟨Z1749,(R Z5357 u84 84),Z1749,Z1749⟩,⟨(R u49 Z2530 49),Z6252,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u72 (R u68 Z392 68) 72),Z3726,Z7497,(R u72 (R u68 Z392 68) 72)⟩,⟨(R u93 Z1286 93),(R (R Z4715 u56 56) u120 120),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1967,Z5533,Z1967,Z1967⟩,⟨Z2780,Z6452,Z2780,Z2780⟩⟩,⟨⟨(R Z560 u79 79),(R Z4056 u79 79),Z7593,(R Z560 u79 79)⟩,⟨Z1406,Z5036,Z1406,Z1406⟩,⟨(R u44 Z2197 44),Z5732,(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨Z3044,Z6610,Z3044,Z3044⟩⟩,⟨⟨Z904,(R Z4218 u79 79),Z7709,Z904⟩,⟨(R u29 Z1508 29),(R Z5211 u79 79),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2359 109),Z6084,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨(R u124 Z3297 124),Z6997,(R u124 Z3297 124),(R u124 Z3297 124)⟩⟩⟩,⟨⟨⟨(R u72 (R u68 Z185 68) 72),Z3570,Z7312,(R u72 (R u68 Z185 68) 72)⟩,⟨Z1149,Z4531,Z1149,Z1149⟩,⟨(R Z1812 u103 103),(R Z5381 u84 84),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u49 Z2577 49),Z6292,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z465,Z3794,Z7517,Z465⟩,⟨Z1328,Z4916,Z1328,Z1328⟩,⟨(R u39 Z1999 39),Z5592,(R u39 Z1999 39),(R u39 Z1999 39)⟩,⟨(R Z2839 u103 103),Z6488,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨(R u68 Z593 68),Z4099,Z7634,(R u68 Z593 68)⟩,⟨Z1427,(R Z5074 u84 84),Z1427,Z1427⟩,⟨Z2241,Z5769,Z2241,Z2241⟩,⟨(R u124 (R Z3103 u108 108) 124),Z6673,(R u124 (R Z3103 u108 108) 124),(R u124 (R Z3103 u108 108) 124)⟩⟩,⟨⟨Z960,(R Z4254 u84 84),Z7738,Z960⟩,⟨(R u29 Z1555 29),(R (R (R Z5254 u56 56) u79 79) u120 120),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 Z2398 45),Z6126,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3335,Z7087,Z3335,Z3335⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3375,Z7094,(R u1 Z8 1)⟩,⟨(R Z984 u84 84),(R Z4270 u84 84),Z7745,(R Z984 u84 84)⟩,⟨(R u29 Z1566 29),(R Z5262 u79 79),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u44 (R u16 Z2442 16) 44),Z6136,(R u44 (R u16 Z2442 16) 44),(R u44 (R u16 Z2442 16) 44)⟩⟩,⟨⟨(R u1 Z206 1),Z3581,Z7320,(R u1 Z206 1)⟩,⟨Z1155,(R (R Z4539 u56 56) u120 120),Z1155,Z1155⟩,⟨Z1818,(R Z5401 u84 84),Z1818,Z1818⟩,⟨(R u49 Z2589 49),Z6358,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z478,Z3808,Z7523,Z478⟩,⟨Z1333,(R Z4923 u79 79),Z1333,Z1333⟩,⟨(R u39 Z2031 39),Z5603,(R u39 Z2031 39),(R u39 Z2031 39)⟩,⟨(R u113 Z2934 113),Z6496,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z4106 u56 56) u120 120),Z7640,(R u45 (R u29 Z628 29) 45)⟩,⟨(R Z1439 u60 60),(R Z5083 u84 84),(R Z1439 u60 60),(R Z1439 u60 60)⟩,⟨(R u44 Z2249 44),(R (R Z5784 u56 56) u120 120),(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z6681,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3455,Z7137,(R u65 Z31 65)⟩,⟨(R u29 Z1050 29),Z4316,Z7784,(R u29 Z1050 29)⟩,⟨Z1628,(R (R (R Z5309 u56 56) u79 79) u120 120),Z1628,Z1628⟩,⟨(R u49 Z2495 49),Z6180,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨(R u72 Z277 72),Z3633,Z7347,(R u72 Z277 72)⟩,⟨Z1184,(R (R Z4607 u56 56) u120 120),Z1184,Z1184⟩,⟨(R u68 Z1854 68),Z5457,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R (R Z2650 u56 56) u60 60),Z6392,(R (R Z2650 u56 56) u60 60),(R (R Z2650 u56 56) u60 60)⟩⟩,⟨⟨Z501,Z3857,Z7544,Z501⟩,⟨Z1360,(R (R (R Z4948 u56 56) u84 84) u120 120),Z1360,Z1360⟩,⟨Z2136,(R (R Z5648 u56 56) u120 120),Z2136,Z2136⟩,⟨(R u124 Z2984 124),Z6536,(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩,⟨⟨(R u16 Z729 16),Z4150,Z7659,(R u16 Z729 16)⟩,⟨(R u29 Z1474 29),Z5141,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2315 109),(R (R Z5859 u56 56) u120 120),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3206,Z6900,Z3206,Z3206⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3493,Z7210,(R u65 Z68 65)⟩,⟨Z1108,Z4386,Z7846,Z1108⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R (R Z5336 u56 56) u84 84) u120 120),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2518 113),Z6216,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R Z321 u8 8),Z3679,Z7386,(R Z321 u8 8)⟩,⟨(R (R Z1224 u8 8) u56 56),Z4676,(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨Z1940,Z5494,Z1940,Z1940⟩,⟨Z2734,Z6426,Z2734,Z2734⟩⟩,⟨⟨Z533,Z3885,Z7575,Z533⟩,⟨Z1390,Z5005,Z1390,Z1390⟩,⟨(R Z2183 u108 108),(R (R Z5698 u56 56) u120 120),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u124 Z3026 124),Z6580,(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4195 u79 79),Z7694,(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1497 93),(R (R Z5189 u56 56) u120 120),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2332 45),Z6056,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3264,Z6973,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3538,Z7251,(R u65 Z126 65)⟩,⟨Z1136,Z4478,Z1136,Z1136⟩,⟨Z1759,(R Z5367 u84 84),Z1759,Z1759⟩,⟨(R u113 Z2551 113),Z6262,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u1 Z408 1),Z3733,Z7504,(R u1 Z408 1)⟩,⟨Z1304,Z4730,Z1304,Z1304⟩,⟨Z1974,Z5552,Z1974,Z1974⟩,⟨Z2785,Z6462,Z2785,Z2785⟩⟩,⟨⟨Z565,Z4070,Z7603,Z565⟩,⟨Z1411,(R (R Z5052 u56 56) u120 120),Z1411,Z1411⟩,⟨Z2209,(R (R Z5739 u56 56) u120 120),Z2209,Z2209⟩,⟨(R u124 Z3083 124),Z6624,(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨Z927,(R Z4228 u79 79),Z7721,Z927⟩,⟨(R u93 Z1529 93),(R Z5224 u79 79),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u109 Z2364 109),Z6100,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨(R u124 Z3309 124),Z7039,(R u124 Z3309 124),(R u124 Z3309 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3385,Z7113,(R u1 Z18 1)⟩,⟨Z990,(R Z4278 u84 84),Z7758,Z990⟩,⟨(R u93 Z1580 93),(R Z5271 u79 79),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2469,Z6148,Z2469,Z2469⟩⟩,⟨⟨(R u65 Z232 65),Z3589,Z7331,(R u65 Z232 65)⟩,⟨Z1164,Z4551,Z1164,Z1164⟩,⟨(R u44 Z1823 44),(R (R (R Z5414 u56 56) u84 84) u120 120),(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨(R u113 Z2603 113),Z6366,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z485,Z3817,Z7530,Z485⟩,⟨Z1344,(R Z4931 u79 79),Z1344,Z1344⟩,⟨Z2067,Z5610,Z2067,Z2067⟩,⟨Z2964,Z6504,Z2964,Z2964⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4119,Z7644,(R u109 (R u93 Z664 93) 109)⟩,⟨Z1445,Z5097,Z1445,Z1445⟩,⟨(R u44 Z2257 44),(R (R Z5798 u56 56) u120 120),(R u44 Z2257 44),(R u44 Z2257 44)⟩,⟨Z3158,Z6688,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3462,Z7159,(R u1 Z40 1)⟩,⟨(R u93 Z1076 93),Z4331,Z7790,(R u93 Z1076 93)⟩,⟨Z1647,(R Z5316 u84 84),Z1647,Z1647⟩,⟨(R u113 Z2506 113),Z6188,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u72 Z285 72),Z3641,Z7352,(R u72 Z285 72)⟩,⟨Z1195,Z4650,Z1195,Z1195⟩,⟨(R u68 Z1863 68),Z5464,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R (R Z2654 u56 56) u60 60),Z6400,(R (R Z2654 u56 56) u60 60),(R (R Z2654 u56 56) u60 60)⟩⟩,⟨⟨Z506,Z3873,Z7556,Z506⟩,⟨Z1369,(R (R Z4962 u56 56) u120 120),Z1369,Z1369⟩,⟨Z2145,Z5656,Z2145,Z2145⟩,⟨(R u124 Z2988 124),Z6548,(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨(R u16 Z781 16),Z4164,Z7675,(R u16 Z781 16)⟩,⟨(R u93 Z1485 93),Z5146,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2319 109),(R (R Z5871 u56 56) u120 120),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3211,Z6946,Z3211,Z3211⟩⟩⟩,⟨⟨⟨Z88,Z3500,Z7221,Z88⟩,⟨Z1117,Z4418,Z1117,Z1117⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5343 u84 84),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2523 49),Z6232,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u72 (R u68 Z380 68) 72),Z3686,Z7489,(R u72 (R u68 Z380 68) 72)⟩,⟨(R u72 Z1235 72),(R (R Z4693 u56 56) u120 120),(R u72 Z1235 72),(R u72 Z1235 72)⟩,⟨Z1947,Z5502,Z1947,Z1947⟩,⟨(R Z2757 u56 56),Z6434,(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z541,Z3902,Z7582,Z541⟩,⟨Z1394,Z5014,Z1394,Z1394⟩,⟨Z2187,Z5711,Z2187,Z2187⟩,⟨(R u124 Z3031 124),Z6588,(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4203 u79 79),Z7700,(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1501 29),(R (R Z5198 u79 79) u84 84),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2336 45),Z6066,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3280,Z6984,Z3280,Z3280⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3545,Z7266,(R u65 Z130 65)⟩,⟨Z1142,Z4510,Z1142,Z1142⟩,⟨Z1763,(R Z5372 u84 84),Z1763,Z1763⟩,⟨(R u113 Z2555 113),Z6274,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3741,Z7509,(R u65 Z440 65)⟩,⟨Z1315,Z4907,Z1315,Z1315⟩,⟨(R u39 Z1982 39),(R (R Z5568 u56 56) u120 120),(R u39 Z1982 39),(R u39 Z1982 39)⟩,⟨Z2828,Z6474,Z2828,Z2828⟩⟩,⟨⟨(R u16 Z571 16),Z4079,Z7622,(R u16 Z571 16)⟩,⟨Z1415,(R Z5059 u79 79),Z1415,Z1415⟩,⟨Z2233,(R (R Z5748 u56 56) u120 120),Z2233,Z2233⟩,⟨(R u124 Z3091 124),Z6656,(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩,⟨⟨(R Z933 u84 84),(R Z4234 u79 79),Z7726,(R Z933 u84 84)⟩,⟨(R u93 Z1533 93),(R Z5238 u79 79),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u45 Z2385 45),Z6114,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3319,Z7057,Z3319,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3420,Z7120,(R u65 Z23 65)⟩,⟨Z996,(R Z4292 u84 84),Z7770,Z996⟩,⟨(R u93 Z1592 93),(R Z5280 u79 79),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R (R Z2484 u80 80) u108 108),Z6154,(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩⟩,⟨⟨Z247,Z3595,Z7338,Z247⟩,⟨Z1171,(R (R Z4573 u56 56) u120 120),Z1171,Z1171⟩,⟨Z1830,Z5432,Z1830,Z1830⟩,⟨(R u113 Z2613 113),Z6371,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z491,Z3847,Z7535,Z491⟩,⟨Z1349,(R Z4938 u84 84),Z1349,Z1349⟩,⟨(R (R Z2077 u103 103) u120 120),Z5620,(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,⟨(R Z2970 u60 60),Z6516,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R u16 Z686 16),(R Z4128 u84 84),Z7649,(R u16 Z686 16)⟩,⟨(R u124 Z1452 124),Z5117,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R (R u44 Z2266 44) u60 60),(R (R Z5812 u56 56) u120 120),(R (R u44 Z2266 44) u60 60),(R (R u44 Z2266 44) u60 60)⟩,⟨Z3179,Z6700,Z3179,Z3179⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3467,Z7169,(R u1 Z44 1)⟩,⟨(R u93 Z1088 93),Z4343,Z7808,(R u93 Z1088 93)⟩,⟨(R Z1655 u80 80),(R Z5321 u84 84),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2510 113),Z6196,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u72 Z289 72),Z3647,Z7361,(R u72 Z289 72)⟩,⟨Z1199,(R (R Z4657 u56 56) u120 120),Z1199,Z1199⟩,⟨(R u109 Z1905 109),Z5472,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u49 Z2682 49),Z6406,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z510,Z3877,Z7560,Z510⟩,⟨Z1377,Z4979,Z1377,Z1377⟩,⟨(R u44 Z2151 44),Z5666,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨Z2992,Z6556,Z2992,Z2992⟩⟩,⟨⟨(R u16 Z789 16),Z4172,Z7684,(R u16 Z789 16)⟩,⟨(R u93 Z1489 93),Z5156,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2323 109),Z6034,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3237,Z6951,Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3521,Z7232,(R u1 Z102 1)⟩,⟨Z1121,Z4448,Z1121,Z1121⟩,⟨Z1734,(R Z5352 u84 84),Z1734,Z1734⟩,⟨(R u49 Z2527 49),Z6244,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u72 (R u68 Z386 68) 72),Z3710,Z7493,(R u72 (R u68 Z386 68) 72)⟩,⟨(R u29 Z1255 29),Z4702,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1962,Z5526,Z1962,Z1962⟩,⟨Z2777,Z6445,Z2777,Z2777⟩⟩,⟨⟨Z548,Z4052,Z7588,Z548⟩,⟨Z1401,Z5024,Z1401,Z1401⟩,⟨(R u44 Z2192 44),Z5719,(R u44 Z2192 44),(R u44 Z2192 44)⟩,⟨(R u124 Z3035 124),Z6600,(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨Z883,(R Z4212 u79 79),Z7706,Z883⟩,⟨(R u29 Z1505 29),(R (R (R (R Z5204 u56 56) u79 79) u84 84) u120 120),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2356 109),Z6078,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3293,Z6991,Z3293,Z3293⟩⟩⟩,⟨⟨⟨(R u72 (R u68 Z178 68) 72),Z3566,Z7308,(R u72 (R u68 Z178 68) 72)⟩,⟨Z1146,Z4526,Z1146,Z1146⟩,⟨(R u39 Z1783 39),(R Z5377 u84 84),(R u39 Z1783 39),(R u39 Z1783 39)⟩,⟨Z2574,Z6286,Z2574,Z2574⟩⟩,⟨⟨Z455,Z3767,Z7513,Z455⟩,⟨Z1322,Z4911,Z1322,Z1322⟩,⟨(R u39 Z1993 39),(R (R Z5582 u56 56) u120 120),(R u39 Z1993 39),(R u39 Z1993 39)⟩,⟨(R (R Z2836 u103 103) u120 120),Z6482,(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨(R u44 (R u16 Z578 16) 44),Z4094,Z7629,(R u44 (R u16 Z578 16) 44)⟩,⟨Z1421,(R Z5068 u79 79),Z1421,Z1421⟩,⟨(R Z2238 u108 108),Z5756,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u124 Z3100 124),Z6664,(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩,⟨⟨Z944,(R (R (R Z4240 u56 56) u79 79) u120 120),Z7735,Z944⟩,⟨Z1552,(R Z5247 u79 79),Z1552,Z1552⟩,⟨(R u45 Z2395 45),Z6120,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3325,Z7084,Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3430,Z7127,(R u65 Z27 65)⟩,⟨Z1004,(R (R (R Z4298 u56 56) u84 84) u120 120),Z7774,Z1004⟩,⟨(R u16 Z1623 16),(R (R (R Z5294 u56 56) u79 79) u120 120),(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R u49 Z2490 49),Z6168,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R Z269 u8 8),Z3615,Z7342,(R Z269 u8 8)⟩,⟨Z1178,Z4596,Z1178,Z1178⟩,⟨Z1847,Z5441,Z1847,Z1847⟩,⟨(R u113 Z2617 113),Z6382,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z497,Z3852,Z7540,Z497⟩,⟨Z1356,(R Z4943 u84 84),Z1356,Z1356⟩,⟨(R u109 Z2116 109),(R (R Z5639 u56 56) u120 120),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u124 Z2976 124),Z6528,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨(R Z719 u80 80),Z4138,Z7655,(R Z719 u80 80)⟩,⟨(R u29 Z1470 29),(R (R Z5123 u56 56) u120 120),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2310 45),(R (R Z5848 u56 56) u120 120),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3183,Z6887,Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3472,Z7204,(R u68 (R u65 Z64 65) 68)⟩,⟨Z1101,(R (R Z4355 u56 56) u120 120),Z7835,Z1101⟩,⟨Z1659,(R Z5328 u84 84),Z1659,Z1659⟩,⟨(R u113 Z2514 113),Z6204,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z298,Z3672,Z7371,Z298⟩,⟨Z1203,Z4668,Z1203,Z1203⟩,⟨Z1924,Z5480,Z1924,Z1924⟩,⟨(R u113 Z2714 113),Z6414,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z518,Z3881,Z7567,Z518⟩,⟨Z1383,Z4993,Z1383,Z1383⟩,⟨Z2170,(R (R Z5689 u56 56) u120 120),Z2170,Z2170⟩,⟨(R Z3020 u60 60),Z6568,(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨(R u16 (R Z798 u8 8) 16),Z4186,Z7689,(R u16 (R Z798 u8 8) 16)⟩,⟨(R u93 Z1493 93),(R (R Z5174 u56 56) u120 120),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2328 109),Z6048,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3259,Z6963,Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3531,Z7242,(R u68 (R u65 Z116 65) 68)⟩,⟨Z1131,Z4462,Z1131,Z1131⟩,⟨Z1753,(R (R (R Z5359 u56 56) u84 84) u120 120),Z1753,Z1753⟩,⟨(R u49 Z2531 49),Z6254,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u72 Z395 72),Z3727,Z7500,(R u72 Z395 72)⟩,⟨(R u93 Z1287 93),(R (R Z4716 u56 56) u120 120),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z1969,Z5535,Z1969,Z1969⟩,⟨(R Z2781 u120 120),Z6454,(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨(R Z561 u79 79),(R Z4058 u84 84),Z7597,(R Z561 u79 79)⟩,⟨Z1407,Z5037,Z1407,Z1407⟩,⟨(R u44 Z2198 44),Z5733,(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨Z3051,Z6612,Z3051,Z3051⟩⟩,⟨⟨Z905,(R Z4219 u79 79),Z7710,Z905⟩,⟨(R u29 Z1509 29),(R Z5216 u79 79),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2360 109),Z6086,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3300,Z7003,Z3300,Z3300⟩⟩⟩,⟨⟨⟨(R (R u68 Z191 68) u84 84),Z3572,Z7314,(R (R u68 Z191 68) u84 84)⟩,⟨Z1151,Z4532,Z1151,Z1151⟩,⟨(R Z1813 u103 103),(R Z5383 u84 84),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u49 Z2578 49),Z6350,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z471,Z3795,Z7518,Z471⟩,⟨Z1329,(R (R Z4917 u56 56) u120 120),Z1329,Z1329⟩,⟨(R u39 Z2001 39),(R (R Z5594 u56 56) u120 120),(R u39 Z2001 39),(R u39 Z2001 39)⟩,⟨(R u49 Z2895 49),Z6489,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z594,Z4100,Z7635,Z594⟩,⟨Z1430,(R Z5077 u84 84),Z1430,Z1430⟩,⟨(R u44 Z2243 44),(R (R Z5770 u56 56) u120 120),(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨(R u124 (R Z3104 u108 108) 124),Z6674,(R u124 (R Z3104 u108 108) 124),(R u124 (R Z3104 u108 108) 124)⟩⟩,⟨⟨Z962,(R Z4256 u84 84),Z7740,Z962⟩,⟨(R u29 Z1556 29),(R Z5257 u79 79),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 Z2409 109),Z6128,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3337,Z7089,Z3337,Z3337⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40542 ok40542)
