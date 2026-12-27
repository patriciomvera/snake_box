import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1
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
private def s30989 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3350935) (lf 57349) (lf 57349)) (node (lf 1302683) (lf 6715389554328785485864) (lf 1302683) (lf 1302683)) (node (lf 1466539) (lf 16846225512) (lf 1466539) (lf 1466539)) (node (lf 6510338135) (lf 101166076067876) (lf 6510338135) (lf 6510338135))) (node (node (lf 79791760605869320014209028) (lf 5829855753602429288464) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 2751782921) (lf 7896026214343152943150) (lf 2751782921) (lf 2751782921)) (node (lf 1630279) (lf 1130534361507938372) (lf 1630279) (lf 1630279)) (node (lf 15638257863) (lf 1153052357497307172) (lf 15638257863) (lf 15638257863))) (node (node (lf 87420906365067) (lf 9298059812248247402512) (lf 87420906365067) (lf 87420906365067)) (node (lf 1071961176664260774) (lf 85221278965768) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 14832738445) (lf 7305577260705321746440) (lf 14832738445) (lf 14832738445)) (node (lf 8389566517) (lf 1153055660595642472) (lf 8389566517) (lf 8389566517))) (node (node (lf 30238650343447) (lf 7895981168451274506268) (lf 30238650343447) (lf 30238650343447)) (node (lf 135802102669491) (lf 828747553117241358) (lf 135802102669491) (lf 135802102669491)) (node (lf 8191327264458147414166) (lf 107761535320076) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3416479))) (node (node (node (lf 4630585349) (lf 3457353) (lf 4630585349) (lf 4630585349)) (node (lf 10551960982613777399822) (lf 7896026211044618059816) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 8389107757) (lf 972867689868099620) (lf 8389107757) (lf 8389107757)) (node (lf 15101321433) (lf 118759604551736) (lf 15101321433) (lf 15101321433))) (node (node (lf 7379382255801213173892) (lf 85771570872336) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 92919941079177) (lf 7527136372163099492404) (lf 92919941079177) (lf 92919941079177)) (node (lf 40136939708425) (lf 1107994370387132486) (lf 40136939708425) (lf 40136939708425)) (node (lf 128108541542568) (lf 1153051258119880742) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 1187857) (lf 7379454317788934766616) (lf 1187857) (lf 1187857)) (node (lf 1369129474180087848) (lf 882790748243132424) (lf 1369129474180087848) (lf 1369129474180087848)) (node (lf 1071978770662473870) (lf 129751499767816) (lf 1071978770662473870) (lf 1071978770662473870)) (lf 135805928259798)) (node (node (lf 118207768879239) (lf 7896071240443822080028) (lf 118207768879239) (lf 118207768879239)) (node (lf 1515577) (lf 698140415546802196) (lf 1515577) (lf 1515577)) (node (lf 12691792317210438467608) (lf 108861181181966) (lf 12691792317210438467608) (lf 12691792317210438467608)) (lf 3293455))) (node (node (node (lf 13221798021) (lf 3309923) (lf 13221798021) (lf 13221798021)) (node (lf 99517145063557) (lf 95669054717996) (lf 99517145063557) (lf 99517145063557)) (node (lf 4228309039) (lf 1130522264866586662) (lf 4228309039) (lf 4228309039)) (node (lf 1876069) (lf 135253218738246) (lf 1876069) (lf 1876069))) (node (node (lf 42334217707533) (lf 9297915697060171284496) (lf 42334217707533) (lf 42334217707533)) (node (lf 11745468587) (lf 112162400469046) (lf 11745468587) (lf 11745468587)) (node (lf 128107668906183) (lf 1130537662458789992) (lf 128107668906183) (lf 128107668906183)) (node (lf 13429720636300764741676) (lf 9002902928456405270596) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 14161191059) (lf 105563317338136) (lf 14161191059) (lf 14161191059)) (node (lf 31339638464533) (lf 140754333794312) (lf 31339638464533) (lf 31339638464533)) (node (lf 14564352197) (lf 1153022668803866632) (lf 14564352197) (lf 14564352197)) (lf 1693418338862694456)) (node (node (lf 31337759301653) (lf 6715371534432717832222) (lf 31337759301653) (lf 31337759301653)) (node (lf 4362543129) (lf 1130538756333289492) (lf 4362543129) (lf 4362543129)) (node (lf 1827037) (lf 1153030365788028942) (lf 1827037) (lf 1827037)) (lf 3359007))) (node (node (node (lf 13355786375) (lf 3277173) (lf 13355786375) (lf 13355786375)) (node (lf 100617059377319) (lf 109962706092076) (lf 100617059377319) (lf 100617059377319)) (node (lf 1153027620231151800) (lf 1130533261190987832) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 15906676901) (lf 17181868148) (lf 15906676901) (lf 15906676901))) (node (node (lf 95118293049477) (lf 95667175669776) (lf 95118293049477) (lf 95118293049477)) (node (lf 130303739076749) (lf 123158187999296) (lf 130303739076749) (lf 130303739076749)) (node (lf 15772262603) (lf 8707493781512778776584) (lf 15772262603) (lf 15772262603)) (node (lf 1648378493627318318) (lf 9076843028238220197958) (lf 1648378493627318318) (lf 1648378493627318318))) (node (node (lf 10268876947) (lf 7526983236581629083676) (lf 10268876947) (lf 10268876947)) (node (lf 6936804533563976614036) (lf 1044920335097200652) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1098999269451923604) (lf 9002983960264349253640) (lf 1098999269451923604) (lf 1098999269451923604)) (lf 141304224555201)) (node (node (lf 119307280507017) (lf 7379562407478526738462) (lf 119307280507017) (lf 119307280507017)) (node (lf 864792845495894168) (lf 1130537656955863062) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 8389402717) (lf 108861718052886) (lf 8389402717) (lf 8389402717)) (lf 3162411)))) (node (node (node (node (lf 1161938600137375748) (lf 3522881) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 10478164980977407000588) (lf 7895981175048344272936) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 2056363) (lf 16375832692) (lf 2056363) (lf 2056363)) (node (lf 1843423) (lf 135250937036836) (lf 1843423) (lf 1843423))) (node (node (lf 92919001325703) (lf 6641512492847125954576) (lf 92919001325703) (lf 92919001325703)) (node (lf 57727112241161) (lf 105564793733166) (lf 57727112241161) (lf 57727112241161)) (node (lf 12027736550504451858438) (lf 1130538759554515012) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 16040911015) (lf 1153022670817132582) (lf 16040911015) (lf 16040911015))) (node (node (lf 96216999387271) (lf 112159850332176) (lf 96216999387271) (lf 96216999387271)) (node (lf 8781505959233624260750) (lf 1130481580922486792) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1663175) (lf 82472499068936) (lf 1663175) (lf 1663175)) (node (lf 139104664576181) (lf 1153055660998295662) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 47830836371475) (lf 6641611578635998052380) (lf 47830836371475) (lf 47830836371475)) (node (lf 101717107859607) (lf 891797947900542990) (lf 101717107859607) (lf 101717107859607)) (node (lf 9076798001593970114710) (lf 135249326424076) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3178761))) (node (node (node (lf 2483200005) (lf 3490135) (lf 2483200005) (lf 2483200005)) (node (lf 999903581552459918) (lf 9298023796645367906344) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 12953559197) (lf 1071946881670430756) (lf 12953559197) (lf 12953559197)) (node (lf 17248821465) (lf 17181376568) (lf 17248821465) (lf 17248821465))) (node (node (lf 7379454317793767399556) (lf 7084261372214724771856) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 128104447402121) (lf 109963242962996) (lf 128104447402121) (lf 128104447402121)) (node (lf 57730333745221) (lf 1130531064315183192) (lf 57730333745221) (lf 57730333745221)) (node (lf 128108407095464) (lf 8560262128882793775160) (lf 128108407095464) (lf 128108407095464))) (node (node (lf 1140957193) (lf 94568200896536) (lf 1140957193) (lf 1140957193)) (node (lf 3691421747) (lf 972862740790706184) (lf 3691421747) (lf 3691421747)) (node (lf 1843401) (lf 17180983304) (lf 1843401) (lf 1843401)) (lf 135805122822326)) (node (node (lf 100615985488007) (lf 109961632350236) (lf 100615985488007) (lf 100615985488007)) (node (lf 35737953558553) (lf 1130494775867523092) (lf 35737953558553) (lf 35737953558553)) (node (lf 123709622509721) (lf 130851414065166) (lf 123709622509721) (lf 123709622509721)) (lf 3162391))) (node (node (node (lf 1543577607) (lf 3309929) (lf 1543577607) (lf 1543577607)) (node (lf 125905692565637) (lf 98967589650476) (lf 125905692565637) (lf 125905692565637)) (node (lf 12953575599) (lf 1130534359494672422) (lf 12953575599) (lf 12953575599)) (node (lf 7047258149) (lf 134154915053656) (lf 7047258149) (lf 7047258149))) (node (node (lf 80999653353768227677749252) (lf 7084324422609508073488) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 15772016811) (lf 138550679928886) (lf 15772016811) (lf 15772016811)) (node (lf 15638012101) (lf 140754334580840) (lf 15638012101) (lf 15638012101)) (node (lf 139104127590605) (lf 1153040265016705092) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 1220629) (lf 109961363914776) (lf 1220629) (lf 1220629)) (node (lf 93091568025198314593337364) (lf 10403020812) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 16443400341) (lf 9002893888271801679880) (lf 16443400341) (lf 16443400341)) (lf 2072827)) (node (node (lf 48932092846103) (lf 92369580261406) (lf 48932092846103) (lf 48932092846103)) (node (lf 101717107974297) (lf 1130494776001740822) (lf 101717107974297) (lf 101717107974297)) (node (lf 1810587) (lf 1153052356020912142) (lf 1810587) (lf 1810587)) (lf 3178789))) (node (node (node (lf 11208417415) (lf 3539321) (lf 11208417415) (lf 11208417415)) (node (lf 100617059360903) (lf 112161729380396) (lf 100617059360903) (lf 100617059360903)) (node (lf 1613893) (lf 1130537659237564472) (lf 1613893) (lf 1613893)) (node (lf 1892455) (lf 8560036937906308562980) (lf 1892455) (lf 1892455))) (node (node (lf 6346382602072256233604) (lf 98965710602256) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1062952877763674252) (lf 112163608428616) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 1679437) (lf 6051171642093026263048) (lf 1679437) (lf 1679437)) (node (lf 1990771) (lf 1153055658313941062) (lf 1990771) (lf 1990771))) (node (node (lf 86321931657349) (lf 6346436651858344083484) (lf 86321931657349) (lf 86321931657349)) (node (lf 9002857884217955877012) (lf 1130534357749841932) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 48934106488855) (lf 9076842994153359736840) (lf 48934106488855) (lf 48934106488855)) (lf 141304157438144)) (node (node (lf 119309428007061) (lf 9298023791147809767454) (lf 119309428007061) (lf 119309428007061)) (node (lf 516147) (lf 11141341222) (lf 516147) (lf 516147)) (node (lf 8389369885) (lf 135249997512726) (lf 8389369885) (lf 8389369885)) (lf 3309873)))) (node (node (node (node (lf 1138823) (lf 3227973) (lf 1138823) (lf 1138823)) (node (lf 990878240020267148) (lf 7084333443002902364200) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 4362575925) (lf 2097307) (lf 4362575925) (lf 4362575925)) (node (lf 1826975) (lf 108862791794726) (lf 1826975) (lf 1826975))) (node (node (lf 92918464454789) (lf 9297843639466133225488) (lf 92918464454789) (lf 92918464454789)) (node (lf 31338833158153) (lf 9298077843139431333934) (lf 31338833158153) (lf 31338833158153)) (node (lf 118210990497927) (lf 1130522267014070342) (lf 118210990497927) (lf 118210990497927)) (node (lf 9076870068535266164902) (lf 7969885243834116915238) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 96217938911371) (lf 1179664) (lf 96217938911371) (lf 96217938911371)) (node (lf 4362461225) (lf 10402988040) (lf 4362461225) (lf 4362461225)) (node (lf 1958087) (lf 8781325793804024987656) (lf 1958087) (lf 1958087)) (lf 16980549813)) (node (node (lf 84023517546404981246148614) (lf 95667980976156) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 135801968418983) (lf 1044920335231418382) (lf 135801968418983) (lf 135801968418983)) (node (lf 53332287348761) (lf 1153040261258608652) (lf 53332287348761) (lf 53332287348761)) (lf 3326217))) (node (node (node (lf 10000343173) (lf 3375457) (lf 10000343173) (lf 10000343173)) (node (lf 10773132750418941878276) (lf 112161460944936) (lf 10773132750418941878276) (lf 10773132750418941878276)) (node (lf 16980091061) (lf 140748495478820) (lf 16980091061) (lf 16980091061)) (node (lf 1594336947366314084) (lf 129755526299716) (lf 1594336947366314084) (lf 1594336947366314084))) (node (node (lf 13624254603) (lf 86871082516496) (lf 13624254603) (lf 13624254603)) (node (lf 128105521160329) (lf 117659824472116) (lf 128105521160329) (lf 128105521160329)) (node (lf 12101532535098123517960) (lf 1130537661385048152) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 15906726091) (lf 9003056044246666379320) (lf 15906726091) (lf 15906726091))) (node (node (lf 9731956873) (lf 95667712540696) (lf 9731956873) (lf 9731956873)) (node (lf 12148170899) (lf 1130533257969762312) (lf 12148170899) (lf 12148170899)) (node (lf 13758963857) (lf 8781388844198808289288) (lf 13758963857) (lf 13758963857)) (lf 7986913337)) (node (node (lf 6715326495144419672198) (lf 117658213859356) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 3825655833) (lf 891797948303196180) (lf 3825655833) (lf 3825655833)) (node (lf 1008925627905540248) (lf 7305649321597894688782) (lf 1008925627905540248) (lf 1008925627905540248)) (lf 3424537))) (node (node (node (lf 2617368583) (lf 3244397) (lf 2617368583) (lf 2617368583)) (node (lf 1026919682362613892) (lf 100067101294636) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 12819226783) (lf 140754334040102) (lf 12819226783) (lf 12819226783)) (node (lf 7852564517) (lf 134155988795496) (lf 7852564517) (lf 7852564517))) (node (node (lf 112709673787531) (lf 94567664025616) (lf 112709673787531) (lf 112709673787531)) (node (lf 3020201997) (lf 109964048269376) (lf 3020201997) (lf 3020201997)) (node (lf 128106595131529) (lf 1130537662861443182) (lf 128106595131529) (lf 128106595131529)) (node (lf 1135037413930598604) (lf 1153055658179723332) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 29139004465157) (lf 117657945423896) (lf 29139004465157) (lf 29139004465157)) (node (lf 134702322573461) (lf 1130494775330652172) (lf 134702322573461) (lf 134702322573461)) (node (lf 16443449493) (lf 8707754990291166740488) (lf 16443449493) (lf 16443449493)) (lf 14020088513050675216444)) (node (node (lf 48932092846089) (lf 94568603549726) (lf 48932092846089) (lf 48932092846089)) (node (lf 106115288703145) (lf 891797948437413910) (lf 106115288703145) (lf 106115288703145)) (node (lf 1826971) (lf 118757188632596) (lf 1826971) (lf 1826971)) (lf 3309861))) (node (node (node (lf 1122313) (lf 3391869) (lf 1122313) (lf 1122313)) (node (lf 1035927981128999046) (lf 123156845821996) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 1459221259950268420) (lf 891820488761327684) (lf 1459221259950268420) (lf 1459221259950268420)) (node (lf 7986864231) (lf 1153029267752779812) (lf 7986864231) (lf 7986864231))) (node (node (lf 7527046286980775231620) (lf 9297978747454954586128) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 3154468879) (lf 117661435084876) (lf 3154468879) (lf 3154468879)) (node (lf 12249052438445024641036) (lf 8707502788712033533960) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 16443662515) (lf 9076843038133824847960) (lf 16443662515) (lf 16443662515))) (node (node (lf 10268876933) (lf 7379454319987958022172) (lf 10268876933) (lf 10268876933)) (node (lf 31339772698647) (lf 698139315632504846) (lf 31339772698647) (lf 31339772698647)) (node (lf 119311441748167) (lf 9003083039456151584776) (lf 119311441748167) (lf 119311441748167)) (lf 3187075)) (node (node (lf 972878684850667668) (lf 112160789856286) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 1548467) (lf 13154607172) (lf 1548467) (lf 1548467)) (node (lf 15101304989) (lf 8560181045397803286550) (lf 15101304989) (lf 15101304989)) (lf 3506485)))) (node (node (node (node (lf 1089541) (lf 3211591) (lf 1089541) (lf 1089541)) (node (lf 1302559) (lf 7084360464600666636328) (lf 1302559) (lf 1302559)) (node (lf 4094074925) (lf 882795697320525860) (lf 4094074925) (lf 4094074925)) (node (lf 1585320401457348696) (lf 135251071254566) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 92919001391241) (lf 6346382602065745772560) (lf 92919001391241) (lf 92919001391241)) (node (lf 7046897705) (lf 1425454) (lf 7046897705) (lf 7046897705)) (node (lf 1035945575462789254) (lf 1071965573368102982) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 13282128667113555558440) (lf 9076770953051996094502) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 10671480967) (lf 85772107743256) (lf 10671480967) (lf 10671480967)) (node (lf 3020234769) (lf 747682759421771784) (lf 3020234769) (lf 3020234769)) (node (lf 13624729743) (lf 107761266884616) (lf 13624729743) (lf 13624729743)) (lf 7986798679)) (node (node (lf 87421443301511) (lf 9297978754052024352796) (lf 87421443301511) (lf 87421443301511)) (node (lf 9076653869361651925158) (lf 1098963530759962638) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6510288969) (lf 1153003977508569102) (lf 6510288969) (lf 6510288969)) (lf 3293453))) (node (node (node (lf 11074117765) (lf 3490145) (lf 11074117765) (lf 11074117765)) (node (lf 10773348927599370608644) (lf 138549740404776) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 1564735) (lf 1130511269750145062) (lf 1564735) (lf 1564735)) (node (lf 1925351) (lf 17181474884) (lf 1925351) (lf 1925351))) (node (node (lf 1155085) (lf 7379454313390888255504) (lf 1155085) (lf 1155085)) (node (lf 1044936279962468488) (lf 105565330604086) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 110514274869385) (lf 1130533264412213352) (lf 110514274869385) (lf 110514274869385)) (node (lf 68726792478797) (lf 9076897063737167347768) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 1543675923) (lf 98966247473176) (lf 1543675923) (lf 1543675923)) (node (lf 16308920467) (lf 1130537656016338952) (lf 16308920467) (lf 16308920467)) (node (lf 1990867) (lf 7305658325498614562824) (lf 1990867) (lf 1990867)) (lf 7852597337)) (node (node (lf 7896026205551489900678) (lf 1277980) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 31339638497305) (lf 1130531059751780372) (lf 31339638497305) (lf 31339638497305)) (node (lf 1007711) (lf 1153022669206519822) (lf 1007711) (lf 1007711)) (lf 3440925))) (node (node (node (lf 4765048839) (lf 3285391) (lf 4765048839) (lf 4765048839)) (node (lf 10847144912193109426215) (lf 9298023798844391161900) (lf 10847144912193109426215) (lf 10847144912193109426215)) (node (lf 141300197744825) (lf 1130512370469748792) (lf 141300197744825) (lf 141300197744825)) (node (lf 15638241477) (lf 17181802604) (lf 15638241477) (lf 15638241477))) (node (node (lf 95117487743109) (lf 7084333429808762830864) (lf 95117487743109) (lf 95117487743109)) (node (lf 95119232770189) (lf 112163071557696) (lf 95119232770189) (lf 95119232770189)) (node (lf 128107668906121) (lf 1130538762775740532) (lf 128107668906121) (lf 128107668906121)) (node (lf 9298226494919463764140) (lf 9002983994349209714758) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 10182836931262867980292) (lf 138548666662936) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 134702591025317) (lf 891797947766325260) (lf 134702591025317) (lf 134702591025317)) (node (lf 1098999269854691524) (lf 1153030365385375752) (lf 1098999269854691524) (lf 1098999269854691524)) (lf 141304224653501)) (node (node (lf 10330573028832560971784) (lf 98966650126366) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 7084382990303170461848) (lf 1044920335768289302) (lf 7084382990303170461848) (lf 7084382990303170461848)) (node (lf 2056395) (lf 17181081620) (lf 2056395) (lf 2056395)) (lf 3227943))) (node (node (node (lf 79791760533807327459983364) (lf 3506557) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 31338833174565) (lf 7527082325669036064814) (lf 31338833174565) (lf 31338833174565)) (node (lf 15369609413) (lf 1044942876092203076) (lf 15369609413) (lf 15369609413)) (node (lf 7986798631) (lf 8560262117887677497380) (lf 7986798631) (lf 7986798631))) (node (node (lf 25840603750411) (lf 105562780467216) (lf 25840603750411) (lf 25840603750411)) (node (lf 7449468943) (lf 1753174) (lf 7449468943) (lf 7449468943)) (node (lf 13758980237) (lf 1152999579059339272) (lf 13758980237) (lf 13758980237)) (node (lf 9224480056519836713138) (lf 9076897081329353392216) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 12147990677) (lf 6641602571436743295004) (lf 12147990677) (lf 12147990677)) (node (lf 93694038668630720082395158) (lf 16845488142) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 135804250415255) (lf 78074720927756) (lf 135804250415255) (lf 135804250415255)) (lf 3260675)) (node (node (lf 1269787) (lf 1294366) (lf 1269787) (lf 1269787)) (node (lf 1564851) (lf 14496784472) (lf 1564851) (lf 1564851)) (node (lf 16980353229) (lf 1153040261929697302) (lf 16980353229) (lf 16980353229)) (lf 3359035))))) (node (node (node (node (node (lf 90117) (lf 3375425) (lf 90117) (lf 90117)) (node (lf 1269907) (lf 7084324435803647606824) (lf 1269907) (lf 1269907)) (node (lf 1466523) (lf 15838961772) (lf 1466523) (lf 1466523)) (node (lf 6510338079) (lf 107763145932836) (lf 6510338079) (lf 6510338079))) (node (node (lf 84122371432583) (lf 6198790635077291409424) (lf 84122371432583) (lf 84122371432583)) (node (lf 7046766631) (lf 100067235512366) (lf 7046766631) (lf 7046766631)) (node (lf 1468229559387750471) (lf 1098986071620747332) (lf 1468229559387750471) (lf 1468229559387750471)) (node (lf 15638257831) (lf 7969822193439333613606) (lf 15638257831) (lf 15638257831))) (node (node (lf 96216999387275) (lf 109960827043856) (lf 96216999387275) (lf 96216999387275)) (node (lf 1071952929991475342) (lf 698134917183275016) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 15906480269) (lf 8707529810309797806088) (lf 15906480269) (lf 15906480269)) (node (lf 7852564533) (lf 1153056760107286632) (lf 7852564533) (lf 7852564533))) (node (node (lf 47830836387863) (lf 94568469331996) (lf 47830836387863) (lf 47830836387863)) (node (lf 105015777091751) (lf 1130504671069667342) (lf 105015777091751) (lf 105015777091751)) (node (lf 9076798002144061571222) (lf 108861046964236) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3449251))) (node (node (node (lf 1409392645) (lf 3391821) (lf 1409392645) (lf 1409392645)) (node (lf 855771350710796430) (lf 100066832859176) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 8389107741) (lf 1044925283906158628) (lf 8389107741) (lf 8389107741)) (node (lf 17248821471) (lf 127555697705016) (lf 17248821471) (lf 17248821471))) (node (node (lf 7379454313395251101828) (lf 6198817656675055681552) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 128104447402149) (lf 9298023803242437673012) (lf 128104447402149) (lf 128104447402149)) (node (lf 57730333745223) (lf 1130538759688732742) (lf 57730333745223) (lf 57730333745223)) (node (lf 1049465172316979368) (lf 1153055656166457382) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 9346855575561) (lf 92369177608216) (lf 9346855575561) (lf 9346855575561)) (node (lf 1369119578441187344) (lf 1130511267736879112) (lf 1369119578441187344) (lf 1369119578441187344)) (node (lf 1679561) (lf 130851011411976) (lf 1679561) (lf 1679561)) (lf 135805928259766)) (node (node (lf 118209782161559) (lf 105563585773596) (lf 118209782161559) (lf 118209782161559)) (node (lf 35737953558581) (lf 1130485979774369812) (lf 35737953558581) (lf 35737953558581)) (node (lf 15101272279) (lf 118756785979406) (lf 15101272279) (lf 15101272279)) (lf 3457297))) (node (node (node (lf 7231862348606289805445) (lf 3342691) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 125906229469349) (lf 95669054717996) (lf 125906229469349) (lf 125906229469349)) (node (lf 4228309023) (lf 1044926383417786406) (lf 4228309023) (lf 4228309023)) (node (lf 7315726437) (lf 17181491270) (lf 7315726437) (lf 7315726437))) (node (node (lf 24740957888517) (lf 92368640737296) (lf 24740957888517) (lf 24740957888517)) (node (lf 11611234443) (lf 117659958689846) (lf 11611234443) (lf 11611234443)) (node (lf 119310502125705) (lf 1108013062084804712) (lf 119310502125705) (lf 119310502125705)) (node (lf 139104127639757) (lf 1153030369411907652) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 12013723795) (lf 7527172385566955733016) (lf 12013723795) (lf 12013723795)) (node (lf 64325255864357) (lf 698136016963354636) (lf 64325255864357) (lf 64325255864357)) (node (lf 14564352149) (lf 7305793433487435923464) (lf 14564352149) (lf 14564352149)) (lf 1693418338057388088)) (node (node (lf 48929945346069) (lf 7084306415907579953182) (lf 48929945346069) (lf 48929945346069)) (node (lf 3825541145) (lf 140754333892628) (lf 3825541145) (lf 3825541145)) (node (lf 1810643) (lf 8781623034677966864398) (lf 1810643) (lf 1810643)) (lf 3408159))) (node (node (node (lf 10134610055) (lf 3252619) (lf 10134610055) (lf 10134610055)) (node (lf 96218610196615) (lf 7896125292435443646508) (lf 96218610196615) (lf 96218610196615)) (node (lf 140750441922748) (lf 1071957876786708536) (lf 140750441922748) (lf 140750441922748)) (node (lf 16443547845) (lf 17181884534) (lf 16443547845) (lf 16443547845))) (node (node (lf 112710479093893) (lf 9297942718657935556624) (lf 112710479093893) (lf 112710479093893)) (node (lf 846771849111306380) (lf 138551351017536) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 13758980235) (lf 5460875831733246869512) (lf 13758980235) (lf 13758980235)) (node (lf 16040943791) (lf 1153049061244076102) (lf 16040943791) (lf 16040943791))) (node (node (lf 99516339626131) (lf 86871887822876) (lf 99516339626131) (lf 99516339626131)) (node (lf 9002857885867424759972) (lf 1130531059214909452) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1098999269854576788) (lf 9076770936559321677832) (lf 1098999269854576788) (lf 1098999269854576788)) (lf 17249042656)) (node (node (lf 119309428007063) (lf 7527136360068471586846) (lf 119309428007063) (lf 119309428007063)) (node (lf 864792845361676440) (lf 1130538756467507222) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 6510321693) (lf 118757322850326) (lf 6510321693) (lf 6510321693)) (lf 3178801)))) (node (node (node (node (lf 1106053) (lf 3547567) (lf 1106053) (lf 1106053)) (node (lf 10478164998020038606868) (lf 94569274638376) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 2056347) (lf 16846323828) (lf 2056347) (lf 2056347)) (node (lf 15101321375) (lf 17181212708) (lf 15101321375) (lf 15101321375))) (node (node (lf 110511187370119) (lf 7084234350616960499728) (lf 110511187370119) (lf 110511187370119)) (node (lf 3825541157) (lf 109962840309806) (lf 3825541157) (lf 3825541157)) (node (lf 1468229559387742214) (lf 140750642962500) (lf 1468229559387742214) (lf 1468229559387742214)) (node (lf 16577781959) (lf 7305793449980110340134) (lf 16577781959) (lf 16577781959))) (node (node (lf 96217938927759) (lf 117657408552976) (lf 96217938927759) (lf 96217938927759)) (node (lf 3154485289) (lf 698139315229851656) (lf 3154485289) (lf 3154485289)) (node (lf 1958091) (lf 6124994647185017716744) (lf 1958091) (lf 1958091)) (node (lf 16443662517) (lf 1153056760509939822) (lf 16443662517) (lf 16443662517))) (node (node (lf 47832446984211) (lf 7527055294175667142684) (lf 47832446984211) (lf 47832446984211)) (node (lf 135802102669479) (lf 1130512367651176462) (lf 135802102669479) (lf 135802102669479)) (node (lf 1777753) (lf 17181016076) (lf 1777753) (lf 1777753)) (lf 3211529))) (node (node (node (lf 4630683653) (lf 3211609) (lf 4630683653) (lf 4630683653)) (node (lf 8191210140077751713934) (lf 7896107275837910876200) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 16980123837) (lf 1130534359360454692) (lf 16980123837) (lf 16980123837)) (node (lf 1153045214564942040) (lf 108864805060676) (lf 1153045214564942040) (lf 1153045214564942040))) (node (node (lf 1138699) (lf 7379409277394614468624) (lf 1138699) (lf 1138699)) (node (lf 101716168319113) (lf 112162266251316) (lf 101716168319113) (lf 101716168319113)) (node (lf 48933166948361) (lf 1130533263338471512) (lf 48933166948361) (lf 48933166948361)) (node (lf 1925227) (lf 9002983986652628320312) (lf 1925227) (lf 1925227))) (node (node (lf 1224988445433233416) (lf 94568200896536) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 7717969971) (lf 1130522262853320712) (lf 7717969971) (lf 7717969971)) (node (lf 1646737) (lf 6125057697579801018376) (lf 1646737) (lf 1646737)) (lf 1112522164304265398)) (node (node (lf 118208171532423) (lf 9298059818845317169180) (lf 118208171532423) (lf 118208171532423)) (node (lf 4362543159) (lf 1130504671472320532) (lf 4362543159) (lf 4362543159)) (node (lf 119311441666201) (lf 134149948997646) (lf 119311441666201) (lf 119311441666201)) (lf 3211543))) (node (node (node (lf 2617319431) (lf 3342697) (lf 2617319431) (lf 2617319431)) (node (lf 810742502202318980) (lf 7084369473998944649260) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 12953575583) (lf 1098969578946330662) (lf 12953575583) (lf 12953575583)) (node (lf 7315693637) (lf 135254426697816) (lf 7315693637) (lf 7315693637))) (node (node (lf 81000834017446539126980612) (lf 7379472327789397770256) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1053937981860438154) (lf 7527172407557188288576) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 13490495625) (lf 1130534364192292972) (lf 13490495625) (lf 13490495625)) (node (lf 139104127590573) (lf 1153049061109858372) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 15944596496403) (lf 112160387203096) (lf 15944596496403) (lf 15944596496403)) (node (lf 101716973740197) (lf 16845471756) (lf 101716973740197) (lf 101716973740197)) (node (lf 14832836757) (lf 1153029265873731592) (lf 14832836757) (lf 14832836757)) (lf 2056435)) (node (node (lf 31337759285257) (lf 6420241643651337650206) (lf 31337759285257) (lf 31337759285257)) (node (lf 106115288719529) (lf 1130504671606538262) (lf 106115288719529) (lf 106115288719529)) (node (lf 1827027) (lf 1153056754067488782) (lf 1827027) (lf 1827027)) (lf 3195173))) (node (node (node (lf 13355901063) (lf 3187075) (lf 13355901063) (lf 13355901063)) (node (lf 819750800968704134) (lf 9298122878036193493036) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 42336097181701) (lf 1130538758749208632) (lf 42336097181701) (lf 42336097181701)) (node (lf 7449944167) (lf 1153012775078117412) (lf 7449944167) (lf 7449944167))) (node (node (lf 7526974222789667537028) (lf 98965710602256) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 8707709974640019669132) (lf 117661166649416) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 59928551710733) (lf 6124958618387998687240) (lf 59928551710733) (lf 59928551710733)) (node (lf 7986913395) (lf 1153056757825585222) (lf 7986913395) (lf 7986913395))) (node (node (lf 99516339658901) (lf 6641584557038233780252) (lf 99516339658901) (lf 99516339658901)) (node (lf 9002857885867424645268) (lf 1098963530625744908) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 65426915254295) (lf 1153049057083326472) (lf 65426915254295) (lf 65426915254295)) (lf 17248813248)) (node (node (lf 119309428007049) (lf 105563719991326) (lf 119309428007049) (lf 119309428007049)) (node (lf 1007679) (lf 16845684774) (lf 1007679) (lf 1007679)) (node (lf 1843421) (lf 17181098006) (lf 1843421) (lf 1843421)) (lf 3195187)))) (node (node (node (node (lf 1204359) (lf 3293509) (lf 1204359) (lf 1204359)) (node (lf 990895282651873428) (lf 7379481348182792060968) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 4362575917) (lf 2097403) (lf 4362575917) (lf 4362575917)) (node (lf 1843297) (lf 118758396592166) (lf 1843297) (lf 1843297))) (node (node (lf 92919001325701) (lf 83572547584016) (lf 92919001325701) (lf 92919001325701)) (node (lf 57728185999397) (lf 112161863598126) (lf 57728185999397) (lf 57728185999397)) (node (lf 15503909063) (lf 1044943975603830854) (lf 15503909063) (lf 15503909063)) (node (lf 1908841) (lf 1153030367398641702) (lf 1908841) (lf 1908841))) (node (node (lf 10671480971) (lf 138548129792016) (lf 10671480971) (lf 10671480971)) (node (lf 3154452497) (lf 16845438984) (lf 3154452497) (lf 3154452497)) (node (lf 1630351) (lf 90169080578056) (lf 1630351) (lf 1630351)) (lf 16443547829)) (node (node (lf 87421443301523) (lf 98966515908636) (lf 87421443301523) (lf 87421443301523)) (node (lf 135801968418967) (lf 1130531059349127182) (lf 135801968418967) (lf 135801968418967)) (node (lf 5973401673) (lf 1153052355886694412) (lf 5973401673) (lf 5973401673)) (lf 3178765))) (node (node (node (lf 11074084997) (lf 3408225) (lf 11074084997) (lf 11074084997)) (node (lf 10773348927599370633253) (lf 117659019165736) (lf 10773348927599370633253) (lf 10773348927599370633253)) (node (lf 12684992669) (lf 828753601303609382) (lf 12684992669) (lf 12684992669)) (node (lf 1892581) (lf 130855037943876) (lf 1892581) (lf 1892581))) (node (node (lf 11476787339) (lf 6346436645261274316816) (lf 11476787339) (lf 11476787339)) (node (lf 828755251310133384) (lf 138550545711156) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 13490512069) (lf 1130538760896692312) (lf 13490512069) (lf 13490512069)) (node (lf 15906726059) (lf 9076843020541638803512) (lf 15906726059) (lf 15906726059))) (node (node (lf 9731940489) (lf 6715425574329711493144) (lf 9731940489) (lf 9731940489)) (node (lf 16308936883) (lf 1071941932593037320) (lf 16308936883) (lf 16308936883)) (node (lf 123158994157712) (lf 9002749773083725561864) (lf 123158994157712) (lf 123158994157712)) (lf 7986815065)) (node (node (lf 7895918115861830975622) (lf 9298122869240100470812) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 35737953542185) (lf 1130512368053829652) (lf 35737953542185) (lf 35737953542185)) (node (lf 778333) (lf 1153011674090078222) (lf 778333) (lf 778333)) (lf 3490073))) (node (node (node (lf 4764852231) (lf 3309933) (lf 4764852231) (lf 4764852231)) (node (lf 1026919682631049348) (lf 7379562415175108132908) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 864796144030826654) (lf 882806692436803640) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 6778560549) (lf 135255500439656) (lf 6778560549) (lf 6778560549))) (node (node (lf 95118293049483) (lf 9297933711458680799248) (lf 95118293049483) (lf 95118293049483)) (node (lf 7315234853) (lf 7896125303430559924288) (lf 7315234853) (lf 7315234853)) (node (lf 15638143177) (lf 1108016360619688046) (lf 15638143177) (lf 15638143177)) (node (lf 1135037413930598572) (lf 8560262136579375169606) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 83417800140907063963435012) (lf 117657945423896) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 103916265447589) (lf 828747552983023628) (lf 103916265447589) (lf 103916265447589)) (node (lf 16443482309) (lf 8781541966586139164680) (lf 16443482309) (lf 16443482309)) (lf 14020088513050138345532)) (node (node (lf 10330428896601853558792) (lf 94568603549726) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 106115288703129) (lf 1130512368188047382) (lf 106115288703129) (lf 106115288703129)) (node (lf 1728715) (lf 127553281785876) (lf 1728715) (lf 1728715)) (lf 3326245))) (node (node (node (lf 22541666230281) (lf 3416479) (lf 22541666230281) (lf 22541666230281)) (node (lf 1035927981531652230) (lf 138550008840236) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 13758963909) (lf 1130512371275055172) (lf 13758963909) (lf 13758963909)) (node (lf 7449927751) (lf 7969885242734605287460) (lf 7449927751) (lf 7449927751))) (node (node (lf 7527046286980976582788) (lf 100065222246416) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 3154436111) (lf 1671244) (lf 3154436111) (lf 3154436111)) (node (lf 12249124504285601153036) (lf 8781289765007005958152) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 16577880275) (lf 1153049062452035672) (lf 16577880275) (lf 16577880275))) (node (node (lf 12147957909) (lf 92369446043676) (lf 12147957909) (lf 12147957909)) (node (lf 65424767508519) (lf 698140415144149006) (lf 65424767508519) (lf 65424767508519)) (node (lf 122610110881991) (lf 9076870015751124008968) (lf 122610110881991) (lf 122610110881991)) (lf 3195139)) (node (node (lf 7969822186296669536392) (lf 117658348077086) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 1548459) (lf 16845930564) (lf 1548459) (lf 1548459)) (node (lf 1810637) (lf 1153030366324899862) (lf 1810637) (lf 1810637)) (lf 3359031)))) (node (node (node (node (lf 872488965) (lf 3227975) (lf 872488965) (lf 872488965)) (node (lf 10551816850382935736334) (lf 7379508369780556333096) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 4094074909) (lf 1130511269615927332) (lf 4094074909) (lf 4094074909)) (node (lf 193520556818524) (lf 17181229094) (lf 193520556818524) (lf 193520556818524))) (node (node (lf 110511187435657) (lf 6641530507245635469328) (lf 110511187435657) (lf 110511187435657)) (node (lf 7046766601) (lf 138550143057966) (lf 7046766601) (lf 7046766601)) (node (lf 1646665) (lf 1130534361642156102) (lf 1646665) (lf 1646665)) (node (lf 128108608430249) (lf 1153040263003439142) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 11745222791) (lf 86871619387416) (lf 11745222791) (lf 11745222791)) (node (lf 4362444817) (lf 1130494775062216712) (lf 4362444817) (lf 4362444817)) (node (lf 16040681615) (lf 108860778528776) (lf 16040681615) (lf 16040681615)) (lf 7986667575)) (node (node (lf 100615985504407) (lf 100066027552796) (lf 100615985504407) (lf 100615985504407)) (node (lf 9076653869361651925142) (lf 1130537656418992142) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 53332287234073) (lf 90169483231246) (lf 53332287234073) (lf 53332287234073)) (lf 3162383))) (node (node (node (lf 13221601413) (lf 3514795) (lf 13221601413) (lf 13221601413)) (node (lf 99517413531813) (lf 6641611587432091074604) (lf 99517413531813) (lf 99517413531813)) (node (lf 4362592311) (lf 891803996086911014) (lf 4362592311) (lf 4362592311)) (node (lf 1990887) (lf 118760544075846) (lf 1990887) (lf 1990887))) (node (node (lf 42333143932939) (lf 7527028265980833103888) (lf 42333143932939) (lf 42333143932939)) (node (lf 1044936279962452104) (lf 9298023804341949300790) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 14564270279) (lf 1071984265065775208) (lf 14564270279) (lf 14564270279)) (node (lf 68726792429645) (lf 1153056756886061112) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 3422740499) (lf 7084369463003828371480) (lf 3422740499) (lf 3422740499)) (node (lf 1089971177462849682) (lf 1107970729612066824) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 1728659) (lf 7969741112153366380552) (lf 1728659) (lf 1728659)) (lf 7852597305)) (node (node (lf 7896026205551422750854) (lf 138548935098396) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 3825639449) (lf 1130533258775068692) (lf 3825639449) (lf 3825639449)) (node (lf 778267) (lf 1153029266276384782) (lf 778267) (lf 778267)) (lf 3473693))) (node (node (node (lf 9597689991) (lf 3309935) (lf 9597689991) (lf 9597689991)) (node (lf 10847144907794660253702) (lf 105564659515436) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 141300197728441) (lf 1130522266074546232) (lf 141300197728441) (lf 141300197728441)) (node (lf 15638241445) (lf 135255903092846) (lf 15638241445) (lf 15638241445))) (node (node (lf 95118293082253) (lf 7379481334988652527632) (lf 95118293082253) (lf 95118293082253)) (node (lf 130303739125925) (lf 117660629778496) (lf 130303739125925) (lf 130303739125925)) (node (lf 8560262138234951729288) (lf 140754334679156) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 1135037413527748780) (lf 9076770970644182138950) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 10182836931263069331460) (lf 6346391615862070296604) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 134702591025301) (lf 1130512367516958732) (lf 134702591025301) (lf 134702591025301)) (node (lf 990910679371776148) (lf 8560262102494514708488) (lf 990910679371776148) (lf 990910679371776148)) (lf 9445872513900345000124)) (node (node (lf 84122774184073) (lf 7084369466302363254814) (lf 84122774184073) (lf 84122774184073)) (node (lf 864792845495992488) (lf 1130531059885998102) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 1663131) (lf 1153022669609173012) (lf 1663131) (lf 1663131)) (lf 3260711))) (node (node (node (lf 79791760605864921497911300) (lf 3539325) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 22542605918217) (lf 98967723868206) (lf 22542605918217) (lf 22542605918217)) (node (lf 13758931077) (lf 1130531062973005892) (lf 13758931077) (lf 13758931077)) (node (lf 6912794663) (lf 1153040262869221412) (lf 6912794663) (lf 6912794663))) (node (node (lf 25840603750407) (lf 9298023783451228373008) (lf 25840603750407) (lf 25840603750407)) (node (lf 61026049777679) (lf 138552827412566) (lf 61026049777679) (lf 61026049777679)) (node (lf 14832738501) (lf 81372987424776) (lf 14832738501) (lf 14832738501)) (node (lf 2007157) (lf 1153055659521900632) (lf 2007157) (lf 2007157))) (node (node (lf 12147925125) (lf 6715389547731715719196) (lf 12147925125) (lf 12147925125)) (node (lf 93696104730989123407855638) (lf 738675560569667598) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 118211661586583) (lf 90169349013516) (lf 118211661586583) (lf 118211661586583)) (lf 3293443)) (node (node (lf 237595) (lf 138549069316126) (lf 237595) (lf 237595)) (node (lf 1564843) (lf 16846094424) (lf 1564843) (lf 1564843)) (node (lf 14832738461) (lf 9076843001849941131286) (lf 14832738461) (lf 14832738461)) (lf 3391803))))) (node (node (node (node (node (lf 155653) (lf 3408193) (lf 155653) (lf 155653)) (node (lf 1269899) (lf 7379472340983537303592) (lf 1269899) (lf 1269899)) (node (lf 2056371) (lf 15973179502) (lf 2056371) (lf 2056371)) (node (lf 6376054815) (lf 118758262374436) (lf 6376054815) (lf 6376054815))) (node (node (lf 92918464454791) (lf 6346364587667236257808) (lf 92918464454791) (lf 92918464454791)) (node (lf 31338833174537) (lf 100067235512366) (lf 31338833174537) (lf 31338833174537)) (node (lf 1468220762355195910) (lf 1130537660042870852) (lf 1468220762355195910) (lf 1468220762355195910)) (node (lf 16577847527) (lf 8560118003799113007142) (lf 16577847527) (lf 16577847527))) (node (node (lf 9731956875) (lf 112159850332176) (lf 9731956875) (lf 9731956875)) (node (lf 1071961176664260750) (lf 1130480481410842632) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 130305886822541) (lf 8781316786604770230280) (lf 130305886822541) (lf 130305886822541)) (node (lf 13724936101522781798452) (lf 1153052362329145452) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 47832447000599) (lf 9297933718055750565916) (lf 47832447000599) (lf 47832447000599)) (node (lf 105015777091735) (lf 882790748645785614) (lf 105015777091735) (lf 105015777091735)) (node (lf 9076770979996205891734) (lf 118756651761676) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3514795))) (node (node (node (lf 2483134469) (lf 3457357) (lf 2483134469) (lf 2483134469)) (node (lf 999886538786652302) (lf 100066832859176) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 12953559221) (lf 1062939682415673380) (lf 12953559221) (lf 12953559221)) (node (lf 15101305049) (lf 134152767569976) (lf 15101305049) (lf 15101305049))) (node (node (lf 7379454317793297612932) (lf 6346391609265000529936) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 101716168335497) (lf 105565196386356) (lf 101716168335497) (lf 101716168335497)) (node (lf 48933166964745) (lf 140754334302278) (lf 48933166964745) (lf 48933166964745)) (node (lf 1049465172316979368) (lf 1153029269094957112) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 1140973581) (lf 92369177608216) (lf 1140973581) (lf 1140973581)) (node (lf 1369129474045837328) (lf 891797947497889800) (lf 1369129474045837328) (lf 1369129474045837328)) (node (lf 1843405) (lf 134149546344456) (lf 1843405) (lf 1843405)) (lf 135805928128694)) (node (node (lf 100615985488019) (lf 9298023790048298139676) (lf 100615985488019) (lf 100615985488019)) (node (lf 31339772813337) (lf 10403086356) (lf 31339772813337) (lf 31339772813337)) (node (lf 14564384969) (lf 127552879132686) (lf 14564384969) (lf 14564384969)) (lf 3195157))) (node (node (node (lf 1105927) (lf 3178857) (lf 1105927) (lf 1105927)) (node (lf 99517413499013) (lf 7527082324569524437036) (lf 99517413499013) (lf 99517413499013)) (node (lf 4228243487) (lf 1130531060959739942) (lf 4228243487) (lf 4228243487)) (node (lf 7852597349) (lf 127557845188696) (lf 7852597349) (lf 7852597349))) (node (node (lf 42333143932933) (lf 6420241635954756255760) (lf 42333143932933) (lf 42333143932933)) (node (lf 15772000427) (lf 138550679928886) (lf 15772000427) (lf 15772000427)) (node (lf 128106595147913) (lf 1130538761970434152) (lf 128106595147913) (lf 128106595147913)) (node (lf 139104127639725) (lf 8560262135479863541828) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 14161207443) (lf 7896107267041817853976) (lf 14161207443) (lf 14161207443)) (node (lf 64324987297813) (lf 698139315498287116) (lf 64324987297813) (lf 64324987297813)) (node (lf 16443400389) (lf 7969876220142187741192) (lf 16443400389) (lf 16443400389)) (lf 1693417238545760312)) (node (node (lf 31337759301641) (lf 7379454321087469649950) (lf 31337759301641) (lf 31337759301641)) (node (lf 106115288719541) (lf 738675561106538518) (lf 106115288719541) (lf 106115288719541)) (node (lf 1810635) (lf 1153040261392826382) (lf 1810635) (lf 1810635)) (lf 3440927))) (node (node (node (lf 11208351879) (lf 3424633) (lf 11208351879) (lf 11208351879)) (node (lf 127005338443943) (lf 112161729380396) (lf 127005338443943) (lf 127005338443943)) (node (lf 140750441922744) (lf 1130534360702631992) (lf 140750441922744) (lf 140750441922744)) (node (lf 16443547813) (lf 6789149506826970382372) (lf 16443547813) (lf 16443547813))) (node (node (lf 112711552835717) (lf 95667175669776) (lf 112711552835717) (lf 112711552835717)) (node (lf 1062952877763674276) (lf 1572928) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 1925323) (lf 5534662808028219293704) (lf 1925323) (lf 1925323)) (node (lf 16040911023) (lf 1153051260267364422) (lf 16040911023) (lf 16040911023))) (node (node (lf 10537312403) (lf 9297870667660967264284) (lf 10537312403) (lf 10537312403)) (node (lf 9002857885867424759956) (lf 1062934733606715404) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1761367) (lf 1153040260990173192) (lf 1761367) (lf 1761367)) (lf 17249042624)) (node (node (lf 101715094446217) (lf 7896071241543333707806) (lf 101715094446217) (lf 101715094446217)) (node (lf 516157) (lf 11007123492) (lf 516157) (lf 516157)) (node (lf 8389369933) (lf 127553416003606) (lf 8389369933) (lf 8389369933)) (lf 3211569)))) (node (node (node (node (lf 1138821) (lf 3178821) (lf 1138821) (lf 1138821)) (node (lf 10478164998020038606860) (lf 9297933724652820332584) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 9224227824150015983770) (lf 16510050422) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1827031) (lf 101166210285606) (lf 1827031) (lf 1827031))) (node (node (lf 110512261111943) (lf 7379382255796850196496) (lf 110512261111943) (lf 110512261111943)) (node (lf 2751766537) (lf 8265060175009817395246) (lf 2751766537) (lf 2751766537)) (node (lf 14430052551) (lf 140754334285892) (lf 14430052551) (lf 14430052551)) (node (lf 16577781927) (lf 7969876236634862157862) (lf 16577781927) (lf 16577781927))) (node (node (lf 10671497359) (lf 123154966773776) (lf 10671497359) (lf 10671497359)) (node (lf 4362461229) (lf 698140414741495816) (lf 4362461229) (lf 4362461229)) (node (lf 1663119) (lf 7305586267904576503816) (lf 1663119) (lf 1663119)) (node (lf 16980549861) (lf 1153056760912593012) (lf 16980549861) (lf 16980549861))) (node (node (lf 47830836371463) (lf 95667980976156) (lf 47830836371463) (lf 47830836371463)) (node (lf 135802102669463) (lf 972862741193359374) (lf 135802102669463) (lf 135802102669463)) (node (lf 53332287348809) (lf 1153011673955860492) (lf 53332287348809) (lf 53332287348809)) (lf 3227913))) (node (node (node (lf 4630814725) (lf 3391835) (lf 4630814725) (lf 4630814725)) (node (lf 1351717) (lf 109962437656616) (lf 1351717) (lf 1351717)) (node (lf 12685058221) (lf 1098968479434702884) (lf 12685058221) (lf 12685058221)) (node (lf 843877) (lf 118760409858116) (lf 843877) (lf 843877))) (node (node (lf 1006739467) (lf 7526983229984559317008) (lf 1006739467) (lf 1006739467)) (node (lf 128105521160357) (lf 9298077846437966217268) (lf 128105521160357) (lf 128105521160357)) (node (lf 57729259970569) (lf 1071975468972752984) (lf 57729259970569) (lf 57729259970569)) (node (lf 7449976939) (lf 9076770962947600744504) (lf 7449976939) (lf 7449976939))) (node (node (lf 79724190736521) (lf 6715398552731947221016) (lf 79724190736521) (lf 79724190736521)) (node (lf 11289920813158069854226) (lf 1044920334828765192) (lf 11289920813158069854226) (lf 11289920813158069854226)) (node (lf 1843345) (lf 7305649318299359805448) (lf 1843345) (lf 1843345)) (lf 7986913385)) (node (node (lf 118209782210711) (lf 9298077833243826683932) (lf 118209782210711) (lf 118209782210711)) (node (lf 31339772715033) (lf 882790749048438804) (lf 31339772715033) (lf 31339772715033)) (node (lf 15101272217) (lf 135249460641806) (lf 15101272217) (lf 15101272217)) (lf 3277079))) (node (node (node (lf 4764803079) (lf 3178861) (lf 4764803079) (lf 4764803079)) (node (lf 1026919682631073957) (lf 7527091331768779194412) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 12819292335) (lf 1130537658029604902) (lf 12819292335) (lf 12819292335)) (node (lf 7315693605) (lf 17181638744) (lf 7315693605) (lf 7315693605))) (node (node (lf 86321394720907) (lf 7527046280379342618640) (lf 86321394720907) (lf 86321394720907)) (node (lf 1417261) (lf 109964048269376) (lf 1417261) (lf 1417261)) (node (lf 128107668906181) (lf 1130537662727225452) (lf 128107668906181) (lf 128107668906181)) (node (lf 130307497500845) (lf 1153051260133146692) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 29139004465171) (lf 9298077831044803428376) (lf 29139004465171) (lf 29139004465171)) (node (lf 101716973740181) (lf 738675560435449868) (lf 101716973740181) (lf 101716973740181)) (node (lf 16443449541) (lf 7969885227341442498568) (lf 16443449541) (lf 16443449541)) (lf 2056427)) (node (node (lf 48929945329673) (lf 7084324430306089467934) (lf 48929945329673) (lf 48929945329673)) (node (lf 106115288719513) (lf 882790749182656534) (lf 106115288719513) (lf 106115288719513)) (node (lf 1827019) (lf 82473304375316) (lf 1827019) (lf 1827019)) (lf 3227941))) (node (node (node (lf 13356032135) (lf 3219847) (lf 13356032135) (lf 13356032135)) (node (lf 1035927981531660455) (lf 117659287601196) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 11953940561512800755716) (lf 140749837656120) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 7047274567) (lf 8560118002699601379364) (lf 7047274567) (lf 7047274567))) (node (node (lf 7527046280383705464964) (lf 7084369458605781860368) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1062952877763625100) (lf 138551887888456) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 59928551661581) (lf 7305550239107557474312) (lf 59928551661581) (lf 59928551661581)) (node (lf 7852679219) (lf 8707908156658962727000) (lf 7852679219) (lf 7852679219))) (node (node (lf 10537345173) (lf 6715371533333206204444) (lf 10537345173) (lf 10537345173)) (node (lf 1499191) (lf 1107970729880502284) (lf 1499191) (lf 1499191)) (node (lf 65426780905495) (lf 9003074032256896827400) (lf 65426780905495) (lf 65426780905495)) (lf 141304157438144)) (node (node (lf 828746454143238280) (lf 9298059819944828796958) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 94905178124558540946620442) (lf 12349300792) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 15101305037) (lf 7305658333195195957270) (lf 15101305037) (lf 15101305037)) (lf 3391797)))) (node (node (node (node (lf 1204363) (lf 3342661) (lf 1204363) (lf 1204363)) (node (lf 990895282651873420) (lf 95668786282536) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 4362575901) (lf 747687708499165220) (lf 4362575901) (lf 4362575901)) (node (lf 1585320401457348696) (lf 127554489745446) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 110511187370117) (lf 5829873768000938803216) (lf 110511187370117) (lf 110511187370117)) (node (lf 57727112224777) (lf 117659421818926) (lf 57727112224777) (lf 57727112224777)) (node (lf 14430036103) (lf 1130531063107223622) (lf 14430036103) (lf 14430036103)) (node (lf 7047274537) (lf 8560262118987189125158) (lf 7047274537) (lf 7047274537))) (node (node (lf 11745222795) (lf 7526974227183351070744) (lf 11745222795) (lf 11745222795)) (node (lf 4362461201) (lf 738675560167014408) (lf 4362461201) (lf 4362461201)) (node (lf 1958031) (lf 91268592222216) (lf 1958031) (lf 1958031)) (lf 1135041812513980596)) (node (node (lf 100615582834835) (lf 98966515908636) (lf 100615582834835) (lf 100615582834835)) (node (lf 135801968320663) (lf 1071941932995690510) (lf 135801968320663) (lf 135801968320663)) (node (lf 48934106505241) (lf 7231799294908138962958) (lf 48934106505241) (lf 48934106505241)) (lf 3195149))) (node (node (node (lf 13221568645) (lf 3440993) (lf 13221568645) (lf 13221568645)) (node (lf 10773348923201055662084) (lf 138549740404776) (lf 10773348923201055662084) (lf 10773348923201055662084)) (node (lf 16980091053) (lf 1130504672680280102) (lf 16980091053) (lf 16980091053)) (node (lf 1925349) (lf 134153572876356) (lf 1925349) (lf 1925349))) (node (node (lf 13624270987) (lf 6420223621556246741008) (lf 13624270987) (lf 13624270987)) (node (lf 1044936279962468516) (lf 1474612) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 119310502125765) (lf 140751985139800) (lf 119310502125765) (lf 119310502125765)) (node (lf 9224444023324234301610) (lf 1153051259327840312) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 79724123619464) (lf 7084360455804573614104) (lf 79724123619464) (lf 79724123619464)) (node (lf 12282388627) (lf 1130534357481406472) (lf 12282388627) (lf 12282388627)) (node (lf 1728595) (lf 1153011673687425032) (lf 1728595) (lf 1728595)) (lf 7986815033)) (node (node (lf 7896026205551489900690) (lf 117658213859356) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 35737953542169) (lf 1130522263658627092) (lf 35737953542169) (lf 35737953542169)) (node (lf 761939) (lf 7969741115451901263886) (lf 761939) (lf 761939)) (lf 3375389))) (node (node (node (lf 2617434119) (lf 3162479) (lf 2617434119) (lf 2617434119)) (node (lf 1368103) (lf 7527136367765052981292) (lf 1368103) (lf 1368103)) (node (lf 1581121) (lf 1130511270958104632) (lf 1581121) (lf 1581121)) (node (lf 15906709733) (lf 17181769832) (lf 15906709733) (lf 15906709733))) (node (node (lf 112710479093899) (lf 94567664025616) (lf 112710479093899) (lf 112710479093899)) (node (lf 7315234829) (lf 112163071557696) (lf 7315234829) (lf 7315234829)) (node (lf 14564270217) (lf 1130538762373087342) (lf 14564270217) (lf 14564270217)) (node (lf 1067481769849749676) (lf 8707836089169320017990) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 10182836931263069331474) (lf 138548666662936) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 103916265447573) (lf 882790748511567884) (lf 103916265447573) (lf 103916265447573)) (node (lf 14832672917) (lf 9002902895471056437256) (lf 14832672917) (lf 14832672917)) (lf 141304224719085)) (node (node (lf 10330573028832560988180) (lf 7084333437505344225310) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 101716973658265) (lf 972862741730230294) (lf 101716973658265) (lf 101716973658265)) (node (lf 2056403) (lf 129752305074196) (lf 2056403) (lf 2056403)) (lf 3162407))) (node (node (node (lf 40133852274697) (lf 3441021) (lf 40133852274697) (lf 40133852274697)) (node (lf 1384489) (lf 1409068) (lf 1384489) (lf 1384489)) (node (lf 15369576645) (lf 972885282054144068) (lf 15369576645) (lf 15369576645)) (node (lf 7449927719) (lf 9002902910864219226148) (lf 7449927719) (lf 7449927719))) (node (node (lf 1171471) (lf 7379562399781945344016) (lf 1171471) (lf 1171471)) (node (lf 7449468967) (lf 138552156323916) (lf 7449468967) (lf 7449468967)) (node (lf 13758980293) (lf 9002650693891923230728) (lf 13758980293) (lf 13758980293)) (node (lf 16577880243) (lf 1153051261475323992) (lf 16577880243) (lf 16577880243))) (node (node (lf 99516339626117) (lf 92369446043676) (lf 99516339626117) (lf 99516339626117)) (node (lf 65424767508503) (lf 1130485979371716622) (lf 65424767508503) (lf 65424767508503)) (node (lf 135804250415303) (lf 1153052355618258952) (lf 135804250415303) (lf 135804250415303)) (lf 3219847)) (node (node (lf 972878684850667656) (lf 117658348077086) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 1548443) (lf 13288824902) (lf 1548443) (lf 1548443)) (node (lf 2072797) (lf 8560262110191096102934) (lf 2072797) (lf 2072797)) (lf 3408183)))) (node (node (node (node (lf 1409359877) (lf 3293511) (lf 1409359877) (lf 1409359877)) (node (lf 10551960965571011592206) (lf 9297969753449839362088) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 8389107765) (lf 891802896575283236) (lf 8389107765) (lf 8389107765)) (node (lf 193520556818520) (lf 107764488110136) (lf 193520556818520) (lf 193520556818520))) (node (node (lf 110512261243017) (lf 6715317483540607893520) (lf 110512261243017) (lf 110512261243017)) (node (lf 57728185999369) (lf 7084369478396991160372) (lf 57728185999369) (lf 57728185999369)) (node (lf 48933166964805) (lf 1098987171132375110) (lf 48933166964805) (lf 48933166964805)) (node (lf 128108474212521) (lf 1153049059096592422) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 11745353871) (lf 6641584554839210524696) (lf 11745353871) (lf 11745353871)) (node (lf 4362412049) (lf 828747552714588168) (lf 4362412049) (lf 4362412049)) (node (lf 14966907023) (lf 118756383326216) (lf 14966907023) (lf 14966907023)) (lf 135805995245751)) (node (node (lf 118208171548823) (lf 7379562406379015110684) (lf 118208171548823) (lf 118208171548823)) (node (lf 9076626847213796245654) (lf 1107970730014720014) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 6510288921) (lf 91268994875406) (lf 6510288921) (lf 6510288921)) (lf 3211535))) (node (node (node (lf 11074183301) (lf 3539297) (lf 11074183301) (lf 11074183301)) (node (lf 95119098552453) (lf 7084333445201925619756) (lf 95119098552453) (lf 95119098552453)) (node (lf 4362592303) (lf 1130512369261789222) (lf 4362592303) (lf 4362592303)) (node (lf 1990891) (lf 127556637229126) (lf 1990891) (lf 1990891))) (node (node (lf 24740957921293) (lf 7895963147455695224848) (lf 24740957921293) (lf 24740957921293)) (node (lf 3154485291) (lf 105565330604086) (lf 3154485291) (lf 3154485291)) (node (lf 15638012103) (lf 1130534363923857512) (lf 15638012103) (lf 15638012103)) (node (lf 68726792233005) (lf 7969885260326791331908) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 10134659219) (lf 100065759117336) (lf 10134659219) (lf 10134659219)) (node (lf 1482805) (lf 1130538755527983112) (lf 1482805) (lf 1482805)) (node (lf 16309215443) (lf 9002758780282980319240) (lf 16309215443) (lf 16309215443)) (lf 7852466233)) (node (node (lf 1253401) (lf 6346436652957855711262) (lf 1253401) (lf 1253401)) (node (lf 35737953443865) (lf 1071941933398343700) (lf 35737953443865) (lf 35737953443865)) (node (lf 1007699) (lf 7969885230639977381902) (lf 1007699) (lf 1007699)) (lf 3490077))) (node (node (node (lf 10134560903) (lf 3342703) (lf 10134560903) (lf 10134560903)) (node (lf 10847144912192706764806) (lf 7527172396562072010796) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 106115624304824) (lf 1044936279022436408) (lf 106115624304824) (lf 106115624304824)) (node (lf 16443613413) (lf 17181818990) (lf 16443613413) (lf 16443613413))) (node (node (lf 112710479126669) (lf 7527055287578597376016) (lf 112710479126669) (lf 112710479126669)) (node (lf 130303739125901) (lf 9298122889031309770816) (lf 130303739125901) (lf 130303739125901)) (node (lf 1663051) (lf 140754334695542) (lf 1663051) (lf 1663051)) (node (lf 1957999) (lf 1153040265150922822) (lf 1957999) (lf 1957999))) (node (node (lf 86321931657363) (lf 7084261378811794538524) (lf 86321931657363) (lf 86321931657363)) (node (lf 103915996881045) (lf 972862741059141644) (lf 103915996881045) (lf 103915996881045)) (node (lf 1098999269854691476) (lf 8707836055084459556872) (lf 1098999269854691476) (lf 1098999269854691476)) (lf 9445872513899808129212)) (node (node (lf 101715094462613) (lf 100066161770526) (lf 101715094462613) (lf 101715094462613)) (node (lf 864792845495992472) (lf 1071941933532561430) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 9224371956932425629850) (lf 1153049057888632852) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3309863))) (node (node (node (lf 79791760605869319544422404) (lf 3383707) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 57727112241189) (lf 98967723868206) (lf 57727112241189) (lf 57727112241189)) (node (lf 15369543813) (lf 1130533261996294212) (lf 15369543813) (lf 15369543813)) (node (lf 16040927463) (lf 1153049058962374692) (lf 16040927463) (lf 16040927463))) (node (node (lf 81604190059559036492267526) (lf 105562780467216) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 131403384938639) (lf 1835104) (lf 131403384938639) (lf 131403384938639)) (node (lf 15906480325) (lf 6051198663690790535176) (lf 15906480325) (lf 15906480325)) (node (lf 8389566579) (lf 1153056759033544792) (lf 8389566579) (lf 8389566579))) (node (node (lf 6641530511650192507012) (lf 7084324429206577840156) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 101717107957927) (lf 747682759824424974) (lf 101717107957927) (lf 101717107957927)) (node (lf 135804116066455) (lf 91268860657676) (lf 135804116066455) (lf 135804116066455)) (lf 3326211)) (node (node (lf 253979) (lf 6420241649148895789096) (lf 253979) (lf 253979)) (node (lf 1564827) (lf 15570526312) (lf 1564827) (lf 1564827)) (node (lf 16980353181) (lf 1153052356557783062) (lf 16980353181) (lf 16980353181)) (lf 3506491))))) (node (node (node (node (node (lf 90119) (lf 3506497) (lf 90119) (lf 90119)) (node (lf 1286173) (lf 7527046293573482151976) (lf 1286173) (lf 1286173)) (node (lf 1400987) (lf 16846274670) (lf 1400987) (lf 1400987)) (node (lf 15101321431) (lf 127554355527716) (lf 15101321431) (lf 15101321431))) (node (node (lf 110510650499207) (lf 6420151563962208682000) (lf 110510650499207) (lf 110510650499207)) (node (lf 57728185999399) (lf 105564793733166) (lf 57728185999399) (lf 57728185999399)) (node (lf 1468229558448218118) (lf 1107993270875504708) (lf 1468229558448218118) (lf 1468229558448218118)) (node (lf 16040911047) (lf 9076626837863919976486) (lf 16040911047) (lf 16040911047))) (node (node (lf 87420906365063) (lf 9298077826646756917264) (lf 87420906365063) (lf 87420906365063)) (node (lf 1071961176664227982) (lf 698136016694919176) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 8707854107422429315212) (lf 1153002877594271752) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16980549875) (lf 1153055660864077932) (lf 16980549875) (lf 16980549875))) (node (node (lf 30238650327059) (lf 94568469331996) (lf 30238650327059) (lf 30238650327059)) (node (lf 135802505339063) (lf 1130511268139532302) (lf 135802505339063) (lf 135802505339063)) (node (lf 9076798002144061472918) (lf 127552744914956) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3547567))) (node (node (node (lf 4630618117) (lf 3424599) (lf 4630618117) (lf 4630618117)) (node (lf 999903581552459926) (lf 105564391079976) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 12953559213) (lf 1130533259848810532) (lf 12953559213) (lf 12953559213)) (node (lf 17248821469) (lf 135252279214136) (lf 17248821469) (lf 17248821469))) (node (node (lf 7379454317793767399558) (lf 6420178585559972954128) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 128105521160359) (lf 7896107282434980642868) (lf 128105521160359) (lf 128105521160359)) (node (lf 57729259986953) (lf 1044953871208480856) (lf 57729259986953) (lf 57729259986953)) (node (lf 128108541313192) (lf 1153030368606601272) (lf 128108541313192) (lf 128108541313192))) (node (node (lf 1140973577) (lf 7527046284777389129752) (lf 1140973577) (lf 1140973577)) (node (lf 1466419) (lf 1130512367248523272) (lf 1466419) (lf 1466419)) (node (lf 1679505) (lf 135249057988616) (lf 1679505) (lf 1679505)) (lf 1112522164304265398)) (node (node (lf 118208171532435) (lf 105563585773596) (lf 118208171532435) (lf 118208171532435)) (node (lf 3825655861) (lf 738675560972320788) (lf 3825655861) (lf 3825655861)) (node (lf 14564384921) (lf 129751902421006) (lf 14564384921) (lf 14564384921)) (lf 3277077))) (node (node (node (lf 1006706695) (lf 3211625) (lf 1006706695) (lf 1006706695)) (node (lf 125906229502117) (lf 98967589650476) (lf 125906229502117) (lf 125906229502117)) (node (lf 12953575607) (lf 1071947981182058534) (lf 12953575607) (lf 12953575607)) (node (lf 7047258181) (lf 130856380121176) (lf 7047258181) (lf 7047258181))) (node (node (lf 42334217805837) (lf 6715389541134645952528) (lf 42334217805837) (lf 42334217805837)) (node (lf 11745452171) (lf 1490998) (lf 11745452171) (lf 11745452171)) (node (lf 14564270277) (lf 140753058881640) (lf 14564270277) (lf 14564270277)) (node (lf 130307900154029) (lf 9002983993249698086980) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 7748434236364146507923) (lf 109961363914776) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 93089501971846011145191444) (lf 698140415009931276) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 14161584277) (lf 8560172030501967134728) (lf 14161584277) (lf 14161584277)) (lf 1024123)) (node (node (lf 48929945346057) (lf 92369580261406) (lf 48929945346057) (lf 48929945346057)) (node (lf 101717107974313) (lf 747682760361295894) (lf 101717107974313) (lf 101717107974313)) (node (lf 2056413) (lf 1153051256509267982) (lf 2056413) (lf 2056413)) (lf 3522847))) (node (node (node (lf 13355835527) (lf 3449251) (lf 13355835527) (lf 13355835527)) (node (lf 127004935774343) (lf 9298077842039919706156) (lf 127004935774343) (lf 127004935774343)) (node (lf 140750441906360) (lf 1098979474550980664) (lf 140750441906360) (lf 140750441906360)) (node (lf 15369543845) (lf 7969741127546529169444) (lf 15369543845) (lf 15369543845))) (node (node (lf 112711552966797) (lf 7527082309176361648144) (lf 112711552966797) (lf 112711552966797)) (node (lf 1062944631225090188) (lf 138551351017536) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1663115) (lf 78074452492296) (lf 1663115) (lf 1663115)) (node (lf 131407344877742) (lf 1153052359779008582) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 12147925139) (lf 86871887822876) (lf 12147925139) (lf 12147925139)) (node (lf 9002839869819446395028) (lf 1071941932861472780) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 65426915254343) (lf 8707908112678497615880) (lf 65426915254343) (lf 65426915254343)) (lf 141304157438144)) (node (node (lf 119307280490633) (lf 105563719991326) (lf 119307280490633) (lf 119307280490633)) (node (lf 499763) (lf 16845668388) (lf 499763) (lf 499763)) (node (lf 6241755165) (lf 129752439291926) (lf 6241755165) (lf 6241755165)) (lf 3244337)))) (node (node (node (node (lf 1204357) (lf 3195205) (lf 1204357) (lf 1204357)) (node (lf 846763051944411276) (lf 6715398561528040243240) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1548349) (lf 16846340214) (lf 1548349) (lf 1548349)) (node (lf 14967038111) (lf 107763280150566) (lf 14967038111) (lf 14967038111))) (node (node (lf 84122371432581) (lf 7526956208386795044880) (lf 84122371432581) (lf 84122371432581)) (node (lf 7046766629) (lf 112161863598126) (lf 7046766629) (lf 7046766629)) (node (lf 127008023060679) (lf 972886381565771846) (lf 127008023060679) (lf 127008023060679)) (node (lf 15503777959) (lf 1153029267886997542) (lf 15503777959) (lf 15503777959))) (node (node (lf 11745239183) (lf 138548129792016) (lf 11745239183) (lf 11745239183)) (node (lf 3154485265) (lf 1130485978969063432) (lf 3154485265) (lf 3154485265)) (node (lf 1827015) (lf 7969669054559328321544) (lf 1827015) (lf 1827015)) (lf 139104664461493)) (node (node (lf 47832447049751) (lf 9297942725255005323292) (lf 47832447049751) (lf 47832447049751)) (node (lf 100617327796375) (lf 1130522263255973902) (lf 100617327796375) (lf 100617327796375)) (node (lf 6510288983) (lf 1153012773467504652) (lf 6510288983) (lf 6510288983)) (lf 3293449))) (node (node (node (lf 9463472261) (lf 3318163) (lf 9463472261) (lf 9463472261)) (node (lf 29140078370853) (lf 109962437656616) (lf 29140078370853) (lf 29140078370853)) (node (lf 12685058205) (lf 1107975678689460260) (lf 12685058205) (lf 12685058205)) (node (lf 876645) (lf 127556503011396) (lf 876645) (lf 876645))) (node (node (lf 9597722763) (lf 9297870661063897497616) (lf 9597722763) (lf 9597722763)) (node (lf 128104447385737) (lf 112162266251316) (lf 128104447385737) (lf 128104447385737)) (node (lf 57730333745161) (lf 1130534362850115672) (lf 57730333745161) (lf 57730333745161)) (node (lf 16040960235) (lf 1153040264211398712) (lf 16040960235) (lf 16040960235))) (node (node (lf 9731956877) (lf 95667712540696) (lf 9731956877) (lf 9731956877)) (node (lf 12282405043) (lf 1130531058946473992) (lf 12282405043) (lf 12282405043)) (node (lf 15101173961) (lf 7969732104954111623176) (lf 15101173961) (lf 15101173961)) (lf 7986913369)) (node (node (lf 118209782145159) (lf 112160655638556) (lf 118209782145159) (lf 118209782145159)) (node (lf 3825655849) (lf 1130511268542185492) (lf 3825655849) (lf 3825655849)) (node (lf 14564270233) (lf 17181032462) (lf 14564270233) (lf 14564270233)) (lf 3408153))) (node (node (node (lf 1543626759) (lf 3195245) (lf 1543626759) (lf 1543626759)) (node (lf 1026915284316102788) (lf 9297978762848117375020) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 12819292319) (lf 1130538757541249062) (lf 12819292319) (lf 12819292319)) (node (lf 7852564549) (lf 130857453863016) (lf 7852564549) (lf 7852564549))) (node (node (lf 95117487743115) (lf 7895981161854204739600) (lf 95117487743115) (lf 95117487743115)) (node (lf 24741897609229) (lf 9298059838636526469184) (lf 24741897609229) (lf 24741897609229)) (node (lf 119310502109321) (lf 1099009161364930670) (lf 119310502109321) (lf 119310502109321)) (node (lf 139104127393965) (lf 1153052359644790852) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 29139004497941) (lf 112160387203096) (lf 29139004497941) (lf 29139004497941)) (node (lf 99517816152213) (lf 747682759690207244) (lf 99517816152213) (lf 99517816152213)) (node (lf 14564237461) (lf 8560181037701221892104) (lf 14564237461) (lf 14564237461)) (lf 2072701)) (node (node (lf 48932092846101) (lf 7527046288075924013086) (lf 48932092846101) (lf 48932092846101)) (node (lf 101717107875993) (lf 1130511268676403222) (lf 101717107875993) (lf 101717107875993)) (node (lf 2056415) (lf 101165002326036) (lf 2056415) (lf 2056415)) (lf 3260709))) (node (node (node (lf 7305658333200028598407) (lf 3375485) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1035923583082487942) (lf 123156845821996) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 1459221259681832964) (lf 140754334187576) (lf 1459221259681832964) (lf 1459221259681832964)) (node (lf 7047274535) (lf 1153022670682914852) (lf 7047274535) (lf 7047274535))) (node (node (lf 7527046286980976582794) (lf 100065222246416) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 1433647) (lf 1638472) (lf 1433647) (lf 1433647)) (node (lf 59929625468941) (lf 7969633025762309292040) (lf 59929625468941) (lf 59929625468941)) (node (lf 16577896691) (lf 9003056061838852423768) (lf 16577896691) (lf 16577896691))) (node (node (lf 99516071190661) (lf 7084306414808068325404) (lf 99516071190661) (lf 99516071190661)) (node (lf 31339772796951) (lf 140747891376140) (lf 31339772796951) (lf 31339772796951)) (node (lf 103367511432038939215151126) (lf 1153051256106614792) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3162371)) (node (node (lf 972861642219094152) (lf 112160789856286) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 1564861) (lf 16845832248) (lf 1564861) (lf 1564861)) (node (lf 16980386013) (lf 1153022669743390742) (lf 16980386013) (lf 16980386013)) (lf 3424565)))) (node (node (node (node (lf 80273610948740) (lf 3162439) (lf 80273610948740) (lf 80273610948740)) (node (lf 8117414155484147122316) (lf 95668786282536) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 8389140541) (lf 828752501791981604) (lf 8389140541) (lf 8389140541)) (node (lf 1585320401457348696) (lf 130853024677926) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 110512261111941) (lf 6198808649475800924176) (lf 110512261111941) (lf 110512261111941)) (node (lf 3825541129) (lf 138550143057966) (lf 3825541129) (lf 3825541129)) (node (lf 15503777927) (lf 1130533262130511942) (lf 15503777927) (lf 15503777927)) (node (lf 7047028777) (lf 8781623047872106397734) (lf 7047028777) (lf 7047028777))) (node (node (lf 96217938911367) (lf 85772107743256) (lf 96217938911367) (lf 96217938911367)) (node (lf 4362444841) (lf 1130493675550572552) (lf 4362444841) (lf 4362444841)) (node (lf 16040681671) (lf 101164197019656) (lf 16040681671) (lf 16040681671)) (lf 2023543)) (node (node (lf 118207768879251) (lf 7084369465202851627036) (lf 118207768879251) (lf 118207768879251)) (node (lf 7010591510958326464662) (lf 1130534357884059662) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 5973401625) (lf 7305586271203111387150) (lf 5973401625) (lf 5973401625)) (lf 3244301))) (node (node (node (lf 10000375941) (lf 3473761) (lf 10000375941) (lf 10000375941)) (node (lf 10773348927599102173188) (lf 1376296) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 16980091037) (lf 882796796832153638) (lf 16980091037) (lf 16980091037)) (node (lf 1990885) (lf 135253084520516) (lf 1990885) (lf 1990885))) (node (node (lf 7453250302387237781643) (lf 7084306408210998558736) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1044928033423917192) (lf 138550545711156) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 128106595147973) (lf 140754334449752) (lf 128106595147973) (lf 128106595147973)) (node (lf 1941613) (lf 1153052358839484472) (lf 1941613) (lf 1941613))) (node (node (lf 1204243) (lf 7527082313574408159256) (lf 1204243) (lf 1204243)) (node (lf 16308953267) (lf 1098963530357309448) (lf 16308953267) (lf 16308953267)) (node (lf 1761491) (lf 7231871349203642138632) (lf 1761491) (lf 1761491)) (lf 7986683961)) (node (node (lf 7896026202252887867526) (lf 138548935098396) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 4362543157) (lf 1044920335634071572) (lf 4362543157) (lf 4362543157)) (node (lf 778315) (lf 1153012773601722382) (lf 778315) (lf 778315)) (lf 3391773))) (node (node (node (lf 4764917767) (lf 3244399) (lf 4764917767) (lf 4764917767)) (node (lf 10846928735012546469894) (lf 105564659515436) (lf 10846928735012546469894) (lf 10846928735012546469894)) (node (lf 1441187619047702584) (lf 891813891691561016) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 16443580645) (lf 135255768875116) (lf 16443580645) (lf 16443580645))) (node (node (lf 86321394720901) (lf 6641611572038928285712) (lf 86321394720901) (lf 86321394720901)) (node (lf 59926403915789) (lf 9298077853035035983936) (lf 59926403915789) (lf 59926403915789)) (node (lf 15638012041) (lf 140754334629998) (lf 15638012041) (lf 15638012041)) (node (lf 1135037413930401964) (lf 8781623065464292442182) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 10182836929063844724740) (lf 1245208) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 101716973625493) (lf 1130511268005314572) (lf 101716973625493) (lf 101716973625493)) (node (lf 16443285653) (lf 9076689871766028861448) (lf 16443285653) (lf 16443285653)) (lf 141304224653533)) (node (node (lf 10330573028832560988168) (lf 95668115193886) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 106115288604825) (lf 1130522263792844822) (lf 106115288604825) (lf 106115288604825)) (node (lf 1728667) (lf 135249863294996) (lf 1728667) (lf 1728667)) (lf 3211559))) (node (node (node (lf 79790579942186610048679940) (lf 3473789) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 2751782949) (lf 138550008840236) (lf 2751782949) (lf 2751782949)) (node (lf 13490495621) (lf 1130522266879852612) (lf 13490495621) (lf 13490495621)) (node (lf 7986798663) (lf 1153030367264423972) (lf 7986798663) (lf 7986798663))) (node (node (lf 25840603766799) (lf 7527136352371890192400) (lf 25840603766799) (lf 25840603766799)) (node (lf 7449600047) (lf 138552827412566) (lf 7449600047) (lf 7449600047)) (node (lf 15906480331) (lf 9076437670186895654920) (lf 15906480331) (lf 15906480331)) (node (lf 16309182643) (lf 1153052360986968152) (lf 16309182643) (lf 16309182643))) (node (node (lf 10537312389) (lf 6420241642551826022428) (lf 10537312389) (lf 10537312389)) (node (lf 65424633159703) (lf 10403037198) (lf 65424633159703) (lf 65424633159703)) (node (lf 119311441649815) (lf 1153055654153191432) (lf 119311441649815) (lf 119311441649815)) (lf 3227907)) (node (node (lf 972878684850651272) (lf 138549069316126) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 2056381) (lf 16845946950) (lf 2056381) (lf 2056381)) (node (lf 1810589) (lf 9076770944255903072278) (lf 1810589) (lf 1810589)) (lf 3506487)))) (node (node (node (node (lf 2483101701) (lf 3342663) (lf 2483101701) (lf 2483101701)) (node (lf 10551960982613777399830) (lf 98967321215016) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 4094009373) (lf 1130512369127571492) (lf 4094009373) (lf 4094009373)) (node (lf 193520556802136) (lf 108863999754296) (lf 193520556802136) (lf 193520556802136))) (node (node (lf 6198790635083801870468) (lf 7084252365015470014480) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 101716168335525) (lf 100067638165556) (lf 101716168335525) (lf 101716168335525)) (node (lf 57729259987013) (lf 1130537660177088582) (lf 57729259987013) (lf 57729259987013)) (node (lf 128108541542600) (lf 8781713119864653971494) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 6420178585566483398790) (lf 7084306412609045069848) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 11215908652483279650832) (lf 1130504670667014152) (lf 11215908652483279650832) (lf 11215908652483279650832)) (node (lf 16040648847) (lf 127552476479496) (lf 16040648847) (lf 16040648847)) (lf 135805189939383)) (node (node (lf 100615582834823) (lf 7527136358968959959068) (lf 100615582834823) (lf 100615582834823)) (node (lf 9076653869361651826838) (lf 1130538755930636302) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 5973286937) (lf 107761669537806) (lf 5973286937) (lf 5973286937)) (lf 3244303))) (node (node (node (lf 13221666949) (lf 3162467) (lf 13221666949) (lf 13221666949)) (node (lf 125905692598437) (lf 7527055302971760164908) (lf 125905692598437) (lf 125905692598437)) (node (lf 4362592287) (lf 972868789379727398) (lf 4362592287) (lf 4362592287)) (node (lf 133056612319460) (lf 134153707094086) (lf 133056612319460) (lf 133056612319460))) (node (node (lf 42333143965709) (lf 92368640737296) (lf 42333143965709) (lf 42333143965709)) (node (lf 10994736874783114616842) (lf 109963377180726) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 13490512009) (lf 1099005862830047336) (lf 13490512009) (lf 13490512009)) (node (lf 13429788191944845590572) (lf 8560181070686570725444) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 12013707411) (lf 105563317338136) (lf 12013707411) (lf 12013707411)) (node (lf 64325255864371) (lf 140747891343368) (lf 64325255864371) (lf 64325255864371)) (node (lf 14430134419) (lf 1153012773199069192) (lf 14430134419) (lf 14430134419)) (lf 7047159865)) (node (node (lf 13745439023113) (lf 6420223629252828135454) (lf 13745439023113) (lf 13745439023113)) (node (lf 4362543145) (lf 1130537656821645332) (lf 4362543145) (lf 4362543145)) (node (lf 104576584825608356753915930) (lf 8707754993589701623822) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3522845))) (node (node (node (lf 11208302727) (lf 3482023) (lf 11208302727) (lf 11208302727)) (node (lf 10847144912193109417990) (lf 7896107278036934131756) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 1153027620231151800) (lf 1130531062167699512) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 15906676933) (lf 135256305746036) (lf 15906676933) (lf 15906676933))) (node (node (lf 112711552868493) (lf 7895990169053459496976) (lf 112711552868493) (lf 112711552868493)) (node (lf 130304812884133) (lf 117660629778496) (lf 130304812884133) (lf 130304812884133)) (node (lf 1679563) (lf 76974940848136) (lf 1679563) (lf 1679563)) (node (lf 1648378493627318318) (lf 8707908146763358076998) (lf 1648378493627318318) (lf 1648378493627318318))) (node (node (lf 99516071190675) (lf 7379409283991684235292) (lf 99516071190675) (lf 99516071190675)) (node (lf 134702322458773) (lf 1130522263121756172) (lf 134702322458773) (lf 134702322458773)) (node (lf 1098997070428668052) (lf 8781623031379431981064) (lf 1098997070428668052) (lf 1098997070428668052)) (lf 9335178535360133824700)) (node (node (lf 101715094462601) (lf 100066161770526) (lf 101715094462601) (lf 101715094462601)) (node (lf 833265998702641304) (lf 1130534358420930582) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 6510321741) (lf 107762206408726) (lf 6510321741) (lf 6510321741)) (lf 3326247))) (node (node (node (lf 79791760605869320014209030) (lf 5756068777307456864272) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 3825541159) (lf 7379517380278345973806) (lf 3825541159) (lf 3825541159)) (node (lf 1026932878649892996) (lf 1071964473856475204) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 16577798375) (lf 1153051257985663012) (lf 16577798375) (lf 16577798375))) (node (node (lf 9961448974183116652550) (lf 7896107262643771342864) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 855780147877691534) (lf 2064508) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 13758931085) (lf 6124985639985762959368) (lf 13758931085) (lf 13758931085)) (node (lf 7852679221) (lf 9076897090125446414440) (lf 7852679221) (lf 7852679221))) (node (node (lf 1237015) (lf 7527046286976412385308) (lf 1237015) (lf 1237015)) (node (lf 101717107957911) (lf 1130494775464869902) (lf 101717107957911) (lf 101717107957911)) (node (lf 9076798002144061571270) (lf 101164465455116) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3350935)) (node (node (lf 1286299) (lf 6641602578033813061672) (lf 1286299) (lf 1286299)) (node (lf 2056383) (lf 15570264168) (lf 2056383) (lf 2056383)) (node (lf 1826911) (lf 91270471270436) (lf 1826911) (lf 1826911)) (lf 3522875))))))
set_option maxRecDepth 524288 in
private def p30989 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1f0a7f5cfeb101d41de0109056a0eb008423750738cf20ddc12e50718cf609727ddc6831f7541be179825aa0db0db42b28726a0d71e44834c801103e3be2833c6770ace1222832c5370b11418e7c088188b0f161c3ef5061905e1f7282fc6851ec2417631e86e6a0b73f54422505985ea096a82bc64f08dd161e400881f090d16162c285cb0b0d41562d38fb6a0a71bbc331863ea0a30ddc42c504f8cee15b4244504d80fa1e3e417878ea097078402e80a4873f1a2c0308498873b0e741fc839ea09300bc0969018a08f195c3525045836e06d4007810d0141410e3ec879f90c61e7a820c577093140fe007800b036140f600581b290b319bc02a825c8f5b04e40e0837104ba06443ed88590f5940ee15884d9014d0dae120817b06cf0dac1f88366a0731834246857e9eff01b47bf503782da17dc2ae4dcf8992196434f41b98372373c0e68e208373072c0e88dd0836b06e400981b4a06b40d481b8e070522388a81bc295053a380281acd1f1a2e0a4c68950338072092a818c3c3077e24d236dc13d02f91b5e36d86350dad40be3338252a05b17dc10845478a8e1772815c6af0dcd40a63778714a04f1bbc331871484530fd41f7860b04510e1e089801687030e1c1c0840ca04b11341cb5023827a06ca810c6350dcd08560ff82149097200442547718ee2211280fc02505ae08d210ac5f704294076057811ea03718342ee5019815e03b2394c7490ecd1c96392863b0e513d261008f490bb9405e0b2900ca02b1a34139501388923e42808c3f307f6118a3ffc3ed10161ffa807c71b127940362fb8f14a0170b9417682c301d53e2e2288f8aa0131c8c39083950b01401e1c68580a00b07fc10a5003815e03aa800c20503fe03aa7ffc2c3002d3f9e0268fe69ffb3c7c1eb817c9ff70dcc12e4ff98892117240bc7890ee31dc440b84869df319ec2434eb9807e1572756ceb90e761ce47564eb99d721cfc77c4ff780b21222430c04b00b23552382c65104721c143e7885910c13fd6197840c9d531cc43978ea89fe70fd420382e29fe33cc43c44fef854a1a2402f826e9fdb01ec3e5c7cb1fd721b43c547e790c61f9a7f4c69904b63cc442247e390d61f8a2a0c5410bb93f9e243807b1fcb205c43587889fc7303c3968c0a9fc30b0417f46f38c7e1d2c37985dc9fbf133434f4fdd8cfa1a827edc3c107622ae2438cf7904711e064388781106618627ecc41508ad219643a87410f071e0c4324fd78f923f5643588169fa73f4c70a82771c0d3f4e14782831bfd3f4602e80a09f9f19f434f4fcd8d1218fa7e5c7970f993f261a08649005208da059c2c10166047a079c7110eb503be077800d01e53cd62278f349f8f07f42218181043d3f1638687070c7d3f0e21086bd0ea53f0641c883b100d089e10082268ebb15bc41387c488cf17e43ae4465806619941ac82ab04a102a623383ef08c9029e054800b014d1dd628985808ee700243ba87729f7f02c427c80ec8f63219c3d84fbd8cb60a8c3514fbb87120a9c1384fb98c9208d26d4c5111b513ede29b85829f6b15d424c4fb38a8a154c2ee4fa1872a3e82743c33708193a0e74187331d0d3a6639f87351d313ec619783989f5f010400b4fad8a6e17727d5c5f30bb91e9643687a490ab21ac42a457b8a12143c2bd85dc9f532e5c5ca85dc9f4f3e8c4234fa58cce010423f4813905e204a7d1c86d0f953e8637787269f3f15dc25d84988fa715d4393477f8efe1f4a05bc205016d3e5e11e80168f8f144c28883048f0f1f1c30d878710791f067cb87c09f3b050c0d84f9b827a06c23dec5f10f793e6621982129f2f21f44184f9582ee059400b4f9382c205c400b4f9185820c12109c5f704253e3e2f9855a9f1b20a430d4f8b8c22080408e82289ef707fc7bd4f898d1e09ca7c3c42908c53e16408879790c61e5a3d3c8590f4d214643188509f071d243ae4f8190da203a7bfc68f04e13df63db883290533ca441948278f06209a3fbc82910761fda7b9c1ff1ee53dee2fd842904293de6409882f0fa13dde2138f569057203c436882a9e3317ec78c4f738bfa3dca7bac80f10da211a7b9c43704293dc6380841d0ea13dbe16083009edb19fc34f423f85821b3411f82e49ed7195c38a863b0d3d3da631987228d531aa439c873b1c411aa6711873d1c891a9e35386330d513d9e7128e490e7e39427b2c78510f13d8e05c86b71ead3d8634287229ebf109c22e4f4f88363d3a7aec3d708b93d6e1e98f1c9eb3038c10a4f5785820ba27aac7310e5e38827a9c749086a1b3c3af4f398e8e3ce27a8c72f0e5a39127a7c7470bd21c043a84f4d9e7a115a3f0c8050f6f21cc3db42bf8ee21f8415f4f4b847610b41714f49828a089a3f6c8730fd93d1e23d80169e8b0d2c7a04f43865e3d06160842d08193cfe0fd85e904153cf679488049e7710bc0b58f149e7317a43a84f3782e607da79ac2010336089a799c7c91e6321ac3ea48098f0e202241fc771107e18c2797c13d002d3cb610082289e5714dc2ae4f2990e621c2793c8031e4b21f43e04f2381720ba2790c3f107313c7e1e88f1d884a117278dc42d05c93c660ff80e70f7b10cc10a47858f0a1ef278bc4370bfa084e0ff816d04253c560ff82129e2707ec2f1841504153c460fe8603087e087a30fc09d03ed187630f85b30c393c3e35a84070bb9) (ReplayFast.packedGroup 6 0xcc02f915ea2eb196c12747e38c9e00ac3f151739f46211c34c501b8a6e406a8b8c02d0ca611bc1a0916f902a1dfc11b516d805a194c864516b80b219ec82c5169a23a1f228b3c28f095245828b2c53b028d458e3e787a702ad458632982351ef211ba8afc6830cb64576138826f04a23d0c127515b8cce094247fc8ff111a060c4555159884e11748abc3fb05d1455601a84cb0145454e333824ea2a301740ef809ea29f00cc125514d9f4608da3f1c7e308dd452e308822694430e841ce83711441452687690a2a28f00b423751458cde0a2412d47f58fea0dea8a1c6130ed54506025828921a93f0e33d805905ea3f0a7b8c2fd0d1209ca2a5c2fd1ee1150e2a58542a1a3015c8684fa18d1a3e8289fc3cd08b944f6223845e8b7f18642df8832a277014c83882f9213544e61978360a26f1aac37051358d1a09ba899c6390da142a634690a8a263112c231512f8b3a163c4a84f858c9602b401382d501963e14236512d88963c3a895c67d2253195435051278fba097a892c7b71e25448e1f99004a2430d6c2ac511f8bd6156a88ecfd51df1414e3579052a0c30fc41cb4ea984ba4184244462f90da1f643178ea8938b248451581831389446e323886c8eef1ddc07f5119806a445e32c847e9fbf0bcc7ef51158cfe1a92889c4291e2944460159056a21f113c111510d86e241a2736c331028d39a6154805f014539967348e6d050639923bbc79f0eed418e8318488a21711fc331855ca213182c112510780c23a0a882c4e3016d307e60e8c1f0bb9440e3088224a2031dec3ee50f3a146191c01590ed908e43267c0846e928b163c2ce8944a1570144179866f04b5428e3238698a10f418480f500980a640227e1cfc31df1411632f847ea087033400b50099df219ec1798fc29fd317c41084fdf81fe410c12d4fc3903e1f7c12d4e69853209fc7344f718d1209ba7b3c02b08dd00263d380089eb306cc0db844f1e1f18447964ea990ae1b8274cc68f09313a0e340849890fb1a3480445538972154a439c063208921b63378fe890d7190c87648679d323a0a42fc74d1e1d1aa63548f669087011c8644841809642aa41dc059214520e63968ea8905f1d1c7e140f38e9203ca416c6591fbd082e0fd820a843707f410d422183fa0882412c5fb1eb108360fd820c841307ec104421f83fa087a10ec1fd0439208e3a38f708ea31d1c3a847538e8e1d4a405c4a921e51efe40587be900320ec41c47b390761eca3bec8010ef91e4640087908ef720bc3bd481d905e20723d0c82f0f411e6641787989043217c41247fd90be20823d1c85f0f451fbe43387ee8b7f21cc2df477990e61de23fdc87310451fce43e87f2865b21b4196479590da1e523b7c86b0edd18c642186308fd7210431845bf905a16fa1f6c7fd07d91de63fd83ec865b1fac19640098ef200223bbc77700111dbe3b780088ef71dec004477d8efa0022816c1ff205941c60299086a07707ac81d501f80b241c27e4c64d203d3be602c8ef888cf1d24233429385263f227afc4491ebd3e7e0358f9e9f7b1a0c7de47bd83fe1ef20a3c203028d1be63a586f8841f07fc107421183fe084210bc1ff042d1ad63a686b48eb71d243ad422584020892115c2010455088e10082228ebf1d243af4f3988463ce285cc68b21713eee0348fba9f1301b47c44f538bf23d4a87fc4ff08fd43f620083fb073143ee29b857ea1f3064c00b42ed89ce1772173c2e707e60bb22a9c0350cc611fc2a9854510c543de25490cca1eb02b407f50f3805643327f4c2831fd143c62618575073d0d5632f83549e8711347a150ef80be0a9483e47df90021f7a876c2990d3143ae1be840ca1d31a143904fe985ea3fa22c3c66d0b0d439e3368770a0b7416c34c50e58ba61622871c38b21c31a341364555867a055a2a3c5550a8d437e17d825aa1bb191c83a50db824601ea86cc069072a405286bc66d090d435600e81cd00f9434e08a8016a1a315a424450cf87163dfa866c64708dd432e1c48f7ea19319bc85550c781621772862c6470cd61a62861c12900f541f6346907ca1831ac42ee484b8f22212c34c50bf90961e4285ecfeb00f942be0f290aea1773fc403b504180d641022a1c5430bb9147628e85dca17301ac2be84988f5b01543d650b78be61572427c86d109d218e26f85dc8f3721ac3cd485790c6215a85ac2d50c9613b484a50b38faa0c8a858c1e7215f00c405250ad8dc221763ef880110b91fe643e87f907d942ae140906ea1531bbc39050a78caa0202852c7911002207c24250a386e241c2850c1e700620282834c05920d241c22b1c1db0149157e2af85c30ac5419e02c9066a0d341a43ef509f8cae3f7284ec487213703fc3cf881aa10319fc350480f8ba617342bf47e3901e21b402c90808fab1f8c3ea50998cf601642c35097888e0e5c1f8845ca1071a0c15484d121051ea643587a8a117174c2bf43558076422a1a6c355069a1032833d06720c23fea835d06b00f9425635686c0a1271bd439150918aca1c92847c1390321410634084c1208142361bf840ca0c3418440e508b8a0a11fa7dac67f09823ed2844c6730dc1421e3398486a10b01342434385870a1032841c6590d49420640c8ef89ff719e47fd40818d5e1b5203fc07f0002020283fc2f50dc141f61c58270a0f719ec7f350798f6e)) (q (ReplayFast.packedGroup 6 0xb5459092fb186e09bc3418c790536282a97dc2f5050227f2856c03d006608141018faf003209d485682d525f62c845d6812925fa30dc17a867500960c8c3ea825aa5fb09d410282031f5e0a7c1518c5318f2072c33592fd10d642fc8fe52fd87fa100c24d84a7095e31c463a8f891d321a3c7cf857507354bee276864b216a4be642992e5902611c2856c2750d5a00cc5818c25169e0a8c5b0866b25bd309617a8675009642b412d4b65984a4b945b24c2585a20b5461252f7a5ee0be41798c46a5ef176c2e885c90bae2df497ac2f51f514bce10282010a4e047a978c43f08ad4bbe9778277051a2c62977cc1505022c52976c131023d4bae3368fe6a5d345cc7dc52e78406081400b52e585a62d32970c203040a4b8414d8b0325c700cc00b52e1840a080c335801725bf08141018faf16aa00cc01e8b03168a12b487952dd80fa48240268b4325b7144c5ac52d983060872079c5f5086203ca8f0c68f00da47821ecc17902da0f62126c35904994b5e063820ca5ab05cc1ea81f2a5a7197c32e85589e9b17847a68752a5a3178c91e52cf9ee600dc92d52cd834e06ac00b52cb8a6e16942ad52c986be4a82387c7090e1e18fa963c44f0c1e06b411352c5889e066c11152c38c1e067411252c18c1e067411352bf889e06a411152bd8bc64ab295dc5e3255a3df430c52b98bc64ab495bcf7d0c354ad63e0861ca567038c10b52b184424abe3e08618a547169c95150e58c1a439429052ad883e02f410652ab8c0627aa94ec4370eb549be2fe926ea4b717f494e426387e60fbc131925aa553037495352a18cca094a183c5fd25410c0e18383fb06054a9e0b6902ca50f10bc94352a584c20e72951c16d0ab54a860b5929ca53f03747b9529d886e3c5294dc0dd04214a062f79280a533178441152978a7e051a94ac4491eb94a4e01880a2a5231824947c5ad0c554a362148212a5170194135528989ce02da943c16b041d4a16330824ea4930524924528388923d6a940c7611f05417631d905ca4ff0d6c38a527d84c609a41ef527b8aa2490a93cc6f5027d0de61f38378a4ef1984126522d8bd648b2806c429201949d67df8542a4e7093433286610ebd49c606e8f7aa4df10dc7c1482f8bca20ba082c4e7020949b61349024a27f111c89f526b821e0bfa934c3cb08b9499e19483a70839033e06c80cea4cb1a0c34f40cf819e005a082c105016d498e19783648fdf17bc3ad47bd8be21ef478a803701a6057400b441d883a1fba930c66308fd497e344826ca4bb17c478a525b82120bfa434c80910d121d617482e30cc209423f7c3490fde21d43a8525987ae02240fa5257884617a435b8752a4ab08ec92892538eaa0b92928c23b06c5493e2139232a49b14dc2c0524b81b63dca924c6fb06c9491e0b98364a48b019400b52198c6e4862921c6090c5518564008614a4530aac91452418c163cd291fc58f0c3948f60a7820aa4773ca4411523988020b9291bc1791e2948d635e89b6a46711242315231830a0dea916c607245948be1eb80a8a45b168c315522b82160c12914c033014921de332824c8e8b21d43c18744904321dc41084f2a44f036c80252258f6e1eba911c65f24430b8c90fc2c50da148762ae8559243700fc82252198c7a1b4278ec447078a3c7290bc03d049548560bf87170735484e13082fea423196c1264ded888e0f342304d0d9bda343402c80571a1534366f68d3900aa34326f6c049009601346f64fe58096129433d807d1fca1222907c65323194836019824ea4170a2c8c65107898a441a904c047024e01da903c1cb23161f2c03f4f2f80c63cba902c67b04b5480e8c681291fd904fe09f833aa40301947b851ff803e04a47f691d6a3fb04a403f51fb8cfa196c35150bd8042074485e9056a3f3196c3504ea98aca0db475451f78cce131c87f454b80ca152a8fac7891e62210a8f1c01d23c547ce01c824ea3e30d0411847f78fee15ba8f7c28d0ca20d1403b91ed8f9608da8dcc03d2371451e3299146a3d7183c79651e9801609428f3c657054e3f728f2c49b0d3d478e255846ea3c3199c020915ca3bf01a41c48270a3bb00f4332835f04a1476e32390c8a3b3049c7f351d78c9246328eac4471eb5474e3bc880508ad474633684a7003e473e32491c4a39b006c7f351cb804201f28e4c6490cd645cc8c650db8036011c86d50cb853e432a8e3c577096a3a628e2c84b00f515ce28485718ae615c42ee5163a2c608da8e1c4b321fd470632c84c921fd46fe020915ea1ff00ec87f51bd8ca246328afc2a322bd46ee32c91988a3b146428e50598cea41628dcc2ad0cb646de1ab8250a36b19d442051af868646ba8d9c6570d3d46c6329846ca35f194411b51ad8682286a270c4e10d6946ae197839aa353205c03e51a7827a089a8d2c67504b5468e0ab87db8f4e1f6a352c659099a1a928d0cff104b5467e864807ca33b134c35344c18d02130435250c9a1921e2a8cdc6830d49466625b847ea32f1a3c1375195808e41c47f28078a327017c052519183c23f428c7c50d2035416e82d84869eeb11b47ba8698a30f01448c3518d804a0b4411a518b80560d0411b518980aa0dc412e5187815a04947ef51858cca09428c1c32f089a0e6a8c0c633049d45fe0b98f2aa2fb065c0a3517b85060bcc509517980ba077c0525177855e) (ReplayFast.packedGroup 6 0x46343e88813003219c441692df18e119c62e485d7191e12ac75c8c70800f0a34326918d0f9a1e5c33e812905aa006432b86710196001c8f292028ce3006433886e98cfa373a338c4ed0cae193433e869f051a126c25e9203009a31c2277c2f70cfa4b9c10185c90bae081427786710dd23ebc01e865b0d3e134c2ad48518b92175c2b046e985aa00641fa840705d2172460a804b10a21d7c61686e90cfa01c42ed85c910be373c283485f94ce373c380804302f62912428c2750252195c374867d1b9e1a7c60c849b0c9611b47f5807a8dd319f4374467189de0b5403883f5080e0ba433892ef141519c642f82f689df0bdc97383f5080e0ba433884ef10a2217e32d8fdc90a319f413782ef052e0e8409482d507ea100c51f878d213e1f9c1b1831f076e27fa277c67105ee19f409482d525ce0064151851516f602b4277878b0f2a032c374c4ed1b9e3062277c047052e006403d84ef241119c633882a3054e305a338c2f70cfa47e433846c189da3e12338cc1720fa30bc8ce91e718421cbc61642f787ea101c17485db0ba20ff42e484030bae217c17b83010ce209d4360828d05360a5c46786e9185232ec4288c62919f100c2eb8b4d16c22d4c428c65b0d0641f450346e98b92176c97385d10bae217c20383fd05ee0c0433882750d820a3414d829710a2141c182801907ea0ba409486e9119e13b453748cf85aa043c46646e98dd231e432590b509da1284426c853102611b2374c67305aa1ab434188cf182e314c32d864b216a18fc42686e9107d233e34184030bae3eec83e88cf0cb6281e31f824d0df1233e2e884810bae162460c8bc5185e13b42b68a6290a3100c2eb80411846233c60b46c18ce209d420383fd05ee0c042e485d10bb6175c42f92e708061b0442884690fd20a3c1458b2d163a233e341865920fa18fc37c84c9208d21463608b0305ee301435682ef164242d442688552112281a360c40707fa0bdc182810f25ce00cc5b285c90bb600d428383f5080e0ba41fe82f7060219c460281ff0ba2175c36087e916aa0a3c1458c7918a643bc7dd903b190e2f3463a85830ad6260453180bf119d1b0620383fd05ee4b9c0198b650b92176c01886ad0ce20c0417780190ba2175c3608b4d216a213442a86e10ce61f1c60f46c184ea17242eb828f05161b042768b6116a6135c341904720761572360c64b0d5a4be4360467185ee4b9c00c867110a21fa4169864d046a1f2442a8c25166600d463f4c2585de101c1fe86ad0dc219cc50380350f8e31c2503c40707fa1f1c5924851880e0bbc1fe830510a2281c3568a4d160642d442687c710aa42245924a4d80662f92503cb33006630a2428c64b00320b4c11a87c90f9a1f4442a88511026281c96f8b66940f1ab437090b50ce64b6a42dcfa30fc91fa63f48041006a2c523f4cb2100663062338c40707fa0bdc180830505de4b9c00c87e916ca19c432682350f921f3442a87e70646101c1fe82ef02522d9c3e386ad0dc219cc5ac47e9880e0ff417b8301060a0bbc97383f505d2176c10185c9040a3ebc28387e902522d9c97087c70d5a2d64339804d0dc2121c40e885a8fd300f410282031f5e0bbc00c8201184a281c52692e105aa0c8c3f287e9109e1e3c85a8077175a06f40df81cb179a314c976c389207d4b865aa84a125b5293610282031f5e01ec3c5878d1f021f9c19182d516aa2d1432591e320ae2d745b592e116c20a8c34184d3208d281e5b38c7f05aa13b4503824104c20a7c5228a4d074e318a612c20504063ebc02692db184a144c64c4c2585aa0c8c3f2884f216a29be2898c708ce300642ed85d10b92175c5b28b4d185204a419187e50fd2213c3c790b5183200fc5d38a6f0ce201da537c203040206f40e581bf182e2f141c481b085ef309417b8be4947f04a400c85db0ba217242eb8a3f00f647f4026804903a2307c5e29041184128fe09480190bb617442e485d709de482403b8b7b0ce301342898c1e89df072c0e881c5174e30845e2803f208230642508c1c85ef28fc61282f704ea4bbc146828f04de1a0c59642f7947e2c443388c25180a1ab45b2864d1f921f3442886c109de1f9c97d8a3f02520c8c17b812916ca0fd420382e911a204d410089d10a56144c2968bf514c229bc252908f8c064ac2338ca3f07ea101c17492e7184a30145b285c90ba2176c2eb885f00322d34581864d051a08d43e48f3125da19c45a7804b20b119c63568b4d0c9a006414682351f46211c3e8878f0f921ea41fa8403211e2d8434182a716a619c441f86e90c7e195c5b583631f6b0d0c52346718ce219cc5b68b591f6a144c5ae8b4303a24822847c66b0d32126c25684a7095e2d545ac8b5d007e471c74c8f89168a2d1c2b2836d009206fc84752ed87ea101c1748a0a947f28fc5a44a65840a08049764a3f8b92176c97380350a0e0fd420382e9184a30145b282050402299451f8fc90f9a21443f390b525f64bb45c252fb85f204941914a3f806a08141008c1909da28fc50382f90122047c5bd4a65806a299497e8c1894cb09d401a828f04ee29942768c79215a30da96fc4ed08e130966128c04a15b1a0c1374c258b92176c10282031f5e141c973803307ea101c17486ad215a4bec5818c25169e09bc334868316c20a6c96f4c258502309297dc2d525f64bf62768a64a5f7))) (q (q (ReplayFast.packedGroup 6 0x1f343f392fb160e144c59284a3093e2ca45908a5d007e2c2c2a68b3706d20d1452346c18366101c10183fd040a3ebc3608b0316662c8424f8b250a262c1c182812505f2232c13a8283232e2c62465c2050406005c0ff8a1511c2263411e8a41018e149c54746c1840a080c7d7829b095a129c5aa8c71002e144c01e8bad0252006c63f840703fe0ff41828b85015a011c17c8a15131a090453d84ef829a053c3b9878b00ed06ce2778b110536232c360801b0252333c0d992eb1ee106ce6678b1109de232c360820504063ebc00b803d02520a6c20383fd0a261f1c0d987890f1e3cc43d48849195a12ec82d8b95008e210c623868f1d323e7c2b28bdca0b7431454582f917092f765ca8bbd17ba210c09c81bf188e06441b68272995b32b48628c749f0b011c0248b8d1f3e2dca0d9c01b23fa436c03d81bd171a01240d98b729ee3006c10282031f5e0a6c64c8c711e8f431432390ec999f2c4427788cb0d82006c10282031f5e0a6c6678b9d0c8e14542888b892192436a667cb1109de232c3608129199d1b0610282031f5e2d745aa8f470d822d9a7a3c20504063ebc5aa80210c8e0a6c33590c51e8e21145ac8fd521091b06010851116b23dc43604b6d8cbe2db27b8c5151895232e588829b09de416c00d812921123dc44658f851841232e1fa840705c607fc28884bb119626a453080c70a4e2ba2844c66d009a321c03d8c210f1e212434c90a30c8a30642a68c2ca0b70a6c5ae8b4d0c92007c7a38b590cda013482d4f47853614445b388cb0cd6048434c90bf1e8d3ed60d98bcc9ee30a6c34985db0ba217242eb8c1f23fe472402580470092326461d8b8917a2152c7b8838905753e1614d91ff2392011c656851f17193d1e96e807b037a01245a3c1b3168d334e0948b48999f006c3604c87809a4742633c6472291232e28984bb080e0fd41fe8403060a312c45c88db25ee1a3c1398e991f3e15d41cd829f07960b8c47a830d1195312e0938129168530c602c886c984b02b4092913a978b014c84e4ba1851e475a277c007080e080c1fa8205178a13bc5818b210cbe3ebc1718b15051e472459986af0e722cdc59f87550da52e762888c70973300fc36d4b6d89fa0202277c29b0b16001c203820307ea081439f87390e6630947d782e316da13bc5b58c67185a47fc8e4804b008e333c6258b9907163dc25b6c29b16da30bc8ff91c9009a011c6698ca10a3e2e72277c20504063ebc14d8557190e31b45b78c31174213bc8eb4c878eaa321a5d0c203040206f40e381cd17420e340d84c87840608147a386d6984b17242eb8c531906322c6128c86978b162c00384690e7e1ce43998f8505362f127c2c5c90bae2c7459b8b3f1676309632e86ef0eaa49fc2ad4bc5a1ba3e0442390a3184a43747c08847218a1ccc234858b0b92175c336866f0ab22f142e885d7194230ec377887c984b00848ed4bc58a22144c5b390db17292d963578fcc94df156c10181ff0b92175c890817c94c7197c52241b3840608042bb81b294bb197c2638a4589fa11fa51fc7550ab127fe026829113fd281e14289ff83a201f24bfc5230d45233e32a84d30d3d233632c84cd233521463e580768fd313bc7e446c185364baa003c007180519c602481bf00ed001e97386c1000e175c2e482f7806a00c42ad40078d824b9c17b80070ce2006459488cd0a222c9446784ed0fd22c84326803f161621447d188470dd22cb4147866d09461a62467c00705ee4b9c1fa840705d219c436088cd0a222c9459482d50032233c3f48b21007e2c2c42887cd0f2e249c28a8b06924f02b409280ca919f176c2e48469093a141c52e48cda5ce0bdc00386710bb61724467846909da141c46648cf89361fa4590864d099212cc5968b25051e19b48b98fc8919b4b9c17b800707ea101c174867105aa14545838125026a2332360c3f5080e0ba497382f7000e1b0458848518c9a08b416a8fc9047209d4977828f068a1a245969047166d1b06338803517e217242ed80350a0e00c416a84ed0d8213b42e485db0a0e13542888a5d1762127c5db867d23662142360c4d50a222974360885f97ea127c5fe46c1806a00c4428867d208e07fc4bf803100660fd420180930562249c1b0814f148919c600c8b03006a00cc0188b5516ca2d343388b610d822142425c5c90bae156a360c67d09ae46ca338c64b051e3ee47d188470a222d6424f866d0d31001e5a482f725ce00641fa840705d204a400386710d8220b428a8b90905b0134321829b094e19b48e246c1809a04a416a8019015a20b43608c79008200fc6118bb7051a3f243e487cd0fa21dbc3cb878f0192052c03b46c182521284360482d8c860a6c253866d1096436a338c0190a2204a416a8c93053619c43c587d70fca0c8c177882d007e2ec428a8b892156482461d81bf03961a241398bd10712315a416c5db0b92141c97e8c708ce3190c2ed82030ba217242eb82051f023e8c7e48c1f1f5e31c427684ad08d913be3e8878f23f9001e277828d0c9a46343e8878f05ee4b9c00c8511000e480c86d804d0a2a2e22003c3f5000e0a34326918d0f923cc433e82d5080e0ba433884a1094a20b46e78c74905b19f442f882d1905217e026828d0cfa217c8ce82a7105a30dc33d906f0a2a2e1242fc3f5045a100c1b18fb5105a314a338c28d0c9a) (ReplayFast.packedGroup 6 0x95c07e81870edd3de632182890d313dc62f484230ea5334e7938456991f001c0058bfd095a12bc2538c7114ba323a63ac4ad095e31d2645c06d232d2f562ca818317a931765fe828317d130ce140829b1885305e5d0885b90b60c8a532d0bf10d5283e14b8c32940b0bd4859905890bf0e5c13f8371141d002600481568123071c2b48fe48087001c5a4812502522ddc02d8b10800f001c0218a45140a024404b92e68123010c101820525c6001c0218a4517e2010c0038a45140a09d40488b4914ca13a420383fd004e2f94168920f0f9a1e5c493885e94cb13a45f28bf1005a194c60b920e90bf2ddc53285150a260c04154885e9653117415f4091800e0fd4203804325ce00cc171809101022914502827507fa2d246028b29060a0c0428982a9199e3172594c03317ca0b445328b77024a0be45944c5d97fa2d245f291c918090246003865d0caa18d431983f5080e010c973803305c6291450280910b921b5c299875b0ec22d240488031006609d420383fd18ba1f1c7b88c8b14f132b66698cad093e12a46474f71806200cc13a840707fa0c04645c2a51915334e6388c79094631d2656ccad1925322e5fe8be517ea2e945f88bed093e45c262eca65057e04945bb4a4d80a23f7a522c65f006a132c5224a0599a60fd4203804325ce00cc1718019191631745268b4917e20b445d087cd0fa21f9c40990f717f21354502885f0a22144c60292fb16ed334e02192e70066322c1478be4999f217c5f84cad893a329a645cbfd18bb010c00385db080e17441fe865509ae1a8c33e86830d020c045328520982f3de42364bdd80664b9a5aacb6105a2308a592cb2516a92e765f2828b17d92dbe2ed85d10b92175c5ac82d1183d2d365f482f518092cee5c882f318852cde60a82f316f52ca6462809113f92c961688c189643101c1fe82050402047c28f8300963b21448f84b15850241ea586c6551f9d2c2e153912a960301ec7f890589477012c85d9058941304d445a49cb840607fc01e835703d205f20d9c29718b9010e0d98bfd080e0fd402182e3040a080c7d792e7047a00f48ce884a92ff2d3c6238c3b184a2df24bbc01b00422d5218fc68312ed010e51d80070086148c32a840707fa0c7c9328300907f2fc42508bf48c7b0fd41fe845c863f28ec00380430a461954979831f0d021a7a18fc5db0ba2148215fc8e111f207e618688d08087001c2e4804303f2175c18f84d30ab1010e1028203000e195436a8017003218e436b81f9008628ec20383fd0eaa0c7c24d84d3097a18f441f8301057e25dc4bf89cb1616334c5048b0096172d346148c1d02522c0e3398fe6960301ec03f804d03a2323a504cb6f0f163e8c5ee8c8a939725fc5a98c5718a6305c0268653240525fe1468297182d25de15386a0907f0814100852b023d18f618f84bd0ba228ec2ed8520863f001c126c6550daa18e434f41f98caa13f436a86391b9d010e51d8b331606001c32a840704060ff410281f90da61b5c31c8017063e010c58c83010cea4bcc58380ad024a01447ef827504fe4bbc1268b1c808728ec0038655160607e436b86d30c7208141018017063e148c35182050406001c32a86d3002e18f4151804302f61c52355cfcb01950c7e59086ab09d20c7c153897e863f20fc151831e907f2c7459b864f004e2c5490592e50fa11aae5908b370c9e2ccc20383fd0b92175c58c830125e62c1c028832b16322c54977918d1e6641620fccb2103f22cfc3aa85c90bae4b9c195c03d0ac10c7e1fa840324224b9c01e8364857f1a0c27741f99666195458a8b25173a13a436a86ab03f22c2c58a8b2505a20c7c15f8b3e863f17442eb82a720fa477c8ce8b3b161a160c594856b14110afe58e8755166e233c39e8b2883f32c5432982d116662c0420381f903fe0ff41008b1906024bbc17a8675241e272c4fe89770f921f3415980bf01763cc441f87e707420c7c15f8259065610fc20a91d2964b2c5433486830d022c649778b2505ea01649078c4b9e66096a5cecb9d1616483a5cec653004e1f4440991e508d928ee0038a3b18962e72650cca1094a128463a4ca198e212ac6474c9d803e006c5a64c4b8caa020433e85230d3d2f76146920e973b06cc5fe4b47807a4b2251dc1b314762ff2585c2750d4129e620383fd119528ee33e80070d5e0fd420382e30cc20ff435082a3119714543f2c2ff0dcd13be15186a08367001c203820307ea08140d984ef0d823ebc1718b6c8d83144436084ad094e2e72360cb25093e2c82277c1b30936001c20383f50d820b8c46584af095a129c2778b5d169a2d545ac801f09fa486c2898b450a9a312c5a18b6b008e47bc0de81bf168d13be5478c050a260a6c51d84ef18421f945c64a3b98321f945c244ef8a260a6c1fa840314ba13f401f854d06d213bc5d38b710fcb0b448eb885b25f513be20383fd0a260c14094801b053607fc3f282d116f602b402382f9131a031c2778a788fcb04a400d829b0fca1e547d18ba116f602b402382f9019228ec0a687728fcb04a400d878b0fca19c497d832316e6471c97b4a8f8252006c14d85db0ba217242eb8c1f18e2326464782d123ae297401f87cd0fa22ec42a687e70f1e327419186710e5a0bbc17a8bd11942436461d48cb87ea101c36082e30366001c2018b0316662c54168828f23ae)) (q (ReplayFast.packedGroup 6 0x3cc4424914516752c065be8b01009621b25aac12f164101fe13380fd1fda00dc03f812716aa144c5b84b558a22100c0938b010cd643ca5a7d16116f52d0e0938b7080ff03f41338fed006e191c20190ed00fe43142888bbc80ff100c13386472192191c876868f00f601fc02381cd1f0a147c8628b018bb617442e485d70a263ea2504c20118322eb43248c7f0cd61a6442388491f461e3c149807f0ce2314c0de92ed17991e6e82b8c29185e30b435786ef0cba3f3237ccc19175a19845ce82e104a60d5c15c426781fa099c37c80190042007c00e879a902f14145f8479b980607fc102850301e20b8460c8ba714ba308237ccc030df21e6c09091208f371be43cd8403180607fc1028503224204bc0788b89059a0b840238c1d00f61f2c7dc46f998061abc40b85030df1205e01c800b08060b3406c88171f463ee45f248178ee2206486b8bf48ee30814100804d0096011c61d8b8905fa047a37cc039006e00ec20181ff040203bc09086f90f1601ec03f804d009601240de8c711762307461d8bd10c8e481c9768c568df3100c6018fa30c5e2eb460c8649046e1b541a2865d190518be7c090cc84cf03f413381210806300c0ff862f009a19b437c8503224203bc00c8039059a30a47dc8fd7090d1be63368403180607fc37c8503200203bc00c803b00720b3460c864925d11be6336804d08061dc4862462f8806300c0ff8c990a06448484f80ef003200e463882cd183a43147d38fb884cf03f420182670df21e6c64c866b1e8e100c6018203040a31c401d80170c5e01148e7479b88064baa37ccc030406081400c80030042007c3cd862f2276491437c462f8bb607fc2e885c90bae081460f862f18e11e6e0ff820518fe18bc61446f983fe08145c28b7b0c5f141417080f084cf099c602866f0096100c17a862f20b1099e07e8403180607fc1028c3b190e305417080390a0603c207ec4031806001c021800b008a03f4133806500c61be4647879b102e2d3c61d8bc7003619b403d87890f1e3f5442490d11676297461f48178806001c13380650df2300c07e8c8f0f36205c4bb801b003a2d645b38b45186219142ab8b6a902f001c0228043080601ec3c48f31228a0bd4201866f00863f9c64c479b800e01140218b61188632ec00d8b008df31454133c0fd000e011402184031806099c37c8c9317122d64056881721b61e24798879b215630ec07f82ef05f2326460186610d5e41747e64817893612b44258c708df3001c022804308061be4253866d239a19b425384031686205c5044b258c8e11b237cc007008a002c021840318062d845c8801b164a01ec3c48f310df22f640348c43151f19ec42046f998062e445b0800700162c946128cbb008603f4038817f00de1a2437c82ef20551be6601800b164a0114201801b00f61e243cd90f484cf03f400380450086100c6018c9d151e01ec3c58fa304ce324c5b78fb91839099e37c80430806327460180fd151e4bac0038071056e099c0348043008a100c64e8c0301fa2a3c03d87891faa1e2c7d18c2316c22e445ec920f240630948278c790ca232ec6619053197d2a3e7f9800700162c946498b59095a12bc6388b6d151d2c9625384a50942329c52e8c7890872dec8388c288df3100c0218071026a22fa07ec071000e01b407e82b707fa019c20382ff008a002c2018c030a22283c37c8c43182a2d3c4218c36941f12cc53146f9800e011437c8cbb18522d9c63f8843895a47fa37ccc9d1fe6001c022804320b21f743c7807b141e0bec4fe8b25095a2d5207ec00700ce01b40358045008601c460186f9057214444e5840301fa210c5ca8b9116fa446c5c2484394121e243c78f3110922cec42191b519752cee6218c47218a30da4e5c4b3109503f62018c030936212c4bb8a0f01fa12b463a8c37179a272c4218bad0fba1e3c33840fd941e25dc5b08bd918862cec63c80ad095603f2507cb91095a2e1207ec0fd194e1e244e58671176d282686d8b48909713f47d246f9800e019c03684030df2144497b46f987fa001c033840700da0bfc02180711411100e60182751096458c6199149173a001c03681b384ea212c8b19149173a001c619806522c6176c2e885210d5e212c13a84030bae30cc34481b323be0a6c1468c9317222f64611804d024e19845ce800716c2002c00d80ad1f9a09441ab8359176e1be409c90e305de1dda0d9c29b0365212e13a919d22521a0c8b982750caa2e74003800b04a2212c5888a0f06b246e42eb85c90ab9283e1408a0ea25309d48944b9d80722e728b9c84b25de09d43419128984330842ab87391859458e4258b10a2932f9414a8bfc97db068c0f84bdd83b6027a5cec66105c2093a425cbed17d2017c4258bdd17392fb6425827f17d944862819000a1bb1a0c350412d825a001a425d0dd03d60794522884aa1bb437487bc00b005e001a86ed0dd0266001c043805f04ea1a9c62e50dd948a09d42e485d7014e135453750bf9fd6435285dc651068a458a260c2ad098142ce14082f3038a0dc49048ff104ad428e7998234a13f00ec27f9000a13b101c1fa81ff040a03ac077803905c942262508486a10b07fc10280e90a4e03c283dc13320b700bc0514fed8406081403680169fbf194c0168fed04693f2e32d84c09f5f09ec03d418786ae157207ec79b1e62) (ReplayFast.packedGroup 6 0x18140c1821e9617164430e4b038c222c060868f2c94f311349094a638336113c1cb4a0f88020fc411d82e4938b0c0418280af248925fe216923906c525de2f4820c91ff17ec80244678d9e119a46fc7870441236e05f820c919f177c30d48bd80720b8412948878cba2d92431c0210c8e467c33680210c8e165c831846e8dbf1ab436f48438096451241fc4bf20f5205e883860d098a44642f9853710c51b0632c84b7233201b474185d18be6137c80d440380ba04f40ed81b685fb080c1028266846f15d4392412d8eaa03f63148762810f0d1411b408589fa1b42040c647095221b203fc07f16220204042805b0259021660180fd010a0bf40308a45010d0bf687b82fc810f2fc45fc849d17e9021604090f701fa100c60182fd080e17441fe85d704020184043805f00ba021404182ff0b02284c4e28886810343dc601808105fb1b040034081810243dc07e8403180617442eb806100be0234045805b00ba160417e83fd080e0bfc10088b51106228c45e8183110d020620180fd102e001c02183fd00be101c02d82ff107e020403085d10bae01742c08c030402210c44388b9011223fa443cbc705e62dca421ca45195920fe03085d10bae01742c0820111b622d446f88a701122f544434081902e001c6018b0d00c2020240bd0f7107d19de329802d102d03f633b80fd00c243dc003883f8d82300a3f2c0a1014607ac15a40fd80fe2c4487b883f0fca03f4601840707fa291436082fd000e017c02d82ff1086016c5bb484380be333c5f4917b05e6021446d483f81fa2ff240bd057068a45ba3f2c4d50ced03f603f80fd09b22c4207ecc030caa49946018b0d0806101c1fe830101fa19dc02d92f70fca205c41f80850d4d20fe021840707ea231445a82af05c5205e02183f507fa0b34353808505622ca23f2cc0301fa002c33b86c18266448233bc07f162118b60168653046903f65808c028103176c2e8805b0a4101fe601808101fa1b0403f80d9107d0bf609091210085096e0338b2081fb300c03f865504b61a0407e425b97ea01fc17e825b003600745a289770a9e2d7464e91b916a6155c39e8b6a85fb096c00f8be51806020412d802103fe0814170881701e1096e026808100fe100c60181ff040a096c17e80d90a06448409780f102420b34170807b0f123f544218fdf170a41c463f44ef85462e7217ec25b180601fc32a86af05fa140c36842fd8102096c60182fd009a100c090807b0f163e8c6018fe70c5a421416682e1046a2f9217ec1ff040a03ac36780e884b7300c03f80070cee096c357867d05fa019453c42fd8cfa1abc20383fd0fca44ac1518ff30a46429a12dc04d0806010c03d87891faa3cc4601807f0caa096c17e86831fce18b43398b67240613bc4214677980601fc586804d0806010c03d87891e62195412d926505fb12044bf92f72409096e026804300f61e24798800700ca301482c8be881b3132453140818016001c01c80370076006403f84031806101c1fe86c104b61a0c04080d905fa0c1413782a70cee01344678a0f03962c0c03e87710f123f544214b0398fe2e140939194941f002c003803700322ef45a18b02919f318c5c0879b8ce647623b8c7a9039641343e8467798e22ec460e8b8918ae194c093920685fb07fc005800700761b04601807f04b60364097850301de0b3401c801908062f948b08bf081b31a0c00580070076233c650408180fe096c34186c10016001c01d8c03119e3284601807f04b61a0c005800720560bf43608655119e140c04080d90ee20b345858039006e00ec00c840316aa1e2c7d18677175a30648f88c528cef300c03f825b0d06002c003902b05fa1b0432a8503010203643b882cd0dba00e401d8019080619dc0938b4e8cef100c33b8fdf183919de2018c0300f63f9c3c5862d0cee3e047d182350f36306212dc25b0d82300c03f84031676002c003803b186e30ec2508019188e283c33991d916f9096e360800b000e00ec03f8403180609540258b3719422cec50792f716aa1e24798905904b619ec64c4b558016001c01b801900f601f40938b43039a2e3259dc6af0cfa29e259bc2550d82300c03f800b1603176c2e888cf0cfa1484507c40707fa0c040038205040204bc08f46c180fe1a043608c029413194c90347a98ca6462a37cc6810d83195407ec4bd0d3d01fe03884031806101c0ff83fd01fa01fc24d835517fa129c2568c750a0631c437c800b003200dc01c86c1175a306463f8513060a19245c28047024e0be44c68a0900ee28ec3c58789186e3e8c3d4868f1d323e2411b8f9f0aca0db40a68191179928260de81bf1f691be62018c0303fe08147f6912101e230dc09782cd05c219bc5c28c191082007c7998fb884cf00e400b407f97fa03f40388c0304ce01fc00c8021003e00747f68b370df101fe133851101fa099c03f8403141e3fb401d80370072282409385131709283e07e826700fe283c2018c03166e30dc5aa804b170a049c580807a966f197c8e14b01a5ee2cea507cc030a06100c005804500da019c8008121141e01ec61b91f5170901fe13380fd0806300c0ff820508d201fc580800b008a019c2818511224203c409082cd05c201ec7ef8b3716752c06133851100fe191c234826701fa100c5aa92f71602011c59d8b59824e01ea59dc7890f1e)))) (q (q (q (ReplayFast.packedGroup 6 0x2d7a3d9c3cb01511df601992a082a31ecc3f8414d829a05443be532984d20bfa1c7c38f05fd4c9e19a840ca64b196c12853238cb60b9a990c1a320ab183482a5315a62a3d3a98fc43b08ad3d8e21185e90f6e3ca47b14c878886321a98ec70118fd4c6e31987149ec725dc7b18752a6331edc105515b8082456a98bc6570e294c5643c8785185d4c4e17482e5262300e48c2530f897e1602986c039006e0d82985c521091a14ca358c6b10a414c26008800b01d93aee3928eba9f1f11ec0bd8f8ea60f17cc28385d30ac147ce21791f2a60b4bb40198360a3e705ac8f99286a60701d468e5301a07e3f4297fc4251ff115be2da856ea20b0b1c06a91049e7f108c79f8b2912ed4bf63d887c4a5f3169429b84731f1d4bde1639288a5e7139480d52ed86c24b2412752eb8cc21b4a974c26506054b9637186e50c7d4b8e29b85a50be611cc2ac41a98352069400b52e1a46e01a417f4f4d8e963d3291bd23706093eb62f98faca5bf347c68a827d1a2541de2fd842f20ed48c638d9230a5bb14dc2b0855d0b4a0d5296dc53f0bb943e6217817521f145063089140a5b31f1496bc7b103a947ce96491f306c14b261b0866506c9324e1978c92a5471ec40ea929d8292496a947c2b50576017c139528180c606c293fc3c300e60762936c44b1e5949963458722a4a3184479a506f8d1a1c8a63fd06f18fd49262258f5aa48b17542e3855aa337466c68b8e0d0512388a3f0c7e108ad1d76302875ca44b48940ec523da03a002c80152398332440a91bc6e504e20bfa901c19f24d932fe216835f05c2085a2e4c749085a32fc17285c906b21d7a1a5c42d0696480a913d0d30dcd466633f91990e45082605f8208a427108c46d5211870e440a905c4231e7d481e3b180a8a40b0cbc1cb4f9f88463e7a901c2db081947fe11380631e5947d6216817501c2083a8f8cb1f05322cba8f7c5c10b8a14828f3c4df0a41476e02e81b0a3af02cc80e82e8a3a7100417151d18ece39328e7c02f014145868b08d3ea39b1a34032826ea393016c8e2809ea38f19fc39151c5801a047a8dac4d70d4d46c681f805d013d467e8cf8291050a37fa8cfcd1504f2344a8cdd19b050e0a1468f519b9c2a0a7468a51998c6e1a828cbc34f081946563b1846094c7066c8ca8a62a2371844113911b1e5946561cd868d04de0194111497f848e25fa8c5c30505fe1a248bdc05f04e145ce15d82b500be4052641c5fb19053d062288f40995b17dc656516fa1c6497c7c4826b2516459e03490e4a2c743847c4826b00d216128b0cd3504fa35aa8a9c43b0752115a7cfcf3f1e7205247cf5149882e1d428a2c729182545061c38f2ca27717d43af51298ed638a2890c60d17192fb61e48beca237064c1c346b585921ad288cc3c9065e2d82887c76b01e543e61208360989717d42188c4aa1ef1c447a950f5882a236a625c7110ebd056e02a8c4a82ab06842488584800b056c0028154a1e7170c2e98506a1b73d944bb50d38e9a0b1420650cd833243e2864c05b01453e860738fa0a167064c8b2438782320e1a855c1f703e2017405150378b4e14dc81b50898bd21d4a842c445044141f608d90d2822f080c1988f408223045c088507782ea4aca64cc0f7088a3262837cf651e71414e37d8740a09f10fc1e08cd3161941361b38bad0abd40be0b98366a0574b341135025830a0752800c40107e60d8a088c111002d3fce0af80169f6b089c7a481b69f5310b40bc85f7042e0b841b346b589ca1ad27d0c5fb042d3e7e37d83689f0b019483e4f7984760ada7a6c33308191c9e31b86330e4d0bae17583689e8f1034162863e997f10b465f4f458bf6140c8024ead80be09aa755c2c1085a01fc7a282e29d3311cc2d7855e998730447a14cbf85ca32ee1a5840c995b05e410b4b6d8bee2db2653c5390ab1328616284e0993b202422b4c998c0a0882649c44f0819323e0bf81f097a310bc5e84c87831e181410f4c83885a05e4073821698ff17a495642eb88020baa63cc23b057531d6146920298e300a48f74863893e218a51dc2811475318e02590b298af19bc7bc4c53882e3d32503c04b140d27fe25289fe988f0a3c8ff4c43805a459a360cfed0d81021e328808683f30c540fc4c3f809a422261dc537254530de30292d88ce300743384c2f883648f2616c42d24a130a62579140984700a48f84c21851e472260fc295190d25162cc8944983301448374b81883e2e024bbc42312ed20fe030883e982b00b48d84be580b248125ecc4ab20ed2f56219922697a317dc91b4bcd8af23e825e3c06b238d2ef614190aa976f19cc17c86de97633ab439687350e663aaa412c1ff10492d763088b5c917b198445e4bad8082454a5d3c42b25012e562fe929c9723134488c4b8d80da3a625c4c041205d2e1622592c09703179c96b4b7d8c164a3a5bdc5e708ae1f8496b4b738bc6106c2ce86191efa4b425b8cfa506aa0b8a5b7d005259e03b25b6cf15200a02bc7ca4b6b82ee085a5b3c4230bd21edc794820b24923ce25b0c43102e61c441b24b5f84c2409246dc5e711b52d76228811d04551ef621987bc96ab180c2c7818f0ade3c442da92ae96a710b40ff80db1e86171c10b4b4f83023c425a2c6010bc618625a1cb5f16ba177259dc1ad221d1d763ae821e966f10bc1094b29815a2c860118008961b) (ReplayFast.packedGroup 6 0x89a7d5c4df1f554f9e010864b08dd21c63298870847300a43288238a7cb135483d4153838204e40158152a6230d64988456380ba00c42b153e39832249c3cb87d88fab1f5419053e186da3cc480f53df80b60282861c01b0502430a7d7c01f1f5d3fde025828100f5383633d8ff6909b13b4013884d216938067008e0d04f6345a9eec02d04714f6e2148214a0b7174c2e2855881d303a482d487190e211c29ecc0df05cd4f5e2ce861c9f43112c7d053d58302110c9bd53d38ec21d6a795c5eb0b463caa175c42d04760baa860d2d30da21d348605079a0f2087a9e8c42b0ec2118a903c3d3240d491e19783c9248d4f3e4329148a657109c89f46c38d86115a97bc5e31141231610085d08d87231440344e18d861382364c6c90e1a1d7a976c411265547a6300858f0c3109b6136826b0c6647a2104c5e70411218e026886293ff007c4ff52d1882a4bb23f8c3cf0fe142ce0b090b296fb17ac5be40878052021a18fc657063d1b8e20d92d0822b045497b46b58dc61ad21fac40700fe1adc1fa82e8a4ab10b492a4a2182fe28825aac71b16a91f8620a87e08673080c19c497f8cae25fa9e6c577277d370e21e843b150936d64ea8db505ea370a9e5c4210ea14f2620f820ca5db107c97640f18022002c07847e18fc208328bec15f22f94f1e301860113e94f162a683648b7703dc2dd53c38c0622c27b2cf65105d2c3621f8b0ca04701a481153c18f6e25dc05c842d05d210045b34f2396ce25dc2008f229fb310fc7ec508581ee4212229c45308194dd630685808b97172c9ba53bf80d61262074c011001603a23e0c7c10c354ef6347863e9af3180c95b4cdf99be339c0948d788e2715742ad8713277700ec23f4d5b8b3a16644a44d45916e0f0444149bd914635144de8d5aa77318cc24c53b7883e082a9dac4310ebd4ece1878a5aa7630c549d7c31b14854eb6506831b11814eae18b831d11a94ea61fc83ef06c5422e8458520a74f280c95d896ea74b17f43af53878e7e3002976c42314b147c6007833102ce4bb2656c42f195922362cc859d1119324e1008c9296f7107c5bd4ec5a3e20a5c14d8c5e9d7b105410648a391463b142508ed2937b127c6a648a3894e12b475e47f98ff2228c18e9386914726f445153a38d6e01fa9d0cb81273f1edc419861ca40b068c9024b6f8bfa3dcc0578b6ea73b0f443b3539b934e2b6405f88fc9bef1c6c6fb539988621c3c3af5397a6fe4bc29cad24d21b215fa9c9c44526f54d461ea817326a145f629d917ca72302fc4ad538f8c061e1c10e520d8cc248328bec33122f94e3630192af04394e2e01a847ea7134c3407549ad8bc2178c2ef89aca70f229418b87f8920f17842ef8906a70b2eb42ad835f0ab14e0e006800b023d3d1e2168f469fe71edc5c049c180623fcc05243af875e0efc1d589c099bf049c0928cdea7034274003537f882a104c20b8984a6fb018401980a28f831f0410f537b8c064abc10f4961818202f44b04cbb806643221a9c35319754de652588ed2576265a490c59d0b3224829b9c40107e60da274bc19d0b56160270bc06300ca48124dec31b137928f62f09148916b14dc80d85090b010c2e45a830a942317842ef8ad693fb0be41798e16861727f49b9830b140527f651e8a11063223624eac2f905e63a5a45ac9fd1169270e4ea89c3062a0c744df49d5914e22a418888a29387275418989c291ff037447f49db8c0610fc46f47f99386273418c88a88b77111484743af93860ebc4ed45b9900616e42dd87f886170c2c18788b6a563180c21f92b0a6eb174c29048c59002187245ad375118a0c5c45a49fd86360c5418e89fc8e8716743a153778826105c4695375861a0c44459537386260c2c4645371821a4b0a9b7c44f16054db62238462a0433f7433e9020a113108c3db8f2912ee422405c934aa6d7165c0c192d916192f562fb8bd4960318442258b00a4d70984935437d881a0df417f53698762075a9b3c6650e2930ee2fb8c3a8ee300843b851c580b64714050536380d209ca940d36325010e4e0708169041d050e1c98142a6c70054009811e8287050c97e424187aa090404982b2a5fb1bd419d4ead84d63ab403481eca05717ec0b493628fe306543f84fa18c1e40aa10dc4331f41074e0e992fd04354d56219935496d717dc21980e116d54d960348f9ca297112c8a5536381c608429b0c1ad16b94d7e20b8752a6bb14f42ee535b8bee406a91cc3872472005a379c68b0de51de638b874088330af420c8778a6b317944115357885244c2947c4d521410d263198661251d05460a88348a6171834985535582da3e829a9c6110bf6209426f8f492281119e21a8466a69308f49a453518b5e187a9a7c43508194d3633086d0a6971adc17350258b2e4092378c6f10e294d2607282e28def1bdc29f833aa0ab05fc82a534787464c7a989c4350d9e4c4c7a95345866e0e629a1c4bf01410ce63a5833908194d0600a800f01d54cfe00a80ea823b0b0408e8a78a4d3111c934533d876a1f84617533b847a03941735339805e03aa7aec44b1eb94c562f49314a66f060c0ea477d856a1df415c53358dde1c8a381c4470796117a37fc6ff0e0618c2999c6810c7d4cc630883ef1e594cbe02c910117c94cb66098c110ba12d7e53c840116bd4b5e96b87b8a6570edc22b47f1866a)) (q (ReplayFast.packedGroup 6 0xdd668683ff080a0e5c540837511f310241ff8301187a2dd464d437588120ffc18088f917920dd42b68ac291f33fec1b987dd103a23e45418bde950310241ff8301080a0e5c61a8bcb18b231941bb856d1501313664684a116812f8624782b914ff196c3a6874b0c7d219e1fb83ff0e9211743b247ad8f5a2cac64884a118ed1eb63d68b23094a31ca3d6c49d09562c9a261c74b238d123e13a874b07fe101415082ab091e130c433839714fe49943d6840507fe0e5c2e785d5177f16043924b9f98b6128c62c47ad80660fdc20290f1173e199c2a6854f06ca094c8788b9f0a9e1534a04840507fe0e5c24d840907ee1c942b287ad18c21adc2be47ad8e7631345df87ad17c12e7ea04840507fe0e5c5cf849f179e30e462a873b0e4a32142b287ad17c715445d74b9fa81210141ff839718b230f45e987250aca1eb45d9873b0aa2327a540c2f5150129fe26182ab17de1cd4607492d98de1cd466e4867891e126c15582a100660ffc202892d21720e6443381e10aee29fa5c1c40907fe0c042028399191230e462a8c8116eb0dcc541c2f51505219e155848f093624b485c84c310ce24b4247849b055642e4a0184c2925b0aac24784c3125a19163228bf6925b126c0198b752322153c4964b7597e6127c5fb4a7fa32206d42e783ff02623cb2496c49b006610241fb84050cce11fc2a6836504a6037c439ca4505d1219e66b8c5a8e571cac24f84a318ed1cae64884a918e519162518bfa8afb43fc17444c3855e3002247c2ab05420abc13a83ff080a503c798864518be31143958bdb10ce32542be90f1098633141cc848f2799219e32282af281e0a8488e8c448afb19141578275281e3cc41558c5f054231143958bdb0e96219c5c982f300a2306412b8ffb0cd20db42be8cc490cf0abc15082ab0c8a500413a940f1e62317c622874d0bb2102c2e785c70a3e32f433a82f504b2219c1b986f31989219e2e385d514fd1cae02a883b06e2416464a8257125a32f2322d40f1faa3cc415582a104ea0ffc2028645072e219c3378bbd10e61cac02a918920b22e0c6328c5b21a2147c62c472b8e96173c2ea8bcb16ea2e7c5f1851317a6160402c872b20b21a145ef4b9f97ae0dcc8338c4e90e72ef4337887317962dd45cf8be306e6407c627c25917a60bd428f8bde973f43c477c8bd290e719bc8c4905118d643c477c8c5890cf0a845f5464584ea0a841558645108e3e0443386690cde313ca04486784ea0aaca078f310e96219c4398bbd04ba0db45cf94050d1615f62be872aa80b3f5413a8f3120b209741b694050e96501c39586851df2326aa03c5650af2122439f8c90a80b1d2c63286850e5615942be848918b12e7e13a940f1e6241641558b9f1706319428f911d18b12e7e13a940f1e6241647ea8ffb173e335428f8ef9194521ce43382a1281e3f544398487187921ce15082ab186a21cca024c4f880a0ffc15082ab10e60e643a6874b0b8e1754a06863f1872199462691111752100c2bb855890e712fc85c486784ea0a84155940f0c8a211c7c08f310e9a17643a5840b0b9e171c000886710e61a2c2be86f3281a1cac332836d189e30e482b8c4c989f2ef412c82f5189e2e1c82b8b9a989f145460348738542313a433c2a10556219c439940500b21cd46514c4f97ee01645f5487398b2016461a486785420aac627940707fe10141cc887310ce21cca09941118d5504e43983730e7e32caa03cc4f05420aaca078f3117d62ef45cf83731705313e15082ab281e3cc46279407177a2e7c39a8b82989f0a8413a940f1e62313c12c8bea989f0a84a098c4f05ea147c66a5413880a0ffc15082ab073221cca08c7350e66316a439c4c30aee0784439540f908a0aac15082af04ea1914600540d8e9a1d2c333863e94ff19942ac492d85e6147c5c9448f988a0dcc20483ff0d0e0c0465e82f514fe123c04e84c3150224b4654856b039e2f6c2018bb8a803311462f874d081217643a5840b0b9e0ffc2e384050cce12e4379863f198a0e643438373060232f417a8a7e8c8b1d342ec840b0b9e171c3228cd90cce1bcca004cd98e9a10241ff8cd918aa431463286870f8e1b9a66cc74d0bb21d2c20585cf0b8e3364379863f0d0e503439a8c88a81b431439a8cd4a817332c8628c7c99b319843328cd90cde1cec6264cd990d61cec666464588120ffc3228cd90a2a0bfa66cd40919b2316461a851520122e0aa04c66d0cde30f266cc74d19b21a143734cd98e7621ac39a8e5719b21cfc659812d19b9501e61a94058e6a313aa00d40128071cfc3998c6aa803500462d8c6b0a9a1cb463454018e7631266248cd78e6a32ca624c54d0e6a3362322c64518b2326c862873b0e7e31cc64f854d19211916336864518ca21ac39d8ccb19a21cfc657812d19ad191633690c50d3219146248fc3187131267e18c4898c329146304c49986a313439f854d18812e5e6248b8b16fe30c45cb4c499faa3cc45de8c4920e230f29ffc6470c8a32129fec67b04ee3064799862ca7a710ac9e953fb80be0a9405153f985a608d29fbc05f00660a8405153f58c4a15c29f9c6631e55241635e8904a7e319f434482b6869f0d3c09f48f980ae15b424548d191a222fc18b88f89bff4b7c14a82891bfd4fbe5c6850920350e3e200838ea7db3f0498f53eb87564c7a9f4c60b0896) (ReplayFast.packedGroup 6 0x18fc1238f5b06150cae24d80850066028c20485d9065641ec09880b686570214019849b014a06f405183090e9a10242ec874b07ee173c1ff85c7080a175400b813711f241ec09889cb067a27040a381df032a4c14964923705d218fc7568a450e5619946488ca9168631dc5c78c5b188219f44ea8027015a0caa332c665187a2d6c5c58bb300a22ca2332c49d16ae2e1c61c8baf18aa008c05682f3065709fc997430989360c24332832b010a00cc03080a526fa10242ec83ff080a175441f851102620c1405b8c8b002e272c4e0917d028e0e7c0ef85271f4a2e0a4e5c08508120fdc12582510cc20ba247cd04b2162051a332c309090e199463d8487010a23e45d64665861212bc0428665175a272c39a872d17c22da453f8cb09397173c2e3874d0bb2102c33386f3010a2eb453f8cb28ccb1d2c63b863117363222318c7350e5a31545b48c848b0f1cb4668432b86122c8c24d8085175a199c20483f7139615f2184c74d0e960cac31f84970e961d34195863f0d0e2dd45e684a9095a126c042840907fe161c58d8b350a260c2458482fb0506285a2c3c74b0e9a18fc3438b75010a102420285d500664df412782cd0b0e412c8588147002e041606781048b0f04846578131171e3104141805114090cae5e684a9095a126c33286610c8e144c195804500d601b40308b0f16362cac5988b39161219bc2888b350d5a0bec3188587167918c637583770c6215d63ef825e8657199423485c70baa0cac31984990a2619943308bdf16562ce42ba872d16792f7e04284090bb20fdc41f80a5016e0ba400b917d04952f362438c0090b30cf405281bd08121764098813317262d8c05b8051002e270409b8b291771121e32d8cd6810b121c042829f05462dd43328c0110b2302a5e0cc690e72316a243c48717ed2dd63a6874b2779123e3a6874925d61b4417084e9160a009c5924487890e123c042829f10ce2d02243c487010a0a8c6004a8387ee0ffc314845d0e5121ae852807c890f0214243940d0d1a21ac39d873f189121ae0428487281a1a3414f8be118d5121e042829f17be2a0c042829f090e21ac4338cda90d70134042827510d60d7c5ba8a810f162e8e7c08c8096eb218c0e581c5176a2e8c5e68735178121ae3a5874926cd121e5418c85090e07440e58be318ed121e5418c85094e19b40268275090e207c40e8791109201f48fe886b003a2d5c63e8baf06be22f2541c085053e216639d8bde8b0f1d2c5cd4085810a2faa11bc74b24c9036624f9110810b161c4228f31091e03640428b7504ea2da459c872d0e722cf4595823706da0e3442c8b0e846f1d2c11b8f61164e45ac59a4587891e03640428b750e92161c5918b6916721ce45958b410c524e746624587891e03640428b750b0e2ce439c8b2b0e961cb459e8b411506127c5938b9b8d1615d43904a8384ea1d2c3a490c5166a1d941e58f608b0f2da406c408596ea021454184a70096161a541c0851e6221143eb8f8116ea03645418c4d16d24ffc5cd8c850e7231da640c647173531363a58749196e31344e58c9f0e723242626cc4d093612cc62b8c96989b199c20483f70b8e175487f855d05d23132541cb7501b22da45418667281a320428886851947327c3968ca2990310241ff830119ba0bd454c4a8381b22da404287d71f022dd49ff8a83173712b483a4a838e9231cc642872d191a3224314823707961d9a042c04b16ea036413a8085095e12b42538a8316d23204121804b177a416466e8511173533763a685d90816173c2e38cd119361bcc3968cd4990341646628c730a223202662cb8914ff010420483f714fd2a0e82c8a82810b03643a58749196e302c5ba8085009633744238f8127fe09d482c866f04ba0db43969075198933769ff82750cde1a62662c74b19123d846404b698e961d2465b46918f123f548488e0c810b09d4025905916ea2ef4a068085108a21243c790c30d221a1c5b48b9b8a2a2e2a5b4cb750096439c04246918cce2da48e1911d1935021613a804b20b25034333804116ea0364156848f0e9a1d2c3a48c57010a1a146658a5d09fa32bc36c87391ef24d9c668408598ae012c82c8bbd281a199c3a687490d221a1c5cd80851cad1a46a0686911396332a5cdc72d281a1d2c3a486910a2a2e6c65bc35926cd31361ab8b8896eb03641568c0094ff47dc52e82e891f3199c47c91c316c523e620483f70172272c17443758e961c84391856506da2dd206cccc518020dd45f7848f07fe101453f867f0d3619f41cc80d907ee0ffc433845f157e0eac56840d9880a0ffc1cc865b19ae313406c88f9194503662528867008210241fb8405196e153c2a680d923820d941748b88989b219c6268ca496eb421c7064375998a2fbc1ba848f165e196c5ba940d19b92dd658d840907fe101433f867d07322cf41808b751669337666b8b2716361d2c66e8b3d1d521eb42bc87209d5319ec02c82750e961c84754872299bb2c9c58d827506e647948344cd78e9a1d2c9994cc5891e1a4c15c4c658e9a176420585cf0b8e32243798c7298c307440e58bb4989f1a1459a4be18e5a50442a68c6897bf219c63740fd8e9203f4a084bcb89da11b2541cc9118ee32bc343940c950312b48e54375880a0ffc1cb848f04ea173c2ea82b909862f84334867d0d0216241ba886719b9))) (q (q (ReplayFast.packedGroup 6 0x199c5d6840907ee15f400080fd053a02148ad835923ba50340c384cb099212cc12880010992161c14e87490ec6121a2c3c085030e00048ad80fd23ba0d6414e85251f4a12cc26484cb281a4e1c128cbab18be2c7c62c94030d1a30d4614828904a1121e39f8cc8853b02140008bad0b0e021407e91dd090e2ed4000915b06b2316ca068669030e3e9426584c909662cac6548c9118c2007414e804d2351161e20483f709fe13f417440fd810a000424380fd0cce284c2e385d50ab903f624380010c62132407e8bc118bd03f600086310992121c07e84870b0d03f639d80fd1961161e2c38cc08c63021400083f70cce2eb4204857d909615f22c3c73d1951121e42f80008817326c66a8567195d0cae309876284a31e249f08690849f012c1408a04804f07ac0524001925a0004013405780ba2f72013c0270a22301a013c05717ed000601386b7010a0944000803300c212fc9be81310cca2f7c9dc824e8003094433580270c86061c042840907fe0004591829b0d322114798832b138230e2195c2f51085000612880270c86061c042884d0656102c5829311167200047c08847218a11b4396830b167900060c3808520ae1cb40008b3d10da433c58d440b830e0a6c86288471f024f9a195c027030e190c42682510d26021476290c5108a2154195840b05de0bd46458b50881719ac36f80268657061c3498ec5218a211442a82510cd6009c356808506561b8417782f519162c6a195c085030e009c86280210dba0944424878f081622fc093884510aa19ac356840907fe1b8428987c705ea0caa205c40907fe04840978ff700f60c14023832b99162dfa128c0270dba190c02b818718e621345ad8251218a211c4228f8106564f9c593432b80ae31cc0138643030e021419593e519221f8c40591dd17650cae02d805f172d094602b829905060a6c62c8c3d06562c9a013c05704a231cc0138c96865743bc2328ca2804f02142058b27241a0b345ce8b5b004e0cac64a81870e9223e42748b2510221e5c4938b8b026232ec29787631949102e0428b9d16b6009c1958c950cc2061c3a5829b0252102c8628c9b11f22d942748c3d164a3fac7fb440b8c8e02145ce8b5b004e061c876432b810a2e745ad8661030e1d343a4832b09d24bac166840b164e121c61e85231f79121e094828100963fdc3c587890f2a3cc449390591716145464d440b810a46d2128c187010a1d343a58487081631ec65c8b9d0cc22d8c5ba863f004e31143348687197a0bd42478b2f0066018425f937d10b20942247c2810252012c8d08ff688171444042840907fe102c4e0846d85062faa205c40b00ae31f4330863118c9102e0c3874d0bb2102c2e785c708da502c862866116ea1bcc66c8cd516d2161a236c8471f02191c0c38085145a12ec25f88730cc223e424784e9004211b2439c0851956202c39c887293831f1c64548f98e9a1d249a6487d804e2f2a07ec73901f9015e02b858b11f2015c2c587e38b8e17542ac40fd8e7e31a202bc05701fa24b43f1873b18b5100e1b6856508051f8e49680fd00ae1f8c02b8a828fc71cec6374579809a00740e5807c81fb272c1438c1280af1f8c5b48057050e336a02bc0fd00ae303a185c74b01b31a341c5872280af1f8c18581870e960a1c43e89c10cda275439087230aca15e41c580d918722ea45e4911100ae418a4eac7e3050e1a3462887e3030e0c2c143887d138203663f18b69050e01640c390d710323e0406c49c198f62ee4888880d1faa27043468ef9188927063a587210e4615941c58e0d188921f61858187010a284c1ab81e9242e18cc33083df0716270443e8b2f188a0a041ba49c189aa1994053487d9682314414483748fc703f42408187010a1d2c2e785d518ee32cc5b48cb10fc62ed450986330e42401c39147e389021d2c2ea85cf10fa1f8c620492d8616300207ec92d13aa03f44e040d999b6323406c8bc2942700f48db49d58e5a272e47c8cb0925b0c2c6548287199103f65b4871701fa24b24e0c30b050e33243968cda86170c2c26985d50b8e156447cc08523ba4912439cbbb23ba3332395c2f51425199620483f70cc90cae3a687490da1061e0c3849b0617021435342878c520a1a184c67d0d45061e6008309030e2fdc2538b12850f1d243b141878612126c042840907ee00cc1958187264a092c8ad82510cc20c2c64a872b050e029c332c13305d10a1e02f805d17a630f41ff840503d60a1c62c430b810a061c8ad8033264a0cac02d805d00be126c4e58133014e2fcc1ff840905fe127c24e8b93188a32a417981eb0cc9061e184849b010a10241fb8187014e04cc5fb830b093e2fcc4398bac90bf021453f8bac86170c24195805b0b9e1d342ec874b10be30020c3c32b00b6173c184874d0bb21d2c1858187192a217e32d885f0c7d061e195805d06122f4c02f8c3d010a0ffc202828718b207ac0c3428787420a1c1b8839714450c2e19583ff00ba017c04284050616128c24f88f907420e5c58789c107ee10145eb89d5179d2c3e1fb8405188230e44eac1e7278927061b88287144923e61fb8405030e07ac0f393c518a9061e18485c70baa2e7c232818686170cac02d85cf061217641858c0110bf19f4290466597b631141ff840510be317a185c3ff08120cac02d805f05fe020c042874d0e96) (ReplayFast.packedGroup 6 0xaca644c71122fd32161308fb09903030405f898696cb0c145b282fe982f1b3c3b14bab925a350a1b1c32f182e1d2c0008bab110e0d8a63ec011001603aa63dccd3043d31de150917a98e705cc79547e18bce02fc3f044e19c4e38843998e2285930b242704c4f8e223ea46254c27830616449bd4c1b821a440a605c4510216088a603c4491e3d30062c8861897f718445fbcf2d23fe2db25f7c59116892fae301908497cf10dc2fe817725652efe2259352975b12349ba42fd85820bf25ccc2c11f220bf617f8f5705fa0b8a5bcc55d173215625accf251e210c2e0008bab17ce0c2c1478c0096974b6410f4b3d8e020edc9e742df803e09ec02590a304b90b6e16d82df08192cc604a808b002d2c9e140905881970b5406540af815e00dc7974b1b9e5a2c5e1f79004957f1c4496e8c4a8db30d9c5d693068d0f221c35787070db10dbe0238b58865b2ef47f892088037011c00d8686827704ec1b7832d0f560642559c60721f51a8e32a86a2917304bc80c486782624322395c03d22bd1ca685f91e28e2b1c5468d849d1a311c5625584a51c551a1602f81e10132171e89a839b04d511b67d38292846f173c2ea8237177d102e3a585c70e92175438a86630ab510265f7834318150dd65598a470d7a2aaa143cc13050e219a185c74d0e921954368430180be0aa4858428798e6102c60980010e920c2c236837500e20adc14383010ec614b445c81270a2a2de2180c46d08120ffc180872a850f0a1c2578bfa8c8b012c7d7437586ea102c18585110c8a10241ff830108da000458d82b7166a0bd450a464598260c2c3a585cf0e92175403086450d0a077c0f58583093231dc319872907a61c52394c6451fc51a16288851300c231ac0008beb16962f9c5bc8b311431191660983f7046e31dc89f8c130e920f2c63d80a686eb0dd460982870c890dd618583750e2e304c2e785d50d0a1c6c57582870afd1a163998c13061611b455f8a2f07961ca43148bfa86eb11b4000868516362c5c59e8b270c920dd46188c4e8d0b11b40008c0f17d61a1432486470c86306c5228c268d0b2fdc1ba8c310d0a301a185cc1306160a1c607873317f531ee296876298ef1d243b24c7388163002615c2a5004d1cae5f5872b180d2cc62ec85cf0b8e175417992f4919719b433247ad80022c5c1698b308da700045f3440b88160a9c353440b9826171c2ea840b0d020a1c6e791b30ab1102e60982870e9a10241ff840b0cfa232a205c0010812304c6398bf70d4e0fdc3a4874d0da60ac413a874b08161d8c3b2852507a24c5c61587ad1f862faa615c5c70baa196475c847e8817000420483f705ca17542e7857f166a32bc2058c2b094a297a615c00118560b4c66546d38caa1b4c368850305c531ce2e785d5098631cc1c682870b0131ce3a5867f0e4131be09382d31fbd31ae09991ce9433049450c4c69806201740ed80a098cb18cc3904c6182823d241f78f1498bf10542f18d790419316e1da8b9298b314dc2d1855898ab0ba417280af1f2d305e22682c1065e3d0c08b820507ea4c3400b8e1726512f1620083f306c1286614782d1182d247e06b9042923b286448f83b7123928661dd83c114310bf63308b64800f0bf40034003978a000c7f34c51801e40f21bfc1f706fe07ba626cc4d1a3e0a0470a4c4d85360a0c68a4c498792460a622c56d1c75310620a93ea987b042c96244678ed6119a61cd125106530d620883b508ad2fce228922a909b183c426477185221dc25f1c59125692f3e2238bce97c316745d74bdf88923dba5eece191cb60bec6d64bdb884e4a525ebc0db05c52f4e3db883327ad2f3e1e291aa979b18342c44295a2c209ec14a8e9c963f2c7c705428b9cca0a2c14782771d092f2e05e8d8a979317845e1c8230b1e1e025e0c1eb03be16125ddc59d0c312eae2048baa977300041714bb5879a3d7a5d9c42516852ebe9cf86e2909b042c4264bab80020b922bac575103d2ea63b19232973f107c16a820c9737000420483f705c92e5e214845c97272c3479392f0971f060c6f54b8ba1023f4a5b1c43316c52e1e2c892af16192e0e7e0845696ff3fcc4194b75a47620ca5b4c00122b92d8e06d8f56883b0edc38084171046107443d83e919392d6e79e92f096af0f440544b51886e085a5a1c3c522792d0606d8cac965310945944b398bf64a6a597c60f1d2d2cae2fa855a941f283c6164b29865e0f141b24b25882e454a591c32f078a111c1cb421d81ea087258fcd2904f6386a589ce491c420d0c7024b0fa33e3802582c4871bc52a0e14782771d2929fe22591ea94270fec17149d588923f82326c64d27f1272e169862c93830b4c9fe48a39146129425784ab1d7d24b624e84a31a8d21c6016887091f312a46a7487d9c5a38ec2508d1c90e714546af47c18c06110c3e0485f8752105c9f6861c90b34434713484d88a23cb2408c58b0c311f8e7b28b808f2f0f2490246dfa1b63dc21c1c38321d51b7631986390da91a4602f90ae8d0f048c03b4631809218c2332c6490d3118c600f81c5052201f2259c04b21863fac25945879a3a049c6d1457d8cba1d5481444b38c9621f2243c4871bc215ac72044878ad2159c6f4429da216156a07ec64d01f90946054845d08561d8a0c3c5ef27a503f6169828b0469021602080011fda4782000c0850002)) (q (ReplayFast.packedGroup 6 0x28126f0c6091f552c7613f8281163932ae33e86a4963b349c013c0271c4d2c566078c0d149a382425b8b151c8112de02084b71d0617448dd4b15949a382458a8d27181a336c70c82811bae073400e804b094a41aa58ac041055e13444334a4d9bae009470c91c10a2613246c48e41119a392c03b8d27055200d4433407785a200a41468129039a013463880771cbe1e2c7d18c23063e389a466c2d10052420c693828d0252013446682a71c4e1afc58e48598b5a14ca3f2c13921751afe0e881cb1c96153c6eb4321846a389a13bce4b0a9a08d639d8e5e8103076c6eb4025846a349c60780251c8230340408e37102e394c32482770a22291472d8e5705ea0b4c3568b151b5a2ef43eb87d9109e3e8c3f390950d7e193411983210bca00a420e46f98a3e3902040c081162a36b2040c02d004a390411a8d2700c209dc116825505e6014437c8d89005e216409084bf0a22396c33a90590fae1f647d188570c9a18b472b82cd0a06293472987e50102392a526c655226e1b5242cc02d046a349c37c8d89005e01440128e4104ee14440998e5b0cea41643eb8fa30c9a18b472b82cd0a0603b40558a4c8df301440128e4104ee21649074235846a38dc00f80251c821be44214c1590da13fa11ac04b004a390413b82351ca619bc60a9059177a396c28f8dac982b007c3eb8f311f46385c5d0864d093636241aa8e56962b0094530c5131c81210e2898dac8df30bcc0128e4104ee29843268e5710861be4729484384ee19bc25688431e62385a37cc0250df23902530c04b10b31f24798905909fd08d60128e410a2636b413b91c11b1208d427fc5111cb508d633a9186804b09dc02c84ff046a009469384a1094a38dc72591c11b121ba472d90590fae3e8c2a691bd1cbd009611a849b09fe19ec02c8277004a38dc0168653093a392c6f0903b1c4e21643eb8fa3231a193431691af1b12395c1668e5f0a061b748d94859a0b2306472d85151b59009627f8b9109d219ec02c8277045a29148e08e571b1232ac7e4802527c61f246d68f3120b2097628a8e5a846b13fc11682351a4e135c12e8e37148a470472b82e71956298212ec4ff046a349c26b8de1090209dc42c825d1c4e0ac40ef80a6846b007c11a8d8902522c5211ac01f09fe09dc8e08e370ca644743c487c9101a0dbc3268235182a36b472b82cd09d204ba27fce531c4613fc8b48ba09c47394c33d8277045a095424d84a7093e128c6938e371c96378427f80350fca2e8402d87c91b5a3cc460c44ff9ca608b412a8d891c46126c253849f0946349c71b8e4b1bc200bc27f87e518fa4c242fb84330a9e3c5270bc6491c2d388e324867b04ee447470bc8450d3138565de8dac9c03155c72f4de18cf609dc09981311b1236b4168802518324f8c9fe87d709d238dc7d18b911f72394a12ec25d1bc1100e3e88813228d097633d805922da1f5c40c825d0806383242cce4104ee2164158903b1c9637fe2c28487145521666f4827710b137868b88dd6825f22e409786d7259e03ba6e7c73b1c4d35ee39f8e269af314e47d548658bc21c04432882297df10dc9d24b17879a1c922a0c2250446170458b44fb88fe13ec27a854097330d648c24a1d895642f20dbc00f001606da4b5c0332325221e10180cf07e91b7e3718f7d17dd102621f8c3486c70b0453c8a3686172e6c3a6844d1f220b0417f874b1f9a1b341fb830b07ee11343a58b9901722e6c7c882c105fe221c35b800117ae0d8c6a78a790812287436f896a866f11341f88335066e033c5cc4d4f889a0b0417f82690e9210d46a780cf04064c9a6a7c4350e92113416083f51d0e2e621b1c42d06c533361db8b82991320c430d4a31882a200c4028f250f6e3c440e1820a924728c46668f1912450b6e00082da98b7169c6444abf8bea2afa369c41118b5102620486d28e5700043954d4784023d026a1c02b08e124b6252892c871f0fe41c74cdd8002478266dc001237d3166000915e964f012c59340578062015a559c5a3156513662f58c58860313641804691854a1a42364c5f90d91336632993dc84730d1411c4cd5800245da650c6c71941334e8ff8fb486fb11341be4a2184aa28821a4c655069131d61d8923097c70ec4812434b80020d2a519c02518e928261488a0892ff19544bf435380020d4a491ccc5199a07fc4908749141622fc20992a91246413c2e88a32945f0ff42e8492597c62c32490c5e312ea28c466281ff0e9217442918925037a248430985b10242029c9818a2e9463177c5184cd18a6e16945d649258bbe24945184ccb886e3d14937492599962492666c5e312e9332e2f18ccb251a25d2665c5e319924d544b94cc9944e0c6c5054cc58bc228e25c1cb830c3133061f78b02997b1d249a74c9d874232725ebc43317ad32ee226926a8d570094355823485bf194416f4cb980aa416472d90511c9d1e1e301878717d532de20d88da9967078c1f04cb183be07ac2c14c85878e32125adc5e1082e0edc5ad8822995f20a48f44cab85aa0b4c6bd4c4385a2310a654c5e10c312d462fe8b50994b132c26a855e90fb399c1418e788e2b1c5443e4ca39bfe4b7c70a827b1c0d327e2bd908a9937106c99e4c978ed63e0a4fec9fd1b5d32560918d2885fb1134160830503fe10cc2068335066e0bf4648c0d301c2005a646c093047a) (q (ReplayFast.packedGroup 6 0x1a0c71380031c6e30346078297046a390403691210e56142470482e10956150c72542e18d46395c023800318de38da11ac6830d46395c0018e37094200841b7878b0f123e8c7ea89cb20e238248fd8e5a82af015c00d8d271c4e1a0c0018e37181a01942a5872b1cb60a5c70485130d46390472b84a1009a19cc4e58fd70911015e02b84bd1c81015e00d8d27009a126c71380031c6e134c72584851032207c7c0879117b227fc72f91dd1c11006e02f8031215a0bbc00d8563027a015c24d84c5002e04840818e41015636b4029909b0909006e02f90ad0d0645ec22691830736135c018805f0d0645ec19a8017215a303466a8e090602392c0018e371cd2029408183370036390499091068037120424e858514562a9c1178a5e8007055c693801b1ca6000c8418e18800708d4001801b1ca6153c72581571a4e13441708563090e16146f480251c1246e4713827f14410b8600d8e5302ae349c16ac2af04ef0094704423582ae349c6068c0f102e006c72941578006006c729854f02ae38248dc8e4b1c4e155c39e8e5e82af000c01f801b1ca6303c0ab8e410d8208c20abc28d0006153c72584a5009a120400f81571bd2121c0e3886a82af009470c80030036394c2a78e4b1f76389c0ab8e008463009470c41578ca2007c4ff8343052247b2064cde9015e36b2042c0af1b1101de27385468037000c2ab8e5f0036010639c8e4a8037153c001c08500ee382402080031b5a006c72980c9099e153472f88670556373a013c2750532009a048ce4b012235ea064c01b1ca6021472580771c120324048c4650121032e77c8e188193032472940918e72397a042c0031b5a2984693801b1ca6129c0428e1900960a6c6eb801d00ee38240018dad0122396c0658e5718ae055c41640cb8cce010400d8e5309fa29743578e4b0da21ce473187551cbd0246337804b00820bd4436848f0c86362472b850505c222e2042c01b1ca60a6c6eb801d00ee38240428e570c86024472d866b01963904253882d009a1a640abc129109236243c791f721aa392a065c003108502460428e570036394c03b8e09000636b46eb854b053e389c37c829b094e19b45328578810b006c72980771c12010452e8e4b0e721cfc72f8e27053e2e6203bc0031b5a006c7298dd700520a3c03b80911cae02144238fa317423ee46c482cd0076141445c40859a4e394c14780848123349c729828f005219347d18847010b298425388ca80ef009470c8e53051e00d403b8fa3108e144c720866d01961994713849b054a219a03bc28f17423ee43268d89059a395c2829048800701dc00184cb1a4d000e03b849b000638240128e190036394c1478dd70052011c093836f188e02443c5878f1b12395c7d188490cbe14147dc8087059a397c3438e5b0cd6199203bc0031c12009470c801b1ca60a3c6eb802900ee0bbc17c8e5b010a395c3268fa3108e055c69381270121055e00d8e53181a303c7f78e270196390489085530469032e3368665094609da048c01b1ca6000c704828f1bae00a432687d10f1e009470c836f0ce2307c2578de91c822f1c7254085800638240128e190036394c6eb802900ee0be472d868905de0a3c324865f06aa362409280ad17420b4435587d109d21e3c23f800b006a09bc1398d27057619c41c48de880ef01dc6938127010a395c1aa8a191b110216147864d05a6216a03bca191b1200d40128e19051e0d5472b864d05a61f343f38323024243fc9fd86630641000e6eb86670006008c00e8d891a4e132c87f40038cce010400d8e53181a000c69380770542017c0428b691c821a240298e5b0122126c86b8c251036362442b8b9d176e395a048cfa50a4e4fda03bc0031a4e199c00d8e531c322ef43eb8795099629147d290ff1cae13a46c48125015a032a001c6670082006c7298dd7181a303c093829b00ee072c0df81cd1c4e37a472580031c322ef43ee878f1fee126c25384fb0a1e3902001c389053e432c034826b04e239041778669094e000a03bc29b181a0cb470c80770122390466e84b5053e03266bd8e4a812301dc24d829b24121e247ea804721ad01de14d832d1c32049c6068c0f1f4a01dc720882d09fa395a03bc5d11719006e6eb8c0d181e02446d680771c82205c693801d024e006c70c80250502382402084b700d637a40df813918c619c4713878b055a1e942aa93248037303c60688171a4e049c00e804700da1b0425b803b1c12362414682d1015a006c07f82ef19160a9c71386bf18461f2c904401b815a00743ce879f0f2a3e8c3c680c90462053c00d4077812236b46eb91c10992362401181571c320b545c88fa51a4e382446680771c950b560ab8e192382362405681250992196427484fd1cae032c3c9879910aa1f445db8e5b061209d41518fc91c11055e8e08d89015a049426486590cf60094704884b1f4a395c27482d501964f8c3c9827510aa0c245db8e5a8123375c266806300b6019c0328de91a4e390470c80251c12007409c81bf008a002c14080911c961ba471382ad0d4a4c9433e833d1cb6055c3ed9058899b375c6068a4d1c12336c70c84cd055e0ab46938e270dd3007435f91c11b1204a451d86e91cb513365268e0900822c5472584cd181a336c70c8c0f096e390402c9175059a32ac72d8b1d2382219c6c48d270252) (ReplayFast.packedGroup 6 0x9c00d8e53008219b425f8e408083000c71b804b0036394c633801b1ca6000c71b802b005a375c70482a123ba397c0208dce8097006c729829b051e0a646938e091c4e01062328e5f0036394c01384d50081009e0138d27000638dc00d8e531746012a026c01b1ca619ac27f404b908e20643c580031c6e009c69380210036394c14d90c506de396c6d6851f1c82218c026866d1c9612245408565037a16c43148e62804f000c71b801b1ca6191c02b8e1900be01ec720866d004e01e402590b11bae00ac03e8819108e431472d907b0d12152c7318d8904e209bc6d6862900a602b424485650b624a9c0f581e108de25c48c18815029a286a03ec0031c6e01e402b8e1900be012c8588dd70056006c3178e52809701e402b8e190036394c1508e09054a389c39d8e5f009615446eb40798036394c02b8e191c9601e41528d7a80f3392c03c80270036394c03d8dff22f235ea013c01b1ca6009c1478e08804f015c70c805f0036394c00180330532009c71384650d22157a03dc0571c32017c00d8e5300f601f4040c28f004e00cc704407d80ae38645c6807b0aee02047bf8c8b00fa382401993f712d6043c1b18c49049501f603d80571c32017c04090b11bae322c7bf8b8d0aee01f46c4802f1856389c8c191ac8103015c70c82a11c1201f46c482a51c4e01ec02f801b1ca6000c71b85110266396c85090c508da375a03ec01b1ca6308427f407b9c9601ec02b8e19054a389c00d873f1ca501ee725807900ae38645c6805f1efe4c8405240798036394c0018e37005e00cc6c48c431c11015e00d8e530506015c7208079201236b203cc01b1ca6000c71b864700ae3904618825c80af01e402b8dac80f3000c71b801b1ca6191c0288c1480af01840128e090066006c72980031c6e191c28f8e5b10da431402a88471bd23e040988f6701020282025c01b1ca6000c71b84030525006e0258d27236a012c693801b05aa3862025c01b1c32000c71b80571c4e012c25084ab1c82392c0128e090cb61302025c01b1c320a0402b8e27000638dc00d8e1900f602146eb80c91c120ab403c804b0e52192c03e40c98096194c13d8728810b015c713801b1c3246e413b407da256395a03cc01b1c320a0472d807b00ae389c00d8e19009601e470491b91bae43543c48f31164d01ee00d8e1904ee01ec6f480571c4e006c70c804b000638dc01091b9055a375c0df828100fa1e2c3c48f811e6244445938e5f1cb64c448958d890966395a03dc0571c4e006c70c807b00f2382432d82ad164e3f7472d407b9c964104720801b2132386202bc01b1c32012c0018e3700420a1403d80570fba1e3c40e8a0700fa392c0e28de92082032203dc0031c6e008400d8e19094212ac7208e4b2082144c6f48c631b59015e00d8e1900960a1403d80571c821444042407b80ae390400d8e190a3e2c9c72d405780f2382400d8e19050a012c0018e37004220ec5f2901f1bd20bbc1b680cb103e1e4402b807d00f6375c0de8121007a04f407e8387250103f60938dac8197006c06540c99df23902042ce191cb62f748d240798462006e0018e370d06006c13a82a905460a9c6938e091c4e008403c849b094212ac7208e4b2082144c6f48dad038a48243c58fa3235e46cc72f407980f2375c0018e3700360a8c70486530552349c1538e2704ea0214720804d14663624064878b1f4603f2064c0031c6e00841b78631019103f60018e3700360a8c70486530552349c0428e41009a28cc6c48021054e389c13a80fd0c5a395c1668503214e04bc72d879b1b5902160018e3700360a8c7048085000638dc00d82a91a4e008413a836f108501e60018e3700360aa46938021054e389c1518e0904ea072c03c87d10f1e48246d68a6100af12842bc401b83a2382402b81571a4e000c71b801b1bae049c1468dad0a263904250804d0ee219dc713831f1cbd074602b81571a4e303409481271b1236b401c806518b101e614887a880af07440ab8d27000638dc00d8dd7005608d46d6804700ae20543c8920900f20a3425084ab1c1239047e58e4a80af08d40e881571a4e006c6eb8683000638dc11c8e570d46015c24d84d31c4e07dc50482971106382427781348473055c69382351b5a011c0e8801b1bae1a0c0018e37181a192c8f18e4b09a6411c72f8d43222231c427684a11c123624720803900da316211ac1d102ae349c0018e370036375c01585131c82128402680790f163e048888e5f0cae43720e8c1571a4e006c6eb81cb037e389c7dd8de882af006c6eb8683181a335470481571b1207446d684d70d46395c16b80031c6e13b401589270f321f4482382391cbd07460ab8d89000638dc6068cd51c12194c341801b1bae152c72d84d70d46395c27690b510a6204c6a1415780be135c83d4085a2da1e2a00dc01b0d06000c71b81571a4e021426984bd1c963904243804d1f76389c14b8a1d1cbe195c3504085810a4674725408582ae349c0018e37003615945c68e4109421a0c3518e57181a121c7dd80691c4e1cac11a829703a238246d687e90109055e00d85650602135c8838e4b0ac6121a00dc01b237238240ab8d2709ae1a420abc0031c6e00b47dd8de90092015c40a8791233a392c25581c7051a01f202bc0031c6e467418f8e4b17b2397a00dc1571b5a015c00d8d27046b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4643588f9917a23c6404285df15e5021621f8613228a180c21981ff010a4ac430c937b01ee20f40bf88090a6e17dc80b8b6b1e2a0534976893914fa0f049ea82c10c1a12548948a9f07021622042c43f0c06162c2cc859d129224e42468411076e1834042924c8d63184c8a281190c063c6421981ff15b2177c30d88311e4a2fac54482c11f3225047e38abd1e862a941dd901716d644a41f1907d14f11abe19a8cbc8d5717842ef8af48d4b01849a14119823227e2351c76b17291a86050919100b6089234cc1a124b105765da92831ebe11241c982c103fe496c7b98cbd02ba07740f4927901a6005c24a85848d23065c00b468f9ffe10321cdc2e305ce195490f4119873610cc08c8b6c87372dac1cd468780ce005a33ed2c107f2067485992108cef2f1492983668ce308ec7a582e70eaa4002336c1bf1bb5199e2258665a2264b3c3284653a54222f45f746518c22469c8a046478eaa157a142cf8b13e905a692d8169050a3dca321c76b199518c636586c50c7d18be07281568bdb106c10645e997d63c944188603119d17362f686230a5e0a522e0c05d037515e62138f5c872710cc1c945778ef61faa2bac5e10c3620a441745638f6e3c8a258c4690961155621d8ac28aa71d2c743454b828e005a2a0c43f13e9143e2248427058242347af45079c7214163148e2c8a0710f454a4501887a326a088cf7b104a405c06a81a9022113fe1e88c7889fb10a45fd44ef98be04944ed44d788522ea2267cf63106502ae8fa8f3b250e05ac2e180d3219a02ac1fc814724710a160698284899b111c1e58b9682af17e47a984df0d9e17747d990f282a7112c3a4861102ae054c79644c587822e0a260cf25097f200c418886f08ae32a439e8a3c897717f43678f5309be039c10d85570a0d12de2f487b510de2e7c7b844b58ec2493a259c613221d125e5bf88ce891f16741e086c289131744291828686b30d6478d4481878a4bfa23ec415031e181463d447b8b4e0a6e2f9829a81c70354071801688df195c32a8bee88db12549ba44658c06178430d44039982084a097c5f7025d0e6e30785370bee07fc1128f2d16364b341ff90c6838b044c0e2436f96ea18621b1c5a723a105e60bc8abf16a102be3078a7f08963dcc92d80af044d0d062fe810d044a2c6c96780cd25990cde30782d682c714fc0d381631cd90cb60ca819f123d0c8e2a08107820e040400b4223842640ac1f7911a842b112c88d411188a2044411141a58642113c2fb82231e5a06942e6891f042a0c22190c107257d0c7e2f08caf10450c267ca902c8603113c5fd42a3820e0a8a170c44b17f50b5e214844b17ed0b5622580ab22250b462848542859317bc3b0862a854704047ca8b3880af181c02b429b89be406c29b820504060a640d0849524990a667c9801708f6156a14ac2870bb90a4e23f84d885234b0c0ce85370ee90a3e3928002851b00d403080a08513139c80d428582ba48e213dc477259509e6392809084ef105c978409b813607ba137c4251fe909761e081d5242a1d0212bca8310f9092e26f84370d922f9c0ff85f50e9217746bc92e5059214ec31f907d220a479c24b801684733df465b423587560ec41d38934846317bc3af4215923e448c05b41e784f23fea0e8c67f071a4cd20e5c19b258a07b408081071f25071630884df0bf60e1c0e283ff07ee089c7978f14838b07fc63085dc82af10a45df4153886e2dba0a6c01702fa034c10a412f88664012096c0590aea3be207ec6af0d61032e099802f00b6400c3de8c6a81930bcc028825680ab015483940ab8b82089a052c0290fc9024638d8002810b05fc63d408181ba17ec308810d163501f6705807b9caa09f470d4079852a458473582891cf9015e29b85a30b0501366d78c951b15012e2a3847d25cd010657a88db1375009e4af8c7f13d9009615c80330569006e02780ad0eed000e013801b1ca6000c71b8025095a349c24f8e4100c212a4725849b0101009e00d8e53000638dc01284ad1a4e127c72085111cb6126c02680610952392c0208e27004e382402587d70fb2213c42b873b1cc6397c0968e570d5a42d46c4907b054241fc70c404b8036394c0018e37004a12b4693849f1c82009c70480330a2201842548e4b0936012c2bb8de91972386434782a10a2631dc64580a518920d8c8a7404b8036394c0018e37004a127c720849b171a38642898e14804f010471380250936000c71b801b1ca6127c720804d0952392c2568d27181a303c016804b03c2079c6f48dd702720a4c1a087c90f9e3cc43d3918902a638641038b8d0a2614246d68571004e013c6c4876f005e04cc28080ab01d5012e012849b000638dc00d8e53093e39042568d2700c231ac6c480278036394c0018e37004a127c72085111cb6191c01340418036394c0018e37004a12b4693849f1c82144472d80610952392c24d864703d631ac6c492291c12009e8c682d10f9a1f9c97d8842804b000c71b80251a4e0084025801b1ca6009c42288491faa1e3c1b78dad0a2a144c72d8e410cd630fa013c04b0036394c0018e37218a396c28a801b1ca6010472580270976390433680031c6e00946938021009647646d640418096006c72980031c6e431472d801b00060094013858b0a22136a012c0270036394c0208e19004a382426a80908083) (ReplayFast.packedGroup 6 0x4b2c2ac813d0eaa00f23d3c05d00c249323d2c60d08f51e7e4c7882313111e262468585175a417c2e54677847619da325c1271b3d034e06985a5050e14dc002845904ea109c30985330c1a13a478c85f31f56137c3a08205080e01fc021909f17e24d2435b864b1ffa005c1728ba5092a0a7c156802b199e2fd45f48bfd0cf63dd22bec2b727e209ca261cdab024e3492069c0d3000a184c21383d70f1214dc22c83cb0c1a148c5d6903921b215f43bd850d04020cec11e8097056e130c2ee85f50ec515f61e883cb07ae109c53f903f0db606c466f82ab194a15f480541b1a07e31f40d847898a6e0a1c29985f30ba2101c021909f269229ba19dc60d044e069c1c342dd8a7e3ffc1ca40d3800a07fc22c83d1084e0cec19585fd24b63dcc06985371f2a02345d6903921b2050c65e82d905ba0adc0e8875e8ef74a045d646f19eee1bc417247759c8a0a0c70941b1a67e06c23a5d23d270621d2363c74b0d8e2e6a19cc3390c7d1dbe4fb8f7112c506e60dc8cfb1a2e073c68e472b94fe0012385c63322651bde20082c327111b9e91082e68cc331f48e7464992361e1c49846458bc2177c4a6426b9f124a2c92f826b21c2459a2eacd65024e3712174c47305d203f436845838dce172a23ace131c7640246d1447385d219841714159872a183481c8159050e10321cac5d50dee1032162c5e10bbe2a42136d19b04da40d20acc6f70afe160c24a8f9c80cf16ac5d64005a28611d40798159228611d40798537000a019c4d682c513ce08d42d28395175a05fc3bd42c5800a450c29b82350b4a12345978e4d0b3a250213fc7891ca900562fa8c5a800b450c996806708ea00540029143046a12346098c111e863e2c30692f70b4a49340bf827e85371d0483e413787f6101c162872b1f9a43f2002c1371822001430991450ba104de00286130eda43dc23a4005800a169411a4005826e184c8a280050c1a0a6a119c17325f104de23a8015000a450c274833d059a393444692e308e604dc97c40538b32240a002c233037a005423a833d0aca450c11a849b0c1a1234721853702e603cc9a8924d072a2cbc6ec817f00a620644e187a50c0610fc78880051e4a105440184bf0ee909fe3b788b0846714dc00a84750aca184c3b582350936123481c8395175a390c02990d91032207c70d8fa30f2208cc1f0827f1c5108ce19e82cd04ea08ec7058cd90466191471c86491a522e4472a427f84fe3512277c5370afe01ac7db401588ea005487b81598c261db4996413786be38e44388e0a802b11d4309910f0c26019c3d38f8b228a11d43b68c111e86184c3b682350b4a126c4d68537067a15942468bad1c86014c40c87a5002a06f40b98dd9000a13bc4f8879d0f3d0056385903f03623e6c00a81371bb203ac6c5802302b213bc05f89f08f4f0c5454c479f8fc20eac4ee479d8876277a3cdc6810b091e6618a898c8f2b17e49cc47938b3226aa3c6c5e309dd1e2e2f085e313491e2624f8e428ef71f0455e47778b3223d23bacc4111e11bc601c900289cb4b1c1ee80851c5111d630685650a6e450c27285a70de2126c2469039175a065c0d18c1318223934721805310323e0423a87751cc24cd4814867f0bea17742738b31029a11dc26d4775837a1cf439c8e291caa077c0ee83db054e34a46ec82751c3600747f244758936190423a8e3920ea3d9c69481db1bb11bc627285a70c1a0a1c14d82348abb00d482244e58a6e184c6098c110de2174411a85a5072b1234721849b06da40e45d6838d072a38a470d827f20d112162fa84e509ce3f147c9855c80a7121477c848300a6386c3398daf240239723b8c613050e30442b8c5d10a65145e28b85708edf180c30d87c110622d64476474184064b6a39fc035007e07ba124c24905c91c2e63e806300ba0132378c3dd010a44a220ec43f25d900f617482e7007a3ffa19dc6131e3214ca11ac6130a6504be30188de810b021411a812e82ab08ec78d412f87820edc4994085846a24ec1dd8a9c80cf021447e806716d63c6448484330c261a8c097859d0426224a097c17911d60edc20885df025e4f0c458843f170504be0bc88eb076e1bec29b85fd0e9207fc30785dd09ca139c7e292cd09262d742c488e50e2e10f43a0886925d904662ce888081c31674447406f867618ec13840679e3201bc5b5806701b304bc61d406780de019c04280d916762f4447e876f1161036644688fd1126244c42f88f280df019c21985f716d6169408c8c3b02da40dc331821701a6053403790270de2055494b8c9080df2dac21985f702da085c069814d206e16948be80e10e162cc4248815500de03640f941198b4a17dc3098767010a3c6448384331c9a2f4478a81490b3a2224445841d11210386219816b22fa0462033c0e100ce10cc5b6412fa4c240da070c73f0b1603d40428f19120e14dc5e8812f0ee2038438b8bcc8ee323f44898b3d11d51dbe4898b5b11d51cfe21986cd00c62db2366c53726e90386042817f01c24e3445846c78d9a1b1c31f473b8e3e1c7431f472b865e1c7c7a347298002465a070c0d301c11be6552929915cd1ba626982b68d8714f42c146c187520ed454f40e181c24b322e2c5c5016d147628e85888d7f172c9ba446590f2200423246b188224d1a348c83d10124bb20a6c1a10d2104666488216810b)) (q (ReplayFast.packedGroup 6 0x158a04bd2fd0d1d018e0318005245e025a08fc12f1161025e08f8005084e018c38181b119a2025a0d8d1312501047e0318097091a183424d82750a6e1694668857f21b236bc72190091c3503863a692f2812f1dc4031c0630a46001404b80b3884e49a204bc287012e018c00284270c2602cc02d80e108ba112c60b91d681c300141eb88c5238902ce04b8063000a109c30980b300ca305c99d833b23ad02ce0318287000a109c0598063012e0a1c002803d059a0f5c29b860d0ba208045888be904b64a04127858920be301204bc0630a46038404b828700c600142138613053e305c17284070ba103861438063000a109c059ca2f08b9025e1438063007a17445f48b7705e62382031c005084e49a4031408d8e3a4d12031c249000a109c04b808d00c601948eb811f016609cc0038349016a18e440e86d080c709240468063046a027441440638492023404b8005084e184c15982b9046a1a6c28684d301c21d8c0d8806324b106c6000860d23ae001c318875726b90386246928107161dea046c0e1046a0274046809704920014213845d07f6132c26a81b10f123e6c40b41b1891a1834002842705d233448ed90170361050e7d28b7105c9038604b8613046a03840a185ab09161e243449362828708d46688005012e109c22e8613046a03843b183fd04920ffc30690d900d21f9413991590d121d5c2d28c9e81c30014213809708ba0ff411a82490c260acc15c823d04761d8c26984c90b861e24070814d09ce2072070c005084e11741ff83fd0fca4b2c80286da812f0924002842701c20aac04b805b0165025e0708097000a0f5c12486130286074426a878883a302348ed8f9b0a7e132c26a85c30ab5050e98087da81c300141eb82490a3a08fc11a8613091a038414f82a721b201a42be930b0b4a203a070c005084e00f413a824907ae0f4411a848d0c1a126c22c8455059a159430985370b4a15fc2e1847520be050c070930b0bbe13742ed85d9081a074415b84db05b211a480293c316f2186c99a88330cd21fec27882890906206c3f38324851336848c38e1083a313240e88558812f184c14480970a650a2600283d7049240fc11e9383001608d4246878905121ba2124c32b0e560804286881c807b001401e924f049111e62f984790ab5118e3368dee85031834143847a84930924291803d0ee10926002803d01520a041e9922f0492109c231844b07f6146c109874a8a3736bc09281271b1634a441f81df03d61afa140c03d000a109c2318447089610e405482490a3639748b78e1b05ea14f407a91c91a520a04490812f137d14f66d78125024e362c694883f014e46c426a86be8a37001401e842708c6112c22382cd08aa02a41248e5d0a3636bc28ed281047d146e13a82f9024e34a415882a51caa386c33587d51831122e98585d309ce14cc2d5848d00ce203c0a690d919190e564dd886513290e2e29e858482b72e8433582f502b509f6709827d1c090cee225833a816702cc80e82e2867319ec2454249807a001412486130a661444306905d1ec214dc2d2857e85fb0e2c832429ba0ca15fc132c17f0b164dea124c42726d908fe6688234807b184c002803d04920bf41c192830892109c14d8bdf19420b0411f93130ec508fe160823f2692099419c907c8537184c002803d04920bf41c192830582109c3b187490bf24c4c9a4860d0a360a6a1c1d01313aa1a2436387a485fb00f417e8005176a092217ec005007a010c124861305fa01be08d8427252a18347af9283058211241ca87630e9232f40ae837d0eae177428d8bdf1f0a01bc0cb851c85fb109c94a8f5f00864a0c1608449072a404c4ea868923be019c299426993aa09a417e437d8582109c3784249800a00f43098f5f0492039660b8b9b0ba2305c7bb80e5084e0b0417286b50892080c00389c520fa1b944ea87630f2a49f2124c03d000a3d7c22482c1084e184c02187630b021d2465e855306fa0e0c19a907d17be1b949728631049116063098005007a010c11a848d1f1611241608763197a14dc28fc60d108a046c7ce85890dea3d842c08bde808701fc021850f8d6e42721c0cf5f0582109c1c0850f06fa0e0c832851f17bd2116306901313aa1b949b290930b1116067ce906f0b1105663068159072a1bd40a1872309261602421cf9303ed20ee1a982e2903b1d2440e482d9c2638ec7e18e46872318342c285810d7e0e4434685d7244d20a69408cd0903b17d480d45c3891a170c8f7905f2071205e29b8b2a9027195499141478802051c7ff47eb94722d9c4ba47e988962e1496383df08b9187e31b8f68807b00f451b857186262a62069c38921c6419201ec571000a109c069845d08960ffc1fe86130ec600f430f91590eae463a30fd01d00c6334201ec00501a6109c22e86130ec615c4223803d0b4a1e22144d01504e61a24872403d8ae2148c00280d3084e1174223844b07fe0ff4144805d013a132c26a8f9b24b606c401e42898a46337c3f285ab0c3e00dc0a685f505111f96246860d0362496c7cd80690a6e16949ad82b90afe1a6c264933520b51f6e30680a100c24194299905f23cd15c600280d3084e117430983ff07fa15c23e7c91912b23d3c49c453d8a7a1c8a3e6cbc51e951f2e29b82f70f4e02823decaf5196e2ada3d4d0450aae1d7a01ec5f50a6e) (ReplayFast.packedGroup 6 0x2942069c0d307960f444cd8baf153d02be4e98b8112cd022e295803d0bbe0014057858b011603842ce864881c314dc81c8cd10bea10ac3a482010896069c0d6881d01c2139c16592cd081a11dc13d92fd06a21562057ca990a5602bc01e85df06ba16ec488435d86ba22c2057c61d10661edc295803d0bbe0014057835f06ba290c956899086bf228446a808b2741031e64088a1018e23521aec30f14e909ee2fa827a86b72a149ea89d686af070461c434d807e1ea21a5c44308f9032e06590488693178c5184159a76205621a0c31527650cfe1ae8728807300e432941539602054a096c67b02590cee21f879c864b00f457c428d89720a32191c2c114f10bc62268c8485d3193c6a140438242010a16ecf5f058211241fa842710750b663068c9e858b183445a429f887e31ea144c1eb0d0900a601490ba84df18145c3426d882a04da12ec43d087e275a12dc43d11c904ee2f0813a8347178420b8b828277105c09bc59d0989041e21e8a92818b178c20a8b82800b04dc0628005020e24c44eb843f058a180c30d883d101230d44188f251f8e20cc7948a93150a29f454d832f0aea452413b8a430df60e841de8c2d142d00160d18437018a04ec21f81370c262a4c498859d091e177c30e93d50826104441a8a85148629f43d88783000906be2f185df1315068e09b80c5027610fc12d413b826e041c4eb4005865e001406d86a316a21bec0a4835b06be284c12e40c5826e2a2205dc9771ee2031405d86b90d7615da09bc13b15ca10f409b85df0bc6178457a89af091e05e42088aae82c72f1437d814904b904de572843d0276041c09b81750c06186c41e8809078209dc57f4137820e04ec57286130ed627e430189db0c3620c47928fc7026e00f40fc4137887a186c41e8809186a0c4418687490782058c17c85fd24de2e545638a75146e2ad43658cbf0e120f1c5eb81371d6d05d60ba89fa8277250421e8107123604ec2f185df0c8a24540bc893703464bb209dc1071282246c2b2813b12b22504083891b0c06186c41e8809087a184c3b592ed01e624e209dc43f0c06186c4188f25043e20f440488331e52276c07d81fd0e8e105c3a8827705e21ffc376833f0275068e3018803100e3c94400821f0c3a05fc2cc8cd1128505762889064820f2b94083803d04de4b1c13685e1020e00f4572815d035e068c4028f2926be241446a41a3861a068a136c10702ba06bc489410795ca043459d810702ba2a6c4988dc302e9041e572843d12ae05d44ab815d15ca10f43098767020e083c4dd41d18aea20bc35e85b7104105760e8815d04da00f4137d3af11c909b6307810d06822cec6e1825b9262083c4c841d183a200f40fc815c84930c344944247861a261a0e8c10d1676183c1a0815d03a226e411fc43d041f105424741d1923224f46208807100218742cc852b129105760ae81d0836317f43b5926f172a19740d841d1835e23f20aec60f0682269c4a0815d0b3a187441987b715b206ce5c08a5a82bb05744a084b3134e2f845524175882e123a0b1c43d0b3a0f045c184151371041e08384e482bb492c00241078c1e058c0ae80d7019a041c966822482bb183c0b1817506464b34083815c8363038436a4175885e05d410741ab9606306c1fd81a70356247c9448308835f00f40ac803d2761068e4698885164a231a0aecf2d07f6171458d4159a7662a2208dc1291a2d039621b85fd259e40147df881c813f0ad415c8033014101be0ff935a807b001401e924f000a00f404f8bb500de001401e809f25060b0421386130c1a137c3b18c1707061d242fc931302361d0462a406f813e00f400286131ebe1d8c0ae8427252a03941be93a300dd0396002803d08920b0480989d5246e1b948ef85370b4e11b204fc005007a11241608613013e4bfc3b187490b921adc03f8eab069a2afa04fc005007a0b043098f8b06561d247af809f07964c4c08f860d0701027e7af80e5013e047e03f850f07e9027e2fa87490a6e11241608427081a20740ac851f0a2e146480940959e5206c2045c59d112501ee340857e80cf109c197826f21a63ffc0d7873b2355018e5d88eee807b00f4002807b251a4bdc21380671bda018c2d3916301161dc470d809f05063952045c063007a230a033c07b00c600f400286130c1a169c946808b25ee1d8c3a485f508f6316c461823519a2027c0d1806704da0a2c0ed915b102d022e213826b088e047a033c42708b20f341e98c5d189a022c04a81df05ba019a08fc1a304d6322c1c891cd0b09027e03d85ab091a18340319021013e019c2bf81a32331027e246800500f62e1401e85cb01ea22c408f844511c901ee0318005084e027c29b807b04d6034c89e407b8a6e027c031803d000a109c2b288c31c361dc424d848d0b4a334481c8e431c9a383440c881f1f021e4403d81b308c209242258447236106ce1c683df048a091c1ab9151210237646948c291ca901ee24d8e0b163e01ec8a384d11c71034e135860d1916438c1c48588813f018c0028613013e322c306826b088e034c128409f80c600f400286130ec614dc2fa88c3013e11640e8848d19a2169481c838d07be312c0d986cb06962e2a04fc5370c1a08fc2d2903904921e9c04f4249a3362c3c33f91f8847f1a9c053919a83a31a9c0538c4c813f0bdc04f41b1a4ae))) (q (q (ReplayFast.packedGroup 6 0x1644300861710661edc41887f3084e184c3b1834d168626e446d921307ca0f9c63a8ac8869b0d344dd831f13290d3690987bc85ab07640eb814902fe0b5219bc67116ad034e0698ae51602001419b4349958e2be44fc859127a90cde2ef8336867f164499b4337a78e10a43098af913f2164414d818324663fe430c83a1106a4a8c3b142dd8216069214dc9f9022e2a62069c0d316022b92069c00505362b949e3833f01a6038613c89de81a7177c2c8861910661edc613811701a6038419b83e506b60b74106433fa78e177c2c8861910661edc4dc8c2f1e3a2ad214dd3c70bbe2b7c4da89f5119e20c44198f250f6e3f1c6178ac31e3a2ac210ec10b25c2302a0e4c71b13bd05f66f181850306277a0b3c3f916cd04be5808ade825b02444ef4117888a309a072c4150bc6180c21f81670c322e0c1ab937a815f01cc1d681d6800b0014579408d82921c445944005800a3e2c4ab808d069a05f2046c9f9015e00f43098603011a1dac608811701ca0cfa046c21d0c0602bc096812f000a00f4301833f03fe112430188330ff620c479285df14ea030418c8a37079609840e4808d0e3e0d2435b829a86932fbc35a870f0c7e11bc3be433f807a29d42ba8afe825b08744188f250c063f1c41987b7015e00f400282ef0c2603bc06380e10a66126c2468d83025a35f41308a7517020c644ba4117807a03bc08b421d815e24420e4c261254a0e640bf821d071d069e2268ff482f32b242ba8a5082eb228418d8986822f031c6c540af839205f441e8809022e069c0e480af067630d44ec817902e906c61608bd682eb0cec0ba4117822e07244f541a7834e07240bec17d0c39069e4198f29039202bc08b80050c2606c40d3844d03fe10cc16080db17ae3d5c17e82db0206042419a8b6b002d07262ef860317760724301812e83930d343098005022e02bc0e481b10c0610fc4188f25044203d417e85df067d072605781170392001430981b183fe043c6a781b0839302bc08b8005069a20cc79481c8867f04dc09d841314ed0bf622681ff08660b0406d8b630aa6073e2398b64839311340ff8ae70df220bc52d82c116a60cfc5eb4167882a059c1a492f10f6a07245ac41679e2610541a481cf25e102be0b380af02ce045c30985df0ed60d34419883d0f6e202417e80f310661edc36b8e5914ea2e0491a416782ce0d7c4fc437587c20ebc714435f8c0604bc1a6c6030bbe2eea0b3c005022e184c8a2876b18223d0c0b382c1197506ce0d989a685fb0d344d384091329059e1f18e29123a0ee48184117800a045c1af81790e9211245cb82fd24fa04240b3830286bf184c00284d7022d0bf621493db202e247a097c8311e4a3f1c56340e1906220cc79287b71f8e038208bc2fd000a04bc08b80afa7ae20cc3db80ae82bb2f4c5c041178892109c16089fb0e92167408b815c825f26e417e812f0c06177c2ce835d8c3220cc3db8b8114e904be30180050892177c21382c106ba04bc3a4859d0c320cdc08bd2ff022e172435b86cb00fe3aac7a680cf02122d92097c00506ba177c2ce812e86bb12041ae810f1a9d0d763018b73156d0d462ef8c88869b30bc5c08a48866f20c44198f250f6e3f1c195cc2f153d0b7605c82dc85fb1d3c00286130ec6493c91984250e9e1b5c72c86bd06ea4c544c142d78e02499a165c74510450a6e27984dd103909ae26e806e846b2c0444941d183020ec45a54119a73e4ab2002c00515e5019e0808fa0800b019c11a826b000a030454b80138bbe0742002c26b046a004c03380050232238a135c235002600f45204235800a019c0098235061e08d401e8a7704d60cdc2ef878713a509ae135859d125109ae30e88330f6e484c4c14235846a244c08cc7e3105e15d443c85ff0c06200430e811905ae4f5c43f4235807a23520d6c0c12721069e4fd882f13a5004e295801282fb167448d41778bbe255c9ea8ac682bb06b448d413393f6208c4ec412f92b24f5456440d393364f5448c408b9e522a6c4c8882f2532290c04a8a7c8027356c00980d3000a05dc58085df13f2022c2229393025e05fc07a860d04d627f482f815c8117177c1ad892e802700142ef81771ab618744198f29088e034c580806717663e1c4fc808b088a4e4c097817f01ea183400983a1026627f428887cf20ca1c5c1ca8baf156904ce64582fc802705fc223845f20c205fc5d9861d10663ca43db844708be0fc420785c70f9e004c005805f046a05f42318d4081a7356c0bb829b000a0a1c7268c1101522d5c29b80d3085217dc0379113200a15cc285850d0a9e04cc7218e5d1b5e38e469482f909422a2a069c005160227e42ef80670c3a20cc794808b088a04bc07a939302fe05dc00281a720be27f44ab93d501a5069e3068445025e03d40d3815d1f1227f214dc7b3000908d60e083bb041626520bbc0670655059e285806e82cb24a441789548117177c497879f175e29ea033c08b1ab6022c11a860d0116001421587490bbe187441985f50a6e1fec033911300de0d340b281771ee6137427380170172125427986b717de154438684ef0f4e4e542858f6d0e2a1dd441640678c3a20cc3db800516021d242ef89b912ae27e45d78b8127aa2ad453a8ac718961c4459483c5088e1adc365816702f601fc03341ad92ce2ebc4ec41a7888a0a6a070c99b1702) (ReplayFast.packedGroup 6 0x52e1d2814b185d06960ac85b527a905e638d886482c717849af403980722bca0acc4430e361d720a5c14f25ad051e19081a502022db41848f9507e2035c48f81a922c904b63008c00823b056415f40bb865e02ea06dc43d186902ee79487b71f3d011616381a6807300e405d804500e70c6c53a4045807202ec0028af9008a01cc06d8bd105822c2c41e880910621fcc2ef826f03fe04742288147197a0c9c0968a9f087631d20a3c12d153e2c9455b412d8d622b1a08ec33b186a276206dcaf9161620c43f985df0782370c2c8860117060c541f38c75150901ce01c80bb000a2be418e85df04de01cc4fc811d146d01ce0228bd10072001457c85df04de2c2c41e880901b601cc02240db93b2097461a40bb808a00e400280bb01b62f4409681470d82177c0a586010b222e0c7c5833a82971554561845710063c945a78284825b051c36085df1b8604b430085911705051e2098411149104b66e18ac314da2ac454a83290826051c35882bd0b71036e2ef812d01b62d0457c88f30c0216441d48619170620c41f387f318e904b606d86c10259036e21c843b1b860cec47982c10216036c10e82ff03620a8409a412d8bbe04b430085911706105c2088ab7249623aa096cbd5121502ee0028039008a02ec2ef812d0c02164430c88311e4a2c34488814b05ba27e20a5d36f026f274c18689d6825b02ec4858a6d025a4dbc2a0412d825a104c2ef8136828f104c2ef8503026d02ee5e880bb0bbe18042c8861910623c94586814712220bf408589f8828f02ec2ef86010b22186441e880917aa23ac12d8c348177242c06d812d028e02ec6568ab0828f140c2a0810b05f904b69b793c6817730d44038801119d011601c8005008a2be458588330f6e43d44dc4045937200e4002804515f2177c300859106b901162ef80450176051c30085910c3220c441e8f250fe62024586814b025a22844b3899113360b04228810b075210ec0c282ff263e09541bc412d8c3220cc3db842d082a083405c812d04da10e421d8dc3067623cc160810b0402312c7a681ce825b105430c8833085a04b421d8dc31ec62b22096c619107a20244198457077a0ea40968ac8829718042c8861910621fcc21e814b07ce105463a899a829710f409b4147936a155410740bb8d8202ec30085910c3220cc3db814708760cac4cd41478c3220f44048c35170610544ca40bb8aaa05e2022c1d704560114045c455096501162ef86010b2218644188f25161a058c4198f29065e01144b389911376351c20b87530d6e2e6a022c5df0c02164430c88311e4a2c340b18833065e10b422a8613008a09a404591451a8d022e1978a9b047e285a022c4150bbe18042c8861910661edc10680b910623c945868163065e10b414d8045085a0b045dc8d46808b10b42ef86010b22186441988311e4a2c340b1883d10120ef414d84150f6e083405c83f508ae0fac21c8f13029605240fd88350f063ca454d808b147a1d4c84486fd09d609141a985bf058614d40d48147008a02ec38c86950e850a6e4fd8f6313ad058e30c88350f061ec4197842d087a0c4414d874904da259c4ba844f192608ec1e3816318590a6e188843d053604ec4dd429b8c3220cc3db842d082a3c4c5c1814907420d8411d87ea84d30cbc4b389fb139208fe1e38b6684570cbc48589b501ca27d4227823f152a0b046a3810b17e629e417f85cf061608ac34491de83af2be42ef86010b22186441987b7156a1b8c4dc41799562326c4da415d88020fcc1b2412d9e52105c51e875317061bec35b83a1141e4f044b6403980722b92069c78320a502364648b81113d01ce21983008073034c01c8bd1011900e6002808d15f22444096815d02a6177c55a83490bbe1644300861700e628dc41a87b107760f2c2c889f90536060c19f826103ae05240388b5100720aca0bbc18303ad0576002815d0bbe09a20aec6010e4a02440bc4133a59e194492d412d800a02342ef812d026605740bb85fd05aa112c88991f50ca10b5657c8591069a0f44627417782ba001457c85910852184c3b18b5705c20d320aec00515f2111c24084cd09fa0cda099c12d000a2be448885df0c02164430c88350f6202bc56384810ae104b6002808d15f224442ef81330bfa05743928667025a18042c88619106a1ec49ea8a9f07764a7419f415d8bfa1d24223866515f2177c2c886010c3201cc26686010b2218644188f251392057419b41338bbe1644300861910663ca4309876304d205dc9ab813280e720d43d880730786075c16a818313f10d364e493d514490cde50b8117139102be0c280ae84d31644300861910663ca441a87b104d2133450f831f147105760ae8c3684d301cc1e182d503ae060c099420984f223ca0aec0f504d1023604689b902ba29d2046c5df12220c942c886010c2e20d43d888330f6e20c43f98427069a023419b83570412266c4ba835b17c5082621388db04120f941f3814918ea28945ab83d10ced0d6e5ab83d1029219da1abc0730786075c0c28ac6866f177c1ab408d869a177c48883250b22180430b88350f061ec441987b7084e0d6c1e2832f06be02345ab83370dee4952046c975011a08221afc07324fe0f0c0a481d7165205fc37d8779179d0d6e2ef832506af1644300861710661edc4dc8cb715690d362ef8911064a)) (q (ReplayFast.packedGroup 6 0x271c6438a2281a3025488c8095089a162c7c5861304de0344212919481a3184c3b68d291c521fe414b80d1144e4ac409388be808b0814022413ba06a466c03481bb04e2003c8c0410983662b62046c08d11ed037e5018a01188225a204ac165067a025406f861306b6042424087670902451466140df867a02540b2861302fa037c2409145023e3d0a06fc165064a0d8405dc03902ca10b419e809505820af430980bb0ec6493c09d80df064a00f48a282eb1822069a06fc13b0c260cf404a8165007202ec3b1924f085a0b0406f83f51e960b8c00081a703f62f4471483c10b3a1e2c30193d50c322aec26789968277184c19e8095057a059401c80bb0ec6493c21682c106b20c9430091451822069c4f589fb067604ea1acc33d012a0af40b2924f085a0b0406f83f51e960b8c00081a706e902ee16080bb1ea61b3c1ac92fe86f3259c45892ad13a50c464cb8327149505960be83790072191418891e910663ca40b24311800a0c421bcc4b31e3a0d6e0be8039000a0d844a940d18bc6248c4b740b7858e040c27180d1016d0b564d98c87133105f60be932d0a460b52175c1b5171e0d820bec17d0c260d6c3b18f1d06f22be42c8836082fb184c1ad82bd1e3a0df457c81b505d605f21bec61306f21d8a0bec17d06c10d9698c8832839f26f40e788a3125a23e21b0c5650e4a403c001435ba21e1d9a193c41f0bc6082a17ec3c716bd0af619e8f8b0129092629b8f8e822f063c6fb4095812a3c7408b416582ca252a08bc11700462a640558bd1123624642f1858f088a4dec0c7893c838b321c7928831247d045e0118095153202ac08b41a5864e0fb208bc591084a184c4fc8117088e0f141b092630e221d8c5d9411793f22f4408b85e3034a266a04ac0230c02159454c80ab049212cc04a893f087a2f4448b8955225e0af204ac2fd038a249421e832b025a258c04a89f685fb07143c5811713cd09260118a99015612cc1248bd106b6178417e878a86b7045c1ad4361829211143008565022e060c2da8b4b0eba0e8438b91ab20463ec2011caf900460d84309836486c300143098361000a0de626f8c4b274620721b2c015240d0d863b1932c86bf16644ce435d807a227c47d87e311910d4e2118603211e4dec30c83519efa06c204ac42d082e20cc41e8c9d01290af606283a105790d2e0b985a717d90cae2f085e312c90c4601c89508503323c7884191811e005a011caf915320d741a98bd109660d2c011858b032216640728603050200142958ae906a20c447928a2d1e2202640bf92d485030cac11982808323166429589a88047111430189b90bc60314958937b0c3203e407d88330f6e3af478980230272149c0c8800486972a6457189a3069616642958acc8697108c2f084450c064dec847861910661edc0d881bd069506461d581bd03221dcc3d5435d815627e21adc9e7061a27421abc48915f103b607680b100dd0af621682bd195106c602781b104150d4e192811c82b3063c0ac434d831e1f021a5c52700710bae29185b0834b060c2ce81a4858718ec98d40ab81562ad20e2cf19007103ce3088429104a071493640af81e605cc21683d50ced02ae05780ab24922b920a9c71b11e502be05780ab05860bac2258153026624620a9c2eb058626e401c8f1902a50bae25982c395ca184c3b19357137108ee79487b7084625dc90587530172052435b86d8815f02bc055823b00722c044a0423b8a4e02be11d80ab05860d2c26f86110bc617cc05787490e222be45a288330f6e0bac20f92bd041623f40a4844b1652334a175c7111ea629d2057c5e305860d2c57c8b4510661edc79488350f620d344ab8ae5122229d457f842312ee482c3a887530172052437d86b716520bac56380af146d0d3695e891086972be42c8858d0657148c4a340ab81562ad20b7c72500062a1438d8a94815702ac195816f26e20d26392833f80060cde57c871b158d0cd6578871b158105be227832f258a0f240cd8a63064205ba195c52704750c2e2cd861c85fb0c34539423b8072255a055c30b14fa02ac18588e4835f2e7c0b140ab861602ac9d7832504760c1c22a8613017606bc8f488330f6e264487a8a9284774ebc22a8613017600e44984105a56e43d205dc5f90d9e0412055c30b275e0c9405d899101560bf449840bb8b1e10b45a28833107a202418e8c411536285c542823b01750c2e18a891086031d2431742ff8b1e2be217ecc8300710b862b68e4285bb137c291828700dd0b5630989450b623932161c20109110afe4dd8a77257a244a15ec09510650a862d3884285370ca422084190fe90436953816d02190a662f98298850b023c0f2854a843b003c00581ba838f37446e681c719f504263a48d4f1e860424443419983da02649824193866a05848b241058862325a067c105011e033a0b7c1010132057c0f6410b8582042a086c32d03d904165818c1b07f6064c0cc81052199033e60d810d0326066406781348217302c61e84510216064c0cc821d019e05ba137c32f23e505be04c813482bf057c0b7801684db0f3c5af426984760f543e6425b8926169c87d425587560d2a122c245002d0926124893e847f0fec0a1422b886a1b2c32b875e841f0c5444941fb87c6069c1f041d78582113435741cf937a228c5d541b182723cfa0d4c43317ed) (q (ReplayFast.packedGroup 6 0x1344c14027867a025459b9283002a1e2c29b85a70c0605cc0de8a5715c61084013886f10f23c943c28ab91346110c10f804d9e4a06c41104027a79620bc37d90b715a9007619e8095003a2cdc941860302e6184c1ea8099004e056408181ed087e4dfc026807101d232a42c581f302fe130478840e98c0606cc4018f251e220b540bf85e3102207ca038c833107a03a43db8f29101205fc0f981b30b1617849af8b9f00e1013621f8603037a06b40af8f1102fe07cc2c58619107a20240ae804d0229040e1ea832f04c21fc49018241002e040c1638a7883db1e2c301861b10623c9455c8c8715b50566941910e804f025400e809907aa2cdc30181730b4e005401381f302fe056421f937f1e223c9440184bf036726dc6208ac482bf3c94401937f097e05764c28c41149d056604a9283166e0054074860303f503a630188311e4a3c4410f844315710356301861a803b00740ae80e903da06cc06a8159247e2be20acc095206e085c37d817f1e221f0c7948a3d0636243a06ac15d003a03a404a817302b207b40d9860302be21bc06a8af923d217840e28a4e81ab02541ea85a7206e035437d8a3d119e299a0d9c095251a2b920afcf25012a05cc00e80e902b2057c788817f0366085e65685f707aa05cc2d3853701aa07cc04e871282b310bc1ea8159000244e2074c095003a0f540ae86030c2607b40748455228a08cc3d28af9042e0cbc226826105e20e5c38b817f1e221f142c791e9104e15ba119c9ad0c3503a60f6815d0c0603a210bd1e90bc2178c0e2899881d303a40fdc78b0c3507b604a801d07aa180c0b988311e4a06bc21f8f11044205fc0f880f50b4e0bf40d9caf9190e2b1a0d7c0e915c9057e0748a5a82bb1c4404a8173003a0f541b58b61205e05741fc83330662090c0af416b91e64ae44cd415fa5ca41f4182415987aa10bc19787f1008a480c87c801681c707dc13281ec81ab45f40b5842f20ee17ec10b80d501c6053404481f2822b26040ac897a811b28dc1d582fd158d009e226802680e310fc20986030c324ac45c1937b107a0c5c07a83a102fe20244b98b5f27d62b1a026c43f0846180c30c92b106a24dea013c2610f2d007604a801d004e1d24218804d02e6312c388920d06ce4dcc1b481eb07f20cc42af918b006a41f2026c32f0792057a013cbd1004e01c400e8095035e2be48be804d0b320234480404d812a05cc0268071004e06bc57c823307a6162c82686fb1f1604540fd860325ee06ca119c77706ba4be447b41fb812a22bc44a87e30b3222b411988aa835f163c038402797a202540b980710b16013400e8115004e180c0d7842507a647c482686fb03f6023495c879283f717840d9cf8d279506be04a8613228a0bfc8be87a5011a1d9c0778bcb06bd009e08a809502e601c42c5804d003a3e2c0d7842507a647c482686fb0b32023401341af812a184c17f895d13d245143f187a513c50456038804d003a03a408a41ad8bc2178c4c24115812a163c2cc8af914a645f4046cb31022a148c077407197a201c4026801d1f1606b407492f70c0618644198f290f6e0cf404a81bd113e23ec0468f3906a61bec221823b079223b20d6c09502e64bdc4578895114a22a43f1842507a622b4982840500fa20cc5a281ac80fb3ca411d86fb00f901c65e8804d003a3e2c0748070835b1e9457c40e9a5060252068cf8b13a501c604a817300e21e2c0d6860301a2186441988371e521ff40d784210aea4aec9e58753133e25bc37d86b71d3203a44ce93070d2e12c20d7c6030c3220cc79487b7067a02540de897d06a6484c79c844314aa1bec9bc83c9047506b64e6895d25564aea0afc13b260903464d292bb14b101f679c93cb12b501365e88455003a025430980d10b16013417f81730a6e057c12485f3046611e49c280a30342018402f81f117821d9c461911500f9057e0af8897062e22620afd3ab118222cc3f188ba809b057c06884550c263e2c8a2809505fe1e94026417d8df64132068c0d125ee06b4301817d0c3220cc3db8f29077e230444b81af116506b67c588b081a3057c0d68af908aa007404a80d10bfe06cc2d385370f4e17cc11982f7014506ce7c58613009b03bc02687671b1506b630080d102bf1e3418e831b12d103467c5832b0c32057c419404d835a25844e7401d812a007400a8bd10366162c00e809501a20f4c1d081fb0c0605cc0f7817f04de01341ae8777046623da026c78b012a05cc0f7817f0c2645143d2876701de013407a938e84df4dfc14f41fb812a3e2c0fd80d082fb180c30c883d101205f413b93ac8367007404a80d107a6184c1b1415f8f6e0de200ec0d11f162be400e858f012a0c1c1e98af90c020f241d081fb02be06cc0ac9378836706cc12fcc870f8a209c5aa415f8c02057c9d388b683f70f4c3fc401d867a025406883d315f20f2417786130ece1c9469480030b1e06f47268cb303d237ac6ec8139009215b400e8e431efe386c1bb86792346097a0acc443031e05642da937a83670c7418b88c682bf1804491843f26f62e0c0c7815e82fb180c21f8b83063a4dda0b2c03b24c1057e2098a0082770cbc901804502bd034604a8f371f160254068813b002a05cc625871103da0d9c10e9284827703442c58f8b012a05cc2d385af03da2be4353813b0c02331430c88311e4a) (ReplayFast.packedGroup 6 0x132087c6a71c0d01360268ae4820316bc0fa40df83fa063c06f404d826e043c08085e30c06013407a843f04423c944018fd907421f0c3db8f130292038c3c68009023a234447480930d6241f40ae88ee826f022c4e9808b01aa043e02681370c0603d421f82211e4a200c087816725da04220b3c30d153105760ca8192826f0134087808b026d040602680f5001205740808603087e0884792880302ce104c18d92f1076e226a0aec04d0202180c07a843f04423c944018009021e05740b3d2ed12f105761868990809b057452d816702ba01340be8603257223f20bec15d0116279a0b3c9a702bb05740b3878d011605e618d89d28207040c30d416b8c0603e20b3c04d122105764c3831b009a2282029c053199904260048a48809b059c0ae804d0212296c301849715b10426084804d0c2605e43b4932d15be14c40b541798e921e942c78ade82d71634568410982ce178c0ae86030c3220cc3db804d0a4e04220b3c04d134d057e0d0846c82bb022c02689ea81c30814070404d809a16642958aee82b32ba43f18aec825f022c4e941018116259a026c527009a030e2f185df135d013608a843f0c061864419883d0f6e202402692ed0012030c523404d809a040208ac08b13f1040e21f8690820300244c9404d887e180c208937b170605fc1d183b3009a04041368ac6820305f44b440e18be6177427182988117022c0708b8515f103860458af90b4e14dc0ce846d00124b0c0898f93258e07bc0f8867d01260f6a047c5370b4e121440e408b81c2022c78b80090d56023c0818a48811f022c78b808f251a3e2c055831b0229023e045928d011e235447e830d020104563008bc915cd041e11c861a820718045e18a7682033e2c47240fb801203ec5578497149103ee2f192b90c3608e453440f99212125c46a40e9818e2422070c223011703a4300808f24a2022a06fc441065218041d3858f0e360a6c1bd85bd0fed023e9b880df011e4dbc561408f81be023c56392c50642066c1e68101032606440e5408f81be023c9b78abc811f038430080df0a4e03e49628c3d0642066c08081931f26005c04781cb03de0e842c580c5168a10f408388331fe6290a07cc5e3158229445bf91e881c3037c201936f1335037e0749371025e10ec07485270012037c1d180e126e229b45bd8af081d30db42b2827881c3100c9b889b481bf02ac4268ab081872e04555407d887a2642027c58f009d01c638d899a809f0e9c0bc404d848e263200ec763245d00260268071067a0074055800915320c344f3833d003a02ac0048967067a02541e98425003a008c055804f00120cac8f488331eb6059c4fd4071867a0074055800913a5013e19e801d0156002404a9119004615940704009867a0074011858f0011013659b80948013025459b804d0bc6178400489ba809b025459b833d003a008c300861910661edc54c844526f6062484780fb01f201340048095037a013c18689a7276e2c849e4404f867a02540de898725a2082c590820c809b0cf400e80230b1e0cf404a928d001200740118565009e17842f191d50099013e04a83d3084a007454c844502e64dec0bf804f03320fe422e404f867a00740118a99088a4dec0bf8095084a4a340048565037a013c9238bcf21522c8a027c44526f6063c2dd88f106a601f2004c33d003a008c027858f0011013e19e8095166e037c88c801d1532008c2b285e300e20c340e2897a80130cf404a8b3701be446400e8a99088a008c30081bd211e18649bd80f9106220cc0c78f250f6e013c186899706224f240618008809f025459b9119009e25ea06fc0950c260f4c5b083f904a1034606892f7256a3262068c4450c024dec0c7808b82d6294203ec44526f616ec0c7889c809f0cf400e8023153211142f1937b031e294200ec01d012a3e2c59b8967012a037c068834b02060f24027808b0bc62cdc00e8f8b13ee1f8c4f7807d106647a44fa40d1809e022c068801d1f16178c04a8b3713ba310440287b71e522e7c3b7408b8116034206fc0d1003a3e2c02780d5863622c2068c01d012a3e2c94189ea809f0074068404d933207144d9402795ba071455d401d812a013c1e481af166e00740139119009a05f419e8095166e007401381af009e44641e4804d26fe180c0de85e301aa18642c580df01d2057206fd1e915ed03569bf8833107a1edc404815d272e0efc51a404d930606b49bf843f0c060cf404a8173037a013430c858b209a1bec06a875101d2045443740d5a3d229aa026c1ad26fe20c4419883d1e4a1edc4048f11009a4e5c1df8a0c809f06bc013801d067a025459b81bd009e4dfc06a81591006201479287b701be2b1c64389b081bf0574562825515ed03560d7833d012a2cdc027937f087e009c00e92830c0606f40d68a7302be035406f8f110b1603a402691e91301013621f8603009a12fa0acc31712e6310451140df8c06035430c85e312f6097c4c040d5907a202406f8983077e3f62038c997038a2682027c61302b20252004c221043e013c09c8008804f007419e8095166e06f42d380150696009c9bf807101aa03a40ae817d862e25ca0aec5e1087e180c25b8115809a2d62074c09502e61edc3df880510f64e5c51e83a102f9035618b8a3480e34dfc21f8603035a057c7888a7301aa10fc41888330f6e))))) (q (q (q (ReplayFast.packedGroup 6 0x4c01183250176115421e83150119030e30984668177004c04c80bb0af2030c08383131471041e04c80130402184418082148187008c009803d02160c9205dc0130c26119c5734071813202ac0848071000b030c05d80051232253c44980d1020d01c605d8013064a030c00280990216494404c80bb00260c9400280ab0e4a47a4001883300e21edc20d88db0669043605d89a72736178c95b85ec821749441044109813202ac07881090216083c04282a30356254a085c0f3128104260848099015602ec00280de82130264078810b12b24a7c084410b813203c405d810991260c543088109089649b4099822702262564866839300250426573894102d2004a081c48915bd0266066809882031224291830b15d503ee48d8be113b1023645088fd011a23aa04cc9f901322a62037c06f15f102664888beb1e4a20c404c87870bc648fc192801301f207fc1ab40f9a7ae246207ac489121502664888a990bd22bca022c42d0792011404c832f2272480c12240e78bc218042088039076a1644096821b01ce068c419814907d21fb479483470ea608b49a540f19f32004a026c7b70bda02e40264005800a00f400940ed85ba00e2071c31f064903867a8800281bf0c7c57c40d9a4e202ea06bc59102ed0356341839c81a318044a940c5a58e2be203ec0c501561b7c03e8c35019f201c4008b0a810b0cf4580856500460212066c52701750316011936f06c1030618f8958817700e40118956810b184c9b7876b07ba02148078eba811b106c2f1818e804714ac57780130046042c046932b17b61a9c2cc89f90c3a20c47928599158e28dc643869715f2169c722408d8026008c08580bb0b32178c57289f92562180c21f937b01ea03140bf83b7077e023455a40238182184c0118763245e1a9c72a8697146d008e06080132656033454c8599050e02ec2f1801313f22b1c3018445038a18649bd8af9004620cc0bf8ab50f6e17b405c85f50b4e0fd416240cd960203062cc861d106620f43db8809019a2b9405d85e30026105412e80c108ae3af478983bf0172052451b82691569033606780128183097497640bb80263e644dc409b81c20a6204cc3c90275009e30780268117182c0d440698406075a029c1bd0175008e19e8022807306f401c404d8e92055a013c5a70521007626384fa802729d400e8013022a01a430180fb02d5004e2918012803b14ac009c1150c06007403480132572240a009c11500d2007400480130c064ae42f188eb0b321e047a74013809a01a408a8603003a1664009802708564ae414380f900264a3494a913f11ca03443d2890a804f17d4009842b022a180c03492b9003a002493988eb0d4e009c51b404d822a01a42f18603003a186c41987b700264a3415f4027845e1a5c703401d8026184c013801d004e026400983d7022a4a340048613085617d412892691ff210e40298b890116026c2f1841f009a038c2c581490075026e4c98ac71362037c4c6408b8b4e14dc0fb8b470ab1009e51b8069004e0024309808b155208bc3b18e0b171249dc819921710ee4c1c0ac408b804e184c35387630d2e3952034c0690025009e0098115001210ac2fa86a724e6009c51b822f1c0e020e34b8aee804f01a4353842b1552287c20f85e30c0607f42cc86970c322ffc7038e45106620042d387b7004e4f241e68447059e3fe481a828b15320a2422281a480d34a344dc4065891214ca029c09905760acc341827300d2019408081350d3e1b24078404d8bc6180c07181f5029205fc83c83268077180c1b28618804f2ac40e28a9e8027004c01d8a5a80270134004816d00a6162c0098603004e177c04180c10c3620cc3fd858f01362be2013c03b026e2b62009c053009a05b4013803b026e022c4f188a90182163c2cc801315f227844f4827b0e9203b45a8409ba06e30ec205846904d613c2029c05301060304009804d00763c5c5714083804e00ec47e4053826e0134004808b00763c5c06a4027807604dc0268613004e3c5c04186d70eda014c72c40838b1e1664569809b1595009e026813702da40b406b802701360362013c009011604dc01d804d1e2e0354508816d205a033430c88331e5220bc4f48aa3004e0574196891f010607bc08685af079e2b3c51490330d2e08bc08740d59422278c5508ad70c060dba066c6010c062792029c6bd15c500ee06680530c06177c081803b0211033601d813714d1026e0b68c3b02ce40b423b80cd0299014e097803b81aa180c04d85df02fa00ec18d80090322104c20e843f10063c94788817f19a2014a0c8c31b11d5035601d80d482cf05b42d38537042640b40f881ef07e203340418284813705f409b804d011600240b389f10c0600ec81b8c3b204e026c18d8b5b11cd026e2098aad076e415414f403b82fa04dc026816d0b4e30ec816803b019a03640a6809a831f18040ca417d81164f1c09b804d1e2e063c0be8af0831f022c09b804d1e2e06449e380090d5610fc0b68193033220bc0c788790b1618520ccc43f1e2e104c55b81958b1e33320c9cf1715ea2d6c55741918c261d9c36b8e5913ee1af44f8418f905e1af44378c531e4a0e84140417d8aea2bea09bcae514ea0c6c02681ff091205f409b8af9001248fc41e8809087e4bb4475417d826e035604580d482cf3c5c0264137a552) (ReplayFast.packedGroup 6 0x2ad45078a56813714dc2778fb7032e026a05bc0b71bea15b4778404d809a2c12081cdf11da615ac77041018f32268a03ac07515dd03ee27c8fac80e701cc53440f983ee06e44ab40f582820514048c1ef012103ce3838ca681af05ec06b40f1855e1a9a046d045011a11fa000c0011f4a13d47d640ed80c2142405d849881d32bbc13f8e3881cf054c48540e5985e053c91240e3839e2bba05ac0b50d0d03863b0800881bf14dc86040dd81be3c0406e8f0c81bf037c39687391df9037e781872f1de503763998efa812302444ab40dba7e611fa06cc5f11fd23c548e7805b0451035e388937281a70eec55a40d18c6e3192067c5ef001103365798a0b0d7a28d2039c2cd00e603a2062c0c10525030e33a90de8183136401f8f2a817b14a414340bb8bd6406a05bc5670ad237ea055c5ef045502666f38d21037e375204ac71b144902460e38091037e07346f140919a3a070c684408d8cc608c2042c3bb26d5020630385a9059101f60cb8161252d01ce06380bd135d001e97780730016001a039d2ef264a30cc5968283163100e61e0803880e314242ee406987e2474a002c4a9101620ac00285a080cf001454640638c3e3db201ec0e10079012e69481bf1bb1004600884e70095014e08d8d7e809f0fbc8ab404d890e31140014045800a14b457e40418082018c5d88eb10e6e3bfa020c6fb10722ec4778873d1d6500f67248e510e66000a011d28d007a17c478b8022807b4a3401d80391f320c6c0028a70807700144864039800a2b82011c7652521004e09f845280132bf4002c04d1f16001404a8067009a0024216801300463d8c419803b1689008e0098005012a008c026800905824a0c02988a112ce269c23281630d6e055418e897480270014004803d21ee004c0028095004601349418913007227ea01ec0130bc6001404a80670c02008c0269283007a27c4458810513d500f600280950046002408f80130bc600140048095009a4a0c309802300ce0b04216833d228a01f47a1878d010100e63c68ae68027001404a80670012014c02689bb12ce004c0e2899a80271d240348044800b2ad401e80131ab6148c0298039000900f6009803b8b1e019a009c0cd007a00ec0098041011a178c02689591592052c9ea817f16ba27ea020c0730027013c2f18067168a20cc3db85ed0172106c0098053009a184c03880911eee244c0208c17249d01c60278067168a20f4404831f15ce1ac4564404f80ce014c4cd804f137500ee01e807100760212048c04d064a109c2678b44807700ec046c099064a4c54449931d125500ee026841b0bc6256436f814f15f200ec9b089fa810b01c401e807380a626ec029929910f2200407c407180e200f4042808d012202641928af900e64b1c3c680fa81331b7c0604091912623f405b86df0189023601e8067063e2bfa042c0531376269c0718174807b0234042803d0156014c19286df168a403c002893d106a3d4c1d380d2807b178c026801300ce00f43008b45106620f43db88090bda02e40488f770e4a1b3c04c8cb7066a000a04cc1530005024602980c3021a1ac456090f511e50216046809101320214055cbaf0bc6224c08c892a810b014c0268325010a1b7c0024099813201cc0558af9258e02dc3c68178816f224c07288b08157180436f8893257624aa04cc053064a1b7c0618004812301340468013176a004c0338b4510661edc0618911196e2bca042c42b0109023602989b8810b0b04934931280e7014c4d388fd14b64aec0268f8b255501c60268bb50025014e038808500a62ad2038c04d010a00e40388455076a01cc30980910ed2023406e80b7028e23fc59c8e290612098c1ec408d811a27e2039c085007207fc2448af9010a01c4048891115fe039c0394091810a02344fc803901320132046c085007201c420883b525e2201c40086d303fe0402038c08d010a00e40ff8070811b02ec04680ab010a00e40ff83570aca1c940488ac6815702ac57c80ed010902ae04285910c3a20d43d888311e4a00e402683bb015627e461b812701ad02365738085011a00e205dc911010a00e406c80dd1ee62b9a055c42902210266308824a811b184c321408581e2255a040c34d157901f602688eb1162069c0e288f280cf004c0118324809b2a6404c80ab00ce013401c820100e3122406f406781320134033807d007202ac100807080fb03cc01c4067809a00e404c80ab0402019c038c07106ad019e0338aff009a00e425d834080e31b7c4dc4067809a02640338071160200e404c80ab0402228436f80f480e3019c026803901e60262033c04d00720264055820100fa01c4033808101b620143db86e3091226d2040c03901320804081406781561b7c0334071a5ee01c203ec04d00720264040804d0072026410088fd01ea0264055804d019e036a038c8a10a0223f2033c07d134d0136033804d00e20264055874f04020304244895280cf0264055804d0026008c071404d82120264055820100e202344ac8749009a2504061892b0636224c04285d112a501360848071011a25643a4891901320804026892b046a4ae42e880d0809b0424038808d12b210ac04c80ab067a1b3c026808527b2254c53f87e9047a019a026c10900e202344ac89190bc602640558201064a47a441986110099023604c80ab067a)) (q (ReplayFast.packedGroup 6 0x2646a9851519da032460c836d0cf23d846ab40998d5a0bd433a86e0811700ac15382b10cb6190413a808b08e2203440a8f310efe021c69580590cf6306482c8ce90a2a34c2045c69d02060a9c158827509d201144ab85330262021c04587c91e623f5404c8d3b1a1e407c0c280aa81330a9c1588d0d0cb2195434e82750c5202641698d3f27fa407c82c80ab030a344428a809682630ac432d8d2f023718a469a408b89d21a74022853302060a9c158865b0caa09d404387c91e623f5408d80b51a760b4c02c905910e6022a08dc2a70562196432b86350c6609d431286290236158429d8d3f17ca407c177836d036e06d41c385828237159469f80ab80b20ce2037c69d09d201bc299408b99de34ec69793fd1a9901be02284e9054e144c288806f08de02ac077808a80df17ac28982a70a221a74022811b09d20ac432d86590caa195c320827500de058c045c30310260472037c5090a22144c143860903fe008c4ab806f0ae63a0c2a182111e2a10cc984406f86060a1c1d0811d08660b941fd812d1b6a01bc03a8d3b1aba357c6778d61026234ba037c8e311b2022c03784171726229a0b1cc7d09b23a0a0b0c627052902d605a8d51020635720aec12d0bca1c0416541599cea043469941418c520532071c0e3208a05020abcbf917e204d403141558eaa48720a0c14102aa043c0898d5c82ab35440638ed48283359c77681111dbd04a66948e390243043472140fb9ade3b940868ecc816b04d40868ed4816334740878d1a80c7347c0318d1c813736146c0812f1b0d025e6cb8d95021a339204ad28f261d020603a8d2880fb35ac0978d4a80c704bc68c40539aca35ac0878d58809f346c0818d18804b015401790aa800300240a7807d00a60f5c00080250252000a012c0250a52018a012c3d70e4a1a6480a861f0c7a04848b98025009e31cc1294001801201f41eb863d01521d840a7808100061c9430f86ef266a181c81485eb0a6e41bc33f817326a2156c00082b48103002403e814f0e2e0cdc04083d702ad020634c8081040a175c10182990085020632b85eb1566015c66b857a80fb002403e8081012d01f603e8053012a2be204bc053028200247cc85eb084e01f40a781210692181c02b8537032e025c22e83fb07fa0ffc2ee809b0161025e004807d06922acc289853700ae17ac0a7805503ba337c0aa855b0cc6470a03ec05321c200240a781210282417c8cc807d009f1c9404086070bd648b429b804f0bb22e6c2e690c080fb2d3462e8a14809f1c9429b922d1f3217ac04086070bba025c1fc83fb08b201f405880fb09ee013a058c4272182456417280b118fa099a04bc7250a6e181c2f585dd0102187c2138f5b08ba40a479580c109b207740b084f5249a025c24880c480a700240a784491eb64f4405a845d07e6014c1a481590c3e466481486a882b31f1c5594053801202d40a780530d5204a4001872500c6132426c41299eaa389439b8e4880a7002405a8f5f251a11249e88f5b029e048416193350006055c7b5852f013a03bc02987370251055e00184e10e6e1cd472240b587ae0154004844927a23d6c0a780b503de17ac0aa840b05864cd41a486071566026c289851100860b620aacf2b069102d60ee815503ba0f5c02a800908924f447ad814f02c205c41a4860700ae187c11b9029181202d4261415587ae0154004814f0df60d24303805709b2493430f91c30a26337a0a7c5ad001104de09b8d191a3e042c68d414b8106347a094cd1d0252361205ac5eb0a6e493405a85dc828305045208319142905061878313141502560b780030626025209dccc9063a0c6452b4137826e38bc0868e3c826f044c0998e2a826319d406186ad0fae1f7c37f914c822f4a344ab40b789b6053202ac0090a520016004800503ca0f4c02a80810c0e0f3405b8cb10c3e40a479540b78a6e0156004852d000a1a9c00481df27d20f340f58af9162e045402a80b71de22e349be82570129015608a81410106045c51140058012077c0a38005221204c409d90c8800b051c8da80050012077c0f5828702822ff47228055022a27ca02ac5eb058900160a3800500aa04dc01a800903be07ac0f2852508fe051431b8af910ce013487485ca826f00d400480610a5a028a02ac14703d604dc0a6883f00a904de0a386a680ab00140a3800903be07ac296814d073e000c57c814b0a2601542b5812f1bbd015603080a300320e7c0018b8d1bc6368c70981371b0a06240c680ad220201520a6c14d1c7a39140818e2e800b051c353800903d60794292814f02aa079400481470a4a053c3538287037a07940f58565000a00240ef8627058900165d28bf117fa00145fc41559c9a38e40978e54829f00d406d414d829a043c0978e2a829b38ec0858e2c829739142b58de4828f14a400441458bd60a720a0c083138d04ee0f281df0012182c11383ef07f200cc09d836916fa1c443b2413b801249041ed41318262442209bcb8d26fa09f209ac4ab15dd04ce2568aee825f12a4577412d8b3e2bba08dc46b15dd04662ca8aee822b164c5774113894e2bba088c4a515dd043e2518aee821b1284577410b893e2bba081c49d15dd031e2578aee8137169c04d40b7816e040a039c0c700e5001e13a800681e717d407940c380a2030a084c1210045041e06793b4820b) (ReplayFast.packedGroup 6 0x4d490480391de9011e043802900ce195432b869d0cb2196c010806d008e04846944047808e021c01480670012195432b869d0cb2196c010806d04ea0aa470d8e0b00a2272c4e087c91e6203240f3836d1dd613643934047810e00a403380090a4a1a7432b86550cb2196c010806d04ea2bcc276808b0f923cc442a80590a2a011c15480cb1b1e02646c940478d3a00a432b86550cb2196c010806700da0024292808715e613b413a808b0f923cc402c80ab05a6145442a8047012e0d0c0378e42815739dc6c6810d0155022e04589cb021a36cc6c680ab819634d202cc0290cb61a7413a8dc11b6604344e58cf90f920aa47ea8db700b2079c0558dca810f019c01486590cae3b44004873d0a0d01be01086550cae1ab43398009156a0414370852d12fe07e2036c5130a22021c1548b8d00da0a1c0374039a7ea00e2037c50900121494296938112224fd42ea873d00dd021e13a830313fa02d40438e6b1d460d0c1698a41141e2ad2043c103020e19d4061808704b242e41b98dca820f3c246e4873101923c2c1b890b91bf9040e3eb87d91f46215c4e580991d0102d67478dbb1d9e026442e80c2815718cc31b901f20da02aa04bcee7021a35d2043c675018646246cc40678d3a0a1c01480210cb6196432a8ea51d6a31b4737827513961f2442a80670552350408681351d4e3abc2848b8d27ea0022033ce8901323adc2888515010d00ae2bd93be8053008432d86550cae00a404b80090c520024015852d122100ae34e82870042196c32c86570056002429280430c663874589810301da387a014c0210cb6195432b80970d3a195c32c8065001214b448880b50052019c289873d0b0d00a60148513098502d603280b50686196c39e8e04816b1a7432b86590042019471a80090a4a14b44888043050e196c32b86331626040c0768e3e812f2ad408393a91e3e1d92043cea71d1239bc4e08db8808f011c6bb406f9aee04d47684067809e3474283810d1c75013e0278135022238aa015ce211a2e04d470e4029805600a2023ced1021a3ba201dc1e118a24642015c02b1a92040c6aa402b822204d476040299d8e3b640868d60804319541588097005600840938d20804300ac04b8021054e1954288802905f20bcc74f40298042144c1538511060600a41d086570d3a1a4c01d84e9008a01bc29983d707a2061c4ab88d702ba238a01dc03b0a4a14b446e403b8076149c033402b812e00a401082a70562196c13a80b50056344c68a89cb1e66046a015c0b50cb600ac0328e0a8057025c0938047005202d413a89cb010e1f240de8f31012e0084153827502362fa470d86290055046e31986371832032433c836d0fa6000a05ac09700520084153865b0d3a02d409a81271c0a384c169824f0a22391a05ac021012e00a415382b10cb609d46898d1513961f2479880c30a22348a04bc021023602d404b8513054e196c6cd8d9d05a6093c6d4411b8a2619546d340b58052008428982a70562196c32a827519d633a467889cb0f922154288809919e5025e01085130562339c34e8029026a008428982b116ee161c0a7802b0c5236ba014c0210a261964014864b00520084153865b0cb219547188e031c1e0b4c12785111c65021e00f88510c9900a615886591a3100860148659004238aa014c659005200841588d1880531a7408880290cb2008401bc505001100a601082b10cb2352c76186550cb2008476680210cb61964738869d0cb200840148275003e19343e48f31164e2a3c6dd85151d9d00a61538e8f054e3a2c1588d37022201947464021854e1a74014810d006e008400486291d25008601b869d0052043432d865504ea008400486291dce2c9c3eb8fa30115008601b802900421a74086865b04ea145404387d70fba3e8c3c780970c52046c4e58c1d016a36c208dc0370052008434e810d0caa09d46018dbf016b00ac0de9208812f00a434e810d0cb6195413a808b9cee272c77240878a2a1a74014810d04ea021c0458eeb1b8203241b6861e811719e44208dc0810f00dc032c629001100de34e8029021a04d415382b10cb6195431b8275016a3a4473989cb0f923cc45938ed70a2a36f40648c1906da19e47b08eda80530a9c158865b0caa18dc13a80291a5a34e46a88131139500ae34e8064805300a415382b10d3a040c01b802b1a762c640f4806505620a9c3148d3e806f00a4158865b0f9200dc697811b001100de15886550d3a190413a862d1396463416687ad1806357467081e9006e01962d8804500c900de01b852d0c1249d2015c2750d3a0ac408180290cb23cc480f836d0cf6306402c90591faa025c0558565005616c4304808719e62cd4599850d0a85021e28a850b16122c1c2a1402b90e633ba014c2a70562196c32a86570d3a09d4043802b005205646aa8d3d1ada19344e088610f9233d479890590a2a35c2043cd0119fe33f46818059005a19344e087c919c63cc482c85151a0900a615382b10cb6196434e827502c6040c04581bd079e021c04b8d3b1a56078c01481391a15021e158865b0d3a09d43e4880d010e0ba469784e9008a216204bc67b00b23cc47ea901f20b2306405585650e4e025c28a8d5f1ae6078c1bb8d10812f33bc67b81e306ee025a0b1c2a70562196c32a863704ea34b469c8d51010e04c63e48f3110aa))) (q (q (ReplayFast.packedGroup 6 0x1c066400580ca0054009800b01c21c2c05592190dae1adc00285130a2202cc809807f1f12006403082b7057202441a7845905b50066009800b01c21b5c002870b01664864391801500ae126200ac0130016038438586b7050e041403f802a8027002c070870b01560052005c00b00b600540098957008a002c00282750a26144401e82cd025e0064020817102ae00c43524019822e0a1c2eb853727de2be408c80371c26391c72281330186018c3eb86a51f4600640198fb91c090056005814c8027002c0828013002a1d540348558802b002c0098015020a03ec35b828700fe143403485dc802b002c05b810501f603f4368865d25a6157c0f2810680271d94009800b00f9004e00585110a12144c002810501f60a1c0768093011212645c6839f25ce18ec38586dd25d217743aa87590abe02bc29d81db03ca3ffc112839d0025002e7d2865f06aa037c00a804500150056070845b0dce1b5a005c7650aba0014822800b2436024406f865f0eaa031400a8f8b18a20f3c0434015822e055429c80150c62047200acfa5243641142ae8015000a1d3c3aa865f018a038c36e82cd01b62e3434680c101e7358c77881131db5038e12680ab0d060b3406d40158cbe1d943aa80c50029037e90d855d01f1036e33480190122037c0de8e13036e0db406d40df81f2255c1e78725000639247028dd10dd60d1438240db9a3a392416f8e0480b702ac38587550d020414032805b0ab1035e6288fd080fb00f43aa8065020a487407986c50d9618fc03e805b016d01f6340806500fa032e06d806280fb01940718062807b019412686dd0dae1d5407981630e4200f2034c065029a016e29d800500ca00b412680ab0e16172c3aa87590abe013c02d806900623ffa034c2af01960b8a020c10500ca03ec51f90c0800b01140024015822a2be2002c6a7000a019400a80b70a12041407d86b700fe010403487550d8a1b2c379803c80d31d9409a80650d4e001400a80410d6e01fc05b8105050e0384213913f0e1648647bf8001005602440fa83d308b204fc46182db1945010636b80e100f900560208135000a019435b82871096197c03f80690dae1b5407087590d660052034d21b01f201a422d87590ec901a682283552436024407c865f0d4e050c37380d701c21d541ed838d00790056822800b2436024407c8069010e0f6c00a80de80d30dfc1c24041850e041409a8f8b000a0104032921b0122058407c83550cbe212c07d8f35040205fc2868fb300d21b5c070811c80d301a422d842d07b501a603486e706d203841ed417f8cbe03f49988f0f047e1b520b0c2010a2600ac9988f0f047e1b72020c02701f63cd43538065016e144c3929103225a1d943aa855f03ba010209ac00500ca255c09a816102fb01140aec075122104d60ae8135000a0414032828724364114007800b0122080405885130af63d620b0c6a700c505764ab80050d4e01940ae413592ae00143538065026a057668f8e45039a036c90d8dd2826b255c00286a700ca03ec05880451222142403a8b1100c6058490d90450a8a05746288090800b01142ae810500ca0a1c09a8c69000a175c0be802b0c8e1c2a0bec55d0d4e0502002c13518d2019405380052156041417b4135814e00142ae86a700ca07c494980610299041e2e585370a721524874804081c7031c099803681b7391409a8e2e81831adc07180c115f202c472285671c7902c605880c7022638ea04ec131022e1f2a04ac11b022e041a008c0ed012a027404980d501b6155c0ed801082f30814176412f9b3e368c0978da481db02540bc809d01120484098853702e2076c7c982871f6e081434580ec82f3048429b817103b61b3204ac179012905ee34080aa812b04c40908045022e14dc3d382f702e2025405141798262048402287a722a900460ae81630a6e0484098815f175a3e4c14380110189037e09880de80f704c4055805100f505de29b817082eb02ac028879a81bf045c06f4087843a06ec07a81448013021c004416182c20022014c029001105060a08008828b05140044171a23e0022046c08d001103b607680088183030400440db81b60022062c0c5001102ee05d800882df378400440d981b200220b6c4b5001105ae28380088197032c00441698592002202bc0570011059e559800882c71364004415d9e5600220acc187001104ee5d380088273490c00441318c0e0022093c621001104862d480088237182400441178bd60022083c62b0011041631380088207189400440fb8c46002206ac525001102f605e800881930024219925c816b168c00440ab8d4e008434f4099888e3c8489f404f809e347471d810d1c590036006800b005e0c2204ac1db0129025e00481170a5201d2045d25b0bfa10a4070875b24f60022043c4350fde3e0c31886ef0d8501f609d891080df031c09a8eca80db01f46b2406780a2035434f4059879e0152028c6a700423db2023cdf30ad63baa014c05d005100e60c0812d26d100b635380211f9d00a62f580a1036e168c3e540218052008405480670d3a0a1c014865b0cb2195432b8275008e3b347838e7f005a46bc3e487d11e621e3c01c8dc70a26145407d8ee51e0a0aa48b58ea080733b3413a803901f63b941548ea10cf6306201ccc0304ea14442848f0501863a841548b8d1ade) (ReplayFast.packedGroup 6 0x14808400b9f4a01aa004c0f100b9001e0a380110002255c0be812d02761b2c0ac80070a9a4e2c68e4007828e0044000895702fa03841038219000e34a40008219012e000a003c04302da056407087490016001c01880088017010c028800a800f0004003809f00ea0062008c03f0102008c029814f086a051c3a480cf0272001489d8011022a2be429b870d00f600ac0198b490136361c9c580410161004621a8147019e02040a78139000a44ec01f802300a61d2410382191b0a2fe4047809302ca005402a8011004a00bc0378da309ce016405d81bb06462a22040c03f028e081c56c8053007a01c64ab817d025a019402bcd85013e347201fc45500ae1d9408b8071007e255a02bc08100ae0eac1db8ab522322b1a040c95700e30f0402bc43f01022bca00cc07100ae0062004c493019e1d242bd8008808b01140444097808a035a03fc04500fd00be022802e80d30114034400982360022031c09700c5027e02286608053011408d8028804b0114012409d8202018a039c04500e5026602293de812b011435240438086018a049c045268102460228c68811f011463e4085a426018a040c7e100c501e666f806280eb01148e2406f808a4ce2036c0452479019e02280a080b303dc0314057824a018a029c0bf00c5013e02280ee809b04ac031404b82361482024c04501d5011e0318045021200347e8403b95f2046401d403d808a018c4ab8d8b028e19840404015809e027c00a403b80c6011403a82190306347406b8de2806f051c0964033829e1c349dd80210a6e00cc02a807b02ae023a019c11b04b601443458086800f001c019400b8016015a018c1030ae500ae0a7815e8047000456c4021816a05da00fc0450045007622181d080370eec042859703060f9404e4013808a0074488400b822e15ec0b340038042007c0228003001637ac0de80a70036004c15281bd014e09d4074851100c231ac72a8e1b1c1639740ad8d8a803706f400f80450006002c00d80310d4a03a200dc01b1bd5007e022800b1bd6007c01081bd014e0ac400d4021801600ac4ab401f801601544ab800b008a015405382b1004202a471480671fb5006e71481c11bb1000e02280028027016415580a6800702540058035029e049c146806d01aa01fc88b80028017004c0a7801f0026053c4ab800b1caa05ec094400b8026006c093858b050e1a4c01b800b167e0b4201bc13302d5007e2a789570037012c6f540139bd600ec0098047007a3594779801b1de6044c76e8cb5050e010406e401b9aca044c76e8cb5008a0a1c289868b01aa00dc6e289571f4a2e3424c85111cf63a6c77b801f0cde0bec00d403d808e00ec6f5803d00a6031c0888ee2807b0124009828701aa00dc0208fa5171a00f403c804d018e34d46bb80a51a0d01367808e7d014a3772024cb3f018e331a023c12d008a05746b2403b808e01240ba8af90076014477e4049808e37ac2b4817515f1011e0bd817515f20144023401b8092008c57c8c7d1b22048c05680ff00361e840c59126807715b42b38df8803b29d418d8ae4800702541438087008a049c0328af91822013401d803500de00740688002810f053403280e880fb2bcc0488ab480ef0114053406ba4460b9a02ec427073501660ef802a80ab076c015404d9a5239540898e428057051c008c02b00222e341cf833f00b20e72015c02b00a2053c026402b829e00ac026c585009a2be2015c02b029e03540a0873f08fe053c36686630e4e01643544047808e3b7201fc14f027100ae0a780948003053c0004017839227d2003c54d026d0006022891101aa001c022802301de109c89f8000800f0174003805501522be40a3800522b2005c08a8d84802f01140118072800f024c08d8007079a44fc0fb81f50c7a0fdc01f813d033e01dc00b40078056001c0a380a300ba01145c68af9000201f2015c05d0e49001e051805d000e051c022802b0002039a003c11b02d20354049806b03de011405e8007007901ae0358513225901ae04c81dd00d6035402e8147010d0266049805d03ee07d401f813d00d608540dd40938146017405b80af01f604140a385090a26055c5c68093052a44b40fa80f5217201ac04c81ba815f02a4049c045079a024a051c0a3015e0f3404c8683028e02aa057c0450125001e08f80068147051c028409f897a05ea049c00112210176008805c80ab0f5c02a405d80ba018e022891080bb01741e6800080bb04840fa81a1017a04c408b853702f20a82007c147001d00ce0588d1f1c8a044471e400f81aa045c0a78139000a312c3b2814f02e60f4c79b81f100ba003c0a282150a6e14ec78e81ba801f0f4c212804502e6003c049803300c644e492485c0813b07541f481508123179c072408981b200c463493df220501fe05a809c803300646cf407d8e4a054c015c02b01e501c66c08d830216361a037c2e11bd501b601a86a080d3029c0309107171a027a031c537016a045c09882f70f4e028a02dc0651a51010608d85091f6500f608d85090a8d00de09881170a6e01c2017c02f20060324824402b8056355c0878d68805704440638ee0803336840858da4802b018c0658133018e38b2009c06d00de3bcc0998ec88017002c7718ec302663562005c00b0216044c6a5400b9ad60434765400780fe0ff431e8f5b07ae)) (q (ReplayFast.packedGroup 4 0x27e2001c00301aa2bcc029814702fa04b410381bd00ad000e06a8af300a606f4103806500790006000800312ae007c4dc4003800226e4003814702fa00dc0de8009001a011c0338099000601843b280d5086e02340438693005a172c03280048013016c68e400781162bfc8068149006e018c0ff8007088e3c745cb8ab507421c0400d81d915f21ebc0a385371e520a1c0b7935915e5001e8068149006e018c0de8ac707620604221801d028e074c2d9805905ae001c54c8c071569001e51b80770d4e052a002c12d007601ec7224001800a051c06a8207009e004c000807300e2362a002c14701aa001c01f8005001204b4005400981aa0014003803f0012002e4ab802315c602143df887b15c63d3c0078ab4801300fc003800502fa0a1c5718af30022021402987bb0f721e8c3d8804d0072010c02c8ab91e862a1a002c007000a00044ab817d025a086400480b90016347c5798011010613fc51a80850f761ee43d187b1009a00e402c8a2309022852008c0d300f9002e00280090002255c0be812d040e1a9c0bd802d01561a0c5ef806d0096139c024823d05660e841e8807c8013109c005800901561c2c8ac805d055a1a9a004c1370a2601e2002c001084e081c03b809f0012002c002823d012a021a002c001040e027c21382e705c6) (q (ReplayFast.packedGroup 2 0x16c000c147037a001c03f8001037a001c03f809700ee000c1e58069212e06f403b805f0552019c01a808680030a3c0008016800f06f40a380770006452c01483cb225a026401a80910042112c934806907e2021c02882a90731000e003800500063e2c04e4007828e05f40968005037a011400440058002) (ReplayFast.packedGroup 1 0x18005004e0002001c34900024944002400192ae051c001812d02fa000468e400382fa)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30989 : (runProg 6 (evenMask 217) (s30989,get4 s30989 0) p30989).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1.H1 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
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
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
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
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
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
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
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
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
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
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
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
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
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
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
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
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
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
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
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
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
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
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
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
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z4717 := (m.poolC true [55, 62] [16] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6327 := (m.poolC false [15, 51] [60] 0 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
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
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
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
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h16 h24 h56 h60 h63 h64 h80 h88 h103 h104 h106 h120 h124 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u40 := (R u104 Z2030 104)
  have u42 := (R u106 Z2136 106)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u17 := (R (R (R (R Z4717 u56 56) u63 63) u120 120) u127 127)
  have u81 := (R (R (R (R Z4718 u56 56) u63 63) u120 120) u127 127)
  have u33 := (R (R (R (R Z4719 u56 56) u63 63) u120 120) u127 127)
  have u97 := (R (R (R (R Z4720 u56 56) u63 63) u120 120) u127 127)
  have good : Claims4 f s30989 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3613,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u109 (R u93 Z660 93) 109),Z5315,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1493 93),(R (R Z6328 u16 16) u80 80),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2383 45),(R (R Z7400 u16 16) u80 80),(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨Z167,Z4734,Z167,Z167⟩,⟨(R u24 Z995 24),Z5526,(R u24 Z995 24),(R u24 Z995 24)⟩,⟨Z1765,Z6556,Z1765,Z1765⟩,⟨(R u113 Z2604 113),(R Z7563 u64 64),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z328,Z4866,Z328,Z328⟩,⟨(R Z1196 u88 88),Z5875,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u104 Z1965 104),Z6755,(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨(R u60 Z2959 60),(R Z7841 u64 64),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨Z518,Z5096,Z518,Z518⟩,⟨Z1390,Z6126,Z1390,Z1390⟩,⟨Z2237,(R (R Z6936 u16 16) u80 80),Z2237,Z2237⟩,Z3331⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3656,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z748 u16 16),Z5357,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u29 Z1509 29),Z6374,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u104 Z2466 104),(R (R Z7437 u16 16) u80 80),(R u104 Z2466 104),(R u104 Z2466 104)⟩⟩,⟨⟨Z189,(R (R Z4767 u63 63) u127 127),Z189,Z189⟩,⟨Z1018,Z5599,Z1018,Z1018⟩,⟨Z1822,Z6594,Z1822,Z1822⟩,⟨(R (R Z2676 u120 120) u124 124),(R Z7626 u64 64),(R (R Z2676 u120 120) u124 124),(R (R Z2676 u120 120) u124 124)⟩⟩,⟨⟨Z353,Z4942,Z353,Z353⟩,⟨(R (R u24 Z1223 24) u56 56),Z5990,(R (R u24 Z1223 24) u56 56),(R (R u24 Z1223 24) u56 56)⟩,⟨(R u103 Z2029 103),(R (R Z6788 u16 16) u80 80),(R u103 Z2029 103),(R u103 Z2029 103)⟩,(R (R Z3046 u124 124) u127 127)⟩,⟨⟨Z547,Z5142,Z547,Z547⟩,⟨Z1413,Z6170,Z1413,Z1413⟩,⟨(R Z2264 u42 42),(R (R Z7073 u16 16) u80 80),(R Z2264 u42 42),(R Z2264 u42 42)⟩,Z3388⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3773,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z923,(R (R Z5427 u56 56) u120 120),Z923,Z923⟩,⟨(R u29 Z1564 29),Z6424,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨Z2522,(R (R Z7459 u16 16) u80 80),Z2522,Z2522⟩⟩,⟨⟨Z263,Z4797,Z263,Z263⟩,⟨(R u93 Z1070 93),(R (R Z5679 u63 63) u127 127),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1852,Z6664,Z1852,Z1852⟩,⟨(R Z2757 u56 56),Z7738,(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z5011 u63 63) u127 127),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1321,(R Z6028 u64 64),Z1321,Z1321⟩,⟨(R u106 Z2164 106),(R Z6838 u64 64),(R u106 Z2164 106),(R u106 Z2164 106)⟩,(R (R u60 Z3075 60) u64 64)⟩,⟨⟨Z568,Z5196,Z568,Z568⟩,⟨(R u60 Z1432 60),Z6228,(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u109 Z2313 109),(R Z7144 u64 64),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3460⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3847,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z967,(R (R Z5469 u56 56) u120 120),Z967,Z967⟩,⟨(R Z1655 u80 80),Z6516,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2555 113),(R (R (R Z7487 u16 16) u64 64) u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z290,(R (R Z4822 u56 56) u120 120),Z290,Z290⟩,⟨Z1140,(R (R Z5746 u63 63) u127 127),Z1140,Z1140⟩,⟨(R u109 Z1905 109),Z6726,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R (R Z2810 u39 39) u56 56),Z7785,(R (R Z2810 u39 39) u56 56),(R (R Z2810 u39 39) u56 56)⟩⟩,⟨⟨(R u106 Z489 106),Z5064,(R u106 Z489 106),(R u106 Z489 106)⟩,⟨Z1354,Z6078,Z1354,Z1354⟩,⟨(R u106 Z2187 106),Z6866,(R u106 Z2187 106),(R u106 Z2187 106)⟩,Z3306⟩,⟨⟨Z600,Z5258,Z600,Z600⟩,⟨(R Z1464 u124 124),Z6284,(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨(R u45 Z2332 45),(R (R Z7298 u16 16) u80 80),(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3517⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z3619,(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨(R Z693 u16 16),Z5321,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u93 Z1497 93),(R (R Z6338 u16 16) u80 80),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 (R u103 Z2410 103) 109),(R (R Z7409 u16 16) u80 80),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩⟩,⟨⟨Z175,Z4738,Z175,Z175⟩,⟨Z999,(R (R Z5541 u63 63) u127 127),Z999,Z999⟩,⟨(R Z1789 u33 33),Z6564,(R Z1789 u33 33),(R Z1789 u33 33)⟩,⟨(R u113 Z2614 113),(R Z7587 u64 64),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z332,(R (R Z4875 u63 63) u127 127),Z332,Z332⟩,⟨Z1200,Z5960,Z1200,Z1200⟩,⟨(R u104 (R u103 Z2004 103) 104),(R (R Z6764 u16 16) u80 80),(R u104 (R u103 Z2004 103) 104),(R u104 (R u103 Z2004 103) 104)⟩,⟨Z2979,(R Z7850 u64 64),Z2979,Z2979⟩⟩,⟨⟨Z525,Z5102,Z525,Z525⟩,⟨Z1394,Z6134,Z1394,Z1394⟩,⟨Z2241,(R (R Z6944 u16 16) u80 80),Z2241,Z2241⟩,Z3351⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3722,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z774 u80 80),Z5371,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u93 Z1529 93),Z6386,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u104 Z2478 104),(R (R (R Z7443 u16 16) u64 64) u80 80),(R u104 Z2478 104),(R u104 Z2478 104)⟩⟩,⟨⟨Z193,Z4773,Z193,Z193⟩,⟨Z1025,(R (R Z5616 u63 63) u127 127),Z1025,Z1025⟩,⟨Z1832,Z6632,Z1832,Z1832⟩,⟨(R (R Z2680 u120 120) u124 124),Z7712,(R (R Z2680 u120 120) u124 124),(R (R Z2680 u120 120) u124 124)⟩⟩,⟨⟨(R u24 Z365 24),(R (R Z4962 u56 56) u120 120),(R u24 Z365 24),(R u24 Z365 24)⟩,⟨(R u29 Z1255 29),Z6002,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u104 (R u103 Z2061 103) 104),(R (R (R Z6792 u16 16) u64 64) u80 80),(R u104 (R u103 Z2061 103) 104),(R u104 (R u103 Z2061 103) 104)⟩,(R (R Z3050 u124 124) u127 127)⟩,⟨⟨Z555,(R (R Z5153 u56 56) u120 120),Z555,Z555⟩,⟨Z1419,Z6184,Z1419,Z1419⟩,⟨Z2275,(R (R Z7078 u16 16) u80 80),Z2275,Z2275⟩,Z3422⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3799,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z928,(R (R Z5442 u63 63) u127 127),Z928,Z928⟩,⟨(R u93 Z1581 93),Z6436,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2526 49),(R (R Z7471 u16 16) u80 80),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z268,Z4802,Z268,Z268⟩,⟨(R u93 Z1083 93),(R (R Z5707 u63 63) u127 127),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u104 Z1856 104),(R Z6672 u64 64),(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨Z2777,(R Z7753 u64 64),Z2777,Z2777⟩⟩,⟨⟨Z459,(R (R Z5020 u63 63) u127 127),Z459,Z459⟩,⟨Z1330,(R (R Z6042 u16 16) u80 80),Z1330,Z1330⟩,⟨(R u106 Z2172 106),Z6845,(R u106 Z2172 106),(R u106 Z2172 106)⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨Z575,(R (R Z5207 u63 63) u127 127),Z575,Z575⟩,⟨Z1442,Z6244,Z1442,Z1442⟩,⟨(R u109 Z2317 109),(R Z7169 u64 64),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3488⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3864,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z979,(R (R Z5480 u63 63) u127 127),Z979,Z979⟩,⟨Z1712,Z6524,Z1712,Z1712⟩,⟨Z2575,Z7495,Z2575,Z2575⟩⟩,⟨⟨Z294,(R (R Z4834 u56 56) u120 120),Z294,Z294⟩,⟨(R Z1145 u88 88),(R (R Z5757 u56 56) u120 120),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1924,Z6734,Z1924,Z1924⟩,⟨Z2893,(R Z7795 u64 64),Z2893,Z2893⟩⟩,⟨⟨Z496,Z5073,Z496,Z496⟩,⟨Z1358,Z6088,Z1358,Z1358⟩,⟨Z2198,Z6872,Z2198,Z2198⟩,(R (R Z3314 u120 120) u127 127)⟩,⟨⟨Z607,Z5266,Z607,Z607⟩,⟨(R u29 Z1473 29),(R (R Z6298 u16 16) u80 80),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2339 45),(R (R Z7305 u16 16) u80 80),(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3550⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3635,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z719 u80 80),Z5329,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u29 Z1501 29),(R (R (R Z6346 u16 16) u64 64) u80 80),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 (R u103 Z2423 103) 109),(R (R Z7414 u16 16) u80 80),(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩⟩,⟨⟨Z179,Z4749,Z179,Z179⟩,⟨Z1003,Z5557,Z1003,Z1003⟩,⟨Z1800,Z6576,Z1800,Z1800⟩,⟨Z2626,Z7598,Z2626,Z2626⟩⟩,⟨⟨Z340,(R (R (R (R Z4900 u56 56) u63 63) u120 120) u127 127),Z340,Z340⟩,⟨(R u24 Z1206 24),(R (R Z5970 u16 16) u80 80),(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨(R u104 (R u103 Z2009 103) 104),Z6775,(R u104 (R u103 Z2009 103) 104),(R u104 (R u103 Z2009 103) 104)⟩,(R u106 Z2991 106)⟩,⟨⟨Z536,(R (R Z5114 u63 63) u127 127),Z536,Z536⟩,⟨Z1401,Z6146,Z1401,Z1401⟩,⟨Z2249,(R Z7021 u64 64),Z2249,Z2249⟩,Z3359⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3758,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z904 u17 17),(R (R Z5389 u63 63) u127 127),(R Z904 u17 17),(R Z904 u17 17)⟩,⟨(R u93 Z1533 93),(R Z6398 u64 64),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u49 (R (R Z2505 u17 17) u33 33) 49),(R (R Z7448 u16 16) u80 80),(R u49 (R (R Z2505 u17 17) u33 33) 49),(R u49 (R (R Z2505 u17 17) u33 33) 49)⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z4783 u63 63) u127 127),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1035,(R (R Z5642 u63 63) u127 127),Z1035,Z1035⟩,⟨(R Z1844 u40 40),Z6644,(R Z1844 u40 40),(R Z1844 u40 40)⟩,⟨(R u113 Z2713 113),Z7720,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u104 Z386 104),(R (R Z4978 u63 63) u127 127),(R u104 Z386 104),(R u104 Z386 104)⟩,⟨(R u93 Z1286 93),Z6012,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u104 Z2069 104),Z6802,(R u104 Z2069 104),(R u104 Z2069 104)⟩,(R u60 Z3056 60)⟩,⟨⟨Z559,(R (R Z5179 u56 56) u120 120),Z559,Z559⟩,⟨(R u60 Z1423 60),Z6198,(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R Z2293 u124 124),Z7086,(R Z2293 u124 124),(R Z2293 u124 124)⟩,Z3434⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3813,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z933 u81 81),(R (R Z5453 u63 63) u127 127),(R Z933 u81 81),(R Z933 u81 81)⟩,⟨(R u93 Z1593 93),(R Z6448 u64 64),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2531 49),(R (R Z7476 u16 16) u80 80),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z277,(R (R Z4809 u56 56) u120 120),Z277,Z277⟩,⟨(R u24 Z1107 24),(R (R Z5716 u63 63) u127 127),(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z1860,Z6692,Z1860,Z1860⟩,⟨(R Z2781 u120 120),(R Z7767 u64 64),(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨Z476,(R (R Z5043 u56 56) u120 120),Z476,Z476⟩,⟨Z1343,Z6052,Z1343,Z1343⟩,⟨(R u106 Z2178 106),Z6851,(R u106 Z2178 106),(R u106 Z2178 106)⟩,(R Z3181 u64 64)⟩,⟨⟨Z585,(R (R Z5218 u56 56) u120 120),Z585,Z585⟩,⟨Z1450,Z6258,Z1450,Z1450⟩,⟨(R u109 Z2321 109),(R (R Z7195 u16 16) u80 80),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3495⟩⟩,⟨⟨⟨Z141,Z3874,Z141,Z141⟩,⟨(R Z986 u81 81),(R (R Z5502 u63 63) u127 127),(R Z986 u81 81),(R Z986 u81 81)⟩,⟨(R (R Z1737 u33 33) u42 42),Z6534,(R (R Z1737 u33 33) u42 42),(R (R Z1737 u33 33) u42 42)⟩,⟨(R u49 Z2586 49),(R Z7530 u64 64),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z298,Z4847,Z298,Z298⟩,⟨(R u24 Z1151 24),(R (R Z5806 u63 63) u127 127),(R u24 Z1151 24),(R u24 Z1151 24)⟩,⟨(R Z1946 u40 40),Z6743,(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨(R u113 Z2928 113),Z7821,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u106 Z500 106),Z5078,(R u106 Z500 106),(R u106 Z500 106)⟩,⟨Z1368,Z6102,Z1368,Z1368⟩,⟨Z2217,Z6878,Z2217,Z2217⟩,Z3318⟩,⟨⟨(R Z614 u80 80),(R (R Z5284 u63 63) u127 127),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u93 Z1485 93),(R (R Z6310 u16 16) u80 80),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2359 109),Z7364,(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3569⟩⟩⟩,⟨⟨⟨⟨Z35,Z3644,Z35,Z35⟩,⟨Z724,Z5341,Z724,Z724⟩,⟨(R u29 Z1505 29),Z6362,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R Z7421 u16 16) u80 80),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩⟩,⟨⟨Z184,Z4753,Z184,Z184⟩,⟨(R u24 Z1007 24),(R (R (R (R Z5583 u56 56) u63 63) u120 120) u127 127),(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨(R Z1815 u97 97),Z6586,(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨(R Z2651 u56 56),Z7616,(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨(R u103 Z344 103),(R (R Z4920 u63 63) u127 127),(R u103 Z344 103),(R u103 Z344 103)⟩,⟨(R u24 Z1213 24),Z5978,(R u24 Z1213 24),(R u24 Z1213 24)⟩,⟨(R u103 Z2016 103),(R (R Z6783 u16 16) u80 80),(R u103 Z2016 103),(R u103 Z2016 103)⟩,(R u60 Z3007 60)⟩,⟨⟨Z543,Z5136,Z543,Z543⟩,⟨Z1408,Z6158,Z1408,Z1408⟩,⟨(R u60 Z2259 60),(R Z7067 u64 64),(R u60 Z2259 60),(R u60 Z2259 60)⟩,Z3378⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3762,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z908 u17 17),(R (R Z5417 u63 63) u127 127),(R Z908 u17 17),(R Z908 u17 17)⟩,⟨Z1553,Z6412,Z1553,Z1553⟩,⟨(R u113 Z2511 113),(R (R (R Z7452 u16 16) u64 64) u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z247,Z4789,Z247,Z247⟩,⟨(R Z1040 u88 88),(R (R Z5659 u56 56) u120 120),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1848,Z6656,Z1848,Z1848⟩,⟨Z2742,Z7730,Z2742,Z2742⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4990 u63 63) u127 127),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u93 Z1299 93),Z6020,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u109 (R u106 Z2115 106) 109),Z6809,(R u109 (R u106 Z2115 106) 109),(R u109 (R u106 Z2115 106) 109)⟩,(R u60 Z3066 60)⟩,⟨⟨Z563,(R (R (R (R Z5189 u56 56) u63 63) u120 120) u127 127),Z563,Z563⟩,⟨Z1427,Z6212,Z1427,Z1427⟩,⟨(R u45 Z2304 45),(R Z7127 u64 64),(R u45 Z2304 45),(R u45 Z2304 45)⟩,Z3454⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3823,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z958 u17 17),Z5462,(R Z958 u17 17),(R Z958 u17 17)⟩,⟨Z1639,Z6500,Z1639,Z1639⟩,⟨(R u113 Z2551 113),(R (R (R Z7482 u16 16) u64 64) u80 80),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z285,Z4815,Z285,Z285⟩,⟨Z1127,(R (R Z5724 u63 63) u127 127),Z1127,Z1127⟩,⟨Z1864,Z6704,Z1864,Z1864⟩,⟨Z2785,Z7779,Z2785,Z2785⟩⟩,⟨⟨(R Z484 u42 42),(R (R Z5056 u63 63) u127 127),(R Z484 u42 42),(R Z484 u42 42)⟩,⟨Z1348,Z6066,Z1348,Z1348⟩,⟨(R u106 Z2183 106),(R Z6855 u64 64),(R u106 Z2183 106),(R u106 Z2183 106)⟩,Z3199⟩,⟨⟨(R Z591 u16 16),(R (R Z5246 u63 63) u127 127),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1460,Z6270,Z1460,Z1460⟩,⟨(R u109 Z2325 109),(R (R (R Z7201 u16 16) u64 64) u80 80),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3501⟩⟩,⟨⟨⟨Z163,Z3878,Z163,Z163⟩,⟨Z991,Z5512,Z991,Z991⟩,⟨(R u106 Z1755 106),Z6546,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u49 Z2590 49),Z7546,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z314,(R (R Z4855 u56 56) u120 120),Z314,Z314⟩,⟨(R u24 Z1158 24),(R (R (R (R Z5859 u56 56) u63 63) u120 120) u127 127),(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R u104 Z1954 104),(R Z6747 u64 64),(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨Z2942,Z7830,Z2942,Z2942⟩⟩,⟨⟨(R u106 Z504 106),Z5089,(R u106 Z504 106),(R u106 Z504 106)⟩,⟨Z1381,(R (R Z6112 u16 16) u80 80),Z1381,Z1381⟩,⟨Z2225,(R (R Z6886 u16 16) u80 80),Z2225,Z2225⟩,Z3323⟩,⟨⟨Z618,(R (R (R (R Z5309 u56 56) u63 63) u120 120) u127 127),Z618,Z618⟩,⟨(R u93 Z1489 93),(R (R Z6322 u16 16) u80 80),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2363 109),(R Z7382 u64 64),(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3614,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u109 (R u93 Z663 93) 109),Z5316,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1494 93),(R (R Z6330 u16 16) u80 80),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2386 45),(R (R Z7401 u16 16) u80 80),(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨Z172,Z4735,Z172,Z172⟩,⟨(R u24 Z996 24),(R (R Z5528 u56 56) u120 120),(R u24 Z996 24),(R u24 Z996 24)⟩,⟨(R (R Z1786 u33 33) u39 39),Z6558,(R (R Z1786 u33 33) u39 39),(R (R Z1786 u33 33) u39 39)⟩,⟨(R u113 Z2605 113),Z7581,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z329,(R (R Z4867 u63 63) u127 127),Z329,Z329⟩,⟨(R Z1197 u88 88),Z5954,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u104 Z1966 104),Z6759,(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R u60 Z2961 60),(R Z7842 u64 64),(R u60 Z2961 60),(R u60 Z2961 60)⟩⟩,⟨⟨Z519,(R (R Z5098 u56 56) u120 120),Z519,Z519⟩,⟨Z1391,Z6128,Z1391,Z1391⟩,⟨Z2238,(R (R Z6937 u16 16) u80 80),Z2238,Z2238⟩,Z3333⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3672,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z771 u80 80),(R (R Z5359 u56 56) u120 120),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u29 Z1510 29),Z6378,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u104 Z2469 104),(R (R Z7438 u16 16) u80 80),(R u104 Z2469 104),(R u104 Z2469 104)⟩⟩,⟨⟨Z190,Z4768,Z190,Z190⟩,⟨Z1019,Z5606,Z1019,Z1019⟩,⟨Z1826,Z6596,Z1826,Z1826⟩,⟨(R Z2677 u120 120),(R Z7631 u64 64),(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨Z354,(R (R Z4948 u56 56) u120 120),Z354,Z354⟩,⟨(R (R u24 Z1224 24) u56 56),Z5992,(R (R u24 Z1224 24) u56 56),(R (R u24 Z1224 24) u56 56)⟩,⟨(R u104 (R u103 Z2057 103) 104),(R (R Z6789 u16 16) u80 80),(R u104 (R u103 Z2057 103) 104),(R u104 (R u103 Z2057 103) 104)⟩,(R (R Z3047 u124 124) u127 127)⟩,⟨⟨Z548,(R (R Z5144 u56 56) u120 120),Z548,Z548⟩,⟨Z1414,Z6172,Z1414,Z1414⟩,⟨(R u106 Z2269 106),(R (R Z7075 u16 16) u80 80),(R u106 Z2269 106),(R u106 Z2269 106)⟩,Z3395⟩⟩,⟨⟨⟨Z87,Z3774,Z87,Z87⟩,⟨Z924,(R (R Z5430 u63 63) u127 127),Z924,Z924⟩,⟨(R u29 Z1565 29),Z6426,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2523 49),(R (R (R Z7460 u16 16) u64 64) u80 80),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z264,(R (R Z4798 u63 63) u127 127),Z264,Z264⟩,⟨(R u93 Z1076 93),(R (R Z5697 u63 63) u127 127),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1853,Z6666,Z1853,Z1853⟩,⟨Z2768,(R Z7740 u64 64),Z2768,Z2768⟩⟩,⟨⟨(R u65 Z446 65),Z5012,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1322,Z6030,Z1322,Z1322⟩,⟨(R u106 Z2166 106),Z6839,(R u106 Z2166 106),(R u106 Z2166 106)⟩,(R (R u60 Z3077 60) u64 64)⟩,⟨⟨Z569,Z5197,Z569,Z569⟩,⟨(R u60 Z1433 60),(R Z6232 u64 64),(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨(R u109 Z2314 109),Z7154,(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3462⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3854,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z968,Z5475,Z968,Z968⟩,⟨(R (R Z1656 u80 80) u88 88),Z6518,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u113 Z2556 113),(R (R (R Z7488 u16 16) u64 64) u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z291,Z4824,Z291,Z291⟩,⟨(R Z1142 u88 88),(R (R Z5748 u56 56) u120 120),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u109 Z1906 109),Z6731,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u103 Z2829 103),(R Z7786 u64 64),(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨Z491,(R (R Z5069 u56 56) u120 120),Z491,Z491⟩,⟨Z1355,Z6080,Z1355,Z1355⟩,⟨(R u106 Z2188 106),Z6867,(R u106 Z2188 106),(R u106 Z2188 106)⟩,(R (R (R Z3311 u120 120) u124 124) u127 127)⟩,⟨⟨Z601,Z5259,Z601,Z601⟩,⟨(R Z1465 u124 124),Z6288,(R Z1465 u124 124),(R Z1465 u124 124)⟩,⟨(R u45 Z2333 45),(R (R Z7300 u16 16) u80 80),(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3545⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3620,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z694 u16 16),(R (R Z5323 u56 56) u120 120),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u93 Z1498 93),(R (R Z6340 u16 16) u80 80),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2412 109),(R (R (R Z7410 u16 16) u64 64) u80 80),(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨Z176,Z4740,Z176,Z176⟩,⟨(R u24 Z1000 24),(R (R Z5547 u56 56) u120 120),(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨(R (R Z1791 u33 33) u39 39),(R Z6566 u64 64),(R (R Z1791 u33 33) u39 39),(R (R Z1791 u33 33) u39 39)⟩,⟨(R u113 Z2615 113),Z7588,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z334,(R (R Z4893 u63 63) u127 127),Z334,Z334⟩,⟨(R u24 Z1202 24),Z5962,(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨(R u104 (R u103 Z2006 103) 104),Z6766,(R u104 (R u103 Z2006 103) 104),(R u104 (R u103 Z2006 103) 104)⟩,⟨(R u106 Z2982 106),(R Z7851 u64 64),(R u106 Z2982 106),(R u106 Z2982 106)⟩⟩,⟨⟨Z528,Z5106,Z528,Z528⟩,⟨Z1395,Z6136,Z1395,Z1395⟩,⟨Z2242,(R (R (R Z6945 u16 16) u64 64) u80 80),Z2242,Z2242⟩,Z3352⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3726,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z776,Z5376,Z776,Z776⟩,⟨(R u93 Z1530 93),Z6388,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R Z2484 u80 80),(R (R Z7444 u16 16) u80 80),(R Z2484 u80 80),(R Z2484 u80 80)⟩⟩,⟨⟨Z194,Z4774,Z194,Z194⟩,⟨Z1029,(R (R Z5621 u56 56) u120 120),Z1029,Z1029⟩,⟨Z1833,Z6636,Z1833,Z1833⟩,⟨Z2681,Z7715,Z2681,Z2681⟩⟩,⟨⟨(R (R Z375 u16 16) u40 40),(R (R Z4965 u63 63) u127 127),(R (R Z375 u16 16) u40 40),(R (R Z375 u16 16) u40 40)⟩,⟨(R u29 Z1267 29),Z6004,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R u104 (R u103 Z2063 103) 104),Z6793,(R u104 (R u103 Z2063 103) 104),(R u104 (R u103 Z2063 103) 104)⟩,(R Z3051 u127 127)⟩,⟨⟨Z556,Z5155,Z556,Z556⟩,⟨(R u60 Z1420 60),Z6192,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨Z2277,(R (R Z7079 u16 16) u80 80),Z2277,Z2277⟩,Z3424⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3800,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z930 u81 81),Z5443,(R Z930 u81 81),(R Z930 u81 81)⟩,⟨(R u93 Z1582 93),Z6438,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2528 49),(R (R Z7472 u16 16) u80 80),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z270,Z4803,Z270,Z270⟩,⟨(R Z1091 u81 81),Z5708,(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨(R u104 Z1857 104),Z6676,(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨Z2778,(R Z7758 u64 64),Z2778,Z2778⟩⟩,⟨⟨Z460,(R (R Z5025 u56 56) u120 120),Z460,Z460⟩,⟨Z1335,(R (R Z6044 u16 16) u80 80),Z1335,Z1335⟩,⟨(R u106 Z2175 106),(R Z6847 u64 64),(R u106 Z2175 106),(R u106 Z2175 106)⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨Z579,Z5208,Z579,Z579⟩,⟨Z1444,Z6252,Z1444,Z1444⟩,⟨(R u109 Z2318 109),(R Z7172 u64 64),(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3489⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3866,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z983 u81 81),Z5497,(R Z983 u81 81),(R Z983 u81 81)⟩,⟨Z1725,Z6528,Z1725,Z1725⟩,⟨(R u49 Z2576 49),(R Z7500 u64 64),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z295,(R (R Z4837 u63 63) u127 127),Z295,Z295⟩,⟨Z1146,(R (R Z5778 u63 63) u127 127),Z1146,Z1146⟩,⟨Z1934,Z6735,Z1934,Z1934⟩,⟨(R u49 Z2895 49),(R Z7796 u64 64),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z497,Z5075,Z497,Z497⟩,⟨Z1359,Z6090,Z1359,Z1359⟩,⟨Z2199,(R Z6873 u64 64),Z2199,Z2199⟩,(R (R (R Z3315 u120 120) u124 124) u127 127)⟩,⟨⟨Z611,(R (R Z5267 u63 63) u127 127),Z611,Z611⟩,⟨(R u29 Z1476 29),(R (R Z6300 u16 16) u80 80),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u109 (R u106 Z2356 106) 109),(R (R (R Z7306 u16 16) u64 64) u80 80),(R u109 (R u106 Z2356 106) 109),(R u109 (R u106 Z2356 106) 109)⟩,Z3555⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3639,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z720 u80 80),Z5330,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u29 Z1502 29),(R (R (R Z6348 u16 16) u64 64) u80 80),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨Z2435,(R (R Z7416 u16 16) u80 80),Z2435,Z2435⟩⟩,⟨⟨Z181,(R (R Z4750 u63 63) u127 127),Z181,Z181⟩,⟨Z1004,(R (R Z5558 u63 63) u127 127),Z1004,Z1004⟩,⟨(R u103 Z1808 103),Z6578,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨Z2628,(R Z7604 u64 64),Z2628,Z2628⟩⟩,⟨⟨(R u103 Z341 103),(R (R Z4903 u63 63) u127 127),(R u103 Z341 103),(R u103 Z341 103)⟩,⟨(R u24 Z1207 24),(R (R Z5972 u16 16) u80 80),(R u24 Z1207 24),(R u24 Z1207 24)⟩,⟨(R u104 (R u103 Z2010 103) 104),(R (R Z6779 u16 16) u80 80),(R u104 (R u103 Z2010 103) 104),(R u104 (R u103 Z2010 103) 104)⟩,(R u106 Z2992 106)⟩,⟨⟨Z539,(R (R Z5123 u56 56) u120 120),Z539,Z539⟩,⟨Z1402,Z6148,Z1402,Z1402⟩,⟨(R u60 Z2250 60),(R Z7033 u64 64),(R u60 Z2250 60),(R u60 Z2250 60)⟩,Z3372⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3759,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z905 u17 17),(R (R Z5404 u56 56) u120 120),(R Z905 u17 17),(R Z905 u17 17)⟩,⟨(R u93 Z1534 93),Z6406,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 Z2506 113),(R (R Z7449 u16 16) u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u65 Z232 65),Z4784,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1036 u88 88),(R (R Z5648 u56 56) u120 120),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R u104 Z1845 104),Z6648,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u113 Z2714 113),Z7721,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u104 Z392 104),Z4979,(R u104 Z392 104),(R u104 Z392 104)⟩,⟨(R u93 Z1287 93),Z6014,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R (R u104 Z2082 104) u120 120),Z6803,(R (R u104 Z2082 104) u120 120),(R (R u104 Z2082 104) u120 120)⟩,(R u60 Z3060 60)⟩,⟨⟨Z560,Z5181,Z560,Z560⟩,⟨Z1424,Z6200,Z1424,Z1424⟩,⟨(R u45 Z2297 45),(R Z7094 u64 64),(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3437⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3816,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z934 u81 81),Z5454,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R Z1604 u127 127),Z6494,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u49 Z2532 49),(R (R Z7477 u16 16) u80 80),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z281,Z4811,Z281,Z281⟩,⟨(R u24 Z1108 24),Z5719,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨(R u104 Z1861 104),Z6694,(R u104 Z1861 104),(R u104 Z1861 104)⟩,⟨(R Z2782 u120 120),Z7776,(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨Z480,(R (R Z5046 u63 63) u127 127),Z480,Z480⟩,⟨Z1344,Z6058,Z1344,Z1344⟩,⟨(R u106 Z2179 106),Z6852,(R u106 Z2179 106),(R u106 Z2179 106)⟩,(R Z3182 u64 64)⟩,⟨⟨(R Z586 u16 16),(R (R Z5221 u63 63) u127 127),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1451,Z6260,Z1451,Z1451⟩,⟨(R u109 Z2322 109),(R (R Z7196 u16 16) u80 80),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3496⟩⟩,⟨⟨⟨Z158,Z3875,Z158,Z158⟩,⟨(R Z988 u81 81),(R (R Z5504 u56 56) u120 120),(R Z988 u81 81),(R Z988 u81 81)⟩,⟨(R u106 Z1749 106),Z6536,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u49 Z2587 49),Z7532,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z299,(R (R Z4848 u63 63) u127 127),Z299,Z299⟩,⟨(R u24 Z1154 24),(R (R (R (R Z5813 u56 56) u63 63) u120 120) u127 127),(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨(R Z1948 u40 40),Z6744,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u113 Z2933 113),(R Z7822 u64 64),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u106 Z501 106),(R (R Z5084 u56 56) u120 120),(R u106 Z501 106),(R u106 Z501 106)⟩,⟨Z1369,Z6106,Z1369,Z1369⟩,⟨Z2220,Z6879,Z2220,Z2220⟩,Z3319⟩,⟨⟨Z615,(R (R Z5299 u56 56) u120 120),Z615,Z615⟩,⟨(R u93 Z1486 93),(R (R Z6312 u16 16) u80 80),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 (R u106 Z2360 106) 109),(R Z7369 u64 64),(R u109 (R u106 Z2360 106) 109),(R u109 (R u106 Z2360 106) 109)⟩,Z3572⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3645,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z745 u16 16),Z5342,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u29 Z1506 29),Z6364,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R (R (R Z2459 u16 16) u40 40) u64 64),(R (R (R Z7422 u16 16) u64 64) u80 80),(R (R (R Z2459 u16 16) u40 40) u64 64),(R (R (R Z2459 u16 16) u40 40) u64 64)⟩⟩,⟨⟨Z185,Z4755,Z185,Z185⟩,⟨(R u24 Z1008 24),(R (R Z5586 u63 63) u127 127),(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨Z1818,Z6588,Z1818,Z1818⟩,⟨Z2664,(R Z7617 u64 64),Z2664,Z2664⟩⟩,⟨⟨(R u103 Z345 103),(R (R Z4936 u63 63) u127 127),(R u103 Z345 103),(R u103 Z345 103)⟩,⟨(R u24 Z1215 24),Z5980,(R u24 Z1215 24),(R u24 Z1215 24)⟩,⟨(R u103 Z2019 103),(R (R Z6784 u16 16) u80 80),(R u103 Z2019 103),(R u103 Z2019 103)⟩,(R u60 Z3009 60)⟩,⟨⟨Z544,(R (R Z5137 u63 63) u127 127),Z544,Z544⟩,⟨Z1409,Z6160,Z1409,Z1409⟩,⟨Z2260,(R (R Z7068 u16 16) u80 80),Z2260,Z2260⟩,Z3382⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3763,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z920,Z5418,Z920,Z920⟩,⟨(R u29 Z1554 29),Z6414,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2512 113),(R (R Z7454 u16 16) u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z256,Z4790,Z256,Z256⟩,⟨(R Z1041 u88 88),Z5661,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R u104 Z1849 104),Z6658,(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨Z2751,(R Z7732 u64 64),Z2751,Z2751⟩⟩,⟨⟨(R u1 Z420 1),Z4991,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R Z1304 u81 81),Z6022,(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨(R u109 (R u106 Z2116 106) 109),Z6811,(R u109 (R u106 Z2116 106) 109),(R u109 (R u106 Z2116 106) 109)⟩,(R u60 Z3067 60)⟩,⟨⟨Z564,(R (R Z5192 u63 63) u127 127),Z564,Z564⟩,⟨(R u60 Z1429 60),Z6216,(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u45 Z2305 45),(R Z7136 u64 64),(R u45 Z2305 45),(R u45 Z2305 45)⟩,Z3455⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3824,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z959 u17 17),(R (R Z5463 u63 63) u127 127),(R Z959 u17 17),(R Z959 u17 17)⟩,⟨Z1645,Z6508,Z1645,Z1645⟩,⟨(R u113 Z2552 113),(R (R Z7484 u16 16) u80 80),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z287,Z4816,Z287,Z287⟩,⟨Z1128,(R (R Z5739 u56 56) u120 120),Z1128,Z1128⟩,⟨Z1868,(R Z6708 u64 64),Z1868,Z1868⟩,⟨(R Z2786 u120 120),Z7780,(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨(R Z485 u42 42),Z5058,(R Z485 u42 42),(R Z485 u42 42)⟩,⟨Z1349,Z6068,Z1349,Z1349⟩,⟨(R u106 Z2184 106),Z6863,(R u106 Z2184 106),(R u106 Z2184 106)⟩,Z3207⟩,⟨⟨Z593,Z5247,Z593,Z593⟩,⟨(R Z1461 u124 124),Z6272,(R Z1461 u124 124),(R Z1461 u124 124)⟩,⟨(R u109 Z2326 109),(R Z7247 u64 64),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3503⟩⟩,⟨⟨⟨Z164,Z3879,Z164,Z164⟩,⟨Z992,(R (R Z5517 u56 56) u120 120),Z992,Z992⟩,⟨(R u106 Z1756 106),Z6548,(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R u49 Z2591 49),(R Z7551 u64 64),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z317,Z4857,Z317,Z317⟩,⟨Z1167,(R (R Z5862 u63 63) u127 127),Z1167,Z1167⟩,⟨(R u104 Z1961 104),(R (R Z6749 u16 16) u80 80),(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨Z2946,(R Z7831 u64 64),Z2946,Z2946⟩⟩,⟨⟨(R u106 Z505 106),Z5090,(R u106 Z505 106),(R u106 Z505 106)⟩,⟨Z1383,Z6114,Z1383,Z1383⟩,⟨Z2230,(R (R Z6932 u16 16) u80 80),Z2230,Z2230⟩,Z3325⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z5312 u63 63) u127 127),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1490 93),(R (R Z6324 u16 16) u80 80),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2364 109),Z7386,(R u109 Z2364 109),(R u109 Z2364 109)⟩,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3615,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u109 (R u93 Z664 93) 109),Z5317,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1495 93),(R (R Z6334 u16 16) u80 80),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2395 45),(R (R Z7404 u16 16) u80 80),(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨Z173,Z4736,Z173,Z173⟩,⟨Z997,(R (R Z5531 u63 63) u127 127),Z997,Z997⟩,⟨(R (R Z1787 u33 33) u39 39),Z6560,(R (R Z1787 u33 33) u39 39),(R (R Z1787 u33 33) u39 39)⟩,⟨(R u113 Z2612 113),Z7582,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u103 Z330 103),(R (R Z4872 u56 56) u120 120),(R u103 Z330 103),(R u103 Z330 103)⟩,⟨(R Z1198 u88 88),Z5956,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z1969,Z6760,Z1969,Z1969⟩,⟨(R Z2971 u42 42),(R Z7845 u64 64),(R Z2971 u42 42),(R Z2971 u42 42)⟩⟩,⟨⟨Z522,Z5100,Z522,Z522⟩,⟨Z1392,Z6130,Z1392,Z1392⟩,⟨Z2239,(R (R Z6939 u16 16) u80 80),Z2239,Z2239⟩,Z3337⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3675,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z772 u80 80),(R (R Z5362 u63 63) u127 127),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u93 Z1527 93),Z6382,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u104 Z2472 104),(R (R Z7441 u16 16) u80 80),(R u104 Z2472 104),(R u104 Z2472 104)⟩⟩,⟨⟨Z191,Z4769,Z191,Z191⟩,⟨Z1023,(R (R Z5607 u63 63) u127 127),Z1023,Z1023⟩,⟨Z1827,(R Z6600 u64 64),Z1827,Z1827⟩,⟨(R Z2678 u124 124),(R Z7696 u64 64),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨(R u24 Z356 24),(R (R Z4951 u63 63) u127 127),(R u24 Z356 24),(R u24 Z356 24)⟩,⟨(R (R u24 Z1227 24) u56 56),Z5994,(R (R u24 Z1227 24) u56 56),(R (R u24 Z1227 24) u56 56)⟩,⟨(R u104 (R u103 Z2058 103) 104),(R (R Z6790 u16 16) u80 80),(R u104 (R u103 Z2058 103) 104),(R u104 (R u103 Z2058 103) 104)⟩,(R (R Z3048 u124 124) u127 127)⟩,⟨⟨Z550,Z5146,Z550,Z550⟩,⟨Z1416,(R (R Z6174 u16 16) u80 80),Z1416,Z1416⟩,⟨(R u106 Z2270 106),(R (R Z7076 u16 16) u80 80),(R u106 Z2270 106),(R u106 Z2270 106)⟩,Z3413⟩⟩,⟨⟨⟨Z88,Z3793,Z88,Z88⟩,⟨Z926,Z5434,Z926,Z926⟩,⟨(R u29 Z1567 29),Z6428,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2524 49),(R (R Z7468 u16 16) u80 80),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z265,Z4799,Z265,Z265⟩,⟨(R u93 Z1077 93),(R (R Z5703 u56 56) u120 120),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1854,Z6668,Z1854,Z1854⟩,⟨Z2769,Z7748,Z2769,Z2769⟩⟩,⟨⟨(R u65 Z447 65),Z5015,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1327,Z6034,Z1327,Z1327⟩,⟨(R u106 Z2170 106),Z6841,(R u106 Z2170 106),(R u106 Z2170 106)⟩,(R (R u60 Z3078 60) u64 64)⟩,⟨⟨Z573,Z5198,Z573,Z573⟩,⟨Z1440,Z6238,Z1440,Z1440⟩,⟨(R u109 Z2315 109),(R Z7157 u64 64),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3463⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3860,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z969,(R (R Z5477 u56 56) u120 120),Z969,Z969⟩,⟨(R (R Z1657 u80 80) u88 88),Z6520,(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u113 Z2557 113),Z7490,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z292,(R (R Z4825 u63 63) u127 127),Z292,Z292⟩,⟨(R Z1143 u88 88),(R (R (R (R Z5749 u56 56) u63 63) u120 120) u127 127),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u109 (R u103 Z1911 103) 109),Z6732,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u103 Z2832 103),(R Z7790 u64 64),(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R u106 Z492 106),Z5071,(R u106 Z492 106),(R u106 Z492 106)⟩,⟨Z1356,Z6082,Z1356,Z1356⟩,⟨Z2189,(R Z6868 u64 64),Z2189,Z2189⟩,(R (R (R Z3312 u120 120) u124 124) u127 127)⟩,⟨⟨Z605,Z5262,Z605,Z605⟩,⟨(R u29 Z1468 29),(R (R Z6294 u16 16) u80 80),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2337 45),(R (R Z7301 u16 16) u80 80),(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3546⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3632,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z695 u16 16),Z5325,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u93 Z1499 93),(R (R Z6342 u16 16) u80 80),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 (R u103 Z2419 103) 109),(R (R Z7412 u16 16) u80 80),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩⟩,⟨⟨Z177,Z4741,Z177,Z177⟩,⟨(R u24 Z1001 24),Z5554,(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨(R u103 Z1796 103),(R Z6568 u64 64),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u113 Z2616 113),Z7590,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u103 Z335 103),(R (R Z4897 u63 63) u127 127),(R u103 Z335 103),(R u103 Z335 103)⟩,⟨(R u24 Z1203 24),Z5966,(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨(R u104 (R u103 Z2007 103) 104),Z6770,(R u104 (R u103 Z2007 103) 104),(R u104 (R u103 Z2007 103) 104)⟩,⟨(R u106 Z2989 106),(R Z7852 u64 64),(R u106 Z2989 106),(R u106 Z2989 106)⟩⟩,⟨⟨Z530,(R (R Z5111 u56 56) u120 120),Z530,Z530⟩,⟨Z1396,Z6142,Z1396,Z1396⟩,⟨Z2247,(R Z6958 u64 64),Z2247,Z2247⟩,Z3353⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3735,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z883,(R (R Z5378 u56 56) u120 120),Z883,Z883⟩,⟨(R u93 Z1531 93),Z6390,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2490 49),(R (R Z7446 u16 16) u80 80),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R u1 Z195 1),Z4775,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1030,Z5623,Z1030,Z1030⟩,⟨Z1834,Z6638,Z1834,Z1834⟩,⟨(R u49 Z2682 49),Z7716,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z380,Z4967,Z380,Z380⟩,⟨(R Z1278 u17 17),Z6006,(R Z1278 u17 17),(R Z1278 u17 17)⟩,⟨(R u104 (R u103 Z2065 103) 104),Z6797,(R u104 (R u103 Z2065 103) 104),(R u104 (R u103 Z2065 103) 104)⟩,(R u60 Z3054 60)⟩,⟨⟨Z557,Z5163,Z557,Z557⟩,⟨Z1421,Z6194,Z1421,Z1421⟩,⟨(R u106 Z2281 106),(R (R Z7080 u16 16) u80 80),(R u106 Z2281 106),(R u106 Z2281 106)⟩,Z3427⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3810,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z931 u81 81),Z5445,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨(R u93 Z1590 93),Z6440,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2529 49),(R (R (R Z7473 u16 16) u64 64) u80 80),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z275,Z4804,Z275,Z275⟩,⟨Z1095,(R (R Z5713 u56 56) u120 120),Z1095,Z1095⟩,⟨Z1858,Z6680,Z1858,Z1858⟩,⟨Z2779,(R Z7762 u64 64),Z2779,Z2779⟩⟩,⟨⟨Z465,Z5027,Z465,Z465⟩,⟨Z1336,Z6046,Z1336,Z1336⟩,⟨(R u106 Z2176 106),Z6849,(R u106 Z2176 106),(R u106 Z2176 106)⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨Z580,Z5211,Z580,Z580⟩,⟨Z1445,Z6254,Z1445,Z1445⟩,⟨(R u109 Z2319 109),(R (R Z7173 u16 16) u80 80),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3491⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3868,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z984 u81 81),(R (R Z5498 u63 63) u127 127),(R Z984 u81 81),(R Z984 u81 81)⟩,⟨(R Z1735 u33 33),(R Z6530 u64 64),(R Z1735 u33 33),(R Z1735 u33 33)⟩,⟨(R u49 Z2578 49),Z7516,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z296,Z4838,Z296,Z296⟩,⟨(R Z1147 u88 88),(R (R Z5784 u56 56) u120 120),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1943,Z6739,Z1943,Z1943⟩,⟨(R u49 Z2902 49),Z7818,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u106 Z498 106),Z5076,(R u106 Z498 106),(R u106 Z498 106)⟩,⟨Z1360,Z6094,Z1360,Z1360⟩,⟨Z2209,Z6875,Z2209,Z2209⟩,(R (R Z3316 u120 120) u124 124)⟩,⟨⟨(R Z612 u80 80),Z5275,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u29 Z1483 29),(R (R Z6306 u16 16) u80 80),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2357 109),Z7323,(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3564⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3641,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z721 u80 80),(R (R Z5336 u56 56) u120 120),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u29 Z1503 29),Z6350,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R (R Z2456 u40 40) u64 64),(R (R Z7417 u16 16) u80 80),(R (R Z2456 u40 40) u64 64),(R (R Z2456 u40 40) u64 64)⟩⟩,⟨⟨Z182,Z4751,Z182,Z182⟩,⟨Z1005,(R (R Z5576 u63 63) u127 127),Z1005,Z1005⟩,⟨(R u103 Z1809 103),Z6580,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u60 Z2637 60),Z7612,(R u60 Z2637 60),(R u60 Z2637 60)⟩⟩,⟨⟨(R u103 Z342 103),Z4912,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨(R u24 Z1209 24),Z5974,(R u24 Z1209 24),(R u24 Z1209 24)⟩,⟨(R u104 (R u103 Z2013 103) 104),(R (R Z6780 u16 16) u80 80),(R u104 (R u103 Z2013 103) 104),(R u104 (R u103 Z2013 103) 104)⟩,(R Z2994 u124 124)⟩,⟨⟨Z541,(R (R Z5126 u63 63) u127 127),Z541,Z541⟩,⟨Z1406,Z6154,Z1406,Z1406⟩,⟨Z2251,Z7058,Z2251,Z2251⟩,Z3373⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3760,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z906 u17 17),(R (R Z5413 u56 56) u120 120),(R Z906 u17 17),(R Z906 u17 17)⟩,⟨(R u93 Z1535 93),Z6408,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2507 113),(R (R Z7450 u16 16) u80 80),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u65 Z233 65),Z4785,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1037 u88 88),(R (R (R (R Z5649 u56 56) u63 63) u120 120) u127 127),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1846,(R Z6650 u64 64),Z1846,Z1846⟩,⟨Z2731,(R Z7726 u64 64),Z2731,Z2731⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z4980,(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨(R u93 Z1292 93),Z6016,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2083,(R Z6805 u64 64),Z2083,Z2083⟩,(R u60 Z3061 60)⟩,⟨⟨Z561,(R (R Z5182 u63 63) u127 127),Z561,Z561⟩,⟨Z1425,Z6208,Z1425,Z1425⟩,⟨(R u45 Z2298 45),Z7100,(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3451⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3818,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z936,Z5455,Z936,Z936⟩,⟨Z1606,Z6496,Z1606,Z1606⟩,⟨(R u113 Z2549 113),(R (R (R Z7478 u16 16) u64 64) u80 80),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z282,(R (R Z4812 u63 63) u127 127),Z282,Z282⟩,⟨(R u24 Z1111 24),(R (R Z5721 u56 56) u120 120),(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨(R u104 Z1862 104),Z6696,(R u104 Z1862 104),(R u104 Z1862 104)⟩,⟨(R Z2783 u120 120),Z7777,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R Z482 u42 42),(R (R Z5052 u56 56) u120 120),(R Z482 u42 42),(R Z482 u42 42)⟩,⟨Z1345,Z6062,Z1345,Z1345⟩,⟨(R u106 Z2180 106),Z6853,(R u106 Z2180 106),(R u106 Z2180 106)⟩,Z3195⟩,⟨⟨(R Z588 u16 16),Z5224,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1453,Z6266,Z1453,Z1453⟩,⟨(R u109 Z2323 109),(R (R Z7197 u16 16) u80 80),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3498⟩⟩,⟨⟨⟨Z159,Z3876,Z159,Z159⟩,⟨Z989,(R (R (R (R Z5505 u56 56) u63 63) u120 120) u127 127),Z989,Z989⟩,⟨(R u106 Z1752 106),Z6542,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u49 Z2588 49),Z7536,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z300,Z4849,Z300,Z300⟩,⟨(R u24 Z1155 24),(R (R Z5816 u63 63) u127 127),(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨(R u104 Z1951 104),Z6745,(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R u113 Z2934 113),(R Z7826 u64 64),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z502,(R (R Z5087 u63 63) u127 127),Z502,Z502⟩,⟨Z1370,Z6108,Z1370,Z1370⟩,⟨Z2223,(R Z6880 u64 64),Z2223,Z2223⟩,Z3320⟩,⟨⟨(R Z616 u80 80),(R (R Z5302 u63 63) u127 127),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u93 Z1487 93),(R (R Z6314 u16 16) u80 80),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 (R u106 Z2361 106) 109),Z7377,(R u109 (R u106 Z2361 106) 109),(R u109 (R u106 Z2361 106) 109)⟩,Z3574⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3649,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z746 u16 16),Z5350,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u29 Z1507 29),Z6366,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R (R (R Z2460 u16 16) u40 40) u64 64),(R (R Z7434 u16 16) u80 80),(R (R (R Z2460 u16 16) u40 40) u64 64),(R (R (R Z2460 u16 16) u40 40) u64 64)⟩⟩,⟨⟨Z187,Z4756,Z187,Z187⟩,⟨Z1009,Z5587,Z1009,Z1009⟩,⟨Z1820,Z6590,Z1820,Z1820⟩,⟨Z2670,(R Z7622 u64 64),Z2670,Z2670⟩⟩,⟨⟨(R u103 Z346 103),Z4939,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨(R u24 Z1218 24),Z5986,(R u24 Z1218 24),(R u24 Z1218 24)⟩,⟨(R u103 Z2021 103),(R (R Z6786 u16 16) u80 80),(R u103 Z2021 103),(R u103 Z2021 103)⟩,Z3041⟩,⟨⟨Z545,Z5138,Z545,Z545⟩,⟨Z1410,Z6162,Z1410,Z1410⟩,⟨(R u60 Z2261 60),(R (R Z7069 u16 16) u80 80),(R u60 Z2261 60),(R u60 Z2261 60)⟩,Z3384⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3764,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z921,Z5420,Z921,Z921⟩,⟨(R u29 Z1555 29),Z6416,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2515 113),(R (R Z7455 u16 16) u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z261,Z4793,Z261,Z261⟩,⟨(R u29 Z1044 29),(R (R Z5662 u63 63) u127 127),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u104 Z1850 104),Z6660,(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨Z2754,Z7734,Z2754,Z2754⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z5001 u63 63) u127 127),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1307,Z6024,Z1307,Z1307⟩,⟨(R u109 Z2121 109),Z6815,(R u109 Z2121 109),(R u109 Z2121 109)⟩,(R u60 Z3068 60)⟩,⟨⟨Z565,Z5193,Z565,Z565⟩,⟨Z1430,Z6218,Z1430,Z1430⟩,⟨(R u45 Z2307 45),Z7138,(R u45 Z2307 45),(R u45 Z2307 45)⟩,Z3456⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3825,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z960 u17 17),Z5464,(R Z960 u17 17),(R Z960 u17 17)⟩,⟨(R (R Z1653 u80 80) u88 88),Z6510,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u113 Z2553 113),(R (R (R Z7485 u16 16) u64 64) u80 80),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z288,Z4817,Z288,Z288⟩,⟨Z1131,Z5741,Z1131,Z1131⟩,⟨Z1871,(R Z6712 u64 64),Z1871,Z1871⟩,⟨Z2787,(R Z7781 u64 64),Z2787,Z2787⟩⟩,⟨⟨Z486,Z5062,Z486,Z486⟩,⟨Z1350,Z6074,Z1350,Z1350⟩,⟨(R u106 Z2185 106),Z6864,(R u106 Z2185 106),(R u106 Z2185 106)⟩,Z3208⟩,⟨⟨Z594,(R (R Z5254 u56 56) u120 120),Z594,Z594⟩,⟨(R Z1462 u124 124),Z6278,(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u109 Z2328 109),(R Z7282 u64 64),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3505⟩⟩,⟨⟨⟨Z165,Z3881,Z165,Z165⟩,⟨Z993,(R (R Z5520 u63 63) u127 127),Z993,Z993⟩,⟨(R u106 Z1758 106),Z6552,(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨(R u113 Z2602 113),(R Z7556 u64 64),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z321,(R (R Z4858 u63 63) u127 127),Z321,Z321⟩,⟨Z1193,(R (R (R (R Z5865 u56 56) u63 63) u120 120) u127 127),Z1193,Z1193⟩,⟨(R u104 Z1962 104),Z6750,(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨(R u60 Z2947 60),(R Z7832 u64 64),(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨Z506,Z5091,Z506,Z506⟩,⟨Z1388,Z6118,Z1388,Z1388⟩,⟨Z2235,(R (R Z6933 u16 16) u80 80),Z2235,Z2235⟩,Z3327⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z5313,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1491 93),(R (R Z6326 u16 16) u80 80),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2365 109),(R Z7394 u64 64),(R u109 Z2365 109),(R u109 Z2365 109)⟩,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3618,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z671,Z5318,Z671,Z671⟩,⟨(R u93 Z1496 93),(R (R Z6336 u16 16) u80 80),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2409 109),(R (R Z7405 u16 16) u80 80),(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨Z174,Z4737,Z174,Z174⟩,⟨Z998,(R (R Z5538 u56 56) u120 120),Z998,Z998⟩,⟨(R (R Z1788 u33 33) u39 39),Z6562,(R (R Z1788 u33 33) u39 39),(R (R Z1788 u33 33) u39 39)⟩,⟨(R u113 Z2613 113),Z7586,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z331,Z4874,Z331,Z331⟩,⟨(R Z1199 u88 88),Z5958,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z1975,(R Z6763 u64 64),Z1975,Z1975⟩,⟨(R u106 Z2978 106),(R Z7847 u64 64),(R u106 Z2978 106),(R u106 Z2978 106)⟩⟩,⟨⟨Z524,(R (R Z5101 u63 63) u127 127),Z524,Z524⟩,⟨Z1393,Z6132,Z1393,Z1393⟩,⟨Z2240,(R (R Z6940 u16 16) u80 80),Z2240,Z2240⟩,Z3339⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3719,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z773 u80 80),(R (R Z5369 u56 56) u120 120),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u93 Z1528 93),Z6384,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u104 Z2475 104),(R (R Z7442 u16 16) u80 80),(R u104 Z2475 104),(R u104 Z2475 104)⟩⟩,⟨⟨Z192,Z4770,Z192,Z192⟩,⟨Z1024,Z5611,Z1024,Z1024⟩,⟨Z1828,Z6630,Z1828,Z1828⟩,⟨(R (R Z2679 u120 120) u124 124),(R Z7704 u64 64),(R (R Z2679 u120 120) u124 124),(R (R Z2679 u120 120) u124 124)⟩⟩,⟨⟨(R u24 Z359 24),Z4957,(R u24 Z359 24),(R u24 Z359 24)⟩,⟨Z1254,Z5996,Z1254,Z1254⟩,⟨(R u104 (R u103 Z2060 103) 104),(R (R Z6791 u16 16) u80 80),(R u104 (R u103 Z2060 103) 104),(R u104 (R u103 Z2060 103) 104)⟩,(R Z3049 u124 124)⟩,⟨⟨Z551,(R (R Z5147 u63 63) u127 127),Z551,Z551⟩,⟨(R u60 Z1417 60),Z6178,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u106 Z2272 106),(R (R Z7077 u16 16) u80 80),(R u106 Z2272 106),(R u106 Z2272 106)⟩,Z3417⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3794,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z927,(R (R Z5439 u56 56) u120 120),Z927,Z927⟩,⟨(R u93 Z1580 93),Z6434,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2525 49),(R (R Z7470 u16 16) u80 80),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z267,Z4801,Z267,Z267⟩,⟨(R u93 Z1082 93),(R (R (R (R Z5704 u56 56) u63 63) u120 120) u127 127),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u104 Z1855 104),(R Z6670 u64 64),(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨Z2770,Z7751,Z2770,Z2770⟩⟩,⟨⟨Z455,(R (R Z5017 u56 56) u120 120),Z455,Z455⟩,⟨Z1328,Z6038,Z1328,Z1328⟩,⟨(R u106 Z2171 106),Z6842,(R u106 Z2171 106),(R u106 Z2171 106)⟩,(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨Z574,(R (R Z5204 u56 56) u120 120),Z574,Z574⟩,⟨Z1441,Z6242,Z1441,Z1441⟩,⟨(R u109 Z2316 109),(R Z7166 u64 64),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3467⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3861,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z972,Z5479,Z972,Z972⟩,⟨(R (R Z1658 u80 80) u88 88),Z6522,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u113 Z2558 113),Z7494,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z293,Z4829,Z293,Z293⟩,⟨(R Z1144 u88 88),(R (R Z5752 u63 63) u127 127),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u109 (R u103 Z1912 103) 109),(R (R Z6733 u16 16) u80 80),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R (R Z2835 u120 120) u127 127),(R Z7793 u64 64),(R (R Z2835 u120 120) u127 127),(R (R Z2835 u120 120) u127 127)⟩⟩,⟨⟨(R u106 Z495 106),(R (R Z5072 u63 63) u127 127),(R u106 Z495 106),(R u106 Z495 106)⟩,⟨Z1357,Z6086,Z1357,Z1357⟩,⟨Z2197,Z6869,Z2197,Z2197⟩,(R (R Z3313 u124 124) u127 127)⟩,⟨⟨Z606,(R (R Z5264 u56 56) u120 120),Z606,Z606⟩,⟨(R u29 Z1469 29),(R (R Z6296 u16 16) u80 80),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u45 Z2338 45),(R (R Z7302 u16 16) u80 80),(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3547⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3633,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z718 u80 80),Z5328,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨Z1500,(R (R Z6344 u16 16) u80 80),Z1500,Z1500⟩,⟨(R u109 Z2421 109),(R (R Z7413 u16 16) u80 80),(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨Z178,Z4742,Z178,Z178⟩,⟨(R u24 Z1002 24),(R (R Z5555 u56 56) u120 120),(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨Z1799,Z6574,Z1799,Z1799⟩,⟨(R u113 Z2617 113),(R Z7596 u64 64),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u103 Z336 103),(R (R Z4899 u56 56) u120 120),(R u103 Z336 103),(R u103 Z336 103)⟩,⟨(R u24 Z1204 24),Z5968,(R u24 Z1204 24),(R u24 Z1204 24)⟩,⟨(R u104 (R u103 Z2008 103) 104),Z6772,(R u104 (R u103 Z2008 103) 104),(R u104 (R u103 Z2008 103) 104)⟩,Z2990⟩,⟨⟨Z531,Z5113,Z531,Z531⟩,⟨Z1400,Z6144,Z1400,Z1400⟩,⟨(R u60 Z2248 60),(R Z6970 u64 64),(R u60 Z2248 60),(R u60 Z2248 60)⟩,Z3357⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3756,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z894,(R (R Z5381 u63 63) u127 127),Z894,Z894⟩,⟨(R u93 Z1532 93),Z6394,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u49 Z2491 49),(R (R Z7447 u16 16) u80 80),(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨(R u65 Z221 65),Z4782,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1031,(R (R Z5624 u63 63) u127 127),Z1031,Z1031⟩,⟨Z1838,Z6640,Z1838,Z1838⟩,⟨(R u113 Z2708 113),(R Z7717 u64 64),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u104 Z383 104),(R (R Z4975 u56 56) u120 120),(R u104 Z383 104),(R u104 Z383 104)⟩,⟨(R u93 Z1281 93),Z6008,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u104 Z2067 104),Z6799,(R u104 Z2067 104),(R u104 Z2067 104)⟩,(R u60 Z3055 60)⟩,⟨⟨Z558,(R (R Z5164 u63 63) u127 127),Z558,Z558⟩,⟨(R u60 Z1422 60),Z6196,(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨(R u106 Z2283 106),(R (R (R Z7081 u16 16) u64 64) u80 80),(R u106 Z2283 106),(R u106 Z2283 106)⟩,Z3433⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3811,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R Z932 u81 81),Z5452,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨(R u93 Z1591 93),Z6444,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2530 49),(R (R Z7475 u16 16) u80 80),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z276,Z4807,Z276,Z276⟩,⟨Z1101,Z5715,Z1101,Z1101⟩,⟨Z1859,Z6690,Z1859,Z1859⟩,⟨Z2780,(R Z7765 u64 64),Z2780,Z2780⟩⟩,⟨⟨Z471,(R (R Z5028 u63 63) u127 127),Z471,Z471⟩,⟨Z1341,Z6050,Z1341,Z1341⟩,⟨(R u106 Z2177 106),Z6850,(R u106 Z2177 106),(R u106 Z2177 106)⟩,Z3158⟩,⟨⟨Z581,Z5213,Z581,Z581⟩,⟨Z1447,Z6256,Z1447,Z1447⟩,⟨(R u109 Z2320 109),(R (R Z7191 u16 16) u80 80),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3493⟩⟩,⟨⟨⟨Z139,Z3873,Z139,Z139⟩,⟨(R Z985 u81 81),(R (R Z5499 u56 56) u120 120),(R Z985 u81 81),(R Z985 u81 81)⟩,⟨(R (R Z1736 u33 33) u42 42),(R Z6532 u64 64),(R (R Z1736 u33 33) u42 42),(R (R Z1736 u33 33) u42 42)⟩,⟨(R u49 Z2579 49),(R Z7521 u64 64),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z297,(R (R Z4845 u56 56) u120 120),Z297,Z297⟩,⟨Z1148,(R (R (R (R Z5785 u56 56) u63 63) u120 120) u127 127),Z1148,Z1148⟩,⟨Z1944,Z6741,Z1944,Z1944⟩,⟨(R u113 Z2921 113),Z7820,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z499,Z5077,Z499,Z499⟩,⟨Z1363,(R Z6098 u64 64),Z1363,Z1363⟩,⟨Z2212,(R Z6877 u64 64),Z2212,Z2212⟩,Z3317⟩,⟨⟨(R Z613 u80 80),(R (R Z5281 u56 56) u120 120),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u93 Z1484 93),(R (R Z6308 u16 16) u80 80),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2358 109),(R Z7352 u64 64),(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3566⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z3642,(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨Z722,(R (R Z5339 u63 63) u127 127),Z722,Z722⟩,⟨(R u29 Z1504 29),Z6358,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R (R Z2457 u16 16) u40 40),(R (R Z7419 u16 16) u80 80),(R (R Z2457 u16 16) u40 40),(R (R Z2457 u16 16) u40 40)⟩⟩,⟨⟨Z183,Z4752,Z183,Z183⟩,⟨(R u24 Z1006 24),(R (R Z5582 u56 56) u120 120),(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨(R u103 Z1810 103),Z6584,(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨(R u60 Z2648 60),Z7614,(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨Z343,(R (R Z4917 u56 56) u120 120),Z343,Z343⟩,⟨(R u24 Z1212 24),Z5976,(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨(R u103 Z2015 103),(R (R Z6782 u16 16) u80 80),(R u103 Z2015 103),(R u103 Z2015 103)⟩,Z2999⟩,⟨⟨Z542,Z5127,Z542,Z542⟩,⟨Z1407,Z6156,Z1407,Z1407⟩,⟨(R u60 Z2252 60),Z7059,(R u60 Z2252 60),(R u60 Z2252 60)⟩,Z3375⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3761,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z907 u17 17),(R (R (R (R Z5414 u56 56) u63 63) u120 120) u127 127),(R Z907 u17 17),(R Z907 u17 17)⟩,⟨(R u93 Z1536 93),Z6410,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u113 Z2508 113),(R (R Z7451 u16 16) u80 80),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z244,Z4788,Z244,Z244⟩,⟨(R Z1038 u88 88),(R (R Z5652 u63 63) u127 127),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1847,(R Z6652 u64 64),Z1847,Z1847⟩,⟨Z2734,(R Z7729 u64 64),Z2734,Z2734⟩⟩,⟨⟨Z406,Z4982,Z406,Z406⟩,⟨(R u93 Z1293 93),Z6018,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u109 (R u106 Z2110 106) 109),Z6808,(R u109 (R u106 Z2110 106) 109),(R u109 (R u106 Z2110 106) 109)⟩,(R u60 Z3062 60)⟩,⟨⟨Z562,(R (R Z5188 u56 56) u120 120),Z562,Z562⟩,⟨(R u60 Z1426 60),Z6210,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u45 Z2303 45),(R Z7106 u64 64),(R u45 Z2303 45),(R u45 Z2303 45)⟩,Z3452⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3821,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R Z957 u17 17),(R (R Z5460 u56 56) u120 120),(R Z957 u17 17),(R Z957 u17 17)⟩,⟨(R (R Z1629 u16 16) u64 64),Z6498,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u113 Z2550 113),(R (R Z7481 u16 16) u80 80),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z284,Z4813,Z284,Z284⟩,⟨Z1114,Z5723,Z1114,Z1114⟩,⟨(R u104 Z1863 104),(R Z6700 u64 64),(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨(R Z2784 u120 120),Z7778,(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨(R Z483 u42 42),(R (R (R (R Z5053 u56 56) u63 63) u120 120) u127 127),(R Z483 u42 42),(R Z483 u42 42)⟩,⟨Z1347,Z6064,Z1347,Z1347⟩,⟨(R u106 Z2182 106),Z6854,(R u106 Z2182 106),(R u106 Z2182 106)⟩,Z3198⟩,⟨⟨(R Z590 u16 16),(R (R Z5234 u63 63) u127 127),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1456,Z6268,Z1456,Z1456⟩,⟨(R u109 Z2324 109),(R (R Z7200 u16 16) u80 80),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3500⟩⟩,⟨⟨⟨Z162,Z3877,Z162,Z162⟩,⟨(R u24 Z990 24),(R (R Z5508 u63 63) u127 127),(R u24 Z990 24),(R u24 Z990 24)⟩,⟨(R u106 Z1753 106),Z6544,(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u49 Z2589 49),(R Z7538 u64 64),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z308,Z4850,Z308,Z308⟩,⟨(R u24 Z1157 24),(R (R Z5858 u56 56) u120 120),(R u24 Z1157 24),(R u24 Z1157 24)⟩,⟨(R u104 Z1953 104),Z6746,(R u104 Z1953 104),(R u104 Z1953 104)⟩,⟨(R u113 Z2939 113),(R Z7829 u64 64),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u106 Z503 106),Z5088,(R u106 Z503 106),(R u106 Z503 106)⟩,⟨Z1380,(R (R Z6110 u16 16) u80 80),Z1380,Z1380⟩,⟨Z2224,(R Z6882 u64 64),Z2224,Z2224⟩,Z3321⟩,⟨⟨(R Z617 u80 80),(R (R Z5308 u56 56) u120 120),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u93 Z1488 93),(R (R Z6316 u16 16) u80 80),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 (R u106 Z2362 106) 109),Z7381,(R u109 (R u106 Z2362 106) 109),(R u109 (R u106 Z2362 106) 109)⟩,Z3578⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3651,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z747 u16 16),(R (R Z5351 u63 63) u127 127),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u29 Z1508 29),Z6368,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R (R (R Z2461 u16 16) u40 40) u64 64),(R (R Z7435 u16 16) u80 80),(R (R (R Z2461 u16 16) u40 40) u64 64),(R (R (R Z2461 u16 16) u40 40) u64 64)⟩⟩,⟨⟨Z188,Z4757,Z188,Z188⟩,⟨Z1017,(R (R Z5597 u63 63) u127 127),Z1017,Z1017⟩,⟨Z1821,Z6592,Z1821,Z1821⟩,⟨(R (R Z2675 u120 120) u124 124),Z7623,(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨Z347,Z4941,Z347,Z347⟩,⟨(R u24 Z1222 24),Z5988,(R u24 Z1222 24),(R u24 Z1222 24)⟩,⟨(R u103 Z2022 103),(R (R Z6787 u16 16) u80 80),(R u103 Z2022 103),(R u103 Z2022 103)⟩,Z3045⟩,⟨⟨Z546,Z5139,Z546,Z546⟩,⟨Z1411,Z6164,Z1411,Z1411⟩,⟨(R u60 Z2262 60),(R (R Z7072 u16 16) u80 80),(R u60 Z2262 60),(R u60 Z2262 60)⟩,Z3385⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3765,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z922,Z5422,Z922,Z922⟩,⟨(R u29 Z1556 29),Z6422,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 (R (R Z2521 u81 81) u97 97) 113),(R (R Z7458 u16 16) u80 80),(R u113 (R (R Z2521 u81 81) u97 97) 113),(R u113 (R (R Z2521 u81 81) u97 97) 113)⟩⟩,⟨⟨Z262,(R (R Z4795 u56 56) u120 120),Z262,Z262⟩,⟨(R Z1065 u17 17),(R (R Z5671 u63 63) u127 127),(R Z1065 u17 17),(R Z1065 u17 17)⟩,⟨(R u104 Z1851 104),Z6662,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R Z2756 u56 56),Z7735,(R Z2756 u56 56),(R Z2756 u56 56)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z5008 u56 56) u120 120),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1311,(R Z6026 u64 64),Z1311,Z1311⟩,⟨(R u109 Z2122 109),(R Z6817 u64 64),(R u109 Z2122 109),(R u109 Z2122 109)⟩,(R u60 Z3072 60)⟩,⟨⟨Z567,Z5194,Z567,Z567⟩,⟨(R u60 Z1431 60),Z6224,(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R u45 Z2312 45),Z7140,(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3458⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3830,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z962 u17 17),Z5467,(R Z962 u17 17),(R Z962 u17 17)⟩,⟨(R Z1654 u88 88),Z6512,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2554 113),(R (R Z7486 u16 16) u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z289,Z4820,Z289,Z289⟩,⟨Z1139,(R (R Z5742 u63 63) u127 127),Z1139,Z1139⟩,⟨(R u109 (R u103 Z1899 103) 109),(R (R Z6716 u16 16) u80 80),(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R (R Z2809 u56 56) u63 63),Z7782,(R (R Z2809 u56 56) u63 63),(R (R Z2809 u56 56) u63 63)⟩⟩,⟨⟨Z488,Z5063,Z488,Z488⟩,⟨Z1353,Z6076,Z1353,Z1353⟩,⟨(R u106 Z2186 106),Z6865,(R u106 Z2186 106),(R u106 Z2186 106)⟩,Z3209⟩,⟨⟨Z599,(R (R Z5257 u63 63) u127 127),Z599,Z599⟩,⟨(R Z1463 u124 124),Z6280,(R Z1463 u124 124),(R Z1463 u124 124)⟩,⟨(R u45 Z2331 45),(R (R Z7297 u16 16) u80 80),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3506⟩⟩,⟨⟨⟨Z166,Z4733,Z166,Z166⟩,⟨(R u24 Z994 24),Z5522,(R u24 Z994 24),(R u24 Z994 24)⟩,⟨(R Z1761 u97 97),Z6554,(R Z1761 u97 97),(R Z1761 u97 97)⟩,⟨(R u113 Z2603 113),(R Z7560 u64 64),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R Z323 u39 39),Z4862,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨(R Z1195 u88 88),(R (R (R (R Z5871 u56 56) u63 63) u120 120) u127 127),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u104 Z1963 104),Z6751,(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R u60 Z2950 60),Z7840,(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩,⟨⟨Z512,Z5093,Z512,Z512⟩,⟨Z1389,Z6120,Z1389,Z1389⟩,⟨Z2236,(R (R Z6935 u16 16) u80 80),Z2236,Z2236⟩,Z3328⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z5314,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1492 93),(R (R Z6327 u16 16) u80 80),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨Z2382,(R (R Z7398 u16 16) u80 80),Z2382,Z2382⟩,Z3596⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30989 ok30989)
