import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1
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
private def s28897 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3211601) (lf 57349) (lf 57349)) (node (lf 88859811120685952419553314) (lf 783712100156768284) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 98531217821732469624815622) (lf 1130494775464869902) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 9003074085041038983332) (lf 7674521152677973508110) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 1122313) (lf 109964249595928) (lf 1122313) (lf 1122313)) (node (lf 16040452239) (lf 98966650126366) (lf 16040452239) (lf 16040452239)) (node (lf 121510062301325) (lf 1130533259983028262) (lf 121510062301325) (lf 121510062301325)) (node (lf 130307497500845) (lf 7305739397988488773654) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 5435940873) (lf 13087637548) (lf 5435940873) (lf 5435940873)) (node (lf 135802102669479) (lf 7527172396562072010796) (lf 135802102669479) (lf 135802102669479)) (node (lf 12544308438262509764628) (lf 140754334613612) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 1135041812513980596) (lf 9003056034351061729318) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 3825410071) (lf 1008892084880637976) (lf 3825410071) (lf 3825410071)) (node (lf 4094074925) (lf 131955086458956) (lf 4094074925) (lf 4094074925)) (node (lf 15101305045) (lf 8781478916191355863048) (lf 15101305045) (lf 15101305045)) (node (lf 3408145) (lf 8781713156148537688168) (lf 3408145) (lf 3408145)))) (node (node (node (lf 1335435) (lf 3318163) (lf 1335435) (lf 1335435)) (node (lf 57728185999399) (lf 8264952078723155656732) (lf 57728185999399) (lf 57728185999399)) (node (lf 44535120437257) (lf 140754333843470) (lf 44535120437257) (lf 44535120437257)) (node (lf 16577847527) (lf 6789149494732342476814) (lf 16577847527) (lf 16577847527))) (node (node (lf 80396297311661228071944203) (lf 864780749122306076) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 16308936883) (lf 9298113863140357341214) (lf 16308936883) (lf 16308936883)) (node (lf 61028197556295) (lf 1130512371275055172) (lf 61028197556295) (lf 61028197556295)) (node (lf 1080995317913796782) (lf 8707908120375079010326) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 46730922074131) (lf 12885450816) (lf 46730922074131) (lf 46730922074131)) (node (lf 31339772813353) (lf 11677581358) (lf 31339772813353) (lf 31339772813353)) (node (lf 14430134423) (lf 8707493781512778776584) (lf 14430134423) (lf 14430134423)) (node (lf 7986815033) (lf 9076734934150581715000) (lf 7986815033) (lf 7986815033))) (node (node (lf 990878240020267148) (lf 116553870016536) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 4362592303) (lf 698136016694919176) (lf 4362592303) (lf 4362592303)) (node (lf 15101321375) (lf 8707800026287440527368) (lf 15101321375) (lf 15101321375)) (lf 3260711))) (node (node (node (lf 10000343173) (lf 3309933) (lf 10000343173) (lf 10000343173)) (node (lf 59926403964965) (lf 10469621788) (lf 59926403964965) (lf 59926403964965)) (node (lf 114912455598217) (lf 1130534358420930582) (lf 114912455598217) (lf 114912455598217)) (node (lf 131957033582820) (lf 8707908115977032499214) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 112710479093899) (lf 10940022812) (lf 112710479093899) (lf 112710479093899)) (node (lf 134702322573477) (lf 12080021544) (lf 134702322573477) (lf 134702322573477)) (node (lf 62128917192781) (lf 1130533262130511942) (lf 62128917192781) (lf 62128917192781)) (node (lf 141303419363561) (lf 1153012775078117412) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 954862087049461892) (lf 1135019264605519939) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 106115288719541) (lf 7379562420672666271798) (lf 106115288719541) (lf 106115288719541)) (node (lf 15034138824) (lf 1153002877594271752) (lf 15034138824) (lf 15034138824)) (node (lf 141304224719069) (lf 1153030369411907652) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 6509813789) (lf 864791188308672536) (lf 6509813789) (lf 6509813789)) (node (lf 141300197728441) (lf 936833943771676680) (lf 141300197728441) (lf 141300197728441)) (node (lf 1876131) (lf 6051171644292049518604) (lf 1876131) (lf 1876131)) (lf 3359035))) (node (node (node (lf 2617368583) (lf 3391869) (lf 2617368583) (lf 2617368583)) (node (lf 15906218125) (lf 1134993975837786142) (lf 15906218125) (lf 15906218125)) (node (lf 59928820162629) (lf 936838890701586468) (lf 59928820162629) (lf 59928820162629)) (node (lf 62129722712141) (lf 7674737328758622568468) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 5301985295) (lf 13087522846) (lf 5301985295) (lf 5301985295)) (node (lf 1499191) (lf 13422362664) (lf 1499191) (lf 1499191)) (node (lf 14430150867) (lf 1130533264412213352) (lf 14430150867) (lf 14430150867)) (node (lf 9445818464107210014928) (lf 8707908128071660404772) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 118208171532435) (lf 15033983072) (lf 118208171532435) (lf 118208171532435)) (node (lf 2056381) (lf 123158187999296) (lf 2056381) (lf 2056381)) (node (lf 1826971) (lf 8781388844198808289288) (lf 1826971) (lf 1826971)) (node (lf 3162371) (lf 8707908146763358076998) (lf 3162371) (lf 3162371))) (node (node (lf 1368227) (lf 117653516173336) (lf 1368227) (lf 1368227)) (node (lf 97926090784102505085681668) (lf 1130484879725854732) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7047258149) (lf 8707754992490189996044) (lf 7047258149) (lf 7047258149)) (lf 3260743)))) (node (node (node (node (lf 286739) (lf 3424597) (lf 286739) (lf 286739)) (node (lf 100617059360903) (lf 85767141785628) (lf 100617059360903) (lf 100617059360903)) (node (lf 963880284776317062) (lf 1130511268139532302) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 7047274567) (lf 1153003977508569102) (lf 7047274567) (lf 7047274567))) (node (node (lf 4899151881) (lf 116553870237720) (lf 4899151881) (lf 4899151881)) (node (lf 12953444525) (lf 100066161770526) (lf 12953444525) (lf 12953444525)) (node (lf 130306960629901) (lf 140754334040102) (lf 130306960629901) (lf 130306960629901)) (node (lf 8855504637150434525356) (lf 8707745990788493377558) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 663565) (lf 864790095440904244) (lf 663565) (lf 663565)) (node (lf 135801968418967) (lf 112161729380396) (lf 135801968418967) (lf 135801968418967)) (node (lf 14832803989) (lf 140754334629998) (lf 14832803989) (lf 14832803989)) (node (lf 2023543) (lf 1153056755678101542) (lf 2023543) (lf 2023543))) (node (node (lf 31337759285257) (lf 783713199668314136) (lf 31337759285257) (lf 31337759285257)) (node (lf 12953559221) (lf 9298167936022699835476) (lf 12953559221) (lf 12953559221)) (node (lf 14832804045) (lf 7305793433487435923464) (lf 14832804045) (lf 14832804045)) (node (lf 3162391) (lf 1153056760107286632) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1089541) (lf 3490145) (lf 1089541) (lf 1089541)) (node (lf 57727112224777) (lf 8264961085922410414108) (lf 57727112224777) (lf 57727112224777)) (node (lf 12101424440460528091144) (lf 1130511268542185492) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 16577781927) (lf 7305739393590442262542) (lf 16577781927) (lf 16577781927))) (node (node (lf 11476787339) (lf 918820090991370268) (lf 11476787339) (lf 11476787339)) (node (lf 1482805) (lf 9298239963929923944478) (lf 1482805) (lf 1482805)) (node (lf 100949364644900102929465358) (lf 1130531062973005892) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 131407344877742) (lf 1153051257046138902) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 46732801187861) (lf 109956397858883) (lf 46732801187861) (lf 46732801187861)) (node (lf 4362543159) (lf 100067638165556) (lf 4362543159) (lf 4362543159)) (node (lf 16577650887) (lf 6124958618387998687240) (lf 16577650887) (lf 16577650887)) (node (lf 2056315) (lf 9003056044246666379320) (lf 2056315) (lf 2056315))) (node (node (lf 1302559) (lf 327704) (lf 1302559) (lf 1302559)) (node (lf 12953575607) (lf 698140414741495816) (lf 12953575607) (lf 12953575607)) (node (lf 15101321425) (lf 1153035862943596552) (lf 15101321425) (lf 15101321425)) (lf 3375405))) (node (node (node (lf 11074117765) (lf 3375473) (lf 11074117765) (lf 11074117765)) (node (lf 11068532865973856059404) (lf 117658213859356) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 15638077641) (lf 140747891458070) (lf 15638077641) (lf 15638077641)) (node (lf 131957033566408) (lf 1153052356020912142) (lf 131957033566408) (lf 131957033566408))) (node (node (lf 112711552835717) (lf 864780749256523806) (lf 112711552835717) (lf 112711552835717)) (node (lf 134702859493557) (lf 963870381587218472) (lf 134702859493557) (lf 134702859493557)) (node (lf 7584096337) (lf 1130538759688732742) (lf 7584096337) (lf 7584096337)) (node (lf 17248952559) (lf 8781478931584518651940) (lf 17248952559) (lf 17248952559))) (node (node (lf 47830836387863) (lf 117653516173379) (lf 47830836387863) (lf 47830836387863)) (node (lf 12886417590) (lf 109963377180726) (lf 12886417590) (lf 12886417590)) (node (lf 761931) (lf 7674521149379438624776) (lf 761931) (lf 761931)) (node (lf 9445872513900345000124) (lf 1153035866970128452) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 532511) (lf 918839882200645656) (lf 532511) (lf 532511)) (node (lf 1597507) (lf 1062934733338279944) (lf 1597507) (lf 1597507)) (node (lf 1892515) (lf 8559964867118130970636) (lf 1892515) (lf 1892515)) (lf 3408193))) (node (node (node (lf 4765048839) (lf 3506557) (lf 4765048839) (lf 4765048839)) (node (lf 1433647) (lf 8855211861385427648542) (lf 1433647) (lf 1433647)) (node (lf 100344827939109294114947140) (lf 1062939682415673380) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 62129722466349) (lf 8707800032884510294036) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 96217938911371) (lf 13086867496) (lf 96217938911371) (lf 96217938911371)) (node (lf 65425170161703) (lf 1135019264605519912) (lf 65425170161703) (lf 65425170161703)) (node (lf 1744981) (lf 1130538761970434152) (lf 1744981) (lf 1744981)) (node (lf 16443662515) (lf 1153051257985663012) (lf 16443662515) (lf 16443662515))) (node (node (lf 118209782210711) (lf 16107724912) (lf 118209782210711) (lf 118209782210711)) (node (lf 2056383) (lf 9298077857433082495048) (lf 2056383) (lf 2056383)) (node (lf 2056395) (lf 7305658325498614562824) (lf 2056395) (lf 2056395)) (node (lf 3293443) (lf 9076861042636729712710) (lf 3293443) (lf 3293443))) (node (node (lf 88255274378863047984037892) (lf 14362001432) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 125907840344261) (lf 1130511268005314572) (lf 125907840344261) (lf 125907840344261)) (node (lf 7852564517) (lf 1153035863212032012) (lf 7852564517) (lf 7852564517)) (lf 3424585)))) (node (node (node (node (lf 1204357) (lf 3473751) (lf 1204357) (lf 1204357)) (node (lf 1035927981531652258) (lf 1134992876326158364) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 1646665) (lf 1044920335231418382) (lf 1646665) (lf 1646665)) (node (lf 7449927719) (lf 7305649321597894688782) (lf 7449927719) (lf 7449927719))) (node (node (lf 9195012228) (lf 131948912074776) (lf 9195012228) (lf 9195012228)) (node (lf 12886327468) (lf 109961766567966) (lf 12886327468) (lf 12886327468)) (node (lf 8707854109071898132620) (lf 1044936279022436408) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1957999) (lf 7674737329858134196246) (lf 1957999) (lf 1957999))) (node (node (lf 1543675923) (lf 12215148598) (lf 1543675923) (lf 1543675923)) (node (lf 7010591510958326464662) (lf 819750794927980590) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 134704470204565) (lf 140754334695542) (lf 134704470204565) (lf 134704470204565)) (node (lf 135805928259798) (lf 1153029269094957112) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 1286299) (lf 1008893184392282136) (lf 1286299) (lf 1286299)) (node (lf 12685058221) (lf 138552693194836) (lf 12685058221) (lf 12685058221)) (node (lf 16980353181) (lf 1153029265873731592) (lf 16980353181) (lf 16980353181)) (node (lf 3178789) (lf 1153056760375722092) (lf 3178789) (lf 3178789)))) (node (node (node (lf 4630585349) (lf 3309923) (lf 4630585349) (lf 4630585349)) (node (lf 3154468875) (lf 105563585773596) (lf 3154468875) (lf 3154468875)) (node (lf 110514274869385) (lf 1130533258775068692) (lf 110514274869385) (lf 110514274869385)) (node (lf 7584161893) (lf 9002839848374808018958) (lf 7584161893) (lf 7584161893))) (node (node (lf 1155085) (lf 954848888547205148) (lf 1155085) (lf 1155085)) (node (lf 64324987297813) (lf 954857684640038952) (lf 64324987297813) (lf 64324987297813)) (node (lf 62127843434573) (lf 1130537660042870852) (lf 62127843434573) (lf 62127843434573)) (node (lf 62129856913489) (lf 1153055655092715542) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 117108525670547) (lf 13422362691) (lf 117108525670547) (lf 117108525670547)) (node (lf 35737953542169) (lf 9298077846437966217268) (lf 35737953542169) (lf 35737953542169)) (node (lf 135804116066455) (lf 8707502788712033533960) (lf 135804116066455) (lf 135804116066455)) (node (lf 2056427) (lf 9076870042139403075640) (lf 2056427) (lf 2056427))) (node (node (lf 122606218043535) (lf 11543085080) (lf 122606218043535) (lf 122606218043535)) (node (lf 12819292319) (lf 747682759421771784) (lf 12819292319) (lf 12819292319)) (node (lf 17248821457) (lf 9076842994153359736840) (lf 17248821457) (lf 17248821457)) (lf 3506477))) (node (node (node (lf 13221798021) (lf 3482023) (lf 13221798021) (lf 13221798021)) (node (lf 15906218155) (lf 138548935098396) (lf 15906218155) (lf 15906218155)) (node (lf 8560226109437932765320) (lf 1130494776941264932) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16040960235) (lf 9002686729286012026900) (lf 16040960235) (lf 16040960235))) (node (node (lf 918828891447050372) (lf 954849988058832926) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 134702859460773) (lf 954868679756480552) (lf 134702859460773) (lf 134702859460773)) (node (lf 132506252353741) (lf 1130531063778312272) (lf 132506252353741) (lf 132506252353741)) (node (lf 16175177961) (lf 7674737337554715590692) (lf 16175177961) (lf 16175177961))) (node (node (lf 47832447049751) (lf 1597518) (lf 47832447049751) (lf 47832447049751)) (node (lf 516147) (lf 117659958689846) (lf 516147) (lf 516147)) (node (lf 104576584825608356753915930) (lf 9076473698983914684424) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 141304224686273) (lf 1153049061109858372) (lf 141304224686273) (lf 141304224686273))) (node (node (lf 532509) (lf 1135012667535654936) (lf 532509) (lf 532509)) (node (lf 680003) (lf 1098963530357309448) (lf 680003) (lf 680003)) (node (lf 1990851) (lf 6125057699778824273932) (lf 1990851) (lf 1990851)) (lf 3195205))) (node (node (node (lf 13355786375) (lf 107212852920344) (lf 13355786375) (lf 13355786375)) (node (lf 11745452199) (lf 7379481342685233922078) (lf 11745452199) (lf 11745452199)) (node (lf 100344827939109294114897932) (lf 828753601303609382) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 132507057873101) (lf 9076861015148939018260) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 95667109314694) (lf 1335336) (lf 95667109314694) (lf 95667109314694)) (node (lf 93696104730989123407757334) (lf 1135023662652096552) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 64327672045637) (lf 1130534364192292972) (lf 64327672045637) (lf 64327672045637)) (node (lf 2007157) (lf 8781478932684030279718) (lf 2007157) (lf 2007157))) (node (node (lf 963870386419851410) (lf 711654505045000216) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 1400987) (lf 13422411848) (lf 1400987) (lf 1400987)) (node (lf 6510321741) (lf 8781397851398063046664) (lf 6510321741) (lf 6510321741)) (node (lf 3482023) (lf 9003056057440805912656) (lf 3482023) (lf 3482023))) (node (node (lf 810742502000967812) (lf 16912449560) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 8412670172896167502018) (lf 1130531059214909452) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15638241477) (lf 9003074034455920082956) (lf 15638241477) (lf 15638241477)) (lf 3457357)))) (node (node (node (node (lf 1204359) (lf 3440987) (lf 1204359) (lf 1204359)) (node (lf 31338833174565) (lf 94568469331996) (lf 31338833174565) (lf 31338833174565)) (node (lf 57729796874311) (lf 1071941932995690510) (lf 57729796874311) (lf 57729796874311)) (node (lf 16040927463) (lf 8781388847497343172622) (lf 16040927463) (lf 16040927463))) (node (node (lf 13422895238) (lf 548888) (lf 13422895238) (lf 13422895238)) (node (lf 16107700396) (lf 112160789856286) (lf 16107700396) (lf 16107700396)) (node (lf 52232238784583) (lf 1130537659237564472) (lf 52232238784583) (lf 52232238784583)) (node (lf 110620845065368920025317422) (lf 8560226081394077073430) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 12013723795) (lf 954868685058244672) (lf 12013723795) (lf 12013723795)) (node (lf 9076653869361651826838) (lf 900815588220796974) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 65426780905495) (lf 7231754255613330292744) (lf 65426780905495) (lf 65426780905495)) (node (lf 135805122822326) (lf 1153030368606601272) (lf 135805122822326) (lf 135805122822326))) (node (node (lf 1286173) (lf 98959536488472) (lf 1286173) (lf 1286173)) (node (lf 16980091053) (lf 137997836312584) (lf 16980091053) (lf 16980091053)) (node (lf 6376054863) (lf 9002902895471056437256) (lf 6376054863) (lf 6376054863)) (lf 3309861))) (node (node (node (lf 2483200005) (lf 3309929) (lf 2483200005) (lf 2483200005)) (node (lf 11745452171) (lf 8855355975473992138780) (lf 11745452171) (lf 11745452171)) (node (lf 15638012103) (lf 1130494776001740822) (lf 15638012103) (lf 15638012103)) (node (lf 108807456308923179341512744) (lf 7674737325460087685134) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 5167620109) (lf 1080949679992627228) (lf 5167620109) (lf 5167620109)) (node (lf 93091568025198314593222676) (lf 864790088797028392) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 62128917192783) (lf 1130517868967493702) (lf 62128917192783) (lf 62128917192783)) (node (lf 1657386792527921232) (lf 7674593222366639472676) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 117110136283269) (lf 112163272900684) (lf 117110136283269) (lf 117110136283269)) (node (lf 3825639449) (lf 9298167918430513791028) (lf 3825639449) (lf 3825639449)) (node (lf 15101255881) (lf 7674512142180183867400) (lf 15101255881) (lf 15101255881)) (node (lf 14020088513050675216444) (lf 8560181070686570725444) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 999903581552459918) (lf 819754091852234776) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 12953575609) (lf 882790748243132424) (lf 12953575609) (lf 12953575609)) (node (lf 1892581) (lf 1153051256106614792) (lf 1892581) (lf 1892581)) (lf 3522863))) (node (node (node (lf 1543577607) (lf 3449251) (lf 1543577607) (lf 1543577607)) (node (lf 11611185293) (lf 864777994169024542) (lf 11611185293) (lf 11611185293)) (node (lf 13758980235) (lf 891802896575283236) (lf 13758980235) (lf 13758980235)) (node (lf 16040943787) (lf 7231952420594004721684) (lf 16040943787) (lf 16040943787))) (node (node (lf 1171471) (lf 1134993975838007326) (lf 1171471) (lf 1171471)) (node (lf 9002857885867424759956) (lf 109956397858856) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 131956429430984) (lf 1130537660848177232) (lf 131956429430984) (lf 131956429430984)) (node (lf 141303419314385) (lf 8781587017975575740452) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 84023517546404981246148614) (lf 14362001475) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1564861) (lf 109964048269376) (lf 1564861) (lf 1564861)) (node (lf 2056413) (lf 7305649318299359805448) (lf 2056413) (lf 2056413)) (node (lf 141304157569216) (lf 8707800060372300988486) (lf 141304157569216) (lf 141304157569216))) (node (node (lf 794689) (lf 13422362648) (lf 794689) (lf 794689)) (node (lf 1728707) (lf 140747891343368) (lf 1728707) (lf 1728707)) (node (lf 1876069) (lf 7674674273965792755724) (lf 1876069) (lf 1876069)) (lf 3342661))) (node (node (node (lf 11208417415) (lf 94568939094040) (lf 11208417415) (lf 11208417415)) (node (lf 11745419407) (lf 95668115193886) (lf 11745419407) (lf 11745419407)) (node (lf 112713566560397) (lf 1130517866820010022) (lf 112713566560397) (lf 112713566560397)) (node (lf 139104396091597) (lf 1153011674626949142) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 1006739465) (lf 1080958479508570156) (lf 1006739465) (lf 1006739465)) (node (lf 105015777091751) (lf 7527082324569524437036) (lf 105015777091751) (lf 105015777091751)) (node (lf 12544308438262509879364) (lf 1108015261108060268) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 8389566517) (lf 8560181054193896308774) (lf 8389566517) (lf 8389566517))) (node (node (lf 1677910037) (lf 819740897712504856) (lf 1677910037) (lf 1677910037)) (node (lf 4362575925) (lf 13690847308) (lf 4362575925) (lf 4362575925)) (node (lf 6241820701) (lf 7305739390291907379208) (lf 6241820701) (lf 6241820701)) (node (lf 3211529) (lf 9076861048134287851600) (lf 3211529) (lf 3211529))) (node (node (lf 8412526040113556504708) (lf 7526983236581629083676) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 8412670172895966150788) (lf 1130537656284774412) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15906676901) (lf 8559955861018387841038) (lf 15906676901) (lf 15906676901)) (lf 3457359))))) (node (node (node (node (node (lf 155653) (lf 3244369) (lf 155653) (lf 155653)) (node (lf 88859811084653856798556166) (lf 810733698323644444) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 127008023060679) (lf 828747553117241358) (lf 127008023060679) (lf 127008023060679)) (node (lf 1892455) (lf 8559964868217642598414) (lf 1892455) (lf 1892455))) (node (node (lf 2751537159) (lf 112161125400600) (lf 2751537159) (lf 2751537159)) (node (lf 96218744414351) (lf 819741998834958366) (lf 96218744414351) (lf 96218744414351)) (node (lf 130306155323533) (lf 1130534359494672422) (lf 130306155323533) (lf 130306155323533)) (node (lf 139104127393965) (lf 7674674279463350894614) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 663567) (lf 819750794189783086) (lf 663567) (lf 663567)) (node (lf 135802102669463) (lf 918828887218683948) (lf 135802102669463) (lf 135802102669463)) (node (lf 14295916741) (lf 1130537662861443182) (lf 14295916741) (lf 14295916741)) (node (lf 1135041812513849524) (lf 1153049059096592422) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 31337759301641) (lf 1080949679992307736) (lf 31337759301641) (lf 31337759301641)) (node (lf 8389107765) (lf 1080987063388209230) (lf 8389107765) (lf 8389107765)) (node (lf 15101305037) (lf 9002839845076273135624) (lf 15101305037) (lf 15101305037)) (node (lf 3457297) (lf 9076861061328427384936) (lf 3457297) (lf 3457297)))) (node (node (node (lf 1597579) (lf 3375457) (lf 1597579) (lf 1597579)) (node (lf 57727112241161) (lf 8855247889082935050268) (lf 57727112241161) (lf 57727112241161)) (node (lf 57729259970569) (lf 698140415546802196) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040911047) (lf 8560036925811680657422) (lf 16040911047) (lf 16040911047))) (node (node (lf 9597722763) (lf 878307490923020316) (lf 9597722763) (lf 9597722763)) (node (lf 12282388627) (lf 116558836432926) (lf 12282388627) (lf 12282388627)) (node (lf 61029271330887) (lf 936856485035114564) (lf 61029271330887) (lf 61029271330887)) (node (lf 1080995317913796782) (lf 9076843001849941131286) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 29139004497941) (lf 13087801408) (lf 29139004497941) (lf 29139004497941)) (node (lf 31339772813337) (lf 8265096203806836424750) (lf 31339772813337) (lf 31339772813337)) (node (lf 14967038151) (lf 9002641686692668473352) (lf 14967038151) (lf 14967038151)) (node (lf 7852597305) (lf 1153035866164822072) (lf 7852597305) (lf 7852597305))) (node (node (lf 990895282651873428) (lf 117653515862040) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 4228309039) (lf 1130481580922486792) (lf 4228309039) (lf 4228309039)) (node (lf 14967038111) (lf 8781587002582412951560) (lf 14967038111) (lf 14967038111)) (lf 3309863))) (node (node (node (lf 11074084997) (lf 3162479) (lf 11074084997) (lf 11074084997)) (node (lf 59926403915789) (lf 8855392004271011168284) (lf 59926403915789) (lf 59926403915789)) (node (lf 15638012101) (lf 1130537656955863062) (lf 15638012101) (lf 15638012101)) (node (lf 1080992019110461640) (lf 9076861011850404134926) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 112711552835723) (lf 10469531676) (lf 112711552835723) (lf 112711552835723)) (node (lf 134702322573461) (lf 864791188308672552) (lf 134702322573461) (lf 134702322573461)) (node (lf 6510223437) (lf 1130534361642156102) (lf 6510223437) (lf 6510223437)) (node (lf 132507192074449) (lf 7674674287159932289060) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 954862087519248516) (lf 13690830915) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 105565532897460) (lf 7527136373262611120182) (lf 105565532897460) (lf 105565532897460)) (node (lf 15034122440) (lf 6124994647185017716744) (lf 15034122440) (lf 15034122440)) (node (lf 139104664527037) (lf 8560226106682844512324) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 253977) (lf 1008906378532012056) (lf 253977) (lf 253977)) (node (lf 17248559293) (lf 1130517864806744072) (lf 17248559293) (lf 17248559293)) (node (lf 1925351) (lf 6789041407241773760524) (lf 1925351) (lf 1925351)) (lf 3391803))) (node (node (node (lf 4764852231) (lf 3416479) (lf 4764852231) (lf 4764852231)) (node (lf 103915460010125) (lf 10603528222) (lf 103915460010125) (lf 103915460010125)) (node (lf 44535388872717) (lf 1130517866685792292) (lf 44535388872717) (lf 44535388872717)) (node (lf 68726792478765) (lf 8560181044298291658772) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 43432789794827) (lf 94568939094056) (lf 43432789794827) (lf 43432789794827)) (node (lf 31339772698647) (lf 112155421147176) (lf 31339772698647) (lf 31339772698647)) (node (lf 14430134419) (lf 1130534363923857512) (lf 14430134419) (lf 14430134419)) (node (lf 1990771) (lf 9003056033251550101540) (lf 1990771) (lf 1990771))) (node (node (lf 118209782145171) (lf 1135039055815114819) (lf 118209782145171) (lf 118209782145171)) (node (lf 1564851) (lf 138551351017536) (lf 1564851) (lf 1564851)) (node (lf 1728715) (lf 9002749773083725561864) (lf 1728715) (lf 1728715)) (node (lf 3187075) (lf 9003056051943247773766) (lf 3187075) (lf 3187075))) (node (node (lf 1400995) (lf 131948912164888) (lf 1400995) (lf 1400995)) (node (lf 97926681079912863791333380) (lf 1130494775330652172) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7315693637) (lf 8707800028486463782924) (lf 7315693637) (lf 7315693637)) (lf 3293511)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3473749) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 127005875364007) (lf 954848888546983964) (lf 127005875364007) (lf 127005875364007)) (node (lf 1035937878814244998) (lf 1130512367651176462) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 7047274535) (lf 6125057700878335901710) (lf 7047274535) (lf 7047274535))) (node (node (lf 4899282953) (lf 116561319460888) (lf 4899282953) (lf 4899282953)) (node (lf 16174669997) (lf 8265006123018195828766) (lf 16174669997) (lf 16174669997)) (node (lf 8707854109071898132676) (lf 1130511270958104632) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 9298240007368015970476) (lf 9002893895968383074326) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 663561) (lf 1080962877555081268) (lf 663561) (lf 663561)) (node (lf 105015642742935) (lf 1080958476085739564) (lf 105015642742935) (lf 105015642742935)) (node (lf 16443416773) (lf 1130538762775740532) (lf 16443416773) (lf 16443416773)) (node (lf 7986896983) (lf 7305793459875714990136) (lf 7986896983) (lf 7986896983))) (node (node (lf 3825410057) (lf 810734797835190296) (lf 3825410057) (lf 3825410057)) (node (lf 12953559213) (lf 123159530176596) (lf 12953559213) (lf 12953559213)) (node (lf 14832803997) (lf 7674728314962298044424) (lf 14832803997) (lf 14832803997)) (node (lf 3277079) (lf 9076870070726705397868) (lf 3277079) (lf 3277079)))) (node (node (node (lf 872488965) (lf 3514795) (lf 872488965) (lf 872488965)) (node (lf 57728185999369) (lf 100066027552796) (lf 57728185999369) (lf 57728185999369)) (node (lf 114912455614661) (lf 1130512368053829652) (lf 114912455614661) (lf 114912455614661)) (node (lf 15503777959) (lf 7674674275065304383502) (lf 15503777959) (lf 15503777959))) (node (node (lf 13624270987) (lf 918841536836894748) (lf 13624270987) (lf 13624270987)) (node (lf 31339638464533) (lf 131951999451166) (lf 31339638464533) (lf 31339638464533)) (node (lf 1712209) (lf 1062957274601717828) (lf 1712209) (lf 1712209)) (node (lf 1974385) (lf 9076870023447705403414) (lf 1974385) (lf 1974385))) (node (node (lf 83417800140907063963435012) (lf 954873077803057219) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 31339772715033) (lf 7822284277342989189172) (lf 31339772715033) (lf 31339772715033)) (node (lf 14430036119) (lf 6789041405042750504968) (lf 14430036119) (lf 14430036119)) (node (lf 1024123) (lf 1153049060304551992) (lf 1024123) (lf 1024123))) (node (node (lf 2080563215) (lf 783720896249823256) (lf 2080563215) (lf 2080563215)) (node (lf 12953575599) (lf 1130485978969063432) (lf 12953575599) (lf 12953575599)) (node (lf 17248821471) (lf 8707908112678497615880) (lf 17248821471) (lf 17248821471)) (lf 3391789))) (node (node (node (lf 13221601413) (lf 3408241) (lf 13221601413) (lf 13221601413)) (node (lf 11068532865973856010252) (lf 123155772080156) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 14027399305) (lf 140747555692566) (lf 14027399305) (lf 14027399305)) (node (lf 1925227) (lf 1153055654555844622) (lf 1925227) (lf 1925227))) (node (node (lf 112711552966797) (lf 878307491057238046) (lf 112711552966797) (lf 112711552966797)) (node (lf 101716973625493) (lf 1080963973643681832) (lf 101716973625493) (lf 101716973625493)) (node (lf 101553901350691461298487368) (lf 140750777180230) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 16175194321) (lf 9002839860469435924516) (lf 16175194321) (lf 16175194321))) (node (node (lf 47832447000599) (lf 138546787237955) (lf 47832447000599) (lf 47832447000599)) (node (lf 12886417588) (lf 963870381587415094) (lf 12886417588) (lf 12886417588)) (node (lf 761883) (lf 8559964864919107715080) (lf 761883) (lf 761883)) (node (lf 9445872513899808129212) (lf 8707908145663846449220) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 794655) (lf 105558351282200) (lf 794655) (lf 794655)) (node (lf 565315) (lf 1130533257969762312) (lf 565315) (lf 565315)) (node (lf 1990891) (lf 8707538819708075819020) (lf 1990891) (lf 1990891)) (lf 3473729))) (node (node (node (lf 9597689991) (lf 3539325) (lf 9597689991) (lf 9597689991)) (node (lf 61026049777679) (lf 9297933719155262193694) (lf 61026049777679) (lf 61026049777679)) (node (lf 100344237589254090412032012) (lf 1130533259848810532) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 68726792233005) (lf 9002947938064399990804) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 96217938911367) (lf 116553870016547) (lf 96217938911367) (lf 96217938911367)) (node (lf 65424633159703) (lf 13690830888) (lf 65424633159703) (lf 65424633159703)) (node (lf 64327135158341) (lf 140753058881640) (lf 64327135158341) (lf 64327135158341)) (node (lf 16577880275) (lf 7674674288259443916838) (lf 16577880275) (lf 16577880275))) (node (node (lf 118209782145159) (lf 16912769148) (lf 118209782145159) (lf 118209782145159)) (node (lf 1466539) (lf 112163608428616) (lf 1466539) (lf 1466539)) (node (lf 1663131) (lf 7674593206973476683784) (lf 1663131) (lf 1663131)) (node (lf 3350935) (lf 1153051260267364422) (lf 3350935) (lf 3350935))) (node (node (lf 88255274414891845003001860) (lf 1080987063388209176) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 112713432342661) (lf 1130512367516958732) (lf 112713432342661) (lf 112713432342661)) (node (lf 6778560549) (lf 8707908114877520871436) (lf 6778560549) (lf 6778560549)) (lf 3457353)))) (node (node (node (node (lf 1335429) (lf 3490135) (lf 1335429) (lf 1335429)) (node (lf 1035923583015338118) (lf 10469310492) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 44535120453701) (lf 1130531059349127182) (lf 44535120453701) (lf 44535120453701)) (node (lf 7986798663) (lf 7674584203072756809742) (lf 7986798663) (lf 7986798663))) (node (node (lf 109960357789828) (lf 138549404860440) (lf 109960357789828) (lf 109960357789828)) (node (lf 16107552940) (lf 8265060166213724373022) (lf 16107552940) (lf 16107552940)) (node (lf 8707854107422429315212) (lf 1130531062167699512) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 62129856700463) (lf 8560181045397803286550) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 10134659219) (lf 13087719478) (lf 10134659219) (lf 10134659219)) (node (lf 9076653869361651925158) (lf 7896026214343152943150) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9003002017000365523092) (lf 6051162634893771505672) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 135805928259766) (lf 7674737348549831868472) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 1302683) (lf 1080950779503951896) (lf 1302683) (lf 1302683)) (node (lf 12685058205) (lf 123159664394326) (lf 12685058205) (lf 12685058205)) (node (lf 1826911) (lf 7674737322161552801800) (lf 1826911) (lf 1826911)) (node (lf 3195173) (lf 1153056760509939822) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1409392645) (lf 3342691) (lf 1409392645) (lf 1409392645)) (node (lf 11745468587) (lf 900805692616146972) (lf 11745468587) (lf 11745468587)) (node (lf 14027399367) (lf 1130538756333289492) (lf 14027399367) (lf 14027399367)) (node (lf 7584161865) (lf 9076626824669780443150) (lf 7584161865) (lf 7584161865))) (node (node (lf 5167489035) (lf 954870333855924252) (lf 5167489035) (lf 5167489035)) (node (lf 93089501971846011145191444) (lf 819750793317302312) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 5436465229) (lf 1130538759554515012) (lf 5436465229) (lf 5436465229)) (node (lf 62129722695761) (lf 1153056754604359702) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 99516339626117) (lf 13423370312) (lf 99516339626117) (lf 99516339626117)) (node (lf 4362543157) (lf 8265096207105371308084) (lf 4362543157) (lf 4362543157)) (node (lf 9076798001593970114710) (lf 9002650693891923230728) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2072701) (lf 1153055657374416952) (lf 2072701) (lf 2072701))) (node (node (lf 855771350710796430) (lf 95662746484760) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 12819226783) (lf 1130494775062216712) (lf 12819226783) (lf 12819226783)) (node (lf 1153045214564942032) (lf 1153049057083326472) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3408175))) (node (node (node (lf 7231862348606289805445) (lf 3506545) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 95119232770189) (lf 783713199668396062) (lf 95119232770189) (lf 95119232770189)) (node (lf 5302231115) (lf 828752501791981604) (lf 5302231115) (lf 5302231115)) (node (lf 15906726091) (lf 9076473705580984451092) (lf 15906726091) (lf 15906726091))) (node (node (lf 918828892453707914) (lf 954870333990141982) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 134702322458773) (lf 1008911876090232872) (lf 134702322458773) (lf 134702322458773)) (node (lf 132506252353737) (lf 1062963871671484496) (lf 132506252353737) (lf 132506252353737)) (node (lf 141303419347153) (lf 8560181053094384680996) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 84022336846697872777953286) (lf 1135023662652096579) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 516139) (lf 123157516910646) (lf 516139) (lf 516139)) (node (lf 1827037) (lf 1153003977105915912) (lf 1827037) (lf 1827037)) (node (lf 141304224555201) (lf 9076861041537218084932) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 794653) (lf 12885426200) (lf 794653) (lf 794653)) (node (lf 1614019) (lf 1130537656016338952) (lf 1614019) (lf 1614019)) (node (lf 1990819) (lf 7674584201973245181964) (lf 1990819) (lf 1990819)) (lf 3227973))) (node (node (node (lf 10134610055) (lf 89620801110040) (lf 10134610055) (lf 10134610055)) (node (lf 11745452175) (lf 783713201815928862) (lf 11745452175) (lf 11745452175)) (node (lf 114912724082885) (lf 1130504672680280102) (lf 114912724082885) (lf 114912724082885)) (node (lf 139104127639757) (lf 1153055654958497812) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 95668115988618) (lf 864785697394393132) (lf 95668115988618) (lf 95668115988618)) (node (lf 101717107957927) (lf 14362001448) (lf 101717107957927) (lf 101717107957927)) (node (lf 51132995510293) (lf 1099008061853302892) (lf 51132995510293) (lf 51132995510293)) (node (lf 8389566579) (lf 9002839861568947552294) (lf 8389566579) (lf 8389566579))) (node (node (lf 963870385950048390) (lf 85764591550488) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 2056363) (lf 131954818023496) (lf 2056363) (lf 2056363)) (node (lf 8389402717) (lf 9002758780282980319240) (lf 8389402717) (lf 8389402717)) (node (lf 3547567) (lf 9076843033735778336848) (lf 3547567) (lf 3547567))) (node (node (lf 1026919682631049378) (lf 711654505716105244) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 7822338331541218279556) (lf 1062934733606715404) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15638241445) (lf 9076861010750892507148) (lf 15638241445) (lf 15638241445)) (lf 3490125)))) (node (node (node (node (lf 1335431) (lf 3473755) (lf 1335431) (lf 1335431)) (node (lf 22542605918217) (lf 8264925057125391384604) (lf 22542605918217) (lf 22542605918217)) (node (lf 44535120453641) (lf 1130534357884059662) (lf 44535120453641) (lf 44535120453641)) (node (lf 16577798375) (lf 9002749776382260445198) (lf 16577798375) (lf 16577798375))) (node (node (lf 13422895236) (lf 1597464) (lf 13422895236) (lf 13422895236)) (node (lf 3691421747) (lf 963857187447881758) (lf 3691421747) (lf 3691421747)) (node (lf 61028331806791) (lf 1130538758749208632) (lf 61028331806791) (lf 61028331806791)) (node (lf 132507192090799) (lf 8707800033984021921814) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 14161207443) (lf 1008911880586788928) (lf 14161207443) (lf 14161207443)) (node (lf 9076653868811560468630) (lf 918829986730311726) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 12617996332616565440534) (lf 7305541231908302716936) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 1112522164304265398) (lf 8560226100085774745656) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 1946329101) (lf 100059182333976) (lf 1946329101) (lf 1946329101)) (node (lf 16980091037) (lf 138005084799003) (lf 16980091037) (lf 16980091037)) (node (lf 6376054815) (lf 9076689871766028861448) (lf 6376054815) (lf 6376054815)) (lf 3326245))) (node (node (node (lf 4630683653) (lf 3342697) (lf 4630683653) (lf 4630683653)) (node (lf 15772016811) (lf 9298077833243826683932) (lf 15772016811) (lf 15772016811)) (node (lf 13490512009) (lf 1130504671606538262) (lf 13490512009) (lf 13490512009)) (node (lf 132506789404873) (lf 8560226076996030562318) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 5167751181) (lf 1080971123422527516) (lf 5167751181) (lf 5167751181)) (node (lf 101716973740197) (lf 900818886352863272) (lf 101716973740197) (lf 101716973740197)) (node (lf 6510223439) (lf 1044943975603830854) (lf 6510223439) (lf 6510223439)) (node (lf 132507192107241) (lf 8560036937906308562980) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 810733704834072708) (lf 954875276826345507) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 4362543145) (lf 123157382692916) (lf 4362543145) (lf 4362543145)) (node (lf 15101239497) (lf 8559955857719852957704) (lf 15101239497) (lf 15101239497)) (node (lf 14020088513050138345532) (lf 8707755023276515573828) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 8191210140077751713934) (lf 864790088797028376) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 141300197744825) (lf 1130511267736879112) (lf 141300197744825) (lf 141300197744825)) (node (lf 1925349) (lf 9076870015751124008968) (lf 1925349) (lf 1925349)) (lf 3391797))) (node (node (node (lf 2617319431) (lf 3506553) (lf 2617319431) (lf 2617319431)) (node (lf 15906218149) (lf 86866653413406) (lf 15906218149) (lf 15906218149)) (node (lf 1053954476615417994) (lf 1130512369127571492) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 15772246187) (lf 7674674278363839266836) (lf 15772246187) (lf 15772246187))) (node (node (lf 2080497675) (lf 1135014319085289502) (lf 2080497675) (lf 2080497675)) (node (lf 9002839869819446395028) (lf 954873077803057192) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1080987069898653896) (lf 1130538760359821392) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 17248952553) (lf 9002947946860493013028) (lf 17248952553) (lf 17248952553))) (node (node (lf 84023517546408279848181766) (lf 14362894422) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 1548467) (lf 12885540928) (lf 1548467) (lf 1548467)) (node (lf 1810587) (lf 7674584199774221926408) (lf 1810587) (lf 1810587)) (node (lf 141304157438144) (lf 9002947965552190685254) (lf 141304157438144) (lf 141304157438144))) (node (node (lf 303139) (lf 112155421147160) (lf 303139) (lf 303139)) (node (lf 1613893) (lf 140754333794312) (lf 1613893) (lf 1613893)) (node (lf 7315726437) (lf 8707691942095406694412) (lf 7315726437) (lf 7315726437)) (lf 3162439))) (node (node (node (lf 13355901063) (lf 98966985670680) (lf 13355901063) (lf 13355901063)) (node (lf 16040452263) (lf 7822230222052832739358) (lf 16040452263) (lf 16040452263)) (node (lf 130305886871693) (lf 1044926383417786406) (lf 130305886871693) (lf 130305886871693)) (node (lf 139104396091565) (lf 7674593214670058078230) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 122893) (lf 1080958476085649452) (lf 122893) (lf 122893)) (node (lf 105015777091735) (lf 7822230229749414133804) (lf 105015777091735) (lf 105015777091735)) (node (lf 12544200348022960848916) (lf 1108015258960576620) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 7852433461) (lf 8560226090190170095654) (lf 7852433461) (lf 7852433461))) (node (node (lf 13745439023113) (lf 864776894657298456) (lf 13745439023113) (lf 13745439023113)) (node (lf 4362575917) (lf 9298113888429124780108) (lf 4362575917) (lf 4362575917)) (node (lf 8389369933) (lf 7674674271766769500168) (lf 8389369933) (lf 8389369933)) (node (lf 3293449) (lf 1153051260938453072) (lf 3293449) (lf 3293449))) (node (node (lf 1368103) (lf 8264852999531353325596) (lf 1368103) (lf 1368103)) (node (lf 1630279) (lf 140754333827084) (lf 1630279) (lf 1630279)) (node (lf 16443547845) (lf 6051207674188580175886) (lf 16443547845) (lf 16443547845)) (lf 3490127))))) (node (node (node (node (node (lf 286725) (lf 3375445) (lf 286725) (lf 286725)) (node (lf 88859811120682653817520134) (lf 864776894657396764) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 127007083520135) (lf 1130504671069667342) (lf 127007083520135) (lf 127007083520135)) (node (lf 7449944167) (lf 8781325797102559870990) (lf 7449944167) (lf 7449944167))) (node (node (lf 40134925950981) (lf 112155286855704) (lf 40134925950981) (lf 40134925950981)) (node (lf 131403384938639) (lf 8264961087021922041886) (lf 131403384938639) (lf 131403384938639)) (node (lf 121509793800333) (lf 1130537658029604902) (lf 121509793800333) (lf 121509793800333)) (node (lf 9298240007368016167116) (lf 9076626829067826954262) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 106505) (lf 11678277678) (lf 106505) (lf 106505)) (node (lf 100617327796375) (lf 7822338316140471222316) (lf 100617327796375) (lf 100617327796375)) (node (lf 14295916693) (lf 1108016358472204398) (lf 14295916693) (lf 14295916693)) (node (lf 1103514964915290292) (lf 9076861025044543668262) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 1677893641) (lf 1134992876326060056) (lf 1677893641) (lf 1677893641)) (node (lf 8389107757) (lf 15033172046) (lf 8389107757) (lf 8389107757)) (node (lf 16980386013) (lf 9076626821371245559816) (lf 16980386013) (lf 16980386013)) (node (lf 3195157) (lf 1153051262549065832) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1597587) (lf 3408225) (lf 1597587) (lf 1597587)) (node (lf 31338833158153) (lf 9297969746852769595420) (lf 31338833158153) (lf 31338833158153)) (node (lf 57729796874249) (lf 1130494775867523092) (lf 57729796874249) (lf 57729796874249)) (node (lf 16040911015) (lf 1153012773601722382) (lf 16040911015) (lf 16040911015))) (node (node (lf 11476770955) (lf 900805692213452828) (lf 11476770955) (lf 11476770955)) (node (lf 16308920467) (lf 117658348077086) (lf 16308920467) (lf 16308920467)) (node (lf 61028197523471) (lf 1130517868833275972) (lf 61028197523471) (lf 61028197523471)) (node (lf 131957436268718) (lf 1153049058022850582) (lf 131957436268718) (lf 131957436268718))) (node (node (lf 46731190542357) (lf 918844280247222307) (lf 46731190542357) (lf 46731190542357)) (node (lf 3825655861) (lf 123156980039726) (lf 3825655861) (lf 3825655861)) (node (lf 16577716439) (lf 9076428662987640897544) (lf 16577716439) (lf 16577716439)) (node (lf 206716105818216) (lf 8707908139066776682552) (lf 206716105818216) (lf 206716105818216))) (node (node (lf 990895282651873420) (lf 123151745089560) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 4228309023) (lf 698139315229851656) (lf 4228309023) (lf 4228309023)) (node (lf 1843297) (lf 9002947931467330224136) (lf 1843297) (lf 1843297)) (lf 3326247))) (node (node (node (lf 13221568645) (lf 3285391) (lf 13221568645) (lf 13221568645)) (node (lf 11068532865973856059428) (lf 9298113862040845713436) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 13490495625) (lf 1130538756467507222) (lf 13490495625) (lf 13490495625)) (node (lf 128108541542600) (lf 1153051256509267982) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 95118293049477) (lf 13087506460) (lf 95118293049477) (lf 95118293049477)) (node (lf 103916265447589) (lf 900819985864507432) (lf 103916265447589) (lf 103916265447589)) (node (lf 7583965261) (lf 1098987171132375110) (lf 7583965261) (lf 7583965261)) (node (lf 16175194345) (lf 8560118002699601379364) (lf 16175194345) (lf 16175194345))) (node (node (lf 1237015) (lf 13691805772) (lf 1237015) (lf 1237015)) (node (lf 105565532897460) (lf 7822284278442500816950) (lf 105565532897460) (lf 105565532897460)) (node (lf 778333) (lf 6789077433839769534472) (lf 778333) (lf 778333)) (node (lf 9445872513900345131228) (lf 8707800059272789360708) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 4362330137) (lf 12214255640) (lf 4362330137) (lf 4362330137)) (node (lf 17248559289) (lf 1044920334828765192) (lf 17248559289) (lf 17248559289)) (node (lf 1990887) (lf 8707502790911056789516) (lf 1990887) (lf 1990887)) (lf 3350935))) (node (node (node (lf 2617434119) (lf 3441021) (lf 2617434119) (lf 2617434119)) (node (lf 130303739076749) (lf 7527046288075924013086) (lf 130303739076749) (lf 130303739076749)) (node (lf 59928820162573) (lf 1044925283906158628) (lf 59928820162573) (lf 59928820162573)) (node (lf 68727060930637) (lf 8707754996888236507156) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 43433863536651) (lf 109964249595944) (lf 43433863536651) (lf 43433863536651)) (node (lf 65424767508519) (lf 954875276826345512) (lf 65424767508519) (lf 65424767508519)) (node (lf 16309182611) (lf 1099005862830047336) (lf 16309182611) (lf 16309182611)) (node (lf 7986913395) (lf 1153049058962374692) (lf 7986913395) (lf 7986913395))) (node (node (lf 100615985488007) (lf 16107462768) (lf 100615985488007) (lf 100615985488007)) (node (lf 1564843) (lf 918844280381472840) (lf 1564843) (lf 1564843)) (node (lf 2056403) (lf 1153011673687425032) (lf 2056403) (lf 2056403)) (node (lf 3195139) (lf 9076843028238220197958) (lf 3195139) (lf 3195139))) (node (node (lf 1466531) (lf 639000) (lf 1466531) (lf 1466531)) (node (lf 97926681115941660810297348) (lf 828747552983023628) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7315693605) (lf 9002947933666353479692) (lf 7315693605) (lf 7315693605)) (lf 3342663)))) (node (node (node (node (lf 1106053) (lf 3408215) (lf 1106053) (lf 1106053)) (node (lf 127005875298439) (lf 1008892084880736284) (lf 127005875298439) (lf 127005875298439)) (node (lf 8486466154191170060422) (lf 936833944174329870) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7986864231) (lf 6789140487533087719438) (lf 7986864231) (lf 7986864231))) (node (node (lf 40134926082057) (lf 117660831105048) (lf 40134926082057) (lf 40134926082057)) (node (lf 16174817455) (lf 8855301933377975222302) (lf 16174817455) (lf 16174817455)) (node (lf 8117504253868195217548) (lf 1130512370469748792) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 9298226494919463764140) (lf 9076680872263355498518) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 1225023080049508360) (lf 12080144436) (lf 1225023080049508360) (lf 1225023080049508360)) (node (lf 135802505322663) (lf 8855446056262632734764) (lf 135802505322663) (lf 135802505322663)) (node (lf 14295802005) (lf 140753864188020) (lf 14295802005) (lf 14295802005)) (node (lf 7986896951) (lf 7674728341350577111096) (lf 7986896951) (lf 7986896951))) (node (node (lf 237595) (lf 864777994168942616) (lf 237595) (lf 237595)) (node (lf 12953559197) (lf 9298239993616737894484) (lf 12953559197) (lf 12953559197)) (node (lf 16980353229) (lf 8560172030501967134728) (lf 16980353229) (lf 16980353229)) (node (lf 3440927) (lf 9076897092324469669996) (lf 3440927) (lf 3440927)))) (node (node (node (lf 1409359877) (lf 3162467) (lf 1409359877) (lf 1409359877)) (node (lf 10920940896786378440712) (lf 7822284264148849655836) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 13490512069) (lf 1130517865612050452) (lf 13490512069) (lf 13490512069)) (node (lf 9076870068535266164902) (lf 8560117990604973473806) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 13624500363) (lf 85767142006812) (lf 13624500363) (lf 13624500363)) (node (lf 64325255864357) (lf 138549069316126) (lf 64325255864357) (lf 64325255864357)) (node (lf 44535523156041) (lf 1130533261996294212) (lf 44535523156041) (lf 44535523156041)) (node (lf 62129856946281) (lf 1153052356557783062) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 83418980840614172431630340) (lf 1135017065582231619) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 3825655849) (lf 9298023803242437673012) (lf 3825655849) (lf 3825655849)) (node (lf 16577650839) (lf 7674485120582419595272) (lf 16577650839) (lf 16577650839)) (node (lf 2072827) (lf 9076861034940148318264) (lf 2072827) (lf 2072827))) (node (node (lf 86441664369572064459407374) (lf 864785690750451736) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 12953575583) (lf 738675560167014408) (lf 12953575583) (lf 12953575583)) (node (lf 15101305041) (lf 8781695088973470040072) (lf 15101305041) (lf 15101305041)) (lf 3440941))) (node (node (node (lf 11074183301) (lf 3441009) (lf 11074183301) (lf 11074183301)) (node (lf 11611234469) (lf 9298239962830412316700) (lf 11611234469) (lf 11611234469)) (node (lf 128107132035209) (lf 140754333909014) (lf 128107132035209) (lf 128107132035209)) (node (lf 7449976939) (lf 1153056754067488782) (lf 7449976939) (lf 7449976939))) (node (node (lf 774704907278172292) (lf 918841536971112478) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 134702591025317) (lf 12214255656) (lf 134702591025317) (lf 134702591025317)) (node (lf 123709085556937) (lf 140754334302278) (lf 123709085556937) (lf 123709085556937)) (node (lf 141303419347177) (lf 1153022670682914852) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 47830836371475) (lf 1335374) (lf 47830836371475) (lf 47830836371475)) (node (lf 499755) (lf 8265096208204882935862) (lf 499755) (lf 499755)) (node (lf 778267) (lf 8707538817509052563464) (lf 778267) (lf 778267)) (node (lf 9335178535360133824700) (lf 9003056050843736145988) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 237593) (lf 1008911876090232856) (lf 237593) (lf 237593)) (node (lf 581699) (lf 1071941932593037320) (lf 581699) (lf 581699)) (node (lf 1925315) (lf 9076473701182937939980) (lf 1925315) (lf 1925315)) (lf 3522881))) (node (node (node (lf 10134560903) (lf 3383707) (lf 10134560903) (lf 10134560903)) (node (lf 11142112669538808283150) (lf 94568603549726) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 100344827885064449117683724) (lf 1130537657895387172) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 110016824881924623630630988) (lf 8707908119275567382548) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 783713206178758790) (lf 116561319460904) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 93696104730989123407855638) (lf 639016) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 46734814781461) (lf 140754334580840) (lf 46734814781461) (lf 46734814781461)) (node (lf 16577880243) (lf 8560118003799113007142) (lf 16577880243) (lf 16577880243))) (node (node (lf 819742003734659206) (lf 16912449603) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1466523) (lf 954873077803106376) (lf 1466523) (lf 1466523)) (node (lf 9224371956932425629850) (lf 8560036922513145774088) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3416479) (lf 1153056757825585222) (lf 3416479) (lf 3416479))) (node (node (lf 88255274414894044026257412) (lf 15033171992) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 117111747289221) (lf 936833944040112140) (lf 117111747289221) (lf 117111747289221)) (node (lf 15906709733) (lf 9003056020057410568204) (lf 15906709733) (lf 15906709733)) (lf 3391821)))) (node (node (node (node (lf 1597573) (lf 3359067) (lf 1597573) (lf 1597573)) (node (lf 1035927981061849222) (lf 7527046286976412385308) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 57729259987013) (lf 1062934733740933134) (lf 57729259987013) (lf 57729259987013)) (node (lf 7986798631) (lf 8560027918612425900046) (lf 7986798631) (lf 7986798631))) (node (node (lf 109960357789828) (lf 138546787147800) (lf 109960357789828) (lf 109960357789828)) (node (lf 131954281660588) (lf 8855355976573503766558) (lf 131954281660588) (lf 131954281660588)) (node (lf 8707854109071898083468) (lf 1130533261190987832) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 61030076637231) (lf 9076689879462610255894) (lf 61030076637231) (lf 61030076637231))) (node (node (lf 12013707411) (lf 918839888039215168) (lf 12013707411) (lf 12013707411)) (node (lf 9076653869361651925142) (lf 8855256906177794457646) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1761367) (lf 6124949611188743929864) (lf 1761367) (lf 1761367)) (node (lf 135805928128694) (lf 8560181064089500958776) (lf 135805928128694) (lf 135805928128694))) (node (node (lf 1269907) (lf 1134993975837704216) (lf 1269907) (lf 1269907)) (node (lf 16980091061) (lf 131956428636256) (lf 16980091061) (lf 16980091061)) (node (lf 6510338135) (lf 8560181037701221892104) (lf 6510338135) (lf 6510338135)) (node (lf 3227941) (lf 1153056760912593012) (lf 3227941) (lf 3227941)))) (node (node (node (lf 2483134469) (lf 3178857) (lf 2483134469) (lf 2483134469)) (node (lf 11611234443) (lf 109961632350236) (lf 11611234443) (lf 11611234443)) (node (lf 128107132035271) (lf 140747891441684) (lf 128107132035271) (lf 128107132035271)) (node (lf 7584161833) (lf 1153022669206519822) (lf 7584161833) (lf 7584161833))) (node (node (lf 42333143932939) (lf 1008913529384468508) (lf 42333143932939) (lf 42333143932939)) (node (lf 93091568025198314593337380) (lf 95662746484776) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 62127843434569) (lf 140750642962500) (lf 62127843434569) (lf 62127843434569)) (node (lf 1657386792662171728) (lf 6789149506826970382372) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 117108525670533) (lf 112155421147171) (lf 117108525670533) (lf 117108525670533)) (node (lf 31339638497305) (lf 9298113875234985246772) (lf 31339638497305) (lf 31339638497305)) (node (lf 15101255893) (lf 9076437670186895654920) (lf 15101255893) (lf 15101255893)) (node (lf 14020088513050675347548) (lf 1153056756886061112) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 999886538786652302) (lf 1135002771930857496) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 1581121) (lf 828747552714588168) (lf 1581121) (lf 1581121)) (node (lf 843877) (lf 9003074032256896827400) (lf 843877) (lf 843877)) (lf 3440943))) (node (node (node (lf 1105927) (lf 3252619) (lf 1105927) (lf 1105927)) (node (lf 130303739125901) (lf 810734797835272222) (lf 130303739125901) (lf 130303739125901)) (node (lf 5302214667) (lf 1130504672546062372) (lf 5302214667) (lf 5302214667)) (node (lf 15906726059) (lf 1153003977911222292) (lf 15906726059) (lf 15906726059))) (node (node (lf 7527046286980775231620) (lf 1008913529518686238) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 6936804533563976614036) (lf 12885426216) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 131955422757064) (lf 1130533262801600592) (lf 131955422757064) (lf 131955422757064)) (node (lf 17248952557) (lf 8560226089090658467876) (lf 17248952557) (lf 17248952557))) (node (node (lf 84023517438318590189256710) (lf 14227767363) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 417835) (lf 131953610063926) (lf 417835) (lf 417835)) (node (lf 1810643) (lf 6125057697579801018376) (lf 1810643) (lf 1810643)) (node (lf 141303419248833) (lf 1153051260133146692) (lf 141303419248833) (lf 141303419248833))) (node (node (lf 532505) (lf 963880277192015896) (lf 532505) (lf 532505)) (node (lf 1630403) (lf 1107970729612066824) (lf 1630403) (lf 1630403)) (node (lf 1597603) (lf 1153012773467504652) (lf 1597603) (lf 1597603)) (lf 3260741))) (node (node (node (lf 11208351879) (lf 86865915133976) (lf 11208351879) (lf 11208351879)) (node (lf 16040452267) (lf 8264925058224903012382) (lf 16040452267) (lf 16040452267)) (node (lf 130306155323595) (lf 1130511269750145062) (lf 130306155323595) (lf 130306155323595)) (node (lf 130307900154029) (lf 7674584207470803320854) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 95668115988614) (lf 900814488306475052) (lf 95668115988614) (lf 95668115988614)) (node (lf 101717107957911) (lf 15033172008) (lf 101717107957911) (lf 101717107957911)) (node (lf 64327672045589) (lf 1130537662727225452) (lf 64327672045589) (lf 64327672045589)) (node (lf 7852679253) (lf 1153022670817132582) (lf 7852679253) (lf 7852679253))) (node (node (lf 963870386419851398) (lf 774704900767711256) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 2056347) (lf 1008918473160114252) (lf 2056347) (lf 2056347)) (node (lf 6241820749) (lf 1153012773199069192) (lf 6241820749) (lf 6241820749)) (node (lf 3383707) (lf 1153049061915164752) (lf 3383707) (lf 3383707))) (node (node (lf 1026915284114751620) (lf 6346391615862070296604) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 8412634141899923931268) (lf 1130533258238197772) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16443613413) (lf 1153051256375050252) (lf 16443613413) (lf 16443613413)) (lf 3359055)))) (node (node (node (node (lf 1597575) (lf 3490139) (lf 1597575) (lf 1597575)) (node (lf 57727112241189) (lf 7527082315773431414812) (lf 57727112241189) (lf 57727112241189)) (node (lf 57729259986953) (lf 1130537656418992142) (lf 57729259986953) (lf 57729259986953)) (node (lf 15638257863) (lf 9076536752677232869390) (lf 15638257863) (lf 15638257863))) (node (node (lf 1138699) (lf 878288799225069596) (lf 1138699) (lf 1138699)) (node (lf 12282405043) (lf 1134993975838097438) (lf 12282405043) (lf 12282405043)) (node (lf 44535523106831) (lf 140754334187576) (lf 44535523106831) (lf 44535523106831)) (node (lf 132507192058031) (lf 9076734915458884042774) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 7748434236364146507923) (lf 1008913531800387648) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1515577) (lf 963865983540903982) (lf 1515577) (lf 1515577)) (node (lf 12618104422856248672278) (lf 7674476113383164837896) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 7986913385) (lf 8781587028970692018232) (lf 7986913385) (lf 7986913385))) (node (node (lf 103914386137229) (lf 105557411561496) (lf 103914386137229) (lf 103914386137229)) (node (lf 9298023808193998979228) (lf 698134917183275016) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 6375989279) (lf 1153030365385375752) (lf 6375989279) (lf 6375989279)) (lf 3162407))) (node (node (node (lf 4630814725) (lf 3178861) (lf 4630814725) (lf 4630814725)) (node (lf 8633859947400709554314) (lf 112160655638556) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 14027399365) (lf 1130517865746268182) (lf 14027399365) (lf 14027399365)) (node (lf 132506789388489) (lf 8781587005880947834894) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 42334217805837) (lf 1134992876326379548) (lf 42334217805837) (lf 42334217805837)) (node (lf 101716973740181) (lf 954862082686615592) (lf 101716973740181) (lf 101716973740181)) (node (lf 7583965263) (lf 1130531063107223622) (lf 7583965263) (lf 7583965263)) (node (lf 141303419363565) (lf 8707610890496253411364) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 954848892909928580) (lf 954875276826345539) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 4362543129) (lf 9298239976024551850036) (lf 4362543129) (lf 4362543129)) (node (lf 15034138836) (lf 8707529810309797806088) (lf 15034138836) (lf 15034138836)) (node (lf 114852565098911132447113276) (lf 9002902928456405270596) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 2080612377) (lf 900818886352863256) (lf 2080612377) (lf 2080612377)) (node (lf 17248559295) (lf 891797947497889800) (lf 17248559295) (lf 17248559295)) (node (lf 1990885) (lf 1153055654153191432) (lf 1990885) (lf 1990885)) (lf 3424565))) (node (node (node (lf 4764803079) (lf 3187075) (lf 4764803079) (lf 4764803079)) (node (lf 12684992653) (lf 1008893184392364062) (lf 12684992653) (lf 12684992653)) (node (lf 1679437) (lf 936838887815544859) (lf 1679437) (lf 1679437)) (node (lf 9224444023324234301610) (lf 9002839851673342902292) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 3154370575) (lf 10940039198) (lf 3154370575) (lf 3154370575)) (node (lf 9002857884217955877012) (lf 1080973869248479272) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1728595) (lf 140754334384208) (lf 1728595) (lf 1728595)) (node (lf 16175145169) (lf 9076734923155465437220) (lf 16175145169) (lf 16175145169))) (node (node (lf 84023517546408279781031942) (lf 15033720928) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1548459) (lf 9298113881832055013440) (lf 1548459) (lf 1548459)) (node (lf 1827019) (lf 8560027915313891016712) (lf 1827019) (lf 1827019)) (node (lf 141303352131776) (lf 9076734941847163109446) (lf 141303352131776) (lf 141303352131776))) (node (node (lf 319523) (lf 1080976068271767576) (lf 319523) (lf 319523)) (node (lf 46734412161093) (lf 698136016963354636) (lf 46734412161093) (lf 46734412161093)) (node (lf 7852597349) (lf 9076626823570268815372) (lf 7852597349) (lf 7852597349)) (lf 3211591))) (node (node (node (lf 13356032135) (lf 105564055535640) (lf 13356032135) (lf 13356032135)) (node (lf 12819226767) (lf 8264952079822667284510) (lf 12819226767) (lf 12819226767)) (node (lf 130306155323589) (lf 1130531060959739942) (lf 130306155323589) (lf 130306155323589)) (node (lf 132507057627309) (lf 9076545764274534137878) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 5435940877) (lf 1080971124496269356) (lf 5435940877) (lf 5435940877)) (node (lf 135802505339063) (lf 8855247897879028072492) (lf 135802505339063) (lf 135802505339063)) (node (lf 12544308438262509879316) (lf 1130538762238869612) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 68727329169461) (lf 8707800042780114944038) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 31337759301653) (lf 900805692213133336) (lf 31337759301653) (lf 31337759301653)) (node (lf 4362575901) (lf 8855446073854818779212) (lf 4362575901) (lf 4362575901)) (node (lf 6241755165) (lf 8560117987306438590472) (lf 6241755165) (lf 6241755165)) (node (lf 3326217) (lf 1153052360450097232) (lf 3326217) (lf 3326217))) (node (node (lf 30239724216359) (lf 8855148809891132719132) (lf 30239724216359) (lf 30239724216359)) (node (lf 47834058006599) (lf 738675560569667598) (lf 47834058006599) (lf 47834058006599)) (node (lf 16443547813) (lf 6124994650483552600078) (lf 16443547813) (lf 16443547813)) (lf 3539279))))) (node (node (node (node (node (lf 155655) (lf 3391829) (lf 155655) (lf 155655)) (node (lf 88859811120685952352403462) (lf 918820090991149084) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1035945575462789314) (lf 882783600545136654) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 7986815079) (lf 9076473702282449567758) (lf 7986815079) (lf 7986815079))) (node (node (lf 2751668233) (lf 5235040280) (lf 2751668233) (lf 2751668233)) (node (lf 8781505959233624260750) (lf 8855256897381701435422) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 130305886822541) (lf 1130538757541249062) (lf 130305886822541) (lf 130305886822541)) (node (lf 9298240007368016167084) (lf 1153022669743390742) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 5435924489) (lf 13087653934) (lf 5435924489) (lf 5435924489)) (node (lf 135801968418983) (lf 8265060173910305767468) (lf 135801968418983) (lf 135801968418983)) (node (lf 117112149942421) (lf 1130538762373087342) (lf 117112149942421) (lf 117112149942421)) (node (lf 1135041811574325428) (lf 1153051258119880742) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 3825410069) (lf 10469212184) (lf 3825410069) (lf 3825410069)) (node (lf 8389107741) (lf 16107044942) (lf 8389107741) (lf 8389107741)) (node (lf 15101304989) (lf 1153022668803866632) (lf 15101304989) (lf 15101304989)) (node (lf 3277077) (lf 1153055660595642472) (lf 3277077) (lf 3277077)))) (node (node (node (lf 7158066364012550996100) (lf 3473761) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 57728185999397) (lf 7527091322972686172188) (lf 57728185999397) (lf 57728185999397)) (node (lf 12101532530700077023300) (lf 1130504671472320532) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 16577781959) (lf 7231952417295469838350) (lf 16577781959) (lf 16577781959))) (node (node (lf 13624254603) (lf 900827138327379996) (lf 13624254603) (lf 13624254603)) (node (lf 8929043885775664726162) (lf 123155906297886) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 100948774286038799349235726) (lf 1044942876092203076) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 131957436235950) (lf 9076861016248450646038) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 46732801155093) (lf 918844280247222339) (lf 46732801155093) (lf 46732801155093)) (node (lf 35737953558553) (lf 7084369478396991160372) (lf 35737953558553) (lf 35737953558553)) (node (lf 14967038103) (lf 6051171642093026263048) (lf 14967038103) (lf 14967038103)) (node (lf 206715971502136) (lf 8781695115361749106744) (lf 206715971502136) (lf 206715971502136))) (node (node (lf 8117414155484147122316) (lf 138546786926616) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 4228243487) (lf 1130484879457419272) (lf 4228243487) (lf 4228243487)) (node (lf 1585320401457348688) (lf 9076734907762302648328) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3424553))) (node (node (node (lf 10000375941) (lf 3342703) (lf 10000375941) (lf 10000375941)) (node (lf 11068532857727317475340) (lf 116558702215196) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 128106595131529) (lf 140747554906134) (lf 128106595131529) (lf 128106595131529)) (node (lf 131957033582792) (lf 9076870019049658892302) (lf 131957033582792) (lf 131957033582792))) (node (node (lf 112710479093893) (lf 774708756708950046) (lf 112710479093893) (lf 112710479093893)) (node (lf 103916265447573) (lf 918834384642424872) (lf 103916265447573) (lf 103916265447573)) (node (lf 7583965257) (lf 1130537660177088582) (lf 7583965257) (lf 7583965257)) (node (lf 141303419363537) (lf 8707691955289546227748) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 30238650343447) (lf 117653516173347) (lf 30238650343447) (lf 30238650343447)) (node (lf 12416630964) (lf 105565330604086) (lf 12416630964) (lf 12416630964)) (node (lf 761939) (lf 7305586267904576503816) (lf 761939) (lf 761939)) (node (lf 9445872513900345131196) (lf 9076734940747651481668) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 6509813785) (lf 900825483422728216) (lf 6509813785) (lf 6509813785)) (node (lf 1153027620231151800) (lf 1130531058946473992) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1892547) (lf 6789077436038792790028) (lf 1892547) (lf 1892547)) (lf 3375425))) (node (node (node (lf 4764917767) (lf 3473789) (lf 4764917767) (lf 4764917767)) (node (lf 8707709974640019669132) (lf 8264916051025648255006) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 59928551661581) (lf 1130531060825522212) (lf 59928551661581) (lf 59928551661581)) (node (lf 68727060930605) (lf 8560226080294565445652) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 43433863667727) (lf 112163272884264) (lf 43433863667727) (lf 43433863667727)) (node (lf 65424767508503) (lf 1080976068271767592) (lf 65424767508503) (lf 65424767508503)) (node (lf 8929188018558074372242) (lf 1130537662458789992) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16577896691) (lf 9076861023945032040484) (lf 16577896691) (lf 16577896691))) (node (node (lf 118208171532423) (lf 16107044931) (lf 118208171532423) (lf 118208171532423)) (node (lf 1564827) (lf 8855355999663247949896) (lf 1564827) (lf 1564827)) (node (lf 1728667) (lf 6789149491433807593480) (lf 1728667) (lf 1728667)) (node (lf 3219847) (lf 1153049061244076102) (lf 3219847) (lf 3219847))) (node (node (lf 29140078370853) (lf 14227767320) (lf 29140078370853) (lf 29140078370853)) (node (lf 97926681115943859833552900) (lf 1130504670935449612) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7852564549) (lf 9076734909961325903884) (lf 7852564549) (lf 7852564549)) (lf 3408201)))) (node (node (node (node (lf 1138821) (lf 3424599) (lf 1138821) (lf 1138821)) (node (lf 819750800901554310) (lf 1080949679992406044) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1035945575395639430) (lf 1130517865209397262) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7449927751) (lf 7231862345302922264590) (lf 7449927751) (lf 7449927751))) (node (node (lf 79791760605869319544422404) (lf 123158389325848) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 16174817453) (lf 105563719991326) (lf 16174817453) (lf 16174817453)) (node (lf 8707800064226900869260) (lf 1130517868027969592) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 9298240007367613317292) (lf 1153029266813255702) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 1204243) (lf 13087703092) (lf 1204243) (lf 1204243)) (node (lf 135801968320663) (lf 123156845821996) (lf 135801968320663) (lf 135801968320663)) (node (lf 16443416725) (lf 140754334679156) (lf 16443416725) (lf 16443416725)) (node (lf 7986667575) (lf 8560172056890246201400) (lf 7986667575) (lf 7986667575))) (node (node (lf 253979) (lf 86866653331480) (lf 253979) (lf 253979)) (node (lf 16980123837) (lf 131955623329876) (lf 16980123837) (lf 16980123837)) (node (lf 14832738461) (lf 8707745983091911983112) (lf 14832738461) (lf 14832738461)) (node (lf 3490079) (lf 1153055660864077932) (lf 3490079) (lf 3490079)))) (node (node (node (lf 2483101701) (lf 3195235) (lf 2483101701) (lf 2483101701)) (node (lf 3154485291) (lf 8265006121918684200988) (lf 3154485291) (lf 3154485291)) (node (lf 128106595147973) (lf 1130531059751780372) (lf 128106595147973) (lf 128106595147973)) (node (lf 1908841) (lf 8781478919489890746382) (lf 1908841) (lf 1908841))) (node (node (lf 7453250302387237781643) (lf 107212853329948) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 64325255864341) (lf 900814488306286632) (lf 64325255864341) (lf 64325255864341)) (node (lf 53331750412365) (lf 1130534361507938372) (lf 53331750412365) (lf 53331750412365)) (node (lf 62129856946257) (lf 9076897045045469675542) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 99516339626131) (lf 1135017070347386952) (lf 99516339626131) (lf 99516339626131)) (node (lf 3825655833) (lf 8855355988668131672116) (lf 3825655833) (lf 3825655833)) (node (lf 118211661586583) (lf 8559928836122088685576) (lf 118211661586583) (lf 118211661586583)) (node (lf 2056435) (lf 1153051259327840312) (lf 2056435) (lf 2056435))) (node (node (lf 105014031999119) (lf 1080958476085461016) (lf 105014031999119) (lf 105014031999119)) (node (lf 12819292335) (lf 1130493675550572552) (lf 12819292335) (lf 12819292335)) (node (lf 17248821469) (lf 9003056017858387312648) (lf 17248821469) (lf 17248821469)) (lf 3457325))) (node (node (node (lf 13221666949) (lf 3457393) (lf 13221666949) (lf 13221666949)) (node (lf 11611234445) (lf 131951865233436) (lf 11611234445) (lf 11611234445)) (node (lf 15638012041) (lf 747687708499165220) (lf 15638012041) (lf 15638012041)) (node (lf 7449960491) (lf 8707538824106122330132) (lf 7449960491) (lf 7449960491))) (node (node (lf 918820095354028164) (lf 107212987547678) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 134702591025301) (lf 918839882200645672) (lf 134702591025301) (lf 134702591025301)) (node (lf 132505178579145) (lf 1044949473161969744) (lf 132505178579145) (lf 132505178579145)) (node (lf 132507057856721) (lf 7674728330355460833316) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 47832446984211) (lf 639043) (lf 47832446984211) (lf 47832446984211)) (node (lf 499739) (lf 116560447045686) (lf 499739) (lf 499739)) (node (lf 614427) (lf 9002686722688942260232) (lf 614427) (lf 614427)) (node (lf 141304224686305) (lf 9076843027138708570180) (lf 141304224686305) (lf 141304224686305))) (node (node (lf 6509797401) (lf 1080969471201902616) (lf 6509797401) (lf 6509797401)) (node (lf 614467) (lf 1130534357481406472) (lf 614467) (lf 614467)) (node (lf 1925283) (lf 1153003977374351372) (lf 1925283) (lf 1925283)) (lf 3178821))) (node (node (node (lf 11208302727) (lf 85766403489816) (lf 11208302727) (lf 11208302727)) (node (lf 11142328850567594852366) (lf 6715398556030482104350) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 100344827939109294114947084) (lf 140754334023716) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 110016382146554406048989228) (lf 9076843000750429503508) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 86871016292486) (lf 131952334995496) (lf 86871016292486) (lf 86871016292486)) (node (lf 93696104703966975552176150) (lf 1080980466318344232) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 64327135158293) (lf 1071986464089030764) (lf 64327135158293) (lf 64327135158293)) (node (lf 9224480056519836713138) (lf 8707691956389057855526) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 963857191810515078) (lf 16913031292) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 2056371) (lf 1080973869248528456) (lf 2056371) (lf 2056371)) (node (lf 6510321749) (lf 8707610875103090622472) (lf 6510321749) (lf 6510321749)) (node (lf 3449251) (lf 8707908152260916215888) (lf 3449251) (lf 3449251))) (node (node (lf 99517413499013) (lf 16107044888) (lf 99517413499013) (lf 99517413499013)) (node (lf 125907840311429) (lf 1130517865075179532) (lf 125907840311429) (lf 125907840311429)) (node (lf 16443580645) (lf 9076842996352382992396) (lf 16443580645) (lf 16443580645)) (lf 3440973)))) (node (node (node (node (lf 1138823) (lf 3391835) (lf 1138823) (lf 1138823)) (node (lf 8486322024707295297670) (lf 8855211860285916020764) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 40136939708425) (lf 1130533258372415502) (lf 40136939708425) (lf 40136939708425)) (node (lf 6912794663) (lf 8707601871202370748430) (lf 6912794663) (lf 6912794663))) (node (node (lf 109960357789828) (lf 1335320) (lf 109960357789828) (lf 109960357789828)) (node (lf 16107700398) (lf 9298077834343338311710) (lf 16107700398) (lf 16107700398)) (node (lf 44535523139655) (lf 1130534360702631992) (lf 44535523139655) (lf 44535523139655)) (node (lf 13503521126143666995246) (lf 1153030366324899862) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 14161191059) (lf 105564055650368) (lf 14161191059) (lf 14161191059)) (node (lf 9076626847213796245654) (lf 100067235512366) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 52232641372183) (lf 6789032397843495747592) (lf 52232641372183) (lf 52232641372183)) (node (lf 1112522164304265398) (lf 9076689898154307928120) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 1269899) (lf 10603446296) (lf 1269899) (lf 1269899)) (node (lf 12684992669) (lf 138553498501216) (lf 12684992669) (lf 12684992669)) (node (lf 6510338127) (lf 8707754990291166740488) (lf 6510338127) (lf 6510338127)) (lf 3260709))) (node (node (node (lf 4630618117) (lf 3211625) (lf 4630618117) (lf 4630618117)) (node (lf 15772000427) (lf 8265060165114212745244) (lf 15772000427) (lf 15772000427)) (node (lf 114912455614601) (lf 140754333892628) (lf 114912455614601) (lf 114912455614601)) (node (lf 7047028777) (lf 8707745986390446866446) (lf 7047028777) (lf 7047028777))) (node (node (lf 3020136461) (lf 1080953531236483100) (lf 3020136461) (lf 3020136461)) (node (lf 93091568025198314593337364) (lf 819754091852234792) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 5436465225) (lf 140754334285892) (lf 5436465225) (lf 5436465225)) (node (lf 1657386792662138960) (lf 7305658340891777351716) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 117110136348821) (lf 112155421147203) (lf 117110136348821) (lf 117110136348821)) (node (lf 3825639465) (lf 116560312827956) (lf 3825639465) (lf 3825639465)) (node (lf 14430150857) (lf 7305577260705321746440) (lf 14430150857) (lf 14430150857)) (node (lf 14020088513050675347516) (lf 7674737355146901635140) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 999903581552459926) (lf 11677319192) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1441187619047702584) (lf 1130504670667014152) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 106994141370981130044981282) (lf 9076861008551869251592) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3506479))) (node (node (node (lf 1006706695) (lf 3424633) (lf 1006706695) (lf 1006706695)) (node (lf 12684992677) (lf 819741997224230942) (lf 12684992677) (lf 12684992677)) (node (lf 15772262603) (lf 882795697320525860) (lf 15772262603) (lf 15772262603)) (node (lf 16040943819) (lf 7674584206371291693076) (lf 16040943819) (lf 16040943819))) (node (node (lf 918828892453707908) (lf 1080971123556745246) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 9002857885867424759972) (lf 918844280247222312) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 131956429430988) (lf 1130534362313244752) (lf 131956429430988) (lf 131956429430988)) (node (lf 16175177937) (lf 8707800041680603316260) (lf 16175177937) (lf 16175177937))) (node (node (lf 84023517546408279848181778) (lf 14228676692) (lf 84023517546408279848181778) (lf 84023517546408279848181778)) (node (lf 94905178124558540946620442) (lf 138550679928886) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1810635) (lf 6789140484234552836104) (lf 1810635) (lf 1810635)) (node (lf 141304157569248) (lf 8560226107782356140102) (lf 141304157569248) (lf 141304157569248))) (node (node (lf 794649) (lf 1135017065582231576) (lf 794649) (lf 794649)) (node (lf 1663171) (lf 1130538755527983112) (lf 1663171) (lf 1663171)) (node (lf 8929278100447367282850) (lf 7305739392490930634764) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3293509))) (node (node (node (lf 13355835527) (lf 107212987154456) (lf 13355835527) (lf 13355835527)) (node (lf 12819226791) (lf 9297942726354516951070) (lf 12819226791) (lf 12819226791)) (node (lf 114912724082829) (lf 1130512369261789222) (lf 114912724082829) (lf 114912724082829)) (node (lf 132507057823949) (lf 9076536757075279380502) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 783713206178758790) (lf 918841537910636588) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 135802102669491) (lf 783720898397323308) (lf 135802102669491) (lf 135802102669491)) (node (lf 64327135043605) (lf 1108015258624950299) (lf 64327135043605) (lf 64327135043605)) (node (lf 8389566549) (lf 7674737338654227218470) (lf 8389566549) (lf 8389566549))) (node (node (lf 7896026205551422750854) (lf 783712100156669976) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 9224227824150015983770) (lf 1080976068271784012) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 8389369941) (lf 7231952413996934955016) (lf 8389369941) (lf 8389369941)) (node (lf 3178761) (lf 9003074071839315427408) (lf 3178761) (lf 3178761))) (node (node (lf 1026919682161262724) (lf 7084261378811794538524) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 8412670170696942895236) (lf 1130534357749841932) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15906676933) (lf 6051198666989325418510) (lf 15906676933) (lf 15906676933)) (lf 3408207)))) (node (node (node (node (lf 1204363) (lf 3539291) (lf 1204363) (lf 1204363)) (node (lf 31338833174537) (lf 7822230220953321111580) (lf 31338833174537) (lf 31338833174537)) (node (lf 57729796874309) (lf 1130538755930636302) (lf 57729796874309) (lf 57729796874309)) (node (lf 15638257831) (lf 1153011674090078222) (lf 15638257831) (lf 15638257831))) (node (node (lf 1006739467) (lf 89620666974236) (lf 1006739467) (lf 1006739467)) (node (lf 12148170899) (lf 10603839518) (lf 12148170899) (lf 12148170899)) (node (lf 61028331806735) (lf 891820488761327684) (lf 61028331806735) (lf 61028331806735)) (node (lf 131957436268774) (lf 1153035863883120662) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 1220629) (lf 12886237248) (lf 1220629) (lf 1220629)) (node (lf 35737953558581) (lf 1135002771931119662) (lf 35737953558581) (lf 35737953558581)) (node (lf 14430134471) (lf 8559919828922833928200) (lf 14430134471) (lf 14430134471)) (node (lf 7986913337) (lf 9002947957855609290808) (lf 7986913337) (lf 7986913337))) (node (node (lf 846763051944411276) (lf 5234819096) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 4362592311) (lf 1130480481410842632) (lf 4362592311) (lf 4362592311)) (node (lf 15101321431) (lf 8560226073697495678984) (lf 15101321431) (lf 15101321431)) (lf 3211559))) (node (node (node (lf 9463472261) (lf 3244397) (lf 9463472261) (lf 9463472261)) (node (lf 1417261) (lf 1080949679992717340) (lf 1417261) (lf 1417261)) (node (lf 128107132035269) (lf 1130531059885998102) (lf 128107132035269) (lf 128107132035269)) (node (lf 1080992019110461640) (lf 9076734911060837531662) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 95118293049483) (lf 1135014318951071772) (lf 95118293049483) (lf 95118293049483)) (node (lf 134702591025331) (lf 1135006070465789992) (lf 134702591025331) (lf 134702591025331)) (node (lf 5436448841) (lf 1062958374113345606) (lf 5436448841) (lf 5436448841)) (node (lf 16175194349) (lf 9002758795676143108132) (lf 16175194349) (lf 16175194349))) (node (node (lf 954862087519248530) (lf 1080976073842098252) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 3825541145) (lf 131953475846196) (lf 3825541145) (lf 3825541145)) (node (lf 14363033800) (lf 9002677715489687502856) (lf 14363033800) (lf 14363033800)) (node (lf 141304224719085) (lf 9076689904751377694788) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 253981) (lf 12080021528) (lf 253981) (lf 253981)) (node (lf 12953559225) (lf 1130512367248523272) (lf 12953559225) (lf 12953559225)) (node (lf 1876163) (lf 1153056753664835592) (lf 1876163) (lf 1876163)) (lf 3424567))) (node (node (node (lf 1543626759) (lf 3219847) (lf 1543626759) (lf 1543626759)) (node (lf 15906349229) (lf 1080950779504033822) (lf 15906349229) (lf 15906349229)) (node (lf 59928551710789) (lf 936838892849070116) (lf 59928551710789) (lf 59928551710789)) (node (lf 1941613) (lf 1153022669609173012) (lf 1941613) (lf 1941613))) (node (node (lf 5301854223) (lf 10603749406) (lf 5301854223) (lf 5301854223)) (node (lf 9002857885867424645268) (lf 1135017065582231592) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 5839167571) (lf 1062977065811017832) (lf 5839167571) (lf 5839167571)) (node (lf 17248952529) (lf 1153035864822644772) (lf 17248952529) (lf 17248952529))) (node (node (lf 100615985488019) (lf 15033172035) (lf 100615985488019) (lf 100615985488019)) (node (lf 1548443) (lf 117660629778496) (lf 1548443) (lf 1548443)) (node (lf 2056415) (lf 8707601867903835865096) (lf 2056415) (lf 2056415)) (node (lf 1157563658807279808) (lf 1153035867104346182) (lf 1157563658807279808) (lf 1157563658807279808))) (node (node (lf 1351843) (lf 13690830872) (lf 1351843) (lf 1351843)) (node (lf 97926681115943860034904130) (lf 1130481581190922252) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 7047258181) (lf 8560181039900245147660) (lf 7047258181) (lf 7047258181)) (lf 3227975))) (node (node (node (lf 7305658333200028598407) (lf 109955995164696) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 16040583343) (lf 9297969747952281223198) (lf 16040583343) (lf 16040583343)) (node (lf 114912724033677) (lf 1062940781927301158) (lf 114912724033677) (lf 114912724033677)) (node (lf 139104127590605) (lf 1153012774138593302) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 122889) (lf 11544059948) (lf 122889) (lf 122889)) (node (lf 101717107859607) (lf 9297969755648862617644) (lf 101717107859607) (lf 101717107859607)) (node (lf 12544308434414017740820) (lf 140753327317100) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 1135041812513980628) (lf 8707908129171172032550) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 1677910025) (lf 954848888546885656) (lf 1677910025) (lf 1677910025)) (node (lf 8389140541) (lf 123158993305676) (lf 8389140541) (lf 8389140541)) (node (lf 8389369885) (lf 8707691939896383438856) (lf 8389369885) (lf 8389369885)) (node (lf 3391755) (lf 1153056758496673872) (lf 3391755) (lf 3391755))) (node (node (lf 30239724199943) (lf 86871887822876) (lf 30239724199943) (lf 30239724199943)) (node (lf 98531217785703672605851654) (lf 1130493675953225742) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15369543845) (lf 6789077437138304417806) (lf 15369543845) (lf 15369543845)) (lf 3178833))))))
set_option maxRecDepth 524288 in
private def p28897 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1c0e38385bd0e051a3e00f80c11f5d1a2e34785bb0d15435622585b2a1a71614269874f0b65434626685830929433e395857b017611c43358249219b219c3d7c8510f5d2d7637c86fb16b9432e0d081131f5d43260eb8fb8a18f20d442e90c58f3a1f6c10180e12109430e117826ea18317fc0fc46b5897a1ad285fc6510d4142f605180cc951b1b9c38049cf8bf61c020dcc35f06b216840dc499385fa0bdc1bb421787620ecc10b48c9951a273c0e4899290fb232443e81c910e523260e181d511912a360e181d5151942ee1d78310a173044c0b74e3d897a38f285bd097215d42d63f688630fed38f607086931c792dd625e84c9098a2dd2859c7c510753bde304860b1ded07a60ed8035048607a2858c113028142be5b081d513d942b605180f0a157028c07650a98146034238cc72d0eb51c5638a85c50e31429685290a7839a075c52550a593da3ee60e98986945f064c7dc856c93ef064c2a989f6826304c451749fd8c52085a4c1c9fd039a260c0df8992a08b41140df8996a14342844e990a383862a3a850c1d5213f07244cb509d83a2261a84dc1cd1461426607882350146099a84bc1d9212b075c4e9504183ae07545b04981a08226023dfc8590f7d264638789c493032a2c4c081bf13212a2e0e181cd13f528be2c581a2931b28bc54581d903962632545ca2f132207244e64a2f8386075c0ea8a8a93ef03c40dc41a5832206924bdca2f03b2075c0e9897a92e327dc0ea81c903a225c24fbc9f712f606fc4c649f7838607344fb50938146033a848c1970322033a847c0a301dd42360f18235004d422e30c869ea1130b9410250878036175a842c6172101420e13d86250d4542061e683fe9bcf042c6f3507f8c461a7a83ec3cd00d2100283dc28101e941e614e8376a0ef040c6975075809e04f2839c1e10c4a175a838c6a50eed41be08d852109cd41b635288348fff41643ff506b8032007c077506999b21c7466d5067884a10645df506589f2418e432880990b220227d4c72b1f5141861e98445008a0fda375c5d70e5e1bac2b6505f879a07743ce87db040a1c3c200505d8c3219024cfc9a50972267a42bc3a1076d1dbe3b78856a0b70f2c1f1505990ba1f6a82bc55b0ad6123282ac2e51589414e0ed81e88e6f1cac39b505180da024a39ac72b0e69308e6118ba902f22e92611c18502fe308a4e3c72b07061cda4bec97d138d412e35e85f50e7e412c343504f8796177c20f83e2a09b09441bb504b8eb20a2407a50498556178401c81ea8a93044c09e40d7836e0ecc07a40d381a6003c06b4471870a19ac39d41b7832606da236c46d0a9211c2823c57b0cca3ea27f1cfe30f1927f64c181c313f941164c39043838627fa820c1d703a6072c4b84a2f945e26040e889cc945f07340ea8a2e8e9716343a541438e5a1d243a586e70bea175a09fc13f0022050a04dc1df008617f416681f68133026c0068098a07f01b404c503d809e0fca3b3c00b0ece1d9281dc65708b511de053847701a1103e03d83d50a62189c207503983c20bfc10a50378bc207a2807c3d5201d40d6287853ca0671b2c07a50318a521032817c1e10c3e084a816c30f202940ae2f78640a0530a741895027809e0502812c01f02dd408e0898172a0270f54809502187a6077c028802689c313842b6501f85820b441bb501d90be1e12421c85d1085306660d8c190ad9406e2ff805107e9406641087d6a02f1b7414b479390be1e4a80ac6e70e2d404e2958433081110d621a90118c3a401a807c52b08661032806c11506ed1e6e29487168ed71dac3cd40af832e02ba13bc27704e20dda805c0ab01dd40261ea8408a00f0f54205500387aa400a802c6510d3d400e315840aa00318a410a4fff83c2085a7cdc5871f353ff609a8131004d3fee1ea840e9ff30f54315840e9fc306447f04ff783c218ac10b4ff58b06133424647878f0e04b27efc1911fbd1fd643687f49fe71f547f8c8450f0d20fe42a883e9fdf16142c38a3a9fdb1b9c37f4feb8b0612327f4c72d0e953f9e42f87d09fcb18ac10a47f9907e21543e947718ee21fe23d5c8630f55204e41588129fc71dbc4074fdd83223f727f0c58f1fbf0e340d24f9d8b1e3e727cfcf9f0f9d3f762c88fd69fb71f4442f88369fb3064c0cb80ee9faf0e6c0d24fd58df20e0c39c4fd38f7a216443246498b721c4a323c6470b7219227e8c5c50b961a7a7e7c5b90b761a7a7e6c6210e25213e3b8884e9f970c6c7e4c36b050d3f1e06381a49f8b078c0f283769f871e7442e87ce9f8311642b64fbf8e5a0e64341874c8d6f18d435b482d8e5620b27dec07301dd1db63b683b69f7703ac0dc4fb9823606da3ddc8630f753ede1eb83d90ad93ed626f84fc9f67137c28e4fb19f4e1ae2430c29d109308cc1c883768eeb1cac19986f9076e1cdc3b6cfa50f911ad639583850cce1ad4424884b0eea1db43fa88610e7615147d0497d83aa07444be4faf834a06841c98140905b15fc39c463f8bde18fa3e6c5fb07ed1a9e3c886a590ba1e7207ac6a50b861a9a079c0f3002e03d23b9c7730f991ee63b987b88ec71d8c41685b69f5b044c0134fab832606e27d4c6b50e763e9e4258fa590c621827d1c06b01dd1e3e415878e9f4315242544f9f90ba20b27cec19101963e6e1cb81a4834706440d14f998d261ada7cbc4570915) (q (ReplayFast.packedGroup 6 0x15c8c18eb8a20f04146e950258872458230ad0251da2450c8938edd22ee3ae430a91851ce9185630a81dd05d608143ce885d0eee441a8c2c61d07aa46128a1c61d07aa00c48a15185887243b28c1ce13230309e4817517b8b8e1724013502580ba449c76e91771d7245e473a9117224e3b7402e91771d7245e473a81dd0c26318c62f80ff020a384c6e980a322fa023c0c581851d86395c0239115022640948bd87e2a04b0f3420090250a2a06bc078817304e645fe17a8376a2fb07743bd917b90421e8c101826901e140961e684010a2a40940775179879a0bac87d9137223b44743f15177a05e45d613c917381fe384a893c61b224e456e2f69168a27b121c1fa5127a24e45ca242c48508f215b2893d13d1d72016c76b912d224e023c0c5818502fe3b0c72b8e7522b645228a5c18b011d449e3bd912710420b848a5513da27a45ce768903187aa186c21c9030a27b078430d805d04260854180830f1d8639d40c1913d225a023a89ec05d0efa1f1477bc7e51dee44f476c860f210109461398251015208f28b8c5d90c3645ac3228ed70bc6110c767516f8bce3b6a8b6c307061a0dda826c42f0c851d0e34286890e8641328b5c5ed0c3645a63688640a2cf187421785f10c8945868b08646a2cb14441678704a2c719048b0c6db1dbd447e88f8348a2bf0b3c8aec1851cad456e181817f1ce944962de86e30c8216dc3629124a2b33b743628ed90c9a1c2c2db51578da218748aac5ed0c81454e0ee805b2113185484451518ca21a228a7c301042945361e5803107c9452e3d19136a2570f4c89551338dce44ca8a4c52d2045451e373873f0dfd451611d8376a2873b3c217840aa283077430a82eb040944fe28a8710a27b3bdc13c8ed9094a384a89dcedb22731b9c388512b809e44aa899c70509d2142c899513783ba185c10250398c3e40e289ac4e90a1a44ce1f28ecea263054c00581a9013a038c07b8e12a25f14b438a512d805200c40168e571d9e14341e985f12257110c1fb51278c36185c0ee83cd0ef21df43bd912710be1f1441086c5105e1f943d18ed92256193437185b6a2570f340ee8617040a100417085150e2d449e30b81dd079a1de43be877b10be1f14410882f0fca1e8c20082030a2a09a489351298fc6447410151278e2e172c37186a30b6e44963268ed89def09ec8174005800a104477b80991ab53bde07f841d1c2601dc7684005800a3bdc6ad9123888a026277bced700aa03fc709807500ee01cc75c8ef71da2088c872885d106a18e435586ad20f63b62872c3cd03ba39d43ce87db21ca441420082e11dba448628a8714a18b077486250f9801a007486fc5fb0a160fda464c50d0279001676b80551d9e00146ad8031084603fc709807500ee01cc75c8ef71da239d41118fcd02fe43e23ebc25d049e0dda0aecfe70fb90016767805518c6317c038806d00de01ac7688ef71cea3ae4709841503ba0574001803b006e395c6e981ab0fae3b0c8638edb000a18d438e8edd1dbe0f141a58349058e0af417082fd06ee06cc12788c905221b241348ed9040e12943d290810f8a1f92002cecf0076395c02a806f00e23bdc0368e751d72000c0358e1303561f5c76190c71db600dc6e98ed11dae1c7476e8edf078a0012863c00d00323f0e28782cf0281001600d801718c6317c1a58349058e0af417e8377049e001411d82908faf07740c082e30442054c86f820482bb3b3c0388ed1082a01ac709806f1d7201b473a8ef707963b5c02a90c704423b0c3eb8dd303563f0c76e82eb0e3a43ec28c8edb1dbe1f841e2884506961e2c167815d0222395a7e1c0711da201bc77b806d082a01ac75c8c6318be3f0c88fc3c51dbd3f0e0ee83cb00aa003400b834b06920b8414e82fd036625c41c98377049e0344148845d04d20f8c7e18206a23b20843d1511b8aba122a3ebc1dd0796027c23383e30fae1f3c410885d0f461d843ed800b210210040a780e1040d431e0ee8415218e3f360ee8415079618e435586ad1db23f343cf87a510be1f1441787d10fca0f8c20090fb0cc2145476e85b70c421b8c3884fcd83ba0814882820305c23b7413486211f9a172c350484784c2034422e84871d9e00c41f14699801a005c2ed8ed70bbe0984767848701a1149e29385210ad9001630b8001000a08f4134827504063b643d2864d094a1ab43e288470d31446682c8834a22f00b472b811300623b3c1e991010052318c62f80ff1c26028c01381e503c644541bb81af04fa42aa88ac25d033a42f2889c1dd0c1616da888c73f0d0e172c37f510fa11e384a801c07d200544361e58067082a146487ed0fb21fa0562885c5fb0a1641823e6c3d30f99442602c81590006023a883c17f011d441617590eea207177c7675101805e00ac6e950ff879a10040aa90fda1ba1f8287dc6130a32100287cc83921ef023c87ac8210ef50c66313807108190c5e18b8363063143ce01f90a8a1e317bc322504983b64122877c1dd21c943b6295840ca1d70044006816ca1d300340b750e783ba087c1019071011d439630580650409438e1ea8406a1c30774088817d05c608140ac90df8f424376422878aa1b7113c04c42df80ee102a16dc2df06b60b6a7f2c07d1fc94366294840682eb00fc048801701a105c60ba801902e1435e0ef804903e11c1e19f833b1375) (ReplayFast.packedGroup 6 0x3ae482f885d0eee1f3c88781851cae0b3c089850f0a7e409c228510385fe0d224d1c7f71dba3b446ad851902fe268a3fbced120e21fdc1818714a1cb408c8ae50c583ba466c1359128908f09a485647f79da241c48cf8eb91cea356c0bf8e750fee41c46ad805d010618241e68c63011e00a4018802d22023b3c72b850d229e14f476d85dd1dbe0f142d780ff1c26439488a80a310ba1f3c41a88470c721d3435587588fef020c3bd88210f461fdc877507181063b0c8d58eb920e239d4862852d22e143168d58eb91d86356c02e90c50ef6440c4108edd0f464222862cec31ab6062c76191ab1d7241c473a8d5b00ba020c3049117221e01cc3e78e1310ba4312887cd5b00ba0f3488b808f001a46bc880510383ba020c30483cd0efa1dec3e288210fca20ec3d183ff040a080c17080830e4646b476d86211db21a4c8b586390a16440a838cd5b00ba020c30483cd030641c417191930052000c880879f0f4a1e8442f87c5108a1f443f2878b235e0ffc0a981a901be443a8d5cec3010645c40418609079a356c02e91ab0a2a10043f088450f161f6c42e87770fba217c3e881e11d8614b43148e750306442404782e1005244048d78214a3573b0c041917123563b0a88bc05d222d46ce18791ac93fb01e40f0830f13f946c613c827b1c26466c76c51af9ab6020c00b8699108e00128d6c0830e461c5c3738edaa35718a489dc0830e4644ea8a3c5f5228d445e88b808ea35301ec20451a78e463b6a8d1c05b2346078475c51a58aa2203e40788591031468e02d80591d7239d417f8fe4a3331c7476e5185860644ba8b2c7f71db9453e37385fb22c91fde17087148eff18a48a740a1895202843fb88630efd45860418609079a100428a9160a2e31c8476e516b810618e439185d90bb63b6c8b58edea2c3020c39187211db63b7437391598c521c4289ace57005a44b60c2808ea2571cfc34250b38efa42cc31c50e180f64612282c5050ad914c61ea807b0a621032830c06521c1102e1ea807108153b56285853e8f8317c43e040839daa020c20891608f831434895452590da1f041ab4083810614940388d5b00ee45ca292ced521b614927cfd15920c23b3a292ced50a4a020a30ac5c30c8114968cc8d5b1cea05fc8ca807f1cea3b4475c861703ba0f3402a85251dba146487d82eb0fc61f8441088450f461e2c10391a302b514966ad81051ba644b48ca807f1cea3b4475c861722e20f3402a800d0032318c62f8f9f0a2a149420087dd0fc6217c41087d10f46449472b9115226a050415e861506920ee41bb81b704e603ca30ac1dd05c218541a0820704d20a42892c3cd08021f84422878b0fba217c3c2811121fe05640df82e102560aa41a34f9f8c36356c8968ed1232a3ae430b81dd22e20f340068c6318be3e7c88a91250036005c1a383490e2e0af41dc85cb0fae0ddc139823ca24b006c00b82fd05ee18541bb8273047a172c3884f9f98c6317c72b8f9f0c2a42f4854858f03460efc1c9834a9f3f186c80a87171db616f4322864108861b447678ed709ee179c8928f9f07c9468e13491a1835203ca8cad1951ab5467e1808714a2e345c47688d5b1d8601548cf807900e63ae4709912d0316185c10f83cd21ce023c134826b0efa1dec76c87c510421b1430c87e50f46100484491370a2a3b7417086a30b961c5a8cfd12d1d86015473a9071232a3ae2838c18320e144d68ac9134a33b036c005519b8c1e1294840519980e6465e8b98d5aa1fb146417390fca0e3087c04790712325465603a9172a3270b8c89b51918082024a8c7c1e11fc946360208090a31706ac70951899cae3b0c76d82db055e26f28c1c1791cad020e76a808322e2356a8bec7151db945de1e983f6a2e3113c8b0516f8c3619028b5d1471dad3bde8558e128b6b21743c440839daa020c2da861d0bb245a48b38ef6a2c70b8c102513d87a6012c89e45b58b6a020c2ec818b1d8604140bf81851ba639d472b811322b2011c89581411d9e0b3c8b751598a1a143c8b78ecea05f14b4181817092fb0b3c28787048b6b020c2da91771d7203fc0828e131ba6087c7618ed100ba318c62f91711dba45ac73a902f12fa447a883c27306ed25f685683af05ea09cc3eb8377077e0d2c14c83930c7625f2817c5d922c53bde76b85e31d9d16d6768912d0b690b1e16382bd06ed16d602e80830b6a023c883877d1d721f1477b902ea20f0174047877710ba4314709917d0146441a844c1dd211144fe07c8dd28107020c88350258c9a19ba041d02501053fce7f983e48c2b0bdc17e87d6810718548bb8eb9043e3b0c043808301fe384c89f911f1da23b748b58e750c2e0f340ee8c6318be0b8417a82fb0fae42b41348273040e0ddc3cf87a5077e217c3e28299105e1f94368840122b23b5a8b5c617079a0774175851921f61f8c3f08821108a1e8c3c5820702b609a40d490aaa27f3b448b58ed70c36087c7618c6318be44fc8c183bf077242b413983770dda1c4a89fc0a318c6317c17082f705fa1f5c89f83bf06ee09cc078513f8c36185c1e681dd227d461e0888158a307087c761834905c20d2c14e8617079a07746318c5f0c3645ac17e8ed70fae44fe1488269040e1e7c3d2885f0f8a20bc3f29125227e10028a1c2a9058e0b2472b8edb09ee04440965127a2ea084a30ac61500b6))) (q (q (ReplayFast.packedGroup 6 0x18246308c5d0f3e1e94276885f0f8a1c2c41787d11076198476f50fd80d6384a876c045088a4142872c173003e03c2141c3f700de3b4404182830822105404b80451d9d0a0e1fb869900de101c76e81e11cae020c768860918c6317c38e8edb22163b3c86f8e750222146487f910d05c2083c1a3834907120afc1d583770506462a86fc08307ee01bc2038edd0e3a3b6c0f08ed118c6317c17f820f042a0d1c1a4862507120afc1d58ed906ee0a0c70984a513c940561fb900182e600440484947815603c234ccec301063b441fb8699082a3b3c88591a68d333b0c72b80831da218246308c5d0d3239d44a38ecf0bbe400475c81dd04421c8476e84ed040a0b8489744ed80760f343cf87a510be1f143e887e509d913ce01d83cd106e20d442f885d0fa21f6c276c3e307ca10041ff84f309da1664229880f8aa2203c28e500187ee1a6473a808300da3b0c4d191709f9b02446adc00f01e127563eb8174934707841879000928f0fdc885844523111a667618e571da20fdc08889471dba1a6475c806f11191a6604182210d31223676886291119251e1e690fc911b078410a821305c209e48d88e130fc206ac422878b02a51dfe88c86388d33020c30483cd07ee45e482f87231dba1e7c3d28edb10be1f1488587d110763b3c2ef803b1f9a0f9476b84e9228e3b7a1fbc0831ab60fdc1158ec30d3201748d18ed08d33356c04183f704463ae434c81e100fa18ac89346998106356c1fb82231d7207841158ec30efe356c0bf80831da218241e68d5b083a1a6428a84010fba217c3e8888d1ab6020c1fb8ed10c120f3420e86990a2a10043f088450f16088c75c91730a2a078413c820f05c246840ad488d8106356c1fb822313463ae23bfce7505fe01e41078279232d1a6634c80831ab60fdc1118eb900f207841158ec305fe45d410746999ab6020c1fb82231d72465473a8d5b02fe1a623bdc1e1042a084c17982768d33356c04183f704563b0c34c8e571da20f3420e82231d72101c76e90fb0fc221143c5851903c218bc62f888d13aa1144286804f0ef6084c10785b905c20fe40ac810f004e04f4347c58f0d1d1dee76880831ab60fdc1118eb904f209ec7098ed9094a278234cc0831ab60fdc1118eb9232a356c0bd8111005a020c768841d0c120f341fb82231d7207841158ec3080e3b7487d85190fba1f8487f885f108a1d943c5815905c20854107862504f23b6470984a5128e4672203c1e10efd0fde6ad80830d321044211841d1d9e3b441e983f700aa016c02c8eb91cea18ac87643f79ab6020c34c84231d9e0f4c20e8ed108221dec286804f07ee16e42fd8edb080e14a48cc477b9ab6020c34c84231d9e107476884110ef614ac1e991a88ef7356c72b80830d32107476884111cea04440bd90150a2a14a476e877b02b21e2c42287a121de400c75c50158106356c34c841d1da2108c767841121be01dc87c8e131db6177480a50df8106356c34c841d1da210442118ecf07a6102286cc62721b1405600280f90bee44f46e94fe5904a201e43188069faf1ab431c4ef784f242b23fbc07d1ff11dee17082eb231e3ae234cc0831ab61a6428a87f70a523b742958e750e423b0c6318c5f0e3a3b7c76d877b1d724414175879d0f42217442287770f1605fc884477b878a078403e862b1fca084c179827705920d2a34cc7f71ab63bdc8d186988e1b077413582028d331c348818e751dee356c0418c5f0d323b7438e8edf1db644d4089850f059e14f40a0813f0e0616bc0238fd68d331c343fb91031cea01ec77b8d5b0c4e0c0c87286988e1b1fdc8818e7500f6356c04187790efa1dec880885f0f8a208475c882f0fa220ec3d181dd0c160814170902302e6395c008802d202a3b741ea80830e1a1c7476f8edb0cc23b3c21690de8cc3020c1e585df07c616dc31c845d0c961aac3308ed70bea44aa80ac07b2046395c04186270a6240542168edb1d9e1774888c4f7221f0f2c1f25103a21e3b746ad8ef72206020c38e8edb02fe023c34c802d0b8a16e44be8e56a21f356c88187f70c4e05fc34c510381061dec41087a322023ae4882916521dd44063be87c510761de442f87d11dee1fdc1ea8d5b0106318c62f81e100fa18ac2068fe5042610b418082f304f609dc7678edd1db20f2c2ef803107ca181c31c84e90d561ab438e8ed71dbe3b6c2fa825f22213bde77b8ec28d331fdc1ea8d5b0106023c018802d22023b3c72b842d0a1a40f420684870d320012838c1dd04093bde77b87f6a0bf077430591629def020c3908edd0c4e44ea3fbcd5b1da2017483880830c120f343fb851508021f6c42e87770fc620843d187dd10be1f4477b852d221e3b7438e8edb1dbe0f148818eb903ba0814170915f06893bde6ad8ed100ba41c40418609079a1fdc28a84010fb621743bb87e1108a1e2c73a8ef71dba1c7476d8edf078a0d2c1a482cf05c2395c0bd91089def39d46ad8ed100ba41c40418609079a1fdc28a84010fc620843d187dd10be1f4482f8eb903ba080c0bf8ef684a319541284ef784d2020c30483cd1ab6017420087db10ba1ddc3ee885f0fa2023c0148003220243fc8d781a901ba3bda82fcd5b1da20f340f083010c5208544d1c00d00ea384c8d7913e8fef3b4483889a31cea1fdc76e8d5b00ba020c304862f0e3a3b7c76d83c52206) (ReplayFast.packedGroup 6 0xb7a10bc1e1042d17960ef90c083d317940f447d187b241ba3d2c06921091e761eb903a8e971cb43a5478b844e41223c4c3d320791d3603d90128e9301ec807474783223e6a3a2c5831fdd04760ca811c8ddf1cbc377423d83c608f2109c1e1042508460f0821088b70f5c22d419f8322067a0d0c1910341069e0c881a683f3077c0fc41f783be07da0f9c1df03e507d60ef81f4841f078410743f387a60fca1fcc3d307f11976398865c8e831cb43a446998e5a1d1a206c72d0e890a9e1ea840c83cb079415344e787b2139a0f8c1df03e106d60c981b48377064c0dd41b3832606ca330c72d0e99192e1c3882c87eb0f4c1fa43f187a60fc2298c079134513b63138530881301e481c425183c609421fbc07523010f9603e8ff687c70f4c80d43c18b1a3efa1ddc06300d2382a164c47f07e9081601385c70425000e1648ed1000601a475c83f7040a01b40318e1306330244186c00f05fb09e407842c987ee081403683d5087614ac20442bf80de078413c8212840b0b241fb820500de39d403382bf1da10b261fb820500de000c15fc62b042b10ec80342059cea3ae403283f7000610ec04c4153803e0332090c0710107188c803400588760f54294831880070fdc0418ed1000a000c20a8ecf22163b6c391871d22023b0a001c1531d86020c0018005230a3b7438e8edb07ee3b7c1e2834b05920d2417a82fb042a3ae40ee82051cae43b4767866100da3b441e68c6318be02443c282fd007e1b247098dd31db2466c04f87dd10be048210ac00502a63b0c1028e5707ee020c38e8edb22163b3c01d8edf0cc201b476883cd18c6317c0f0869905fe1f741a48347041e085442f83bb07820afc2e285c70b72170c3e8837707ca0f8c11c901509d2117437f845b0e82149a0a9c005028a000c0418ed10c120fdc6308c5d0e461c8419f832f1db619848858ecf061a3ae40a9913709da395a186c64b010500160018e75000a460a17ec3f700d6318c62f837704e64422002c3f7016a0fdc0208ed10cc21e2475c81531d860c3476e8edf078a0d241a5829d05fa0fdc0418c6318be02443c286d500091e261fb80410f0f01bc04847658bee44f2090c03b0fa21d941f2812100151e1614b884905311b8e14c86a3875e218234cc3f7013a3b7403780831da218241e6840121f6145473a82ff202919861fb80830bba177c76d910b1d9d000e1fb80b5000502760378406800702741fb804101063b4430480031d7207740a98ec3061a3b7476f83c506920b84048806b1c2619843f188210f46081c134826b052e1b2476c4661810618241e684012336145476c87430d923f4232cc7c50f490c36041871d1dbe3b6c1678307878a0d2a102c3f70082020c03681131f863b6c38e8edd060645220a9c153010618241e687230e42088476d8edd1dbe143c37391471dae081473a905f0f4a1f143f2883b080218e428a86ad0e863b62102c15307ee020c304806d022614b4102874310ba3b6441a8fd680070fdc04e80411da2020c03786591cea000c761840723223b74222871d1d9e3b6c28782cf068e0504170810f2219000e32c8e7507ee01bc0f0809d02a6020c76883cd0e461c8476d8edd1dbe442c28786291d9e45843ee885f0fa2451c76b888d042a000c18683070faa0f8a32cc08321be3b0c325c7211dba18a429691b287ff088482f420583ba0f343ce87db040a1004170851502e50bde22c849085070bcc1bb415387ee020c2ec85df1f3d038e1e28348813b0fdc04e80b58822026204ec69905063ae472b80831da20f343258e75013a3b6c38e8edd1dbe3b6c1fb8e57078a0d241a582f705ba02d48918ece816b020c2ee803b09ee3fcc8a1409d87ee020c304910b1d9e00ec04e82eb0cc23b7204ec3f722163b3c01d811103ba020c30483cd221a3b7437182f705fa02d4103879f0f4a1e8442f87c5108a1d943f2878b00160ffc0a9809d0352038c7d18e12816b0fdc0ee8269016a3b641358e1301cb01ac7e640b581060fdc8858ecf0222443476e803b0bbe18241e68c6318be188405a834b077e0ddc32c80e521021f7442f87d107c644cc3ea85f51dad02d60418111221a3b74310803b0bbe18241e683f718c6317c15482c906ee196407290810fba217c3e887650f0a0f8c005812b08ba02d43c340e584d2020c2ef83f70d461afc76b87d507c61f3c42e87610f12002c89880e521f91f561fb8c6318be1174233878793aa374a3a1c6210e211b8e041860922424492330d12505c24482325c3f71cae0f34041806d21da3b3c2ef803b0c963b6c38e84f71dba0f94181852d0faa0d1c0b988450552043c3c3464b9cae0fdc8768ecf0076020c30483cd0cc210043ee885f07ee43b476780830bbe0f343e883e509d20f8c22e8c6318be447c17d82f513aa374c76f84670c961b8c76b46618a2a43fc28a83f721da3b3c01d806d028a07740418609079a318c62f910306060bec17a8edd0e163b7c3308635078a0d2c16483770c96217c3cf9105040d192e04185df07ee318c62f882f0fa2444c1f1864b08ba27546e984671dae17d436a8742a20b09a48828ed904d6384c884c0a901e1441636489ee8cc3077404186090cc20812881c3f7200301b48005101a30a3b72836d06d0c711b8e2fa873f0dc61bfa87fc2e10e1e45f2330c3f722163b3c01d80830bbe)) (q (ReplayFast.packedGroup 6 0x17c4221864498bb09a462e51058632042c6db5101863236dc17ec10b1ef1095e18c8db719fa33e412b800d05fa3e0c8808df300923b9c10d82251e0a3cb430f83f70ef6390c1df825d220604047bc51038dba0a62880c2fd1f060c646db90ff020e3de287fc6dd0892191a87ec319020a36da17ec00d001e0c646db822304523c1477380491be60c646db80f905fa390a873d1111f19095e87382571be5405e18c8db7030605ec79682cb1ce10bce315821284af0c646db8cfd19f2041c7bc80f91c86095c7c18223045608a47828f2d1dce01d413c820f04260bcc17c85b903ee07d4162824d06ed095e18c8db719fa33e41fb8f050436087c7738f2d0be607dc0fa8257049a0aec1bb827d0772405a873c3191b6e439c773821b1e0a08a47c183191b6e0fdc87dc0ff1c85439e18c8db721fa3cb48738f05044643ea87ec3191b6e08ac87dcf8304b240b2873ccfd19f2437e131825903ea435c2dc85bb05761dec13b8017042208f417c837684c70b14131477f8efe4202867d05b1fb618e2865c03b055607aa838c06505c641c2862c809103143062fe81f6a10b16e480350498b7207d2816c5f303e93fde3c988370c713fc63ec876b03d5098e13181f09c3317fc0fb43199c3237cc18c80fb1c851106022844101293f1e2ff81f49c333864782806f10a13b6e12c81f49c3f01b40484e1d878a3e4270cc0b50632390c70c8e710132111421d844b089e3d4c7b48f791f0600ec41787dd1fce1e4c8278eb908ba37cc0ba823f04b23b9c10e882a9c3338647b480711c3710ec8c84e1980821e1c7828099088a3d4c2278f8308963de418c8e4300c61824208849d21021f747f38eb91be61f9432c8041231a01b475383ff1e5a386410e8ee704b20b2c0f84e1980c6182484087e50cb2080c42f82691f1641247c8478b8dbe3e4218cc06b01220c6478280990f16010c773821d089e3e0a18cc06b06311e2e035878b1ea6011422280948f17211404c84110876113c2258f691f063de4304878a8f2f3fc43cb4e11808a111c04a40b38166416a707c50f028137ee2d88f909b831c8c7c64c5f850242b23c5c043008200fc7738e711be63ae429887d90d621dac7c58f910f160a048248f2c93ab104421684331ea63de43588ece892b182c1118202891f123c2ab8494850b0a144ea4655804e057c07645319db63ae2284c609106e20d47f39059209e12cc84045058a1214121ddc3bb00de3f1c2988ff91c2114c67e383bb00de0264208800301220044022803f1c1e37045458e1918be14c42278e148a63183c75c87cf20b242040338dfb0a6205cc32a8e1c9c2f18a4816465585fe1c84706425586ee095432a86e29bef044c8134c61853a0b525ffc629042508ee11d85d69537047401347438356146454d45118a220fe2371c0a504791aee7e7905c87bf18642f686bb0c810eee7e38e0b17fe2ff404c84110006113c21d84451c2a3fdc7088e0f07763184428806d1bf6385c1ef8c5f0e8638346fb90c71c361c743714df78e863834428806d1bf62ffc5fe8df702f200ec89285190dc7387470f83c50d92412438a86e306950f7e3d283df0fca383432c83fe87bf177c3d287e507be19648424e1788ba11840ba82611c2d421631a90711c3e0b8407147438e421c8c3a18e1c87bf1f7c40187dd1fce0f7c26584e920df169429e505f88c2413a825c6c520b941261e286c9052d2d2e1e28298828f2a6c0a38b4aa08f1614206503d85ea05ca81dc6231ff51d0e3a18e1aa073160c2454eb9806e3ae23a1c6e70e8540de2f3910ea03714348bb501586b20c6a809c5f107e9403e2ae85b29fef182c30b8ed29fe7186c3224fef871a068a7ebc3ad03653f5614f811c963b2c740a88b109f9b01bc04a4fcb8c3644e27e3c10300053f0e01f80949f7f163c0d04fbb82ba10027d7c06f15153e7e2d081b49f3714443e64edf80e2402262dc459015d316662c8c5b0ad93b761d78fca9db73f6c7674ed99d9e177c01d88371daf3f9c8874ed18c124202767c5df0c713b0e88e87d49d73118c8274c5d98ba1e9273ac6db0c8d395e7e887429c270ec46e9c5a11f55318e2c381a098c3040c0848dc098bf127424d8e1898bb1f9432c8202951709ec4eac6250425268e31582a6911b016c873486d8322432a431c72b208d21860c88fae90bf183c862485d870a433a42cc65120950b261e982c890ab01d404a4851807e0242422c06b012120ce1e690fa906301a48c9482b83b640da414c1d7151511c639584709043163c7e3473d8e561cf20f6c1db03d907ae0ed81ea87bf0f2c1ef43e187960f821f3c3cb07cd06b60c781ac840f07741034401879a1002101c1dd040508060ee8200903f0ecc7dd481d8e563f5239cc72b0e711cee395873a8f8720ac3e147fb905620a23f9c82b0ff51f1641587f28efb1f143be476990421da23f1c8210fc51fc642887f08fd721443f5478390a21e0a3f4c8590fd11ef642c87bc8f4f21643d3476190c61d821abc86306ad1fb643187ec902b21b440a480390aa200a005c85d001516de41985b6903720c42db4551903e154240cc8190aa1205e40d8550902b20542a847c3903a15423b0c8170aa10d5e3e1835680171d8400547698ed2002a41dc5cb0d0d20be30b8069093a4202416c62321c51f6e031919a8fab01a489b42df87aa) (ReplayFast.packedGroup 6 0xc404787791fce443c37d8998825b04ac059815520360a147828617063236dc02d8257005a023c3bc877721ea1a9441c820304d204b41668f8d0bba08c2096c3191b6e00b47f38f8b0142406c6ad81f6825702cc0aa901b050a3c1430b80a1063236dc02d825719fa33e479690fd025a39c4016808f111a1de43bb82691fce407435290591f161f5420082e10a2a1c8c7c684550bbe3d4c02881f703ea0aa416082d10256007c0a781af02ed04ae18c8db7005a406c67e8cf901ee40840d7810f06ee04ac129819b1be5115612b815520360a1478286171e5a0c646db80b300b604b4738802d011e43d441c888d04d208c631c86ab01e9053e00780a9203e07da096ce431b8102ce18c8db70166062c79640b3863236dc05982cb030a39c2059ce1d0695028618c8db7203601cc753817f203601cc03b8f69063236dc87d8f83083a43f40aa82851e0a185c753805b04ae02847bc814f059639c4016808f0eee1a9410181110faa0e8c18c8db7083a095c02d82cb1ce200b4047877720b21e9424c8779203a0b347c682a9025a13bc059414f81420c646db901b00ee3da487d8f83083a00340aa82851e0a016c12b81f70bb217fc2fe8f5308a23e340188abb011e1de437d8ed681670c646db841d0c2e0f3402d81dd04ae406c06c81550d2233dc67d82a905960b347388f8d005a023c3bc8777203a1d9c3529059025a080c3d284f50462125c13787b90aa102860aa901b050a3c1403b8f69063236dc02d825700e63a9c87d8f83083a44043d187d5014202cc018843d1ea502ce25583191b6e107430b83cd00b6077412b8cf719f6023c3bc87771fce41643d284010a2e053c21e87671ea611542ef80b3225102860aa901b050a3c1403b8f690c2e0c646db805b04ae01cc75390fb1f06107488087a304061f5425583cd03ba03643488cf715b2443404787790eee41642008517029e1d9c22a8231020a0282886c3191b6e00c40158f531be617fc164510184ae0c646db90f5011e00c40158f53225e37ca87ec15520360a147828ea7063236dc12b8f2d062e060c171899aa1f717cc0aa85b58b6a4172142c0750509412e7c185f32095439e2e58704a1bf3de47c886c701e91ea629287a904914126154813ea0370c6487d8db69ff3416c0ae87a4892b17fc24a4f9b8b463eaa374c6e903c93e2e2ec85ff0bfa439c7a94e43809a17f416981f693d7278c25789ea93ab012c1f9491b885a406a3cbc5ff00a20fe22dac6c11f2113ce018808e89b7172c2dd8704894709e414944a1859a07da24ac05122ed05560aa90fc8903148c28f856c82ab44347c18257063236dc0aa8411084a10742118f791ed23d4c025847f09e60f8c1f985d90b7217ec77384e90a1a1d247c6802f1ce23a9c158817b02221e5c0f54155863236dc0aa80571c86016c78280551ded055624a910d1f06055477385e1123612047b48f8b0c0a095c18c8db7011e1de487a8fe70f2620e441581eb0c7208fc35586b11ef23e445a58f2d055644847388f8d008e3e6c4ea85b11ea6136c22e905a892b0c646db82fd09023da418c8db702fe1d347534155923612047b48257063236dc02484a11ce205547218057092a023c0bd81011d4e3de43a48259209112560aa84951c8505562508e710092077c48d84811ed20f548868f8304ae0c646db80a300ee009c087908f0352437c7fc808f0eee1a942da84a30a2a05840aa8ea69ff30c646db805900b63a9c78281611ff1437e18c81851b6d12862408f69094237ec72144a380ee0c646db80f11ff609a431584a29bf701241ea81df00ee028c013811519fa33e484780f10766445488344a1863203fc6db4495863236dc02b8049221a3e0c7c587770d4a1284782826b0929246e2408f69063236dc01780311dce3d4c2ff910109e710ac1644481863236dc02e8f8b221a3e0c302825719ee33ec2408029009601240238f531dce39c42ef891b0c7220e487a84f302f6023a48dc257063236dc02e891b21ea44b248dd10d1f063e4435585df04ae1e64865882b1e5a08fc5a544a3892a3c12240c3191b6e120487d44a1a21a3e0c67e8cf904b207d486f85fd1b823cb2240c3191b6e44147bc91311f160c646db805d221a3e0c302891b2102128c2508401220a3de4058825719ee33ec2408e71030a023c3bc8fe70f2644cc7a9847f212642a411f83971056068c773858b0bfe0fe2240cf8b221a3e0c30283191b6e017448d84010a2a44147bc84810a1e37ec29e4f9b887a3e6a899c5df225112067c583191b6e01748868f830c0a246c84084a309421004882910d1f063e342ee8f79016233dc67d8481106e3f9c8948f5308fe10f448ec50d0f1112068868f831f1a17747c5860504ae18e435587231f223cb488a85b1078a135c3af84810cc1246e8828f7901460c646db805d04ae1f943be9133011e062c0bf818503aa075c7968ea71ce201cc0898f910b620f1448d891d004d44ce18c8db7226300bc0188ee71ea644be2ff843d05911dfe30286b109361dfa21fc5f1087e0b22895c04f1f350b2602582c8a253443c82d857509be11bc40bc7f1102d449e16581f6a2430ab4890512580f64042891c5eb20b544862f481eaa23f04146f950fda1fa37ca88cc6dd0c8d445e22b865ca22718743215111853a0c52886d0ff22011e5e3cb812ca213)))) (q (q (ReplayFast.packedGroup 6 0x2a441428cd30d4e2f242118c0da1fe337a353c08300e232fc20a90db19bd020e0418bf31fb203ec60a44358bf6450a041c43519be0a14669819311de32ac041803f1792108c5484083886a337c1428cd3181a32fc0418cef0c0a0f544778cab0bbe06540c88197226a0334308802705be08fc63f81df182a31a4030826b007a08743534c0d886a337c0c98c0d152123be02588ee981b0a14669841d082a2f24655803f11df11fc8484435850a334c0c9843511de32fc5e48c0d050a334c4778bc922eb2fcc7ec80f91829384620b9080981b10fc6558417152123be2b5855b1f861b74708849309a90a161428103182918460ca819703c201f40134285a2ea31a46068bf3095615ac2ad8197032645e411f88ef00ee0a140768cab091609a41408279007a17ac8488cef18fe00fc3088bc90436016c353c6a720a523be8ba8c691fb201ac5e4807518fe086c0c988ef18bb0a0407948ef997e185c0348fd900d62f2420d819319de126c62e80f2850b30345f9804b07a612ac8bc917518d206540cb819300ee03b40139135050209e41458cef18fe0a1466f821d0d6223ba8bcc56b0322156c0cb80d3019a012c2455175981a2fcc02491738322065c12c80cc981b30340838bc8a2cb09e48b24c0d81fa303460a517180f20bfc107516b8bb6088c31c5165832e064c03a80f6a2c71b5c36a855b0ac245862d9915f8322064c4c04c0d80d63f6239dc57f070e1cea179c07d05e52fb66068bed01f203f45e04bed973a04045f64c0d97422f740838c0c919306540c888c8a2772ef420c914f22762f02559c2e315653fde8a78bc48c8717b432148d58b7e170401348b58bc23fda447c88f116a06f446a515d8c3e19024dec189055626f28a8c19503220134165813aa28710f48a146a78d4e080a169c04d05a5453e5de84151771328e8a78423084a328a8a7cbc1083e2ee28a4c43d08fa450e28583f0a27f017420050738ca241ca89bc5f7226d44f61808712a27717dc21e913788fa0fd289ac195032e45ea58dc26b16353e4622e84e905523e42899c195032605ba898c1931521315e62b8051008a2eb262bcbb90086315a896c05902f6461a894c5290629447e16681f2a22b19c433b85d6a21b162c05580a30ada0d840d250379fba011c80f416782c2059c01342d385a640da882c3d307ae122a880c5711ed143f61d885a302d206da87dc5c50b721c12408c4a70ee22042877c3b102ca06ca125c0c7034d091e125834d048d3d0e7a18d9f082e3d5a873c421083e36ca7a4cf491b2210947a850df8ca6116a859c6f91f1d41361cd87409ef316447bc501f8b22407a825cd5f1dc2088c75e50378bfa07e23e1c4530f85407e1cd81a28f7b0e6c7ee84830e95091637c83850cce1cdc43288670f7a1ebc12247b78b0a1eda80ec6d10f82122a108c62904212176117885ca0370eac1495017871e3fa27fcc075041d3f4e37b84df1dcf3b9c4324fad8bf207d23b7c0e7095309bc3b784a89f23439c34447b78ea63fa23d6c57b0e750c8603c820e85670e0414d832103ce0acc3d6824a8f1f17e40f943558f1e1eda136c1fd04d909160f3824506aa0ad27c6c38d078d3e2e2b785a69f0717f42fc86608573092c3d682b88e7b19ac2bd873c9ef30e6c7f444718af611c215bc249056e1eb63de87ac9ed3114c2374f538b3e16ca796c5f522a13c16287853e9dcf202427e4df3841242ea548cdf3152137061cc8dc09ce3157424848698bee45da3e1c7c310d11db63b687388f1b0e0c73842ed874a166c0a8870f035a0bb43df878c9b8316146e04ed78b0e068a753c4b11f3137063a78dc09ce30adc3de88650e71387631a86b89c1f3f742c882611fd137ee22984a88a2f16f428b4df3838627626e0c67b1fd136de2bb881c9ab70b3c3814c4397a605fc6214cfd8c4e438a67dcfd3056d33e67d2881c99ef15dc37b8738933f1bdc325488d826e068a3fec66b14991ee640484f88f17161c7f7476f8f721ff2361c76f10c916d63e288688aa317f40f945178b961a1227ac50f0e0513be02681f0893317cc0f944978b0e3f7a22acb0b16ee02f451f43ff8b0e069218cc07b20110bf61d78283050d0b462f982c1808607d2142c5f12099095e08980471c1d06be0398fac82ab185c10140b3822a0792050c15520360a0480d80a100ee0c646db80f10146447a050c3191b6e0bf40d783191b6e0284773802f04ae0a143c89053047e055480d878b01650a167b4815520360a147828617063236dc02d82570d4a080c134910521bd08c61ab87b304dd06be0508ee70bc23e0c0aa85d90b69053e25e84c51ff102ce14082928143055418c8db7014202cc20880831ed2107420d8f831ef218642f9812d8d86190a059c0a1063236dc0aa901b050a3c1402d825701663da431180831ff604b473884391f0610b4219852b1ea63de47538031029e1f3c3ec86a50efa43bc1ff808f05c23cb480b8346829f406c75c8dfb1be504b605080b31ed205543118ffb010604b47a9814f1f063e4436085f30c81053e18c8db7005a055480d82851e0a016c12b860b0bbe10cc29585391ef23a9c0bd808f133e42ca096c0a101663da40aa842d010502ce0aa80b3209504ae27b903681670c646db815520360a14782805b04ae02cc095812d1ce2013472182cb1f1a07dc2ee85ff1ea6) (q (ReplayFast.packedGroup 6 0x2e943088bb10de206541af836d032e2eb416e82b1121607ac013879100aa01dc3528a3e84cb2d445e28c7f179a18144658083032a06440cb8c6517821ac422a83f917a2177431c88370f2609945dc83d30bee22d45d68b0b1fe2009c41488b711f241243444b0b8d62181431c88350d4a003402a877f177a184403b8bb1147f1c345d048b597ca020a132cb51178a232c35886050bba18e441b8fe7010632ac2988bad173a33fc13243f996a22f145e6860517821ac422a88cb07f22ee42988ecf173a20dc7f38793147e22d45d64a3f8322065c1698049174a035401d845d209d22d65a88bc50bbe020c2fa88cb007a413c8878f9103d50fe604185f516a22f145e6860517821ac422a88cb0a160fe456e445596a22f14465808304b632fc45a8bac87f32f045e68191085a2ef424d8b0b147e41240c883f908aa012c5ce5049890e02dc5ce4cff8052013467f4ff18052013c0f582b11749334e23e8cd298cb31945ec4cab807a32ac5d281911fce1e4c88781eb09d241227d6c52b226533fe0958ba499e71c7442c8bd099df41b41014cd3977211742418c11006e2e7265fcb51178a232c041823f04c2096c5ce8bad006a20aa5a8cb5107be020a5a8cb510c36456c0414b5199de334c5d88cbf177a15841b3836d0ace065c0c98bd501de01cc5d4831b0a660bac28c8b5099df2f3465f8bbd19a62ec41b8836717420a1c13584a51641334e58e8082999f06ac5374cbfa2ae020a1f2c31507c932ee2948bd484cb06440cb82650199217e034885e995704ac1588ff091df23bc3434c91807a17ac82945418a6616cc2a04c7fa00a020a63dc01d210d314e629818918e343dc3cc4c538bd6432a627c1df0092009a608c5df20b510ae2159136981b012465f4c038e7e2ff61e2875897db01341424be580a20a12477c73f17b1232e0b680828c2b45945d044a38d7e300a0b6c8cb0ad6156c0b68bfd094617e4142825b0092014424686150e86459447747438e862f145d88221176923be0b684a3050a01244658bec89472ff446584a311de2ed45f28b1d178923be4658bfd094623bc58e8c9091df232c5fe84a3163a23ba251c4a3175a2ec410c8bb497fb05b4465856b06ce156c1b68193181a2ff42f686d122de191c32083df088617142e1861f182209842468685189e44d462980f300e60a2418d834898a70dc42b083670ab60a1c14b83c522c1313e1b8835f06ce156c00680531fb225f41438741078a0a5a608c5ed07be1b44320861f0c8e110c1b8819106ce065c0c986150526415c14380cd001a423a606c56b06be156c2fc828504b6012488f8051091a2d2c3a091630d152d2e36a8b4a97fb25fc8b28bfd1782040c5d04bfd97fa040c0018229199d185636886151819232602788c892ff25fc65d8bc497fb30441148bfc9807189413d90be8e87300c3a144a38946089410f8c4e894731c410d8c5282db05b463d84a3001a01d463f8bdc894731ec0b68cab0892334c2518cef045203fc6084cef81fe2ff2648cc910452314a477c22b11dd2f7607f810517b9128e21e86d7094531ee0b68cab087a112436b897f0947096c14c84a306be0d9c1e38c658b62457a4bfc97f18f6086c632497f844608a462747439922088c63844a384b60a642fc8285009215ac1af855b223e0f143a0868b1fea457a0b6ccab087a112436b88cb032a06442ad856703262f145dc84a31762088410e8bb5175a17e4142825b22a2447c024800d03e60a645d2851317a22e741a0819b09ee05b4611897e894732ac22488cb178a1b5c2518be5175a2ed43a1800d00ea31fc66f4743887a2ee401e8433177a10440ca819319a62a2c2038ba1179a2f543ed84a50fba3f9c891845d09ae14e40b787431751128e36b88cb050a096c02484a319bf2e7407d8ba099772ec410e8bac9957064c548808b1955329e65d8417194d32ae0c98a91119643fc31b8bc4980708ac10f8c7a97cb089c1158bac91df2f141128c649197232c04c46438da2187c32148cb97ca31a44778c031196113c6554c0397ca31a46014cd3832e064c13c80ec980706440c991651302112c22785390776089c6088103199d2f96477819703262f947d18c0297cb23bc0c8819701f62f9401f8261019932fe2fc826503e9228e0c88193114532ae632821918f5232e46582270442313a465cc53043a31c2451c8a31196074444e48a3837e07244514c7f8906424258ec61f22b510c6218809494e709ac2528b1d14e531a60218284982b113c3234c0d8da217b43444bf38da217b488948ef8ac2156c04c88ef179306440c9897091df0f1486a915e91ab06540cb88d4905306540cb85cd0b9e009a353c44b01310a1612d8fac8107020c1428cd317e62f2465f805d0d4e32ac4778c69007a020c208828519a606440c9844919be08a4606808f10520a1466985b119fd30364778c6901060a14669844919be08a45e48cbf0c121a9c65585eb007a10441af855b0ef243d47f387931072443c82d81eb0c7213a422e82a90df61aac67984d70e0616c47f44bc981060a142198cd291df23bc0218bc9001a01248ba48ef850a334c04188ef17e7112c5e444a18bfa1282477c10522e62fca353c28519a610f4041c28519a6020c89886a7182a01dc0358cbf1792107460646a78d4e32ac1428cd311de03ec5f946a78326) (ReplayFast.packedGroup 6 0xa7c1bb501d83fa0cac6b34ff780da05ca7f8c01102e53f1e14787569753162c5d44fad801a083a7c8cd65043a36ca7b4c1731def0a7c08982d4969b12cc5c14b23964607f45a64edb86ca099a3a5c6790e9539c631986b89c2f15542b184929c23154c7384e0f80d6025267fc41d1e3531fe25b83fd094d19de0758c7e88e311c42da8ba4849704cc12546018cee1802679cfab01462ef2109c0790425334e37f82d88ff31fe43374ccf825e04cc0134cbf81721fc45d04cbb86760cf44d24ba58af619ac5d24cab89ee3b62651c167036d327e22c8bbc98ff03a40134a2f836e28bc0b94c6585ae0b6462bc04d03e92c1e3338b06989f0a7c013488d8b1e0e4c4468811034612842f48c03825e009a5f6c1a3179a069211dcfc504760dda5eac04920592f4602490bc979b011c0684bc5834a068c02390a8978308a400142a185420dda5dec1b71f5601cc0784bb9812211425dac01f02e52ec6054823c975b0aec1bb4ba9826e069a374c58b0dd12e9605d8ba189663da23e2c66b0f8908de11b9116973b0ec41bb4b6d80923b6a5a8c39311192c5633284c51f621eb2585c56309151eb633287ac8c030fa43004ab384ce08cc14b47c5817609223d8c7c50f612ac61c981a28d371a6c34e85d6947f1b7480e414f898e053a284c4130a1102f620c80bc9467182c8b5468f83224432298c41f0a6117a6007868e81ab17a406a4a2380ba38424d1c4af2201091619b82448407080c8a7491b8732383a485c119207923e603a8ef691df00f4891415580d20552475c5fd223d04ae01d812a919701b485c473d870a1cf2446c58b111922de2968e16916b013c48d42638092098a419c3d521b120860338832903f0eb46e9477586fe1dd2408c191104112860c9881e85870b0c25044558bf611523dbc0511f8d1dfe1c787b68ecb1644826473f80fa268a2f2c0510bc91c360d2903701a11ba60d181a501463ff2318c5a10eaa16ca30acfab152118461bf8cf68acf1a0c3a5455b8e323372178c07d085a14a44d142ef85e20d441774217842e06da288c59909be204428d44a1822a1ba222ac04f0a2110ae036902287f306540cb8c4e87cf1cfc1b8c5b10ead080e20e8423193d035615881ea8067020c01986d517b102f6034877e806702f45a88bc501060354006913b0066170c2dc8603040617743188bd108aa23ba101c0bd16a22f1404180d5001a44ec5de80330b8e232c101837117822c2c5e6862117aa33cc5ec420380aa180c3cf87dd106e4204200863907f22f3425286931742080c03a8bb081ab02f45de80330b722d445e28083032a0d7c1b68197226a03541f3914f082a4084025804f08fa315c5ce8ba5228610ac5e843e78066035405e8bbd07ce180c46583710f3e1f74840840107f23f645e684a517410fe6312862117622f5438787d486e300cc2e185b916a22f140418fe70f26334c65f868881ab2f0405e8bbd16a22f1420c83e7006644d406a837087cf01a40318615176103560cb8193093612745e680d517410dc601480bd177a00cc2e185b90c062d445e288cb0106064484087dd1fce1e4c65f868908ba30445dc8c57009e0fac1f685e103d62e94519812916d909967f38c1081ab0a0407b40bd806602f43118bcd06ce189c5ea862b17620dc41b6807700f62e841438ba9063609ac1758b16817b3eb4019862306ce189c5ea862b06da2ea418d80bd1fb22e8205ecbb105d62f341b88367032603641358287199d00ce5a88bc518fe2f34132841100662ee46518ff707960b7c5d08749175202f45d681db007a0f9c1fc80d5054e14a43b28bd481ab017c5a88bc50c0a232c0418191032e003403e90c717622e94135811104061e7c3c98767197e027c5ce848301a90fe61328b5100663fdc5e28ca30e922ea420882df174231fc5e688cb06e20d9c1b68bb507f201f45d88287062209ac55943f9976a00cc1328b511fee2f1420882a70a521c845ea43e797a200cc5dc80bd175a00f4132841116a22f146518ff705be2e843a48ba900be177c63f8bcd0c0a232c0ca819107ce12842ad83f90275156e1ea82a9027207ac308879117621a9438644a1832a064409e83f9801a0fe21f3cbd1175a2ee41af855b06da159c5d2851305ba07ce27b82b1157902f6132841116a22f140198ca31fee0b7c5d08bb90e922ea402f85df0796232c04181910ab6159c12d84a117a207cc8a88285181a2e942898029173a13dc088809f1562282c475800b017a1f3c1f341f38942020c12d85f906be0db45f682d903e51286041825b0bf209945a880331fee2f1465187491752104463f8bcd0c0a232c1b3836d05a62e9425082a70a2a14a488f8bb5062a41848c78bb08ecb2d445e288b5010512861328b5100663fdc5e28ca30e922ea420882df174231fc5e6837106ce0db4006807d09422ec41438bb5062209ac1718633162900ce132841116a22f140ca8197006617842ee8bad17a243e4810403384ca10445a88bc500662f443b28bc108322ef487c9006916b1c845ec8c0317691d96041803317a217dc8a4403384ca10440418765173a0f6c5a88bc506be0db4378803318ae013c0288ba508570b7415886330322066c51143f9854e1c7465d403384ca10440418765173a0f4c5a88bc518fe2f3430288cb227621a42158bc10d6214345d2803317ca))) (q (q (ReplayFast.packedGroup 6 0x1c7464c51ed997a32a420b8bc6a3d7177c2ee8cb0a3d31254266879688bf0e3c22f4d5780de355a8f3c5ad090147961c6819ea3c71b6c3ac4cef8c1633ba8f0c1b71521477e2d083ad036d462e01885e3221d430616690c0a0fb0aac1568e729f1709643db4bd584b22f52797c61720f907b601e81ec9dcf08646b54ec788ce090c57c4ebd9d7a357c6bf82191add3af67638225043e3af2763cec704363bba5a6cf2f1dd2086478348158032462a39cc3ad1699117e3a98740869f1bdc2bd872b09be16547c58823104a201c7d284f90e721cd41a7845f1029216e1c787510e95204e409885a9647187487147a79b6e1bf477346d396461e9a28ec59b0a390f9e36983e6835b0e940d644e5871a436206ac03901a90a9615284e4a3bb00bc001465580e61952863c1910596431c16241c1838222740e78876838307040e38870a39f14ac8e751bb87aa07848dd51db870a1ce28ecc01f0279475e1ac8314840b078410251d58a160b6269ac10b020634d28e9cda701fe38fa8e8c0792171473e03d82a6a39b005c00680cca39718ac2eb51c98452086c77d51c7822e04f28e2c5910cc1470e22883d307d2175a5d4c39317512e760c98b9ca383125412c848ea37f333c0d151bd892a123a8ddc62b222946be1f183f10f1217ec16d51a38b223f74051870ca2c331942e286fea26f17bc2f982d69ddb075c0e989729d8b17c48bb4ebb859e44da75ac2a10dfd27f62c7848a842f18a44fe821693eb02e44fa42c18bf20b0222ac45505ad35760388d57808602524fcc0bb016e27e25d6c0431c1d0b161628bac9337266c194899c9aab357475a8d57043a08a46aa4eb59aba08ac1108d549aaf355c1118eb49abb357475d8219044a355275dceed043635f26aecec51d76087c6ae515b8bf61bfa8a7c36b06ba0b72273c5c509cd42fe0398075217d313e1c981911f8a313c1bb50af8b8a16e437f4cd3a29e334a5dac017176906b62cd81510359424e2e885bf0e093cb63b28f2d1ef1414e3db878f21ae123a5c4d0d709de067a59cc5fd0e012cce5998b8916712cce37c8b3298a700c4629458b8b160692076d1af01da175a716ce2d0212042c68b4fa7820a3692716cdd9020a35ea710c06b22b603ba706c03f2125328e00791608123010c04840ed98f6008c0764b23a0a608ac8d147a79c1a38b4114905285733884706821d1c5908b61168ca3123608b46518b0f13da3f74058901f023e3de432f87650de20e6c0ea81c316c22a9c86c831d22022bd415c8b3a845b08b485745678e6a3e9c70e422d972a2e5c65185671f3a2dfc332857b098a0a241c689ed03862a9c86c831d15ea021c31a8e1d162a212c42683831f4a1e9c59d8735045a2d441a08b228acf2e5c5ca8b0f0cce328c1c689ed03862a9c1498b8523022bd425e80870ace3f846dc84831b51328e52581cd13d90ae60f3838105712d362d18ca28acf1a2c2b38b4d09ae36828dcc21d1b3d158e277856296671bdc5994699a0360f1a2a8c5510f1e1a628dbc6670ee946d602590a88dd7189c3754c9f8aba327a8bdc44b23212c36007801f02812c1e80f90370281159e2b38665160d159e8bd8b0c87330e642b351b387320dda8d8c5f90d0946be010801b01d9153600f801901e10d5e13784a90f6615341ab4b898df62e2215ac29b05691bbe21b809289cb139437751ad8b92173c34f478d803e0044067415b803e033a0abc6fd0aee049c3c6400782b6001c0ab5021a0422c928d5c2a3062946a630e85d6a04340845ca511f8762447a8d3c281052932fe65f8866a347089470a51a18b721c028cfc11903c938661148f2a80a3014470c519d8bde1c028cdc01100320242860c049218146661ca9101078d465e5a9870f172503e66ec8d7b01f238aa7f8d1891fe203428cac5e103d509261bd8248a327423c03b806b08a1462e006813c969b2dd45a68b7ca313005c00680d0a30f1c5479a5185807e3f328c0c3b32301158e2c484930ac6144a8c1c045091d460683680eb00da06ca8bec41111dd35d61108d74a2f719ac5be47378472030462d424184821cda8bcc1651be545d62fa86868e2f18a438b517380d6423a8b7c5f90d0d45163989144a2d717b432091658b861a1a8b1c16502be009a150c72f054113862c484e0a2c30034078515f96a62bd40fe8b24a2b7003c0485101a2021d928abc851007e005c06651518de61d8a125c58f0726092a601c6e70c921bfa2f4cb51072606442c788110bd2300a35ac69301c21ad2601cc031561453e16a85fd05b1452603d8172973b0a745ce5143870a33da89dc0bb0cd6091a89bc58d0cf21982899c5590ad2122a891c579224544c623088eea247049428050cd875a3eaa39ec3850e7a43343e2511f8b4605a40dd51138c4e1c4a28ec70f09be054428e4d6d8c521c4a6aacd671aaa089c6b6510d820e34aa880c2cf203d2b4e1c8901f059e2b4a65dce1f10a201bc18d4ad38b223f741308660939b32ec569833f139943de2e385cd0d3d43661d683c6a197005c10750c78ab22ac26c9c4151b2542fe14e831088df13142375091836e01cc7d55087872204cc062819ea0db02444288041033d418683187349f233e446ba50539a4e34ac1138d2ea09f3274676822718dd2c8e37b8b22a09b186c389504980d642b281ec4e70ad940863498b84853f) (ReplayFast.packedGroup 6 0x1aac90e8d1083f72ce436c80b50cb207ec5c88b8f185d2e4665485e70fca31f4034861703ba0f342ac872d0aca047c27b812b0a261f3c352905924da3cbc3d286210a2a338c38a82e1040e1a548a88b9083f71f940fd86df19112e3e36f926a8fcb1cbc314913c83f71aac36f81fb167247ac30480b50ab215949358513242a3cbc28a871505c249bc3ea82230d9e1f9491e8fe7106e496c225853e8fcb1a9c5dd46cf8d4e2e9a32ccb390db202d4398872f0ab2159490e926b0a262e3c30492710e221c4c28a852d05c20c0461280690d9e3cbc35087e504d21962612cc75184a30e409580671f7549c690e8629191218843148b39016a1b6490e926b0ab215942898b8f0d9e0b8438a8515242a3cba367cb39243a49bc03480b50d9e3b4490ad2150fb949be90a879e8d9f01a459c91eb0c12487405a820724de1b3c41b92159fce4852937c6931a111b3e92d844b0d9e34225c7cca9185e04ac27b87cf0d4a416493686030c52188463e8ce300d23cbc3d28515171e1c52936c72f0e221c4c28a83011e5e31f2935c6d9016a1cbc89382cb09de17642dc85f9068e1c4418085150d4e49ac6548bc719c231f40188f2f0fba3f9c12c905b08ce2fc2935cbdb1912088c761525ba4b618e25c7c2e1040e1a4c5c7526995be2b6c37e8abaa4bb010c1659255a3360502929d2550db2494c92e52678896499692f91e0a4ab497436c86df24a9498e9098ca8a4c3112c6ab525da43a4972841c7312105497e021844b20a1497636c925519d9496e5ed92598446322292ac709225e2ce490152159a1e32dc91e8c36a24f013489351538896025a897cced16e71c7468746d988921b62565c21f22a51b6636e912f09a91b3e5b8869316e513663ab8bda816b104405a84d90d9e0f8c56592150db2483a90ad2150836105c65252159786104c5dd4acb816a104436783e3159613645df8ca1084232e4908c6d919991b3e26c841124221edc32382590d9d484689784d88db316c436c412d8c3204b2897cbd10ad215649138bd509251b6639686d897a315a42ac848d181a122a36cc6d90ead1b3e2b4855917a21edc24686cf09252f462b485590cfa1b7424844d989b202d456591ed178e32f420d8cd1225e48524c0c71d17ad136656580b50a8610441f1906709b226042d88bda930310742d88ccc8a8748445df84151775136656580b520ce104492a8543051e13622a1cacb016a419c2b4855f06d215643db8543244e124c5e88fab1301150e20883610ab2068c5c481370a8549561b0855f06d215640ef897b03463e740d2881101822e240fa812f0b7e009c848898ca0cf419c5e1841d1971493e92b83e2962f32f4654841319a12b2e2088acb1aba2c5a565cacb241610449278ca907c6495492bc5690ab22f947c58490a4ab493c90583718e5a0dc4676524f9596109490fc72d247247d492787210e3a487c59c8cd906e2343a927c55f07aa077c2ac87310ad20dd42ff86eb0e5a336c1b88d10a4731cbc90992391965484e390871d19162ce4658466f8c9a1ab43374b1783be2b2c5dd85ff0abe0f542ac87310ad20dd43758bd724162f1c20884950a161c745e94acb962e108c0ef924f2396104420f8d5d17661cbc39883d50bae188c5e7855f0ab215a41ba86eb17ae2f0c1b4836f0e9a2eac18d82eb242618dc56586df17b5493e58b841f084610442db8d5d178542163918c8e8b6f17f42fc85b90bbe0f2c16f908500aa01ec03e807117562ecc5e58bd31746182c9288bcf0c9a09ac2db924da47e2f5a2dbc1dd0dca0bac2db86598cb2081a58bd20b162e2f1c2088d5ca417077c2f991a8962f10842088cd1249a48fc674874d187e493c8c78c7d05d6494458b83db06e615a41b4855924a6482c26a84930092096485e90c7068d494e36f8ceca4a31cc431186cb0d3d2c5e6098c7d06e60da4671828704d62c5a927d23f06d20dbc801831aa49b10443a6924b99260da41b78c3f225231f4188821f05c62b32894d18f22521cfa924c6c71999491e02c818309e532ae6498c8b1932309c3598caaa48b00c482f51cb8e621cbc1ea91caa3ab125428691d4a48714b4920c72f22b1321e59c8c85247e1c74643523f8e5e48e2889c72f222548f620a812aa4772ce45e952398c4e14a438852378bbe108c8a652358e3a0282919c4231949341e38e8d0696731cbc3968b38a46301cc811522f8e5e1cb4664871d198e2ce61668b38a45b1afc9054ec38e5e1c44389851505c23b0c797522b8a5a1c428d4c7310e5e0f548d452298092096485452278dae482a912c18909e5488e398856906ea157c2ac8cb319420f5437543718dbe0dc2910c72f0e5a1bfa90fc72d0e3a326428590aea43b1cb41b8521b88ce416a90cc50b0dfd485e12c9215820a2fc2905c7310e5a482a83fc73120fd484e398872d0d561ab45e5920b84b645ba279c42309e51e6e1ea87310e5e077c2eb85fd24261e6c90552138e5e1e6c6745211883a108c650520f996e105c5ed504d8e5e4132906c50f0dfd47be8f78c9b24171c8c68551ef8e4247ba904ccdb240f1c8464752058e42322a901cc9d0e423442900c52b063147fe8ff8419083e32828ffccb9082a32928fec5fd0dfd47ee646806918e547e62dc8710a3ef188435451f58e621cbc0ef83d30bfe175a8f9c7211a0d47c63918cf4a3df)) (q (ReplayFast.packedGroup 6 0x176c0048ca50e621cbc0ef86cf0bae18a43108c75017a32ba367c00903f632945e883e711cd192e65287310e5e23942eb8619195e126c56c455b801207ec2f98ca517a22bac1f3c46516da2fa21efcca50e621cbc31d8cb70bae1b04657849b11d107ee0048bd107be156c1f385f307be178c0fd803b00122f4405a81df0c964884274910f16721f3c3ec8c8f20b21df43678bc30086113c8288ff3187a208466d46cf80ba30e2325c11f0e621cbc2ac872d0aca144c66c8ba709ee203c57888ed0cca175c31d8aee87cf0f7c0fd803b023e00245e880b50ab21cb42b283e70bfa144c32586090d86336427b8af115ca199476c46c3a0be3f6c36c464b99a2339c23084f715c90f9e1ef800917a20f9c2ad8cd087cf0f9c1ef800917a2192c23086b315cd192e1ef800917a22db45f7846715d50f9e1ef85e303f600ec00480b50e5e1cb4355864b0c1218e476c883709d213dc7f3905f07cd192e35583df0bc607ec01d800917a20fec05a8cd119da118456b905b08a21f4c021883f03ea08fc81286c919c50f7e0fd800917a202d4398872f0e5a0f7c66a85f90d0a1aac3618cd10c123b6427484f707cf1bfc66c43df83f600245e880b507ce1b3c42f83df0dea13dc56d88ed0c961ddc670464b8e621cbc39681df181a17e45f885d70c761a121efc46315ca13dc67a864b07be339a42fc00917a20f9c36781fb0c12217c231853115ca1ac427b8d03245a33d242fc1fb00122f441f386cf0c1202d437a84f715ca131476c46cf8e5e1cb48fe43e780122f4405a8aeb15c214ec57a84af15d907ee1f3810907ce07ec0048bd10ab61b3a36cc6090d663b3a367c6cf224e0b2c2fc84ef04b22fd2367ce430dea1b6442f8c0d0d9d217e64a872319c11bd667a8c0d17f11b6602686d90ab7118457543e787ce00245e880b503be156c66885f31862335437a846716da2fba37ac7310e5e1cb456b88e70a76175c66e863b0ead156e0fd8e43001233641f38bd1016a1bd466a855b17de20c645b8a068ab7119c56b853b0ab6337439183c5191d0f9e0fd8e4300122f441fd80b50e5a0f9c66c885f184a2fbc4188451173520c67218cd90e5a30c44188cd4986317cc613c7310e5a1b0c3424c25801230345038cd4974f1cb45cdcadb15d31bdc56f4a0780122f441fd80b50e5a2db412c85f308a22b7c56b866b155d217e1f3800917a2217c5f788b784b205d242fc3e700122f440fd86f519aa390c66c872d1063119c407cae90dee2b923f1c03724351bd67218cd90e621cb42fc8685224e323c361872319a11b0e3668cdc87cf07ec1f3846108c61bd436147e18d9a2fea3bbc5f30e4b2db45fa46f5809a1b662f98b6d050a2fd2361c46308c2390c36186cf1c86303464a91f119c11b3e5f38bf90e462fc2361ce4300120fec05a872d224e0b2c2fc8cf524d2497422846a789be43147da464b9a06100624d8ae287cf00241f341fb801230b40fd83e797a22baa0fdc46108c630c46068be0805b186c7614009801200b40fd8b8f0e463272157c0b50abe0da49328bda80cf02d42af836924cd002692986d919d232a401681fb016a1cbc2af836906de0abc2dc85f90e221c4c67085150a5a0b8461f831100122f1c22591e08013002467186cb2105002664981830062019c2f383cd016a183c32684010fba1f843f18fe721ba443c0ac80090dea206a157d2530db233a40fd8ca9005a1cc439782af009a07d41f3862918f6454c90b8bc687cf324c05a8c7d07ce1a9c5e343e780d200c410f8ec30c42338c42f8c1307ce1ddc8a543e78d4a416441887d51e5e30fc170851524610abe6498ca90de21cc439783610ab20dbc2b281df05b2144c61781f7055e13dc00a8043157a175c5e38629043e31f2016c1fb24a61b6405a872f06d21cb41b7802d1952324c6738ce90bfa390c61786ff007613a41f38ce10bc6443c3e790590c961b0c63e821f1e5e2f1c28a8fba8d871cb42fe872f0dfe02d439881df0c5249045d385d70a6e0624440464b805a1b64673872d0bfa494c1f38ce11c8632a42b483610ab22db45f88493034e119c5748a070e4a1b0c32543e787ce33b2016c02d0bbe176c8f58cad07ce32da016c1fb24a602d4394855f06d2309c41b883510723f9c82c90f5005a32645cd8cb1184a1b3c9338bd28d9f1824018914d248e44fc511905b09be16642298575101d00b60fd80b51c8622dc3678c8b18522b842258bbb00ba00b461cc189011d1b3e72185fd016a1cbc39686ff09d2443c91b803b0d9d309e30481fb016a1cbc2af83690e5a30e42fe8e43116e18e4355921d0dfe13a465b8c9d186e00ec88787d90efa309c9338bda984f017491248b79c8617f430481fb24a602d4397872d190a326c6458c2700761bfc274910f0f9e416489e88b7248230ec28a8067080144f630483fb016a0da41b791fb18e610041118515176e3eee38a925f0621321605a855f06d208ac1108ba724ce2eca5d3ce430bfa02d4398872f0e5a077c9308bd7174e22dc31486ff24822eac2eb853702fa220261cc0b519323eec612c22b04422f4c9308c8483f7494c36c80b5167207ec6738d0b0c1247ac3f28c85187220d46128fbb8c721aac90e8d0e98731f9464280690c121a9482c84010a2a1c5417087d5184b088c3538bd283f7494c0fd8b919a222e3e36f921c8cb3) (ReplayFast.packedGroup 6 0x2f9c22e92290c2916de30286ad0bb602d441b8639146608ac2db8c7288cf0dd42ed80b5176e119c41b86390e461c846428bd288cf2eec1ba85db016a3f9c3f18b9f08ce2db2279c057025648fc5c8412b967218bc5c7912e80af198c1ba86ad0bb6002405a8ca1177e015c0958fe7106e28cc63b87e5245d04ae05a87e317d6096486090d7198e0b2c0958c2a80af00c430286ad0bb602d4646822b1d9e20dc41c8fe721ea1f8c6088beb08ba48a46058057031613ca331c009050a112c325c0430d2202d41b9855f06d2355c707809518ee302c143806d04d62c640dd80df14e116de315807d0866401a233c4330b6d0fee8458cc287bf33d438e923f01410dd69138b8f1a010a1621b8d5c813b484c911409b801232e49058cd1006e002465c920b19a20f54398856906ea157c2ac81df0bfa1bac59c9208806f336438e923f19b500260048bd1013a0f7c01b83fb19a2026c66c8407050a119c5f7804921ae07d432582cb185a48f43e79059016a48a460787db19ae3f3c3648cdc8c97323c11588b71785119e0048bd1013a0f7c01b83fb19a2026c66c8407050a335430483cd016a119c27782cb2109119e2ef87e32032119c66c85590e5a1594616851309ee2c1449d8b7b0cc61bcc40d4285847e0f7c004803707f633442ef80b519aa0a1466b864d0d5a09645f7846708031fe43f14285806e0024142825917dd0a1601b800907f6334404e87310ab631e41118bc3050a03ec607409b8bbe02d439885fd080e2db466a8bef08ce1f8c3e9883f080208fc3378cd70ab631e41118221013510062fe81f511d6010c647822b1785026e5e1809b191d0fee004803717a217cc61385f3006e0f7c00480b50e621cbc0ef8cd507f6335c307864d0802175c30d861f19b631e43258bd517dd192e0ee85e3079a1f8c3e790590ec61c2c7974401806e002466a83df0be62f445b68bef08ce25121fdc03700120fec3608cdc87f71cc484540378e6200dc1fd86190d8a1a7a1fdc03707be0fec2308463080202740048bd1016a1cc420386c90ab633845fa8c8104b22db4914822121ae17f460b8c95059648540fd440180122f441f08bf51f9e2db21fdc03707be00245e8864b07f60f84670907b210631f42f180b518263f3c4178b6d0fba2fc47f387e287f7192c0048bd107f602d435e8b6708a2010c422800907f602d43258bd10d7a2d9c2288043006e1cb407a8fcf16ee2db40fa849d05122f7c3ac84008d7b00dc325908300122f441f0809d0e5a1acc6408d0104422ff464a464b806e1b243258037013a00245e887310ab633b408186bd24522f8c1118285173d1af61b9836918022f7c1108259180a435c86380d28c971aac01b86c919da100639880370ab60f7c07e8eb91fce20dc200455b84f61894354440187be177c30480b518420a1492d42bf97a2101a01bc00917a200dc15f840719e10afe15f803700120f7c5e880b508c210042ad86db1a11156e1fd845116d5100601b85690abe15642b282850206306215fc037057e338c2f98b6d17ee10040838bce880317cc5b68bf70ad2157c2ac8565080203f460c4401889e2eb215fc3df006e00245e883e119e211841fd80b50c5e1acc5bb8b67093a11441428c1a806f00241ef8bd1093600dc15f840107c233843588b7700122f441ef83fb006e126c15f80b508020f8467086b116de114423188b717e90f86398872d23610afe0048bd1080e1aac0048bd107be0fec01b849b016a1cb437082bf0b722db41f08ce117ea118c75c8b650fa611444018043099607d42d283e7851e1d6a1f0c49b07be00245e883e0857f126c1ef800917a20afc1f0c46116f10afe24d83df00122f441fd80b519c20f845fa84631d722d943e7845120b207ec3d28c17057e32021f0c00917a2012412c90a90206305a01bc49b0e621cbc0ef85f3006e25442eb40378be6126c05a87310e5e1cb430f83e70d0a100464087a50fba3f9c5b68bf5006e118c1f0905b09d2179c37f8cf4880311843578b7687cf17cc05a87310e5e077c355840108c2118c3928c0d0fc10f7e0048bd10e621cb41ef8ca90be60f9c65686850d9a32da1f3c3df19520024652873107ce1aac357908b195d0f9e0048ca50ab632bc24d83e68ab70f7c65485f3001232945e887310e5e077c30c85d70ab62fa423286c5127d156e1ef8bd519510f9e1ef8ca90be600246528bd1016a1cc439781df07ce10065bb8b65127218ec2eb43df8012329404e8bd107be30249098cb301fa2fa45b685fd19621c8c64584010fca2eec1118c74880f1cc439685f904b61a32200c36106d232dc1e28719116e374c1ff897087bf02741ef8c8b04560a145dd43df813a0a145dd822318ea01d420386d8850b010c42241fb80c61274768409d83f602745f48c0d195a00245e88830813b07ec1ef8ca9013a30a40268009194a2f441428cad08ca1acc5738cb70d92100465743df83f600245e880b50e621cb40ef85f30ab6192c65683df0d09027600481fb194a2f4439883610ab21cb408f809d195a30342fc868517d2069c35e8caf0936066c50446bd8d7a32da04ec0b515c207ec2ad8ca90c1202d40048ca507f6114436785b90bfa1bd4659809d1d8631d204eccb11952047c04e872319551bd60fd855b24c51b3e2ad81fb19521b3c36cd21319651b3e0fd855b1952))))) (q (q (q (ReplayFast.packedGroup 6 0x22fa200c0150046033c2008665119a06fc455440791c2037448344019bea03ec72243fb91ae06fc45d43e792de0f9c49f866b11f90f9e332866711ed0f8e1d68f9a87c31cb43ac43df8b4215b20e0c1c1111d0dd61d98faa86e3160c88243018936254217cc4231b250b361d981b6857f16bc2d58fb685070be414142af8b72170c3444215824e048c505412d957a280c0928998811f0164047412b8bc218e2047c02f0306089404740b5871a1ba2040c03d221d019e2c2845e80130024028836106de019c096843d23a9019e040800923ea014416680b50c52019c8348009171e47d405a86291a2204ac033c00923ea02d430f8066816b08540048051059a0abc03382bf087a2e3c05a82d181322f6a05ac009042a0abc033808123ea0f6c05a921f0c5902d60048051059a08541578067057e2e3c64482af00ce1b2c004843d016a088c56e812b0cb10afe0409068855f002422190ff249d019e0048f8b010233445f88067020a2f1a10ac009010247d430d821506e2334210ac00917ca47d43108627025a2e3c6448d0903ba002421e83e300a20b348fa86030f6e08fc10a8009087a02d43968adf04460aba10ac45d199a343c68083cd0bba19343379151107904b60048f8b010201443db872d249e495c3cb853b025a1d5c66e4081801212ac0408445249d020604080091f162f945e5810717e9026e24e849b1835020600484ab24ae1e5c927853b001212ac040924f042a1cb422284d8810312ac00491f50e5a0204221809b0c4a08547c592570f2e14ec3ab82d1057e496467642d18d6633b215fcae708ca2fea10ac009010212ac10a853b24ae1e5a10ac0090956495c00487b700a21e5c7c5812d97520a3c4bd409b8012020421684430cbe12ac3db872d1f16495c3cb853b025a026c1f386e0825b1acc3578ce281371cb43ab8bfb013611945bb409b9a12126c66640818956493c0044057977a2a42004c0b503be015c2558bd1013600249058081025a0bcc315807d239617642fe8a8b04f23fec29482152472118415f82d11a06127c60e42d185a2127c68342d18e3a307a15fcae3010e276a10acca919ce338c6098ce9079600c4230905b0c9a183424f86e5203224d440d412d825a0024905809b00ae12ac5e88101020e304c9148bf0825b04b491c8008825b015c04086b30012026c05a92451fce20dc519812d0456321c639412d816a026c04080570d6649147f38837146611842558bd115ce3b3c3028c890d92320a040c21500ae0204656846317ea026c2558bd1020248a460b40818012482c02b84ab17a204b402b84ab17a22bac004809b00ae12ac5e8822b080e325459c83de8013015c2558bd1001202042038cc08103002465082bf197a177c02b84ab0136020422883cb17a202d4398872d08c249145b4892515ae1f3c1158223191a31dc59c855b198e330c326860522a10afe04d8009194200c402b84ab17a202d40ef85f3057e33042f1846120b61f4c41f8301047e0dd466182d10d5641721bac6af20490c060048ca100ae0afc6608461013600c405a85e320b61f3c35285f307961cc439781df093240b400a85d70c36187c2798cc918ee331c56582cd19190b46398872f0c32175c49f86c119990afe004920b00ae12ac5e883e10d9a333204dc09b0012482c5df82d1047e32842f9805709562f4405a873103be101c5b68cc117d6178c23087e30fa620fc15f86ab0d5e0fea15fc7310e5e409466186190d8a24fc2eb409b80ae002404d8bbf057e04245f542bf80ae12ac5e888b6850b127c605421580ae12ac15f409b80ae12ac5e8809b042a101c5e54215808602d42af8369087641448f0412d880e338204dc09b008601c421d80968137026c1ea87310e5e077c5e38bcf0c46175c2fe809d97a61c74926409b80ae1934357809b178e2eec2ed860508c202745cf85311d721f3c3e9883f0cda03f45d1812d176609e4179412d97760f2c0ee82210ec62edc379923a813b015c5dd84610d2212ac5e8837306d22db491485b90bfa2e8c5e9849f013a3fec03e8bb3050e2c6a04ec5291301026e04d812d008607d412c800903be027402181f5047e176c038805708c219bc42090191d72417c01d8e1b17c104b602180570d5e193405a8ca90bc6118404d81f516da08fc2008bf0813701c42dc821480af002404d8057060204b465e8285178d04b62f9920b177e1134096864b19850c0602b809b00120c041ba8cbc89e7180c30c861b0c3e330c6648c770c9a1b940ee876286eb0024908430180ae026c905837509e6324c10f830118f913ce04d920b00ae33b4233c72d0dbe2ff21bac09b016a119a180c62b08661d2492540578136002402b8301194232bc83f86c7196d0c0602b809b06021cc41ba8285179e188c34f86c717b50dd60048067177d0c0602b809b060200246619249243a3332180c05701360dd405a84f31672494468183010d56487468443018e5a0c046418223146620dc7f3843315d2462a180d18f0602341a279c05701364944219862f016a0da41b78c97045613cc3a491290622310456282e70f3513ce31391f288cf10cc5704057813613cc02b86630c0a0dd435685db016a1cb423385b71fce10cc35e822b15be2b7436f921f00621f8c608866b155e09645fd46bd86ea176c05a855f06d2322c01887e31822) (q (ReplayFast.packedGroup 6 0x15a41b0855907ee190c6108d0104ce124424f824308ca2c0a1ecc00918de0f6464e822504322f6c64480411f990f6600a800918de1cc4397809917b608a410d8ced19120784204861f0bae17c41ebd119196e157c1b48cdd084247821eacd0119ba002463783730ad20d842ac849117f6099c232824316010f4e1b5835d05a90dc634585f709190d9e6bc8d7d083235ea10ac215133a0ccc4cc421586720cf455c412d842a04b2180c01121d10afe37b8f8e840b20243f74015802a248c0ea889a8407407c782876482ef15642af85b281ef154c5de40978cbe268a02bc3a900ad02061a0902880af0d0488840339f22086c1148f02804b242c1bb40238456089c6b24015802a25840eb889a803b157c1b48614802b16dc2e685bf07aa00cc3aa87530b5e16ac2d880150d0e0dc41f380831f6e3304678830119a9005601985ab00460ef41448bbd002a0afc0c883d8802b0a2400e8025002a008c10280330b8e16fc3aa86410ea617342d785b10bba1a141e2838b06e6002413380cf20da00241ea83d31aaa150c22888e4806700cc2d685870b06161400e80230102015c14680f1103e0f62040c033010216142c085bf0ba21bfc2e3828f071619041e383a90e261b3a040c0330b0e160c2c285cd0b7e007401183b901020a3c144868513ee1132040c3b9006616b42c385830b0a00740118057051a27dc1ec40578b9a16fc3468023002a033c1f38df502123dea019c0570efe171c2df9169003a00cc1ea801507a62ee4040859f012e1b042e385d10e2200cc02b83df003a0054548809507a61a54348841b082610646c640978066015c033838f07be171c00e801507520f1c1a090930a762a4487880970d51024e20c84251b1102062d9803380ae1dfc32f8067071e0f7c39680f70b7e17442d48fb706ce0f1c4be8025003a00cc29c844b02de0f5c6118870806743fc00e80151522024c1ea83d30066080c653405781020fec2698057003a005404a405781020fec07b8023002a134406785a909a6007402b84f31f6d015e011836902ee0a3402b43fb810218c407b83d987ae21c40e1889c87af07340df887687931294607417787aa0f4c87f8542810303dc2e385bf003a00542e881770b52020437f853b0c7e024c1e488a7039a22021e4c3d507a6150c3628fb682ef03dc2e685bf0b66157c2d083fb02ee1a14200417787f616dc2e685bf06e21a1c24c845f097a3df207bc5cd0b7e0e340d183d707b203dc26c868481ef101c1e4859f004a0f7c00e85bf0ba2019c4be8f8d075205dc2e3871b01ed101e2e685bf0ba20eac1448f8d0d0e25f403343d9871a068c24b85bf002a174401183d907ae25a4011801d01e2207c4838951080e1a4c2db8e4887b30eac1448f8d01a225f41ec837087af0a3c1eb40f78d8200742e38fff004603dc2db83d51f263db47598e4d14e63c221ebc1910cc63edc2d48497002a008c06885a1071a068c1eb8a3f0ba91aa61e986bc8bab005424b802301a217542e685c707aa00742e883d310a2470c3724663892e0054011855f051e16cc26880d08b6f17342e390f70d521b2c4b085b70b0e1bd437587330e16198c040470b8d9243da37ac89b0d9625842d08923038a2382379c57709be049c3d346eb92de1b2c4b085b70b0e43dc0118dc107361d3c3a58bec87b316a4040c08107b11b9635e8a908b6f43dc37285b68db3483416a46cba1ee076449186d9128a1b2c00a80230d920a3c48080d1098602ec6f446e58b9a171c354c28d0d511b6687b83d707a61b6436586bf13f91b2e36590f68db3074c46246cf8d9e1b647c4871f1e551b6638e87231e691b3e7998f950e423e1a363c7650a1e407a362c20319d51b06489870f12b51af634890e71e91150e2a191ec8d230f541e986911e86105434fc41d1b151a561ea83d31e7e366c2118f648d230f541e98f3705f23d5a33dc5a719f2209233cc6791ef119b61a083c68cc716fc2e8870116a21bfa32cc7012165192e37d8fb48c4716441cd8f790e9619ec38646198ea219ec80b46138c6a3c9a306c39b034d0b661c482d88bfb1eb433288670fe211b22f3c75d0459178e1bf876c87931cb40c885911f6d0b6614e834105b1070614e834107520c42040c0811f6e0f4c65a83d5199606440c9801d002a07041e4853b1522105c0498bd887930f4c65a81910326009400a813d186a13dc46988b3037a222a040c0810e5a1bdc4b7408192ae0f4c65b800918de00f42f383d5199a0d841b785c7004a00742e883c905520b5c2f184110a6e020438887cf0fb2344482c876b104207ac626912f02e60bfc2278c8904362f6a2f1c5e312650f26487800918de076c1e98cb70bce0f5466685cd0b8e0f24012801d0ba20ab464e85fd082214dc04087110f9e406468886a520b2184c3728821103631340b982ff05c2322403482070f4a09a434a86a91a1117f639685e30df224ba2f1c3d5199a0f4c00e80150126483a1ecc3d707b23434687856c8bbb17342df83d707a6122c24682610d0d16de49181d111890f7e2c2872d07ae0f641ef445f88be254224cc499115d03ee07d80ff1a41156e69881051b8913ce7ec8bdd19bd13667ce8686893306fc467445f8d26117c144890687bf064c1ef445f92460f5c1ec88a3039215b42d088e0889b0fec200c01d004603bc20088db037e) (ReplayFast.packedGroup 6 0x1cb42fd921881370f1436483e0811f001c04786c92105023e016808f2006026c6688ce301b632f204dc02d2006023c004809b000632e466b8ae104522f0c0a683c916e1026e0169003011e05540cd81ab11f2026c5b841ab96e2126c5e7810717ed066e00485690abe15642b28bbf18b208a4570415596e2053404d828519850536037830d10a9036e24d8b70811f023c80180d5a3fe2c5a047d00300fa01147e6407da0ce33445e3841b197900e637d81ea805b39d4003c02d00fa00e46768007001231bc04c8bdb0436322420483d6805b01f401c8ced005a0024637855f0ab215942f88ff32212187c644821b17b643b487f854080fb00e4676802d199a2b8404785f10abe15947f98d1100fa3134299851915e5023e65b8413011d01f68768bdb0836023a02ac61b0e2100e604c8bdb007200b40a68ccc80730024637822905a100b60048c6f00720154676821d0059015601c83d9186e002463783610ab20dbc2b2861d21e2343c16e82b1221232dc28984f7166d00e603e803922ce33b201cc07d247e344431780d5007233742128bdb221644ba01cc07d001231bc2f08055186e00e43ca883f247e34449288d0902aa11fc06d8bfa82ab18bc21a912e81b7002463785e108ba11f468082430cdd01560048c6f0bc201f42b48559116a14342fb87891a02117402a8bfb0922090c0f48795107e19bc9288d0880ab01f42868789116a16e406a847f19ba109402a40d58abe0da406d91e08073002463780390e5e1cb40f580d50552273c68740db80fa48fc688852b1daa2dca03ec07d01b605543a68c4c82ab157c1b4814523c1036e66e809917b601f465b923f1a221cc439680db17f6066c56b84611a0209843468bf302a9066e03e809917b6036c5fd800918de32dc2f5803d247e344439885690ab21cb422e848b04c22fcc6768607219e1c7435591751a1d05562fa912e81b7041c66e407d996e01f4676842305a101f665b807d17b61084047d0ff19b901f630e8cb7001231bc1b0855906de1594038919121e230dc16e8d0f0a2607ca02ac40b17b500b68018c88800f001c64e802d209a344438f82ab1a1d00b664e80090e5e0d84396836f19da1c8c9018d0f0e26300c2dc81aa800f01540168ccd0e7e001c67685292405001e02a802d199a18ac003836906de40c48e78314805b005402a81e10e621cbc0168ced0c3e036c2eb402d993a0024637802d17b60894017841d0bc201f4626808f0ef21e4c0cd81ea80fb0154187920280ab0b8464e800918de00b45ed8225005e0da41b78c8906260c442768ccd0faa1e7c3c991211a1e066c29681eb1f9617846764007993a0024637802d17b60894017836906de001c170805500fa3224188816b00f633343ea879f0f2644846878fcb03364654676407d800e32740048c6f005a2f6c11287310e5e01f41068ccd18f6036c676814d883a2b8206dcc9d001231bc0168bdb044a0d841b785ef0be244dc687920f055a2aea02ac36906de0c4c03c8314800f32740048c6f005a2f6c112855f0aca001c03e8079199a313402a8d110a660b9c28c8ac880ab1cbc6b64007800e344402a9113199901560038d11191232740048c6f005a2f6c11287310c2e01543d1815520e209a46268073184209ac8fb8d0880ab322430b80071a2232740048c6f005a2f6c112802f0e5e406402a8d0f22421e44352815520e23134039852d18421c6c13586211a1101563968c0321f241342748cb7246e33b2003cc8900aa32740048c6f005a2f6c112802f21121e7c3c991211a1e001c03d8ccd029a1002003cc9d001231bc0168bdb044a00bc644805521121e7c3c991211a1e1e8c87a87a121ba0b941b98369189a023c0c1814d199a01dc610810119ba036c92885151a120a1c003826b01be2c420a6d0f9241d036e6268c8900aa0024637802f03b60dcc2af836900ee30840dd810119ba4944684828704d6240c5378b13029a036c3b442e38e5e0da41b783130622186c91542ab80121cbc1b0872d06de17bc36c919c83572a3428782d483370024637872d05520ab41558d0f09ea30da04ac50d028100b61ef8c89005a32742af836906de0254035806d1842313418881bb05c606ac52b4095805a32740048c6f06c215641b78fc3033602521efc02d193a002463783610ab20dbc8c28fcd03372fec0208c3705aa069c155819b140500b60168c9d001231bc1b9856906c215641b783d9209e086461b82d519120aac8c2806f0c862fec2208d0104ce124c7638cb687ab0104828402d80120f7c016904f19da480c00a8cdd0e621cbc1f38c8903c246147d786290bae2fec1ea8d090bee18143588531196d0f9e0048c6f0bc2001466680bd1a121884761402d87be32740048c6f07f6322410c8c89193a0f9c6668401005a3442200c36906de1c24189905487f7461432183d487cf32741b4836f21c2001462683151a220b9c56243df99ba32740048c6f0ad20da42ac836f07be322410c83e707f632dc2098ccd21c200145f98c4d062a3444680848b05ce118456343fb99ba0f7c1f38c9d001231bc64482190be232740048c6f06c20da41b787c1221643b47f982d520fa313418a8d1105ce2ada1f3cced08323334002920287bf33741b4836f230a3ebc1ef8ced0832107c6668cb721da44a21efcd0917f633740048c6f06e6))) (q (q (ReplayFast.packedGroup 6 0x6a42898b4c8353238c1f286671be903b6231830b1f8a157c0d480ed00422ef446e430b81da064c46e41a981da03442e785c105121a1c0d48193080e020a0d4c0d10b82173c144868708c607847e281a911e2144c2a18c81043232520d4c0d10b82173c1448687078a0c2c680866711c503b607684630352006c01080ef03c2078c20040ed8352118c2e785c90b82174c07689050b9e172435080dd037e0d4c7e2819111810d4e1a98c1a8a27199c47f44638ba617042e783ad0b920eac07683a9077a078448888dd120a23c406e81fd1c490c2e2e485c103c23224289821d0c8233b2182c58d0cc10576185830506ed017e231841311de0574410400b8222017c00545bf8c12288a2dbc261052515962ff91268ab70e6c8e24011802200340b944378bb619ba17cc41f05f10fee0208e1e85930fec1644081875202020fdc41903f507b62f581ec835f11ec0d742378cea08da090c4370241150e0048c6a8a830024636453380122eba296c00918cd144e0048c6e8a1300fc65d44f7a12228ba27acbb51fe10a9e1c982a689e7096c8e044ed8b3231fa274c3850f890b1600482c489b31cb48d944c181a21d621a9c693129903460688353123d034606881d912b90d4e068835312ba072c46e44b983a6230224cc3b310f9034644b81d501a21d4c48f40d1923e12641cd83fb092e0eac48d80d1052512861d7831a8933126446e81bf11811266246835383261cb41a9448d88ca247a068c74f01a1119e6b4821d1b2911960e888c088bf08745d941578536055a226c5910c1911062818484886b107c8674353875a0e3c7e2424990ce21ac3d7877304920d4c1db440b86c2068a204c91503aa220a203c667118d03ee07d855a81a3004c0108dc10e960342200d1ad050d0fee0c8872d07363f121fcc87b0df2224a1f3c35906210f9647180b7113d0f7e2588dfa87b302ec05c8a1887af16941eb89eb13b90f5e25c84c113b5033e00b800d019d0f261d685a12122477c40f81930e5a0e3c3bf8753078e0096128802486e71cac2bb876086e30ecc6e9431587660ba2187c38d0b0e0ffc18681a283573eac84881aa861b477c16b881e85e3168425042e98b42374c00a81b685cf097c1c7829885cb106426587ff1da10b5e051804700290b467d5835903490b063db82c1091d0b262c285a10736068c1ff90371ba606dc0518014856301dc80442ad9a6a474a0d7c653014e116a00ac015035d02d600a80b48557005439c42a7802a46fa142c015189d08ee00a8cce842f00548b14213802a17a2100c015111907fe00a867683e7005411d41ab802a1ba20cdc01507f1059e00a907282ab005434d414d802a059a0a1c015222904ae00a8ffc81ab0054846408f802a050a03ec0150bad009e00a8026806f401c2e1845a805b1d5c116401d8c2e01a40a785090255001e0038037005a007403e8b8f011d02f62868df6811f023c900808f06d20dbc1889113017a036c06a8cdb083e32ca06ac0d5083e481a06ac0db240902f6047836906de0c4488991ee811f0264833407d806e00b403e801d806e035405e801d005a0534047924323dd0536004836f06c20b54397855f06d21cb438085b90426478206ac0bd003a00dc00483610abe0da4396836f01aa0b5c28790af029a01d430a414d9ffe2a4487e853e81ab00dc016801d017a1cb427a855f06d22a44848821723dd02f600e8007006e00b480180bd171e419a05ec36906de01bc81f809c803b001c016900303c218bc1b9856906de159413c8b8f029a01bc8c29191003a02bc05e80d4829b419c00e40bd802a43b40228a9a813b2ffc18a820e80fb2b84004809d00fa315204ec009044e0884628408f8abe0da48f0407d844e0874639405d80ba01f457c866515f901f63358667165d01765988aff0cd22cf2016c02d00b901862f686cd0d0d01760048c67006e324c003836906de02645e3822500ba31f4030807d011e33a418982e51599023e397836906de13b431383110e25018601b8c93013200246338bc7044a2b8202ec55f06d201748f08bc700ba01f40308ca908422e3c668406186d20dbc0308cd10202304c178827907c9017602e852b0e7d017603c81e1192601f45e3808f00b901f65c7807c811f00241b0836f013a023c89582d7012b013c04a408f8012319c649836106de0b54047409d8012319c64983611dee044c047c9bd185d017600a8bc7197a01740048c67044a157c1b48ca90a86314c6178113020a2fc4023802701461852030c0ff020a304c5f882df0b720b2201bc00708ce023c01b809d00c22b8404dc009044608a46284061802a053404e8037000e023c04d80090e522f0c5d98bcf175e2e641e2860b0d62178410e812b017a20dc41a8bbf1fce1e4c352884300c22e8c03b81550162028c0cd800100ca07ac4158bab047e13b45eb81ab04022d2413490ab052a05a436a82a717961724898865500962eea0d5c38103fe0ba414d86970c9e19343d4419b80122ebc10e860b025620dc3c9815500ee17844238cee82ab00245d787310ad215643968b9f006a07a44158bcb047e1b541b88686829b00dc0a6406184d60184677414d8abe0da481f91e0813b00b404e4037805a00dc04eccd10132042c5e34037813200dc06d809d084a107c5dd409da4662f0a01bd067013a109401b40db8e5e) (ReplayFast.packedGroup 6 0x80421541c5875a07847f74145828a075c4af419983fa0bba0a2c42712b205140e285d503320f341e7858b129e037c1e58510828b10a40a2859b06e60f2e0a4889886e706642bc818d0baa0f2c1e883cd0a361024406872b100e25b424c84f8828b237c0e285d503320f341e7881f23be03640a28511129d07162ea81c506e624c426385d686e7071449884ab0baa066423485b30b2616844a788df096a12b40c789671286216c1b9896c88d3160c2e441998b8224840cc88c3039a22620ccc42912aa06640e28b5108d21d4c2eb896d0b162264498890d067218cc37c859b0972204c393446996a2161c7f78199084e07141e583cd0a1e1b1c286858b113224344b681490df23a2c18c8f3c8853109c4ac43998ea60e62213c5d50a6a0f2c21385dd0bb611a449e888508521f9c4038513128213043a2806711523fbc378811f08c911a62ed85dd0baa14d41e583cf08d2222421487e70fda13ec4588497016211ac236857b0cbe1dfc4a944fb87960f3c05c857d08d511a62ee85d507960f4423485750bd2202c27d811f0f1617b42a184c08bdb144c45e45e98bb617742ea83cb079e1fac3f8842908d602c405c849710dd176e2ee84270baa14d40e283cb079e249c43f892b0aea11a449681cd0a26229440585db092d11a62ba85d507960f441e7877f00ce197c37884688bbb071421385e90bba249a2f4c4270b9312fc25b8936884f14d421388890baa172445882ab038623422e4c1cd1111151e2cf8755094f13442d94427894e172425384c1084e073444a442790161fac25385d5038a216c0e683cb079a21fc44884c7084d13062bc85d507960f4427d84f9024a1bc40338894894f129c22e85d5038a21bc45284c108521f9c3f48807109a144c45e877f0a8e197c738451387960f4428944c1838a129c45284b71159129e2c185d50b3e071426084a7095616cc3a98755125a131c4b144a7898217542c18fef023e0aac1e584a708ca1bc403388d903862252253c5d5038a201440587f50fd6129c3a9892d08522252253c5d50556160c2cf85b30f7a252c46c859d094d13062ea85831fde047c7ce82ab07960f442bb84fb101620243f588650bda17bc2f48429031e13022f7c1c5152117b62ea859f038a12ac2d98755228623ec26388f48bd310a443a45dd896624a22edc7f1016211aa2ebc75512cd17562e0892088130f441e684088ba7012c3e643f5a1c640242dc800d07e917461cb8747017e068c062830a88530f2c1e68089085111a6234820509f1109e31984268b9f2b4c1a245cd8b0e0e5c3a38013034507160e285c183aa2262204c409101a146a2a1c57f07960f4437b84f8838b1704490896d038a150c2e4c57f07960f444cf86f720c907160e2858b8b16237a2e3c5a10b0e16ca2e0c921038a237c2c6c5390791162e15588c289ff205c23544a7879a0f3c06f84a689830dcc2ce8886838b071444c43738aee13020e2c4ff100e07141b985430796248403386f108ca448c08f878b1185151e1e580670de2119408f878b1152216c45c45438a7625521b9c5390a7613fc4ac859b12aa063c1e883cf06e625b2289c6f70aee13e227fc53909fe16742cd894889ff203425c895889830f2c1e883cf0e561bdc3dc881889730f441e681490a3512663788066891b0e2483c446589fe151c280425384a60b12231cf2b1b66087c7814409879e0f443b044078ce601f2200c329065e0c944dd415b808e056c09e43f98b4208040db43e58736468a1b1c22f174a1ec4274435380224142057c239015d04ee013813b028202fc2c54315872e0692187c3631f910c36717849d1e390b5e2fa865300f9004e00982d68617004c18a42e980260ba215fc013061906ae00981aa8557004c18740158026005205ac01301690a9e00982aa850b004c8d4423b80260a9a10bc0132385084e009823a8403004c10b41ff8026084a0f6c0130401078e00981fe82ab004c0aa414d802605320a1c013028504ae009812a811f004c047407d802601f2013c013004d0196032914083c3154c0db41dfa096077c77f821b1b55077e114821d1add03b636d86d11ef103461ca870480673b246c0821b1de100860198f911d82088c772401b8cce3ea2009c01311ba070c44b401381a2004c14683ad0326006c01080f1177a374c2af8fc5071a12e44ae40d1912e075448f401392ca004c068896a802703440768759002506a63e8856c802703b424680d101da004c11f85cf0b82078c0ef83971f3a1a1413385c10b9e1a140d4837f0162078400d81df050a0aa442884090cca131458a85fd1dd23c1c6dc821d007a07b40ea805b084631c2142c1a9050a199420442858b82174c3808f8f03aa0fe20d4c5c10ba6245433281a916a20a120d4c5c10ba6246437f82be802703b4068829503520c2c1a988f30cce17042e786870ba6340400982858cb22422009c01303c6006c010849905090d4e1a9866703aa21e21a9c5c10b9e1a1c2e98d01039207541a9870107f23e3a1a9c01303c6006c0108285076621ca1a8c33306fe1dd44e3835119f50c2e07684c0835303b406885c10b9e1a1c0098021019a06a43af846511e6228433380b7122e12f42d88de2835311942e085cf0d0e23cc4508667016e37d2076c0ed07160e341e183bf01a2173c2e086870026008406681e103be)) (q (ReplayFast.packedGroup 6 0x2fb41578689014a1944374826f13dd0d362c287530b6509be36589b1074e26da124c4df09f9080e4e9826f13da277c84e82030492427c5a8857b06fe26fc199881d10d61dcc42b834d0d9e26c2124d09d0406427c2bd89e704921bdc0a290fd138a0e7c19485e28493161c2bd89e70dee184443288091f6a047c63181a3156202c41cb89bf13620ccc33582488407427c2d0819313e2427439685850e9e370481b8fdd040616cc1f284770a4e3e7a0c6c57b0e5627a44c389e713ca137c2cc818d0f86267a137c9df13a627b42e089ef0dde09bc1a6d09d0a8626da137c6ef04d203d4262860d08120e844f2909d13e2114c0708747072e02c425a89c50652173c0a285f710ae0d341bc826f095226fc3d9854516a21fb423585390d2117de3e5884f1d4e18cc29c89d88b9f145438787150b9e3cc22dac5b50e6917064f686ef0bee17044ee89af08e2278a2e0c5f70cc226b42e089c88cc3277c2fb89b106fe1eb4433884f0f5e199426286b9017644ec1248227135117de4f889d3052a17dc84e45c18e661982256c57508a612b42e046ef932e1a060e489d2874f0e9c4f244b18b461a021d3c4b10b3a0e9a375c9d70116269a11cc35d04722fb2374c19107560f1c8c48bc50ef60a1a372c34b095e0d2236cc60d136d085610a83370e0d1b3e23889e48d970aac4cb41998f6a1efc0cc44698ea211a436541a78426069a365c39b0b22064439683ad09ca46641f28bed1fba0d1c7eb80a522fd1b161a08c608d873bac1118f1a8d7b08e425746a9a16246ac0a0457d8e1e15f234bc70f15990f7e3878a88838f052c0a48a8881670f7c36081d7038e02cc0b0869703a611c44c3903713e11a5e0eb89e4816702cc4d84661939611c44e8459794d219ac55444af875e41e219ac215066a1c1a0e3c1c707bf075c4ef41c7838e075c4db41c7a12e071c0eb86c1079e27c405986a8874f08bc1d384530d261dba0e7d01f0e5a0e340c883a9091a193458341c78cc2425c7dc81cf038e27fc1f180d91482293c2cb869307be1dc44138a41095e165c2b885a68cc3425c33086970d7a0f3c0eb81cb13111af60eb81d312ed1a5e33080b303ae26d44d584711365198684b86bd0ea21b041d683cf21fa0a3c069866103ae1b0c0e98eed01761a5c4bc46c383a625d2360c1d702751af605981d7136221744f846a990ba26c2352c6690ff91a860f389a883330cac0cc469f817627d2346c68d08b51a6e332866914d51a5e0fe8dd48d2b25cc4d0812913311a464ec83dd13cd1a3632d837688df15ec237448d875212321fcc3b107f11a1e035885084930dec12444358bbe10d2342c4130d8507b60c881ec8d0305340db444d86f6215a0fcc1f9009a012422646619ff21982336c3a90cd9198688f90cb0cc117f62fe8e868cef0fac2284675804636ca339c6fb154119be0708a5a8cc7154c88d46498b7a1922330d11f1f5a06ea327c0dd0c9d18fe33080dd0c7d198654f80e114f1164e00185931af6086c7754593844a3b9a231c4630b26361c1118ef48cb3000c32c822704323bea32ccf1b043a3baa32acca30ca70eb42d18193036e0a9c05585268c9f037c58f464d832a4032321c9b701ba03844c7463f81be2c8230ccb4516860f745a045558aaa2c2a30ac6f9166d099e24a886904cd100630c84010c29186620086188c5305ac0b180268c330cf419989b88c2b270419c8b268c172d7459686f716550cbe1978ac28c0f0a7418d45ed8d0219d403e45938b26118a28bc4430892123a27ec6f709f90cc67a182f90d3e3cda193c0bf0a2d0c7e19389c5063e26fa193c32706622ca228bc0c502990d9605f85ec862b01c437740d586ca424406a41618b460ecc7d581b702c2078a09dc1cb132d02ce0e581d7132e064c2d190fd21920e5c7ce813b076608cc7d581b701d211b40a680c5210e067c18a804d0ab2099c1bb828b0a2e02ca09dd0c9212e168c1e783ad036e05841f185a50276182c303413b875a42441cb80f119e6003c09d91e48c1b1a4c4f2460b8b460eb40db81612122064c84380d519e63f7c8f28559058d181e7e384e482af0c8c0ab45ff803200340a045fd82f6397a2f5c04124a9128610584a0803b00f42f5801c8bef0ecc16445ef85461f5a2f6c0c5004d17a62cb80e10d260f7a2eed16d0dda1c5a2edc5bd1075175e6f2810b1a45175637c87031c9517461c3857f0cca32fc3d645c986b233ca2e0c3dd08d5166e19488568a9f0f447f042318a9e08c22c9c22b1ae9162e2a98bc48afb0cbc7424579813235520a2c14513d1150e2c385d0828b0754288400b828a002a291c1450ecd14464f485110a45054e0a9816e88df19942374523839a2922274c22f09d1144628881c31549146e4ea878918c5144628884e28a270e4c25a451185562d7a271c4e3172513ee2cb89e089f33f8440881310182080417742a185421c42271c1d713d113067fc820f00f23f5a25cc05723a20202101c5a10e9e434c10144b58b0e0ffc0d1804709330ec41fc80a31ba511b680f80131fb911a62c886188853160c2688630884f1d4c8cc440986fe218a1e6c3ad0b460f341f141bb8b4605340dd43d18182031c01343cf8b460f8c1d68fdd203e0f3600981b68797138c0b0812f1fa90dce291852b036d0bbe1d981e3036505160a2889883570e341d681aa83c3) (ReplayFast.packedGroup 6 0x19b604b8a368cd7025c5104665812e2832265c0970995198604b8b828cab025c50d4653812e2df2328c0971729192e04b8b7e8c37089c1108ebe8bd33c0477182191e51179e03d806d08a1178e2d884508b9303a410045a784023ef22d2c1d5214516562d08dd30d1e0ba22b9c72f0e6201f22b8c587156115be03b903a8a97025c52544fb8c16072427cc4f914f61bdc53f44f98df219ca1aec58f07a2009c1ae81a48993355421544bb88fe27521f3c0970e060f9a256c4ad15e21be455e44ad8dee1bec55f44839b06042c78f446f812e2e5a215c09715e90e0e04b8aa684831be41c183b70bc6152c12043cd812e2c3a124d06304910e8e04b8b3a870b3e7c0db835917890d3e2c385a118c617240d14231812e2d4a116cf9d0529076604b85e683af025c8cb41d3812e2c920e5c74f0cf104ee04b8b848263025c116412b812e03d426b8b951c7a2c92059cb61012f07640e990c9212a025c0eb813b016611bc095857309762792095c1cb069d025e0eb8097130e072c0eb89f113a611a44cb409783ae27c40eb89870396425404b8145016613ea04bd01f023e0e6c81b8fdd0396075c2d28515095a025c7ce80c1138a27bc4cb8385136213244df83810e2a264414d856f13ce04c4095823105de03ac21582ad090640d42ad423193ca27bc4db80f50d260e8c6828230812f075c1e689df13ca15c42ca85151fba02c480f85a50b4e14f42878825012e156a256c595212a407c08f90371fba072c0eb85e9018227bc4cb8385040213244df8fd713ca15bc06c89e709f226dc34984ad10a61adc4d445e9a12a16547ee80b103ae0f344f789df0ae227942d38823104a1fd43f685e9134626dc3348613851226c227cc38d09f117f62fe8a7686bb0d7462d460d822e05022fec0e101ba2a721ebc3d7061d14462888a488bef38fc70085191c7113be036816e86af38ec1138e2a84630384117823106ad068686b84ef034117961ad91d68b83170453645dd8e1e2d1a2e7c553034916264c889e8869f0e141a7898a864b15dc19241ad8b1206b2102c389040909262bb824887af49042e743518df20d421e6c3d7031909b61d1826c81670e340594235871a0f32061c0c30469174632983e28b9f0dac2ee45c183ce298a2b1c5e511d61e3c86b85628adf15bc2ca85c089fb13f453c450194fe079c53043258dfa36dc831850085db0a6c19282ec897712ec33d45c18b4e3f9432540978fda025a288c70f14550e161c2909689bb06dc26e8510870b4324360838901662d44837401b870a006a2dac6d70dbe3de22cec6f7145915ee34f89f914c9008e01186751b0d008e0118e191d99008e11280231dc915167f68c648a4b3c4c28c8f208a3b065c35e43a5874a2712017c02f03d5145e28b86468a2306cc0db90bd1c211376708804b0cc50f2e34391828313062426e41bb87660f2c12581e30e6e06ea27fc3890cd913f654f8693155513ee0eb899684db08bc136409d813a0702261c54d098513b62e291a0817302e405b8af888d3216c234434f869e075c4df41898bfa06240c18e5489c7328c70741e183c2137e8248fd689bb354c6c3817d1a81130e0548026895b1fec3f98fa10b4d12a637b8a0a869f074c0ec85a5069e42540eb898716a20f3c29e434fa12a075c1c485a5130e27c41a784e301670f34059434f96a2279c2b984a913be130c1a744a996a2279c37b8f9d0b1e26c455891db023e3f4a1e6c58f1fde0f340d244778e1e2d5a237c59509f508d611a8c5a856b1d6c8c3424185360e043e482410f760ad2120c72b0f8e1f242928fa5048111ae1118e0a845708ac6b18ee304463afa232c35b202908ae115821d045235ca115cf01043636ba10fc465043e08841158d6e843f3bfc10f8daa88cb3c946bf82231ddd102603d816e87cf2ccc79943b5822641d21d3c213203d0e861ad83e686ab0cfc309420586820a7489b864122ba186c04041ad891e12441f68459004d039e0738693035a0d5486141f9873616447c181f8840714747f181ac831f43ec815418d93da080c4ef818f040a0634147826f136227944f88363051a26da137c81f0e5a0a342c28654840b277c0c6818f055608144c3840913dd081613789f0831f277c822818d040a1d5429a859f0b0e0a3429c85b31522146c25580f30f16047c24b80b10b0e064436589e513ce18fc348818f0b3a114c2568575180e302427f87ef09ba20242b68465035e1bdc3bf89f084df167c137834c840b41144ef818d0a6a161c0c6859f13de279c4f28453040a16cc137c53909a908162ba849701621d4c4f886650dee16d4237418d93be063410283b504de14441d0881f051e14ec06c89e51362276422984ed216a2e921d0c3a7208909be13783c913e109be1d3826f07410e9e0c68205051a27944db846b074e27c2235c7550d8d08164ef818d040a0a344f289b7074f0d8c14789b0840b08144f8826f87924112102c1450f16047c24b80b113ce27c44f285750efe019c32f86f1174208147da418d93be27bc0c6826f074e27c44c384098ba227921d3cb5113e226fc332857b098a2074433884f1c3a26a21bcc68b1d5106361378379031a27c21d0c995037e26121bcc78b023e09bc0a289ef13e2279c2bd86650dee41847da426f93be0f2482287531236125c033877f0bea1d4c2c2838f0e5a)))) (q (q (q (ReplayFast.packedGroup 6 0x10dc1a0897b203e0b3c12a4437886e40dc85244378e5a0e545ce83b1086e3eac0d98553040202940d290a4886f42fc26143dd87ba0bd20d3c393034d0f8e212841b1e290c8e281855485eb276419182f5002a2a421e4c7530f7a0d3217ac2f516b10e0613b8edc86eb0a5c2a182988647073451a42f583aa276216ac3d9143908f617d82f502de0ddc00f823c85a7082c148429f853e09cc5ce801084df16840c985850e5a477c1e4877f04de1d4c2d9855b08ea0f8a15bc53507e5090e10e81e904861e5441f8436854f0f14716409d853a0ea404e429b87121b12136c597167d083e0ea867a83fb41040c640bb8cf602ec82040ad815a0dda076c5a306e902ee328866108de070c32880ed051e0e3c146885b039a083c00a826d0cd6195450c80d30cda02ec15384c103f9083e33c869f0d1e1a4434986bd045e02ec1c08f790eca407c14d83230cbe1bc408f82b681db0a3c0e6828d05aa1a7c3b28623203e440400b82d3231a083c15380ed1aa919863a8846e8caf02ac28240d587622e740db815f01a9194e0e389908253295409489f2829305240a58a8287bf0f7c552464d89f206f437c864b8df629122eece5102fe34fa2ebc17f1a79173e2de91f88b2f1be437d8b8c83e715cc0f9458d89da43c20e9c23f03a5162e0c2817f1ca9158e6a081791aa50f3e59f8123079d156e2d685268aa3022c2a84557814a009a2a8c0890ce9153e2eb81091f4d07f62a881fd03ce3742136c6b9039a1a220ccc19904d90f9e3ad83e6880f19fc203446b88d634bc711821b1c2911ae2358d29043a349a235c22908d5152e2a58ef904363b4a2a5c22904463ada29ec6570921139600191c9237235aa19ec43b1dbd0cbe19e832e89bf14341da44d78d8635ea264c41b19fd11c6221864686633bcc10e85e885f30d6476d409388e20cc417c809289631a5c57944a7889e39d2238c33108e210842098d9488e3363420d8f38860b21a41f987cd060911a62ab900e8857057419043fd8b7245821f1c5a1069a163426a43cf967e049c52143cd8e8612321e3c1d71e690e8e2ee8b5e87370f146be436594820ff451a435d84a20dda195c41b08423c648b38f10864f167c3aa8583094d0aae33d81cd05560b5600a854a8557070c1c142a78cca0054339429f832609cc14f81e2846b3ec439d4231838606320f2c5b922c9078674c8f1b02fa399a0e9c3d9016e28f20e2ca150cce28ea0d8c69b14ca199c54b41ab8b2e2a520cfca170d4a28e20b2c14902962a1a09dc12d0d2904ae0e18a62816b0dbc00482d4802b0aac095838d075a00542d181b7064e06942ac819f046a06340d5909107c60f3c87e823108de1adc0ab83a3016a41b421580870512130480e81d2825700541558235079e192c1e6813b08e211ba07bc1051bc502d60c8821301520b1a04bcd210212368203ac2cb0341005603a83ad02ca02d45da8bbd0362154c7f78113002a07141c68bed06ba01e4155813b03a6038404b86c71c49025e15580b503ae02d403a8bb5002a07141d68165177a154c7f78fdf03c206c438a8097055901d615580f700ea19ea07bc0b5055608c203ac14502963f5c1d68165036e154c7ef90ad00ea137c05a82ab0d8e10ac0438d42802b02d41d6838d002a004406285cf036d00567ce8165016a0a3c0958bb505560e3407b8113002a0e6c2e740f781ee4792095c12b02cb0a2415581c502ca04ea0e2c0b5075a0e3400888111fae162c0db4165871a05948c080b5055607148668fd70aa63fbc089914903ca09d433d82a7046210ac19580871a5612946bc42a7816a0aac118842b0656021c6c041e5838a3f5c86685531fde044c05a8bb5071a2fb41ae80790abe0a341d6819106ee0a1c7e881e516a20a9a0e2c0e906c9059614682ab078a04c205ac165051a059414782ab016a05942348fd7075a06dc2a98fdf014603c403a81c1038a17fc26f9189078e13942b1867b079a0e8c237842b0df2021c0f3850f1ac50f1e1e284c882cb05947ce8293016a3f5c1d681b70aa63f7c05181c5008e0d960f182730961059605a8fd7075a06dc2a98fdf01460714023838d178a04ac0f18233096104ae15583ad036e0e347eb8553178a3f7c2a6839a816b0e340b2906d071a0eb40b28191016a43342af85531fbe3fbc0238201014a0ddc48583c7173a05740af83650a9e0aac26484d7055e4014143812b0275135e1c683ad02ca064405a90cd0abe154c7ef8fef008e0804052837712160f1c5ce90b102ba057c1b282ab09ae132636d90d70991135e3ab850f0ab502d60b280b50a79025e15586df20661d5c04b901f08da40dc26b811306ba43bc7fb87151b7603fc72342a7854e14f6155853c802b0eb48668015036d03de05f83ad01ee3fba258c3ad071a064425890cd036e046400a83770ab23fba258c3ad071a154c2af864d1fdd0e6e0658131017e0eb4062818d06ca42442a98fef09ae0e6c25883c5051203d404b8f1c89630eb4258818b051203d404b81e11b450e6e5ba86610966194a12ac55b073609547ee4097812e4082363c09722bd063604b818c805b025c01642e5812e0b92360c09713991af604b8a748d73025c51446b7812e2e2a34fc09713f51a4e04b8a928d23025c542468f812e29f2344c097138519ee04b89ec8cf3025c5334675812e2692339c09714b9) (ReplayFast.packedGroup 6 0xaac2148203058a03743aa83371c69037606e815101be079c57b42c5804a0aac19380250556134414782a920a60b1216ac0f303610b1601282ab09a210a416a81b0845f0ce419b81bf12e5080e012828f05561344154905308520a3419380f30b8206c600183bb0216040c693417582ea0094155842910b60a343558327028a080c55681bf05da06c45284175804a0a3c15584d10552414c214885b051a070c1938a6114d603cc10180870a020eec69340b1802a0e9a012c0250162429c0c64025884a0a3c21180b1051a09bc16286310b0200940c681cd14322804508822f09521cf2012c4250eaa0b140bb8423051e02c406983d908a20eb42d0909123be207c0c9828d02ea34741f3853905e6344c3db8d19086e118468b8097077e0092179c755084a108c162828f0162034c1ec845102ea34741f3853902ee18c41d685a12122477c40f828d06c6109c716844305e50d8e1d68193077e242c1bb80a913ed0b16211828f0162034c1ec842508a2477c2d0881f075a064c14686dd177a328c054836302ea347c1628d13084e08748b88d14858b1edc0f88437058a345a1b1c425051a108c14780b104de0d8c0e6818c86c728645048a0106c62842228c81f051a039221bcd1905e61b742698d1f04420d4c21b8d1485e7346468e84611a421b4468f809304420bcc68a443785e6346a213cd17044e347a212c0b1031a0e0e0e6904282eb021c0c640b1816206340e18015153d02c600a80b102560632058c0b1031a070c146801514f102c60c680150386021c1c180e1002a0a34079842309660a3c24b80b102ea043469687810b6a1eac53684e91559108e0c68423002a070c54c4423831a073451e44218386039a124c24919ed107e2e58bb0883b14d4256441b89b20a620e4c1c913e5106620c832b037e07260e48a0488330cac52c81d113e5105e2ce8b62882b0cac1328a5e8823104431c44138822443a206c4112101102e20884ca85eb108c17a408b81160bd2042c08505e90f9e25f82f487c712dc17a43d7898e0bd21e3c42105e90e9620f82f4872b107417a437388360bd21b3c41905e90d7620b82f486a7105417a433b88260bd2197c42505e90cae31b82f485e30db41eb41d387b2074a000c419000102761a0809c8567162c2b1427d826a165211cc2330471007620c801c83b3109c0ec425584aa076205ac3610169007610e801c8433161c631804110c1080e32785fc81ff080c71d80ff1b3d080e085907681a33fa4068840c832b06542c1856d0b4241aa0fcc68d0ad905460a8866f14a5054606e80df156904de6b882191ac1022604482f481cf07e40c680150b0e265c073815113de0a342a3864313ca051425b82f50a7604da0a8c0e7097a279209bc20313cd039e0fc82e1002a265c1d2818d1f3a26c42c3838d0f16064409b872d0efe1d4c03381cb0f7a3d4c16189ef13ca05140b880df02a2039c70089b704fa0d7209bc9f1135206347ce89b1092e07e4058878b023e0e3409b89bf17120acc0f386670006091626889ee826f1e2c09b89e70aee06347ce89b1002a265c0fc85870dee09144f7828d0a8e190c1018144848b199c2b341f9831a3e743c581b113ca26c425e81f913e2199c4d48e1d048a212c4df8fa5026e450c4f341f9938a0ea40d889e5031a12f47ce89b10ea646640fc87bd137e1a8400141b193de27140c68f9d071a1d5427f8b89002a0a3432180f309a2161c2a389b1135226fc0f380030776042c69341ab836206aa16ac28d01e5074e0e98b08817302e416a40f981f20e548868dc2856b194c6a242a580da3fdc709816e84cb18cc17a41e3a1f6401a0ebc62b0c3e024a000c4cb05ca200400082648377048c0928afa836739740c28d8281d71bdc30a40e98e0604b42568e5c81770a3405d85a1216d02ee0d980bb08f6122433e83b31f5606dc27b80ed0026102a05dc28d017606ec2d080e9076606dc14580ec81d306ec2d080bb01d21fdc07582f5099e14ec86982f103da1c0c7fd843b08720d1420085b916da35542568482837702ec355834903ad02ee07582f50a7210dc35580bb0e6603ac17a8349065a25ec0dd853707cd03a60d980eb05ea133c1d982b5065e0cac19d85a10b06374c29d90d30e2a06dc07481e30d0e004c152828b01990a961d981b7023603ac17a84cf032607b40d1870306c20a9427b848508ae024c31d863d00f90cae1d9801505120caa19dc6ab03af02ec39981d6865f06cc07582f5099e0ecc1a4801505160cae07684dc856b06cc07582f5099e0ecc06380c9002213720ebc6c1056906ce07582f502c2031c29c90a481db2ed400880cc81d703b407583b306e503b61468349065a104404c81b309a21b7c2a88d8681d70a341a4832d0e2a03ac26886df078d03ae1468411013203b40759009065a0d240d9c1b30db6361c1958f2283670d9c26483e31e2503b620886ab076603b46e980bb0e660a340eb87150eb6393407f81b306a636fa15ac1d705690cb6197833f06760cb44e0432f865e266a1cac10101fa345a12ac3950e9e1d2a046c08d05e9024e228809305e90766399825501761aac1d381d9086f0054852425584aa0e9e155898c84ab0a741ca872d04aa147421b9179074e429221bc1930e5a09543518395173a0d044bd8591203e076475d823884ab0ec40c9829d0e5a)) (q (ReplayFast.packedGroup 6 0x63400a8334841f161c2d08384833f02cc06283db033e00541a581ca833f02cc06280150b620d2c6c382f51e5504d605980c50b0e02fc0d085a1002a0ffc63182d106b2044c0cf81fd041e084409a8291053209e436e84d105da1d340c6826704fa008412483dd050509f61a5827c85070754567427d9aee3c2c1ca8f0e84cf0cd40c6424983aa2b42108c3ff06c20d642d0858705a2318c0c982e90cae2182107c5b1016507f6813850704f9067e0598c6302260ffc1ac835b0b42161c1688fdd018a02fc00a85c7012a067c0fe91e3012507f61488279081e0d2c18941b5891e1b5414c419f8686100471640c5818a01b41fd885118c503162d08f9f036e01ac1ac906c8167083c05940bf802a3e7405f81fc8167005405940bf84923e740c681d51f3a06340438747017e03141cb8587034600542d081b50a8612d47ce8349065a09641088d850746053429c85351f3e351448e8ff91aee067c6b342118e2a084432485391fe63552124c0151f3a06340ea8ad4836b1a1c1fd81b4848f160c17b4245a23a1032091c123037e06aa120cf451eb20d746d042359d3605fc6d0422d845a0cec1b98d8e845b3cec1e38d96838b07146c38f2306e60cbc78c91671e5507b669d83671a6d072e0f681cb078e0e946be41ed9e1a35ec17a8f1a839735dc1978f0e838b361c78883c71e4506ee7b783c71b5506b61d282f51b41067e175861882bf192c51241519b723dac1ae8f54815b02b42b640d18b8a16e415780d0824b20548114123833e286433481c4823f047c0c281791a99047e2eb8e4e81c3291409180d9966a049451240b78376286200dc1511362006c4e980e113e20dfc06c8997016e0ec433d85a1031a07440db90fd2122261c0af89e90a260f444df8fbf023e0d44124865f0cce279c12281ac82a3006c4e982670319038600d89d301b2265c05b83b10cf60b2484e40b7816e05444c340b78cf6063407089ef016e006c4e989c5073e03644cb85a103963e740f689f1136226fc18f824081c303644cb80e1016e0ecc00d89d3138a0e7c33d85a1031a07440db898708da3e740f689f1046a26c205bc9c50036274c4db8247016e27bc1eb822d130e0df414187cb109e27941328f988507006c2cd89d2845b006c116818c816f271412389b701c203644cb801b13a6063433d84d1016e27c40a889871f3a0d3c4f284e313620f8c194844d0f923e948a189e70a6a143415885890e2a0a0a0a8c01b03a2274a05bc67b031a13444e2824701c2006c6e08255039605444d889e519460d144c380b707c642f46ec42478036274c1cf867b031a091c19482950396427214ac67b0036274c4f8837f076e1f247d286110a76279a123c18d00360a544e940e1848e038433d80d9132e168400d89d3031a160c1b885b309a20a560e882951f3a261a070c01b13a6063407089b104cf3e7484e40e18cf6099c3a789f10036274c1bd867b01b2265c2d0818d0b060dc47cf8fab037226dc1d888570f9207447d289870c220b4440880c113ce27940a68b5101c2162438a83451c65099e00d823f01b2265c33d83710529091e33d80d9132e168400d89d31f560ec419489c4846b46dc4df41518036274c0c68255066626fa06cc6810037006c06c8996821b10ec21c8d5481b319ec0738150803719ec073898704de27c40c6842913de207c00d89e5097a099c11a873b10ce1ebc3c180d9051226c405b810d048e08a44d442678cf609bc4f8818d085227bc3338612803719ec0c6842913de039c4c3826f13e20e1c2bf83ad0b42424440f81930b0626dc00d8c9f13ca1b6467980f1097a1ad47d480a91362197c1c590990926002424680508037006c33d83ad0b4242448ef90e5103d006e33d85a1032606341d6842913de327c2c1853904de27c4003856d09c20f5c0738987070e15fc848881f0db233cc0788ca30152006c7d489b10cbe0e2c1338e1685db007c26984cf03f905860ea818c81df0a2c177816109e903a609f80e88177028c07880bb01dd0b562208ec4858b16c46d9428d882a0cac13281bf141d0a0e7a38f5d06ba369a11ec4cd031908be07980f100e6477a101c00d22ed079e17d82c68333173c2a24175867e191c195808d1af905be6d78f7106e63d8a0a9c1250491037e7c48f7f0d623e4a00fc0df003e070c0a8c1bf130d052e18091cd02a5037e00f802588420aaa00fc01f004a0aac214828d0c7d007e01282ab01be0c9c0a280e7003e10a43aa828f051a298c5368a79150213fc544870f0296066206fc025055610a44cb81cd13fd03763db9039181a3faa00fc20305561084146828f004a0aac21482030eaa13441549053064e0b5406e80f302ea216c00f853b0ba9007e01282ab0b0613443aa80df0b661584146828f0852080c1549053064e0b5406e80f310b605142348177068e0efc0ba80990a7e0544245849107da4734066801f014a079c804816f13260a0c2fb846b07c62bb20f3c0dd05520d1c2c685f1164644247f985c3047a17dc1f186f915da022c699415181320a3c01282ab09a20c9c0ba885b0da2079c0498ed5090e05420f3c0990552438c80484ed239a054637c854e81bf00941558429051a03cc146828f004a0aac2148203058a037442d817509a2037c0df84210df20aa41178a091c5638c41f1853b0e05037e146828f004a) (ReplayFast.packedGroup 6 0x57e0ec819f13a903ae075815e82a306d40a8433583b207e4281833086673d841ae8daa811f06840474329836a0ca47b38f4105ea3672194c32906a60e546c843318ada004e1b08012865336cc1ae8f50864f061c69c4179830a05e46a74077832609040db807705620ecc4a38480863f075484d426b9dfe39041358f808627106400f828c85cb12741724045808a01c4218430b8a461e7c103421d88361d62053c0cd01a6029c1774197833e065c7e040a389ca11ac07e81011a3e344c10e8d1480ff028c03f4247848e01fa17ed04700fd037606e807e85ef107403f422f845e01fa179c39900fd086610c807e854b0a9403f4195832a01fa178cfeb00fd0bbe81c807e856f0adc03f426f84de01fa174cf5300fd0b46234807e8593146c03f42c5869a01fa161c49900fd0afe2e3807e857b0fe403f42af857e01fa155c37100fd05de0bb807e85431e2c03f4295a3be01fa033c06700fd0a0e8f3807e84fb47a403f4277903e01fa13ac63100fd099e3bf807e84af0ffc03f4249892e01fa120cf9f00fd08f6631807e8473434403f422da1aa01fa108cff500fd083e2cf807e83fb16ac03f41f98b5201fa0f3c53900fd07662c0807e83af1d3c03f41d18b4201fa0e7c4d100fd0726266807e837316cc03f41b58b6201fa0d8c5af00fd06962d6807e8347161c03f41a18b0a01fa0cfc58300fd059e03f86250b06059c29e807c833b0d9c1ca8da68333044c0f380470aad05060e481d115a904963968703095a12c4685401380260494003807f0b62112c29d84cd031a04fc5ed8185186d049603f80130b62001c29c844b0a761124266818d028213fc38a812517ae05960e68510824b051409280870d2d04960c2817f186604946224141831a157c1b48bdb12e2062c0c281b72122327461b9023059e44bc1818d10802701fc0a08b510ab2068c0d28007047a01fc2d883690e5a001c225844917b605fc0c58c4d193a004c6ad912f1ba640bc688414180fe050429d8006828301fc2ac81a50346011c2af83690e5a17fc858917b036e001c2668703031a310c0e184f8826715b4282860c82633b5c03f411580e240ea077c53308be2f1a073c53b00fd02ee29a807e81630e2416e40a59b723dec1b98f6a80ff0aac85b4075804a02c4073801f005a005403a80990c8e108420a8d4b1b6606041cd4075804a02c43c583d5092e004c073802d002a070c00f8647082a0b1407f4025816214e401280b1092e01d412c80e70f16011c00f802d014a00540c881450a7604c403f8703028217ac27c81151a9e2f4c3eb83a9038d01fe03f801f016201d424b82590a7604c40a2824f01ce1e2c0238587005a005427f81c70e2a02ec0b283b902661e1c422844f089603bc0d841658f1606441638f8c8177157c86a8baa80ff007c0588075092e096429d8131004a093c7ce80e70f16011c2c3838d002a06441de83c50b6216ac03f80bb015501fe0a281c70e2a01fa05dc4b901760704150878703ad04c67ce878b092e011c00a85cd02260a940b890b10812081405d85e309fd01d605880e7038601d206fce5705e101d60c88015071a029401680b1092e1e2c2c3813100ea14ec06f8341078a1c0c2f584f91b79037e1d4801f0d3216ac05584b9053a066203ac131002a05c40a280b101ce1c5403a83c5038e037a099cd451aa20cfc34b40df838601fe2be8a8880eb04c40588715003e0a4c1d5801502e20514073878b092e011c2c3838d03223e3403a8347057a04cc8c484cd02ee0b1c13b827304ea06c403f8c1501de059432980de81df03bc74f8715033a087425881031c0d06760818e0281df39ec0818dfc80ff14ec0b8807f01de10e40104133868e0eac016838d002a064483681ff04720b1c5d5865317ad04c629c80b0818b022400d402d814a0314016412f80ee402a062c0c501cd03be1e283b902ee03bc83580f3028209cc16340ef8e2a051434b82ac818b021c00a812a8157011c0a086a92162045c08a8311248245b42b682770fae196c371402d803e00b2052c0ab003e04c405280c501de04bc1d5801507720f242cf817101ce031c07a80f30c7e38bc0c08e04825f07641a38f8c81df407c2c8838d0e82143c00f8fdd1ef217d4396819109fe073c382825705260dac13a82510dce0e02052c0ab003e3f7406285910e5a0e340c883e517da3cb405280ef07523e3417e829281df02ac00f901f1fba03142c8838d17da02943a0872d03220b0c80d8376818f070c27e40c58156246a060c753055502ae3a980b0814702ac0518ff4817f02fc30d85e8817f0cc476540bb853a0d041c48455053502b605681f8816702cc05f8f9d002a163c05d81a310220ffc060830b052102ee05f85a106b206e484880c5018e126405d819c818b02fc06284d1033903161c980bf1f7e0d642d081b7022607f47ce8015036a171a05fc0b3018a0e4c1ff8571025e00540998513033a03bc05f8290833b00541ba4135845a0902062c0bf0166083c0628587031a0054108846d178a04d40ce819f04920d2c05f80b30b0e068400a853b05221c0c19a8279036635542564249816602fc00a844905321b6c2e3419f8422067c05980bf002a440c73a85c6842302fc059801506e20a420cfc0bf0166083c0628587031a00545e28135033a46d4108819f069635dc0c28e588423))) (q (q (ReplayFast.packedGroup 6 0x7545ad415189aa035e0e782ed031a0224176809905da044436f801f01ae43f41a4832d1b0d035e00f80d7151e073c0b040d7839e08c201ec49d1bfd00e60a88e950c1217840858d51088a3a3401e8039086a1044298845d106e20d46e6879320b232440fd823f21e6381a01cc151021635442228e8d1d2a00f434280a10bc21aac3588eb31d5607f406b8e0703f61f7442c8fe70f263abc01c841281af035c62e4151886610ec74e810b1aa1036e1b7836101b60b720a6c49b094a38aa0a0c2c7027d04260848de71a4903de2a580f68277067c24786d5037104d60b78135072a0d9c6d241359b320cbc7ad4109821204146d3412b8e2a188438886ed0621047e36d81b8822f045c25984c5170d045e5c084bd16f103de2338d5880f303dc03c402b919200aa07dce9f074a3a9203cc0791a8d03de07b8e93065e3a42071c2bd0586091a027c04b009e08f205bc3cf01b2199c05b40e1875a05c206cc0d90552049c07040c589f219340de8a1f0dee289205ec28901e5029632384430c8e07240528647039202561308094814b0b441084083814a020c789832f1e29020e1ca83731e3501e66a583671a91000e06980fb00f20444107816b02c6020c00181a3000e0b24071823c8007031407d90ed022214ac069807902d6058c041808b02d212540018141053604ea001c52b02d6058c041808b092a000c00d8169092a0f5c4b8829b003e0f3a041c91d09be02f4027821307a2020a001cd9f0006139411382ff0149022e0f6808b1cc60dcc73340cf8d92033a071c04b08f245dc46a85bd0351020e434824680cb0194041408b83da0d0c1978e6080f303ec87681110a56033c0888521041e001c03c80fb21da034c0d8808b07e6065c0a6886d1f7a0c4c07f408b822214ac03c80fb21da034c87580e3009e083c1ed8117023e0b14045812b1c59022e0f6808901161bac4d08325133104ae0c3801a822f064c0278495235e0b6c1e983ef022e047e1968e2c822f0b141d683891d690446069853e821f09e4155407981f6034c0af804b13aa174c23c91770b7a1f440038079021e12140e88170821f064c0b8407981a645dc24a852703260db40c8835f1192235418282dd00f20d1c2bc82f70626339207dd03f2402024a069c0bb028a039c07d832b003607540e681c3018a034c0598075151d034e073809903b227fc51880d304ea191c52783d71b3d034e14a80e7013206d490080d30c8e36ca069c1cf051e0d940e980d31a3503ee00d812b039a02cc50940f786e60e5474c40978696025a067c0f70676033c1b98db281ef3dd47af83951b51033e1b3833a814b35ec6bc83671af9025e10a81c4812b198c0cf81b8810b1c0c1368d3e81070c9c6bd4065830a062c72d405b8366061c69f403587d208e200bc06500b6005c01a8135010602541b98cd5012e07f404280f6812f00d400b80a4812b019402d8017006a04d43e08e65030a006a042c04b20263b14191848480cb01946dc8017006a2f2c02d8135010607f404b804b05a9019600b8035026a016c809804b012d016e01a801700b6365c6d083671b55016e02d832f06e63d8202dcf6f072a3d6201ac017006a016c1998065031a11fc04281051bc102161ca81051bd500ae0d281f9005501960d281f901060614032802b923a143423f847300560cc2032ce6d072a399202dc01702a200d4082843f036a37d201ac1b51b7100ae027811710c2471a00bc02b002e00d40da8db905ea06d47c24035802e00ac0d681ba802f39d4591820f0c3a0b7c808808301f600d428f81b90c8e00d400b8331039e116c2dd8644806b068c0cf80ce8057043c01a811f012a400c0ac817b1dfe077402d802b010a077c10f84950aca3e2c05d8e6d1bd6438c18c82b1105a33f43018ea11c8209ac05082eb0222027c185402ba0063bfc041920110663a8405082eb00ca1e7c3d0879321ba05fc28a820f0a3e02ec8968485092a39b46f58ee1116a00ac2ec85b903d6401c15485fe82ff020c19a8f6f05620404720417b80b2056601a8f4b021e0d1401a8f4b0c3a0b7c71b809502023d12087c03502b23d2c892810e82b30fd415b800d200e16e405d83f0823f338465685f10509043e0bf818c812b00d46c78dab00b317c45919011001a02ec8bb403580b2363c04a852b006a247408f818c806b025405d84951abe17842958d4d0a52028428f820f179618bc04184851a42400c01a8d6f03be01943cf879303d60aa438e8db521f2078a04ac2030a160d3c6da4059865e0d3402c809507ea020c19a82030a1a39a40bd92011d35025602c832f010614ac04a83350469025648e811e80b30cbc041818d066a0d4428a80bb0a5214ac24a80a11d36000c8ee900300b217841148efd05d601943cf87a10f2643740f5912d02b20aa4734810f01290d46041818d066a080c2858f77069f20cc91a4203a012438c2dc8202866b06940fc8473066a0cc428f900921c60064273434d865e3d140da8f5486670ccc7a58d8f072a3cea199c33305ea0d4c6cb417f9d1205fc6c741ed83da34e20cec099069a0d3c0ce8d9b065e3d721a7c1b51eda06d41ca8dbe869b3d9404c8db106ba0dcc7a78f73034a05fc0c28ea31cde137c286804f022612ec430403788ea00da1a2c1cf0c8d0d0e1ca83671a710cee7b3832f1b390cde1a586070691) (ReplayFast.packedGroup 6 0x35e204dc32d0016018c037c0870035018e14c8297039211746bd8d810936183c01e840d0fbe200c20586af1afe05bc6c3403d80d2018c6b382791a55002e01e80992336002c07281e7054a090201ec03d0016007c02fc291007f3e744b8403d807a0264222800b00ee067c0dc82d10cc616dc108403d807a07f40058c1500ee067c14b801b02be03d40638354807b002c14b8075130500a631d863d0135002e04c81e700160aac04c844f00ee1a1c04c884507d60bc42b4806b231a039c1e5809104e60a0413c800b076602cc0e88193014600340b5900105a204ec014862d20520b5c20380bf01d6073400d40298612451c1bb82db0786097c173839c801738848cd84ef0146026403b845d089e111400d803d00de1e1c0488851231a00a41dd81db22b200fc1ab81e1044e396c6ec8e831e1a027c00587cf22f900fe00d800d028a00fc07e805f044e37e40be8e0280bf38cc7138dff00be38a201fc03f044e371c6eb85191bb900fe6f78dc90a32377a01ec03d0512007c03b8099089e466c27780a3001a029c1608659007e0c5c85d83a101bd00fe00d8715067e0ae40a2810d01fa12740a38dc6807b0264222844f233613bc0518077001a051406e803f10a21e1c01e809505320524364830f1be60cb438a810d029a0c3204ac0cb12e100f601e8095053100f60a2814901de1b8413f812b062e0cb4086811d007a3a0a08ec5190a4a1274719410d9d02194c78b40ef82861afc316830f1be61c5206ec0d3233608644b840a3813201dc0cf844501460a240af855d0422029e03a9156814701dc04c844501c20d241a580a301ba082c05340e18ad605b417740dd84660a2c14e83af109208740bb40a781320d24227800d033e0a6434e801b0c5a0c0c0538b4b045a07442d240a78132006c22280770cc60b342d240a386960d2414e83af0132079c222807701460a640a187110a12123a051c8490bda44ca03bc1c9013101262238098803301fc7d1400d801a10b4006801900ee01240e4821120ae15742b480a30c5607240cf810d02be0d241a582990d460a5a051c00d003208442ae823900ee01240e4819f0bda028c086815f0531028e0f387f680ef003421c800d085a003400f8019009207240cf821120ae08e42b48459028646ec3138405087635541a581a71aaa0d24069897107620cdc100805302820944051401981c201dc06e8291001a03bc05380490392067c069842d03ce1fdc4bf8d5500f60d241a583af053a095408e822b0c0204bc33185550032065c202823b003607540e68416825f072421681e7075e0a7412a811d0c0205543fb819f08f6050c313840509421f440cc856d229e07448c98286823b1fdc37f90af0b9e3fec2f3831a81df037403b829881bb0374070c07110a1037600680a70092079c3fb8d55078a079c3fb80208137067c04d40a78872003204dc07d1f2e19c43204077801a10e4006843b00ee012400681c9033e079c3fb82610cc6026c6aa80cb0192007c4b882c30691026e03d8d5512fe057c127825d0dca0a5a03dc0ef013614b410d8c7c8093012403bc42d0019012600680a700ee03742dc8403080a012460681c900f6011447580e100ce007c8b740e1842215740e4813b0531012689381c904720bbc2aa8049033611640fb81f5004e0aec129811d05f603841a440dd801a0724053807700f601f42fc823903ce3fec131804520a60b2c09891cc80f7067c03d40a78392067c30e842f0be601f403dc4571f2e3034178407780ee00340e4843b085a079c3fb8045028a0374053823900f62db405985b90b9e04bc7fd85e7062e0cb426b816902eb040404385891c6505a615a8d84814f00340e4842d008a03742ae80770532303409d4077801a10b403b407b839205a411c40778392011406e84570aba007c162916f0472012403a80a6808b096c12c8238801b01dc6ae800d00f601120b4c049014d01ee00d801f02e90036088804500ee35740b4800d00f60f1405d81a303e20b2c04641a39f3a006c40a82b2832301f411b81f482d30f146ae90070b72449c900808d8566006a022c077032201148018d5d011a20cc9008317065a072c0da8462811b0444107807700120d241a5808d0a5e05a40cb8971049618a2046c077069202ec80188330346023406b8296811b13cc14840778322400c4199201035202642bc8349066e068c1d880f308d6190c195808d052e035c0a484e5093e01dc6d641a9832204441079003033e02642bc815f200606d401041a3875e0cda0c8d1191646083c0cf811f0c8d01168b3804482bf0f140dc40778d920082022c045200601dc0af897f0669057e03b80d304f901de03b80d3092901de8018045000e067c6aa815f078a000c41981fd0692064403b846508f2095c4b8415f833e034c0af4191808a034c29f849512fe12020bfcd7b17823c6a0bdc1e7010505e60e680ea818b03140bc85dc817b423c05e91cc805f17840174019833e15cc7fd807d0032115c81e416f8d061d620b5c1d10599048e34581230141058628881bf07bd0566381816108fe05641468ded020a36ba0b0c70302b205820b1c1f9036a1c0c0ac8013033e0584239856d17b233941ca8cc482c30a347b18f4d06ba36ba054c0a904e608ba0acc4f9037e03aa0a4c01f02b1051e0a4814682bf0ba429f41598036)) (q (ReplayFast.packedGroup 6 0x160008e9f01ae112426a400180023a3c0068005003a3a5c1b980491aa50076002800d000201647474005801a00047478ea5065e0d9c6a98e9722160014758871d1d65003600080171d1d00060068001089e02640064001801a12ac07d843b0002003474b81170292126c24e8ead1c120a040724001895603ec75283db0002373c24782f1020e03f422c8d531c1231a421d806b01e239e474b8279003a39fa000c4ab01f6079c75285df00021aac35986b11d523ab413080211caa00ec2518e7f029e3a5c2b781151c1204046a940218046039c010402380ea469c0818e088043011c8ec80cc800312ac07d8ea507b6008c22e81e70002354c0498031020238242b78ead0c0a10d43fb80208003008c22e8ea5095603ec21d8e970002126c24e8ead1c1201ac62f4023895603ec006843b022e052474b849d1c12383415f91728043088c73f4017888a10f474f800d8216354a005cd53189210cc17a8e8f00160cd4159818c801710cc01582f51d1d000e005800d002e000c04981c90651000e069819f0006035c0e4847f08e611f40fc802b04fa004c0888fbf00420a6455982f906be149c0db89708043034c001847d04ce456c0e4802b0222002c009827d036a11cc0cf802101620db4293808c80430084001847d04ce0724015847f1f7e034c13e80d7002e002c00683470af200a40ac4021800611f413381c9005611fc7df81110016034c13e81b501ae005c00690fd0536058c00d85210565000e00b800b004600cc001802100f61edc028824d06820f32001c00303ce456401180330752000c00d83e90016005c006867701a600d413c82710512082c104827b0f6e085c2b984570cba20a42468487049202bc09f8027054607cc1df86d30206019201ac0230066007c001801b07d2002c00b800d0cee034c0cf829301ea0e2c17982370dfe085c1069135006a23e405480f30a9a09240e8829520ea057c21582d902f22f4c2a08225036500d600b800b04ee021c07f82ad0e3a18fc69940338046000c0f3800b0e2a00cc01e82891ff200d201ec0230066007c14982790006079c38a800b006b09dc03a80a68067008c00181e70e2a007c0058017001a00cc14487b7004335541e2802080670a4c07a82370c5a085a011c003006a00cc00b800b001a052401e80231aaa01ec4bf897101ee13941a4834b0726127423580f304e612ba011c03f007a000c01980230daa017c0f39159028a005c005800d04f209c488b821704160cb41a4817102d205d40bf4023807e00f400b8022807f00cc00183e902aa059c04a8290807b00cc01f87b68047002c37080530692008a019c1d10016005c00680030cee034c0cf81b9006600f41f0834907620af40db87d1032d00ce0cf81d10372000c1f4800b002e003433b81e70d921b540718715069200a46aa862d032100a60878ff906420902001c0290222083c0698495002e002c006819f000635544bf815f0692018c1a5400380060444107819f0066057c0bd80790302006a019c007008a0a5c14c820b041209ec11b807d07de17ec46a83c10d461d6404b402981a612540888017001600340a4801f0052011402780530dc2075c0194053803e19f41698142809f03dc272837309360d9c6d64045865a0d240414033a1fa25c47ce804f05221f34104813503fe13ea014c017001600340674017802e00a4088820f01ae067c08f40178c8e00d432381e700aa191c0e4847101a6067c022818f00ce005c1e2815f0cc602948b540178c8e079c0698045031e019c0e4847101c2006c005819f00c20ea40298017062e179458e85170cc602ac15080c4802f0114030805301a6063c033801b002e01bc8aa8b1d03ca0a2401980a480df034c022806100a6191c0f3830121620a840e4847101c2006c00b851705de052c2b48289049e0e2c052815d0067031c019405381a6063c0338647039211c4070801b002e002c0cf81d101660a5413b813f0fa20fdc03f85a7194601941718053051215b40d78ebd013e02dc037808480c3034c022818f00ce191c0e4847101c2079c005819f01460744059829504ee0eb45da919f045e06e414483c301da451403085168147006c04380a2808b081432381e7039211c4005819f00ea01140af855d03a20bc405e80a782c20ab2022c64703ce006c0438205002e002c02280a382e2051419f8168808b0e2414a827700e63da200bc00b0be6005c23886470c82079c5ea8045006a145c0fa8c5703ca006c03380c104de0c044758188802f028c005819f01ae00a400b81110d9a0ba2051c0d30cbe2f5428b80d7237a00a606b84430051027e0e4800d0016024c014819f0cbe1abc33181b9006a00ce005801b0d760f14019818b026d00d601e834906960a740e4800b052e0a641d7803517921e14031856905e2026e13082ee80c70a5c1d7829d0f0a11c403d403d8016026c14b8299006a00f423887431aaa01ec3518050807b026c14b8299006a00f400581c9008a042c2c94035875e072413d82790416082411b80c30bda01f401a83e90192038417780270ad217ba01ec03d067e006a01ec09b05c2002c00681c91af2018c6bc8d7b052e0a0413d8269007a34ac6b3849d0c2e0914103409b865a0a5c14c809b001609ec04f86bb1aa9027e00581c90502096407c409b865a002c006809b00de) (ReplayFast.packedGroup 6 0x36000c0068015052a005c1d6803f000e079c0b9811902362ed4073826f032600041508013034a0724005878d007a001414483890021000e00380e703ce005c000801d0e5e002438a800f0006006406d81248033005c00381e7001a005414a80010542007400c80ed001e15a404d401d801a005414a8017075a00fc00381e702e6046c13b80010542003c0ca8c9f00320a24076400f800e079c00b8715001a00541d6803f052a05cc00082a1001e1e340b281088033003400a826f000e079c0a280e7002e0004150800f0e2a042428884770e1e00ac5a74007822202240068015052a0004007852b000e35040da80250115001e00680010542009400e800d002a0a5429580070112003c6d98187036a06c401782a70096174200bc0d3002e003400a83a9007e43f414a827704de064c00c838b003e0f14485802301520dda00fc021063a0cfc00f4019801a005413780170e06000400780190042009c0c5805a804f003400082a102f10086381800d00020a8400781790365007e381800d00020a84007812d01d212b40c58d3e803300341d4803f21fa0a5413b8193078a0efc4858023220e00d200bc00d002a43f414a827704de064c000838906820a6c14e80b5091a0084019841f19a500060008015802e0e0a000c00d002a006400080e7027d000600c800d052a09dc00a800101ce328c2a44001801a0a54089827700e6007c0b9829d06820e2400080c10b920a24010810f02720ff439787110101007e0f38019801a0a5400a8001001e00641da8111004a14ac0174019803e001c0068295022609dc03980bb003205ca00fc00d002a007a000c001002e007e069813e802f01d40064001801a01d4013811101ce009c00b800d0682205481182950001005e0138111002e00341c490d9004e044407388152172007c144809d0001007e013811101ce056c006838921b2205485c801f00ce00b400091390971007e00f800f0af6011c01b8dcb1a42060c6ed402783ce022400780251b660076132832b039a009a007c09901ce007c0078aa3001a00740338031054200a486d803909f200ec020833f0c6a0c1c7944041803e003c531403b803e39cc7c38635025100e60188039001e007400682d9000100c68cd800d008201d409e401d8132079c04c80e7001a007438a86e7006200ec8ac81c08077003400e80310e2a003c03688cb01220a6a018d0fb006100760078039003a010c006800f0072000404c80570e060684060803a8073079c04c40318e06136c1c780c1011d0006000801f07bd00a601c800f81320034007826f002a00a4073800a8053003413b80e5108a003c19c82a904de00540cf8043005200ec144804500060c1c074400f801a0a5413b826f001e026442281e7005240040728031051201140018ac08087039c04c400f81a6003a008c00d04de1c0c00a80370085003e0068277002a38341378845001e00dc00887030087010c05c81791be10046006827701320a541fd8845075a00fc048829b03ce0042007c00f001a09dc144822e80670e4400481ef0091005e0cf81c90065002e00b800a805b005c0164005800a02b2024c00501a9011e00b81aa808b005c2ed4043802e017201fc005212100f60028bbc807700141164039802e260a01bc0170d1500d600b8292806700140dc4031852a09dc00a8389068202a45ce8569000e02d426f82af042100be0da8092805b0684068402b870e054a014c0770795009e00b8a0e804b005c3234023802605da010c3b3053d002e154813f0e06008406c81cd147603ac0058a4c8043073452380210de6051487e838280431bf409382a90e0604fc0e68157144e2d54005c4c51ce606d47354005800a01d40e8800a800b001400fc1c3003500160e88005151d00661c4827701522e72000c0010036071c0a2400182e2006c38a801f0042006414481171d3a135401281230182000200cc0190001008607a80c71d55006622e801b078a3a140c58187036a35447298e9d094e0cf40208ea31d2a06743c384451cfa006411080691c0e0b9474e86b3014231a401c8e76802f007c00b401da33613ba00bc01b001b0c7c05990a080170e0c00d400583aa006a000c00b1d4a000474f800503920032005c0011d3e00140e4800b1d2e0e5403b8d528017000474f8005039211746248c4d001604840389003062a3b7c7568fc31cfe003c02182831b9e39e401b82431d5100160008e9f003a001475280d71892313407381f9034a112c0c68d530566062c74380171cf20b2c0268b0d0266116c86f879d09b63aa417e8ead1d621ab41364017804206340008e9f003a112c1598d53002e3a3c07380051d4a035c1148023161a009c648823f179a373c7ee81e906f1009e0c680011d3e007422582b301ce008c5868d53000a3a940f38021028a06142198e97002e3a3c6258c470f221e6482c90190b7e48dc8be84530b3204140ea802d0aea1a9c6e7860b12362f32011c01d00023a7c2258d53000a3a9411481e7028a06340c58e87056610cc74b80171d1e312c62382a9059e00bc75887910f321c7482c90190b7e48dc8be84530b3213ac7d984f1234900860c680011d3e00742258d530566039c0ad81051b9d007600081511d3d003600091191d3d))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28897 : (runProg 6 (evenMask 217) (s28897,get4 s28897 0) p28897).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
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
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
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
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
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
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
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
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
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
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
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
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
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
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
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
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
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
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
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
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4285 := (m.poolC true [19, 41] [16] 0 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4589 := (m.poolC true [37, 38] [16] 0 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4625 := (m.poolC true [38, 42] [16] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [12, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [12, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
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
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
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
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6131 := (m.poolC false [6, 33] [60] 0 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6289 := (m.poolC false [10, 63] [12] 0 0 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6291 := (m.poolC false [10, 63] [60] 0 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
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
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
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
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 63] [12] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6695 := (m.poolC false [54, 58] [60] 0 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h8 h16 h60 h63 h64 h72 h76 h80 h84 h88 h103 h108 h124 h127
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u24 := (R u88 Z1201 88)
  have u29 := Z1466
  have u93 := Z1467
  have u44 := (R u108 Z2242 108)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s28897 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3690,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z958,(R Z5074 u84 84),Z958,Z958⟩,⟨Z1789,Z6120,Z1789,Z1789⟩,⟨Z2574,Z7060,Z2574,Z2574⟩⟩,⟨⟨Z141,(R Z4084 u76 76),Z141,Z141⟩,⟨(R u88 Z1184 88),(R (R Z5246 u63 63) u127 127),(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨Z1965,Z6432,Z1965,Z1965⟩,⟨Z2779,Z7344,Z2779,Z2779⟩⟩,⟨⟨(R u8 Z360 8),(R (R Z4368 u63 63) u127 127),(R u8 Z360 8),(R u8 Z360 8)⟩,⟨Z1395,Z5464,Z1395,Z1395⟩,⟨(R Z2162 u44 44),(R Z6688 u64 64),(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R Z2994 u124 124),Z7620,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R u16 Z571 16),(R Z4916 u76 76),(R u16 Z571 16),(R u16 Z571 16)⟩,⟨(R u29 Z1505 29),(R (R Z5813 u63 63) u127 127),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2356 109),Z6835,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3393,Z7833,Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3756,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z998,Z5122,Z998,Z998⟩,⟨Z1831,(R Z6168 u64 64),Z1831,Z1831⟩,⟨(R u113 Z2612 113),Z7096,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z218,Z4146,Z218,Z218⟩,⟨(R u93 Z1287 93),Z5296,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z1989,Z6536,Z1989,Z1989⟩,⟨(R Z2835 u127 127),Z7383,(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨Z463,(R (R Z4551 u63 63) u127 127),Z463,Z463⟩,⟨Z1415,(R (R (R Z5565 u63 63) u103 103) u127 127),Z1415,Z1415⟩,⟨(R u108 Z2219 108),Z6726,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R u60 Z3061 60),Z7710,(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨(R Z719 u80 80),(R (R Z4945 u76 76) u84 84),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u29 Z1555 29),Z5958,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2412 109),Z6858,(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3503⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3816,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1102,(R (R (R Z5171 u63 63) u103 103) u127 127),Z1102,Z1102⟩,⟨Z1857,Z6280,Z1857,Z1857⟩,⟨(R (R Z2676 u84 84) u124 124),Z7158,(R (R Z2676 u84 84) u124 124),(R (R Z2676 u84 84) u124 124)⟩⟩,⟨⟨Z282,(R (R Z4186 u63 63) u127 127),Z282,Z282⟩,⟨Z1342,(R (R (R Z5351 u63 63) u84 84) u127 127),Z1342,Z1342⟩,⟨Z2044,Z6584,Z2044,Z2044⟩,⟨Z2871,(R Z7500 u64 64),Z2871,Z2871⟩⟩,⟨⟨(R Z509 u76 76),Z4615,(R Z509 u76 76),(R Z509 u76 76)⟩,⟨Z1440,Z5653,Z1440,Z1440⟩,⟨(R (R u108 (R Z2293 u76 76) 108) u124 124),(R Z6763 u64 64),(R (R u108 (R Z2293 u76 76) 108) u124 124),(R (R u108 (R Z2293 u76 76) 108) u124 124)⟩,⟨Z3196,(R Z7740 u64 64),Z3196,Z3196⟩⟩,⟨⟨(R u16 Z781 16),(R Z4991 u76 76),(R u16 Z781 16),(R u16 Z781 16)⟩,⟨Z1645,Z5998,Z1645,Z1645⟩,⟨(R u113 Z2510 113),Z6887,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3589⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3874,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u88 Z1137 88),(R Z5206 u84 84),(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨Z1936,Z6371,Z1936,Z1936⟩,⟨Z2737,Z7257,Z2737,Z2737⟩⟩,⟨⟨(R u8 Z310 8),(R (R Z4252 u63 63) u127 127),(R u8 Z310 8),(R u8 Z310 8)⟩,⟨Z1360,(R (R (R Z5381 u63 63) u84 84) u127 127),Z1360,Z1360⟩,⟨(R u109 Z2110 109),Z6656,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2887,Z7552,Z2887,Z2887⟩⟩,⟨⟨Z551,(R (R Z4708 u63 63) u127 127),Z551,Z551⟩,⟨(R u93 Z1488 93),(R (R Z5746 u63 63) u127 127),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2321 109),Z6802,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3317,Z7782,Z3317,Z3317⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z5030 u76 76) u103 103),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1734,Z6036,Z1734,Z1734⟩,⟨(R u49 Z2526 49),Z7004,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3647⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3710,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z979,(R (R Z5080 u84 84) u103 103),Z979,Z979⟩,⟨(R Z1813 u103 103),Z6132,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u49 Z2578 49),(R Z7067 u64 64),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u8 Z159 8),(R Z4095 u76 76),(R u8 Z159 8),(R u8 Z159 8)⟩,⟨(R u88 Z1229 88),(R (R Z5257 u63 63) u127 127),(R u88 Z1229 88),(R u88 Z1229 88)⟩,⟨Z1970,(R Z6448 u64 64),Z1970,Z1970⟩,⟨Z2783,Z7357,Z2783,Z2783⟩⟩,⟨⟨(R u16 (R u8 Z368 8) 16),Z4426,(R u16 (R u8 Z368 8) 16),(R u16 (R u8 Z368 8) 16)⟩,⟨Z1402,(R (R Z5480 u63 63) u127 127),Z1402,Z1402⟩,⟨(R u108 Z2175 108),(R Z6700 u64 64),(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨Z2999,(R Z7632 u64 64),Z2999,Z2999⟩⟩,⟨⟨Z579,(R Z4923 u76 76),Z579,Z579⟩,⟨(R u93 Z1527 93),Z5845,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2360 109),Z6839,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3422,(R Z7842 u64 64),Z3422,Z3422⟩⟩⟩,⟨⟨⟨Z35,Z3762,Z35,Z35⟩,⟨Z1005,Z5133,Z1005,Z1005⟩,⟨(R Z1840 u44 44),Z6196,(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨(R u113 Z2616 113),Z7119,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u65 Z232 65),Z4155,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1307,Z5308,Z1307,Z1307⟩,⟨Z2001,Z6548,Z2001,Z2001⟩,⟨(R (R Z2839 u103 103) u127 127),(R Z7391 u64 64),(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨Z478,(R Z4559 u103 103),Z478,Z478⟩,⟨(R u60 Z1420 60),(R (R Z5597 u63 63) u127 127),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u108 Z2223 108),Z6735,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z3105,Z7720,Z3105,Z3105⟩⟩,⟨⟨Z724,(R (R (R (R Z4951 u63 63) u76 76) u84 84) u127 127),Z724,Z724⟩,⟨(R u93 Z1580 93),Z5966,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u108 Z2466 108),(R Z6862 u64 64),(R u108 Z2466 108),(R u108 Z2466 108)⟩,Z3527⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3826,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1119 u24 24),(R (R Z5182 u63 63) u127 127),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨(R u108 Z1861 108),(R Z6290 u64 64),(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨(R (R Z2680 u84 84) u124 124),(R Z7169 u64 64),(R (R Z2680 u84 84) u124 124),(R (R Z2680 u84 84) u124 124)⟩⟩,⟨⟨Z292,Z4210,Z292,Z292⟩,⟨Z1346,(R Z5357 u84 84),Z1346,Z1346⟩,⟨(R u8 Z2050 8),Z6596,(R u8 Z2050 8),(R u8 Z2050 8)⟩,⟨(R u88 Z2875 88),Z7518,(R u88 Z2875 88),(R u88 Z2875 88)⟩⟩,⟨⟨Z519,(R Z4627 u103 103),Z519,Z519⟩,⟨(R (R (R Z1464 u76 76) u84 84) u124 124),(R (R Z5671 u63 63) u127 127),(R (R (R Z1464 u76 76) u84 84) u124 124),(R (R (R Z1464 u76 76) u84 84) u124 124)⟩,⟨(R u45 Z2299 45),Z6771,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3207,(R Z7747 u64 64),Z3207,Z3207⟩⟩,⟨⟨(R u16 (R u8 Z785 8) 16),(R Z5003 u76 76),(R u16 (R u8 Z785 8) 16),(R u16 (R u8 Z785 8) 16)⟩,⟨Z1659,Z6010,Z1659,Z1659⟩,⟨(R u113 Z2514 113),Z6926,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3615⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3878,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1148,Z5218,Z1148,Z1148⟩,⟨Z1945,Z6382,Z1945,Z1945⟩,⟨Z2750,Z7267,Z2750,Z2750⟩⟩,⟨⟨Z340,(R (R Z4284 u84 84) u103 103),Z340,Z340⟩,⟨Z1378,(R Z5388 u84 84),Z1378,Z1378⟩,⟨Z2136,Z6668,Z2136,Z2136⟩,⟨(R u113 Z2928 113),(R Z7560 u64 64),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z557,(R (R Z4720 u63 63) u127 127),Z557,Z557⟩,⟨(R u93 Z1492 93),Z5759,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2325 109),Z6809,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3325,Z7789,Z3325,Z3325⟩⟩,⟨⟨Z906,(R (R (R Z5046 u63 63) u76 76) u127 127),Z906,Z906⟩,⟨Z1750,Z6064,Z1750,Z1750⟩,⟨(R u49 Z2531 49),(R Z7015 u64 64),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3654⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3721,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z984 u84 84),(R Z5086 u84 84),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1818,Z6146,Z1818,Z1818⟩,⟨(R u49 Z2588 49),Z7086,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R (R (R Z188 u72 72) u76 76) u84 84),(R Z4107 u76 76),(R (R (R Z188 u72 72) u76 76) u84 84),(R (R (R Z188 u72 72) u76 76) u84 84)⟩,⟨(R u88 (R (R Z1248 u72 72) u84 84) 88),(R (R Z5276 u63 63) u127 127),(R u88 (R (R Z1248 u72 72) u84 84) 88),(R u88 (R (R Z1248 u72 72) u84 84) 88)⟩,⟨Z1974,Z6510,Z1974,Z1974⟩,⟨Z2787,Z7362,Z2787,Z2787⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4510 u63 63) u127 127),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1407,(R Z5524 u103 103),Z1407,Z1407⟩,⟨Z2182,(R Z6712 u64 64),Z2182,Z2182⟩,⟨(R (R Z3046 u124 124) u127 127),(R Z7696 u64 64),(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z4932 u76 76),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1531 93),(R (R Z5852 u63 63) u127 127),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2365 109),(R Z6847 u64 64),(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3488,(R Z7848 u64 64),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3773,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u29 Z1056 29),(R (R Z5147 u63 63) u127 127),(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1848,Z6216,Z1848,Z1848⟩,⟨(R u60 Z2639 60),Z7125,(R u60 Z2639 60),(R u60 Z2639 60)⟩⟩,⟨⟨Z247,Z4163,Z247,Z247⟩,⟨Z1327,(R Z5320 u84 84),Z1327,Z1327⟩,⟨Z2033,Z6560,Z2033,Z2033⟩,⟨Z2846,(R Z7396 u64 64),Z2846,Z2846⟩⟩,⟨⟨Z492,(R (R Z4587 u63 63) u127 127),Z492,Z492⟩,⟨Z1425,Z5623,Z1425,Z1425⟩,⟨Z2235,Z6743,Z2235,Z2235⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7728,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z768,(R (R (R Z4965 u63 63) u76 76) u127 127),Z768,Z768⟩,⟨(R u93 Z1591 93),Z5978,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u108 Z2478 108),Z6872,(R u108 Z2478 108),(R u108 Z2478 108)⟩,Z3533⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3830,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u88 Z1125 88),(R (R Z5192 u63 63) u127 127),(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨Z1867,Z6352,Z1867,Z1867⟩,⟨(R u113 Z2708 113),Z7185,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R Z296 u72 72),Z4227,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1351,(R Z5366 u84 84),Z1351,Z1351⟩,⟨Z2070,Z6608,Z2070,Z2070⟩,⟨(R u88 Z2879 88),Z7531,(R u88 Z2879 88),(R u88 Z2879 88)⟩⟩,⟨⟨Z531,(R (R (R Z4648 u63 63) u103 103) u127 127),Z531,Z531⟩,⟨(R u29 Z1473 29),(R (R Z5697 u63 63) u127 127),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2312 45),Z6777,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3305,(R Z7758 u64 64),Z3305,Z3305⟩⟩,⟨⟨(R u16 (R u8 Z791 8) 16),(R Z5010 u76 76),(R u16 (R u8 Z791 8) 16),(R u16 (R u8 Z791 8) 16)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6018,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2518 113),Z6946,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3633⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4052 u76 76),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u88 Z1175 88),Z5225,(R u88 Z1175 88),(R u88 Z1175 88)⟩,⟨Z1950,Z6406,Z1950,Z1950⟩,⟨Z2763,Z7285,Z2763,Z2763⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R (R (R Z4310 u63 63) u84 84) u127 127),(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1385,(R Z5401 u84 84),Z1385,Z1385⟩,⟨Z2153,Z6676,Z2153,Z2153⟩,⟨Z2946,Z7584,Z2946,Z2946⟩⟩,⟨⟨(R Z561 u76 76),(R Z4904 u76 76),(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u93 Z1496 93),(R (R (R Z5767 u63 63) u103 103) u127 127),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2331 45),Z6814,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3335,Z7805,Z3335,Z3335⟩⟩,⟨⟨(R Z930 u84 84),(R (R (R Z5056 u63 63) u76 76) u127 127),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1759,Z6080,Z1759,Z1759⟩,⟨(R u113 Z2551 113),Z7028,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3675⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3737,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z991,(R (R Z5101 u63 63) u127 127),Z991,Z991⟩,⟨Z1824,Z6154,Z1824,Z1824⟩,⟨(R u113 Z2602 113),Z7091,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R (R (R Z192 u72 72) u76 76) u84 84),(R (R (R Z4119 u63 63) u76 76) u127 127),(R (R (R Z192 u72 72) u76 76) u84 84),(R (R (R Z192 u72 72) u76 76) u84 84)⟩,⟨(R u88 (R (R Z1253 u72 72) u84 84) 88),(R (R Z5284 u63 63) u127 127),(R u88 (R (R Z1253 u72 72) u84 84) 88),(R u88 (R (R Z1253 u72 72) u84 84) 88)⟩,⟨Z1982,Z6524,Z1982,Z1982⟩,⟨Z2810,Z7371,Z2810,Z2810⟩⟩,⟨⟨(R u65 Z446 65),Z4526,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1411,(R Z5543 u103 103),Z1411,Z1411⟩,⟨Z2209,Z6721,Z2209,Z2209⟩,⟨(R (R Z3050 u124 124) u127 127),(R Z7704 u64 64),(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩,⟨⟨Z671,(R (R Z4939 u76 76) u84 84),Z671,Z671⟩,⟨(R u93 Z1535 93),Z5874,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u45 Z2393 45),Z6853,(R u45 Z2393 45),(R u45 Z2393 45)⟩,Z3495⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3799,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u93 Z1082 93),Z5161,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u108 Z1852 108),Z6244,(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨Z2651,Z7137,Z2651,Z2651⟩⟩,⟨⟨(R u8 Z262 8),Z4175,(R u8 Z262 8),(R u8 Z262 8)⟩,⟨Z1333,(R Z5341 u84 84),Z1333,Z1333⟩,⟨Z2038,Z6572,Z2038,Z2038⟩,⟨(R (R Z2866 u24 24) u64 64),Z7493,(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩⟩,⟨⟨Z505,(R Z4592 u103 103),Z505,Z505⟩,⟨(R u60 Z1429 60),Z5645,(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u108 Z2273 108),Z6756,(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨(R Z3181 u64 64),Z7735,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R Z774 u80 80),(R Z4979 u76 76),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u88 Z1637 88),Z5990,(R u88 Z1637 88),(R u88 Z1637 88)⟩,⟨(R u113 Z2506 113),(R Z6877 u64 64),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3543⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3861,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u88 Z1133 88),(R Z5197 u84 84),(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨(R u109 Z1906 109),Z6366,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2720 113),Z7238,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z300,Z4247,Z300,Z300⟩,⟨Z1356,(R (R Z5374 u84 84) u103 103),Z1356,Z1356⟩,⟨(R (R Z2081 u72 72) u103 103),Z6620,(R (R Z2081 u72 72) u103 103),(R (R Z2081 u72 72) u103 103)⟩,⟨Z2883,Z7542,Z2883,Z2883⟩⟩,⟨⟨Z536,(R (R Z4691 u63 63) u127 127),Z536,Z536⟩,⟨(R u93 Z1484 93),(R (R Z5716 u63 63) u127 127),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2316 109),Z6797,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R (R Z3312 u124 124) u127 127),Z7771,(R (R Z3312 u124 124) u127 127),(R (R Z3312 u124 124) u127 127)⟩⟩,⟨⟨(R u16 (R u8 Z797 8) 16),(R (R (R Z5020 u63 63) u76 76) u127 127),(R u16 (R u8 Z797 8) 16),(R u16 (R u8 Z797 8) 16)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6026 u64 64),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2522,Z6984,Z2522,Z2522⟩,Z3641⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4062 u76 76),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u88 Z1180 88),(R (R Z5234 u63 63) u127 127),(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨Z1957,Z6420,Z1957,Z1957⟩,⟨Z2774,(R Z7319 u64 64),Z2774,Z2774⟩⟩,⟨⟨(R u8 Z354 8),Z4354,(R u8 Z354 8),(R u8 Z354 8)⟩,⟨Z1391,Z5434,Z1391,Z1391⟩,⟨(R Z2157 u44 44),Z6682,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R u60 Z2959 60),Z7599,(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨(R u16 Z566 16),(R Z4909 u76 76),(R u16 Z566 16),(R u16 Z566 16)⟩,⟨(R u29 Z1501 29),(R (R (R Z5795 u63 63) u103 103) u127 127),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2336 45),Z6830,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3352,Z7810,Z3352,Z3352⟩⟩,⟨⟨Z934,Z5064,Z934,Z934⟩,⟨Z1763,Z6092,Z1763,Z1763⟩,⟨(R u113 Z2555 113),Z7047,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3684⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3691,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z959,(R Z5075 u84 84),Z959,Z959⟩,⟨Z1799,Z6126,Z1799,Z1799⟩,⟨Z2575,Z7062,Z2575,Z2575⟩⟩,⟨⟨(R u8 Z147 8),(R Z4086 u76 76),(R u8 Z147 8),(R u8 Z147 8)⟩,⟨Z1186,(R Z5250 u103 103),Z1186,Z1186⟩,⟨Z1966,Z6436,Z1966,Z1966⟩,⟨Z2780,Z7345,Z2780,Z2780⟩⟩,⟨⟨(R u16 (R u8 Z362 8) 16),Z4375,(R u16 (R u8 Z362 8) 16),(R u16 (R u8 Z362 8) 16)⟩,⟨Z1396,(R Z5473 u103 103),Z1396,Z1396⟩,⟨(R u108 Z2164 108),Z6692,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R Z2995 u124 124),(R Z7622 u64 64),(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨Z573,(R Z4917 u76 76),Z573,Z573⟩,⟨(R u29 Z1507 29),(R Z5828 u103 103),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2357 109),Z6836,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3395,Z7835,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3758,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z999,Z5123,Z999,Z999⟩,⟨Z1834,Z6170,Z1834,Z1834⟩,⟨(R u113 Z2613 113),Z7101,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u65 Z221 65),Z4148,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u93 Z1292 93),(R (R Z5297 u63 63) u127 127),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z1994,Z6538,Z1994,Z1994⟩,⟨(R Z2836 u103 103),Z7386,(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨Z471,(R (R Z4552 u63 63) u127 127),Z471,Z471⟩,⟨Z1416,Z5567,Z1416,Z1416⟩,⟨(R u108 Z2220 108),Z6728,(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨(R u60 Z3067 60),(R Z7711 u64 64),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨(R Z720 u80 80),(R (R Z4946 u76 76) u84 84),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u29 Z1564 29),Z5960,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2421 109),Z6859,(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3505⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3818,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1114,Z5174,Z1114,Z1114⟩,⟨(R u108 Z1858 108),Z6284,(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨(R Z2677 u84 84),Z7165,(R Z2677 u84 84),(R Z2677 u84 84)⟩⟩,⟨⟨Z283,(R (R Z4187 u63 63) u127 127),Z283,Z283⟩,⟨Z1343,(R Z5352 u84 84),Z1343,Z1343⟩,⟨(R u8 Z2045 8),Z6588,(R u8 Z2045 8),(R u8 Z2045 8)⟩,⟨Z2872,Z7514,Z2872,Z2872⟩⟩,⟨⟨(R Z511 u76 76),(R (R Z4619 u63 63) u127 127),(R Z511 u76 76),(R Z511 u76 76)⟩,⟨(R (R Z1460 u76 76) u84 84),Z5654,(R (R Z1460 u76 76) u84 84),(R (R Z1460 u76 76) u84 84)⟩,⟨(R (R u108 (R Z2294 u76 76) 108) u124 124),Z6766,(R (R u108 (R Z2294 u76 76) 108) u124 124),(R (R u108 (R Z2294 u76 76) 108) u124 124)⟩,⟨Z3202,Z7742,Z3202,Z3202⟩⟩,⟨⟨(R u16 (R u8 Z782 8) 16),(R Z4997 u76 76),(R u16 (R u8 Z782 8) 16),(R u16 (R u8 Z782 8) 16)⟩,⟨(R u88 Z1647 88),Z6000,(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R u113 Z2511 113),Z6890,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3591⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3875,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1138,(R (R (R Z5207 u63 63) u84 84) u127 127),Z1138,Z1138⟩,⟨Z1937,Z6372,Z1937,Z1937⟩,⟨Z2743,Z7259,Z2743,Z2743⟩⟩,⟨⟨Z315,(R Z4254 u84 84),Z315,Z315⟩,⟨Z1368,(R (R Z5382 u84 84) u103 103),Z1368,Z1368⟩,⟨(R u109 Z2122 109),Z6660,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2893,Z7554,Z2893,Z2893⟩⟩,⟨⟨Z554,Z4715,Z554,Z554⟩,⟨(R u93 Z1489 93),(R (R Z5752 u63 63) u127 127),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2322 109),Z6803,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3318,Z7784,Z3318,Z3318⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z5032 u76 76) u103 103),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1735,Z6052,Z1735,Z1735⟩,⟨(R u49 Z2528 49),Z7011,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3649⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3712,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z980,(R Z5081 u84 84),Z980,Z980⟩,⟨(R Z1814 u103 103),Z6136,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u49 Z2579 49),Z7082,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u8 Z160 8),(R Z4096 u76 76),(R u8 Z160 8),(R u8 Z160 8)⟩,⟨(R u88 Z1231 88),Z5263,(R u88 Z1231 88),(R u88 Z1231 88)⟩,⟨Z1971,Z6496,Z1971,Z1971⟩,⟨Z2784,Z7359,Z2784,Z2784⟩⟩,⟨⟨(R u16 (R u8 Z371 8) 16),Z4454,(R u16 (R u8 Z371 8) 16),(R u16 (R u8 Z371 8) 16)⟩,⟨Z1403,(R Z5484 u103 103),Z1403,Z1403⟩,⟨(R u108 Z2176 108),Z6704,(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨(R u60 Z3002 60),Z7688,(R u60 Z3002 60),(R u60 Z3002 60)⟩⟩,⟨⟨(R u16 Z582 16),(R Z4924 u76 76),(R u16 Z582 16),(R u16 Z582 16)⟩,⟨(R u93 Z1528 93),(R (R Z5846 u63 63) u127 127),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2362 109),Z6840,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3427,Z7844,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3763,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1009,(R (R Z5137 u63 63) u127 127),Z1009,Z1009⟩,⟨Z1845,Z6200,Z1845,Z1845⟩,⟨(R u113 Z2617 113),Z7120,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u65 Z233 65),Z4156,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1321,(R (R Z5309 u63 63) u127 127),Z1321,Z1321⟩,⟨Z2030,Z6550,Z2030,Z2030⟩,⟨Z2840,Z7393,Z2840,Z2840⟩⟩,⟨⟨Z480,Z4563,Z480,Z480⟩,⟨Z1421,Z5601,Z1421,Z1421⟩,⟨(R u108 Z2224 108),Z6737,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z7722 u64 64),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u16 Z729 16),(R Z4952 u76 76),(R u16 Z729 16),(R u16 Z729 16)⟩,⟨(R u93 Z1581 93),Z5968,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u108 Z2467 108),Z6869,(R u108 Z2467 108),(R u108 Z2467 108)⟩,Z3528⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3827,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1121 u24 24),(R (R Z5186 u63 63) u127 127),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨(R u108 Z1862 108),(R Z6291 u64 64),(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨Z2681,(R Z7171 u64 64),Z2681,Z2681⟩⟩,⟨⟨Z293,Z4212,Z293,Z293⟩,⟨Z1347,(R Z5359 u84 84),Z1347,Z1347⟩,⟨Z2051,(R Z6598 u64 64),Z2051,Z2051⟩,⟨(R u88 Z2876 88),Z7519,(R u88 Z2876 88),(R u88 Z2876 88)⟩⟩,⟨⟨Z522,(R Z4643 u103 103),Z522,Z522⟩,⟨(R (R (R Z1465 u76 76) u84 84) u124 124),(R Z5681 u103 103),(R (R (R Z1465 u76 76) u84 84) u124 124),(R (R (R Z1465 u76 76) u84 84) u124 124)⟩,⟨(R u45 Z2301 45),Z6773,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3208,Z7754,Z3208,Z3208⟩⟩,⟨⟨(R u16 (R u8 Z786 8) 16),(R (R Z5004 u76 76) u103 103),(R u16 (R u8 Z786 8) 16),(R u16 (R u8 Z786 8) 16)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6012,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2515 113),Z6927,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3617⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3879,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1167,Z5220,Z1167,Z1167⟩,⟨Z1946,Z6384,Z1946,Z1946⟩,⟨Z2754,Z7269,Z2754,Z2754⟩⟩,⟨⟨Z343,(R Z4285 u84 84),Z343,Z343⟩,⟨Z1380,(R (R (R Z5389 u63 63) u84 84) u127 127),Z1380,Z1380⟩,⟨Z2144,(R Z6670 u64 64),Z2144,Z2144⟩,⟨(R u113 Z2933 113),Z7580,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z558,(R (R Z4730 u63 63) u127 127),Z558,Z558⟩,⟨(R u93 Z1493 93),(R (R Z5760 u63 63) u127 127),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2326 109),Z6810,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3328,(R Z7790 u64 64),Z3328,Z3328⟩⟩,⟨⟨Z907,(R Z5047 u76 76),Z907,Z907⟩,⟨Z1751,Z6068,Z1751,Z1751⟩,⟨(R u49 Z2532 49),Z7022,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3656⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3722,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z985 u84 84),(R (R (R Z5087 u63 63) u84 84) u127 127),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1819,Z6148,Z1819,Z1819⟩,⟨(R u49 Z2589 49),Z7087,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R (R Z189 u72 72) u76 76),(R Z4114 u76 76),(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨(R u88 (R (R Z1250 u72 72) u84 84) 88),Z5280,(R u88 (R (R Z1250 u72 72) u84 84) 88),(R u88 (R (R Z1250 u72 72) u84 84) 88)⟩,⟨Z1975,Z6512,Z1975,Z1975⟩,⟨Z2797,Z7364,Z2797,Z2797⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4512 u63 63) u127 127),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1408,Z5526,Z1408,Z1408⟩,⟨Z2187,Z6717,Z2187,Z2187⟩,⟨(R (R Z3047 u124 124) u127 127),Z7697,(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z4933 u76 76),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1532 93),(R (R Z5856 u63 63) u127 127),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨Z2382,Z6848,Z2382,Z2382⟩,⟨Z3489,(R Z7851 u64 64),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3774,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u93 Z1070 93),(R Z5149 u103 103),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u108 Z1849 108),Z6228,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R u60 Z2645 60),Z7126,(R u60 Z2645 60),(R u60 Z2645 60)⟩⟩,⟨⟨(R u8 Z251 8),Z4164,(R u8 Z251 8),(R u8 Z251 8)⟩,⟨Z1328,(R Z5328 u84 84),Z1328,Z1328⟩,⟨(R u8 Z2034 8),Z6564,(R u8 Z2034 8),(R u8 Z2034 8)⟩,⟨Z2852,(R Z7397 u64 64),Z2852,Z2852⟩⟩,⟨⟨Z502,(R (R Z4588 u63 63) u127 127),Z502,Z502⟩,⟨(R u60 Z1426 60),Z5633,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨Z2241,Z6745,Z2241,Z2241⟩,⟨Z3158,(R Z7731 u64 64),Z3158,Z3158⟩⟩,⟨⟨(R Z771 u80 80),(R (R Z4971 u76 76) u103 103),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u93 Z1593 93),Z5980,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R Z2485 u80 80),(R Z6873 u64 64),(R Z2485 u80 80),(R Z2485 u80 80)⟩,Z3538⟩⟩,⟨⟨⟨Z87,Z3831,Z87,Z87⟩,⟨Z1127,(R Z5194 u84 84),Z1127,Z1127⟩,⟨(R u45 Z1873 45),Z6358,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u113 Z2713 113),Z7186,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R Z297 u72 72),Z4228,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1353,(R Z5368 u84 84),Z1353,Z1353⟩,⟨Z2073,Z6610,Z2073,Z2073⟩,⟨Z2880,Z7533,Z2880,Z2880⟩⟩,⟨⟨Z533,Z4667,Z533,Z533⟩,⟨(R u29 Z1474 29),(R (R Z5701 u63 63) u127 127),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2313 109),(R Z6778 u64 64),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3306,Z7761,Z3306,Z3306⟩⟩,⟨⟨(R u16 (R u8 Z792 8) 16),(R (R (R Z5011 u63 63) u76 76) u127 127),(R u16 (R u8 Z792 8) 16),(R u16 (R u8 Z792 8) 16)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6020,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2519 113),Z6951,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3635⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4054 u76 76),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u88 Z1177 88),(R Z5227 u103 103),(R u88 Z1177 88),(R u88 Z1177 88)⟩,⟨Z1951,Z6408,Z1951,Z1951⟩,⟨Z2768,(R Z7291 u64 64),Z2768,Z2768⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z4326,(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨Z1388,(R (R (R Z5407 u63 63) u84 84) u127 127),Z1388,Z1388⟩,⟨Z2154,Z6678,Z2154,Z2154⟩,⟨(R u60 Z2947 60),Z7585,(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨(R Z562 u76 76),(R (R Z4905 u76 76) u84 84),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u93 Z1497 93),(R (R Z5785 u63 63) u127 127),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2332 45),Z6815,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3339,Z7806,Z3339,Z3339⟩⟩,⟨⟨(R Z931 u84 84),(R Z5057 u84 84),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1760,Z6082,Z1760,Z1760⟩,⟨(R u113 Z2552 113),Z7029,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3677⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3738,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z992,Z5110,Z992,Z992⟩,⟨Z1825,Z6156,Z1825,Z1825⟩,⟨(R u113 Z2603 113),Z7092,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R (R (R Z193 u72 72) u76 76) u84 84),(R (R (R Z4120 u63 63) u76 76) u127 127),(R (R (R Z193 u72 72) u76 76) u84 84),(R (R (R Z193 u72 72) u76 76) u84 84)⟩,⟨(R u29 Z1255 29),(R Z5286 u103 103),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1983,Z6528,Z1983,Z1983⟩,⟨Z2817,Z7372,Z2817,Z2817⟩⟩,⟨⟨(R u65 Z447 65),Z4534,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1412,(R Z5551 u103 103),Z1412,Z1412⟩,⟨(R Z2211 u44 44),Z6722,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R Z3051 u127 127),Z7706,(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨(R u16 Z682 16),(R (R Z4940 u76 76) u84 84),(R u16 Z682 16),(R u16 Z682 16)⟩,⟨(R u93 Z1536 93),Z5942,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u45 Z2395 45),Z6854,(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3496⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3800,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u93 Z1083 93),Z5163,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u108 Z1853 108),Z6252,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨Z2660,Z7146,Z2660,Z2660⟩⟩,⟨⟨(R u8 Z263 8),Z4176,(R u8 Z263 8),(R u8 Z263 8)⟩,⟨Z1335,(R Z5342 u84 84),Z1335,Z1335⟩,⟨(R u8 Z2039 8),Z6578,(R u8 Z2039 8),(R u8 Z2039 8)⟩,⟨Z2867,Z7495,Z2867,Z2867⟩⟩,⟨⟨(R Z506 u76 76),Z4593,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R u60 Z1431 60),(R (R Z5646 u63 63) u127 127),(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R u108 Z2279 108),Z6758,(R u108 Z2279 108),(R u108 Z2279 108)⟩,⟨(R Z3182 u64 64),Z7736,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z776,(R Z4980 u76 76),Z776,Z776⟩,⟨Z1639,Z5992,Z1639,Z1639⟩,⟨(R u113 Z2507 113),Z6879,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3564⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3863,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u88 Z1134 88),(R (R Z5200 u84 84) u103 103),(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨(R Z1920 u103 103),Z6368,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u113 Z2726 113),Z7240,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u8 Z302 8),Z4248,(R u8 Z302 8),(R u8 Z302 8)⟩,⟨Z1357,(R Z5375 u84 84),Z1357,Z1357⟩,⟨(R Z2082 u72 72),Z6624,(R Z2082 u72 72),(R Z2082 u72 72)⟩,⟨(R u88 Z2884 88),Z7543,(R u88 Z2884 88),(R u88 Z2884 88)⟩⟩,⟨⟨Z537,(R (R Z4692 u63 63) u127 127),Z537,Z537⟩,⟨(R u93 Z1485 93),(R (R (R Z5731 u63 63) u103 103) u127 127),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2317 109),Z6798,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R (R Z3313 u124 124) u127 127),Z7773,(R (R Z3313 u124 124) u127 127),(R (R Z3313 u124 124) u127 127)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z5021 u76 76) u103 103),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1712,(R Z6028 u64 64),Z1712,Z1712⟩,⟨(R u49 Z2523 49),Z6987,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3642⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4070 u76 76),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u88 Z1181 88),Z5240,(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨Z1960,Z6426,Z1960,Z1960⟩,⟨Z2775,Z7324,Z2775,Z2775⟩⟩,⟨⟨(R u16 (R u8 Z355 8) 16),Z4355,(R u16 (R u8 Z355 8) 16),(R u16 (R u8 Z355 8) 16)⟩,⟨Z1392,Z5436,Z1392,Z1392⟩,⟨(R Z2158 u44 44),Z6683,(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨(R u60 Z2962 60),Z7606,(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨Z567,(R Z4910 u76 76),Z567,Z567⟩,⟨(R u29 Z1502 29),Z5800,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2337 45),Z6831,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3357,(R Z7811 u64 64),Z3357,Z3357⟩⟩,⟨⟨Z936,Z5068,Z936,Z936⟩,⟨Z1765,(R Z6100 u64 64),Z1765,Z1765⟩,⟨(R u113 Z2556 113),Z7054,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3686⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3707,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z960,(R Z5077 u84 84),Z960,Z960⟩,⟨Z1801,Z6128,Z1801,Z1801⟩,⟨(R u49 Z2576 49),Z7064,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z157,(R Z4087 u76 76),Z157,Z157⟩,⟨Z1193,Z5253,Z1193,Z1193⟩,⟨Z1968,Z6440,Z1968,Z1968⟩,⟨Z2781,Z7351,Z2781,Z2781⟩⟩,⟨⟨(R u16 (R u8 Z364 8) 16),(R (R Z4418 u63 63) u127 127),(R u16 (R u8 Z364 8) 16),(R u16 (R u8 Z364 8) 16)⟩,⟨Z1400,Z5474,Z1400,Z1400⟩,⟨(R u108 Z2166 108),Z6695,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R Z2996 u124 124),Z7625,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R u16 Z576 16),(R Z4919 u76 76),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R u29 Z1509 29),(R (R (R Z5831 u63 63) u103 103) u127 127),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2358 109),Z6837,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3413,(R Z7836 u64 64),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3759,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1003,Z5125,Z1003,Z1003⟩,⟨Z1837,Z6184,Z1837,Z1837⟩,⟨(R u113 Z2614 113),(R Z7106 u64 64),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u65 Z226 65),Z4151,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u93 Z1299 93),(R (R Z5302 u63 63) u127 127),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z1996,Z6540,Z1996,Z1996⟩,⟨(R (R Z2837 u103 103) u127 127),(R Z7387 u64 64),(R (R Z2837 u103 103) u127 127),(R (R Z2837 u103 103) u127 127)⟩⟩,⟨⟨Z472,Z4553,Z472,Z472⟩,⟨(R u60 Z1417 60),(R (R Z5580 u63 63) u127 127),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u108 Z2221 108),Z6729,(R u108 Z2221 108),(R u108 Z2221 108)⟩,⟨(R (R u60 (R Z3073 u44 44) 60) u64 64),Z7718,(R (R u60 (R Z3073 u44 44) 60) u64 64),(R (R u60 (R Z3073 u44 44) 60) u64 64)⟩⟩,⟨⟨(R Z721 u80 80),(R (R Z4947 u76 76) u84 84),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u29 Z1565 29),Z5962,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨Z2435,Z6860,Z2435,Z2435⟩,Z3506⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3823,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1117 u24 24),Z5176,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨(R u108 Z1859 108),Z6288,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R (R Z2678 u84 84) u124 124),(R Z7166 u64 64),(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩⟩,⟨⟨Z290,(R (R Z4188 u63 63) u127 127),Z290,Z290⟩,⟨Z1344,(R Z5353 u84 84),Z1344,Z1344⟩,⟨(R u8 Z2046 8),Z6590,(R u8 Z2046 8),(R u8 Z2046 8)⟩,⟨(R u88 Z2873 88),Z7516,(R u88 Z2873 88),(R u88 Z2873 88)⟩⟩,⟨⟨Z512,(R (R Z4620 u63 63) u127 127),Z512,Z512⟩,⟨(R (R Z1462 u76 76) u124 124),Z5656,(R (R Z1462 u76 76) u124 124),(R (R Z1462 u76 76) u124 124)⟩,⟨(R u45 Z2297 45),Z6768,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3205,Z7743,Z3205,Z3205⟩⟩,⟨⟨(R u16 Z783 16),(R (R (R Z5001 u63 63) u76 76) u127 127),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R u88 Z1650 88),Z6006,(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u113 Z2512 113),Z6896,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3613⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3876,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1140,Z5213,Z1140,Z1140⟩,⟨Z1940,Z6378,Z1940,Z1940⟩,⟨Z2748,Z7260,Z2748,Z2748⟩⟩,⟨⟨Z316,(R Z4276 u84 84),Z316,Z316⟩,⟨Z1369,(R Z5383 u84 84),Z1369,Z1369⟩,⟨(R u109 Z2128 109),Z6662,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u49 Z2895 49),(R Z7556 u64 64),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z555,(R (R Z4718 u63 63) u127 127),Z555,Z555⟩,⟨(R u93 Z1490 93),(R Z5753 u103 103),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2323 109),(R Z6805 u64 64),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3319,Z7785,Z3319,Z3319⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R (R (R Z5035 u63 63) u76 76) u103 103) u127 127),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1736,Z6058,Z1736,Z1736⟩,⟨(R u49 Z2529 49),Z7013,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3651⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3718,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z982,(R Z5083 u84 84),Z982,Z982⟩,⟨Z1815,Z6138,Z1815,Z1815⟩,⟨(R u49 Z2586 49),Z7084,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z161,(R Z4100 u76 76),Z161,Z161⟩,⟨(R u88 Z1236 88),Z5264,(R u88 Z1236 88),(R u88 Z1236 88)⟩,⟨Z1972,Z6500,Z1972,Z1972⟩,⟨Z2785,Z7360,Z2785,Z2785⟩⟩,⟨⟨(R (R u8 Z376 8) u24 24),(R (R Z4467 u63 63) u127 127),(R (R u8 Z376 8) u24 24),(R (R u8 Z376 8) u24 24)⟩,⟨Z1404,Z5499,Z1404,Z1404⟩,⟨(R u108 Z2177 108),(R Z6706 u64 64),(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R u60 Z3003 60),Z7689,(R u60 Z3003 60),(R u60 Z3003 60)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z4926 u76 76),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1529 93),Z5848,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u109 Z2363 109),Z6842,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3463,Z7846,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3765,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1014 u24 24),Z5141,(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨(R u108 Z1846 108),Z6204,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨Z2626,Z7122,Z2626,Z2626⟩⟩,⟨⟨(R u65 Z239 65),(R Z4159 u103 103),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1322,(R (R Z5312 u63 63) u127 127),Z1322,Z1322⟩,⟨Z2031,Z6552,Z2031,Z2031⟩,⟨Z2841,(R Z7394 u64 64),Z2841,Z2841⟩⟩,⟨⟨Z483,Z4583,Z483,Z483⟩,⟨(R u60 Z1422 60),Z5606,(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨(R u108 Z2225 108),Z6740,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7725,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z750,(R Z4955 u76 76),Z750,Z750⟩,⟨(R u93 Z1582 93),Z5974,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u108 Z2472 108),Z6870,(R u108 Z2472 108),(R u108 Z2472 108)⟩,Z3530⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3828,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u88 Z1122 88),Z5188,(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨Z1863,(R Z6292 u64 64),Z1863,Z1863⟩,⟨(R u49 Z2682 49),(R Z7172 u64 64),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R Z294 u72 72),Z4220,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1348,(R (R (R Z5362 u63 63) u84 84) u127 127),Z1348,Z1348⟩,⟨Z2067,(R Z6600 u64 64),Z2067,Z2067⟩,⟨Z2877,(R Z7521 u64 64),Z2877,Z2877⟩⟩,⟨⟨Z525,(R (R (R Z4646 u63 63) u103 103) u127 127),Z525,Z525⟩,⟨(R u29 Z1470 29),Z5688,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2305 45),Z6774,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3209,Z7756,Z3209,Z3209⟩⟩,⟨⟨(R u16 (R u8 Z788 8) 16),(R Z5007 u76 76),(R u16 (R u8 Z788 8) 16),(R u16 (R u8 Z788 8) 16)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6014,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2516 113),Z6930,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3619⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3881,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1169 u24 24),(R (R Z5221 u63 63) u127 127),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z1947,Z6392,Z1947,Z1947⟩,⟨Z2755,Z7278,Z2755,Z2755⟩⟩,⟨⟨(R Z347 u72 72),(R Z4288 u84 84),(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1383,(R (R (R (R Z5396 u63 63) u84 84) u103 103) u127 127),Z1383,Z1383⟩,⟨Z2145,(R Z6672 u64 64),Z2145,Z2145⟩,⟨(R u113 Z2934 113),Z7582,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z559 u76 76),(R (R Z4731 u63 63) u127 127),(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u93 Z1494 93),(R Z5761 u103 103),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2328 109),Z6812,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3331,(R Z7796 u64 64),Z3331,Z3331⟩⟩,⟨⟨Z908,(R (R (R Z5050 u63 63) u76 76) u127 127),Z908,Z908⟩,⟨Z1756,Z6070,Z1756,Z1756⟩,⟨(R u113 Z2549 113),Z7024,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3672⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3733,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z986 u84 84),Z5093,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1821,Z6150,Z1821,Z1821⟩,⟨(R u49 Z2590 49),Z7089,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R (R Z190 u72 72) u84 84),(R Z4115 u76 76),(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,⟨(R u88 (R Z1251 u72 72) 88),Z5281,(R u88 (R Z1251 u72 72) 88),(R u88 (R Z1251 u72 72) 88)⟩,⟨Z1976,Z6516,Z1976,Z1976⟩,⟨Z2803,Z7368,Z2803,Z2803⟩⟩,⟨⟨(R u65 Z440 65),Z4518,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1409,Z5528,Z1409,Z1409⟩,⟨Z2189,Z6718,Z2189,Z2189⟩,⟨(R (R Z3048 u124 124) u127 127),Z7699,(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4935 u76 76),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1533 93),(R (R Z5865 u63 63) u127 127),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u45 Z2383 45),Z6850,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3491,(R Z7852 u64 64),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3793,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u93 Z1076 93),(R (R Z5156 u63 63) u127 127),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1850,(R Z6230 u64 64),Z1850,Z1850⟩,⟨(R u60 Z2646 60),(R Z7127 u64 64),(R u60 Z2646 60),(R u60 Z2646 60)⟩⟩,⟨⟨Z256,Z4172,Z256,Z256⟩,⟨Z1329,(R (R Z5332 u84 84) u103 103),Z1329,Z1329⟩,⟨Z2036,(R Z6566 u64 64),Z2036,Z2036⟩,⟨(R (R Z2864 u24 24) u64 64),Z7490,(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩,⟨⟨Z503,(R Z4589 u103 103),Z503,Z503⟩,⟨Z1427,Z5636,Z1427,Z1427⟩,⟨(R u108 Z2269 108),Z6746,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R Z3179 u64 64),(R Z7732 u64 64),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R Z772 u80 80),(R Z4977 u76 76),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1606,Z5986,Z1606,Z1606⟩,⟨(R u49 Z2490 49),Z6875,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3539⟩⟩,⟨⟨⟨Z88,Z3854,Z88,Z88⟩,⟨Z1131,(R Z5195 u84 84),Z1131,Z1131⟩,⟨(R u45 Z1886 45),Z6360,(R u45 Z1886 45),(R u45 Z1886 45)⟩,⟨(R u113 Z2714 113),(R Z7187 u64 64),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z298,Z4236,Z298,Z298⟩,⟨Z1354,(R (R (R Z5372 u63 63) u84 84) u127 127),Z1354,Z1354⟩,⟨(R (R Z2079 u72 72) u103 103),Z6612,(R (R Z2079 u72 72) u103 103),(R (R Z2079 u72 72) u103 103)⟩,⟨(R u88 Z2881 88),Z7540,(R u88 Z2881 88),(R u88 Z2881 88)⟩⟩,⟨⟨Z534,(R (R Z4671 u63 63) u127 127),Z534,Z534⟩,⟨(R u29 Z1477 29),(R (R Z5704 u63 63) u127 127),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2314 109),Z6793,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3310,(R Z7762 u64 64),Z3310,Z3310⟩⟩,⟨⟨(R u16 (R u8 Z794 8) 16),(R Z5015 u76 76),(R u16 (R u8 Z794 8) 16),(R u16 (R u8 Z794 8) 16)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6022,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2520 113),(R Z6970 u64 64),(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z3637⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4055 u76 76),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u88 Z1178 88),Z5230,(R u88 Z1178 88),(R u88 Z1178 88)⟩,⟨Z1953,Z6412,Z1953,Z1953⟩,⟨Z2770,Z7312,Z2770,Z2770⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z4331,(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,⟨Z1389,(R (R (R Z5411 u63 63) u84 84) u127 127),Z1389,Z1389⟩,⟨Z2155,Z6680,Z2155,Z2155⟩,⟨(R u60 Z2949 60),(R Z7587 u64 64),(R u60 Z2949 60),(R u60 Z2949 60)⟩⟩,⟨⟨(R Z563 u76 76),(R Z4906 u76 76),(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u93 Z1498 93),(R Z5791 u103 103),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 Z2334 45),(R Z6817 u64 64),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3341,(R Z7807 u64 64),Z3341,Z3341⟩⟩,⟨⟨(R Z932 u84 84),Z5058,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1761,Z6084,Z1761,Z1761⟩,⟨(R u113 Z2553 113),(R Z7030 u64 64),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3680⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3739,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z993,Z5118,Z993,Z993⟩,⟨Z1828,Z6160,Z1828,Z1828⟩,⟨(R u113 Z2604 113),Z7093,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z194,Z4124,Z194,Z194⟩,⟨(R u93 Z1281 93),(R Z5290 u103 103),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1984,(R Z6532 u64 64),Z1984,Z1984⟩,⟨Z2820,Z7375,Z2820,Z2820⟩⟩,⟨⟨Z455,Z4536,Z455,Z455⟩,⟨Z1413,(R Z5560 u103 103),Z1413,Z1413⟩,⟨(R Z2212 u44 44),Z6723,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u60 Z3054 60),Z7708,(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨Z714,(R (R Z4941 u76 76) u84 84),Z714,Z714⟩,⟨Z1552,Z5954,Z1552,Z1552⟩,⟨(R u45 Z2397 45),(R Z6855 u64 64),(R u45 Z2397 45),(R u45 Z2397 45)⟩,Z3498⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3810,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1091,(R (R Z5164 u63 63) u127 127),Z1091,Z1091⟩,⟨(R u108 Z1855 108),Z6264,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨Z2666,Z7148,Z2666,Z2666⟩⟩,⟨⟨Z267,Z4183,Z267,Z267⟩,⟨Z1336,(R Z5345 u84 84),Z1336,Z1336⟩,⟨(R u8 Z2040 8),Z6580,(R u8 Z2040 8),(R u8 Z2040 8)⟩,⟨Z2868,Z7496,Z2868,Z2868⟩⟩,⟨⟨(R Z507 u76 76),Z4595,(R Z507 u76 76),(R Z507 u76 76)⟩,⟨(R u60 Z1432 60),Z5648,(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R (R u108 (R Z2291 u76 76) 108) u124 124),Z6759,(R (R u108 (R Z2291 u76 76) 108) u124 124),(R (R u108 (R Z2291 u76 76) 108) u124 124)⟩,⟨Z3183,Z7738,Z3183,Z3183⟩⟩,⟨⟨(R u16 Z778 16),(R Z4981 u76 76),(R u16 Z778 16),(R u16 Z778 16)⟩,⟨(R u88 Z1641 88),Z5994,(R u88 Z1641 88),(R u88 Z1641 88)⟩,⟨(R u113 Z2508 113),(R Z6882 u64 64),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3566⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3866,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u88 Z1135 88),(R Z5203 u84 84),(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨Z1924,Z6369,Z1924,Z1924⟩,⟨Z2731,Z7245,Z2731,Z2731⟩⟩,⟨⟨(R u8 Z308 8),(R (R Z4250 u63 63) u127 127),(R u8 Z308 8),(R u8 Z308 8)⟩,⟨Z1358,(R Z5378 u84 84),Z1358,Z1358⟩,⟨Z2083,(R Z6628 u64 64),Z2083,Z2083⟩,⟨(R u88 Z2885 88),Z7544,(R u88 Z2885 88),(R u88 Z2885 88)⟩⟩,⟨⟨Z538,(R (R Z4706 u63 63) u127 127),Z538,Z538⟩,⟨(R u93 Z1486 93),Z5736,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2319 109),Z6800,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R (R Z3315 u124 124) u127 127),Z7774,(R (R Z3315 u124 124) u127 127),(R (R Z3315 u124 124) u127 127)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z5025 u76 76),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1723,Z6030,Z1723,Z1723⟩,⟨(R u49 Z2524 49),Z6990,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3644⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4078 u76 76),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u88 Z1182 88),Z5242,(R u88 Z1182 88),(R u88 Z1182 88)⟩,⟨Z1962,Z6428,Z1962,Z1962⟩,⟨Z2776,Z7330,Z2776,Z2776⟩⟩,⟨⟨(R u8 Z357 8),Z4356,(R u8 Z357 8),(R u8 Z357 8)⟩,⟨Z1393,Z5439,Z1393,Z1393⟩,⟨(R Z2159 u44 44),Z6684,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨Z2965,Z7607,Z2965,Z2965⟩⟩,⟨⟨Z568,(R Z4911 u76 76),Z568,Z568⟩,⟨(R u29 Z1503 29),Z5807,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u45 Z2338 45),Z6833,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3359,(R Z7814 u64 64),Z3359,Z3359⟩⟩,⟨⟨Z941,Z5069,Z941,Z941⟩,⟨Z1770,Z6114,Z1770,Z1770⟩,⟨(R u113 Z2557 113),Z7055,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3688⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3708,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z962,(R Z5079 u84 84),Z962,Z962⟩,⟨(R Z1812 u103 103),Z6131,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u49 Z2577 49),Z7066,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R u8 Z158 8),(R (R Z4091 u76 76) u103 103),(R u8 Z158 8),(R u8 Z158 8)⟩,⟨Z1200,Z5254,Z1200,Z1200⟩,⟨Z1969,Z6444,Z1969,Z1969⟩,⟨Z2782,(R Z7352 u64 64),Z2782,Z2782⟩⟩,⟨⟨(R u8 Z366 8),(R (R Z4420 u63 63) u127 127),(R u8 Z366 8),(R u8 Z366 8)⟩,⟨Z1401,Z5476,Z1401,Z1401⟩,⟨Z2171,Z6696,Z2171,Z2171⟩,⟨(R Z2998 u124 124),(R Z7626 u64 64),(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨(R u16 Z577 16),(R (R (R Z4920 u63 63) u76 76) u127 127),(R u16 Z577 16),(R u16 Z577 16)⟩,⟨(R u29 Z1510 29),(R (R (R Z5834 u63 63) u103 103) u127 127),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u109 Z2359 109),(R Z6838 u64 64),(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3417,(R Z7841 u64 64),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3761,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1004,Z5129,Z1004,Z1004⟩,⟨(R Z1839 u44 44),Z6192,(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨(R u113 Z2615 113),Z7118,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u65 Z227 65),Z4152,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1304,(R (R Z5306 u63 63) u127 127),Z1304,Z1304⟩,⟨Z1999,Z6546,Z1999,Z1999⟩,⟨(R (R Z2838 u103 103) u127 127),Z7390,(R (R Z2838 u103 103) u127 127),(R (R Z2838 u103 103) u127 127)⟩⟩,⟨⟨Z475,Z4555,Z475,Z475⟩,⟨Z1419,Z5587,Z1419,Z1419⟩,⟨(R u108 Z2222 108),Z6734,(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨(R (R u60 (R Z3078 u44 44) 60) u64 64),Z7719,(R (R u60 (R Z3078 u44 44) 60) u64 64),(R (R u60 (R Z3078 u44 44) 60) u64 64)⟩⟩,⟨⟨Z722,(R (R Z4950 u76 76) u84 84),Z722,Z722⟩,⟨(R u29 Z1567 29),Z5964,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R (R Z2456 u44 44) u64 64),Z6861,(R (R Z2456 u44 44) u64 64),(R (R Z2456 u44 44) u64 64)⟩,Z3510⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3825,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1118 u24 24),(R (R Z5177 u63 63) u127 127),(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z1860,(R Z6289 u64 64),Z1860,Z1860⟩,⟨(R (R Z2679 u84 84) u124 124),Z7168,(R (R Z2679 u84 84) u124 124),(R (R Z2679 u84 84) u124 124)⟩⟩,⟨⟨Z291,Z4194,Z291,Z291⟩,⟨Z1345,(R Z5354 u84 84),Z1345,Z1345⟩,⟨(R u8 Z2049 8),Z6592,(R u8 Z2049 8),(R u8 Z2049 8)⟩,⟨Z2874,Z7517,Z2874,Z2874⟩⟩,⟨⟨Z518,(R Z4625 u103 103),Z518,Z518⟩,⟨(R (R (R Z1463 u76 76) u84 84) u124 124),(R (R Z5662 u63 63) u127 127),(R (R (R Z1463 u76 76) u84 84) u124 124),(R (R (R Z1463 u76 76) u84 84) u124 124)⟩,⟨(R u45 Z2298 45),Z6770,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3206,Z7746,Z3206,Z3206⟩⟩,⟨⟨(R u16 Z784 16),(R Z5002 u76 76),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R Z1655 u80 80),Z6008,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2513 113),Z6921,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3614⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3877,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1146,Z5217,Z1146,Z1146⟩,⟨Z1943,Z6380,Z1943,Z1943⟩,⟨Z2749,Z7266,Z2749,Z2749⟩⟩,⟨⟨Z320,(R Z4280 u84 84),Z320,Z320⟩,⟨Z1370,(R Z5386 u84 84),Z1370,Z1370⟩,⟨Z2133,Z6664,Z2133,Z2133⟩,⟨(R u113 Z2921 113),Z7559,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z556,(R (R Z4719 u63 63) u127 127),Z556,Z556⟩,⟨(R u93 Z1491 93),Z5757,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2324 109),Z6807,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3320,(R Z7786 u64 64),Z3320,Z3320⟩⟩,⟨⟨Z894,(R (R (R Z5041 u63 63) u76 76) u127 127),Z894,Z894⟩,⟨Z1737,Z6060,Z1737,Z1737⟩,⟨(R u49 Z2530 49),Z7014,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3653⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3719,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z983 u84 84),(R Z5084 u84 84),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R Z1817 u103 103),Z6140,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u49 Z2587 49),Z7085,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z165,(R Z4104 u76 76),Z165,Z165⟩,⟨(R u88 Z1242 88),(R (R Z5267 u63 63) u127 127),(R u88 Z1242 88),(R u88 Z1242 88)⟩,⟨Z1973,Z6504,Z1973,Z1973⟩,⟨Z2786,(R Z7361 u64 64),Z2786,Z2786⟩⟩,⟨⟨Z406,(R (R Z4468 u63 63) u127 127),Z406,Z406⟩,⟨Z1406,(R (R Z5502 u63 63) u127 127),Z1406,Z1406⟩,⟨(R u108 Z2178 108),(R Z6708 u64 64),(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨(R u60 Z3009 60),Z7691,(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z4929 u76 76) u103 103),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1530 93),(R (R Z5849 u63 63) u127 127),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u109 Z2364 109),Z6843,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3465,(R Z7847 u64 64),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3767,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u29 Z1044 29),Z5143,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1847,Z6212,Z1847,Z1847⟩,⟨Z2628,Z7124,Z2628,Z2628⟩⟩,⟨⟨Z244,(R Z4160 u103 103),Z244,Z244⟩,⟨Z1323,(R Z5317 u84 84),Z1323,Z1323⟩,⟨Z2032,Z6556,Z2032,Z2032⟩,⟨Z2843,Z7395,Z2843,Z2843⟩⟩,⟨⟨Z491,Z4584,Z491,Z491⟩,⟨(R u60 Z1423 60),Z5621,(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨Z2230,Z6742,Z2230,Z2230⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7726 u64 64),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z767,(R Z4962 u76 76),Z767,Z767⟩,⟨(R u93 Z1590 93),Z5976,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u108 Z2473 108),Z6871,(R u108 Z2473 108),(R u108 Z2473 108)⟩,Z3531⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3829,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u88 Z1124 88),(R (R Z5189 u63 63) u127 127),(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨(R u108 Z1864 108),Z6350,(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨(R u49 Z2694 49),Z7183,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R Z295 u72 72),(R Z4224 u103 103),(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1349,(R Z5364 u84 84),Z1349,Z1349⟩,⟨Z2068,Z6606,Z2068,Z2068⟩,⟨Z2878,Z7523,Z2878,Z2878⟩⟩,⟨⟨Z528,(R (R (R Z4647 u63 63) u103 103) u127 127),Z528,Z528⟩,⟨(R u29 Z1471 29),(R (R Z5692 u63 63) u127 127),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u45 Z2310 45),Z6776,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3304,Z7757,Z3304,Z3304⟩⟩,⟨⟨(R u16 Z790 16),(R Z5008 u76 76),(R u16 Z790 16),(R u16 Z790 16)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6016,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2517 113),(R Z6931 u64 64),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3632⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4051 u76 76),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1172 u24 24),Z5223,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1948,(R Z6400 u64 64),Z1948,Z1948⟩,⟨Z2757,Z7281,Z2757,Z2757⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),(R Z4298 u84 84),(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨Z1384,(R Z5399 u84 84),Z1384,Z1384⟩,⟨Z2146,Z6674,Z2146,Z2146⟩,⟨Z2942,Z7583,Z2942,Z2942⟩⟩,⟨⟨(R Z560 u76 76),(R (R Z4732 u63 63) u127 127),(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u93 Z1495 93),(R Z5764 u103 103),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2330 45),Z6813,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3333,Z7803,Z3333,Z3333⟩⟩,⟨⟨Z926,(R (R (R Z5053 u63 63) u76 76) u127 127),Z926,Z926⟩,⟨Z1757,Z6072,Z1757,Z1757⟩,⟨(R u113 Z2550 113),Z7025,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3674⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3735,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z988,Z5098,Z988,Z988⟩,⟨Z1822,Z6152,Z1822,Z1822⟩,⟨(R u49 Z2591 49),Z7090,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),(R (R (R Z4118 u63 63) u76 76) u127 127),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨(R u88 (R (R Z1252 u72 72) u84 84) 88),Z5283,(R u88 (R (R Z1252 u72 72) u84 84) 88),(R u88 (R (R Z1252 u72 72) u84 84) 88)⟩,⟨Z1978,Z6520,Z1978,Z1978⟩,⟨(R Z2809 u63 63),(R Z7369 u64 64),(R Z2809 u63 63),(R Z2809 u63 63)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4522 u103 103),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1410,(R (R Z5531 u63 63) u127 127),Z1410,Z1410⟩,⟨Z2207,Z6720,Z2207,Z2207⟩,⟨(R Z3049 u124 124),Z7703,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R (R Z4936 u63 63) u76 76) u127 127),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1534 93),(R (R Z5868 u63 63) u127 127),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u45 Z2384 45),Z6851,(R u45 Z2384 45),(R u45 Z2384 45)⟩,Z3493⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3794,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u93 Z1077 93),Z5160,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1851,(R Z6232 u64 64),Z1851,Z1851⟩,⟨(R u60 Z2648 60),Z7132,(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨(R u8 Z261 8),Z4174,(R u8 Z261 8),(R u8 Z261 8)⟩,⟨Z1330,(R Z5340 u84 84),Z1330,Z1330⟩,⟨(R u8 Z2037 8),(R Z6568 u64 64),(R u8 Z2037 8),(R u8 Z2037 8)⟩,⟨(R (R Z2865 u24 24) u64 64),Z7492,(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩⟩,⟨⟨Z504,(R Z4591 u103 103),Z504,Z504⟩,⟨(R u60 Z1428 60),(R (R Z5637 u63 63) u127 127),(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R u108 Z2270 108),Z6755,(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨(R Z3180 u64 64),Z7733,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R Z773 u80 80),(R (R (R Z4978 u63 63) u76 76) u127 127),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R (R Z1628 u24 24) u64 64),Z5988,(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u49 Z2505 49),Z6876,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3542⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3860,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u88 Z1132 88),(R Z5196 u84 84),(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨(R u109 Z1905 109),Z6362,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2719 113),Z7207,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R Z299 u72 72),Z4240,(R Z299 u72 72),(R Z299 u72 72)⟩,⟨Z1355,(R Z5373 u84 84),Z1355,Z1355⟩,⟨(R (R Z2080 u72 72) u103 103),Z6616,(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,⟨(R u88 Z2882 88),Z7541,(R u88 Z2882 88),(R u88 Z2882 88)⟩⟩,⟨⟨Z535,(R (R Z4672 u63 63) u127 127),Z535,Z535⟩,⟨(R u29 Z1483 29),(R (R Z5707 u63 63) u127 127),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2315 109),Z6795,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R (R Z3311 u124 124) u127 127),Z7770,(R (R Z3311 u124 124) u127 127),(R (R Z3311 u124 124) u127 127)⟩⟩,⟨⟨(R u16 (R u8 Z795 8) 16),(R Z5019 u76 76),(R u16 (R u8 Z795 8) 16),(R u16 (R u8 Z795 8) 16)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6024,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2521 113),Z6983,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3639⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4056 u76 76),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u88 Z1179 88),Z5233,(R u88 Z1179 88),(R u88 Z1179 88)⟩,⟨Z1954,Z6416,Z1954,Z1954⟩,⟨Z2772,Z7318,Z2772,Z2772⟩⟩,⟨⟨(R Z352 u103 103),Z4336,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1390,(R Z5423 u103 103),Z1390,Z1390⟩,⟨Z2156,Z6681,Z2156,Z2156⟩,⟨(R u60 Z2958 60),Z7597,(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨Z564,(R Z4907 u76 76),Z564,Z564⟩,⟨(R u93 Z1499 93),(R Z5792 u103 103),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2335 45),Z6829,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3351,Z7809,Z3351,Z3351⟩⟩,⟨⟨(R Z933 u84 84),Z5062,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1762,Z6088,Z1762,Z1762⟩,⟨(R u113 Z2554 113),Z7039,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3682⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3741,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z997,Z5120,Z997,Z997⟩,⟨Z1830,Z6164,Z1830,Z1830⟩,⟨(R u113 Z2605 113),(R Z7094 u64 64),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u1 Z195 1),(R Z4126 u84 84),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u93 Z1286 93),(R (R (R Z5291 u63 63) u103 103) u127 127),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1987,Z6534,Z1987,Z1987⟩,⟨(R (R Z2834 u103 103) u127 127),(R Z7376 u64 64),(R (R Z2834 u103 103) u127 127),(R (R Z2834 u103 103) u127 127)⟩⟩,⟨⟨Z459,(R (R Z4550 u63 63) u127 127),Z459,Z459⟩,⟨Z1414,(R Z5564 u103 103),Z1414,Z1414⟩,⟨(R u108 Z2217 108),Z6725,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u60 Z3056 60),Z7709,(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨(R Z718 u80 80),(R (R (R Z4944 u76 76) u84 84) u103 103),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u29 Z1554 29),Z5956,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2409 109),Z6857,(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3500⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3813,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1095,(R Z5168 u103 103),Z1095,Z1095⟩,⟨Z1856,Z6272,Z1856,Z1856⟩,⟨(R Z2675 u124 124),Z7150,(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨Z281,Z4184,Z281,Z281⟩,⟨Z1337,(R Z5350 u84 84),Z1337,Z1337⟩,⟨(R u8 Z2043 8),Z6582,(R u8 Z2043 8),(R u8 Z2043 8)⟩,⟨(R u88 Z2870 88),Z7498,(R u88 Z2870 88),(R u88 Z2870 88)⟩⟩,⟨⟨(R Z508 u76 76),Z4608,(R Z508 u76 76),(R Z508 u76 76)⟩,⟨(R u60 Z1433 60),(R (R Z5649 u63 63) u127 127),(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨(R (R u108 (R Z2292 u76 76) 108) u124 124),Z6761,(R (R u108 (R Z2292 u76 76) 108) u124 124),(R (R u108 (R Z2292 u76 76) 108) u124 124)⟩,⟨Z3195,Z7739,Z3195,Z3195⟩⟩,⟨⟨(R u16 (R u8 Z779 8) 16),(R (R (R Z4990 u63 63) u76 76) u127 127),(R u16 (R u8 Z779 8) 16),(R u16 (R u8 Z779 8) 16)⟩,⟨(R u88 Z1643 88),Z5996,(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨(R u113 Z2509 113),(R Z6883 u64 64),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3575⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3868,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u88 Z1136 88),(R Z5204 u84 84),(R u88 Z1136 88),(R u88 Z1136 88)⟩,⟨Z1930,Z6370,Z1930,Z1930⟩,⟨Z2734,(R Z7247 u64 64),Z2734,Z2734⟩⟩,⟨⟨(R u8 Z309 8),(R (R Z4251 u63 63) u127 127),(R u8 Z309 8),(R u8 Z309 8)⟩,⟨Z1359,(R Z5380 u84 84),Z1359,Z1359⟩,⟨(R u45 Z2084 45),Z6654,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u88 Z2886 88),(R Z7545 u64 64),(R u88 Z2886 88),(R u88 Z2886 88)⟩⟩,⟨⟨Z550,(R (R Z4707 u63 63) u127 127),Z550,Z550⟩,⟨(R u93 Z1487 93),(R (R Z5742 u63 63) u127 127),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2320 109),Z6801,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R Z3316 u124 124),(R Z7775 u64 64),(R Z3316 u124 124),(R Z3316 u124 124)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R (R Z5028 u63 63) u76 76) u127 127),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1733,Z6032,Z1733,Z1733⟩,⟨(R u49 Z2525 49),Z7003,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3645⟩⟩,⟨⟨⟨Z139,(R Z4083 u76 76),Z139,Z139⟩,⟨(R u88 Z1183 88),Z5245,(R u88 Z1183 88),(R u88 Z1183 88)⟩,⟨Z1963,Z6430,Z1963,Z1963⟩,⟨Z2777,(R Z7331 u64 64),Z2777,Z2777⟩⟩,⟨⟨(R u16 (R u8 Z358 8) 16),(R (R Z4366 u63 63) u127 127),(R u16 (R u8 Z358 8) 16),(R u16 (R u8 Z358 8) 16)⟩,⟨Z1394,Z5441,Z1394,Z1394⟩,⟨(R Z2160 u44 44),(R Z6686 u64 64),(R Z2160 u44 44),(R Z2160 u44 44)⟩,⟨(R Z2993 u124 124),Z7618,(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨(R u16 Z570 16),(R Z4914 u76 76),(R u16 Z570 16),(R u16 Z570 16)⟩,⟨(R u29 Z1504 29),(R (R Z5810 u63 63) u127 127),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u45 Z2339 45),Z6834,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3363,(R Z7817 u64 64),Z3363,Z3363⟩⟩,⟨⟨Z953,(R (R Z5072 u63 63) u127 127),Z953,Z953⟩,⟨Z1788,Z6116,Z1788,Z1788⟩,⟨(R u113 Z2558 113),Z7057,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3689⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28897 ok28897)
