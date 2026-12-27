import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
private def s22886 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 7822104113566684741648) (lf 155653) (lf 155653)) (node (lf 99517413499013) (lf 963886876812034132) (lf 99517413499013) (lf 99517413499013)) (node (lf 117111747322053) (lf 882796790993436680) (lf 117111747322053) (lf 117111747322053)) (lf 16040902830)) (node (node (lf 81000834017446539126980612) (lf 95667712540696) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 97318390243469) (lf 1071941932861472780) (lf 97318390243469) (lf 97318390243469)) (node (lf 8117504253868195217548) (lf 7674728330355460833316) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 3195149)) (node (node (lf 114361021636750) (lf 774706003769131038) (lf 114361021636750) (lf 114361021636750)) (node (lf 93091568025198314593337364) (lf 1062939682415673380) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 1549285556453179416) (lf 3228009)) (node (node (lf 1253401) (lf 109962840309806) (lf 1253401) (lf 1253401)) (node (lf 94905178124558540946620442) (lf 1062957274601717828) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (lf 7047258149) (lf 89620801650718))) (node (node (node (lf 7158066364012550996100) (lf 6641602564839673528336) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1035927981531652258) (lf 85221680726024) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 8486466154191170060422) (lf 936857579513495560) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 16443547861)) (node (node (lf 6346382602072256233604) (lf 117657945423896) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 91276186993368266130636814) (lf 1130531059349127182) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 6510223433) (lf 8707908129171172032550) (lf 6510223433) (lf 6510223433)) (lf 3260711)) (node (node (lf 83418980840616371656237060) (lf 954849990743326750) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 9002857885867424759956) (lf 1130531060959739942) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 1663131) (lf 3342711)) (node (node (lf 101715094462613) (lf 100067638165556) (lf 101715094462613) (lf 101715094462613)) (node (lf 9224227824150015983770) (lf 1107994370387132486) (lf 9224227824150015983770) (lf 9224227824150015983770)) (lf 7449944167) (lf 94568939765804))) (node (node (node (lf 882795696851353733) (lf 954842292282884112) (lf 882795696851353733) (lf 882795696851353733)) (node (lf 7046832165) (lf 108862053597192) (lf 7046832165) (lf 7046832165)) (node (lf 7047094345) (lf 7674674273965792755724) (lf 7047094345) (lf 7047094345)) (lf 2023657)) (node (node (lf 96217938927759) (lf 774704904257503260) (lf 96217938927759) (lf 96217938927759)) (node (lf 1450033) (lf 1130531059751780372) (lf 1450033) (lf 1450033)) (node (lf 5704818709) (lf 9076861041537218084932) (lf 5704818709) (lf 5704818709)) (lf 3547567)) (node (node (lf 117110136283269) (lf 7822239236948668891180) (lf 117110136283269) (lf 117110136283269)) (node (lf 101717107957927) (lf 1130517867491098672) (lf 101717107957927) (lf 101717107957927)) (lf 794719) (lf 3506559)) (node (node (lf 103914386137229) (lf 7822338321638029361206) (lf 103914386137229) (lf 103914386137229)) (node (lf 4228309023) (lf 1130538761970434152) (lf 4228309023) (lf 4228309023)) (lf 16577781959) (lf 109959619084355))) (node (node (node (lf 891803995751956615) (lf 6346391613663047041048) (lf 891803995751956615) (lf 891803995751956615)) (node (lf 15771984011) (lf 738675560435449868) (lf 15771984011) (lf 15771984011)) (node (lf 15772246155) (lf 9076861016248450646038) (lf 15772246155) (lf 15772246155)) (lf 14093884496544902398014)) (node (node (lf 1140957193) (lf 7527172387765978988572) (lf 1140957193) (lf 1140957193)) (node (lf 12282405043) (lf 1071941933532561430) (lf 12282405043) (lf 12282405043)) (lf 7986667543) (lf 3424597)) (node (node (lf 118208171548823) (lf 954857687458938924) (lf 118208171548823) (lf 118208171548823)) (node (lf 3825655833) (lf 1130517868027969592) (lf 3825655833) (lf 3825655833)) (lf 1925349) (lf 954846689523949592)) (node (node (lf 6509813785) (lf 963880277863219272) (lf 6509813785) (lf 6509813785)) (node (lf 1548465) (lf 1044912086343319560) (lf 1548465) (lf 1548465)) (lf 68726792429613) (lf 117660831432790)))) (node (node (node (node (lf 1138821) (lf 6420169578360718196752) (lf 1138821) (lf 1138821)) (node (lf 1026915284114751620) (lf 14228111444) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 125908377247941) (lf 1098969576328445960) (lf 125908377247941) (lf 125908377247941)) (lf 16443662547)) (node (node (lf 112709673787531) (lf 7822239225953552613400) (lf 112709673787531) (lf 112709673787531)) (node (lf 103915460010125) (lf 698139315632504846) (lf 103915460010125) (lf 103915460010125)) (node (lf 8707854109071898083468) (lf 8781587017975575740452) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 3162391)) (node (node (lf 10134659219) (lf 783713204902936606) (lf 10134659219) (lf 10134659219)) (node (lf 101716973740181) (lf 1107975678689460260) (lf 101716973740181) (lf 101716973740181)) (lf 1810643) (lf 3260781)) (node (node (lf 31337759301641) (lf 7896161322331974303790) (lf 31337759301641) (lf 31337759301641)) (node (lf 1548443) (lf 1107993270875504708) (lf 1548443) (lf 1548443)) (lf 7852564549) (lf 86869874860062))) (node (node (node (lf 2483101701) (lf 7527055287578597376016) (lf 2483101701) (lf 2483101701)) (node (lf 3288653861) (lf 85222217662472) (lf 3288653861) (lf 3288653861)) (node (lf 57729259987013) (lf 1071971067906097160) (lf 57729259987013) (lf 57729259987013)) (lf 1103514964915290292)) (node (node (lf 7527046286980775231620) (lf 10201563160) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 91277957943850287122137102) (lf 1130534357884059662) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 114912656949392) (lf 8560118009296671146032) (lf 114912656949392) (lf 114912656949392)) (lf 3457325)) (node (node (lf 99516339626131) (lf 86869740879902) (lf 99516339626131) (lf 99516339626131)) (node (lf 1499191) (lf 1071947981182058534) (lf 1499191) (lf 1499191)) (lf 8389402717) (lf 3375485)) (node (node (lf 101165338640532) (lf 7822338320538517733428) (lf 101165338640532) (lf 101165338640532)) (node (lf 8389107765) (lf 1062963871671484496) (lf 8389107765) (lf 8389107765)) (lf 7986864231) (lf 963877534721294388))) (node (node (node (lf 2617319431) (lf 117657408552976) (lf 2617319431) (lf 2617319431)) (node (lf 3825606665) (lf 127553751547912) (lf 3825606665) (lf 3825606665)) (node (lf 128106595147973) (lf 7674584203072756809742) (lf 128106595147973) (lf 128106595147973)) (lf 2007225)) (node (node (lf 711647915559436422) (lf 7379481341585722294300) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 1369121227842879504) (lf 792718756635082774) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 134704470319301) (lf 9076861042636729712710) (lf 134704470319301) (lf 134704470319301)) (lf 3260741)) (node (node (lf 7822230220957683957892) (lf 7527172396562072010796) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 135802102669479) (lf 1130533260654116912) (lf 135802102669479) (lf 135802102669479)) (lf 6376054815) (lf 918841536031588368)) (node (node (lf 990895282651873420) (lf 116560447045686) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 8523341855) (lf 1130537662727225452) (lf 8523341855) (lf 8523341855)) (lf 1908841) (lf 112158642372675))) (node (node (node (lf 9597722763) (lf 86871619387416) (lf 9597722763) (lf 9597722763)) (node (lf 26941055082509) (lf 828747552983023628) (lf 26941055082509) (lf 26941055082509)) (node (lf 59928820162573) (lf 8560036937906308562980) (lf 59928820162573) (lf 59928820162573)) (lf 3187075)) (node (node (lf 5435957261) (lf 112160655638556) (lf 5435957261) (lf 5435957261)) (node (lf 16308953267) (lf 792723704772952100) (lf 16308953267) (lf 16308953267)) (lf 999917328870719638) (lf 3293529)) (node (node (lf 100615985488019) (lf 11543511084) (lf 100615985488019) (lf 100615985488019)) (node (lf 12416639157) (lf 1130533261190987832) (lf 12416639157) (lf 12416639157)) (lf 1925351) (lf 13087473688)) (node (node (lf 6509797393) (lf 109959619510344) (lf 6509797393) (lf 6509797393)) (node (lf 581699) (lf 828743699054886920) (lf 581699) (lf 581699)) (lf 130307833233612) (lf 1597536)))) (node (node (node (node (lf 1138823) (lf 85771570872336) (lf 1138823) (lf 1138823)) (node (lf 3691372583) (lf 14362329174) (lf 3691372583) (lf 3691372583)) (node (lf 8412670170696942895236) (lf 1062946276330831880) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 9224480056519836713138)) (node (node (lf 95117487743109) (lf 7822320290746845429784) (lf 95117487743109) (lf 95117487743109)) (node (lf 8707655931444491223180) (lf 792718756098211854) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 7449698319) (lf 9003074047650059616292) (lf 7449698319) (lf 7449698319)) (lf 3391773)) (node (node (lf 1220629) (lf 100066161770526) (lf 1220629) (lf 1220629)) (node (lf 103916265447573) (lf 1130504672680280102) (lf 103916265447573) (lf 103916265447573)) (lf 1827027) (lf 3482023)) (node (node (lf 3825410069) (lf 117659421818926) (lf 3825410069) (lf 3825410069)) (node (lf 1564827) (lf 1044943975603830854) (lf 1564827) (lf 1564827)) (lf 15638241445) (lf 918828892922937388))) (node (node (node (lf 4630683653) (lf 810727104206766096) (lf 4630683653) (lf 4630683653)) (node (lf 3825606695) (lf 91269867290632) (lf 3825606695) (lf 3825606695)) (node (lf 4899528713) (lf 1108015258624950280) (lf 4899528713) (lf 4899528713)) (lf 16577880279)) (node (node (lf 3154255887) (lf 6641539521041959993372) (lf 3154255887) (lf 3154255887)) (node (lf 97318524477583) (lf 1130494775867523092) (lf 97318524477583) (lf 97318524477583)) (node (lf 14430150867) (lf 9076861030542101807152) (lf 14430150867) (lf 14430150867)) (lf 3424565)) (node (node (lf 99516339658901) (lf 7527055302971760164908) (lf 99516339658901) (lf 99516339658901)) (node (lf 65424767508503) (lf 1130538757541249062) (lf 65424767508503) (lf 65424767508503)) (lf 6241820701) (lf 3473789)) (node (node (lf 253979) (lf 954862085371232308) (lf 253979) (lf 253979)) (node (lf 1548469) (lf 1130538760359821392) (lf 1548469) (lf 1548469)) (lf 7986798631) (lf 98964502765620))) (node (node (node (lf 4764917767) (lf 9664708624) (lf 4764917767) (lf 4764917767)) (node (lf 10920940896786848202788) (lf 130852286480392) (lf 10920940896786848202788) (lf 10920940896786848202788)) (node (lf 114362699792580) (lf 9076861011850404134926) (lf 114362699792580) (lf 114362699792580)) (lf 1024123)) (node (node (lf 783713206178758790) (lf 810733701276532764) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 11879686289) (lf 882790749182656534) (lf 11879686289) (lf 11879686289)) (node (lf 1098999269653364884) (lf 9076870070726705397868) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 3211591)) (node (node (lf 84023517438318590189256710) (lf 7896125292435443646508) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 9076653869361651925158) (lf 1130537658700693552) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 794719) (lf 10939924496)) (node (node (lf 855771350710796430) (lf 100064014630966) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 12819292335) (lf 1130537662861443182) (lf 12819292335) (lf 12819292335)) (lf 128108541542600) (lf 14228414548))) (node (node (node (lf 13624270987) (lf 7527046284777389129752) (lf 13624270987) (lf 13624270987)) (node (lf 90671650296583557193433100) (lf 891797947766325260) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 100344827885064449117683724) (lf 8560081973902582349860) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (lf 3293443)) (node (node (lf 44533509398537) (lf 116558702215196) (lf 44533509398537) (lf 44533509398537)) (node (lf 29140480991253) (lf 882795697320525860) (lf 29140480991253) (lf 29140480991253)) (lf 9076798001593970114710) (lf 3318163)) (node (node (lf 118209782210711) (lf 7527082325669036064814) (lf 118209782210711) (lf 118209782210711)) (node (lf 12416622745) (lf 1130537659237564472) (lf 12416622745) (lf 12416622745)) (lf 1990891) (lf 774708756574732316)) (node (node (lf 319523) (lf 954875279644983372) (lf 319523) (lf 319523)) (node (lf 1630403) (lf 792723697592205320) (lf 1630403) (lf 1630403)) (lf 1067481769849749676) (lf 1335422)))) (node (node (node (node (lf 1204363) (lf 6641539514444890226704) (lf 1204363) (lf 1204363)) (node (lf 88859811120685952352403462) (lf 8456732768) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 127008023060679) (lf 1107986671322202120) (lf 127008023060679) (lf 127008023060679)) (lf 13724936101522781667380)) (node (node (lf 112711552868493) (lf 112160387203096) (lf 112711552868493) (lf 112711552868493)) (node (lf 1433647) (lf 1130511268139532302) (lf 1433647) (lf 1433647)) (node (lf 12322920488879407022094) (lf 7674674288259443916838) (lf 12322920488879407022094) (lf 12322920488879407022094)) (lf 3408159)) (node (node (lf 46731190542357) (lf 918821191845249054) (lf 46731190542357) (lf 46731190542357)) (node (lf 103915996881045) (lf 1130512369261789222) (lf 103915996881045) (lf 103915996881045)) (lf 1728715) (lf 3162487)) (node (node (lf 3825410057) (lf 95665968119854) (lf 3825410057) (lf 3825410057)) (node (lf 2056371) (lf 1071965573368102982) (lf 2056371) (lf 2056371)) (lf 16443547813) (lf 94568939520044))) (node (node (node (lf 13221601413) (lf 100065222246416) (lf 13221601413) (lf 13221601413)) (node (lf 7046897703) (lf 101165472088072) (lf 7046897703) (lf 7046897703)) (node (lf 44535120437257) (lf 7674584201973245181964) (lf 44535120437257) (lf 44535120437257)) (lf 16577650871)) (node (node (lf 87420906365067) (lf 6715389547731715719196) (lf 87420906365067) (lf 87420906365067)) (node (lf 7010555477762724118670) (lf 891797948303196180) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1744981) (lf 9076861034940148318264) (lf 1744981) (lf 1744981)) (lf 3440955)) (node (node (lf 117110136316053) (lf 7896017206044386557996) (lf 117110136316053) (lf 117110136316053)) (node (lf 93696104730989123407855638) (lf 1130511270421233712) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 14832803997) (lf 3383707)) (node (node (lf 1269899) (lf 12080611380) (lf 1269899) (lf 1269899)) (node (lf 12685058205) (lf 1130534363923857512) (lf 12685058205) (lf 12685058205)) (lf 15638257831) (lf 918844280247222307))) (node (node (node (lf 13355835527) (lf 7895909108658213191704) (lf 13355835527) (lf 13355835527)) (node (lf 11611234443) (lf 135250333057032) (lf 11611234443) (lf 11611234443)) (node (lf 127557309112516) (lf 8781478922788425629716) (lf 127557309112516) (lf 127557309112516)) (lf 14020088513050675347516)) (node (node (lf 26939175854093) (lf 7896026204447548293148) (lf 26939175854093) (lf 26939175854093)) (node (lf 3557187603) (lf 1044920335768289302) (lf 3557187603) (lf 3557187603)) (lf 1761367) (lf 3375437)) (node (node (lf 100615582834835) (lf 918828890439909420) (lf 100615582834835) (lf 100615582834835)) (node (lf 9076653868811560468630) (lf 1130511270958104632) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 942183) (lf 878288798956634136)) (node (node (lf 2080612377) (lf 112163608428616) (lf 2080612377) (lf 2080612377)) (node (lf 1564857) (lf 666609712007053320) (lf 1564857) (lf 1564857)) (lf 9224444023324234301610) (lf 14362632278))) (node (node (node (lf 24740957921293) (lf 94568200896536) (lf 24740957921293) (lf 24740957921293)) (node (lf 90673421238057828838834188) (lf 1044920335097200652) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 114912724033677) (lf 8560118002699601379364) (lf 114912724033677) (lf 114912724033677)) (lf 3178761)) (node (node (lf 114910844559503) (lf 10469769244) (lf 114910844559503) (lf 114910844559503)) (node (lf 64325255864341) (lf 936838892849070116) (lf 64325255864341) (lf 64325255864341)) (lf 6510272537) (lf 3228003)) (node (node (lf 7896026205551489900690) (lf 7896026214343152943150) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 499755) (lf 936856485035114564) (lf 499755) (lf 499755)) (lf 8929278100447367282850) (lf 10940022812)) (node (node (lf 1466531) (lf 112158642536524) (lf 1466531) (lf 1466531)) (node (lf 97926681115943860034904130) (lf 1062939679260966920) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (lf 16040935654) (lf 5829855753602429288464))))) (node (node (node (node (node (lf 286725) (lf 684626314640162832) (lf 286725) (lf 286725)) (node (lf 125906229502117) (lf 14227865684) (lf 125906229502117) (lf 125906229502117)) (node (lf 125907840344261) (lf 936839987327189000) (lf 125907840344261) (lf 125907840344261)) (lf 131407344877742)) (node (node (lf 81000834017453136398098436) (lf 7527082313574408159256) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 130304007577765) (lf 1130537656284774412) (lf 130304007577765) (lf 130304007577765)) (node (lf 8707800064226900869260) (lf 7674737337554715590692) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 3244301)) (node (node (lf 114361021636748) (lf 94568603549726) (lf 114361021636748) (lf 114361021636748)) (node (lf 93091568025196665124454420) (lf 1071946881670430756) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (lf 761931) (lf 3309929)) (node (node (lf 13745439023113) (lf 7822338317239982850094) (lf 13745439023113) (lf 13745439023113)) (node (lf 1564861) (lf 1130533261996294212) (lf 1564861) (lf 1564861)) (lf 7852630117) (lf 10940039198))) (node (node (node (lf 1089541) (lf 7527046280379342618640) (lf 1089541) (lf 1089541)) (node (lf 1035923583015338118) (lf 137998238859272) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1035945575395639430) (lf 1044943972181000200) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 16443547829)) (node (node (lf 7526974222789667537028) (lf 963853891463200792) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 91277957943850287122169894) (lf 1062934733740933134) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 6510223377) (lf 8781695105466144456742) (lf 6510223377) (lf 6510223377)) (lf 3424553)) (node (node (lf 86321931657363) (lf 117658348077086) (lf 86321931657363) (lf 86321931657363)) (node (lf 9002839869819446395028) (lf 1062940778772611099) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 9224371956932425629850) (lf 3449251)) (node (node (lf 101165338640532) (lf 7527172400960118521908) (lf 101165338640532) (lf 101165338640532)) (node (lf 1548349) (lf 1130538759688732742) (lf 1548349) (lf 1548349)) (lf 7986815079) (lf 11678277678))) (node (node (node (lf 1105927) (lf 116557896908816) (lf 1105927) (lf 1105927)) (node (lf 3825508361) (lf 138001997414408) (lf 3825508361) (lf 3825508361)) (node (lf 5436416009) (lf 8560117989505461846028) (lf 5436416009) (lf 5436416009)) (lf 2023609)) (node (node (lf 96217938911371) (lf 94568469331996) (lf 96217938911371) (lf 96217938911371)) (node (lf 3288719405) (lf 1062934734143586324) (lf 3288719405) (lf 3288719405)) (node (lf 7852433429) (lf 8560226107782356140102) (lf 7852433429) (lf 7852433429)) (lf 3178821)) (node (node (lf 6641530511650192507012) (lf 7896026213243641315372) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 101717107957911) (lf 1044931880975925296) (lf 101717107957911) (lf 101717107957911)) (lf 8523620447) (lf 3539327)) (node (node (lf 846763051944411276) (lf 7896125297933001785398) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 8523341879) (lf 1071986464089030764) (lf 8523341879) (lf 8523341879)) (lf 16577781927) (lf 954875276826345507))) (node (node (node (lf 1677860873) (lf 6420178589958019465240) (lf 1677860873) (lf 1677860873)) (node (lf 8633859947400709554314) (lf 747682759690207244) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1679437) (lf 6494001601647080685604) (lf 1679437) (lf 1679437)) (lf 14093884496544365527102)) (node (node (lf 26939175837705) (lf 109961632350236) (lf 26939175837705) (lf 26939175837705)) (node (lf 12148170899) (lf 1098963531296833558) (lf 12148170899) (lf 12148170899)) (lf 65426780905495) (lf 3408215)) (node (node (lf 100615582834823) (lf 117659287601196) (lf 100615582834823) (lf 100615582834823)) (node (lf 3825639449) (lf 1044936279022436408) (lf 3825639449) (lf 3825639449)) (lf 1990885) (lf 963853888912908312)) (node (node (lf 6509813777) (lf 13422559304) (lf 6509813777) (lf 6509813777)) (node (lf 1515697) (lf 1062926485121237000) (lf 1515697) (lf 1515697)) (lf 68726792233005) (lf 786467)))) (node (node (node (node (lf 1204357) (lf 6641530507245635469328) (lf 1204357) (lf 1204357)) (node (lf 1026919682161262724) (lf 116556689277012) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 117111747289221) (lf 828759092217905160) (lf 117111747289221) (lf 117111747289221)) (lf 16443662515)) (node (node (lf 95118293049483) (lf 7896026202248525037592) (lf 95118293049483) (lf 95118293049483)) (node (lf 130303739076749) (lf 738675560569667598) (lf 130303739076749) (lf 130303739076749)) (node (lf 7449747527) (lf 9002947946860493013028) (lf 7449747527) (lf 7449747527)) (lf 3277079)) (node (node (lf 12013707411) (lf 810734800788160542) (lf 12013707411) (lf 12013707411)) (node (lf 99517816152213) (lf 792724804284579878) (lf 99517816152213) (lf 99517816152213)) (lf 1810635) (lf 3309933)) (node (node (lf 1677910025) (lf 954858784957300782) (lf 1677910025) (lf 1677910025)) (node (lf 2056381) (lf 1130538759554515012) (lf 2056381) (lf 2056381)) (lf 6778560549) (lf 810742501865848876))) (node (node (node (lf 4630585349) (lf 783705506442493968) (lf 4630585349) (lf 4630585349)) (node (lf 3825524773) (lf 137998775795720) (lf 3825524773) (lf 3825524773)) (node (lf 40136939708425) (lf 1098992666072973320) (lf 40136939708425) (lf 40136939708425)) (lf 2023543)) (node (node (lf 7527046286980976582788) (lf 10201579544) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 97318524510375) (lf 1130537656418992142) (lf 97318524510375) (lf 97318524510375)) (node (lf 14027423888) (lf 8707691961886615994416) (lf 14027423888) (lf 14027423888)) (lf 3457327)) (node (node (lf 117108525670547) (lf 10604216350) (lf 117108525670547) (lf 117108525670547)) (node (lf 65424767508531) (lf 1130534359494672422) (lf 65424767508531) (lf 65424767508531)) (lf 6510321693) (lf 3391869)) (node (node (lf 12349284502) (lf 112162266251316) (lf 12349284502) (lf 12349284502)) (node (lf 4094009373) (lf 1130533262801600592) (lf 4094009373) (lf 4094009373)) (lf 7449927751) (lf 12080930868))) (node (node (node (lf 4764803079) (lf 9664462864) (lf 4764803079) (lf 4764803079)) (node (lf 7046897713) (lf 138004279394312) (lf 7046897713) (lf 7046897713)) (node (lf 128107132035271) (lf 7674674275065304383502) (lf 128107132035271) (lf 128107132035271)) (lf 16443580601)) (node (node (lf 783705509597364358) (lf 7527055294175667142684) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 11879702701) (lf 1130500273559961622) (lf 11879702701) (lf 11879702701)) (node (lf 134705007206597) (lf 8781713142954398154832) (lf 134705007206597) (lf 134705007206597)) (lf 3293509)) (node (node (lf 1237015) (lf 7822320301741961707564) (lf 1237015) (lf 1237015)) (node (lf 100617327796375) (lf 1071953478740197424) (lf 100617327796375) (lf 100617327796375)) (lf 1040479) (lf 954870333050617872)) (node (node (lf 1302559) (lf 117659958689846) (lf 1302559) (lf 1302559)) (node (lf 1564855) (lf 1108015261108060268) (lf 1564855) (lf 1564855)) (lf 1621353597059760200) (lf 963886874261880867))) (node (node (node (lf 11476770955) (lf 6420241640352802766872) (lf 11476770955) (lf 11476770955)) (node (lf 59926672416805) (lf 1130504670935449612) (lf 59926672416805) (lf 59926672416805)) (node (lf 59928551661581) (lf 8707610890496253411364) (lf 59928551661581) (lf 59928551661581)) (lf 3195139)) (node (node (lf 44533509398541) (lf 918820094212669468) (lf 44533509398541) (lf 44533509398541)) (node (lf 8929043885775664726162) (lf 1130500274499485732) (lf 8929043885775664726162) (lf 8929043885775664726162)) (lf 1108007568553951382) (lf 3359067)) (node (node (lf 118208171532435) (lf 94566456492076) (lf 118208171532435) (lf 118208171532435)) (node (lf 12416639129) (lf 1071957876786708536) (lf 12416639129) (lf 12416639129)) (lf 1990887) (lf 83571339976728)) (node (node (lf 6509764625) (lf 954875277631717452) (lf 6509764625) (lf 6509764625)) (node (lf 614467) (lf 1044916484389896200) (lf 614467) (lf 614467)) (lf 130307833233580) (lf 1335420)))) (node (node (node (node (lf 1204359) (lf 702640715162943504) (lf 1204359) (lf 1204359)) (node (lf 6912598055) (lf 117656200904790) (lf 6912598055) (lf 6912598055)) (node (lf 8412670172895966150788) (lf 936849882931986440) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 2007157)) (node (node (lf 112709673787525) (lf 7896107267041817853976) (lf 112709673787525) (lf 112709673787525)) (node (lf 8707709976289488486540) (lf 1130500273023090702) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 7449665551) (lf 9076861023945032040484) (lf 7449665551) (lf 7449665551)) (lf 3490077)) (node (node (lf 15944596496403) (lf 819742002056183838) (lf 15944596496403) (lf 15944596496403)) (node (lf 101716973625493) (lf 882796796832153638) (lf 101716973625493) (lf 101716973625493)) (lf 1827019) (lf 3195253)) (node (node (lf 204821) (lf 963865986091106350) (lf 204821) (lf 204821)) (node (lf 2056383) (lf 1130531063107223622) (lf 2056383) (lf 2056383)) (lf 16443613413) (lf 918841537910636588))) (node (node (node (lf 4630814725) (lf 98965710602256) (lf 4630814725) (lf 4630814725)) (node (lf 3288653833) (lf 137999849668616) (lf 3288653833) (lf 3288653833)) (node (lf 57729259986953) (lf 8707502790911056789516) (lf 57729259986953) (lf 57729259986953)) (lf 16577880247)) (node (node (lf 3154239499) (lf 7822131141761518780444) (lf 3154239499) (lf 3154239499)) (node (lf 131403519221927) (lf 792718756500865044) (lf 131403519221927) (lf 131403519221927)) (node (lf 14295916691) (lf 8707800052675719594040) (lf 14295916691) (lf 14295916691)) (lf 3424567)) (node (node (lf 117108525703317) (lf 7895990184446622285868) (lf 117108525703317) (lf 117108525703317)) (node (lf 65424633159703) (lf 828759098861748272) (lf 65424633159703) (lf 65424633159703)) (lf 8389369933) (lf 3506557)) (node (node (lf 1286299) (lf 963869284625989684) (lf 1286299) (lf 1286299)) (node (lf 1548461) (lf 1062977065811017832) (lf 1548461) (lf 1548461)) (lf 16040927463) (lf 963877534855512118))) (node (node (node (lf 4765048839) (lf 5829873772398985314328) (lf 4765048839) (lf 4765048839)) (node (lf 1400875) (lf 138004682096648) (lf 1400875) (lf 1400875)) (node (lf 1044949476249747652) (lf 6789140490831622602772) (lf 1044949476249747652) (lf 1044949476249747652)) (lf 1040507)) (node (node (lf 1187857) (lf 98966515908636) (lf 1187857) (lf 1187857)) (node (lf 97318457409680) (lf 1130511268676403222) (lf 97318457409680) (lf 97318457409680)) (node (lf 1098995421161226388) (lf 9076897092324469669996) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 3260743)) (node (node (lf 84023517546404981246148614) (lf 918828888426643500) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 9076653869361651925142) (lf 1107982275759226928) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 794705) (lf 9664225296)) (node (node (lf 999886538786652302) (lf 12214829110) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 12819292319) (lf 1108016360619688046) (lf 12819292319) (lf 12819292319)) (lf 1925227) (lf 14227767363))) (node (node (node (lf 7453250302387237781643) (lf 7822194189957278826520) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 90673421238059478307651620) (lf 1130512367516958732) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 100344827939109294114947084) (lf 8707655926492527198244) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 3318163)) (node (node (lf 5436219409) (lf 117658213859356) (lf 5436219409) (lf 5436219409)) (node (lf 64324987412517) (lf 1130511269615927332) (lf 64324987412517) (lf 64324987412517)) (lf 6510272597) (lf 3514795)) (node (node (lf 118209782145159) (lf 810743596881182766) (lf 118209782145159) (lf 118209782145159)) (node (lf 1515701) (lf 1130538758749208632) (lf 1515701) (lf 1515701)) (lf 1925315) (lf 900827138327379996)) (node (node (lf 1351843) (lf 117661435084876) (lf 1351843) (lf 1351843)) (node (lf 1663171) (lf 828752495148040200) (lf 1663171) (lf 1663171)) (lf 130307430383788) (lf 1032259)))) (node (node (node (node (lf 1597579) (lf 7895918111459421437968) (lf 1597579) (lf 1597579)) (node (lf 100617059360903) (lf 1032316) (lf 100617059360903) (lf 100617059360903)) (node (lf 118210990497927) (lf 891820483057057800) (lf 118210990497927) (lf 118210990497927)) (lf 13724904574675183108148)) (node (node (lf 95118293049477) (lf 116558433779736) (lf 95118293049477) (lf 95118293049477)) (node (lf 26941189316623) (lf 891797947900542990) (lf 26941189316623) (lf 26941189316623)) (node (lf 1712209) (lf 8560118003799113007142) (lf 1712209) (lf 1712209)) (lf 3490079)) (node (node (lf 46732801155093) (lf 112160789856286) (lf 46732801155093) (lf 46732801155093)) (node (lf 134702322458773) (lf 936839992360697894) (lf 134702322458773) (lf 134702322458773)) (lf 2056403) (lf 3252619)) (node (node (lf 204809) (lf 11677958190) (lf 204809) (lf 204809)) (node (lf 1400987) (lf 1130534361642156102) (lf 1400987) (lf 1400987)) (lf 15369543845) (lf 11544059948))) (node (node (node (lf 11074183301) (lf 109960827043856) (lf 11074183301) (lf 11074183301)) (node (lf 7046750217) (lf 138001057775624) (lf 7046750217) (lf 7046750217)) (node (lf 7047028805) (lf 6789149493632830849036) (lf 7047028805) (lf 7047028805)) (lf 1112522164304265398)) (node (node (lf 96216999387275) (lf 7527046286976412385308) (lf 96216999387275) (lf 96216999387275)) (node (lf 8781505959783715651750) (lf 1130512368053829652) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 5704933445) (lf 7674737355146901635140) (lf 5704933445) (lf 5704933445)) (lf 3473723)) (node (node (lf 99516339626117) (lf 810742497369554988) (lf 99516339626117) (lf 99516339626117)) (node (lf 93696104703966975552176150) (lf 891809493645049904) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (lf 14832738461) (lf 3408255)) (node (node (lf 1286173) (lf 12080627764) (lf 1286173) (lf 1286173)) (node (lf 12684992669) (lf 1099005862830047336) (lf 12684992669) (lf 12684992669)) (lf 16577847527) (lf 918844288233209928))) (node (node (node (lf 11208417415) (lf 702645111196188696) (lf 11208417415) (lf 11208417415)) (node (lf 15772000427) (lf 138005219033096) (lf 15772000427) (lf 15772000427)) (node (lf 630859) (lf 8707800032884510294036) (lf 630859) (lf 630859)) (lf 14020088513050675216444)) (node (node (lf 1140973577) (lf 100066027552796) (lf 1140973577) (lf 1140973577)) (node (lf 7717953587) (lf 1130531059885998102) (lf 7717953587) (lf 7717953587)) (lf 5839151175) (lf 3457357)) (node (node (lf 118207768879251) (lf 7896161321232462676012) (lf 118207768879251) (lf 118207768879251)) (node (lf 1515577) (lf 891813891691561016) (lf 1515577) (lf 1515577)) (lf 942147) (lf 783709902542848024)) (node (node (lf 2080612369) (lf 7896161336625625464904) (lf 2080612369) (lf 2080612369)) (node (lf 1564849) (lf 792710503452475400) (lf 1564849) (lf 1564849)) (lf 1941613) (lf 14362001475))) (node (node (node (lf 42334217707533) (lf 6715398552731947221016) (lf 42334217707533) (lf 42334217707533)) (node (lf 90673421238059478307602444) (lf 1130531059214909452) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 130306155323533) (lf 8707691955289546227748) (lf 130306155323533) (lf 130306155323533)) (lf 3211529)) (node (node (lf 114910844559501) (lf 10469998620) (lf 114910844559501) (lf 114910844559501)) (node (lf 64324987297813) (lf 1130517866685792292) (lf 64324987297813) (lf 64324987297813)) (lf 6510256201) (lf 3309923)) (node (node (lf 7896026202252887867526) (lf 819750796135940142) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 516147) (lf 1130517868833275972) (lf 516147) (lf 516147)) (lf 7315726437) (lf 10469531676)) (node (node (lf 1351717) (lf 13691224140) (lf 1351717) (lf 1351717)) (node (lf 97926090784102505085681668) (lf 1071946878649925640) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 131407344877742) (lf 6420151563962208682000))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 83572547584016) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 810742502000967812) (lf 116556689047636) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 112713432342661) (lf 1044926379994693640) (lf 112713432342661) (lf 112713432342661)) (lf 1990771)) (node (node (lf 86321394720907) (lf 7822230218754297856024) (lf 86321394720907) (lf 86321394720907)) (node (lf 103915728511117) (lf 1107970729880502284) (lf 103915728511117) (lf 103915728511117)) (node (lf 8707854109071898132620) (lf 8560226089090658467876) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 3195157)) (node (node (lf 1204243) (lf 7527055295275178770462) (lf 1204243) (lf 1204243)) (node (lf 93091568025198314593222676) (lf 1130534359360454692) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (lf 104576584825608356753915930) (lf 3178861)) (node (node (lf 1677910037) (lf 112161863598126) (lf 1677910037) (lf 1677910037)) (node (lf 1548467) (lf 1071964473856475204) (lf 1548467) (lf 1548467)) (lf 7315693637) (lf 10603749406))) (node (node (node (lf 872488965) (lf 7822194185559232315408) (lf 872488965) (lf 872488965)) (node (lf 1035927981061849222) (lf 85222083428360) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1646665) (lf 1044949469739221000) (lf 1646665) (lf 1646665)) (lf 16443416757)) (node (node (lf 7527046280383705464964) (lf 10201333784) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 91277957880799342247591950) (lf 1130533258372415502) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 114912724066449) (lf 9076861025044543668262) (lf 114912724066449) (lf 114912724066449)) (lf 3375405)) (node (node (lf 99516071190675) (lf 963857189998084126) (lf 99516071190675) (lf 99516071190675)) (node (lf 9002857884217955877012) (lf 1062940781927301158) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 6510321749) (lf 3187075)) (node (node (lf 10268885140) (lf 7822320306140008218676) (lf 10268885140) (lf 10268885140)) (node (lf 4094074925) (lf 1044949473161969744) (lf 4094074925) (lf 4094074925)) (lf 7047274567) (lf 11677491246))) (node (node (node (lf 1006706695) (lf 954842294161932304) (lf 1006706695) (lf 1006706695)) (node (lf 7046897701) (lf 114359611817992) (lf 7046897701) (lf 7046897701)) (node (lf 7047028745) (lf 8707800028486463782924) (lf 7047028745) (lf 7047028745)) (lf 16577798329)) (node (node (lf 96217938911367) (lf 774704906136551452) (lf 96217938911367) (lf 96217938911367)) (node (lf 26941189365777) (lf 1071941933398343700) (lf 26941189365777) (lf 26941189365777)) (node (lf 64327135043605) (lf 9002947965552190685254) (lf 64327135043605) (lf 64327135043605)) (lf 3195205)) (node (node (lf 7822122132367603810436) (lf 819749696624312364) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 105015777091751) (lf 1130531061630828592) (lf 105015777091751) (lf 105015777091751)) (lf 6510338079) (lf 734172510832263184)) (node (node (lf 990878240020267148) (lf 918834385984782390) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 4228243487) (lf 1130534364192292972) (lf 4228243487) (lf 4228243487)) (lf 15503777959) (lf 13690830883))) (node (node (node (lf 79791760533807327459983364) (lf 6641539518842936737816) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1417261) (lf 1130494775330652172) (lf 1417261) (lf 1417261)) (node (lf 59928820162629) (lf 6789149506826970382372) (lf 59928820162629) (lf 59928820162629)) (lf 115457101795695841518534718)) (node (node (lf 44531361882121) (lf 7822338307344378200092) (lf 44531361882121) (lf 44531361882121)) (node (lf 16308936883) (lf 747687708499165220) (lf 16308936883) (lf 16308936883)) (lf 103367511432038389123694614) (lf 3211609)) (node (node (lf 118207768879239) (lf 963864886579478572) (lf 118207768879239) (lf 118207768879239)) (node (lf 12416639157) (lf 1130531062167699512) (lf 12416639157) (lf 12416639157)) (lf 1876163) (lf 10939990040)) (node (node (lf 1946361873) (lf 13422788680) (lf 1946361873) (lf 1946361873)) (node (lf 104466222612656) (lf 1062927584632881160) (lf 104466222612656) (lf 104466222612656)) (lf 13429720636300764741676) (lf 1335392)))) (node (node (node (node (lf 1335429) (lf 7379400270195359711248) (lf 1335429) (lf 1335429)) (node (lf 8412526040113556504708) (lf 14362083414) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 8412670172896167502018) (lf 936845484885409800) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 16577880275)) (node (node (lf 112710479093899) (lf 819738701508034584) (lf 112710479093899) (lf 112710479093899)) (node (lf 6936768500368374268044) (lf 747682759824424974) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 5436399631) (lf 9076734923155465437220) (lf 5436399631) (lf 5436399631)) (lf 3326231)) (node (node (lf 12013723795) (lf 98966650126366) (lf 12013723795) (lf 12013723795)) (node (lf 134702322573477) (lf 1130500274633703462) (lf 134702322573477) (lf 134702322573477)) (lf 2056413) (lf 3342701)) (node (node (lf 3825410071) (lf 116559910174766) (lf 3825410071) (lf 3825410071)) (node (lf 1564851) (lf 936857584546742342) (lf 1564851) (lf 1564851)) (lf 15906709733) (lf 819749701120606252))) (node (node (node (lf 1409392645) (lf 95667175669776) (lf 1409392645) (lf 1409392645)) (node (lf 2617548809) (lf 90170355646472) (lf 2617548809) (lf 2617548809)) (node (lf 44535120453641) (lf 1062977062656868360) (lf 44535120453641) (lf 44535120453641)) (lf 69826975031351)) (node (node (lf 1171471) (lf 6346391615862070296604) (lf 1171471) (lf 1171471)) (node (lf 97318524510351) (lf 1107970730014720014) (lf 97318524510351) (lf 97318524510351)) (node (lf 14027391120) (lf 8781478938181588418608) (lf 14027391120) (lf 14027391120)) (lf 3326257)) (node (node (lf 117110136283283) (lf 10604232734) (lf 117110136283283) (lf 117110136283283)) (node (lf 31339772698647) (lf 1098969578946330662) (lf 31339772698647) (lf 31339772698647)) (lf 6241820749) (lf 3416479)) (node (node (lf 12349284500) (lf 7896161325630509187124) (lf 12349284500) (lf 12349284500)) (node (lf 8389107757) (lf 1130534362313244752) (lf 8389107757) (lf 8389107757)) (lf 7449927719) (lf 12080144436))) (node (node (node (lf 1543626759) (lf 79173293703184) (lf 1543626759) (lf 1543626759)) (node (lf 7046832137) (lf 129752774836232) (lf 7046832137) (lf 7046832137)) (node (lf 128107132035269) (lf 9002947934765865107470) (lf 128107132035269) (lf 128107132035269)) (lf 1908921)) (node (node (lf 783713206245908618) (lf 7895990175650529263644) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 97318524526737) (lf 828747553654112278) (lf 97318524526737) (lf 97318524526737)) (node (lf 1098999269653364932) (lf 9076861048134287851600) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 3342661)) (node (node (lf 47832447000599) (lf 109962706092076) (lf 47832447000599) (lf 47832447000599)) (node (lf 135801968320663) (lf 1130534360165761072) (lf 135801968320663) (lf 135801968320663)) (lf 8523603999) (lf 963877532305375248)) (node (node (lf 2080563215) (lf 963870384137617462) (lf 2080563215) (lf 2080563215)) (node (lf 1564847) (lf 1130538762238869612) (lf 1564847) (lf 1564847)) (lf 15638257865) (lf 963886874261880899))) (node (node (node (lf 13624254603) (lf 6641602569237720039448) (lf 13624254603) (lf 13624254603)) (node (lf 59926672416781) (lf 882790748511567884) (lf 59926672416781) (lf 59926672416781)) (node (lf 100344827939109294114947140) (lf 6789194542823244169252) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 3219847)) (node (node (lf 3288473609) (lf 7896161312436369653788) (lf 3288473609) (lf 3288473609)) (node (lf 1482805) (lf 828752501791981604) (lf 1482805) (lf 1482805)) (lf 1108003719927611542) (lf 3391835)) (node (node (lf 100615985488007) (lf 11543740460) (lf 100615985488007) (lf 100615985488007)) (node (lf 1515703) (lf 1130534360702631992) (lf 1515703) (lf 1515703)) (lf 1892547) (lf 734173611149213724)) (node (node (lf 1297053187236364304) (lf 116561923440716) (lf 1297053187236364304) (lf 1297053187236364304)) (node (lf 680003) (lf 1062930883167813640) (lf 680003) (lf 680003)) (lf 1067481769849749676) (lf 1015875)))) (node (node (node (node (lf 1335431) (lf 6346391609265000529936) (lf 1335431) (lf 1335431)) (node (lf 30239724199943) (lf 1015904) (lf 30239724199943) (lf 30239724199943)) (node (lf 1630279) (lf 1044936275599491080) (lf 1630279) (lf 1630279)) (lf 68727329169461)) (node (node (lf 95118293082253) (lf 109961363914776) (lf 95118293082253) (lf 95118293082253)) (node (lf 8707709974640019669132) (lf 828747553117241358) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 12322920488879407054918) (lf 6789194543922755797030) (lf 12322920488879407054918) (lf 12322920488879407054918)) (lf 3522845)) (node (node (lf 46731190509587) (lf 7896107270340352737310) (lf 46731190509587) (lf 46731190509587)) (node (lf 134702591025317) (lf 1130511269750145062) (lf 134702591025317) (lf 134702591025317)) (lf 2056415) (lf 3277173)) (node (node (lf 1677893641) (lf 963865986225324078) (lf 1677893641) (lf 1677893641)) (node (lf 1466539) (lf 1062958374113345606) (lf 1466539) (lf 1466539)) (lf 15906676933) (lf 963864889196724268))) (node (node (node (lf 10000375941) (lf 7822239221555506102288) (lf 10000375941) (lf 10000375941)) (node (lf 7046832167) (lf 96767425511432) (lf 7046832167) (lf 7046832167)) (node (lf 5436416069) (lf 6789068428839538032652) (lf 5436416069) (lf 5436416069)) (lf 16577781975)) (node (node (lf 3154239495) (lf 711654509474201628) (lf 3154239495) (lf 3154239495)) (node (lf 131403519221903) (lf 828747553519894548) (lf 131403519221903) (lf 131403519221903)) (node (lf 16309215443) (lf 8781587028970692018232) (lf 16309215443) (lf 16309215443)) (lf 3359035)) (node (node (lf 99516071190661) (lf 95669054717996) (lf 99516071190661) (lf 99516071190661)) (node (lf 93694038668630720082395158) (lf 1130504673351368752) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (lf 8389369885) (lf 3539325)) (node (node (lf 1302683) (lf 12080382004) (lf 1302683) (lf 1302683)) (node (lf 1548445) (lf 1130533264412213352) (lf 1548445) (lf 1548445)) (lf 16577798375) (lf 12215148598))) (node (node (node (lf 10134610055) (lf 6346382606463792283672) (lf 10134610055) (lf 10134610055)) (node (lf 3154485291) (lf 134150821412872) (lf 3154485291) (lf 3154485291)) (node (lf 127556839325892) (lf 7674584206371291693076) (lf 127556839325892) (lf 127556839325892)) (lf 2056435)) (node (node (lf 9346855575561) (lf 7527091322972686172188) (lf 9346855575561) (lf 9346855575561)) (node (lf 1466419) (lf 891797948437413910) (lf 1466419) (lf 1466419)) (lf 9003002017000365523092) (lf 3293511)) (node (node (lf 84023517546408279848181766) (lf 112161729380396) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 9076626847213796245654) (lf 1130538758212337712) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 843877) (lf 13087408144)) (node (node (lf 999903581552459926) (lf 12214845494) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 12819226783) (lf 1130538762373087342) (lf 12819226783) (lf 12819226783)) (lf 7449976939) (lf 14228676692))) (node (node (node (lf 1155085) (lf 7895981166252251250712) (lf 1155085) (lf 1155085)) (node (lf 90673421184014633310388236) (lf 936833944040112140) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 100344827939109294114897932) (lf 7231952429390097743908) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 3482023)) (node (node (lf 97316511015053) (lf 963856090486456348) (lf 97316511015053) (lf 97316511015053)) (node (lf 64324987412501) (lf 891802896575283236) (lf 64324987412501) (lf 64324987412501)) (lf 5839167513) (lf 3162467)) (node (node (lf 6715326495144419672198) (lf 98967723868206) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 12416622745) (lf 891820488761327684) (lf 12416622745) (lf 12416622745)) (lf 1925283) (lf 963877533110681628)) (node (node (lf 1368227) (lf 963882478899740748) (lf 1368227) (lf 1368227)) (node (lf 1728707) (lf 936838887815544840) (lf 1728707) (lf 1728707)) (lf 1957999) (lf 1597566)))) (node (node (node (node (lf 1335443) (lf 711647912404434960) (lf 1335443) (lf 1335443)) (node (lf 127005875364007) (lf 85221546491912) (lf 127005875364007) (lf 127005875364007)) (node (lf 963880284776317062) (lf 936856480001851400) (lf 963880284776317062) (lf 963880284776317062)) (lf 13724936101521842143284)) (node (node (lf 112710479093893) (lf 954846692208443416) (lf 112710479093893) (lf 112710479093893)) (node (lf 61026184060967) (lf 1130512367651176462) (lf 61026184060967) (lf 61026184060967)) (node (lf 6510223437) (lf 8707691956389057855526) (lf 6510223437) (lf 6510223437)) (lf 3211553)) (node (node (lf 46732801187861) (lf 918821193724297246) (lf 46732801187861) (lf 46732801187861)) (node (lf 6936804533563976614036) (lf 1130517866820010022) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 1728667) (lf 3277175)) (node (node (lf 466969) (lf 11677974574) (lf 466969) (lf 466969)) (node (lf 2056363) (lf 1098987171132375110) (lf 2056363) (lf 2056363)) (lf 9003074085041038983332) (lf 11543273516))) (node (node (node (lf 13221666949) (lf 7822338300747308433424) (lf 13221666949) (lf 13221666949)) (node (lf 3825606693) (lf 107762541953032) (lf 3825606693) (lf 3825606693)) (node (lf 4899512329) (lf 8560036924712169029644) (lf 4899512329) (lf 4899512329)) (lf 2023669)) (node (node (lf 87420906365063) (lf 7822194192156302082076) (lf 87420906365063) (lf 87420906365063)) (node (lf 8781505959783715651726) (lf 1130517865612050452) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 7852433491) (lf 8560181070686570725444) (lf 7852433491) (lf 7852433491)) (lf 3522875)) (node (node (lf 117108525670533) (lf 98967589650476) (lf 117108525670533) (lf 117108525670533)) (node (lf 93696104730989123407757334) (lf 1130512369932877872) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 1826911) (lf 3441023)) (node (node (lf 1946329101) (lf 7896107283534492270646) (lf 1946329101) (lf 1946329101)) (node (lf 1564735) (lf 1130537662458789992) (lf 1564735) (lf 1564735)) (lf 16040911047) (lf 109964249792584))) (node (node (node (lf 13355901063) (lf 85772107743256) (lf 13355901063) (lf 13355901063)) (node (lf 11745452171) (lf 698136016963354636) (lf 11745452171) (lf 11745452171)) (node (lf 15772262603) (lf 9076861015148939018260) (lf 15772262603) (lf 15772262603)) (lf 14020088513050138345532)) (node (node (lf 26939175854089) (lf 819740902410338332) (lf 26939175854089) (lf 26939175854089)) (node (lf 3691405331) (lf 1062934734277804054) (lf 3691405331) (lf 3691405331)) (lf 7986667591) (lf 3490125)) (node (node (lf 87421443301511) (lf 954857685445673004) (lf 87421443301511) (lf 87421443301511)) (node (lf 3825655861) (lf 1130512370469748792) (lf 3825655861) (lf 3825655861)) (lf 106994141370981130044981282) (lf 819738699561877528)) (node (node (lf 6509813789) (lf 954873078608461896) (lf 6509813789) (lf 6509813789)) (node (lf 12685090993) (lf 828739301008310280) (lf 12685090993) (lf 12685090993)) (lf 68726792478797) (lf 14362894422))) (node (node (node (lf 24740957888517) (lf 7527055291976643887128) (lf 24740957888517) (lf 24740957888517)) (node (lf 97318390292645) (lf 1062934733606715404) (lf 97318390292645) (lf 97318390292645)) (node (lf 130305886822541) (lf 8781478931584518651940) (lf 130305886822541) (lf 130305886822541)) (lf 3260681)) (node (node (lf 96766755192972) (lf 10470015004) (lf 96766755192972) (lf 96766755192972)) (node (lf 93089501971846011145191444) (lf 1044925283906158628) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (lf 6510256153) (lf 3178857)) (node (node (lf 7896026205551489900678) (lf 100067235512366) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 516139) (lf 1044942876092203076) (lf 516139) (lf 516139)) (lf 7852597349) (lf 13087506460)) (node (node (lf 3557138469) (lf 13691240524) (lf 3557138469) (lf 3557138469)) (node (lf 97926681079912863791333380) (lf 792724797103849480) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 131407344877742) (lf 6641512492847125954576))))) (node (node (node (node (node (lf 1106053) (lf 5829873768000938803216) (lf 1106053) (lf 1106053)) (node (lf 1026919682631049378) (lf 14228095060) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 117111478853765) (lf 1062940778772611080) (lf 117111478853765) (lf 117111478853765)) (lf 7986913395)) (node (node (lf 95117487743115) (lf 98966247473176) (lf 95117487743115) (lf 95117487743115)) (node (lf 130304007577741) (lf 1130538755796418572) (lf 130304007577741) (lf 130304007577741)) (node (lf 8707854107422429315212) (lf 8707800041680603316260) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 3277077)) (node (node (lf 1543675923) (lf 95668115193886) (lf 1543675923) (lf 1543675923)) (node (lf 101716973740197) (lf 1130537657895387172) (lf 101716973740197) (lf 101716973740197)) (lf 1827037) (lf 3244397)) (node (node (lf 1677910025) (lf 918829989817319470) (lf 1677910025) (lf 1677910025)) (node (lf 1548459) (lf 1130534361507938372) (lf 1548459) (lf 1548459)) (lf 7315693605) (lf 13087522846))) (node (node (node (lf 1409359877) (lf 94567664025616) (lf 1409359877) (lf 1409359877)) (node (lf 8486322024707295297670) (lf 137998641561608) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 4899528773) (lf 1062963868517138440) (lf 4899528773) (lf 4899528773)) (lf 134705544077493)) (node (node (lf 7527046286980976582794) (lf 83571340214296) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 91277957943850287122169870) (lf 1071941932995690510) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 14027423944) (lf 9076870032243798425638) (lf 14027423944) (lf 14027423944)) (lf 3391789)) (node (node (lf 117108257235091) (lf 10603986974) (lf 117108257235091) (lf 117108257235091)) (node (lf 9002857885867424645268) (lf 1130533259983028262) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 6510321741) (lf 3219847)) (node (node (lf 101165338640532) (lf 109963242962996) (lf 101165338640532) (lf 101165338640532)) (node (lf 4094074909) (lf 1130531063778312272) (lf 4094074909) (lf 4094074909)) (lf 7047274535) (lf 13087653934))) (node (node (node (lf 1543577607) (lf 954842294296150032) (lf 1543577607) (lf 1543577607)) (node (lf 7046733833) (lf 138002668584968) (lf 7046733833) (lf 7046733833)) (node (lf 114912455614661) (lf 9076861010750892507148) (lf 114912455614661) (lf 114912455614661)) (lf 2007273)) (node (node (lf 6420178585566483398790) (lf 6715398554930970476572) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 3288719377) (lf 738675561106538518) (lf 3288719377) (lf 3288719377)) (node (lf 102762974726246480931749908) (lf 8781713137456840015942) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 3227973)) (node (node (lf 7822230218758660702340) (lf 100067101294636) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 101717107859607) (lf 1062946279485440048) (lf 101717107859607) (lf 101717107859607)) (lf 8523604055) (lf 734173610343907344)) (node (node (lf 990895282651873428) (lf 112162400469046) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 8523341871) (lf 1099008061853302892) (lf 8523341871) (lf 8523341871)) (lf 9076870068535266164902) (lf 13691805772))) (node (node (node (lf 1006739467) (lf 711652310450946072) (lf 1006739467) (lf 1006739467)) (node (lf 59926403964941) (lf 792718755963994124) (lf 59926403964941) (lf 59926403964941)) (node (lf 44535388872717) (lf 7674593222366639472676) (lf 44535388872717) (lf 44535388872717)) (lf 3162371)) (node (node (lf 3288473613) (lf 7896125283639350624284) (lf 3288473613) (lf 3288473613)) (node (lf 12282388627) (lf 1130494776941264932) (lf 12282388627) (lf 12282388627)) (lf 1108007568553951430) (lf 3277145)) (node (node (lf 118209782161559) (lf 963864886713696300) (lf 118209782161559) (lf 118209782161559)) (node (lf 101717107974297) (lf 1062950677531951160) (lf 101717107974297) (lf 101717107974297)) (lf 1876131) (lf 10201096216)) (node (node (lf 6509797401) (lf 13422805064) (lf 6509797401) (lf 6509797401)) (node (lf 565315) (lf 747678904554258440) (lf 565315) (lf 565315)) (lf 130307900154029) (lf 786499)))) (node (node (node (node (lf 1597573) (lf 702640713149677584) (lf 1597573) (lf 1597573)) (node (lf 1368103) (lf 14362312790) (lf 1368103) (lf 1368103)) (node (lf 8412634141899923931268) (lf 1044931877552914440) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 16577880243)) (node (node (lf 86321394720901) (lf 100065759117336) (lf 86321394720901) (lf 86321394720901)) (node (lf 8707709976289488486564) (lf 1130494775464869902) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 7449747471) (lf 8707908128071660404772) (lf 7449747471) (lf 7449747471)) (lf 3375389)) (node (node (lf 7748434236364146507923) (lf 810734802667208734) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 103916265447589) (lf 828753601303609382) (lf 103916265447589) (lf 103916265447589)) (lf 1810587) (lf 3285391)) (node (node (lf 1677893641) (lf 954858786836348974) (lf 1677893641) (lf 1677893641)) (node (lf 1564843) (lf 1130517868967493702) (lf 1564843) (lf 1564843)) (lf 15638241477) (lf 918828887084204067))) (node (node (node (lf 4630618117) (lf 7822230214356251344912) (lf 4630618117) (lf 4630618117)) (node (lf 7046750245) (lf 137999715434504) (lf 7046750245) (lf 7046750245)) (node (lf 7047028807) (lf 1099005860212703240) (lf 7047028807) (lf 7047028807)) (lf 13798700558169410289718)) (node (node (lf 25840603766799) (lf 6420178592157042720796) (lf 25840603766799) (lf 25840603766799)) (node (lf 105015240155303) (lf 747682760227078164) (lf 105015240155303) (lf 105015240155303)) (node (lf 5839167571) (lf 8781587024572645507120) (lf 5839167571) (lf 5839167571)) (lf 3391797)) (node (node (lf 86321931657349) (lf 86869875327006) (lf 86321931657349) (lf 86321931657349)) (node (lf 65424767508519) (lf 1130537658029604902) (lf 65424767508519) (lf 65424767508519)) (lf 8389369941) (lf 3441021)) (node (node (lf 237595) (lf 116560312827956) (lf 237595) (lf 237595)) (node (lf 8389107741) (lf 1130537660848177232) (lf 8389107741) (lf 8389107741)) (lf 7986798663) (lf 13087703092))) (node (node (node (lf 4764852231) (lf 9664692240) (lf 4764852231) (lf 4764852231)) (node (lf 7046897673) (lf 138004547862536) (lf 7046897673) (lf 7046897673)) (node (lf 1044949476249747652) (lf 8781713106670514438158) (lf 1044949476249747652) (lf 1044949476249747652)) (lf 135256306679992)) (node (node (lf 783713206245908614) (lf 95667980976156) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 11879702673) (lf 1130504671606538262) (lf 11879702673) (lf 11879702673)) (node (lf 990909030104334484) (lf 9076861061328427384936) (lf 990909030104334484) (lf 990909030104334484)) (lf 3162439)) (node (node (lf 47832447049751) (lf 7822338316140471222316) (lf 47832447049751) (lf 47832447049751)) (node (lf 7010591510958326464662) (lf 1098975076504469552) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 14967038111) (lf 89619862126608)) (node (node (lf 86441664369572064459407374) (lf 12214599734) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1564831) (lf 1099009161364930670) (lf 1564831) (lf 1564831)) (lf 15638241481) (lf 963886881576763476))) (node (node (node (lf 11476787339) (lf 6715389545532692463640) (lf 11476787339) (lf 11476787339)) (node (lf 59926403915789) (lf 1130511268005314572) (lf 59926403915789) (lf 59926403915789)) (node (lf 100344237589254090412032012) (lf 7674638258362913259556) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 3285391)) (node (node (lf 5435957257) (lf 954848889352650780) (lf 5435957257) (lf 5435957257)) (node (lf 64325255864371) (lf 1130504672546062372) (lf 64325255864371) (lf 64325255864371)) (lf 1108007568553853078) (lf 3490139)) (node (node (lf 118208171532423) (lf 11543756844) (lf 118208171532423) (lf 118208171532423)) (node (lf 12416639129) (lf 1098979474550980664) (lf 12416639129) (lf 12416639129)) (lf 1892515) (lf 878288799225069596)) (node (node (lf 303139) (lf 954875279510765644) (lf 303139) (lf 303139)) (node (lf 1614019) (lf 747687700647411720) (lf 1614019) (lf 1614019)) (lf 130307833036972) (lf 1597564)))) (node (node (node (node (lf 1597575) (lf 6420178585559972954128) (lf 1597575) (lf 1597575)) (node (lf 56628540203047) (lf 1032288) (lf 56628540203047) (lf 56628540203047)) (node (lf 98531217821732469624815622) (lf 1062950674377408520) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 13724936101522781798484)) (node (node (lf 112710479126669) (lf 7822338305145354944536) (lf 112710479126669) (lf 112710479126669)) (node (lf 8707709976289488437388) (lf 882790748645785614) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 12322920488879407054862) (lf 8560081975002093977638) (lf 12322920488879407054862) (lf 12322920488879407054862)) (lf 3359007)) (node (node (lf 29139004497941) (lf 109961766567966) (lf 29139004497941) (lf 29139004497941)) (node (lf 134702591025301) (lf 891803996086911014) (lf 134702591025301) (lf 134702591025301)) (lf 1826971) (lf 3309941)) (node (node (lf 3825410069) (lf 11677728814) (lf 3825410069) (lf 3825410069)) (node (lf 1466523) (lf 1130533262130511942) (lf 1466523) (lf 1466523)) (lf 15906676901) (lf 963877534184423468))) (node (node (node (lf 11074117765) (lf 819734303461523472) (lf 11074117765) (lf 11074117765)) (node (lf 3825524745) (lf 138000520839176) (lf 3825524745) (lf 3825524745)) (node (lf 57729796874309) (lf 8559955859918876213260) (lf 57729796874309) (lf 57729796874309)) (lf 16577781943)) (node (node (lf 3154370575) (lf 86871887822876) (lf 3154370575) (lf 3154370575)) (node (lf 131403384938639) (lf 1130504671472320532) (lf 131403384938639) (lf 131403384938639)) (node (lf 14430134419) (lf 8707908139066776682552) (lf 14430134419) (lf 14430134419)) (lf 3391803)) (node (node (lf 117108257235077) (lf 7822230229749414133804) (lf 117108257235077) (lf 117108257235077)) (node (lf 93696104730989123407855654) (lf 882802294390292528) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 14832804045) (lf 3359103)) (node (node (lf 1269907) (lf 98964503003188) (lf 1269907) (lf 1269907)) (node (lf 12685058221) (lf 1071984265065775208) (lf 12685058221) (lf 12685058221)) (lf 15638257863) (lf 13087719478))) (node (node (node (lf 11208351879) (lf 6641530511643681980440) (lf 11208351879) (lf 11208351879)) (node (lf 11745468587) (lf 138005084798984) (lf 11745468587) (lf 11745468587)) (node (lf 127557309112518) (lf 8707691946493453205524) (lf 127557309112518) (lf 127557309112518)) (lf 2056427)) (node (node (lf 1140973581) (lf 7822239228152575868956) (lf 1140973581) (lf 1140973581)) (node (lf 3691421747) (lf 1130517865746268182) (lf 3691421747) (lf 3691421747)) (lf 1098999269653250196) (lf 3342663)) (node (node (lf 87421443301523) (lf 918828890305691692) (lf 87421443301523) (lf 87421443301523)) (node (lf 9076653869361651826838) (lf 882806692436803640) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 942181) (lf 878287699444989976)) (node (node (lf 999903581552459918) (lf 7822338331533634011208) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 12819308721) (lf 1108019659154571380) (lf 12819308721) (lf 12819308721)) (lf 16040960235) (lf 116556688949315))) (node (node (node (lf 24740957888523) (lf 774702705234247704) (lf 24740957888523) (lf 24740957888523)) (node (lf 90673421238059478307651596) (lf 1130517865075179532) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 130306155323589) (lf 7674674287159932289060) (lf 130306155323589) (lf 130306155323589)) (lf 3514795)) (node (node (lf 114908697059469) (lf 963856090620674076) (lf 114908697059469) (lf 114908697059469)) (node (lf 64325255864357) (lf 1130512369127571492) (lf 64325255864357) (lf 64325255864357)) (lf 6510272585) (lf 3195235)) (node (node (lf 7895918115861830975622) (lf 7527091332868290822190) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1515673) (lf 1130512371275055172) (lf 1515673) (lf 1515673)) (lf 1990851) (lf 89620667432988)) (node (node (lf 1400995) (lf 13690994764) (lf 1400995) (lf 1400995)) (node (lf 1613893) (lf 1044925280483049480) (lf 1613893) (lf 1613893)) (lf 8523735087) (lf 5756068777307456864272)))) (node (node (node (node (lf 1597587) (lf 86871082516496) (lf 1597587) (lf 1597587)) (node (lf 819750800901554310) (lf 137998104625160) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1035937878814244998) (lf 1044942872669356040) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 16443662517)) (node (node (lf 112711552966797) (lf 963853889584152600) (lf 112711552966797) (lf 112711552966797)) (node (lf 61026184060943) (lf 1044920335231418382) (lf 61026184060943) (lf 61026184060943)) (node (lf 5436448785) (lf 8781478932684030279718) (lf 5436448785) (lf 5436448785)) (lf 3227941)) (node (node (lf 83418980840616371656237074) (lf 116558836432926) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 9002857885867424759972) (lf 1044926383417786406) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 2056395) (lf 3309943)) (node (node (lf 3825410057) (lf 95665968349230) (lf 3825410057) (lf 3825410057)) (node (lf 2056347) (lf 1130537660177088582) (lf 2056347) (lf 2056347)) (lf 1892455) (lf 13087637548))) (node (node (node (lf 13221798021) (lf 112159850332176) (lf 13221798021) (lf 13221798021)) (node (lf 3288637449) (lf 138001863180296) (lf 3288637449) (lf 3288637449)) (node (lf 57729259970569) (lf 7674638245168773726220) (lf 57729259970569) (lf 57729259970569)) (lf 16577896681)) (node (node (lf 96216999387271) (lf 7895981168451274506268) (lf 96216999387271) (lf 96216999387271)) (node (lf 8781505959233624260750) (lf 1044920335634071572) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 7852433477) (lf 8560226106682844512324) (lf 7852433477) (lf 7852433477)) (lf 3350935)) (node (node (lf 117110136348821) (lf 7527091331768779194412) (lf 117110136348821) (lf 117110136348821)) (node (lf 93696104730988573316399126) (lf 936845489918836784) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (lf 6510338135) (lf 3473791)) (node (node (lf 85837127663780156267462668) (lf 109963377180726) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 4228309039) (lf 1108013062084804712) (lf 4228309039) (lf 4228309039)) (lf 16040911015) (lf 13423370312))) (node (node (node (lf 13356032135) (lf 702645113075236888) (lf 13356032135) (lf 13356032135)) (node (lf 15772016811) (lf 698139315498287116) (lf 15772016811) (lf 15772016811)) (node (lf 13758980235) (lf 7674584207470803320854) (lf 13758980235) (lf 13758980235)) (lf 114852565098911132447113276)) (node (node (lf 5435957263) (lf 819740902544556060) (lf 5435957263) (lf 5435957263)) (node (lf 7717969971) (lf 1130533258909286422) (lf 7717969971) (lf 7717969971)) (lf 5839052823) (lf 3457359)) (node (node (lf 100615985504407) (lf 116559775957036) (lf 100615985504407) (lf 100615985504407)) (node (lf 31339772813337) (lf 936849887965347896) (lf 31339772813337) (lf 31339772813337)) (lf 1892581) (lf 900827138058944536)) (node (node (lf 2080579601) (lf 116561655005256) (lf 2080579601) (lf 2080579601)) (node (lf 1548473) (lf 936825693675814920) (lf 1548473) (lf 1548473)) (lf 68726792478765) (lf 117656200593475))) (node (node (node (lf 42334217805837) (lf 783709904489005080) (lf 42334217805837) (lf 42334217805837)) (node (lf 103915728511141) (lf 1130533258238197772) (lf 103915728511141) (lf 103915728511141)) (node (lf 8707854109071898132676) (lf 9002839860469435924516) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 3326217)) (node (node (lf 936845489248256140) (lf 7527046288075924013086) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 93091568025198314593337380) (lf 1130531060825522212) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 6510157849) (lf 3211625)) (node (node (lf 7896026205551422750854) (lf 7822320302841473335342) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 417835) (lf 1130531062973005892) (lf 417835) (lf 417835)) (lf 7047258181) (lf 774708756708950046)) (node (node (lf 88255274414894044026257412) (lf 117661971955796) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 97926681115941660810297348) (lf 828753594659684360) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 16040935598) (lf 7526956208386795044880))))))
set_option maxRecDepth 524288 in
private def p22886 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x72c066442398ee2fd42118c7717ea016c02b8c5f1892036c6418bf50b5e1904646471f8b1a366a2d7c3310b5d01ae0358bf48d8b0f9c0cb86c48dd307d468a44d78c720d52269c4d30a12135a362c4c10062140437286e90e4e1bc4362871f07fe155c317491598be2be462481d1039a24526d2c63909d910461f78410990f14e40e246898e4a1a22035cc85190e01aa211c23718cd0c461f7803908450c2618883090741321e3268c77046e09246338c8718dd368e2ea85e49b430ac469f4d918ada15bc0104c879a7e0ac457dc0db1891108e23e840e80d732140358afb0846321a57dc5831916192c63b823718ce16e457d8d91190536760b381aa98ab175c2fc4c3980963632035c06b19091c6622485d080d701ac211c4231b4116be0c585af1b39108e2c682370492319c63781f50b72088c15885d1189201140cf8d91190611242118c808def1c9c37b855c8ce707d4112406b80d6369220fc6730d950ff6392871880d7368c1fe8c8d0b6e0fc464381f5044a088c19483d115f631dc265834118be1384035841e95f716dc0fa82230492067c63782b11892011421187171901108e01580650cf61c9c36284ef0c8e322a1fec5b707e2191463b823718ce07d411281c18c72108a082c19b00c901ae0c5804715f62be41f3802b00ca19ec33c87270e4a1b1434484ef07fa0ffc0a98c8b08d612e426081051872315401a83170042052403581c10741369e6ad80649b47320c6d185b91b4b319c11b8da09b4736446d0c64d18ed364611b824918ce31bc0fa8d910445367602583e909be105c36786d30e4a1c3c33c868b1b39367e03480f501953676032800102a5366e2eb85ec9b330d241124d9787ce00ac1ff4d3b834234ea12fc25f0741107e6408449083d356e6ad86c49b2b07040a44d93805613ba6c8cd8b0562322664484931891363e2dc84ca9b1b0fa42d784dd082d362e1598d3e9b132fd406d8c4900ae08ec6334d859b0a172a6c3c51308fd3616378870289df0f9c2c484bf07fd13b6276851109dd34a602f8d289b0713041ff415187d2105c0a88d830da5224e0c584df11250d5e2d784e3082d0d561aa838d06ad013602681cd02a105d6005800702e9360e387868a864f016420f4323864e0e141914d1580be34520bec1610a9e13aa0bcc17d002605e26c0c1f3006e08122f9c109028517be2f985610bdd35fe328853300f6140c2f182771afb1cc4354c7110d510a9e12a82a69af7166c1064d7980d20282674c2a70ca633a26bbc109028d35d603480ca9ae701a40524d718a2a0e826b7c2d71aa70e046a9872883af06d428381d69ad304ac6b44d6d90b622940f1886890b7077c0f58926844f170c1134475879a11d2336c66d10b535ae3a186bd87021b0435e48b58672219e39e86b38e461aca42dc8b510b6076c43348b583be079445a4d698a72335a0ebc0cb03ad07260d981c8814706e40d980a29acf1b44389c7270e2535960fb82590041358e1e683e49ac300542bc47158e1e1c526afc2e1074135760fa85bf0af1356e393867a9ab31b3c39286789aaf095c15c46e18e5e1c8c370460d8af2195430685229aab23e442581db124d354e39c86b49aa30f9c1fe4d4f8e4a1b3a6a6c50f0a42120232cc6510cb130fe07080ef01da30fa6a5c65107521962304c6550c1135261f3857f086e0ff26a3c5fd04ae0e82304c6090a4502ae0848144814f029c00480aa8bff0f4c2ff4d458a6e10042404503875a178c32e41d5836a075223ac25705960af2238c4710a0611d2336c1eb03d2078c429466b800a19b43354d43859633da206c58f081935062c885d0899707d41a382248993132426585229a7f07d42dc82229a7b189432746e787e2112c2db84208cdf19bc37385009a7704240bd4aa987de07cc01f80208e2f112469946858e4e1a12339c6730e2d2a9e5548aa70a4534e62cd803f081d34de37886ca9a6b112c699c5b71a59224626088909a63042c1d04073837201ca155c2af05560e82697c70f0dcd10761f8841c9a5b0fc420f4ce783ea339a694c3f11a5134ae1c382bc99cf08942dc85c508a91b7e67386de9a53171420f4d278b860892692c10902e9348e1dd81c69a4304f409580209a3f049c09b8020838f14e40e34d1d87e2108a68dc3f10b8a108a688c1b31a2134660fa85c5044d1c6e36386838e361a0a687c1b31a1d1a1e38786868e0f1c6c3834d178e4e1b1268ac5c50449344e383871b0d8d19d633a86de8d4f1cb43534d118a76343e1da81c89a1b1404685c6c50e4e1b92349c53b0d2534260da81b90191341e67e8d058bae17aa681c6b10e461cba680c257057533fe2b585710bf133f62af85610bf133ee33b87328283050420584d699f31cdc3944cf787660f9267ac37119b133ce04e81c899e307dc0fc83a099df095c14946f58ca21bd2348c72d0d211abe39686ae99db0b8412b83b7074133ae1dc813119ad1bd629a865a8c0304e40d645ff836a057c0ea40cf8bfe15a430040cd819a004406746698cd21bd42ae4ce999c6198a673c7110e7d33961538ce38e7e1aae38886aa99c304240104cdf836a075a66ec4b109a11cae396872a8d2f1ce434b4cdb8e821a6e379869a8e6f1ce439b4cd987620f92349c1b3013e0eec0e446778cee1a4a0e3c1b30266071a66bc1b3038d33562ec839b0a45) (q (ReplayFast.packedGroup 6 0x157c1058209061e09f41d042af98620a265e68bcb051232c46248ca5045a08dc6498cb90b22082c104827f04fa0c1c1eb83a0851330c45e68bcb046608fc6528c9300ae16ba142ccd118622f345e582891926091c116823f0486333c6528cb1197231242dc8c51055e0a146938224855f30c41448c93045a329411f8cb1048e333c6248c51048632e462f8c6119a2036c0c381cd1b7e0abc0e8881501f6123c66648159862090c65c87f9102a07f41b888189b7f312469f8c511a4f017c69342899862370465c8289194a08ec1198dbe9b8330c4124824f1b7f32c466782811b6d0a266688c31179a2f2c1448cb1049a333c2d78dbd80be015c664849318a10a261448281041236042af8561060e089415580110442098c1a283a09ab335640324289861e0a226ddc599041536e60ad810e9b6f16441044db19a6a33326d7c4c11b6536b667c866285130a2410245af8b7216443398223041616bc1044da18b36082a6ccc3b307ca363e1c782929b13166c10446d385020822337c05109be01ae33786d2805b041c033802d07d201ac0284d2789263322343c6c90d0e06f4090448982620ee429d8cd68907120c28584888de300c469346ed856e1bc2028c0511b5918be30384ef0c5e1bb43644d8586d60f926c1c2e1063935fe270862e9af715a42f4471b8b0a019c017826d01021c6c6a84d49899a051a6a1c4651a9134e626081850a01349e26083fa9a330e1c0e44d158af6172a1a1c34302f50c5e18b84cc99e71bfc2e5470f805e1c3a676c5891b6533561da8cd6991b0f3c0e84c89806213ba643c2e3021d1ce6173810e8df31be463c8c65046a31b2396c4cf0a321202393c36f06a91c9622f80728e472bd457b85228e3b345c1fd47118b1a1742387c4671a911bee04280208df31be4638823118d11be611c824b18c51bce15986f18b7e088a210c5c508411bbe2db84208dbb0eb46bf46cf8cae33521abc3e906ad140e3288502828314dc0a0465f8a7633ca0ffc6510cbd07be0f781fe837f06bc0df43f987ce0fe21fdc3e707f5073e0d881ce882f0fa420b46658ca61992330c6530cc1196e328865a8cbb194432e46638ca6198a360c43b0d9d1a5636086948d771bcc35d46bf8de61b72356c6bf0d5919fe35f867e8ce31bc433846d58de21b5236dc7110db51ac639186b08d471c8c35146b98e5a1ae2333c72d0ccd141639c85048ddb1c3c38e46818e4e1a02002c7250009157637d855c8dd71be42ae45058dd6141235dc6ef0a091ae6376850487031ae41c046b78d760e02333c6b70701001633380048ce319c40024c838366321a61cc43118710c9e1f8832698ef07cc6bd4c6f879a350a206c3ef0819132e02d84ca98cf16e46a0410f836e043a308c6550c21098e0fb8262844707d4111422183ea08820e1c1b3038507160d981c4841b07cc106420b83e6082a103c1f3040d08260f98208843f07d410f441387de104a2ecc6570bb110861f8842085d707e4175420583e608120e9c1b503a507460da81d08deb0ebc37a440f87de103a0a8c05b02a1317e02d8d8e9893015c6d04bf580be346257dc3ef1a712be61ca838f06a12456010856d0445224e0ab8020852f0ca4374429185220e1c14b41c187e20702367c0311b051b2e2de8d2c8d17175c2f443118b2a0c422d7c3d119d90ffe1f48031098a0ffc0aacd850d9505460fa834d1a4d01ae33586d0809b01ac5fa824f18ee01340258d99190501360358bf50476319c0fa824f18ee36bc6378af9009a321402f85c51a2a317c1118345056231240c5815103a20734434415197ea01ac1278c770476319c02681f506de3452026c06b19062fd411d8c6703ea093c63b8daf18de01346d88c5e809b2fd40c3806b190616941f48bf50866054426c84170da61c3c34586cf0e4a19e411d8c6702aa015c6c48c4900ca0004026415580d6320c2d283e917ea10cc0a884d9082e1b4c387868b0476319c0fa8daf18de05540008c8882ab2fd40358c830b4a0fa4219815109b2105c369870f0d161b3c39286790476319c6d78c6f00ca034c57d84d903ea0ac410f83290b5e05520a8c06b17ea320c11d8c6703ea093c63b8daf18de36c40358bf5190610cc2d283e90476319c62f889300ae31240c584df082e1b3c39281cd01b619e40a8800100c9224e62f806b17ea320c219823b18ce07d41278c771b5e31bc2e486a1191a138c22b889306de087c15782b1122908960fa822504460d041554c8982a60ca464446a183ea1a826c1c3e70afe360a6d6c3e91b5936d62628db387ce0ffa6d8c34700b63226644821e844f016c0fa834d044d322615882b3191136266c4806a9b5f01ac1268bf4990b07d46424dad89be105a6ccc0491b3207d46334dab83ea0d2468a4d998092011c6338c5f190b0d1c68a46b580da148a350c5c31b3101ae5fa8c850d6a16dc0358425087a1a826d4c107030a054a645c5b7084a34b2640c53709a11c862d985d08d431a8464046b5990601ac2188bf48d43163c2e8468d8b12131430d442384da16142358da284331ce435a838080d7321403580430846017c02e805918ce317c5fa8c4903e236a4322864b191a322c0c583330b621384303862f0e3a1c8438786bf0d4219f4346821902a6055400080af00c936a602f8c6717ea08dc63b4423990a01ac32684228b5f) (ReplayFast.packedGroup 6 0x78c2a28525075a0954161883b1bd627642f785030bc61ca4655873704320cac33041ff929a0b040e3827700ea070c688813113c6078c6ff89a704aa0e940fe89df13ca27642f1861504e635f40ff42779bfa37140d88dff078a09dc1d689e484ef37fc12a8cd70a76070c16083771c02269c41d89e513b2023c32885e304ee0b546e4831d0c460822700cdff04aa0b040e381fd04e21aa439889df13ca276430a81fe9bfb04c44f181e3134e37fc1d282551bf937fe41d82cf130137f616081c703fa09c4354873113be14946f089e49bf7278c0ee88e29bf3095416286dc99b715341e4862d19b537de02b821e9beb0f242a686629be70f3416783e49bd304c40e147358b2e082234ac3cd1bd114b61d5852d0c2a1a5439a81fe9be335f432e4def868e016c6924dd190ce199266dc14f0cca336c0e74dbf9b7e245a4f4c05b043d1ade2cb8206870308441c043c18ca619444f44381878206c41c086b70d661aac6e842f185e206fa6f6c677037d37ae04b8d109bd30b3c67a41ff8bc614cc0ff4de78a66140a6f2c615060111ce22d84729bc719c42ae4d85879636126f0c3a90c2a196a6a5cd4b122d377e048808700413776289848488db1afc2364ddb90ce19826ecc45b08d9375e09c84d086030ea4180865a896712cc0874dd5845a325a6e9c37707c9373e04a8dce9ba30cd40e682a09b9f070c149828d025e372a6e6c28d1b97165c1054dc982620c826e3c4b109d1352e6df8dc507660ddc41d89e513c60b440ee83e511c60e3c1e581c7012a0a4c14689bf13be070c2ed81fb022204c44d382d7075218546a5872f0d620c0a19bc211066d37160f189e29b8704e41904dc180ae00822b8c5630ae136fe44a81e113c536f61e5836d07c936d66be82729b630b5c10886b70d560a8a686c6530c5a0b5c6864d958a96116c6ca4daf8bee198a180cd030601365633186df092d04fe09f8cd69ad7178c47d4d278d761d02686cd6b0cc933b61e682bc99c318b4330452d874a14b403f8cd9823a06fa669c0c105791afe35f873299a31cc436d8472999f02540e44cc9851a330612d85e88ae315c42f44cb987960d9466c420580760812658c90300fe22da652c591040d107602e841c99270ddc0d54c61832e13040188d0d1b65317602a8ce09863042c17546a58a9e07521eec4c519d9061e1ee81870dda1a9465246ed80ae1bb2352cc31046e08ec65c864d199d19f601a8cd1029233c437d427784321a9413b43dd87ba3294618867d046e32e2013c027087a36ba628c037041120562cc82068e33163c38c467d98620f74652864d0476333a208c59b08210f766188c51008a205465880dd1a4e333c6ca8cb907ba317c3258c6119a6332462e8183047e324c633842500ca19ec33e84c31a2e34bc28084ef09be3302664cd27199e365465c8815196230c46648d9f80760f5a6cacc31102a09246584d338a9e337a664c23f1925182e30582ea998333042248cc89a4f30c440a824d1961334601a8d94863700ec2cc831b0415333624e88a4988f166c01f8412979b098c1d04815830e0acc067818683130ac40c446e7862a082a208c03f082116be1588d9e82a7054c26c8d1c87bb30c40118029004e324c62e83d78b220d16189820a855f16dc1a242ab889a1742142c45d0bb108961708352831303e4169418799a230c45e68bcb030e001c0c48ccf05560a146238037192608b411f8243194a32c465c85b907ba0892142c189199e008c0038c31050a32c41198249047e038c6528cb9192616e462f803f007619cc6308cc118ba0ca40238183020e019433d86791a2e1a240a984d9055e333437384df19910abe24582af19910a160c48ccf0046001c6188285194a08b411b8c93197200fc01d8cc118ba0f5c1428ca5186201240ca80650cf6345c277864b19a50f5e0708c30868b112c19342af9a6a333423386f0850b312462884931a4e33220c4c023000e0024618823b049a091c6528cb1192600fc01d80371982317462381891992122c2498ccd18a20ac407c80ca831315fc618843f048e324c1268cb1049e32e411d8ca5179a2f2c1eb8c850b8a31446308225008a03540c1827f061e0194103867b0b32345c6da8cd2830f33446188bcd17960a1462381870312324c1558ccf0476093c1268433194a32e46588dbf19910aae0c48c930b221094618843119920a262db85d0831330c42128247045a333c65281891992017c6994189886230c20c3cc3105120aac6678189192608b41218ca51972317c0c38c60831330c45e68bcb0b22082c0c48c61068a329411b82af19710d1602d85ae855f30c4189819518b906266188189030632e41898c5c855730c45e68bcb0476093c1268247194a32e46588c931b7a36c4112855f04160824183827d05560e841a2821e851330c40128bcd17960abc664828918a2011406a80650cf61a0440a8ccf0476093c1268247194a32e46588c931b7f017c2e282251b6309fc1878204902b30c406a8067102a324c1168ca500be349e2478db0902b16dc61880250b220824132808108c620546608467199a206622585d0902b1124207428998620f5c1448cce87af0164618823b049a329465882b10683171411142af98622f345e5849318a20abc667823b049e09341238ca5197232c464980570562087c1118341068a))) (q (ReplayFast.packedGroup 6 0x2045338b470556008c29081b30a1e14741fb858508d6121c06c826f15d200ec51a8ab3099e10f40ca80270982225c36688e513ae19fc03c8065009601240238b3b16162b2468d841902ce19ca06cc50f0a420fdc243808114ce2d1c23582ab07120e6c14980d900762acc1fb878e81b3143c29083f7090e02045338b470556008c1c4839b05262ba451a804101b228d4574824316650366235858501b206040d08ac9087a011c0708da71aa1036623581b510e208b45858def03162b22040c08101b22932075c1b503fd0366040838907360a4c06c824d1765036611f8b010b2208cc1248207164a2d9c2dc83690ce503267028b0081030aac3678a1d01d602042358e13147a00f438d84630a1e1474206864709a1020636782c905560e241cd8293143a03ac3658a4104da008c0dc81b50b0e384c51e803d144a07bc34f868300ce288441180c880cf019c06c80808b0f148428783f7084e121c4a440eb85561b3c50e80eb0a42143c45d83f708d6121c2c348bb9c2628f4226871b848229222c3c6cf07120e6c1498a1d04da06d447f81b3117607744a940eb84da0e241cd82930a42143c2428a4508d203ac38d41ef8b0e09b40f7823d04820bec51c8a490c962952411c1fb01fa1e4c15b8e088f1f143c28e84cf0982253a367c6cf0592093453c85b314f20e241cd8293046608fc1248a6314c229a4339859106d2081a385c793056e08cc53146cf85920aac1c4839b05261b3c3c788230e16093454f8793056e25661198b1e8e1709343858b7d007e254611f8afc8e17038c215870a9047208c1268b90926311ac21f8d50904709b4290850f0b7a34b422384871c1e11ac4aa478f8d9e1e3c234824d17491e3e290850f090a038c136838907360a4c38dc10310451b3e11f86ce8e1b10c42218b8c8d9f1b3c704826d05560e241cd82930a4206dc287851d03722aa401d8591090e0924386852309aa08cc5898aaf165a11ac262894e8e1b08cc58746cf84920b242d980e304da0e241cd8293036e06e437686730d9e2aa46528c6706d2109454a8b570e1711ac38d46cf8b6619cc1c4839b0526145c28e8aed18be1a845638b0909d613840c5836f10e918161cb851d0d422bc2164c2ab001a003c1c4839b0526148428b83910a1e0e5c28e86cf12620aec70b823f049a092438582c916062edc3028b6a8e170e5c28e8a6114f229a4302c5910b721a8470d42c98a1e148415585170a3a1b3c1cd839112620aec70b823f049a092470c8487057a008c006800f07120a4c13680e30c0a1c2c164846b16f20abc5ba42c984da145c28e882305922d5c5ba86ad990a1a842758d1a859309b4211870d0d5a0b22385c1b315fa2df401d846b12b22afa302c60516fa1614211846b08561c163858d371aa118162d583e904da17542dc895115da2d5c2c88585084611ac2bc87050f1e181433449518b720e5c28e8c5f0d4225442c88e1b8af22bc6291861092a3145c20a851d09e22bc45638b0908d6138c4a84e19801a003c1cb851d007e2bf470c8aec9c2f0e6c1c889310576143c28b85210a3a1b3c155800d001e0e5c70b83f71c26090411e8a49147238662dc858f0d4215e432586109c2f2874136839b072224c415e8a51037206d451e84230e1a1ab406482c98532034c1644e13947a00fc5164175868e05d2498c9311c2638565168e09049a088c2dc8afc9c2724c4704823f0482088c2dc8a489c231e4c07e493185560e241cd82930a4206dc0d9850f03722aa401d848712622e145408ac508d609b44acc1bd117524c62878521037206dc554848707120e6c1498931143a08cc53182230b72093453c493184da384423589310bee2562708ca3d04662c4c11185b91c1f09345be491583ea2452705ce0b053e0a6c5944e0b8a42145c287851d151a0a745534793837206d4068479181a22a42155c38907360a4c29081b70a1e06e43c98b4714ce382c5748791090a121c1f7802103ea2c2c2b78567045e0aac5a1479195d209bc0db81b90f2211ac59b83ef004207d45858e0d845a28d2705c38907360a4c701c1b70372382a3c9ce0307120e6c14981b703721e4c135826d14c2382e10481f30aca00823c9c38907360a4c0db81b90f361e7c0104791836e06e43c8879300412de65bc846908ca29b25bcca7508d62de2704ce09045208fc5184e0995ca08cc5164e078f360082701c1b7037229f4701802103e62c04134838907360a4c3cd4e0387120e6c1498e03164a381c1148b009c0f15941044e03836e06e40fa80210aca380c70282091601381611f8a4c9c07380c135879e9c071594701826d0f3d380e1048a6080d713740358d8c8a470c5410340718a7201c40348523071607220b7c16b02de0082700c5430ca606bc29586b89bff097415e4dfd8a4e11ca6a5c2550162352a6fdc3d30a9e05c40ea4de988b211442db8d1c9b930f4c0af81d09b8b153c0b081d29b7f153c0b081d49a970b141bcc3c70bee33a213dc3d302da074213ac27b06f209d2661ccbf184a10ac6614d0382620c8a672cbf9191e08ec63543059a060c1257cc59904190c0e1bf830293cb04cc64149e3877237a2281caf905750f060b281aa8657025c0e242778bee339433241ff9a96245c6df8dfb076a0ddc0d881c703fe0f946c283bd079a26fc4a689e313be27944f383c11302) (q (ReplayFast.packedGroup 6 0x28e40f98aa91b3e120451e8a25099e119c260874d0576294414e89828e9b16341cb851d0bae15e432586450c2110ae137804f004e14840db850f0a3a06e40788233049238245318b1b161e2aa46cf84811626133c55784670982040c41e440d8b6e1c62137c2ab004e2564524404f8556013c524826f004e145c28e823304921d3458f8b630b8a3214206426f8556013c5248027036e06e413782af95522542137cb9114922df4215845501d504161248b6281bb05d456c404f809e009c040839b0712163406e828d020a28741378819148229442d581b9036e2aa451e802f07360e442498a210f260aec3398329055e190452c42af8ba2109426e862f14aa192c18d8a390d8a2892137ca51037206dc554839b072216e42db85b504de28c415d803b053a289452c8a41147a145c287851d09ce133c26084dd131104160138105009e23b42dc85b7055d23b601381050736013c1c882bd0102163440c8223055f08cc5948b1709262a32082c38907360374146804f072204142128c6705761e4a082c2af037206dc1c4839b01ba0a3455488ed009e009c1c88793057616e447f81050096011c56a84cb12a709245ad4105820a19e46a78953170a2dd42d58d8d00a22e240a88ad092a7041433c8d4f0cf6345c6c98b9d1b2636345e78bd70b5605440288ae291ff16e433981b70a2e0e441cb851d036a192c31f831b06a6139c0d6817691db00940158a6c820b03b408245ed94da29c45428a5f009607be260806a81bb009c47680ed009e02040f788ed11fe03741cd839112a617b415e4953809e009c708879312a5037625288bb004e03741cd8391057a254e4168d3f1c1524e611f824915d923fe2f780808bdb06d415785ed03fd23b60278a5107360e4447682bb0f2628842498d35148123b602780810b1a17bc2f5856907360e4447682bd044523b62e888bb894a3422411c389072e3294701803b06411816516823d0c9a28e2027c0810bae013c3c886048f8700a40128a608f2316342f546058102013c15580271492175c119823f04922c7c57e8b6303ea16fc2cb8e030c0a1b2e0078578809f0aac013839b036e0e240dc828d15521b2c027879114f22df401280e3046609243a68b1f16c62efc2df86ed0ce6132c54f832915b201140c584e100ca19ec33c8d170d1213bc6d48bbb06362afa3a6c23304922c7c3508b628e971d34279874a8f2316cc62a80808e3716cc2fc404f804e0aac04085d707120e6c14685970d9606e40db8aa903e6143c28e8a3d149216cc69a8a410f2200842bc803b0402289426784c1009e28c4029871b148206cc28b851d14b2139c3e1404f948206cc28b851d0ce61bb43198a2114b2139c02787c389ba01ac4d6811711d91e4669a86411482145c28e8a590f1f139c26e87dc8e371914367c23114711b2e0dc81b71552109436585ed1482109c51e45ed887a10c45ba42ab855611142f6868b004d17b615581b703722aa42f6843b147903c607880e314e9037606e80e314b91a7e5208a5109162912155c027036e06e415585ed147a2aa4345c241145917b612680268b2b00f42f942ab8556009a20bc04b082d0aae12682aa8b0306dc0d9803b02890aae125857f143a28e40178241046a28b451882ab0d8213bc512831b14a90aae3508a590b46055206cc5d71ab9009e06c8b43004e2ccc1278a34804f020406c8b43004e0aac0da81ff036e06e4164802101b22d0c0f981f515d208bc58542c987de0fc422a402781b22d0c28b851d0b022c2c3508b530b2a2b242758027084a10bc2108b3a804f138451a82c9036e06e41238ae9155200ec59b8ab3004e342c69c4595836e145c28e81b5068e05fc64284e6862f06dc0d9850f0a3a051418b81428557109421d8441166e2cfc2ca82aa8b0308ec51a440f8d4210362758d1c859315fc2c08b37007e2ba2155c477081d036653381b9036e0364155802107e22cec51a804b07de2cdc213802f081a0b24599819f0b0d0b261f88b3b07de2cdc28b850f0a3a192c3228b4f099a2d4c27384bf09ba1f3a155ca3503e62ba40fa822d161509be0db81b91b210366040858d14ce0e6c1c483910046036459b8a35087a0b24155868b0ad216cc2dc85b70b6a17b458582bb16762d4c146804904de30e401d86d7156619fc0ca80648d1728d459b843d0b1a17442258b3b009610340cd858781c20192206c43d0cf619e468b8d4f1b2630e45a7863f16a50aae2c682ab0ba2112c2528b3b1a123154548849316950b2606c8b37146a10f4011800d001e02042c68a67167e353423382c90d162cdc1f3858d0a1e0e5c28e8b4b0c8e19045a784cd0c222d4c2c484bf09de181c2bc85a90f861b0c2e98668859316dc20682c9167510361cd8391037206d42d985b90576034206cc08107360e2401f828d01b10b2659f848d15210aae1cd8391037206d42d985b90b6e2d2c15d8b3b09261e42137c1b9036a034c06a80c71521036606c858d080a11342248b3f1676122c6cd8b4a81b328d406c81ef88ee17ba06ccb3f088603aa040c39b07120a4c1558081168e299c06c8b37146a00f45598195007e2ba413781b30a2e14741238243045a07bc5a18b3316161a8462f85b916a613ac564867309c222fc43a895b023a0d9c49c41ef946a00fc574803d0a1e1474268824704862d0c3258b3281b3) (ReplayFast.packedGroup 6 0x841f88b950dda020e2458bc2809301d41378aa3053601242028b2480932934024820f07f60094072826f154608dc1348b671b3e2b0c041805900aa2e5456e818300ca19e46a783570c8a2f2a041c3fb1b3e2b0c2c88a4d004a03940db81b915522e0423381bd031e019433d8d170d020f740418bc704ca148a1fdca4d16020fec207c2471765101602b808101a30ac406843fb84de2a8c03a83fb164a312402b800487f72c041ebc22d14990a6e2218a4c84df293403a826f0536001402f82aa855f317c2dc85170a3a017c207429b84de0abc14d4347868e087a157c2b3022a0aae2468b948537123c5e142978dce082c18984d084df2c9411b82690c9a2d9a134cb2504762eca068c1b9036a015c0684201903a076440741cd8a6a0ebc32e4119969608cc594411580be0d02082c05f0d5903c60788b0b049a2c7a078c23304762d0a06ec249161d013e0028007146a013c510805701e20e241cd80dd052636dc70440dd81e200140278a2100b2015c02a8a31146a0e6c1c882311472005452882bb053a191406e4015802a005c2d9874c81e300140278a2100ae28c451a8235149103765148a311482145c1c883970a3a29641ac84f109c60ccc4bc404f800a0374520805d145228d402f8a3105360e44056839b057202b402781b501fa073440b40dd815a287451a804f000a001c1cd81b3072203f406e805b14620ae414d88091c1208d411881bd149228e41eb8a2481bb105428b851d036a28a427481cd09be206a033c5d70b7e0e441cb858d0dde35743198352809f013c53380e11469013e07680e71439011e2eb858d0bd1009e2dc8710800b013c0028a45004e0aac08280dd036e06e4119823f16360804026400581e2001401382ab009e041406e8081022a04642338a71008e019a08ccb75091612345c28a970bae16cc2fe82b704662c4a08ac00501e2009c02784630556041406e80810a420e6c0db83890a2e143c28e81b915520a3438f8115047e1c8a08ac48b047e2c0a033c06714e103c60028463004e0aac027810501ba02041cd81b7071206e450e8a4108ce28f4554828d0e3e0452002c081004e0aac027810501ba14840db850f037200140788a2d1552120408c85b30bae07cc52085fd091a288415b8a310f8e1d3436740f1800a03c208cc115148103c60828a4101e204562458a5081e30e241cd81fb051a2874013826901020aac027810501ba16340db81b90b661c7c6a683ef0ba210147034005809e04143868027009e0aac08280dd036e06e40028233047e298c1008a6080cf122c5404047891a1c2c52e4005804e08fc013804f0556041406e80810a420e6c1c485170a1e1474002828d0e4616342458d0516050016013804f0556041406e8005037206dc5548233022a2c5a002c04f037206dc5548005004a009c07882ab020a037402580470da21b5c68b86810cfe019c0418065046609240c0848b04de0fec25c81190b020a5a137cb8504de2a5a14bc113155e1bb45444047809e001401380f10556041406e8249008d09be3768b12808f19340234201955204562288c66808f012c0128233161e045433d806504021b1c3418046840306040dc81b715522d5c0da8d5107f6155425c84170b02136455a817703062b3208ac681008f019c54a86ed09162daa002c025004e013c04082ab020a03742c68521036e143c0dc826504d2001433d86791a2e353c02381151552120438f81b9036e2aa4701803b02a6122c5ad8b751572148c1ee8b9c82a72e140898b6b07ba148c5e741158a42145c287851d0e462bb40258e0918be1a8456383571611011e1248026800b009c02782ab020a0374002804b0092011c58b8ad518be254a002c02704d2009402780f10556041406e8065046609240028b1715ea2d6c62f8d9f15aa060c55c400587d2009c124823304d206dc0dc848b091a00145548ae51606385415b8a8a800b009c13482650556013c08280dd0102148428784810e3e2e14002811396062dac6cf8ac4800b00940d9800511d1041e62f8ae0800b01dc08c811307f61b0c3e2800481bb14840db81b30a1e06e40da8a7914922e945c8802501e210b41f4804b020e054c1348afd03e62aa4240845316fa23843dc87bb00ee008401d8abf022a19ec0328233049206040c18b1f01ba2d8a08acd170cd604541fd415394f229245d28b9101e2041c025842d004a14840db81b30a1e06e411f8afd03e62aa4240845316fa23844a487bb004200ec1008abf1346045c08e80651ab60fea083c1b70372119c1578b7c820b0aac01381b7037210ac52482af004e0aac027842b174a292407881b9036e0fc413781f50042008c2e28b7d087208fc57e803b157e041456c8297020d04166428104820f011c083818300ca19e43448152885709bc0278081085616342eb85c50a42143c38c84810bd11bbe0fa874c885709bc02785170a3a1c5c2158c850d4213ac6f486ee8857322c21580270f26092453447938856013c013879304922d7a3c9c027009e10ac290850f0e2e12043c9824916ad1e4e23380270a1e147432384cd049227b425f8b6e88571c5c1378a51147a06e40db83f103ea008401186410c8e1ba468d8a5914aa0ca426c85a90c5d09be2158a31009e291450e826f0b6e02041f880270a420e6c0db83910a1e14740dc82311c12)))) (q (q (ReplayFast.packedGroup 6 0x2f4c121864516d500a606885210a2e0ca437485b904420acc33980070092016c0218027084a00c4287851d01d62a9c5818ae11732062c61c80290dae19fc03280d301aa032454040eb8b720ca4339805b0dd203ac56382430c9a2b32075c331008f011c32680ea808f19345ad40318c9a00c401380d11442145c28e80471452016c0a88d8b14a20524273844b091e29120a4ca210b7234746c58a5109262902023c0310b720344510804706520522023c0310b7203445108179008e0526374822105122902023c1a1145a052c51c81b7071206cc1c8839706a618fc52a831f05ee011c0a4803d147a061625f89ae808f00c4013850f0a3a13342008449089a011c34f4179947206340a583890722143c1cb851d144a06a40bc83530c7e2954268832109860be444241798296145c28e86e9148213a426f888a80630e4428783970a3a28c40188a2902f228940c281db14720d041a781a904560cb4024817f1c26133c260888883b728a451281851462145c1c883970a3a1914275835914b20ccc27081a5111505e60188a291462145c1c883970a3a06841a0864509d60d6452c833309c2272a018ca31006205e41a081a1807601220bcc1b7036a19146cf81a114b228b42d8817906520a6c51e831703b600cc003817709b2192c3178a54853706dc0d9803d06d2050a0bcc5170a3a06d4692817900ba139a018c3890a1e0e5c28e8a25006205fc1a08a2d0c960c9452a84d109860bec4d7417f807e0122018ca25147a076c018864b06820124003863f147228c40db8391072e06d41a88a5902fe0cbc2d884d90d8900c60ed8a2500620f9c51881f10b1a29542c484ef0d861b2438a82690c8a29642d886070d1a19a417d85d3051628b2134c389072e0d0419082831949076e212842700c229020c1c18300590626303835683070f8c0c481db03060aaa0edca3903b629220c4c26903f6165c0248283007600dc011803f040e0bb414d818907f6384c51c8a25143a29240cb86c109821a1a1fdc3fb008a10145b18a7916fa2afc21e819f01aa019433f86cd0de2118c2f74405808a11141278ab514d22d5c0ca86c101aa369a14dc269000e1bcc068829a84d309a45248a31047228e214dc29b081e10145af824f1749103e5b5824f176d101624783fb953e093c54a43dd850617ba1a0c341145a28c41158a38819306cc0dc80c887af2ca41168b0285372914510848f14a109be14d826f14910d5e20f868c85130acc144428b850617aa134c26905150d061a08243046e2b921a0cb0f045a2bb2155cb63048e2bb20c1c24f03050a6e14d8b1f045a2bf214dc23b048e2b92145cb6304762c3a144c49314a109be518822f145909a61278237163d076e122824f1459060e524824315f903ae2498a9481930a1c05040838b2e0a2c10440818eee076c3c040618b1a0a22024c2830e6900b65268081172a012c0168b8100922c040198061084a11540418add03160324032822d047e2c945a38c4901b62a8a064c061010200b422a8b951702109433d86791a2e353c6c98c390191020e0308081005a11540248b01045a090c5928c5f16cd02060418049805a2e04030842500922ea40758007004600dc01d8081149a2b0c0c18b9508962ecc0ca86c104d21b3433f823b00ca2c94022834105622a8a134c0eb149a001c01b8a7d01a6035414d418381d62934025803b158600dc53e802300c210940ca858701d6018420a802d08aa2e0401d8ac3098229340ca804b0046109433d8d1707ba09a45e340eb83060c6c030842501d62ecc0248ba908962e54526804b03062b0c0ca802d17021304134c63f00d6061a0c1c049175201840758bb3149a112c5ca802d170216442128389072e2f1c6c986c31a9e30e45e5818304161914190418380c201245d4844b172a2934212802d17022f1c6c986c31a9e30e45e586c91a5e12fc28e850f099a367c2c08b67030208dc2808b2509be060a075c0eb1499060e0a88adc81d717240758b9507e2031c13440eb805a1724030841508a9028e2cc86e6805b01840248ba9089a2ecc526802d14fa028c07d824d168d00b60248ba900c2111c5ca8a4d009611345d985a5084a06dc28b850f0a3a06e40758b01155200fc2cd8183158609a4127805700b62d9c5518add09d21b9c26f802d178e134426187ca830703ac580859b007e01245d48061149a11345d9824f04160c4c5b340eb80922ea40308a4d089a103a030c26f01d60184551805903050186075826f00c22b7402e818280c329341ab814b04de02b403082ab17021034134435781d609bc02f818383062e52155c1b503fe10f4526429b9a122a8a137c26f176606d4526844503fd028e01c8479014509be0248ba91a6a2e540da81ff030710c452640e5857e0b4a064cbc70c7e2f2a063c1b7037207d402f80208093012455180c70555020e0418b00818f03945808a4d010708b41238243164a2ecc1578b6680930394580804914fa06e40da80c9168e03d40418059018e0ac41eb8b24810703245a3804914fa03d40da8083056a0332041c0831729032606480e5949a0394592804914fa126c0c1828104662d1a072c0e500ae017c1558aa2830700dc29081b30a1e06e40548d8908fd03960248a7d006e07cc0db81b900420fc45ca80e5091a2a8a072c04914fa06e401b81b703e6) (q (ReplayFast.packedGroup 6 0x1c922c9c5930bd518ce0fb81f505750c7618e8633041119966be82788c47165c2f5461f8c5a199210ec2e10c46187c10e425f8cae097a340c16d02d2008233dc67900b60ae219dc655067519e615e82b90b7e19ca335c007019505c61e981708cbf18cc628831c8c6f379c6be82168c670c742cc83208c6301740bd42fb85c20bea13bc54b04ed085e03d85e304e9085610b82151bc5184612a82708c0b0f3c66f45ed8a6e11fa2f2c3cf19e9174e1228c968447088c1a945b197fe2fbc1228c048b5f146c28684ce8b17162c6388dd5181d162e2c5823b048e318a2d4c7070e01162e5f8822f17f916062df85fa8ad3144c0458072896b0924126823319350b9625a86310c3e0b92214c429184101560ea805519bd15561db813b0136070a291c7290a431cdc075451d9aea074228bc50f1476092c525450f946e2cd41278b4489e32cd45868237146d088e2e18057044513be18583a089c70f1c2fb854b08e6338c332447d84220d845ff40678d66019a239c5f708e505c631c817106a511ce05882a888a7189409c83228897152c6d7412180aa069208fc165083613b2000c1210002047a224c5090a32121a21cc5071bb9096e32b825b0741080e1db82030c460c7a216c15d112510ae0ab84b287f703141fd43259bce1afc192442183f60c7220fccdf00d20cca20bcd130bc9103e094813b00410c9629985e30649101633982be87f7030c01042e585ca18421abc35719110f7618f832100760822155c53708020aac266439185760e4415e435999ae0d640e443d7806e36da1cbc0371af10e4602b867286b300d405243438392335c01a8d72867b00b42bc801b01950cee17283a08667075466f805501950cc600c817a860f0c1c1d041078a72041a192c07b093e11ca18bc25b05090bee1e983a0855f00dc369413f877204fa155c51908fd0a6e09c84d28517100c2ce421d8af20a2410e8350851318cc31b8578809f11140274029887a00a2038c1b300e10a1e2d08d14808f077c0234269893a37f2103c54b1a9507be086834281e3153407840eb878603aa0edc0570b5d07062cc8522831314bc6f04183887a364a0bcc3bb199d04fe29c813e82ef06cc32f4175876a071a0a9c03f1b11052602f8420823300fc63b4113879e36fa083ccd7039201a469040f187921982075c54719c1039631284d081bb02544f140d18c4a375a064c15f07a60d3a063ccdf03fd02a615d82bd00d23702041c53b0391019e19e837b0675013e2bf81551b2500ce019858b1b6501262de85f8808f07640f0880e808702642f4402d802e3582014c1951121008e223801588ee2bea002c02d0046005401480f1008600c4002805f002a00a40218031000a03c402b8049049a2a7c5c88493008e2eda024c015005203c40218031000a015c59d8a9109262d2c023c5bf18a9010e0218b43048e2ba2021c24d12a100a600a804f146a2924018868a802b00542da8c55005200c4027804700862d2c1248b6a808700a4018804f008e0014021805f00ce015c249804880cf254c59d4049952a092454840478c8a005602380290062013c002805b00ba01540218015023201242498b3b04662c5a024ca9104662a32023c047005200c402785b90c9a010a023c64d0b1a00a40188005000e082c00b804f03e60e6c1c883970a3a0d4c021805704420af42eb85790c3e1842021c04301ba2c2a021c233046e2cca018c037010500a60148605146900a60148ae90c9a24e2014c243047e193459940279c122c2c7068ae8804700b40c18027006200a401185f5004e163414180430ad217aa021c2830092001c0bf803707360e4438885ef1a9a129445d80e48053009c32283410c7e012401d82688047009c0118029006319341a040298bae16341454023804e00c42c68b2907ae2f4c116823700920a0c0bf8b6b0226008c1038b850a460bb421e8bcf0312054a013c0310a42143c013802900ce010c02383f10892112c06382af16d6090c581803709020f72021c067005200c431586450c7e010c0248283000e208a023c02900ce2e6401380a90a42034428785170a3a2a9c2128031008e1f0c58180c90486062c0838b6a80cf16e437982b3002e016c0338220819301145408bd301aa35646c640478b1a16e4013842501a2148428b850f0a3a0124141803b02fe001c1038d8b0ce60da45538b9917a62b145c28b6b008a067c0f74029805216342dc8027084a034401881b70a2e0e441cb851d036a011c0248283007600dc0bf80070046081c33983dd06d2118c6a68823089618fc273835302ee06042f680c9152a2ab454d8a97151216a426e86c48193011406a849300ca2ae45ba867b09821c72023c5b901a200c402386450192017c0e086e88193148428b850f0a3a03aa023c02701a2148428b850f0a3a011c54581491516112c247804c808f145c2dc802701a200c428e81b50486011c1f8805f0dd2112c68e80c709d6059c0ba8a95091e2d7a023c0310486034402340a9836606e414380c901f6114401c847d015103260d982870192029c01c847b08a100a62dc80d100620ca437486730442001c15980490052010c0bc8aad09262e820bcc0310b720ca411082b30ce6001c02480290086145c28e86e901a21484287864501d703ac1218a8b0293124c39140eb952a124c5ad40439606) (ReplayFast.packedGroup 6 0x1c846338a5314660aec498464b949e28fc2c2864b1116190452d488b94ae28fc2c884150046195c32a85150a1a146c0f9862b099a139c25f84dd13b61f3c336c5cd0af1192e51f80230636289c325863f1476296c26e8c6081cb195c2f440238cda291451285b50b721a7c2128411004614541c983990a3603946cf813906a2139c52a888b0862296a445c431147628cc26e819d065e222a52aca43163208dc5ae4a45804628b2382c51f0a1a188c382848688ff147c2868481006211fa072c50d0a360392336c66d0046292c2188b928cdb008c222842f1485080633680470402200a2adc6eb15f5008e2ad80228e2b29440f9859b11ca1c26590823316891bae28f850d02fe26bc242455b888a294452a8b7f03e6166c4728b21084a104457d869f0dd6156c5de46eb862a028a2adc51b0c26320418980a3846e2d92011ca5514a210945258a3f0d3e1044011857d0c4a295a011ca5114962914011855b14aa28fc0f9859b11ca28cc212841109721a7c1768a511496297c38487150472186c51d831514ad008e0f98a55147e166c4728a3303e228942de8a530a2a0fc428686570a3e0e7c3068a5b0b3e109401f8a5114961104523802314be293c38385d50dd6181c52b80a3047228ea52fca250b7a294c57d846302a609940118da3149d29765198a59846a28da52ac43b14a210f45254a5183e616442db4a4d8b8a017c22cc4591a5929260158d4291cb195c32a83f111c9277e26685dd897e277a001c5dd00061bda522c441148d29062bf843f1b2d180e32b86028b6f195c32a83f10b6d28f601b828101ea35ca51cc239164d24c614e8980804b00942bd8930946b11ac6a846238cae188a518c6570091188e1418622945b28b451f843116ed28b6213843d1485014e5ae8053162128a658e8053171d180e2de8602944b195c32a81f307de166c2bc4a218b0612fc23283f8943b213c2f1883e94030ed40e1430b861630c2372c3131b0118760ea81fe8a030c5430e44df8cde137c2ac85010c361c4c3724001837a00024d7c28102a5161e0128586935b062c26f85008e0b0a041eb442388d600bc3828422934731fc25f8c74931314dc24347238e4626d24adc22b18051f0e1da87c28a33146428584cc92b3257c2f189ec92a7078c0f488b692a3226443c807f10b9206640c89b4929325245fc8c170456301a4a4c949048608dc635494998f608b464e49398492090c63945ed8a6e133428c85ed01f6121a490c537099923fe04c82d1052100260048007103523b616b86e688970f240e7442b824e10aa1cdc3c708950e261cd80050bb60e241494633877e36c2054c63301511dbe1e18d0c8eb30eec6e747578eae1dbc0f387588eaf07740f0875691d7059c6d2445386ea114a44ec125113900460088007014123962e2857891c3263c27989929177249427989208bb30544273426184c21762449c1f31175145e2c58307168a28dc287c23b16190c7628b850e85c70ec46b1412d80160b8c096831c85f706d417d45178a2e09241268b64896b12d444948bb83ee0a3a45ac5970be1228e2ed8004913b12dc45a480787861fe66ed833e8fef1fdc44e84f914011fde27e84f3114503ce29585270a4a2392023c66d008e19b43fc81e7100d011e02381dd0fed039e0738c3f01d203cc5ed44b5896a22ec11a824b17fd22ee25a8c0504623052049c093004122d61718db8861f14a4295852711d50c1e18783068b6322d447088bb045e091c2d848e1916a093c11c85b091772fcc11d8c64916b22d445d822b048616c245dcc9b045a305245acc7918d208dc5fb48939126325464b824f17f9224e4498c0f0472302a449c23b046e32a2041c0970105224629485270a4a27ba442c509021d0cc6008833090cf14e40bc481d85862072411c2930076372a40ec2550545206e68f81ac90330d8c45248159202076443b480f99f21972404c2d70cb11f2e0b1821b06a91f166c0820503851f0e29c81c88f7704c41ba81ac8f7314e426740e7987e2f7c0738c0c81df1ee407480ef17b91ee662080e1182519ae004866a8d97028c2cc86ca8c3f1154256460f8c1e0baa24bc54b0162125a19bc3c30c5a187c43383368a630e9c2988cd88e3314ec09787188f27338c15247818c4a370a3bbcd7d04e9053e0a7837c857f0afc175474d8786187a39ac8150d6e360408c820509a91c8e0fe89688e3f12ac026471d81920ac46e44719813a0712306c5c10c19196612a83a50ccd125e2fb849684e71cac32c86a70cce0bcc1394717942a1a1e34389688b3b18842ce47118b2e17a2065c0190026032a020c40b00811c361af833885ff0b5c17f43018786374419f411b8c2a14bc08d83008e170d7c17e461f8a8e187a380ccfb03111b161bf82d50d891bc61e78dd2892f116c24f84968ddf285c2fb89968bf7157c2fd46e7829a0df2369c2e706a50afe67f82be8b6f16dc2bc46cf870a0d4a362c351041e0a8a1bec3c30c5a22d407542239b92057c11180c88553164410542a585520df415246398c72059c26b811509d91676204859c8d5b12c40be469f807e368230ec0371b7518661fa83ef0999155e30e85570c311a36190803b063d1a2e008800701491a2600d800f0141135629b84870a32135232fc3b90262197c4f1447188e21afc6f346878bc627da341c25d011a))) (q (ReplayFast.packedGroup 6 0x290c0718b930c4603961268b3c81c7188c59e803114e6165c32b865503e6039452180e304662c642dc8c670af212943aa404983e629440248bb50b2e188c4728b45164208cc52540498cae01240e0862317062f142d08623149e00ac01186570caa07cc19e823b164e171437484cb0d960ca41a48adf1792061c270862e838307cc0e088e50b2e076a0e0c18d161a08ec254418d846a137a0c5c65708fe06340c541a984962d020c6c025171e29445d3844f004a2e3c5288ba703522ebc5bd857f0046063458e86e9190a0ca41a48ad71762181c2d185cb0dfa0ff46bf418d804a2e3c0c68b7b14a22e9c2bf802303821bfc68b802f14ee0a0411a8b408383169c2e541a9804a2e3c5288ba70caa07cc2cc831b11ca0aa458e823916c106360128b8f14a22e9c23f8023031a29dc0e08bab0352113a0e0c657116906a65bd857f005e345c37f86431762168c2e5418d804a2e3c5288ba716f6008c01b8d8104120bb42cc8baf031a0c4c0148abc831b00945c78a51089e2e9a014c57f19120d5c68b855919e50096011802508fe063401481a9174e16942bf81c1175e0f5c20b846714ee3604227831307fe2af2233c02508fe063401481a9174e0f5c5d585a5004615fc0aa802e87af0a0c1eb441784ca0634012802903522e9c2bf80231756119c5d685d5082e00a401281a909822e9a233c029004a06a45d3846714ee130614083d787ae2d02233c029004a06a45d38657073a0e2c03a8467052507062bf80230cae16641eb8b4105060abc5d58a7708d600bc3638707038209946d18bad08cf0acc58e823b148d07060e0844f96c2093c52343d7849a291a0d4c02508fe164407285910052063401284150046195c32a81f3175606a42bc85b50b722ec458e8a29089e29dc1eb8281168208cc523444f8b0a00bc3618d4f1b1906a60148025175606a45d685d5031a16142c88023001e36dc132844f055e105e53b846b082e00ba227c029004a113c3268b60889f2d041248a468353195c38d40298cae113c38d818d035211942338029176a00c453d4029889e13040c681a908ca119c012847f050629fc51e80288353009423f8415004606a2260c4c1091a2a4c1268a2289831bb42608b0d09bf093451944c184762962234caa1152608d4547444f891600940c6847f0046195c32a81f302a22f14232844f177216443e3866d13b1113e0c6848b004a11fc0a88bc508ca105401185c90353113c4ec418d804a11fc32b84df16fe1644260802516f606340d484df16fe16440128b7b08fe195c32a81f30b6615e42c48a6f08d21f1a2c4c4df16fe16443768b15055e2ce41198a3e835300940d48b7a8507195c2cb82830be1137e0128b7b091612345c38a990dda2c5411d8a3e898317a45c141a9891a2a620c6c48b170d062e3888baa805f00bc51a41518cae1c42028c48b178900a62468aa4804b062c20a80230caa11540128b7f1496012c0288599063616bc5608629005206542608315035201ac5b28bc1046e05445904051831600945bf8a4b00462ef425f81830d861b246a78d2f187226b45e08adb02a22c8411b864316c900962d28023004a28fc11d824d162a2ce426f8623170e2e0c14386fd1a9e30e40288b8b02a22b4a012c18d0b4a062c20a84550caa18fc01284938b320c6c154c3150b5e18a2012c18b082a11542d2818d0c7e15fc01180250b2e188c1a282a914ae162451342a9849a013c5a840258316105422a85a5031a18fc1f48023004a0aa452b824d16a10aa625f804f0c86000c52d41db949e09345a440258b4a00945e4804f149d009628d850d099a062c20a8455004a076c1548a5683b7008c2ee40258a361434266818b082a115401184df004a177452b4025804619145e882870dfe345c01284931506076c55546458b4a013a31fc31d1476188c19e863f009e2dc231fc0230a3e14342cc831b055e16bc55b84870c7e29aa0c6c5a50316105422a80230a3e14341ad824f0472092c18e8a3f146612a4311818d0b320c6c15785af144e121c50f863f898211ac4eb418d947e0d6c52b84bf031a28ac0a8864e831b063433746178b8616ae11b8b208b13055464445818046172a001c57f0c0e172c37f8d170e2629046d983f90c2e000c52740a381462c8226fc65705670acc2c044a9949e188c51b434580760d1219ecb69049e293a154c23b165d062e254818b0b22195c32a81f30b9a15e428a84150a3618ac3c7418b8b5612a419e85910046195c32a81f30b9a15e4016800f0552062c59c8b8b0c8a09245ac418b85da192c31f864503160544278824904662c420c5c18b04922d44565819f0b1212fc26f418b96e22b3c2c484bf0316137a325cb550c9619cc1b4824916e5192e5aa8233166116ae38286230952164432b865503e617342bc800f04120a0420a85150a361f1c32084e70fba13745c5818708d62a1a254c5ab095216443908023073a0e4c63382bb130220ec163864d09e112a638284a88b571644390833d0b5603e46a085b90c9624c65a682331655192e2d580230c96222e2fb89e68c9707fc06089808b5714541c98023018d0cf62c8864b01ca188c0188657147e287c44584a50e3600bc2c880230cae0e7432a839303e6294c2d584931446173419e8391065219043238a5b14ae1374317488b946e1644011839d0726) (q (ReplayFast.packedGroup 6 0x28cc52d8a43065e13744de40458b7216d4027823700962cc40cf806a807f2d9452586171a7900be0bf8b40805b181c6c68d670c3500ae0228003005a0124015802f14a21c540bf8bb4805f000c5128b97172605fc2dc8b3d04662c62015c049000600b4022802b172e05fc072402b805e126c001802b0dd600fc623402b83e6000c2cd88e50b9200ac024c003005a01142cd81f3149e290c0bf8050805f00b4001859b03e600bc0248a4300a3294406a4049805e00b400180490e2a2cf41248b5c80930aa4017c02d008a000c2cd81f302fe2e5c5b48a5111ca28e45da402d808a126c0018a25082a00b42ad817f00a216cc22b402d882a126c0018a250d3e166c286851b005e16e422b8411063a0c54016402f80062894024802f168a16cc012402f800628940248065014616cc01740a38466028a032ca4b0b660192015c02b0d3d028e2458b2a80931724001869f00562972022c0030b3607cc0248045014603540548a4281ab28dc52588e501a902a602280490146292c51b80a901ab08d451940a98092000c2cd83ef0cae19546ae80648147000c02480a3144901160248003144a0114051ca510b66290c032c48b14a5011602280030936017e22b855a80b334f434f40458006126c3758c470d3e166c1f786570a3e0e7c28a850d03e6183402240498bb6126c0018a250092017c38a806508ae0162032c5b30b7224c4032823309162cf2032c48b1631017e001849b0dd6311c01f855b009228942cd81f30b9a115c47280a28093176c24d85c900920166001859b0a3e143428d8afb0822156c242831d0a020d1464040498b92126c001869f0b3607cc22b88e5009226bc01540498a2a000c1f781f30b36143432b851f073e126c2e484570c1a176c34f8485188e011669e803f8006166c01f850d0a360a5a016c34509a100ae1ce839f07260c741268516804b122c5a64003805a126c0128a51149a000c0128a5100561c2411d824d161900be1198b20805701140128a51000600b401181f3005e2dfc590802b0b0a11940f88d510d8608dc5b283ff177a017c5dc80590b5a012202fc3f10cae19542de8cfd0af10166550848f177101265bf858507ce126c02c80491772175433486071782170422c4049856a180a017c003005e08ec58a402f805a0114001849b08fe119411d824f16220ffc017404580920096001802d093611fc01280451726017c5cb828301c9017e0128b77008a2e4c01680030046195c5248d17049a08ec37f8b3d16320acc1438b9a808b000c0128b77005600b424d847f004607cc2c8805f172e16142328d510d8e1c1c0228265015101160128b77005a017c5cb8465000600ac01185851aa21b0c2c883e70cae19540f98ca51b6e003c2bc85b900ca2c645cf8237062a2d72001c025008a000a054c6570caa368c5cd85b30f8e15e2001c025148600b424d847f00060544527405f805a126c23f8150805f00bc597400380060fc401680230cae19540f98a4b14a628fc2de85790b32295c02f8d150dfe345c510405f9496169c2d18a3314b6017c37986a10639000e0168023149628fc2d08003146e02a450f80d50e1d02a6016849b08fe28f42478a22800700b451f846507ce292c2d0857b0bea176c1f8849b08fe008c1ce83930732146c16081db0846261450f89fb020a0aec01b831d00b2321435080a907fe043c52d8a570626000c30a89aa820b0b042fa839d07260af408a8985053e11a206acd1701a9038e14385a91b45035637f8d14805f143428d84cd097e27b2016c025005e00b4525804594a2290a016c02f031600940228b930c9a00b2032c59f0b6616d42dc8b9b17462c642ea860703e219a2016c02500ca17340128b5d01c607cc32a86570b2215e40078db7003e006c016802516ee092411b8b3d16321c1462482af122a2a7453982cd08d603543a440659a82013e5ae85b9046e2c62022c02f14a22dfc027810516ca08dc5908a51022a0ac4550804503e623942cc8bbd16ca00ac011819f03061b3433f80db00c904161f1804f805e29445a2831d04660414590402f804a00bc0278b7714622e1a027c02f009e05545188a5282ab0094521404f8b920094011804f02aa0ffc5cf850d0a3611544ef4155804a0f5a027c02f02aa0ffc5188bd103822cac2d3804e83831ba41a48bd50b46013a0aac02f1462093c5b6402f831617240e08155063a062c0e081550b42038c01783571a2e0fe41278b5916e21b0418d8ab687f3062c07181c102aa168401783571a2e093c0c18b5886af16842bd802319e500be071857b004633cc51f80e30af6008c286851b1a2e1c4c0178a1f05020abc6c0859905da295c25f8557099a0d5a0aac1550b42038c2bd802307f21bfc68b83fd07fe04142278a3f14ae00bc6448a1f082e289a227c3ff1a2e038c2bd802304762c54597802f19122994558841785021b921ffc65509250ff651b81050a1d0fe6071857b0b0105562d080e30af600940118b77167a290c1eb8155004600bc53982810a0236045cf831319122aea1ebc24f16b90d5e1fc85e312bd07060e0824d147d041628a851b020907060c581c101c615ec2ed802308460d5c1268a1f0a02295c1f385a1004612fc0018a5b046a36ac519435785820aa62e4831c83b70a6414e811514650706012824d1485038e0128049172e) (ReplayFast.packedGroup 6 0x8e1ea8cd28037153c025400f801e008c3f4801b0315008e032800f809e008c00782d107661fa40cb8757079e0f941f883ef01c6193422a41978046003c16885730aca02546f58a010bd236641a282908037003c00d802280cb008c1d9800f003f0b44378401b85a215cc2b280951bd617a41bb8d98802f141c199400f8eaa003c15487e8801f003c3f481e90ef9003e007832b0fd1003e0118197001e082400b801b079e075c01187e9022601941e78197001e082400b8ceb1a1e14740a5815f0fba1fd43d383c70f6e1ebc108862d05ae1fe2007c023032e15b400783cd0596095c11a8390801f007c00b800f00362452104c3cd05963402024c0950519008e024877d00461fa40f387688093008c0248deb05661fa2035c06b18e631ec1248bf880d701ac60b823f195501ae49c823d182101260358297046212ac2b985650bd601240118297003e005c007801b059e03ec1048915140225241b9814684630a5c25383b51b7a01ac1f883ef08aa15cc2b285eb0ada005c0078db70ce619344a440498a7201241f783f50626133432382c8809337ac29c8049052e0fc41f7861e8353191c26641518df2054411e82410452326a0a8c24b0456174a011c31d004602961b5802f82be06aa011c023052e15cc2b2802f02a21a242f581a9095500be3f4831d02260ddc011874b03d200bc0078565041215dc1f787b30f9e1dd405286290f5208c41ae89a2853f0ac414f431d8fd20c74195c1e30f0d0c760118754814b003c00d80a4862b0dc468140658a8614fc3f0402380460f8c00b801f001e006c1678915052e159410485730ada17ac2d889490ba212940354023801e159410482970fd215cc00b83ef0bd60194252806b0f8e1e7c3f78de70e621b6c164826900fe0ddc3be894900460652189c4a7052d0ace3aa82a983d61da214fc6cf1b090a6e1da8d84852f01941f883ef08a10a1e0008af3097e2c1a0cfc39d033d0a0e67c8de684cb08fc1148241180908ce6328c6d04662fca125cc95045e32a211ac36b18dd08c63d481fd0f2d012e060804a83b71c0429841c1901e37d2035c06b0fdd06a61f983ef1311067e000828e832f15cc2b685f880b30b2c02c4195876a0f920c5c78703ba1df20c1c4331839029624480a513c505fe1e9815f04490556312829a82a304cc1f783f50f7104161d88104822b14ec195410f86ee06b2082c2e106ca0c82072c2e106ca0f2c1a740e38ebe1dcc0f387bc81ab035c06d8be281532f940708c328147332c663848d189d01ae3e385e30f3d019602787be80bf0f3c6994059879a355a029c3d51b7d01462838cd6809f0144213843107de10bc0278c1e80a30fbc1f884250ada15940288c1b08761744611405187de0fc4212856d0aca111421e85d11979013e212856d0aca1742025c3d519bd01263238618808b10fc214403f859e32e2017c4f30fa900b60f0802b83ba2172011cce707a234fa00ac3b5020d000e2eb85fb0bd10006001802b002a00fc5b080010972311c3758b410046092c5d34023802a00ac00180010972311c3758b41007e2d8451285b904622c72000c015005600fc5b08003144a008c0008ba714a216d42dc8b8f176228a4035819f148d000600a802b007e2d840018a25004600b418d8abd032e00045d685bd0b7e16ec5c78a2900d62ec2000c02b002a00fc5b081a90056005401f8b61005a0c6c55e819700061a7c1768023135e05fc53b8bab050e1bfc3428000805b0054015803f16c2000c512869f05da008c5d7857d005a2eb40228287049600bc5d54045805600540018a250d3e0bb45d7857d0b921bfc389861b0c0e2ec42e085c3163a08d402f8b40807f00ac00a80030d3e166c286851b062a0d145d784d1157a130c1ba8193113500b62de85bf0b762e3c514802d1761005601f80030d3e005423b8625188d00fe022803f00061a7c00a831502a609942cd83ef0046195c32a8625188e118c19e824f047215ec5198d5d01c6294a022c03f00061a7c00a8315144a166c0f980450096294447280488097290c0278b92808b00fc00180150636289401180450822311c22684791582292c53d81970096014459085c3178230e436b867f0b0d014611b8a4a808b000c34f8625002900fe001869f002a0c5418d8a2500462adc51d803f032a2d9452885b50b7211340278b7300a6104425c806a807f000c34f8015062a00fc5ae84470c4a104201fc0150636000c34f8315156e28ec0ca859b07de008c32b8655009600fc5b98c3900d61b5425c8703188e08ec23b8b11067a35741438b6c807f0054001869f062a0114512401580061a7c1b98003144a0054208844d007e2d9452580510b5500fe001801508221134512803f147608e451980518b86193a01fc003144a0054208844d049e011432740158006289434f82ed004612e400a844d088e00fc51d8b6516e22d742be804b005a01145b9403f800600542268a25007e170c02c824f00a101660018a250b8601262d58a4a807f000c00a844d00b10056001869f144a005401f80491a7a093c0018a250b86014611c8a32809300fc51d8d3d008b170c11d8b10802b000c00a84b9144a167c0118a510b6616d42dc804514762d745b48b6d16e62c441f485d5187207c43688b710b06181c37b404587320e4c2da85b906a2011428a851b09ce))))) (q (q (q (ReplayFast.packedGroup 6 0x58e0068162843b003415e4201801a0caa0ebc00d03ad024e0068092801f00340074015801a0052004c00d001107de006828683eb003413541f3801a09320cfc00d0491065e006821c832700341204107801a041a0b7c00d047d0356006816e8103003411e4057801a08c2021c00d032d00860068056803b0084006c1f3003a07cc0fa800d033e064a006c1f30706010c00683cf01aa07dc100404383e615d42b38081048e010c0064247870607cc1c581928103091c1ec81f307661bc404043d983e6003200ec01d03e60f640c943f3838607141c183ef8a0e07521a0c3c719d109be2528102848f07cc06a800c810302043a7874703ba1d1210acce5042a32841168c2c842b091c1178c0681070ee404141f383e60fbc16787a30aea15bc2fe81f507c60f841ed8cf10fe217dc10a41f383ea07cc1a0864d04dd0fc61d68de70bc636d21f7c7510fca07a40f581e30ef21d943c1811302ea1f6427987d0842b08545b6822b16550f7e37485d880a301440ea43d78bc611c214bc1d303a2141c14b400b8016001c0bd439f822206fa10ec36904390e7606e8758808b10dc022439986be23b20cfc19f09e1059e1b7816687231534225437b8626236a18bc5e7062d08560008b0483e307c410a430786f61b1210ec3d104390a762a3876e84ef0f1c2394233878e09da114c001060d07e61ba878082ab114c0a9815480930eec02441f78aea159c021c1f703e6010a0a7c2d7029d064e1c8800c810302040f481e30ed905461b7863882370b5c08d40278a86198a006c00d0706009c0fc81f306e60c7c0fa864702a106362fb80b719b5009e3f5800d079e1e0c3cd87ab004e1fc20a1c2551aa5009e00683cb0f6a06c400683cd0f460b5c32883bd0cb21cec1cd400d804e003400ec64d0039009e006838b07c900760fa81f3003a0a745a2401d83ea07cc0c6822915fd00360fa81f703f207cc0068027074100361ef83b5076207d40fc81f302a219041a8800d0356052c00e878b0ee21e343cc87a103ba0d7416b877f06fa044c3ca401d83ea07cc3d587b503fa0d74119400d801a00740a181930ec90e460fb81f90766224c45183a08327064c0cd819d17d1010e4498043051903562ba85670d260eec2f4889281530354054416782ce135a174c2d70e190af61e88257057a06cc1dd83a105ce0ba406c808b013600821b2c4a110750d5e50e8826869f128c4024349999a22621a3c6510a5e1ae219ec4f313910c761ea80c103a10c4e189831d10720ed41bb8df312fa274c4ea817513920cf44f1834513410cf6189831d10720ed41bb8df312fa274c4ea8deb138e02544a3804f1bcd0c7618e89ce8627223c189833d12210d160278188867b07844e7431d8626078c4884313939e0c4c44783cf076a1ed418e89c90656153c27c89ca8657337c02a8106863b0c4c27e888e86270ed40e38113139213cc4e540d984ae0ae467780d905190c461ba81a6859313442ca84cc856701a401a800e8553337c14bc38303910a3e1d88df285131824264862882c705640b18092801f003c62e4015801e0052004c00f00110a1e007881a84d7003c207424d801e1a02124c00f08590876007821c8483003c1fd4107801e041a11fc00f051105be007816e847b003c68f4231801e3482112c00f0cf9065e0078dde830b003c6b240c7801e357202bc00f0af100860078020804b009402b8001030a031c5774185800209141278a2e809f013c39440c7848e28ea012c19700ae00041c5850d0732146c0128a3b145e191c18f8a5705ee031c2dc85d10b1e13340c28a3e818f00045178a3b045628ca012c197004a015c000822515de031c21e843115e6103457b40c7800214541c980c7189208dc5734225844a163c2e885b9048608b458842258a2a0e4c121822d052e2c4462480c6804b065c02b824d0c8e143428d80250b1e13340cf8b51048228dc59c84bf087a26920cfc001044a28ec11e8a2e804b00942b785d0804b003c32a86570e4216dc2bc85b9004a067c3c884f1033e0e741c985b9057609ac112c001047e09245774025873a0e4c39082bb049a191c0008657071628b411285e90bd60a3423d802504622db411e8b04844b0e741c982bb00020e2c14789a704820aa41438224852f2d6421e8a3a849b00041c583990c8e0c7a120c001166a2bac17b8b50804b009459e419780ae000457f8a4b04862d9202bc64d00ae292c0cb83e31689065e000823f15fd05260cb88151181015e02b800104820934517405780ae28dc123829680af0a5c117864300ae145428d842f088a28cc0a48a4280af015c1598a32852f000457582c900ae0a5a164c001088a28ba14bc29715cd015e28a8393018e187402b82b1068d0a5e517820f052d0ace000823b048e2b9a14ecaeb045e2c3214bc00104762b9a0a4cc85029108a61208229164105262758148833f00041ce838b051a0c440cf426b800228cc5178a53149e0a741358934850f0a5c28d850d099a00045738287053a25fa154c51b0a1a13344a58287052f08a411f8a32849726442fb8a108463222c4c04025804a2d02112c001160a09ac5e2420983fa09d2049c00f0112024a0ebc00f011e1bea06cc00f0b2e03620cbc197115a079c430419783ba078442a418b87a6057c1b3822481c7095c011406581823722027c7370735) (q (ReplayFast.packedGroup 6 0x16410d821c845308a414642438a0e361a113c22709d108ce44381e1121908b61198c13045a3262119c24312b502c60588232888b073432e843f8752234a208c5070a26121a148c55f1af506de0db8d30818f33241484013879a0ecc23a8059002633fc67e825f018d004e1e682570cf211d4009841082e7086c0b984d684b3096421f443b888a10ec60e446b913a0dd414440ab8d1a02aa201c62708d500862018020882b105424c417d82c2153c0be447f8102134223dc86909fa247a23bc49d107d0bae2af85630ac20bac6a3436985d615ac339416791d634a40b3417186d205c2239c49d107911c631e86430641060e00084ee808b330c0228183197511a6045846888df17342e7802088db1a7c6dd84cc88d71024490446981360352232c50b00e5056e0b2815a8853022c214423f83ba20420a3c46503ba051c11f8810866b084419a446588ca051e0a3823f12a50346258853701a1119e1088276847f051c11f8459028e35b411fc427047d11960a3881e823f007408f86430511056e0ad801c862335b422c423f828e0c4411f8459903e0784402444f902e07843fd423f883608fc227432b878a02dc195444f82ea0c444218311105a0c44227445782b6048c0d3444f909e20cc1a28850889706141d0431183c61a4c0a3891b028e078c4838407125908fe098889d13c6022c00e81650621051e0da854f1bf6051c1dd869308960f5412b8cdf03aa030c06a809b0aaa070c11f803b0a1a0a541d085711861112e0a3844b089d114e14682910b1a3302227c85100be02b4349882d107e11361e3832a889707ac22581131155112e0f5814702261a4c4408447880e226221fc08b00e6142c11f411b86be046a21bc211086717dc3c9839a828f044c0a38811085f079c402414783d207ac42e40078026001c0a3410b914213f44ff40198032042c5e6426b84d60ae2214c09b0039104667f82ea80a30f5412b83bb083601441fc8193033e15a466f405182ae048c028406780ce1cf21f9ca0f141a21240f488f31092078c49183f3082209fc4248427085110b61fc851102461ce2214c963064a27ca213c37718dd10465068411109207a447944119092078c2088426813b0274688442792460fcc211c3b505a61bc2208c693109227cc508840713211036206841084ff14ec688871919aa0234091819f07f109f613e827f0741106e097809b140107c61cd88f680db01b40f8441180da1572206c06d0ce10ba61df82e887e70fcc5064407892e1b7c1cd43ff9a2205dc6b4808d03e60fe21f9c3f311410ff60f388f287e707ac42443ed85c21c721f5c14b19190f9e1708222843f37dc10f805b19190e4e341801c86f31afc134433f815a0de2195c5f7093a3652135c10d00b605ea126c2cb06e60b8a08ac5370126102c396406d80da1f9c0f487530fda0cac03687e703ce14ac0dd81af07da0fac328833f0ed6150c700826b0d761b8c3ad8733059e012c18e801b0dea1444283814b0ec6184c12681150eba32e4164433f86ee0cfc1c9401f8766007a1c9c06d0fce14ac0d787f304d61e9219fc3cf059e0c746f980c100ca05741c38678865701b43f381dd0f090af619c8239067d09261e7854f0822017a095c1f303a101b63f3806d0ef5045608a84fd025504563b084f90f990276046809d003901b603687ec80e310042528519090101b6038811500d904ae279876280db01b4095876680db1dac27f84f903c21e243e0806d0fbd04560388175022a154c2a885290ca20f9c1f683eb057a0cac28286d908de01d4124432b8aa60af40d881750fae1e2427981890fbe10343d8424993c609244f287d2857b14a415e83e707d61cc436d846f00ea27944f187d30a521eb4195811103860eec3ce432b87ce0fb430a81890dc2131a08ac1150f9214ec38c8d1119aa0234091837705130f0400e41158fbe13cc3eb407180e21f6c08a84f30511071e0e389e5070a0e0c047808507f90a260ba87d2822b13e43b34097822a025c29d871902460caa038c07102ea01c43e9811305110e2e0b281a48513150c294865107da0fac3dd82890a0a06c43c242898e5209260c487ac827b0fcc6e2812f024604ca038c76709fa01c43e9412b89fa1f4a038c1e107fe1e12036c54f027e12c429c81b300e2337466b84cf038a18841c1838b080e0a240ea806d01a901c62a784b1025604f41c9807101aa007420d82488727153c25885390366074c66f82a901aa0e4c35a441784aa0d0215ec5e305790fce0b08dbf1b8a0fcc1c68383017a335c44281d6882300340ea440f883e3442206c16102620c421ffc54f040104a625b816b0252321a1fec42b0266067c0e8429782660a5a1fdc9590cb90cae0e4838302660744154815d0656067a099c0bd01720072090c133038e1c644f28385011a10ac0cf801d070604840e843f987aa064c0e843f584f60f4c29c81d119be05a428981d7048e0f6213dc0bd04f50fa607a8dbc87b3015c641432b8a26091a100c3b5079e0802193c3cf07de335215ec3e707d614cc2368de68567020400e840b099d09ae32983ed07d609aa0bec17d09d218d4193428782c205f432181aa82e30b840b8426b8736152c693424d87da0fa431684e48493153c6e3424783ae346403942418246075a11fc3bb039108f61ae823185ae3792006c00d0565) (ReplayFast.packedGroup 6 0x4ca217c1e9085d10ae279889a822b02f405c842b0102045409944eb80ae221a26fc057110112ee4ce80eb12f911761bd80eb11e5110e02b88aa83e312a40f8428383e20a0c473444191e6103627988f087a713cc439437589e6225a12dc85f025204fc3fb420389fa04d40b0c161034905fe1db8375036a0f4c170817f0406096c0b743f1908e03ac41a433f8be600d407e42f1911a229c316889e85b718b440342138a6a19441d2807f0426379c3948733043219dc17842d9879e019416c86f0856714dc15942d9870e12ea139c16305ce024a109c5e300fe19946f34107876a1f12059c0b3136902d66c084de81670b3c22086ef07e237ac16882c10fc625a450a8723132e23e450b83a50ca209540d783c70a960e6c31983410e761cf439f833f016602d435382730cb21a8c3558363020e177c2f082db05b2084c03e840c88830b3c16882c112d2265c50b843d124d0c160c48615023a0c1221dc20518b109ce1d4865104e505660ac86d280e310046a2845d0906164c038433f92d2265c45289cf04aa0cfc50b425187be13aa109c2130546168412843f187e20b444b443f1936a0b3c16081fd142a27dc1f88255132d09161f18c7a845f305c0c78c56845708bc21d82450456328221dcc8f047231aa117ccb718f608bc64e443589fe10d411c824f180d10d6650823718590f6621a843b07b110d621a84410886307a27fccb7182e08ec64e431b863606b227ecdc5113a04ca272cce3063113761d2825509b912ce05d8dfe85cf0b9c09384b28573094c15c40ff87a609ec0e884e501fd13c62fb831889df360407e44e986de3672164c4b1059104ae1e9812a89cb05a404942ab894a0aaa26fc1190d6e121a1f3c36707cd05f60be8dc489bb17dc14e44d186ce13420e9c5ff1b9214f40e941c5825e071226bc15b03550f9e1e983e6867f17fc6e4853d067d049609281ac89a30b8432f44cf840a06b2264c3750c01049609281350039125e2918de6887b153412a85f7092d03562a780d487eb0e1c12e835887b332fc21e8c24821708444374057821627f4085803d00ae0f644f989c7073226ac09f83f480af00f408584c907b207ac4f9883f00ae0fd627a89ec87b3079c47442e984ba0072083c2c30c21015e13d83f50172041c1ec8057070a023c0eb81f3096505360a682e8899300f427c81e112450cd61df833489870b440ca44b784ba12da17dc18505f50cd61b083348217042c01e84f907e50ff61da8dbc846707ac408410b821600f427c8a1082170ff401e81e10992042c1194179879e02540bc82d11402141c0ca80551a760752085c4f906260f0c1da849d0216012c18e84c11be61444283800b12c60dcc3248a0f19aa343c6bb84cd00ea0fdc1eb410b8a86092c085866310ce130c39d4233807a0c4c4918399046604fc265c4f3123d13260f083fd007a132413d849909f2042a264c4f91245131e49a8de71335130e507872b1bce258a1fec4f9007a0ff2260c2cf079e095c25dc0c10cf60c72254c0eb0736231a01ec02b113200ac0f5883f03c200f4015801b123511ee0f581e7102100ae23d802b0952201419288a88953051c43c447b893a07ac0158147095617bc1ab819b184d00ae015854f009600f2015c02b08f621a2134c1111bd900ae0f1847b100a00f41e6847b059e00ac0ca8373095221e445488ab0692178c6f387310e661b6c32985450362149c22d82691bb21aec03a84bb0f86226a25fc1fd0e3d11ee23d81e103d6207a25bc3d11abd02fe05d80bf0039122e45c8de711b911ee01e83cd059e122c0ca83730c9212a40f0847b096214e43e184cd00ea0fdc481892b093a0f5a254c2cf04ae012224cc3b50f8635a40eb448d83c222da20acde711850de62f1837886330efc24c403d8632105401e887d03ce07840f588cb120a20a4094854f1bf6261c4b8820112ee046c4c14415863227f201ec319007a051c20a87ff040e21c220ac1eb107d00f618c889903ce123402f83cf0a9e07540b58133015a37ec02a83c70a860c6447481d70bee2804331803b007a1cfc35586750952105416082a5054e084449f4415879e0654081864d082912a61da82d108a6040c20ac49b094e105422a44998422207224bc0b70681123624683191131123618c81e112350c6618c848d092722040f5882c889f113c0f181eb10c5123618c888103ce078446789070a9e37ec1008129133625f44c6811b12e90c6618c8497063222ac18c832b10d10c6624684990926153c10083188933078449681eb08b2078424c804f077112660f0848d10ce11ea247c85d03d22012246c48d091e125e455849380be02b4226448f90ba0774434448d8916017c05681e7089a23f2245c1e1090b079c45b448190ae07a43fe447783fa0fc223acde70bc601fc1bc4049876a02540248823140111961e38653101111861d982d11b7910fe2fb892c877324ac6f3890287130ebc21f436590f2379c4544227844e139a18cc8ab09fa2822038c53700e10aa62518364852f128c23b41838632060a114cc6f04ae0f341658389076608a20e9c0ad0681035606a81d48253153c0948297011e021409980d503a50a5e2a7812902760a5c06a8133055104ee1dc813b03850aa666f838f08ca0aa2130c46104c1106620c85cd08e9112e307844a88eb18d42e3421d8596))) (q (ReplayFast.packedGroup 6 0xfcc09f84f90855055623d8125091d011e176812501a20ec402383731be5011e092804704f10496176837105d20f3c00c8dbf0d2a055419e8ceb0a0e0494302433d87e610340f484f310850cd60bf88fc863322f40f4882485d30ba40aa82ed0d2a00ac02384ca85d31eec1744301878636b2174c04705a5072e1bc8de6808f078c0e582ed07620dcc02380d11be61162023c7bb0762072c176837305d203446f9804685d307740aa88f105da08fc34a84f300550b961dc891a85b7247c2798922857b1ba415e8672837306e425b41258186031409242cd99be09746b840bb89162352039c25d0176117c0448072857b170c276428f8562086c1c9425f86e60a3a071c0e30741090e0e881d51af210e201cc4390072090a0cbc25f032d09ae1ea867b03a10116250804484c30ba433c40e3872a09aa06cc0c107aa06d41668257076e038c04c833b01b107fe12e872481a300ac00c81ff03ba034442e80d1027e10aa0ffc86901a30784153805703c237ac13c40ab8ac6157c31d402b8042007c00c892303c207740f188490056228406e88f28057248c0ee81e1078a06c41d888a106e2258c50788f30ca2122409889e313e601d40ff4021803e0064010846300560dc406881dd057a098405542bd81a2078c0ee83c50362118c01583710762051c408813113c601d4428884f104e194c0ffc25505790346231802b06e20ec4068826105b60b441f2838d03fd0b6e231802b06e2034413083b1116e240c16d83bf078e054448942db835e149c12a807f07560ee449587330ca219dc1cf82bc81a3051c06842bd9bce0eb42f1822683ff07e445b892b125a247c2a1822281a3207c4818df91255008600f802103fe078c0ee80d111d20dc4130883e81a307741b88489057a034416d82d104de041216dc48903ba230c24481dd11fa096e1cd873f0d5602dc2fb825a857b122411fc1e3047d098609889e3010a023c0ad81a283ff00840ff803d1bd600b20ffc1e103c62012010c01f00320af416d8021123504d61e384e5004d008624488b7087e033c0688203125624b41d783c7004e1cec348872b039a176c01081ff09f6247a010c2e506e206b42528111026a36740d581bf08d627a403a82610832008424142db92361224169c8b703d2207a137c1ad094a09bc080800d03550af600c803d04f237ac153c48510d109e66b6881e844f1ca439882190d520b542108278844706bc22d839b0e761cac1a384bd0de908365fa8226840714ac29288b2820b23c427d88e2815723a419588fc803f25d400f8019120e0774082408399d6143409881b306e20ec41e582e1053609f46c1401f92ea00644408057089e020c0f081e7115d006600c801f015625d410183cf19ea0b440aa899109e62632055c019003e25d405581058f76233a055c1e91059007e00c801f12ea137c440808303ce233a00fc493003302ac4dd8105003202ac106801f07361cec395893d1356379c4dc420d820a006400f80ab003237ac46981af020a0ddc1cd873f0d561d0c2fb83c70ca60f3c055893d04aa0eac35e82d504460c644d04105815600640828deb09d5041644381e711a5039639d873f1c0219d40824019815620cc05580e5003202ac34989bb080e26aa0b8c41b04b2067c6464019815620cc00c80ab08460392003cd77000e147200cc0ab003205c434984ea81cb07a44694019815605c405584eb00320a9c1b6821f05a61934072858a8033046400083b5079e06d4688853b02ee107c66a820d15f214442b080191a910a9e05582d302e209de1e7819482e312040f381eb1015039616182c7104102ae05580e502e20f3c67a82d10226055450884f3141105c61e38543079e33d41f382d10582044c0aa81710cc209dc39f86ab09e62724278895e84ef150c1e386610e7e1aac12589cb04220a8c152837f015a0fac1804171879e33d4168815507ce05c4316833c82e30f1c2a183cf19ea0f9c16881130496198c39f86ab13960c644b140e5815605c4072817f83d22142072c0e502fe087c0f483cf02260fcc67a82c1019e0f1c41c85f7073618b4108873d0e7e10cc65386b30d5602b432082a3191a328c1bf814b057905c63dd88fd0f76039408983cf02fe33d416083f30992204422e873f0d5613cc13b821111ad03961e782d319e902ae05582db01ca217407288fd01ca15040b8425b878e0b0c1534171879e0ec41b983e505a217dc1cd873d0e7e1acc355817109f223ca0b8c3b1079e0dcc1f282c1078e153c0b8805f03aa02b40a58341054e0dfc19a88b881cb03946f5844281cb37ac02b825b1bd60f3c1b984c307361cec39580e485b702ac1d882db115621740a08805027e0fcc1e9840706e90f4e09f8693040e0f4a16dc3b100ae08cc09f812d07e607ac27a8842828300f4096c53b19aa09240e4410b88b63804082c4db092902ae21781e7079e0ec41b983e505a222ac1cd873b0e5602ac45480e590f2379c44c40ab91520e6c39f86ab0e761cac2fb83c707620f3c1b983e505a214ac0dd81af075e196c309810b076221e418c881d111e083c170810501560392085c39b0e761cac32d86130cba176c1e3865307620f3c1b983e505a2150427e812d0bda0504204813307ba074416a82e10296199c12a886f02160b6c43a44fd86e60ec41e783e505a204b4312805f0282) (q (ReplayFast.packedGroup 6 0x2ea08ac15b0349036e01782da81770d7417f40b585ae0d741c04081805e240a027c02f116d01060178047121900761b787cb07a2056400e402f8082068c0278175010207a4040802f0bde010414b84ab014e0d5c622883f00fe209a040c02f0082204447488c3064a23ea017c04f0242029401781e90102010441c402f86ee0204017837a812f057c1b78009801202d2040c3770356025c00c82d7008202040a581e9024a214204bc04f06ee00241e78329008e02d40ae8157033e064c12e81ff19be01d428885150176025c1f0826081770f3c02780810a560ca402081b5008e320408880bb0de20e8c0df868f0e6e03ac19a40bb87c20e841b482be8103010404088cf102223f410388c2816b0fe409381a68103013c020837700120f540408329008e06ac0ab819f032609740ff8cdf0a2202d404b83e104d502d60a582d709b2011c4908119080211e4154841d009a02d417b8c4b06fa304c06d8812816b30ac6628c4d0862036c406409787aa06d40ab819f0326182c1664089826e102c2694081808e234a020c089016a025c020804f0102071c05289c3128611d446c40898112025c05a8041014a271c23a89468113022405a8041009e071c05288df01761ca439b84a8816b013c0408041012e02d40448019038e04540b089630786150c4f98de70e521cdc125866282c306bc4b389f50446265208ac8bf0506233205ac0970112006405a80eb0e761cac39f867507860b5c020804f038e05840be8de7022a24d20bec0970ca200641d4804f038e01043958161035e199c4c2825512a9058620a88e8816b025c020804f038e23f44fe847512dd02066e280bd017202040b04097812e02944e94097812e09fc04b8a1b0a8605f41e1804f038a06bc04480b508ca1cec330862b0d5a283a05ac0b51325071604b804f038e09e20bec0470032006c4d940b589620a1a04bc041009e071c04b8a1b01d61cec39f8675016a23144ab81158bee1274085c53f021502d602781c7012e0efc14c801905ae286c075873b0ca619640d788fa812f025c07580b50e761cac02084c7130d02d605a82d701d61cf4359862d07860c740a5835d067102d60448018812f267c044c2cf05b10106023804f0082022405a89cb022a025c02780e50032022405a8a11078e092c013873b12c611940d788f2822b013c05a808901ca264205ac17d094a0452044c0b5009e011c02084f7137e0ddc04440b5809e025c02380e5008207c400c83a9016a08940e981af0a5203ac39d872b08ca1bd432e86130bb60aac0e2424786ba0cda0e9c4d90a52074c39d872b0cba196c2ed8613055613dc4714225809e025c02380e5008207c400c83a9016a089425d85290e761cac37a865d0c26176c15584f71301089626c852903a61cec395865d0cb6176c30982ab09ee232205ac047009e01044ea804f008e01040f880b501ca0064112896f077e0b5c0d783a90a52194412a82190e521bd432e86130bb60aac27b89e6844b025c47e40b5809e03944ce40418a6e17fc6e4827b02be144c05c827305ce02d400e8081008104566df8dc5071a04520f8c04f03e2039400c8097044a091c1cd873b04f206bc13f84650226273213fc11312c909e608988f4848f044c5084225809e03940f88019012e286c4e980eb0e7623ec0d7846512d902262528071001206ac044819e83e303944cd417d896205f20e2c4f712990396025831d00e614440ae81570565013e07281c5009e108a0e2c24709460714072827f009e014c1f98047112207c413c8225075204f4123829f060203ac39d872b07f50c061928940853f09fc4a783b50f8a12fa13cc1c5140d091e02781c501ca09fc02983f3104a20f44228de70e521cdc09e83f0844b20bc49b89a9064a26c20f8c8471416258419289f08347044c1f9413d82be0dbc09e812f03450716089804f048504f62ff815f0859013e09e895f01ca04f40f881c50032025c1d28a09009e08946f38a06844b22441fd89ee83e307144c6413d81ca071400c813d09e607c45088345141d07c60e2813d13210716025831d0182141c289815d02ae075c12381c50039074e0f884a9119903ce1b5829f06a9039607282250632074c47881e9107a01fc079847308b621146f385e319a108960728278844709541df821281cb088c072811313fd0396112822303a6011c50489ed0aa60c0429f845b131a0e6c2fb80e4844b23c4111c1d3008e0cf4089854109e608941a083710602283c296822312650dc608989f28683044c4b389f50a5a284a112c3cf036a011c1128018867b044c2204301879e06d4112c04b063a0304167851502ba055c07e8225021d0ba6023883283a70ba40f481d3108607a4279811310910ba647881d304f3044c121c4f307e5074e13c82e9035e090c19e8a090602257c12a85f70586074a180ca0902260c0400c433d85d2090c00c8113014a15040d7833d078e13cc12586630e761cac0c489cd08ca259219ec4f314210c064af89c909ba27fa174c243131a090c00c8113133a02942a084f311c225e41258301031109e613c824311e223f41cd873b0e5600640c488fa84f3233c121c31d01820b3c0ae8157012603f20a1c2d70285055616b812586ba0df201cc1d50072090a023c2ed024a034412f804680cf019c0754047824a011c1d881550282) (ReplayFast.packedGroup 6 0x11400c8887005603640234045808a01266f5802a808b01141d486510a7e00ac0108049035e13cc02e831d029603041ea88ab11360b3c025888f05ae0f0c075862d100e1cec10782b90ccd012e04882cf0096144c283831d00e609ec6de816903e60e1c049840b0046341c243405d808a012406781af075214a432882ed0056008445588810bee0f1c1cd873b0e56111432d85db00ba21e426e8659111e0bcc17a82ef06da10ec63e405d87660b4423080990526223c129829c8093008442e4045804222a201ec02b004222c40278033808e02641144027809e009c0ee88568057008401e8041114201141da8049059e01c46de837306b600ac0208021006622aa024c0210082013c443802100822264022804100420124455802b036201040108653079222a41d4805d01b6223c43c814306c9036e435849710f50176010804111520ed46de82c109be036c43c4049808a0084433810a808b00ac010802c80670104275814f111d00ae020802101a6012401581bb03da1a7468b88690042010444c8021008200f4087802100820b440238349020e12e429c87c30932080403a80fb01ea1444082804d191a0fdc019805d03520112015c0490042010401e82cf005501260248021007a0104087c8a10217010421540498042010402488690042010402585110a0e0d2408788670f8601c403a864902161332087c0210082024444c88a912a2072c43c409188c21302024c021008221a40108041079e0d2404888670f8612640ca8075009202f42538c8d00ba193422a810b87ee2264082c8a907ae21e2048c021008200f4015c0910886228401080410692217401588988123008426f4049817a0402015c5f7026e0e6a013c04f00322192010c02b03ba00bc16883b306ee0f941c7802101320a4c2ed83bd024a1bc4015892b039a1ca439b8141004e24b2010c02f05a20ecc378802b03ba24b401782d107661bc41bb83e5024a00ac0ee81410122043c0888541077a14ac33180490e760bb404380211175024601782d107661bc401581dd06ee0f941c68091021e04444968049805e0b441d986f1024a05042a0837707ca0ef4015852b0cc61cec02480878e561a441d781cd037e176c03a8d98809300bc16883b30de20414015852b0a820ddc1f283bd024a0504331873f0cea1cec348891d0092243c08580ad074e249404380fc828310fc48341158bee04d2048c3b703f1021e03a8091010e04540df41378e761cfc33a810a822b044408a41058936127408180991235037650589ef089a263a024c909123a1134497402b805e012401783b305a20ddc6f986f1116e0f941c6802b119e23f406e832b11d103761d9837705a20f941c7809904de366414681051b960c6c044402b805607e4206404985a203741bb8195071e012209ac2d7048d019e3168066825b0d9c1f64127805a0a9a090c3a7060903461e88502817f14bc118404985a2012205dc1191aa902d61da81408103000413e4071876a37ca032c3b50259015e03283e6803f007c4b9404f85da0342015c2ed005501060c0805680270b2c009402f805e01040ee8080808300bc0278175118500be01781dd005e078c027804102ea2042020c0bb016a0eb4027817500820ddc0d581ad024e01c4187814b005e02fc6b58de703821ca42fa86970e6e0e441cd80ad119e0f341678d2b024902fe027817511d102ee027817511f901c6252840100e2114402e8092808301040278175024102d6027817511f5010602081dd005d0106027817511c6013c0ba802f11fa0ddc12d88cf079a0b3c092838709ee23cc0b380b4805f013c0ba802f0232010401781fd009e24ac0ba88b7035e24b405d8907078e0954109891b008e0ddc26780bf09d2248c2a984f7009a129448b40bf920e24b4488843f026902ee020802f03fa04941c3892b009e05d40238377099e154c02680bb094a246c65881ca81770ddc16783cd122e13dc49184e9016b06b40d58137024e02fc33d404f817602d402781e3104d013e05a80bb009e0ed41bb8deb1be625544b7832b126902ee04080b5816a078c05d802f123d02d605d80b5108502ee0ab80b502b2078c174861503121cbc35884f3109202ec274883882b3055c05a81e3109d055e0ab80b5005e01040ac81890e621aa439786b10c2a207c496815b040e241a0adc3a506ee0ed41e68195058207f410b891b0a76344466b807502220c0c1384159805e24aa0abc0b5024300bc08cc23f05a5036e12a8476816b013c1da8deb005e0ddc6f980b51412247c4f6832b131902d60278377035a04446f58891076a37cc0dd802f008e13cc06d8653023204840ab84e906f608f41d2899b04aa02d20abcdeb13e60cac4c84121808e007c19589aa8233011c017804f03760ed41bb8df309e6036c2a18653035a04bc09181111bd617bc448890d05b624ac48d890705ca0e9414484e90bc609541e38729010a0dec39b8d0f05ae08c433085090a0e0864197820d1645036e4968a111376286c4ce81b109d20e94328818904aa0f146b7837a809f036c090804e81b7149402780db02320ddc27481ad022207741bd823d11f5013e017891f005e0464027811d0406036c274892b047a244206dc0db03ba110208cc04702320102092c3771be504860ee88f08233077446940b5858602d205dc3a503fa)))) (q (q (ReplayFast.packedGroup 6 0x5442f782148147040416780cf02b205442f780a2802b37ac066800f010a023c0bc80c1017a03d407b8015026609dc06282630ac2104c3268de907b2043c27a8126801f0f3c1da81c30392141c30281d50172003c097800a82070ed413d80ed038607242838605017207d4059810281db0ed4047808507d204aa071c1c3039234ec1f740338066050a06ac3cf0c0a003c0ea401781a6022c1e7801719a903161e783b50366031430281d5021a003c1d0850d19a903161e783b50a0e14540db8cd4813f027c069808b079e026c06a83f3003a03341da81b30852015428a84ab02ba05840b283e301da095c062821d01c60fe2076c0cf02b232bc0768c2882cb31bc0678159196905861ad819918de033c0ac8c2882bb127c043415b85ae045c3854007800e0bc20acc0070ddd02ce00380b282af001c40c4155800e1c8a0a8c0070e2d051e00388768287001c41b4141800e20aa09ec00710fd04de003897a826b001c4e84127800e2772092c0071081047e00389ea8233001c4c54115800e2812087c00713c1042e0038a0c820f001c48c40f1800e242a06ec0071275036e003883081b3001c4db40d7800e229a066c007114902d600389448163001c48040af800e2572052c00711a1026600388ee811b001c4014087800e27da041c007139d0206003892880f7001c50c4061800e213202ec007133101660b7810480a30e0c6c74033800e00cc4bd404f8a6a021a026c00711f1009600e83f3084e05441bb845708360eec0d9804f07b60204026802500a2343c284850700b205946494059830a112c1d0829509ce182c030864e809b00741f9842706ee115c20d8113009a047a027c01d07e60ddc20d83bb032a0e3c02780518116135a027cdcd1b3101360668258803b1eec00e402d869a06aa00ec007136a001c00e802d076a0f340ba804d0f8a00841bb81950056013c028853b19aa0444189835d017e280a028c007058217bc38b81fd0c6e09141ae89c4809f001c1d4894512ba25ac30a852f00910136213802c803b00b41da8175046a0a6c1b587c5058200ac010813d009a013c29d8d110e32023466a801d0246190414785b0809f001c0fe86370d0e17bc48c89eb000e07f430a818919221ca4398863d0d2e1aa40c38217041213844fc80d707210136003823512d1012e0038968805b001c01687bb13690126291865a808b020c2684041800e26d2019c0070066274201ec2c504aa02c2016c021005a06ec0ba80a506f6004c075873b0e56062400c4033880e2712017c007124d00b60038927000e265c0ba80210056006400383c5015e15240c487290d2e1cdc0e784e101e2285a015c0071095009e00389968043001c50a4019800e280a009ca17000f008400c8013000e079c0178045020d008600381e70026220401780130032001c0f38045005622846fd80210376009c0d7839b0e76223c23288788057001c0f380131102006401782d1079e0ecc1f2864908c200ac04c80210026001c0f381bb004e013c01683af0ca206bc1e3839b0e761cac0e681890bb623fc149869f04a61124333892101b500be0098033000d0086009800703ce22aa00cc013085e001a009c02f084e001c0f48021105a004c010803d005e001c0f48147109200642fb8135014a20e201ec007004205fa009c013000d00b6003802d03ce22a2019c1bb024d00b600381e90042213a009c02103760462003c0dd00a2001c01680490026234c019802a802701240168013007a006c47984f511fa0e641bd802b009623c201ec48d0027012401680130036011442c402d90ba0784024802d003200f2016c8cf10ba012402688fd00ba0ea4020804f0a520e6c39d872b0312196c30988f301b200b4478404d891a2172024c23310b900b629b82c8802700b4429400780a203740098006808f016c02c40138092042c009804103d61a4c02388330082012405a83f303d613d442883991086043c189401380261a4c023888700260ed40bb810b009202d41f984f31156226c0878d6907f2052c0aa831280270124009804d008e21b43fe807b1105013612684ea8027012408584ab069e02d41f983b5079a06cc17684f300261f1402681150a721f0c10083f506b20d0c3458515191a0e8419881ef069608b208ac897100221cc03dc07b0395004e1da81b3059636f400980c5002a226a003c05101ba012408580b507e613e40858019075202d41e78049009e045429d8007081e1444455888107e614a41cd873b0e56196c30984f7099a100444a41159156220402484471009042e024831080a300bc2138051119e049409b810b003200bc010814707e604541bd4137814a042a092c0210669042e010811880a30084017814707e6348c349810b00a205c400c80ad09e60294092898313e204544e04125941211344c6410b824a078c0178d230216247a092c02f1a460084421810b805e00840a3824281870f540e881d501860314288850708fd037609288fb03d622a4069802f1a461a4c0a383f3021604dc0b880ad09e6037209bc1e312550146028802e824b23ec024884e821f0ed41ff410b884e00ba083c01b114104160af8726816b044c05a4007879e14ec1da8d1119aa05dc00340db85ae2222040c3bb03660a04040820b0386158c18540d9879e1a92048c5070391017627c80458042) (q (ReplayFast.packedGroup 6 0x2b400b80d1043612cc017839103b21a64066872b031207dc00c4017807e0102004c2cf07a2065401f8df3070a0ecc1a88353056e13bc00b801f067e00a407f84a5001100a60a480cd005207f41b18c53022e0132014c0f103b2029200fc16301f9005e1678df3076617bc0a8803f07a20e141a882b709de01aa007c2d119ed002e1d780870a6619440a8804b039a095403f873304d2089a001c1df0056076402683b106e637cc013800b08c2130c168809506f60144148800304420d84006c21102b2327a005c01307620dcc6f98087004214cc0a8804b075a002a004c31d018209ec0b4810101fa024c253400580920df4309814b0185000601382cb001a012c002801707c6000416782cb079a0b0406681550082008431b80870012020c00f80bb001e37240af85db055a0ad40798039050a18f4320816f051612b200fc2cf003a14ec1f98cd5024605cc04e400980420d7400481750a76006466a8011822202fa004c2d70042013405d812100a600641f9801306fa052c0044005802e0f8c00082cf0596033401083ad000a0544244804d017601e4029812d07e6020c009853501d6012439d86130d220e7c19140058042005c06683e300020b3c16580050022020c00f8013009a02ec0e680530e5214841f9401f891233ac18a801d02a217bc28485070c8e18f41f982510455005e0f2885b002b001c026400d801a009a008c3cd07620b840cb831e80030f8c16580011b023294102800d07c21f14008804b009a010403c8015023a006439a8150802b30dc61a824f17b1004600682cb000232946c086b7086a0ac4054400d859e00aa000c2cf00560b3c16582c10002003405d81fb009601d4010813f0c6e00442448d6c80230eb40a8811f04ea14bc6f8400d80020b3c16583cd058202ec0d989e314023444066818303be094c05880810dba041a000c01507620b2c0a982cf079a001c00680170002004401b82af072e02842af856104ba06e42fc8404802f06d40008483095a10942088cdf055a0ac415a833b03060e84142830d09aa11bc00f8017187a2f8411b8c42802f0ac400b824f047630ea00bc01717b9007e00081b5055a0e84186818301c2007c00b8be9037a013200fcbeb183e30bc0de84c50131005e11c81b505da000415682b103060e841868c0917ce00a4600400d82a2029c00640158762068401881c30596176c0fd82cf0582003e025802b0042013403c87770399002e0ac81c0800f005400383cf0a9e07540b58055076a002c09481d70166003c0e4400b801600aa00ac00b00560ed41e780070a9e075423481c90a1a070c0b5805f022601940668dfb0366006c094813305a2087c01d80c708a60bac0ac858b04ca066c5fd400b802a0ed41e780070a9e075423481c90a1a070c0058113019a080402a805f1bf604d403d81150236036400b80630452087c23e805c802b0054003806501a6044c06681510bde12ac0ae8c5b031e309a00ac00700ca09240a885ef0019002e003811300ca0334005801f07c605442f780150492003606984ab02ba00340708c44803f0ed4003806501a6017c0058343001f14240074017836607d40378308801f09dc0038065079e153c0ea8dfb076a05442f783730c9a1f141ef82148017034c00383cf0a9e07540328469001612ac073400b80160b2c013400d97c603a4613400b8532034c003805f015a0f3c2a781d5040201946fd8113076a06cc3358333083e01bc0e181c91aee143418483e5058210dc0194007801e0fcc00e800d006a002c00b813d011a035c003803d028d005e01a800d001e0fcc00980170286050431685f70e9a13d439e81250d6604fc0a680da802f004c01a800f07e6003400f8017026d007e009800b001a003c1f98207016a0e6427a80dd027e081c05740178732007c09f84f50231002e006800f07e600741e783b5002e002c04d809103a9005e00783f3003a1a4c0668035001a016c19880170296050c0a083610422019c0304017876a005c08480d5013e024200bc017140100d600683cf076a00d4637825700d2026c04580c507f210a40c98046806b003400783f3003a0ed40dd803507c60214009837b019a0e64316836100c6010460c86e7015618f416a83dc810b003c01540698392038c2838054806b09dc1b9800d001e0fcc00e81bb019a004c020839906f5003600780850d26003400980270096081c015400d801a32341e781d50a0e343c0348327006a0ed40c980c5055a36f2042c00d00b732341e781d50a0e343c0348327006a003c1da834300b6064c12b80c480b70f3c0ea83b5191a141c1a18d0f0196027c015400d82da003430285071a1e05a4214809d0bde05a40b6809d001a18142838d0f08520544007816d001a05a404e83f3003a03340cd84ab17ca309c06f802a801b003c1f9801d02d205b404e80cd001a2804214836d02a217bc00ac22f033206445f6400d86da0ed4006805b010a003c1f9801d002a00ac0ab80ee810b0724286816d02d204ec17d405b801e0fcc0b4816d013a00542f78151003a033402d815d0055016e0ce8cb2802b05b40078169013a12aa007c3b5001e03b408181c90a0e181407c8dbc801f003c02d8c8d064e02f4120801480b7003c042808f02f237ac0cf80150c0a141c66a81090c6205ec02d80a301f609dc326837309de) (ReplayFast.packedGroup 5 0x2e00980170216003c00e80bb0012020c075873b009a06bc00582c1003d002e00480830de217941d9800a803f003c015801702160024041801301d61cfc3558466801f008400b810b0012020c00983c30ca603ac39d86910e56003c013869500e231bc0208389009a012c16b8189035e14d40e686f50032199c0a880e504ce00bc0df82f9029d003e00b810b00260024041801f0096003c1e7818d005d007e00480830026005c08580eb0e7e1aac39d872b0d2200842a383c30ca609541d68497010e37ac02681af0a6a073437a866708ca17842ef861305aa0b7c16e804107620c840888139037e006403b826d00fa12bc03683470542124415140178026005c013801f00a600bc2a6800901060f0c34a8001079a01c46f98c6f070e008c39486970e6e198c2fa8ced057602b41e0839102960af2011c021009a14d402084450dea06240a88613003201cc04484d6803f005c013805300020f340ca80ba802f005c0568dc5016e00ba00bc017003e0b0c025401f802e007c009839b0e761d0434d8023022600ba011c2c100260e440a58021001e0e3c0d3839d0222013c026401f858e00aa00bc013002e044c017854d003e105c05d804b004a278c0988457071610a200fc0130a9a0a6400480831bea105c39f874100961aac34d82d1054a0e44067832d1959005e14c815880170104232804a8013005c00a802b0042002c02083a901661944066836d0796118400481950096004c013804d078e06bc08b8535019e05641cd873b0d221cac32c81bf039a1bd413682ef1959005606681e5002a35b2005c0210ca20b8400b80cd06da0f2c00483b11972118401382c10096004c1e38255075a000c017800702b2152c026839b082e06bc005873b0e7e02b439586670d56181464686f5060e14440b4861308e21a341ee84030289000e0ec80031bd6013200bc017003e011401582e106da02ec064818b1972004c107862b0582138c000401f80ae00bc0048cb908c2009c160804b087a004a00bc01701660a6c020801700420ea432880b306da01340d7853508c200240258013004e033c0ac83c707361cec348872b0cb2073437a82f505de06fc1368cac802f010401580210026005c02680bb0bfe37242888507015a007c0258235004e033c335839b058e101c39d8433010e1cac10783170312073408280590032176c320846d0b39007e03c8207004e025c0ed8018802f00ac14d80250002081c0254009859e0ff4004836d059e190425a834d063a007c06680170099007e01684b4802f0764017400986da0b3c1e88195009a008400982cf001237cc1c3802307a20e141a9814b19da))) (q (ReplayFast.packedGroup 3 0x16004808300020334001835f0009001e004808300260f0c3298003000e01341d381af079e0b5c1768001019a0e64085854f001a009c1cd873b0d5e199c232815b04a6012c0fd83b3002a075402a802b02d6010c059828c801b004c0018001019a002404183990216006c005c0150055000e00080cd0012020c020800b0056000c017836106e6097c0678027043e0032005c01500030ddc000400580420024041809510ce0eec0e180110031000600580010026005c085800f003a02ec005802707aa0024041802b01d61cec3958691009a0b8c63783e50082012c1d182d700f2008429885350cb600640df82f90009) (q (ReplayFast.packedGroup 1 0x4066835f05ae0bb408d8019002a0764015804d1bd60ed429c8cd7010e04446f3872f0d62055417e40058002002c00080cd000e00bc00281d90099) (ReplayFast.packedGroup 0 0x42000c002804b074a00240418007005e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22886 : (runProg 6 (evenMask 217) (s22886,get4 s22886 0) p22886).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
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
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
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
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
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
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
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
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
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
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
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
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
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
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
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
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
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
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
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
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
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
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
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
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4605 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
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
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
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
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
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
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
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
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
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
  have Z6429 := (m.poolC false [18, 53] [12] 0 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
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
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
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
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [57, 58] [12] 1 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h16 h20 h39 h44 h56 h68 h80 h84 h96 h103 h108 h120 h124 h128
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u32 := (R u96 Z1606 96)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u64 := (R u128 Z3264 128)
  have u127 := (R u128 (R u124 (R u96 Z3297 96) 124) 128)
  have u126 := (R u128 (R u124 (R u96 Z3303 96) 124) 128)
  have u112 := (R u128 (R u124 (R u96 Z3309 96) 124) 128)
  have good : Claims4 f s22886 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4744,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z926,(R Z5841 u126 126),Z926,Z926⟩,⟨Z1749,(R Z6808 u68 68),Z1749,Z1749⟩,(R (R (R Z2838 u103 103) u120 120) u127 127)⟩,⟨⟨Z270,(R (R Z4975 u56 56) u120 120),Z270,Z270⟩,⟨Z1133,Z6086,Z1133,Z1133⟩,⟨Z1972,Z7523,Z1972,Z1972⟩,Z3373⟩,⟨⟨(R (R Z404 u68 68) u80 80),(R Z5217 u112 112),(R (R Z404 u68 68) u80 80),(R (R Z404 u68 68) u80 80)⟩,⟨Z1330,Z6382,Z1330,Z1330⟩,(R (R u44 Z2266 44) u60 60),Z3795⟩,⟨⟨Z565,(R (R Z5547 u56 56) u120 120),Z565,Z565⟩,⟨(R u29 Z1483 29),Z6550,(R u29 Z1483 29),(R u29 Z1483 29)⟩,(R u49 Z2526 49),(R Z4234 u112 112)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4800,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z984 u84 84),(R Z5958 u68 68),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1815,(R Z6848 u68 68),Z1815,Z1815⟩,(R u124 Z2986 124)⟩,⟨⟨Z294,(R (R Z5043 u56 56) u120 120),Z294,Z294⟩,⟨Z1169,Z6148,Z1169,Z1169⟩,⟨(R u39 Z2035 39),Z7618,(R u39 Z2035 39),(R u39 Z2035 39)⟩,Z3503⟩,⟨⟨Z485,(R Z5296 u126 126),Z485,Z485⟩,⟨Z1356,Z6428,Z1356,Z1356⟩,(R u109 Z2326 109),Z3857⟩,⟨⟨Z594,(R (R Z5594 u56 56) u120 120),Z594,Z594⟩,⟨(R u93 Z1499 93),Z6594,(R u93 Z1499 93),(R u93 Z1499 93)⟩,(R u49 Z2576 49),(R Z4366 u127 127)⟩⟩,⟨⟨⟨(R Z87 u68 68),(R Z4884 u112 112),(R Z87 u68 68),(R Z87 u68 68)⟩,⟨(R u20 Z1002 20),(R Z5994 u68 68),(R u20 Z1002 20),(R u20 Z1002 20)⟩,⟨(R u44 Z1835 44),Z6984,(R u44 Z1835 44),(R u44 Z1835 44)⟩,(R u128 (R u124 Z3083 124) 128)⟩,⟨⟨Z334,(R Z5097 u112 112),Z334,Z334⟩,⟨Z1201,Z6212,Z1201,Z1201⟩,⟨(R u44 Z2151 44),Z7761,(R u44 Z2151 44),(R u44 Z2151 44)⟩,Z3620⟩,⟨⟨Z505,Z5447,Z505,Z505⟩,⟨Z1388,Z6464,Z1388,Z1388⟩,(R u45 (R u39 Z2384 39) 45),Z3885⟩,⟨⟨Z714,Z5673,Z714,Z714⟩,⟨(R u29 Z1565 29),Z6668,(R u29 Z1565 29),(R u29 Z1565 29)⟩,(R u113 Z2615 113),(R Z4587 u127 127)⟩⟩,⟨⟨⟨(R Z139 u68 68),Z4922,(R Z139 u68 68),(R Z139 u68 68)⟩,⟨(R u93 Z1088 93),Z6046,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R u109 Z1917 109),Z7390,(R u109 Z1917 109),(R u109 Z1917 109)⟩,(R Z3234 u64 64)⟩,⟨⟨(R u16 Z364 16),Z5148,(R u16 Z364 16),(R u16 Z364 16)⟩,⟨(R u93 Z1281 93),Z6278,(R u93 Z1281 93),(R u93 Z1281 93)⟩,(R u44 Z2199 44),Z3710⟩,⟨⟨Z545,(R Z5493 u127 127),Z545,Z545⟩,⟨(R u20 Z1421 20),Z6504,(R u20 Z1421 20),(R u20 Z1421 20)⟩,(R u113 Z2507 113),Z4095⟩,⟨⟨(R u16 Z784 16),(R Z5774 u112 112),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R u128 (R u96 Z1647 96) 128),(R Z6725 u68 68),(R u128 (R u96 Z1647 96) 128),(R u128 (R u96 Z1647 96) 128)⟩,Z2752,(R Z4692 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4754,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z932 u84 84),(R (R (R Z5849 u56 56) u120 120) u127 127),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1755,(R Z6815 u68 68),Z1755,Z1755⟩,(R u113 Z2927 113)⟩,⟨⟨Z277,Z4995,Z277,Z277⟩,⟨Z1138,Z6102,Z1138,Z1138⟩,⟨Z1976,Z7542,Z1976,Z1976⟩,Z3422⟩,⟨⟨(R u65 Z434 65),(R Z5233 u126 126),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1336,Z6394,Z1336,Z1336⟩,(R u109 Z2314 109),Z3814⟩,⟨⟨Z573,Z5566,Z573,Z573⟩,⟨(R u93 Z1487 93),Z6562,(R u93 Z1487 93),(R u93 Z1487 93)⟩,(R u49 Z2530 49),(R Z4251 u127 127)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4817,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u20 Z990 20),(R Z5966 u68 68),(R u20 Z990 20),(R u20 Z990 20)⟩,⟨Z1821,(R Z6859 u68 68),Z1821,Z1821⟩,(R Z2997 u126 126)⟩,⟨⟨Z298,(R (R (R Z5052 u56 56) u120 120) u126 126),Z298,Z298⟩,⟨Z1173,Z6156,Z1173,Z1173⟩,⟨(R (R Z2079 u103 103) u120 120),Z7637,(R (R Z2079 u103 103) u120 120),(R (R Z2079 u103 103) u120 120)⟩,Z3531⟩,⟨⟨Z491,(R (R Z5305 u112 112) u126 126),Z491,Z491⟩,⟨Z1360,Z6434,Z1360,Z1360⟩,(R u45 Z2332 45),Z3873⟩,⟨⟨(R (R Z615 u68 68) u108 108),Z5618,(R (R Z615 u68 68) u108 108),(R (R Z615 u68 68) u108 108)⟩,⟨(R u29 Z1507 29),Z6610,(R u29 Z1507 29),(R u29 Z1507 29)⟩,(R u49 Z2586 49),Z4448⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4890 u56 56) u120 120),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u20 Z1006 20),(R Z6006 u68 68),(R u20 Z1006 20),(R u20 Z1006 20)⟩,⟨Z1847,Z7087,Z1847,Z1847⟩,(R u128 (R u124 Z3091 124) 128)⟩,⟨⟨(R Z348 u103 103),Z5105,(R Z348 u103 103),(R Z348 u103 103)⟩,⟨(R (R Z1225 u32 32) u56 56),Z6246,(R (R Z1225 u32 32) u56 56),(R (R Z1225 u32 32) u56 56)⟩,⟨Z2170,Z7789,Z2170,Z2170⟩,Z3637⟩,⟨⟨Z510,Z5464,Z510,Z510⟩,⟨Z1395,Z6476,Z1395,Z1395⟩,(R u45 Z2395 45),Z4016⟩,⟨⟨(R Z721 u80 80),(R (R Z5689 u56 56) u120 120),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u29 Z1569 29),Z6680,(R u29 Z1569 29),(R u29 Z1569 29)⟩,Z2628,(R Z4619 u127 127)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R Z4933 u56 56) u120 120),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1107,Z6058,Z1107,Z1107⟩,⟨Z1940,Z7495,Z1940,Z1940⟩,Z3318⟩,⟨⟨(R u16 Z368 16),(R (R Z5161 u56 56) u120 120),(R u16 Z368 16),(R u16 Z368 16)⟩,⟨(R u93 Z1293 93),Z6354,(R u93 Z1293 93),(R u93 Z1293 93)⟩,(R Z2237 u108 108),Z3730⟩,⟨⟨Z550,(R (R (R Z5499 u56 56) u112 112) u120 120),Z550,Z550⟩,⟨(R u124 Z1443 124),Z6516,(R u124 Z1443 124),(R u124 Z1443 124)⟩,(R u113 Z2511 113),(R (R Z4108 u56 56) u120 120)⟩,⟨⟨(R u16 Z792 16),(R (R Z5788 u126 126) u127 127),(R u16 Z792 16),(R u16 Z792 16)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6753 u68 68),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R (R Z2781 u120 120) u126 126),(R (R (R Z4696 u56 56) u112 112) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4764 u56 56) u120 120),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u20 Z941 20),(R (R (R Z5859 u56 56) u120 120) u127 127),(R u20 Z941 20),(R u20 Z941 20)⟩,⟨Z1762,(R Z6824 u68 68),Z1762,Z1762⟩,Z2942⟩,⟨⟨Z285,Z5014,Z285,Z285⟩,⟨Z1144,Z6122,Z1144,Z1144⟩,⟨(R u39 Z1993 39),Z7558,(R u39 Z1993 39),(R u39 Z1993 39)⟩,Z3452⟩,⟨⟨Z459,(R (R Z5254 u56 56) u120 120),Z459,Z459⟩,⟨Z1345,Z6408,Z1345,Z1345⟩,(R u109 Z2318 109),Z3830⟩,⟨⟨(R u16 Z577 16),(R (R Z5573 u56 56) u120 120),(R u16 Z577 16),(R u16 Z577 16)⟩,⟨(R u93 Z1491 93),Z6578,(R u93 Z1491 93),(R u93 Z1491 93)⟩,(R u113 Z2552 113),Z4334⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4833 u112 112),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u20 Z994 20),(R Z5978 u68 68),(R u20 Z994 20),(R u20 Z994 20)⟩,⟨(R u44 Z1827 44),(R Z6876 u68 68),(R u44 Z1827 44),(R u44 Z1827 44)⟩,(R u124 Z3028 124)⟩,⟨⟨(R u39 Z310 39),Z5060,(R u39 Z310 39),(R u39 Z310 39)⟩,⟨Z1180,Z6184,Z1180,Z1180⟩,⟨(R u109 Z2110 109),Z7680,(R u109 Z2110 109),(R u109 Z2110 109)⟩,Z3566⟩,⟨⟨Z497,Z5422,Z497,Z497⟩,⟨Z1370,Z6444,Z1370,Z1370⟩,(R u45 Z2336 45),Z3877⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z5636 u126 126),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u96 (R u93 Z1527 93) 96),Z6624,(R u96 (R u93 Z1527 93) 96),(R u96 (R u93 Z1527 93) 96)⟩,(R u49 Z2590 49),(R Z4467 u127 127)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R (R Z4900 u56 56) u120 120) u127 127),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u20 Z1011 20),(R Z6014 u68 68),(R u20 Z1011 20),(R u20 Z1011 20)⟩,⟨(R (R Z1866 u68 68) u108 108),Z7165,(R (R Z1866 u68 68) u108 108),(R (R Z1866 u68 68) u108 108)⟩,(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨(R Z352 u103 103),(R Z5122 u112 112),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R u96 Z1241 96),Z6254,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R Z2185 u108 108),Z7844,(R Z2185 u108 108),(R Z2185 u108 108)⟩,Z3644⟩,⟨⟨Z534,Z5475,Z534,Z534⟩,⟨Z1408,Z6484,Z1408,Z1408⟩,(R u44 (R u16 Z2442 16) 44),(R (R Z4034 u56 56) u120 120)⟩,⟨⟨(R Z771 u80 80),(R (R Z5701 u112 112) u127 127),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u93 Z1590 93),Z6692,(R u93 Z1590 93),(R u93 Z1590 93)⟩,(R (R Z2677 u84 84) u120 120),(R (R Z4658 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4957,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1116,Z6066,Z1116,Z1116⟩,⟨Z1947,Z7506,Z1947,Z1947⟩,Z3325⟩,⟨⟨Z372,(R (R Z5174 u56 56) u120 120),Z372,Z372⟩,⟨Z1315,Z6362,Z1315,Z1315⟩,Z2241,Z3756⟩,⟨⟨Z557,Z5512,Z557,Z557⟩,⟨(R u96 Z1451 96),Z6524,(R u96 Z1451 96),(R u96 Z1451 96)⟩,(R u113 Z2515 113),Z4130⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z5801 u127 127),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6794 u68 68),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R Z2785 u126 126),(R (R (R Z4718 u56 56) u120 120) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4771,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z962,(R (R (R Z5868 u112 112) u126 126) u127 127),Z962,Z962⟩,⟨Z1799,(R Z6837 u68 68),Z1799,Z1799⟩,(R Z2969 u60 60)⟩,⟨⟨Z289,(R (R Z5025 u56 56) u120 120),Z289,Z289⟩,⟨Z1148,Z6132,Z1148,Z1148⟩,⟨(R u39 Z2002 39),Z7580,(R u39 Z2002 39),(R u39 Z2002 39)⟩,Z3462⟩,⟨⟨Z472,(R Z5280 u112 112),Z472,Z472⟩,⟨Z1350,Z6416,Z1350,Z1350⟩,(R u109 Z2322 109),Z3850⟩,⟨⟨(R u16 Z582 16),(R (R Z5580 u112 112) u127 127),(R u16 Z582 16),(R u16 Z582 16)⟩,⟨(R u93 Z1495 93),Z6586,(R u93 Z1495 93),(R u93 Z1495 93)⟩,(R u113 Z2557 113),(R Z4350 u112 112)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4845 u56 56) u120 120),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u20 Z998 20),(R Z5986 u68 68),(R u20 Z998 20),(R u20 Z998 20)⟩,⟨Z1831,Z6951,Z1831,Z1831⟩,(R u124 Z3035 124)⟩,⟨⟨Z328,Z5090,Z328,Z328⟩,⟨Z1195,Z6198,Z1195,Z1195⟩,⟨Z2136,Z7725,Z2136,Z2136⟩,Z3593⟩,⟨⟨Z501,Z5437,Z501,Z501⟩,⟨Z1383,Z6456,Z1383,Z1383⟩,(R u109 Z2362 109),Z3881⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R (R Z5648 u56 56) u120 120) u126 126),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1532 93),Z6660,(R u93 Z1532 93),(R u93 Z1532 93)⟩,(R u113 Z2605 113),Z4553⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4915,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u93 Z1076 93),(R Z6022 u68 68),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R (R Z1870 u68 68) u108 108),Z7244,(R (R Z1870 u68 68) u108 108),(R (R Z1870 u68 68) u108 108)⟩,(R Z3180 u64 64)⟩,⟨⟨Z356,Z5132,Z356,Z356⟩,⟨(R u29 Z1260 29),Z6270,(R u29 Z1260 29),(R u29 Z1260 29)⟩,Z2189,Z3671⟩,⟨⟨Z541,(R Z5480 u127 127),Z541,Z541⟩,⟨Z1412,Z6496,Z1412,Z1412⟩,(R u49 Z2496 49),Z4056⟩,⟨⟨(R u16 Z778 16),(R (R Z5757 u56 56) u120 120),(R u16 Z778 16),(R u16 Z778 16)⟩,⟨(R u128 (R u96 Z1639 96) 128),(R Z6714 u68 68),(R u128 (R u96 Z1639 96) 128),(R u128 (R u96 Z1639 96) 128)⟩,Z2731,(R (R Z4678 u56 56) u120 120)⟩⟩,⟨⟨⟨Z261,(R (R Z4962 u56 56) u120 120),Z261,Z261⟩,⟨Z1120,Z6078,Z1120,Z1120⟩,⟨Z1963,Z7516,Z1963,Z1963⟩,Z3351⟩,⟨⟨Z389,(R (R (R Z5183 u56 56) u112 112) u120 120),Z389,Z389⟩,⟨Z1323,Z6370,Z1323,Z1323⟩,(R u44 Z2249 44),Z3769⟩,⟨⟨Z561,Z5526,Z561,Z561⟩,⟨(R u29 Z1470 29),Z6538,(R u29 Z1470 29),(R u29 Z1470 29)⟩,(R u113 Z2521 113),(R (R Z4174 u56 56) u120 120)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z5810 u112 112) u127 127),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1733,(R Z6801 u68 68),Z1733,Z1733⟩,(R (R (R Z2834 u103 103) u120 120) u127 127),Z4734⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4746 u112 112),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z927,(R (R (R Z5843 u56 56) u112 112) u120 120),Z927,Z927⟩,⟨Z1750,(R Z6810 u68 68),Z1750,Z1750⟩,(R (R Z2839 u103 103) u127 127)⟩,⟨⟨Z273,Z4982,Z273,Z273⟩,⟨Z1134,Z6092,Z1134,Z1134⟩,⟨Z1973,Z7531,Z1973,Z1973⟩,Z3375⟩,⟨⟨(R (R Z405 u68 68) u80 80),(R (R Z5218 u56 56) u120 120),(R (R Z405 u68 68) u80 80),(R (R Z405 u68 68) u80 80)⟩,⟨Z1332,Z6386,Z1332,Z1332⟩,(R u45 Z2299 45),Z3799⟩,⟨⟨Z567,Z5552,Z567,Z567⟩,⟨(R u93 Z1484 93),Z6552,(R u93 Z1484 93),(R u93 Z1484 93)⟩,(R u49 Z2527 49),(R (R Z4238 u56 56) u120 120)⟩⟩,⟨⟨⟨Z35,Z4804,Z35,Z35⟩,⟨(R Z985 u84 84),(R Z5960 u68 68),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R Z1817 u103 103),(R Z6850 u68 68),(R Z1817 u103 103),(R Z1817 u103 103)⟩,(R u124 Z2987 124)⟩,⟨⟨Z295,(R Z5045 u126 126),Z295,Z295⟩,⟨Z1170,Z6150,Z1170,Z1170⟩,⟨(R u39 Z2039 39),Z7619,(R u39 Z2039 39),(R u39 Z2039 39)⟩,Z3510⟩,⟨⟨Z486,(R (R Z5299 u56 56) u120 120),Z486,Z486⟩,⟨Z1357,Z6429,Z1357,Z1357⟩,(R u109 Z2328 109),Z3861⟩,⟨⟨(R (R Z612 u68 68) u80 80),Z5608,(R (R Z612 u68 68) u80 80),(R (R Z612 u68 68) u80 80)⟩,⟨Z1500,Z6596,Z1500,Z1500⟩,(R u49 Z2577 49),(R (R Z4406 u56 56) u120 120)⟩⟩,⟨⟨⟨Z88,(R (R Z4885 u56 56) u120 120),Z88,Z88⟩,⟨(R u20 Z1003 20),(R Z5996 u68 68),(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨(R u44 Z1836 44),Z6986,(R u44 Z1836 44),(R u44 Z1836 44)⟩,(R u128 (R u124 Z3085 124) 128)⟩,⟨⟨Z340,(R (R Z5098 u56 56) u120 120),Z340,Z340⟩,⟨(R u20 Z1202 20),Z6214,(R u20 Z1202 20),(R u20 Z1202 20)⟩,⟨(R u44 Z2152 44),Z7770,(R u44 Z2152 44),(R u44 Z2152 44)⟩,Z3632⟩,⟨⟨Z506,Z5448,Z506,Z506⟩,⟨Z1389,Z6470,Z1389,Z1389⟩,(R u45 Z2385 45),Z3886⟩,⟨⟨(R Z718 u80 80),Z5674,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u29 Z1566 29),Z6674,(R u29 Z1566 29),(R u29 Z1566 29)⟩,(R u113 Z2616 113),Z4593⟩⟩,⟨⟨⟨(R u20 Z158 20),Z4923,(R u20 Z158 20),(R u20 Z158 20)⟩,⟨Z1091,Z6050,Z1091,Z1091⟩,⟨Z1924,Z7489,Z1924,Z1924⟩,(R Z3235 u64 64)⟩,⟨⟨Z365,(R (R Z5153 u56 56) u120 120),Z365,Z365⟩,⟨(R u93 Z1286 93),Z6282,(R u93 Z1286 93),(R u93 Z1286 93)⟩,Z2209,Z3718⟩,⟨⟨Z546,(R (R Z5495 u56 56) u120 120),Z546,Z546⟩,⟨(R u20 Z1427 20),Z6510,(R u20 Z1427 20),(R u20 Z1427 20)⟩,(R u113 Z2508 113),Z4099⟩,⟨⟨(R u16 Z786 16),(R (R (R Z5779 u56 56) u112 112) u120 120),(R u16 Z786 16),(R u16 Z786 16)⟩,⟨(R u128 (R u96 Z1650 96) 128),(R Z6726 u68 68),(R u128 (R u96 Z1650 96) 128),(R u128 (R u96 Z1650 96) 128)⟩,Z2754,(R (R (R Z4693 u56 56) u112 112) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4755,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z933 u84 84),(R (R Z5852 u126 126) u127 127),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1756,(R Z6818 u68 68),Z1756,Z1756⟩,(R u113 Z2928 113)⟩,⟨⟨Z281,Z4996,Z281,Z281⟩,⟨Z1140,Z6114,Z1140,Z1140⟩,⟨(R u39 Z1983 39),Z7543,(R u39 Z1983 39),(R u39 Z1983 39)⟩,Z3427⟩,⟨⟨(R u65 Z440 65),(R Z5242 u112 112),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1341,Z6402,Z1341,Z1341⟩,(R u109 Z2315 109),Z3816⟩,⟨⟨(R u44 Z574 44),(R Z5567 u112 112),(R u44 Z574 44),(R u44 Z574 44)⟩,⟨(R u93 Z1488 93),Z6564,(R u93 Z1488 93),(R u93 Z1488 93)⟩,(R u49 Z2532 49),Z4318⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4821 u112 112),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u20 Z991 20),(R Z5968 u68 68),(R u20 Z991 20),(R u20 Z991 20)⟩,⟨Z1822,(R Z6860 u68 68),Z1822,Z1822⟩,Z2999⟩,⟨⟨Z299,(R (R (R Z5053 u56 56) u120 120) u127 127),Z299,Z299⟩,⟨Z1175,Z6160,Z1175,Z1175⟩,⟨(R (R (R Z2080 u103 103) u112 112) u120 120),Z7638,(R (R (R Z2080 u103 103) u112 112) u120 120),(R (R (R Z2080 u103 103) u112 112) u120 120)⟩,Z3540⟩,⟨⟨Z492,(R (R (R Z5308 u56 56) u120 120) u126 126),Z492,Z492⟩,⟨Z1364,Z6436,Z1364,Z1364⟩,(R u45 Z2333 45),Z3874⟩,⟨⟨(R (R (R Z616 u68 68) u80 80) u108 108),(R (R Z5621 u56 56) u120 120),(R (R (R Z616 u68 68) u80 80) u108 108),(R (R (R Z616 u68 68) u80 80) u108 108)⟩,⟨(R u29 Z1508 29),Z6612,(R u29 Z1508 29),(R u29 Z1508 29)⟩,(R u49 Z2587 49),(R (R Z4454 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R (R Z4894 u56 56) u112 112) u120 120),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u20 Z1007 20),(R Z6008 u68 68),(R u20 Z1007 20),(R u20 Z1007 20)⟩,⟨Z1850,Z7120,Z1850,Z1850⟩,(R u124 Z3093 124)⟩,⟨⟨(R Z349 u103 103),Z5106,(R Z349 u103 103),(R Z349 u103 103)⟩,⟨(R u96 Z1229 96),Z6248,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2179,Z7808,Z2179,Z2179⟩,Z3639⟩,⟨⟨Z512,Z5466,Z512,Z512⟩,⟨Z1400,Z6478,Z1400,Z1400⟩,(R u45 (R u39 Z2396 39) 45),Z4024⟩,⟨⟨Z724,(R (R Z5694 u56 56) u120 120),Z724,Z724⟩,⟨(R u96 (R u93 Z1580 93) 96),Z6682,(R u96 (R u93 Z1580 93) 96),(R u96 (R u93 Z1580 93) 96)⟩,(R (R Z2649 u56 56) u60 60),Z4649⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4952,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1108,Z6060,Z1108,Z1108⟩,⟨Z1943,Z7496,Z1943,Z1943⟩,Z3319⟩,⟨⟨Z369,(R Z5163 u126 126),Z369,Z369⟩,⟨Z1304,Z6356,Z1304,Z1304⟩,(R Z2238 u108 108),Z3733⟩,⟨⟨Z551,(R (R Z5502 u112 112) u127 127),Z551,Z551⟩,⟨(R u96 Z1445 96),Z6518,(R u96 Z1445 96),(R u96 Z1445 96)⟩,(R u113 Z2512 113),(R Z4119 u127 127)⟩,⟨⟨(R u16 Z795 16),(R Z5797 u112 112),(R u16 Z795 16),(R u16 Z795 16)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6758 u68 68),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R (R Z2782 u120 120) u126 126),(R (R (R Z4714 u56 56) u120 120) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4767 u127 127),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u20 Z943 20),(R (R Z5862 u126 126) u127 127),(R u20 Z943 20),(R u20 Z943 20)⟩,⟨Z1763,(R Z6831 u68 68),Z1763,Z1763⟩,Z2946⟩,⟨⟨Z286,Z5015,Z286,Z286⟩,⟨Z1145,Z6124,Z1145,Z1145⟩,⟨(R u39 Z1996 39),Z7559,(R u39 Z1996 39),(R u39 Z1996 39)⟩,Z3456⟩,⟨⟨Z460,(R Z5257 u127 127),Z460,Z460⟩,⟨Z1347,Z6410,Z1347,Z1347⟩,(R u109 Z2319 109),Z3843⟩,⟨⟨(R u44 (R u16 Z578 16) 44),(R Z5575 u126 126),(R u44 (R u16 Z578 16) 44),(R u44 (R u16 Z578 16) 44)⟩,⟨(R u93 Z1492 93),Z6580,(R u93 Z1492 93),(R u93 Z1492 93)⟩,(R u113 Z2553 113),Z4336⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4834 u56 56) u120 120),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u20 Z995 20),(R Z5980 u68 68),(R u20 Z995 20),(R u20 Z995 20)⟩,⟨Z1828,Z6896,Z1828,Z1828⟩,(R u124 Z3029 124)⟩,⟨⟨(R u39 Z316 39),Z5066,(R u39 Z316 39),(R u39 Z316 39)⟩,⟨Z1181,Z6186,Z1181,Z1181⟩,⟨(R u109 Z2116 109),Z7707,(R u109 Z2116 109),(R u109 Z2116 109)⟩,Z3575⟩,⟨⟨Z498,Z5425,Z498,Z498⟩,⟨Z1380,Z6450,Z1380,Z1380⟩,(R u45 Z2337 45),Z3878⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z5641 u126 126),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u96 (R u93 Z1528 93) 96),Z6654,(R u96 (R u93 Z1528 93) 96),(R u96 (R u93 Z1528 93) 96)⟩,(R u113 Z2602 113),Z4492⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4904,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1042,(R Z6016 u68 68),Z1042,Z1042⟩,⟨(R Z1867 u68 68),Z7204,(R Z1867 u68 68),(R Z1867 u68 68)⟩,(R u45 (R u29 Z3121 29) 45)⟩,⟨⟨Z353,(R (R Z5123 u56 56) u120 120),Z353,Z353⟩,⟨(R (R Z1250 u84 84) u120 120),Z6256,(R (R Z1250 u84 84) u120 120),(R (R Z1250 u84 84) u120 120)⟩,⟨(R Z2186 u108 108),Z7846,(R Z2186 u108 108),(R Z2186 u108 108)⟩,Z3647⟩,⟨⟨Z536,(R Z5476 u112 112),Z536,Z536⟩,⟨Z1409,Z6486,Z1409,Z1409⟩,(R u44 (R u16 Z2453 16) 44),(R (R Z4035 u56 56) u120 120)⟩,⟨⟨(R Z772 u80 80),(R (R (R Z5703 u56 56) u120 120) u126 126),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u93 Z1591 93),Z6694,(R u93 Z1591 93),(R u93 Z1591 93)⟩,Z2681,(R (R Z4659 u56 56) u120 120)⟩⟩,⟨⟨⟨Z244,Z4959,Z244,Z244⟩,⟨Z1117,Z6068,Z1117,Z1117⟩,⟨Z1948,Z7507,Z1948,Z1948⟩,Z3326⟩,⟨⟨(R u16 Z373 16),(R (R Z5179 u56 56) u120 120),(R u16 Z373 16),(R u16 Z373 16)⟩,⟨Z1316,Z6364,Z1316,Z1316⟩,(R u44 Z2243 44),Z3763⟩,⟨⟨Z558,(R Z5516 u112 112),Z558,Z558⟩,⟨(R u124 (R u96 Z1452 96) 124),Z6528,(R u124 (R u96 Z1452 96) 124),(R u124 (R u96 Z1452 96) 124)⟩,(R u113 Z2516 113),Z4152⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z5803 u56 56) u120 120),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6795 u68 68),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R (R Z2786 u120 120) u126 126),(R (R (R Z4719 u56 56) u120 120) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4778,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z979,(R (R (R (R Z5871 u56 56) u120 120) u126 126) u127 127),Z979,Z979⟩,⟨Z1800,(R Z6839 u68 68),Z1800,Z1800⟩,(R Z2970 u60 60)⟩,⟨⟨Z290,(R (R Z5038 u56 56) u120 120),Z290,Z290⟩,⟨Z1154,Z6134,Z1154,Z1154⟩,⟨Z2030,Z7582,Z2030,Z2030⟩,Z3465⟩,⟨⟨Z475,(R (R Z5281 u56 56) u120 120),Z475,Z475⟩,⟨Z1353,Z6418,Z1353,Z1353⟩,(R u109 Z2323 109),Z3854⟩,⟨⟨(R u44 (R u16 Z583 16) 44),(R (R (R Z5582 u56 56) u120 120) u126 126),(R u44 (R u16 Z583 16) 44),(R u44 (R u16 Z583 16) 44)⟩,⟨(R u93 Z1496 93),Z6588,(R u93 Z1496 93),(R u93 Z1496 93)⟩,(R u113 Z2558 113),(R (R Z4354 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4864 u56 56) u120 120),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u20 Z999 20),(R Z5988 u68 68),(R u20 Z999 20),(R u20 Z999 20)⟩,⟨(R u44 Z1832 44),Z6960,(R u44 Z1832 44),(R u44 Z1832 44)⟩,(R Z3051 u127 127)⟩,⟨⟨Z329,Z5093,Z329,Z329⟩,⟨Z1196,Z6200,Z1196,Z1196⟩,⟨(R u44 Z2138 44),Z7733,(R u44 Z2138 44),(R u44 Z2138 44)⟩,Z3594⟩,⟨⟨Z502,(R Z5438 u112 112),Z502,Z502⟩,⟨Z1384,Z6458,Z1384,Z1384⟩,(R u109 Z2364 109),Z3882⟩,⟨⟨Z671,(R (R (R Z5649 u56 56) u120 120) u127 127),Z671,Z671⟩,⟨(R u93 Z1534 93),Z6662,(R u93 Z1534 93),(R u93 Z1534 93)⟩,(R u113 Z2612 113),Z4556⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4916 u112 112),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u93 Z1077 93),(R Z6024 u68 68),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u45 (R u39 Z1873 39) 45),Z7267,(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,(R Z3181 u64 64)⟩,⟨⟨(R u16 Z358 16),(R (R Z5134 u56 56) u120 120),(R u16 Z358 16),(R u16 Z358 16)⟩,⟨(R u29 Z1261 29),Z6272,(R u29 Z1261 29),(R u29 Z1261 29)⟩,(R u44 Z2191 44),Z3675⟩,⟨⟨Z542,Z5488,Z542,Z542⟩,⟨Z1413,Z6498,Z1413,Z1413⟩,(R u49 Z2502 49),Z4067⟩,⟨⟨(R u16 Z779 16),Z5768,(R u16 Z779 16),(R u16 Z779 16)⟩,⟨(R u128 (R u96 Z1641 96) 128),(R Z6719 u68 68),(R u128 (R u96 Z1641 96) 128),(R u128 (R u96 Z1641 96) 128)⟩,Z2734,(R (R Z4679 u56 56) u120 120)⟩⟩,⟨⟨⟨Z263,Z4967,Z263,Z263⟩,⟨Z1121,Z6080,Z1121,Z1121⟩,⟨Z1966,Z7517,Z1966,Z1966⟩,Z3352⟩,⟨⟨Z395,(R (R (R Z5188 u56 56) u120 120) u126 126),Z395,Z395⟩,⟨Z1327,Z6372,Z1327,Z1327⟩,(R u44 Z2253 44),Z3773⟩,⟨⟨Z562,(R Z5527 u112 112),Z562,Z562⟩,⟨(R u29 Z1473 29),Z6540,(R u29 Z1473 29),(R u29 Z1473 29)⟩,(R u49 Z2523 49),(R (R Z4175 u56 56) u120 120)⟩,⟨⟨Z883,(R (R (R Z5812 u56 56) u120 120) u126 126),Z883,Z883⟩,⟨Z1734,(R Z6802 u68 68),Z1734,Z1734⟩,(R (R Z2835 u120 120) u127 127),Z4737⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4747 u56 56) u120 120),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z930 u84 84),(R (R Z5846 u112 112) u127 127),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1751,(R Z6812 u68 68),Z1751,Z1751⟩,Z2893⟩,⟨⟨Z275,Z4984,Z275,Z275⟩,⟨Z1135,Z6094,Z1135,Z1135⟩,⟨Z1974,Z7540,Z1974,Z1974⟩,Z3413⟩,⟨⟨Z406,Z5226,Z406,Z406⟩,⟨Z1333,Z6388,Z1333,Z1333⟩,(R u45 Z2312 45),Z3810⟩,⟨⟨(R u44 Z569 44),(R (R Z5555 u56 56) u120 120),(R u44 Z569 44),(R u44 Z569 44)⟩,⟨(R u93 Z1485 93),Z6554,(R u93 Z1485 93),(R u93 Z1485 93)⟩,(R u49 Z2528 49),(R (R Z4239 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4806,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z986 u84 84),(R Z5962 u68 68),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1818,(R Z6857 u68 68),Z1818,Z1818⟩,(R u124 Z2988 124)⟩,⟨⟨Z296,(R (R (R Z5047 u56 56) u112 112) u120 120),Z296,Z296⟩,⟨Z1171,Z6152,Z1171,Z1171⟩,⟨Z2069,Z7625,Z2069,Z2069⟩,Z3527⟩,⟨⟨Z488,(R Z5301 u126 126),Z488,Z488⟩,⟨Z1358,Z6430,Z1358,Z1358⟩,(R u45 Z2330 45),Z3866⟩,⟨⟨(R (R (R Z613 u68 68) u80 80) u108 108),Z5610,(R (R (R Z613 u68 68) u80 80) u108 108),(R (R (R Z613 u68 68) u80 80) u108 108)⟩,⟨(R u29 Z1505 29),Z6606,(R u29 Z1505 29),(R u29 Z1505 29)⟩,(R u49 Z2578 49),(R (R Z4407 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4887 u126 126),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u20 Z1004 20),(R Z5998 u68 68),(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨(R u44 Z1838 44),Z7011,(R u44 Z1838 44),(R u44 Z1838 44)⟩,(R u124 Z3087 124)⟩,⟨⟨Z343,(R Z5100 u126 126),Z343,Z343⟩,⟨Z1204,Z6218,Z1204,Z1204⟩,⟨Z2156,Z7773,Z2156,Z2156⟩,Z3633⟩,⟨⟨Z507,(R Z5449 u112 112),Z507,Z507⟩,⟨Z1391,Z6472,Z1391,Z1391⟩,(R u45 Z2386 45),Z3978⟩,⟨⟨(R Z719 u80 80),(R Z5675 u112 112),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u29 Z1567 29),Z6676,(R u29 Z1567 29),(R u29 Z1567 29)⟩,(R u113 Z2617 113),(R (R Z4605 u56 56) u120 120)⟩⟩,⟨⟨⟨Z163,Z4924,Z163,Z163⟩,⟨Z1095,Z6052,Z1095,Z1095⟩,⟨Z1936,Z7490,Z1936,Z1936⟩,Z3237⟩,⟨⟨Z366,Z5158,Z366,Z366⟩,⟨(R u93 Z1287 93),Z6350,(R u93 Z1287 93),(R u93 Z1287 93)⟩,Z2215,Z3726⟩,⟨⟨Z547,(R Z5497 u126 126),Z547,Z547⟩,⟨(R u96 Z1440 96),Z6512,(R u96 Z1440 96),(R u96 Z1440 96)⟩,(R u113 Z2509 113),(R (R Z4106 u56 56) u120 120)⟩,⟨⟨(R u16 Z788 16),(R (R (R Z5784 u56 56) u120 120) u126 126),(R u16 Z788 16),(R u16 Z788 16)⟩,⟨(R u96 (R Z1653 u80 80) 96),(R Z6743 u68 68),(R u96 (R Z1653 u80 80) 96),(R u96 (R Z1653 u80 80) 96)⟩,(R Z2757 u56 56),(R (R (R Z4694 u56 56) u112 112) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4758,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z934,(R (R (R Z5853 u56 56) u112 112) u120 120),Z934,Z934⟩,⟨Z1759,(R Z6821 u68 68),Z1759,Z1759⟩,(R u113 Z2933 113)⟩,⟨⟨Z282,(R Z4997 u112 112),Z282,Z282⟩,⟨Z1142,Z6118,Z1142,Z1142⟩,⟨(R u39 Z1984 39),Z7544,(R u39 Z1984 39),(R u39 Z1984 39)⟩,Z3430⟩,⟨⟨(R u65 Z446 65),(R (R Z5243 u56 56) u120 120),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1342,Z6404,Z1342,Z1342⟩,(R u109 Z2316 109),Z3817⟩,⟨⟨(R u44 Z575 44),(R (R Z5568 u56 56) u120 120),(R u44 Z575 44),(R u44 Z575 44)⟩,⟨(R u93 Z1489 93),Z6570,(R u93 Z1489 93),(R u93 Z1489 93)⟩,(R u113 Z2549 113),Z4322⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4822 u56 56) u120 120),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u20 Z992 20),(R Z5974 u68 68),(R u20 Z992 20),(R u20 Z992 20)⟩,⟨Z1825,(R Z6869 u68 68),Z1825,Z1825⟩,Z3018⟩,⟨⟨Z300,Z5058,Z300,Z300⟩,⟨Z1177,Z6162,Z1177,Z1177⟩,⟨(R (R (R Z2081 u103 103) u112 112) u120 120),Z7639,(R (R (R Z2081 u103 103) u112 112) u120 120),(R (R (R Z2081 u103 103) u112 112) u120 120)⟩,Z3551⟩,⟨⟨Z495,(R (R (R Z5309 u56 56) u120 120) u127 127),Z495,Z495⟩,⟨Z1368,Z6438,Z1368,Z1368⟩,(R u45 Z2334 45),Z3875⟩,⟨⟨(R (R (R Z617 u68 68) u80 80) u108 108),Z5632,(R (R (R Z617 u68 68) u80 80) u108 108),(R (R (R Z617 u68 68) u80 80) u108 108)⟩,⟨(R u29 Z1509 29),Z6616,(R u29 Z1509 29),(R u29 Z1509 29)⟩,(R u49 Z2588 49),(R (R Z4455 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z4897 u112 112) u127 127),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u20 Z1008 20),(R Z6010 u68 68),(R u20 Z1008 20),(R u20 Z1008 20)⟩,⟨Z1856,Z7149,Z1856,Z1856⟩,(R u128 (R u124 Z3096 124) 128)⟩,⟨⟨(R Z350 u103 103),Z5109,(R Z350 u103 103),(R Z350 u103 103)⟩,⟨Z1230,Z6250,Z1230,Z1230⟩,⟨(R Z2183 u108 108),Z7810,(R Z2183 u108 108),(R Z2183 u108 108)⟩,Z3641⟩,⟨⟨Z522,(R (R Z5469 u56 56) u120 120),Z522,Z522⟩,⟨Z1406,Z6480,Z1406,Z1406⟩,(R u45 Z2398 45),Z4028⟩,⟨⟨(R u16 Z729 16),(R Z5696 u126 126),(R u16 Z729 16),(R u16 Z729 16)⟩,⟨(R u96 (R u93 Z1581 93) 96),Z6684,(R u96 (R u93 Z1581 93) 96),(R u96 (R u93 Z1581 93) 96)⟩,(R u124 Z2662 124),Z4651⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4953,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1111,Z6062,Z1111,Z1111⟩,⟨Z1945,Z7501,Z1945,Z1945⟩,Z3320⟩,⟨⟨(R u16 Z370 16),Z5172,(R u16 Z370 16),(R u16 Z370 16)⟩,⟨Z1307,Z6358,Z1307,Z1307⟩,(R Z2239 u108 108),Z3735⟩,⟨⟨Z555,(R (R (R Z5504 u56 56) u120 120) u126 126),Z555,Z555⟩,⟨(R u124 (R u96 Z1446 96) 124),Z6520,(R u124 (R u96 Z1446 96) 124),(R u124 (R u96 Z1446 96) 124)⟩,(R u113 Z2513 113),Z4122⟩,⟨⟨(R (R u16 Z798 16) u32 32),(R (R Z5798 u56 56) u120 120),(R (R u16 Z798 16) u32 32),(R (R u16 Z798 16) u32 32)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6759 u68 68),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R Z2783 u120 120),(R (R (R Z4715 u56 56) u120 120) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4769,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z953,(R (R (R (R Z5864 u56 56) u112 112) u120 120) u126 126),Z953,Z953⟩,⟨Z1765,(R Z6833 u68 68),Z1765,Z1765⟩,Z2965⟩,⟨⟨Z287,(R (R Z5017 u56 56) u120 120),Z287,Z287⟩,⟨Z1146,Z6126,Z1146,Z1146⟩,⟨(R u39 Z1998 39),Z7567,(R u39 Z1998 39),(R u39 Z1998 39)⟩,Z3458⟩,⟨⟨Z466,Z5271,Z466,Z466⟩,⟨Z1348,Z6412,Z1348,Z1348⟩,(R u109 Z2320 109),Z3847⟩,⟨⟨(R u44 Z580 44),(R Z5576 u127 127),(R u44 Z580 44),(R u44 Z580 44)⟩,⟨(R u93 Z1493 93),Z6582,(R u93 Z1493 93),(R u93 Z1493 93)⟩,(R u113 Z2554 113),Z4346⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4842,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u20 Z996 20),(R Z5982 u68 68),(R u20 Z996 20),(R u20 Z996 20)⟩,⟨(R u44 Z1829 44),Z6906,(R u44 Z1829 44),(R u44 Z1829 44)⟩,(R u124 Z3033 124)⟩,⟨⟨(R u39 Z319 39),(R Z5068 u112 112),(R u39 Z319 39),(R u39 Z319 39)⟩,⟨Z1184,Z6190,Z1184,Z1184⟩,⟨(R u109 Z2121 109),Z7708,(R u109 Z2121 109),(R u109 Z2121 109)⟩,Z3589⟩,⟨⟨Z499,(R (R Z5427 u56 56) u120 120),Z499,Z499⟩,⟨Z1381,Z6452,Z1381,Z1381⟩,(R u45 Z2339 45),Z3879⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R (R Z5643 u56 56) u112 112) u120 120),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u96 (R u93 Z1529 93) 96),Z6656,(R u96 (R u93 Z1529 93) 96),(R u96 (R u93 Z1529 93) 96)⟩,(R u113 Z2603 113),(R (R Z4498 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4906,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u29 Z1044 29),(R Z6018 u68 68),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R (R Z1868 u68 68) u108 108),Z7207,(R (R Z1868 u68 68) u108 108),(R (R Z1868 u68 68) u108 108)⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨Z354,Z5129,Z354,Z354⟩,⟨Z1254,Z6258,Z1254,Z1254⟩,Z2187,Z3649⟩,⟨⟨Z537,(R (R Z5477 u56 56) u120 120),Z537,Z537⟩,⟨Z1410,Z6488,Z1410,Z1410⟩,(R u49 Z2490 49),(R (R Z4036 u56 56) u120 120)⟩,⟨⟨(R Z773 u80 80),(R (R (R Z5704 u56 56) u120 120) u127 127),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u93 Z1593 93),Z6696,(R u93 Z1593 93),(R u93 Z1593 93)⟩,(R u49 Z2682 49),(R (R Z4660 u56 56) u120 120)⟩⟩,⟨⟨⟨Z247,Z4960,Z247,Z247⟩,⟨Z1118,Z6070,Z1118,Z1118⟩,⟨Z1950,Z7512,Z1950,Z1950⟩,Z3335⟩,⟨⟨Z382,(R Z5181 u126 126),Z382,Z382⟩,⟨Z1317,Z6366,Z1317,Z1317⟩,(R u44 Z2246 44),Z3765⟩,⟨⟨Z559,(R (R Z5517 u56 56) u120 120),Z559,Z559⟩,⟨(R u124 Z1455 124),Z6534,(R u124 Z1455 124),(R u124 Z1455 124)⟩,(R u113 Z2517 113),Z4168⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5806 u127 127),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6798 u68 68),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,Z2787,(R (R (R Z4720 u56 56) u120 120) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4779 u112 112),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z980,(R Z5954 u68 68),Z980,Z980⟩,⟨(R Z1813 u103 103),(R Z6840 u68 68),(R Z1813 u103 103),(R Z1813 u103 103)⟩,(R Z2972 u60 60)⟩,⟨⟨Z291,(R Z5040 u126 126),Z291,Z291⟩,⟨Z1155,Z6136,Z1155,Z1155⟩,⟨(R u39 Z2032 39),Z7583,(R u39 Z2032 39),(R u39 Z2032 39)⟩,Z3470⟩,⟨⟨Z478,(R Z5283 u126 126),Z478,Z478⟩,⟨Z1354,Z6420,Z1354,Z1354⟩,(R u109 Z2324 109),Z3855⟩,⟨⟨(R u44 (R u16 Z584 16) 44),(R (R (R Z5583 u56 56) u120 120) u127 127),(R u44 (R u16 Z584 16) 44),(R u44 (R u16 Z584 16) 44)⟩,⟨(R u93 Z1497 93),Z6590,(R u93 Z1497 93),(R u93 Z1497 93)⟩,Z2574,(R (R Z4355 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4869,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u20 Z1000 20),(R Z5990 u68 68),(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨(R u44 Z1833 44),Z6965,(R u44 Z1833 44),(R u44 Z1833 44)⟩,(R u128 (R u124 Z3079 124) 128)⟩,⟨⟨Z331,Z5095,Z331,Z331⟩,⟨Z1198,Z6204,Z1198,Z1198⟩,⟨(R u44 Z2139 44),Z7735,(R u44 Z2139 44),(R u44 Z2139 44)⟩,Z3596⟩,⟨⟨Z503,(R (R Z5439 u56 56) u120 120),Z503,Z503⟩,⟨Z1385,Z6460,Z1385,Z1385⟩,Z2382,Z3883⟩,⟨⟨(R u16 Z682 16),Z5666,(R u16 Z682 16),(R u16 Z682 16)⟩,⟨Z1553,Z6664,Z1553,Z1553⟩,(R u113 Z2613 113),(R Z4572 u112 112)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4917 u56 56) u120 120),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u93 Z1082 93),Z6030,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u109 Z1905 109),Z7285,(R u109 Z1905 109),(R u109 Z1905 109)⟩,(R Z3182 u64 64)⟩,⟨⟨Z359,(R Z5136 u126 126),Z359,Z359⟩,⟨(R u29 Z1266 29),Z6274,(R u29 Z1266 29),(R u29 Z1266 29)⟩,(R u44 Z2197 44),Z3677⟩,⟨⟨Z543,(R Z5489 u112 112),Z543,Z543⟩,⟨(R u20 Z1415 20),Z6500,(R u20 Z1415 20),(R u20 Z1415 20)⟩,(R u49 Z2505 49),Z4075⟩,⟨⟨(R u16 Z781 16),(R Z5769 u112 112),(R u16 Z781 16),(R u16 Z781 16)⟩,⟨(R u96 Z1643 96),(R Z6720 u68 68),(R u96 Z1643 96),(R u96 Z1643 96)⟩,Z2742,(R (R Z4680 u56 56) u120 120)⟩⟩,⟨⟨⟨Z264,Z4970,Z264,Z264⟩,⟨Z1122,Z6082,Z1122,Z1122⟩,⟨Z1969,Z7518,Z1969,Z1969⟩,Z3355⟩,⟨⟨(R (R Z400 u68 68) u80 80),(R (R (R Z5189 u56 56) u120 120) u127 127),(R (R Z400 u68 68) u80 80),(R (R Z400 u68 68) u80 80)⟩,⟨Z1328,Z6378,Z1328,Z1328⟩,(R u44 Z2255 44),Z3793⟩,⟨⟨Z563,(R (R Z5528 u56 56) u120 120),Z563,Z563⟩,⟨(R u29 Z1474 29),Z6546,(R u29 Z1474 29),(R u29 Z1474 29)⟩,(R u49 Z2524 49),(R (R Z4176 u56 56) u120 120)⟩,⟨⟨(R u20 Z894 20),(R (R (R Z5813 u56 56) u120 120) u127 127),(R u20 Z894 20),(R u20 Z894 20)⟩,⟨Z1735,(R Z6806 u68 68),Z1735,Z1735⟩,(R (R Z2836 u103 103) u120 120),Z4738⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4751,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z931 u84 84),(R (R (R Z5848 u56 56) u120 120) u126 126),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1753,(R Z6813 u68 68),Z1753,Z1753⟩,(R u49 Z2895 49)⟩,⟨⟨Z276,(R (R Z4987 u56 56) u120 120),Z276,Z276⟩,⟨Z1137,Z6096,Z1137,Z1137⟩,⟨Z1975,Z7541,Z1975,Z1975⟩,Z3417⟩,⟨⟨(R u1 Z408 1),(R (R Z5231 u56 56) u120 120),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1335,Z6392,Z1335,Z1335⟩,(R u109 Z2313 109),Z3813⟩,⟨⟨(R u16 Z570 16),(R Z5557 u126 126),(R u16 Z570 16),(R u16 Z570 16)⟩,⟨(R u93 Z1486 93),Z6556,(R u93 Z1486 93),(R u93 Z1486 93)⟩,(R u49 Z2529 49),(R (R Z4240 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4809 u56 56) u120 120),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z988,(R Z5964 u68 68),Z988,Z988⟩,⟨(R u44 Z1820 44),(R Z6858 u68 68),(R u44 Z1820 44),(R u44 Z1820 44)⟩,Z2992⟩,⟨⟨Z297,(R (R Z5050 u112 112) u127 127),Z297,Z297⟩,⟨Z1172,Z6154,Z1172,Z1172⟩,⟨(R (R (R Z2077 u103 103) u112 112) u120 120),Z7628,(R (R (R Z2077 u103 103) u112 112) u120 120),(R (R (R Z2077 u103 103) u112 112) u120 120)⟩,Z3528⟩,⟨⟨Z489,(R (R (R Z5303 u56 56) u112 112) u120 120),Z489,Z489⟩,⟨Z1359,Z6432,Z1359,Z1359⟩,(R u45 Z2331 45),Z3868⟩,⟨⟨(R (R Z614 u80 80) u108 108),(R (R Z5613 u56 56) u120 120),(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨(R u29 Z1506 29),Z6608,(R u29 Z1506 29),(R u29 Z1506 29)⟩,(R u49 Z2579 49),(R (R Z4408 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4888 u127 127),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u20 Z1005 20),(R Z6000 u68 68),(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨Z1845,Z7029,Z1845,Z1845⟩,(R u128 (R u124 Z3089 124) 128)⟩,⟨⟨Z347,Z5103,Z347,Z347⟩,⟨(R u20 Z1207 20),Z6238,(R u20 Z1207 20),(R u20 Z1207 20)⟩,⟨Z2161,Z7787,Z2161,Z2161⟩,Z3635⟩,⟨⟨Z509,(R (R Z5450 u56 56) u120 120),Z509,Z509⟩,⟨Z1394,Z6474,Z1394,Z1394⟩,(R u45 Z2394 45),Z3982⟩,⟨⟨(R Z720 u80 80),(R (R Z5676 u56 56) u120 120),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u29 Z1568 29),Z6678,(R u29 Z1568 29),(R u29 Z1568 29)⟩,Z2626,(R (R Z4608 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z195 1),(R Z4932 u112 112),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1105,Z6054,Z1105,Z1105⟩,⟨Z1937,Z7493,Z1937,Z1937⟩,Z3317⟩,⟨⟨(R u16 Z367 16),Z5159,(R u16 Z367 16),(R u16 Z367 16)⟩,⟨(R u93 Z1292 93),Z6352,(R u93 Z1292 93),(R u93 Z1292 93)⟩,(R Z2236 u108 108),Z3729⟩,⟨⟨Z548,(R Z5498 u127 127),Z548,Z548⟩,⟨Z1442,Z6514,Z1442,Z1442⟩,(R u113 Z2510 113),(R (R Z4107 u56 56) u120 120)⟩,⟨⟨(R u16 Z790 16),(R (R (R Z5785 u56 56) u120 120) u127 127),(R u16 Z790 16),(R u16 Z790 16)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z6751 u68 68),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,Z2770,(R (R (R Z4695 u56 56) u112 112) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4763 u112 112),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z936,(R (R (R Z5858 u56 56) u120 120) u126 126),Z936,Z936⟩,⟨Z1761,(R Z6823 u68 68),Z1761,Z1761⟩,(R u113 Z2934 113)⟩,⟨⟨Z284,(R (R Z4998 u56 56) u120 120),Z284,Z284⟩,⟨Z1143,Z6120,Z1143,Z1143⟩,⟨(R u39 Z1987 39),Z7552,(R u39 Z1987 39),(R u39 Z1987 39)⟩,Z3451⟩,⟨⟨Z455,(R Z5245 u126 126),Z455,Z455⟩,⟨Z1344,Z6406,Z1344,Z1344⟩,(R u109 Z2317 109),Z3823⟩,⟨⟨(R u16 Z576 16),(R Z5570 u126 126),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R u93 Z1490 93),Z6572,(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R u113 Z2551 113),Z4333⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4831,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u20 Z993 20),(R Z5976 u68 68),(R u20 Z993 20),(R u20 Z993 20)⟩,⟨(R u44 Z1826 44),(R Z6871 u68 68),(R u44 Z1826 44),(R u44 Z1826 44)⟩,(R Z3023 u60 60)⟩,⟨⟨Z308,Z5059,Z308,Z308⟩,⟨Z1179,Z6182,Z1179,Z1179⟩,⟨(R u45 Z2084 45),Z7663,(R u45 Z2084 45),(R u45 Z2084 45)⟩,Z3564⟩,⟨⟨Z496,(R (R Z5312 u126 126) u127 127),Z496,Z496⟩,⟨Z1369,Z6440,Z1369,Z1369⟩,(R u45 Z2335 45),Z3876⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z5634 u56 56) u120 120),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1510 29),Z6620,(R u29 Z1510 29),(R u29 Z1510 29)⟩,(R u49 Z2589 49),(R (R Z4456 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R (R Z4899 u56 56) u120 120) u126 126),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u20 Z1009 20),(R Z6012 u68 68),(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨(R Z1865 u108 108),Z7163,(R Z1865 u108 108),(R Z1865 u108 108)⟩,(R u124 (R Z3102 u108 108) 124)⟩,⟨⟨(R Z351 u103 103),(R (R Z5111 u56 56) u120 120),(R Z351 u103 103),(R Z351 u103 103)⟩,⟨(R u96 Z1235 96),Z6252,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R Z2184 u108 108),Z7835,(R Z2184 u108 108),(R Z2184 u108 108)⟩,Z3642⟩,⟨⟨Z531,Z5474,Z531,Z531⟩,⟨Z1407,Z6482,Z1407,Z1407⟩,(R u109 Z2421 109),(R Z4030 u112 112)⟩,⟨⟨Z750,(R (R (R Z5698 u56 56) u112 112) u120 120),Z750,Z750⟩,⟨(R u96 (R u93 Z1582 93) 96),Z6690,(R u96 (R u93 Z1582 93) 96),(R u96 (R u93 Z1582 93) 96)⟩,(R u124 Z2668 124),Z4652⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4954,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1114,Z6064,Z1114,Z1114⟩,⟨Z1946,Z7504,Z1946,Z1946⟩,Z3324⟩,⟨⟨(R u16 Z371 16),(R Z5173 u112 112),(R u16 Z371 16),(R u16 Z371 16)⟩,⟨Z1311,Z6360,Z1311,Z1311⟩,(R Z2240 u108 108),Z3739⟩,⟨⟨Z556,(R (R (R Z5505 u56 56) u120 120) u127 127),Z556,Z556⟩,⟨(R u124 Z1449 124),Z6522,(R u124 Z1449 124),(R u124 Z1449 124)⟩,(R u113 Z2514 113),Z4124⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5800 u126 126),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6793 u68 68),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R (R Z2784 u120 120) u126 126),(R (R (R Z4716 u56 56) u120 120) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4770,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z954,(R (R (R (R Z5865 u56 56) u112 112) u120 120) u127 127),Z954,Z954⟩,⟨Z1789,(R Z6834 u68 68),Z1789,Z1789⟩,(R Z2967 u60 60)⟩,⟨⟨Z288,Z5022,Z288,Z288⟩,⟨Z1147,Z6130,Z1147,Z1147⟩,⟨(R u39 Z2001 39),Z7572,(R u39 Z2001 39),(R u39 Z2001 39)⟩,Z3460⟩,⟨⟨Z471,(R (R Z5273 u56 56) u120 120),Z471,Z471⟩,⟨Z1349,Z6414,Z1349,Z1349⟩,(R u109 Z2321 109),Z3848⟩,⟨⟨(R u44 Z581 44),(R (R (R Z5577 u56 56) u112 112) u120 120),(R u44 Z581 44),(R u44 Z581 44)⟩,⟨(R u93 Z1494 93),Z6584,(R u93 Z1494 93),(R u93 Z1494 93)⟩,(R u113 Z2555 113),Z4348⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4844 u112 112),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u20 Z997 20),(R Z5984 u68 68),(R u20 Z997 20),(R u20 Z997 20)⟩,⟨Z1830,Z6911,Z1830,Z1830⟩,(R u124 Z3034 124)⟩,⟨⟨(R u39 Z320 39),(R (R Z5069 u56 56) u120 120),(R u39 Z320 39),(R u39 Z320 39)⟩,⟨Z1193,Z6192,Z1193,Z1193⟩,⟨(R u109 Z2122 109),Z7718,(R u109 Z2122 109),(R u109 Z2122 109)⟩,Z3591⟩,⟨⟨Z500,Z5436,Z500,Z500⟩,⟨Z1382,Z6454,Z1382,Z1382⟩,(R u109 Z2360 109),Z3880⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z5646 u112 112) u127 127),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1531 93),Z6658,(R u93 Z1531 93),(R u93 Z1531 93)⟩,(R u113 Z2604 113),(R (R Z4500 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4908,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u93 Z1070 93),(R Z6020 u68 68),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R (R Z1869 u68 68) u108 108),Z7243,(R (R Z1869 u68 68) u108 108),(R (R Z1869 u68 68) u108 108)⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨(R u16 Z355 16),Z5131,(R u16 Z355 16),(R u16 Z355 16)⟩,⟨(R u29 Z1255 29),Z6264,(R u29 Z1255 29),(R u29 Z1255 29)⟩,(R Z2188 u108 108),Z3651⟩,⟨⟨Z539,(R Z5479 u126 126),Z539,Z539⟩,⟨Z1411,Z6494,Z1411,Z1411⟩,(R u49 Z2492 49),Z4052⟩,⟨⟨(R Z774 u80 80),Z5754,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u96 Z1637 96),Z6702,(R u96 Z1637 96),(R u96 Z1637 96)⟩,(R u113 Z2708 113),(R Z4671 u127 127)⟩⟩,⟨⟨⟨Z255,(R Z4961 u112 112),Z255,Z255⟩,⟨Z1119,Z6072,Z1119,Z1119⟩,⟨Z1962,Z7514,Z1962,Z1962⟩,Z3337⟩,⟨⟨Z383,(R Z5182 u127 127),Z383,Z383⟩,⟨Z1322,Z6368,Z1322,Z1322⟩,(R u44 Z2247 44),Z3767⟩,⟨⟨Z560,Z5523,Z560,Z560⟩,⟨(R u124 (R u96 Z1458 96) 124),Z6536,(R u124 (R u96 Z1458 96) 124),(R u124 (R u96 Z1458 96) 124)⟩,(R u113 Z2518 113),(R Z4170 u112 112)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R (R Z5807 u56 56) u112 112) u120 120),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1712,(R Z6800 u68 68),Z1712,Z1712⟩,(R u39 Z2807 39),Z4733⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z4780 u56 56) u120 120),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z983 u84 84),(R Z5956 u68 68),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R Z1814 u103 103),(R Z6842 u68 68),(R Z1814 u103 103),(R Z1814 u103 103)⟩,(R u124 Z2976 124)⟩,⟨⟨Z293,(R Z5042 u112 112),Z293,Z293⟩,⟨Z1158,Z6146,Z1158,Z1158⟩,⟨(R u39 Z2034 39),Z7584,(R u39 Z2034 39),(R u39 Z2034 39)⟩,Z3491⟩,⟨⟨Z482,(R (R Z5294 u56 56) u120 120),Z482,Z482⟩,⟨Z1355,Z6426,Z1355,Z1355⟩,(R u109 Z2325 109),Z3856⟩,⟨⟨(R u44 Z585 44),(R (R Z5586 u126 126) u127 127),(R u44 Z585 44),(R u44 Z585 44)⟩,⟨(R u93 Z1498 93),Z6592,(R u93 Z1498 93),(R u93 Z1498 93)⟩,Z2575,(R (R Z4356 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4872 u56 56) u120 120),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u20 Z1001 20),(R Z5992 u68 68),(R u20 Z1001 20),(R u20 Z1001 20)⟩,⟨Z1834,Z6974,Z1834,Z1834⟩,(R u124 Z3080 124)⟩,⟨⟨Z332,Z5096,Z332,Z332⟩,⟨Z1200,Z6210,Z1200,Z1200⟩,⟨(R u44 Z2150 44),Z7742,(R u44 Z2150 44),(R u44 Z2150 44)⟩,Z3613⟩,⟨⟨Z504,Z5445,Z504,Z504⟩,⟨Z1386,Z6462,Z1386,Z1386⟩,(R u45 Z2383 45),Z3884⟩,⟨⟨Z696,(R (R Z5668 u56 56) u120 120),Z696,Z696⟩,⟨(R u29 Z1564 29),Z6666,(R u29 Z1564 29),(R u29 Z1564 29)⟩,(R u113 Z2614 113),(R (R Z4576 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4919 u126 126),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u93 Z1083 93),Z6034,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u109 Z1906 109),Z7312,(R u109 Z1906 109),(R u109 Z1906 109)⟩,Z3183⟩,⟨⟨(R u16 Z362 16),(R Z5137 u127 127),(R u16 Z362 16),(R u16 Z362 16)⟩,⟨(R u29 Z1267 29),Z6276,(R u29 Z1267 29),(R u29 Z1267 29)⟩,(R u44 Z2198 44),Z3684⟩,⟨⟨Z544,(R (R Z5490 u56 56) u120 120),Z544,Z544⟩,⟨Z1416,Z6502,Z1416,Z1416⟩,(R u113 Z2506 113),Z4084⟩,⟨⟨(R u16 Z782 16),(R (R Z5770 u56 56) u120 120),(R u16 Z782 16),(R u16 Z782 16)⟩,⟨(R u128 (R u96 Z1645 96) 128),(R Z6723 u68 68),(R u128 (R u96 Z1645 96) 128),(R u128 (R u96 Z1645 96) 128)⟩,Z2743,(R Z4691 u127 127)⟩⟩,⟨⟨⟨Z267,(R Z4974 u112 112),Z267,Z267⟩,⟨Z1132,Z6084,Z1132,Z1132⟩,⟨Z1971,Z7519,Z1971,Z1971⟩,Z3359⟩,⟨⟨(R Z403 u80 80),Z5213,(R Z403 u80 80),(R Z403 u80 80)⟩,⟨Z1329,Z6380,Z1329,Z1329⟩,(R u44 Z2260 44),Z3794⟩,⟨⟨Z564,Z5544,Z564,Z564⟩,⟨(R u29 Z1477 29),Z6548,(R u29 Z1477 29),(R u29 Z1477 29)⟩,(R u49 Z2525 49),Z4194⟩,⟨⟨Z908,(R (R Z5839 u56 56) u120 120),Z908,Z908⟩,⟨Z1736,(R Z6807 u68 68),Z1736,Z1736⟩,(R (R (R Z2837 u103 103) u120 120) u127 127),Z4742⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22886 ok22886)
