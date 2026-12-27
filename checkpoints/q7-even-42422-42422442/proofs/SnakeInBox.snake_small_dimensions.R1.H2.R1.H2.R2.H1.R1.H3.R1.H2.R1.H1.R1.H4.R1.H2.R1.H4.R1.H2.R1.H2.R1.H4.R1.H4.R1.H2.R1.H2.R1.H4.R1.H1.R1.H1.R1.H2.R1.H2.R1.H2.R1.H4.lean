import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
private def s29679 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 100066497314844) (lf 57349) (lf 57349)) (node (lf 1400875) (lf 8265105202209998159902) (lf 1400875) (lf 1400875)) (node (lf 129757137633420) (lf 138005219033168) (lf 129757137633420) (lf 129757137633420)) (lf 135805928128694)) (node (node (lf 110512261111943) (lf 100065222246416) (lf 110512261111943) (lf 110512261111943)) (node (lf 8929043885775664726162) (lf 9371954891426951331886) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1108004270019068054) (lf 8707908112678497615880) (lf 1108004270019068054) (lf 1108004270019068054)) (lf 3260675)) (node (node (lf 117110136283283) (lf 105563719991326) (lf 117110136283283) (lf 117110136283283)) (node (lf 106115288719541) (lf 738675560435449868) (lf 106115288719541) (lf 106115288719541)) (node (lf 1925349) (lf 6789149506826970382372) (lf 1925349) (lf 1925349)) (lf 3350935)) (node (node (lf 99517413531813) (lf 139650862661696) (lf 99517413531813) (lf 99517413531813)) (node (lf 17114325175) (lf 972867689868099620) (lf 17114325175) (lf 17114325175)) (node (lf 16175177901) (lf 1153055657374416952) (lf 16175177901) (lf 16175177901)) (lf 3441021))) (node (node (node (lf 1335435) (lf 819747502097350696) (lf 1335435) (lf 1335435)) (node (lf 130303739125925) (lf 6715425583125804515368) (lf 130303739125925) (lf 130303739125925)) (node (lf 14430134419) (lf 140753058881640) (lf 14430134419) (lf 14430134419)) (lf 1693417238545760312)) (node (node (lf 24740957888523) (lf 7084306408210998558736) (lf 24740957888523) (lf 24740957888523)) (node (lf 103916265447573) (lf 8855337975369133785142) (lf 103916265447573) (lf 103916265447573)) (node (lf 119311374647496) (lf 972854491232206860) (lf 119311374647496) (lf 119311374647496)) (lf 3178765)) (node (node (lf 118209782145171) (lf 123156577386536) (lf 118209782145171) (lf 118209782145171)) (node (lf 1548443) (lf 85222217662478) (lf 1548443) (lf 1548443)) (node (lf 7852564517) (lf 7969876235535350530084) (lf 7852564517) (lf 7852564517)) (lf 3457353)) (node (node (lf 88858040197222780681601030) (lf 131956428636256) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 11953868501719538221060) (lf 137999850012710) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 1974385) (lf 140751984590928) (lf 1974385) (lf 1974385)) (lf 819744752043212816))) (node (node (node (lf 10000343173) (lf 819750800632234030) (lf 10000343173) (lf 10000343173)) (node (lf 104465350082726) (lf 9371909852132142661672) (lf 104465350082726) (lf 104465350082726)) (node (lf 134705007239381) (lf 1044909887320080392) (lf 134705007239381) (lf 134705007239381)) (lf 9445872513900345131228)) (node (node (lf 81604190059559036492267526) (lf 7379517363785671557136) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 65424767508503) (lf 9371954913417183887446) (lf 65424767508503) (lf 65424767508503)) (node (lf 8389369941) (lf 107757508788238) (lf 8389369941) (lf 8389369941)) (lf 3375389)) (node (node (lf 10478020865789331144716) (lf 100067235512366) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 4362575901) (lf 138005084798990) (lf 4362575901) (lf 4362575901)) (node (lf 1612353544764842022) (lf 8707908128071660404772) (lf 1612353544764842022) (lf 1612353544764842022)) (lf 3391835)) (node (node (lf 57727112241189) (lf 1135001672419213340) (lf 57727112241189) (lf 57727112241189)) (node (lf 1646665) (lf 138001057972280) (lf 1646665) (lf 1646665)) (node (lf 2007157) (lf 9076897090125446414440) (lf 2007157) (lf 2007157)) (lf 11677491246))) (node (node (node (lf 10134560903) (lf 1080969471201927232) (lf 10134560903) (lf 10134560903)) (node (lf 7583670289) (lf 9371846803936382615596) (lf 7583670289) (lf 7583670289)) (node (lf 48934106587159) (lf 7969822176946659196936) (lf 48934106587159) (lf 48934106587159)) (lf 141304358904001)) (node (node (lf 9731932296) (lf 11677319196) (lf 9731932296) (lf 9731932296)) (node (lf 9076653869361651925142) (lf 137997836746760) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 53332555800657) (lf 1153040261795479572) (lf 53332555800657) (lf 53332555800657)) (lf 3211559)) (node (node (lf 15033680016) (lf 138550545711156) (lf 15033680016) (lf 15033680016)) (node (lf 4362592311) (lf 140747891441684) (lf 4362592311) (lf 4362592311)) (node (lf 15906726059) (lf 1153029269094957112) (lf 15906726059) (lf 15906726059)) (lf 3342697)) (node (node (lf 57728185999369) (lf 1135024762163740700) (lf 57728185999369) (lf 57728185999369)) (node (lf 15638143177) (lf 1098986071620747332) (lf 15638143177) (lf 15638143177)) (lf 1135041812513849524) (lf 14362632278)))) (node (node (node (node (lf 90119) (lf 139648916504604) (lf 90119) (lf 90119)) (node (lf 15772000427) (lf 6420241649148895789096) (lf 15772000427) (lf 15772000427)) (node (lf 62128917192721) (lf 1130531064315183192) (lf 62128917192721) (lf 62128917192721)) (lf 7986913337)) (node (node (lf 110512261177481) (lf 117657408552976) (lf 110512261177481) (lf 110512261177481)) (node (lf 64324987412501) (lf 7822284277342989189172) (lf 64324987412501) (lf 64324987412501)) (node (lf 53332287348809) (lf 76971182768140) (lf 53332287348809) (lf 53332287348809)) (lf 3375365)) (node (node (lf 116560313360530) (lf 123155906297886) (lf 116560313360530) (lf 116560313360530)) (node (lf 105565532897460) (lf 882790748511567884) (lf 105565532897460) (lf 105565532897460)) (node (lf 1925283) (lf 8560036937906308562980) (lf 1925283) (lf 1925283)) (lf 3473729)) (node (node (lf 125906229469349) (lf 131954818023496) (lf 125906229469349) (lf 125906229469349)) (node (lf 1581121) (lf 1062939682415673380) (lf 1581121) (lf 1581121)) (node (lf 9298240007368016167084) (lf 1062957271447371844) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 3383707))) (node (node (node (lf 872488965) (lf 1134999476013858856) (lf 872488965) (lf 872488965)) (node (lf 846771849111306380) (lf 9297969753449839362088) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 64327403610181) (lf 140754334613612) (lf 64327403610181) (lf 64327403610181)) (lf 2089211)) (node (node (lf 9887652997286160605194) (lf 6420241635954756255760) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 134702591025301) (lf 7896161332227578953792) (lf 134702591025301) (lf 134702591025301)) (node (lf 761939) (lf 972858889278226446) (lf 761939) (lf 761939)) (lf 3326221)) (node (node (lf 118209782145159) (lf 95669054717996) (lf 118209782145159) (lf 118209782145159)) (node (lf 1564827) (lf 138001057775630) (lf 1564827) (lf 1564827)) (node (lf 15638241477) (lf 9076680879959936892964) (lf 15638241477) (lf 15638241477)) (lf 3211601)) (node (node (lf 100617059377319) (lf 139654083887216) (lf 100617059377319) (lf 100617059377319)) (node (lf 14295834821) (lf 1130531060959739942) (lf 14295834821) (lf 14295834821)) (node (lf 7584161873) (lf 1099008059235991632) (lf 7584161873) (lf 7584161873)) (lf 1080943082922860560))) (node (node (node (lf 11074117765) (lf 1135002774548742190) (lf 11074117765) (lf 11074117765)) (node (lf 7583686701) (lf 7084333445201925619756) (lf 7583686701) (lf 7583686701)) (node (lf 134704738771093) (lf 6125057697579801018376) (lf 134704738771093) (lf 134704738771093)) (lf 9335178535360133824700)) (node (node (lf 9961448981879765196806) (lf 7822320286348798918672) (lf 9961448981879765196806) (lf 9961448981879765196806)) (node (lf 93696104703966975552176150) (lf 85221278072840) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1843421) (lf 17180524558) (lf 1843421) (lf 1843421)) (lf 3522845)) (node (node (lf 85837127663780156267462668) (lf 117659421818926) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 8389107765) (lf 17181925390) (lf 8389107765) (lf 8389107765)) (node (lf 62129453998121) (lf 1153055656032239652) (lf 62129453998121) (lf 62129453998121)) (lf 3318163)) (node (node (lf 31338833174537) (lf 900818886352863260) (lf 31338833174537) (lf 31338833174537)) (node (lf 57730333745221) (lf 1130531062167699512) (lf 57730333745221) (lf 57730333745221)) (lf 7852433461) (lf 12214255651))) (node (node (node (lf 1237127) (lf 1135024762163740739) (lf 1237127) (lf 1237127)) (node (lf 7583834129) (lf 9371909854331165917228) (lf 7583834129) (lf 7583834129)) (node (lf 12617996333166656897046) (lf 7969876220142187741192) (lf 12617996333166656897046) (lf 12617996333166656897046)) (lf 141304224555201)) (node (node (lf 14161191059) (lf 13422362652) (lf 14161191059) (lf 14161191059)) (node (lf 1515577) (lf 1130531058946473992) (lf 1515577) (lf 1515577)) (node (lf 1585320401323098192) (lf 1153055654958497812) (lf 1585320401323098192) (lf 1585320401323098192)) (lf 3326247)) (node (node (lf 319523) (lf 116560447045686) (lf 319523) (lf 319523)) (node (lf 4228309039) (lf 1044920335768289302) (lf 4228309039) (lf 4228309039)) (node (lf 68727060930661) (lf 1098979471933440056) (lf 68727060930661) (lf 68727060930661)) (lf 3309941)) (node (node (lf 101716168335497) (lf 6641584558137745408030) (lf 101716168335497) (lf 101716168335497)) (node (lf 119310502109321) (lf 140750642962500) (lf 119310502109321) (lf 119310502109321)) (lf 2023543) (lf 15033172035)))) (node (node (node (node (lf 77978150488493595035746308) (lf 963857187447791646) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1417261) (lf 6715398561528040243240) (lf 1417261) (lf 1417261)) (node (lf 12396716473473078722576) (lf 1130538760896692312) (lf 12396716473473078722576) (lf 12396716473473078722576)) (lf 7852597337)) (node (node (lf 900812293645844612) (lf 139647641436176) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 64324987297813) (lf 8265096207105371308084) (lf 64324987297813) (lf 64324987297813)) (node (lf 6510288981) (lf 6789140486433576091660) (lf 6510288981) (lf 6510288981)) (lf 3547567)) (node (node (lf 47830836371475) (lf 94569274638376) (lf 47830836371475) (lf 47830836371475)) (node (lf 516157) (lf 1044920335097200652) (lf 516157) (lf 516157)) (node (lf 7315726437) (lf 7231952429390097743908) (lf 7315726437) (lf 7315726437)) (lf 3178821)) (node (node (lf 6641602578041397330052) (lf 123159530176596) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 17248559293) (lf 1107975678689460260) (lf 17248559293) (lf 17248559293)) (node (lf 2089201) (lf 8560262135479863541828) (lf 2089201) (lf 2089201)) (lf 3539327))) (node (node (node (lf 1409392645) (lf 810742501865848876) (lf 1409392645) (lf 1409392645)) (node (lf 8707709974640019669132) (lf 8855256902879259574312) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 102762974726248130400632900) (lf 140754334695542) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 14020088513050675347548)) (node (node (lf 11610988683) (lf 7084333429808762830864) (lf 11610988683) (lf 11610988683)) (node (lf 9002857885867424759972) (lf 9298113886230101524552) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 2056413) (lf 90165322481678) (lf 2056413) (lf 2056413)) (lf 3293455)) (node (node (lf 963870385950048390) (lf 109962706092076) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 2056371) (lf 16844980238) (lf 2056371) (lf 2056371)) (node (lf 15906676901) (lf 1062939679261327396) (lf 15906676901) (lf 15906676901)) (lf 3424597)) (node (node (lf 6715398561535624495238) (lf 1008893184392282140) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 15369674949) (lf 1130537658029604902) (lf 15369674949) (lf 15369674949)) (node (lf 141303419347177) (lf 8707908156658962727000) (lf 141303419347177) (lf 141303419347177)) (lf 10940039198))) (node (node (node (lf 13221798021) (lf 1144013272338382900) (lf 13221798021) (lf 13221798021)) (node (lf 4362461201) (lf 7822239236948668891180) (lf 4362461201) (lf 4362461201)) (node (lf 134704470204565) (lf 1153011673687425032) (lf 134704470204565) (lf 134704470204565)) (lf 14093884496544902398014)) (node (node (lf 44531361898509) (lf 7896161305839299887120) (lf 44531361898509) (lf 44531361898509)) (node (lf 135802505339063) (lf 738675560167014408) (lf 135802505339063) (lf 135802505339063)) (node (lf 2072797) (lf 6789140490831622602772) (lf 2072797) (lf 2072797)) (lf 3490079)) (node (node (lf 10551960982613777399822) (lf 139649654702126) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 12953559221) (lf 747682760227078164) (lf 12953559221) (lf 12953559221)) (node (lf 128108474212521) (lf 972868784883367974) (lf 128108474212521) (lf 128108474212521)) (lf 3490145)) (node (node (lf 2751766537) (lf 954868679756480540) (lf 2751766537) (lf 2751766537)) (node (lf 48933703852041) (lf 140754334187576) (lf 48933703852041) (lf 48933703852041)) (lf 139104664576181) (lf 12885450816))) (node (node (node (lf 9740061023700435124228) (lf 1144046257687216240) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 1466419) (lf 8264961095818015064110) (lf 1466419) (lf 1466419)) (node (lf 119311441748119) (lf 972852292208951304) (lf 119311441748119) (lf 119311441748119)) (lf 1157564759124213952)) (node (node (lf 7748434236364146507923) (lf 16107044892) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 35737953558569) (lf 1130537656016338952) (lf 35737953558569) (lf 35737953558569)) (node (lf 17248821465) (lf 828744800177422358) (lf 17248821465) (lf 17248821465)) (lf 3244337)) (node (node (lf 1368227) (lf 138550679928886) (lf 1368227) (lf 1368227)) (node (lf 8523341871) (lf 747687708499165220) (lf 8523341871) (lf 8523341871)) (node (lf 132507057873069) (lf 9002983986652628320312) (lf 132507057873069) (lf 132507057873069)) (lf 3424633)) (node (node (lf 128104447385737) (lf 9371702681051725103134) (lf 128104447385737) (lf 128104447385737)) (node (lf 1486246156182241290) (lf 138003205521488) (lf 1486246156182241290) (lf 1486246156182241290)) (lf 69826975031351) (lf 16912769148)))) (node (node (node (node (lf 1138823) (lf 774711505823563816) (lf 1138823) (lf 1138823)) (node (lf 7315234853) (lf 8264925063722461151272) (lf 7315234853) (lf 7315234853)) (node (lf 14430150867) (lf 1062977065811017832) (lf 14430150867) (lf 14430150867)) (lf 1693418338862825560)) (node (node (lf 1006739467) (lf 1143993478645252112) (lf 1006739467) (lf 1006739467)) (node (lf 101716973740197) (lf 8265105214304626065460) (lf 101716973740197) (lf 101716973740197)) (node (lf 119311441764553) (lf 8707601870102859120652) (lf 119311441764553) (lf 119311441764553)) (lf 3227913)) (node (node (lf 10256632915856606773254) (lf 105564391079976) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 94905178124558540946620442) (lf 1098963530625744908) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 7852630117) (lf 9002839860469435924516) (lf 7852630117) (lf 7852630117)) (lf 3342661)) (node (node (lf 8412526040113556504708) (lf 123159664394326) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 614467) (lf 1130504672680280102) (lf 614467) (lf 614467)) (node (lf 17114685615) (lf 1044953867785797712) (lf 17114685615) (lf 17114685615)) (lf 774698305241579536))) (node (node (node (lf 4630683653) (lf 1008900885470511148) (lf 4630683653) (lf 4630683653)) (node (lf 3154436111) (lf 9371810772940340330536) (lf 3154436111) (lf 3154436111)) (node (lf 134704470319301) (lf 1152998479547695112) (lf 134704470319301) (lf 134704470319301)) (lf 114852565098911132447113276)) (node (node (lf 11610988677) (lf 7379508356586416799760) (lf 11610988677) (lf 11610988677)) (node (lf 9002857885867424645268) (lf 9372081006510169096264) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 137453719142554) (lf 1107975676205760526) (lf 137453719142554) (lf 137453719142554)) (lf 3293461)) (node (node (lf 253979) (lf 131952938975276) (lf 253979) (lf 253979)) (node (lf 9224227824150015983770) (lf 138004279394318) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 9003074085041038983332) (lf 8560262117887677497380) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3408215)) (node (node (lf 819750800901554310) (lf 864783491727163420) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1646727) (lf 140754334040102) (lf 1646727) (lf 1646727)) (node (lf 16443662515) (lf 9076897081329353392216) (lf 16443662515) (lf 16443662515)) (lf 11544059948))) (node (node (node (lf 2617319431) (lf 900825483422752832) (lf 2617319431) (lf 2617319431)) (node (lf 3020234769) (lf 9298023798844391161900) (lf 3020234769) (lf 3020234769)) (node (lf 9002984002601856041108) (lf 8560036922513145774088) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 141304359002353)) (node (node (lf 1140957193) (lf 9372080975723843518480) (lf 1140957193) (lf 1140957193)) (node (lf 100617327796375) (lf 828747552714588168) (lf 100617327796375) (lf 100617327796375)) (node (lf 8523604055) (lf 828743700665794580) (lf 8523604055) (lf 8523604055)) (lf 3260709)) (node (node (lf 15100797073) (lf 116560312827956) (lf 15100797073) (lf 15100797073)) (node (lf 16980091061) (lf 1044920335634071572) (lf 16980091061) (lf 16980091061)) (node (lf 1080992018976014504) (lf 1153040263003439142) (lf 1080992018976014504) (lf 1080992018976014504)) (lf 3424615)) (node (node (lf 57727112224777) (lf 1008922871206674460) (lf 57727112224777) (lf 57727112224777)) (node (lf 12101532535098123517960) (lf 1130522266879852612) (lf 12101532535098123517960) (lf 12101532535098123517960)) (lf 139104664330421) (lf 14227767331))) (node (node (node (lf 9740205152083120300038) (lf 92368640737296) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 16308936883) (lf 9298059828740921819182) (lf 16308936883) (lf 16308936883)) (node (lf 16577650899) (lf 1107960283043332104) (lf 16577650899) (lf 16577650899)) (lf 3162371)) (node (node (lf 29139004465157) (lf 94568603549726) (lf 29139004465157) (lf 29139004465157)) (node (lf 4362543157) (lf 140754333794312) (lf 4362543157) (lf 4362543157)) (node (lf 827427) (lf 1153040261929697302) (lf 827427) (lf 827427)) (lf 3277113)) (node (node (lf 29140078370853) (lf 117660629778496) (lf 29140078370853) (lf 29140078370853)) (node (lf 12953575583) (lf 882795697320525860) (lf 12953575583) (lf 12953575583)) (node (lf 16175177957) (lf 9076843020541638803512) (lf 16175177957) (lf 16175177957)) (lf 3219847)) (node (node (lf 1044928033423917192) (lf 7379481342685233922078) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 15839494340) (lf 138004547862608) (lf 15839494340) (lf 15839494340)) (lf 135805995245751) (lf 17046683715))))) (node (node (node (node (node (lf 90117) (lf 116559171977244) (lf 90117) (lf 90117)) (node (lf 3154485291) (lf 9371909846634584522782) (lf 3154485291) (lf 3154485291)) (node (lf 62128917192777) (lf 17181139024) (lf 62128917192777) (lf 62128917192777)) (lf 139654554370230)) (node (node (lf 92918464454789) (lf 105562780467216) (lf 92918464454789) (lf 92918464454789)) (node (lf 1482805) (lf 7379517383576880857140) (lf 1482805) (lf 1482805)) (node (lf 1777753) (lf 9076842994153359736840) (lf 1777753) (lf 1777753)) (lf 3318163)) (node (node (lf 117110136283269) (lf 109961766567966) (lf 117110136283269) (lf 117110136283269)) (node (lf 101717107974313) (lf 1130493675819008012) (lf 101717107974313) (lf 101717107974313)) (node (lf 1990885) (lf 7231871364596804927524) (lf 1990885) (lf 1990885)) (lf 3375425)) (node (node (lf 95119098552453) (lf 116561655005256) (lf 95119098552453) (lf 95119098552453)) (node (lf 12819226783) (lf 1130522264732368932) (lf 12819226783) (lf 12819226783)) (node (lf 16980484325) (lf 1153056756886061112) (lf 16980484325) (lf 16980484325)) (lf 3506557))) (node (node (node (lf 1335443) (lf 900812295390167080) (lf 1335443) (lf 1335443)) (node (lf 130303739125901) (lf 7084360464600666636328) (lf 130303739125901) (lf 130303739125901)) (node (lf 16309182611) (lf 140754334580840) (lf 16309182611) (lf 16309182611)) (lf 1024123)) (node (node (lf 24740957921293) (lf 7379454313390888255504) (lf 24740957921293) (lf 24740957921293)) (node (lf 134702859493557) (lf 8265105215404137693238) (lf 134702859493557) (lf 134702859493557)) (node (lf 123159866687688) (lf 140746884251660) (lf 123159866687688) (lf 123159866687688)) (lf 3195149)) (node (node (lf 100615985488007) (lf 131952670539816) (lf 100615985488007) (lf 100615985488007)) (node (lf 2056381) (lf 90170355646478) (lf 2056381) (lf 2056381)) (node (lf 6778560549) (lf 8560172045895129923620) (lf 6778560549) (lf 6778560549)) (lf 3244363)) (node (node (lf 88859811084653856798556166) (lf 138553498501216) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 11953940559313576148996) (lf 972868789379727398) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 62129722695761) (lf 1062977062656868432) (lf 62129722695761) (lf 62129722695761)) (lf 864780748316999696))) (node (node (node (lf 11074084997) (lf 900815593925050414) (lf 11074084997) (lf 11074084997)) (node (lf 3154485289) (lf 9298167911833444024360) (lf 3154485289) (lf 3154485289)) (node (lf 121510599237781) (lf 140746615275528) (lf 121510599237781) (lf 121510599237781)) (lf 9445872513900345131196)) (node (node (lf 9961376916589078724614) (lf 7822284257551779889168) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 65424633159703) (lf 9372026971011221946454) (lf 65424633159703) (lf 65424633159703)) (node (lf 6241820701) (lf 118753162035214) (lf 6241820701) (lf 6241820701)) (lf 3391773)) (node (node (lf 10478164980977407000588) (lf 105564793733166) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 8389140541) (lf 135250333057038) (lf 8389140541) (lf 8389140541)) (node (lf 1908841) (lf 9003056033251550101540) (lf 1908841) (lf 1908841)) (lf 3440987)) (node (node (lf 3825541159) (lf 1144008871808172060) (lf 3825541159) (lf 3825541159)) (node (lf 48933703852101) (lf 972878684984377400) (lf 48933703852101) (lf 48933703852101)) (node (lf 68727329415221) (lf 1153055660595642472) (lf 68727329415221) (lf 68727329415221)) (lf 12080021539))) (node (node (node (lf 11208302727) (lf 1135017065582231619) (lf 11208302727) (lf 11208302727)) (node (lf 4362412049) (lf 8265096202707324796972) (lf 4362412049) (lf 4362412049)) (node (lf 65426915254295) (lf 8560117987306438590472) (lf 65426915254295) (lf 65426915254295)) (lf 141304358772929)) (node (node (lf 1543675923) (lf 12080021532) (lf 1543675923) (lf 1543675923)) (node (lf 9076626847213796245654) (lf 972862740790706184) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1585320401457348696) (lf 9003056024455457079316) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3227943)) (node (node (lf 15033958558) (lf 139650057355316) (lf 15033958558) (lf 15033958558)) (node (lf 4362592303) (lf 140754333892628) (lf 4362592303) (lf 4362592303)) (node (lf 1925291) (lf 972878680488017976) (lf 1925291) (lf 1925291)) (lf 3285391)) (node (node (lf 101716168335525) (lf 1144031961552699420) (lf 101716168335525) (lf 101716168335525)) (node (lf 14564270217) (lf 1130537660042870852) (lf 14564270217) (lf 14564270217)) (lf 1103514964915290292) (lf 14362001475)))) (node (node (node (node (lf 548871) (lf 756694358199435294) (lf 548871) (lf 548871)) (node (lf 11745452171) (lf 6641602578033813061672) (lf 11745452171) (lf 11745452171)) (node (lf 1513271053890756680) (lf 1062968269717995608) (lf 1513271053890756680) (lf 1513271053890756680)) (lf 7986815065)) (node (node (lf 756683911430455428) (lf 123154966773776) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 31339638464533) (lf 7822320306140008218676) (lf 31339638464533) (lf 31339638464533)) (node (lf 6510288983) (lf 140746883710988) (lf 6510288983) (lf 6510288983)) (lf 3416479)) (node (node (lf 116560313360516) (lf 131951999451166) (lf 116560313360516) (lf 116560313360516)) (node (lf 101717040857256) (lf 1130511268005314572) (lf 101717040857256) (lf 101717040857256)) (node (lf 1990819) (lf 9002758795676143108132) (lf 1990819) (lf 1990819)) (lf 3506497)) (node (node (lf 99517413499013) (lf 138551887888456) (lf 99517413499013) (lf 99517413499013)) (node (lf 1441187619047702584) (lf 1130533259848810532) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 17114734827) (lf 1098986069003206724) (lf 17114734827) (lf 17114734827)) (lf 3408255))) (node (node (node (lf 1409359877) (lf 1144006675268616232) (lf 1409359877) (lf 1409359877)) (node (lf 1062952877763674276) (lf 9371756729744811786280) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 48933972254741) (lf 1130538762775740532) (lf 48933972254741) (lf 48933972254741)) (lf 2056435)) (node (node (lf 9887652997286160605188) (lf 7084324422609508073488) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 134702859460757) (lf 8265105220901695832128) (lf 134702859460757) (lf 134702859460757)) (node (lf 778323) (lf 747687700647411726) (lf 778323) (lf 778323)) (lf 3162383)) (node (node (lf 819742003734659206) (lf 98967589650476) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 2056383) (lf 107762541953038) (lf 2056383) (lf 2056383)) (node (lf 15638241445) (lf 1153029267752779812) (lf 15638241445) (lf 15638241445)) (lf 3244369)) (node (node (lf 96218610196615) (lf 139654889193596) (lf 96218610196615) (lf 96218610196615)) (node (lf 15369576645) (lf 1062940781927301158) (lf 15369576645) (lf 15369576645)) (node (lf 16175177961) (lf 140753326932048) (lf 16175177961) (lf 16175177961)) (lf 1134996725959720976))) (node (node (node (lf 13221601413) (lf 954862087988478004) (lf 13221601413) (lf 13221601413)) (node (lf 4362461225) (lf 7379481350381815316524) (lf 4362461225) (lf 4362461225)) (node (lf 134705007206597) (lf 6789140484234552836104) (lf 134705007206597) (lf 134705007206597)) (lf 2089087)) (node (node (lf 1187857) (lf 8855337954478412857360) (lf 1187857) (lf 1187857)) (node (lf 93696104730989123407757334) (lf 137997836206088) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 16980386013) (lf 1044953867785797646) (lf 16980386013) (lf 16980386013)) (lf 3359007)) (node (node (lf 1302559) (lf 123156980039726) (lf 1302559) (lf 1302559)) (node (lf 4094009373) (lf 698140415546802196) (lf 4094009373) (lf 4094009373)) (node (lf 108807456308923179341512744) (lf 828753596270444582) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3375457)) (node (node (lf 57728185999399) (lf 1080962874132037660) (lf 57728185999399) (lf 57728185999399)) (node (lf 48933166948361) (lf 1062950677531951160) (lf 48933166948361) (lf 48933166948361)) (lf 68727329169461) (lf 12215148598))) (node (node (node (lf 1368199) (lf 1144031961552699459) (lf 1368199) (lf 1368199)) (node (lf 11216124825265393434640) (lf 9298167914032467279916) (lf 11216124825265393434640) (lf 11216124825265393434640)) (node (lf 103367511432038939215151126) (lf 8560172030501967134728) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 141303419248833)) (node (node (lf 12013723795) (lf 14227767324) (lf 12013723795) (lf 12013723795)) (node (lf 35737953558581) (lf 1062934733338279944) (lf 35737953558581) (lf 35737953558581)) (node (lf 141302345474265) (lf 1153056754470141972) (lf 141302345474265) (lf 141302345474265)) (lf 3391789)) (node (node (lf 352291) (lf 117659958689846) (lf 352291) (lf 352291)) (node (lf 4228309023) (lf 1062934734277804054) (lf 4228309023) (lf 4228309023)) (node (lf 68727060930605) (lf 1107986671322398776) (lf 68727060930605) (lf 68727060930605)) (lf 3162487)) (node (node (lf 128105521160359) (lf 6715371534432717832222) (lf 128105521160359) (lf 128105521160359)) (node (lf 128106595131529) (lf 140750642700356) (lf 128106595131529) (lf 128106595131529)) (lf 8523800663) (lf 16107044899)))) (node (node (node (node (lf 1106053) (lf 1134996726899245086) (lf 1106053) (lf 1106053)) (node (lf 3020251173) (lf 7084333443002902364200) (lf 3020251173) (lf 3020251173)) (node (lf 12396716473473078722576) (lf 140751985139800) (lf 12396716473473078722576) (lf 12396716473473078722576)) (lf 7852597305)) (node (node (lf 900812294115631238) (lf 774698303697944592) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 93089501971846011145191444) (lf 8855392017465150701620) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 5973385289) (lf 7231862344203410636812) (lf 5973385289) (lf 5973385289)) (lf 3383707)) (node (node (lf 30238650327047) (lf 95668786282536) (lf 30238650327047) (lf 30238650327047)) (node (lf 1007677) (lf 1130531059214909452) (lf 1007677) (lf 1007677)) (node (lf 7852597349) (lf 828752496758816804) (lf 7852597349) (lf 7852597349)) (lf 3195205)) (node (node (lf 8412526040113757855906) (lf 131955623329876) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 17248559289) (lf 1130538757407031332) (lf 17248559289) (lf 17248559289)) (node (lf 17114734767) (lf 1153040265016705092) (lf 17114734767) (lf 17114734767)) (lf 10939924496))) (node (node (node (lf 2483134469) (lf 819749701120606252) (lf 2483134469) (lf 2483134469)) (node (lf 1062952877763625100) (lf 9371765736944066543656) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 102762974726248130400632852) (lf 630578715562180616) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 14020088513050675347516)) (node (node (lf 95117487743109) (lf 7379481334988652527632) (lf 95117487743109) (lf 95117487743109)) (node (lf 9002857885867424759956) (lf 9298122893429356281928) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1810587) (lf 972867685371379726) (lf 1810587) (lf 1810587)) (lf 3178773)) (node (node (lf 963870386419851398) (lf 116559775957036) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 1400987) (lf 118757658394638) (lf 1400987) (lf 1400987)) (node (lf 16443547845) (lf 1098968476817162276) (lf 16443547845) (lf 16443547845)) (lf 3473749)) (node (node (lf 819750800968704162) (lf 1134993975837704220) (lf 819750800968704162) (lf 819750800968704162)) (node (lf 14295801989) (lf 1107976778201088038) (lf 14295801989) (lf 14295801989)) (node (lf 140753663525096) (lf 9003056061838852423768) (lf 140753663525096) (lf 140753663525096)) (lf 10603749406))) (node (node (node (lf 1105927) (lf 954863182198366262) (lf 1105927) (lf 1105927)) (node (lf 7583834159) (lf 9297978762848117375020) (lf 7583834159) (lf 7583834159)) (node (lf 9003002018649834406084) (lf 6789149491433807593480) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 1720444884831944766)) (node (node (lf 1140973577) (lf 8855391997673941401616) (lf 1140973577) (lf 1140973577)) (node (lf 101717107859607) (lf 1130493675550572552) (lf 101717107859607) (lf 101717107859607)) (node (lf 6510338135) (lf 738671708118220820) (lf 6510338135) (lf 6510338135)) (lf 3178789)) (node (node (lf 12819095703) (lf 100067638165556) (lf 12819095703) (lf 12819095703)) (node (lf 12953559213) (lf 1130504671472320532) (lf 12953559213) (lf 12953559213)) (node (lf 132506789159081) (lf 1044926379995037734) (lf 132506789159081) (lf 132506789159081)) (lf 3514795)) (node (node (lf 7046766629) (lf 1135012667535654940) (lf 7046766629) (lf 7046766629)) (node (lf 57729796874249) (lf 107762542051396) (lf 57729796874249) (lf 57729796874249)) (lf 134706483601589) (lf 13422362659))) (node (node (node (lf 9740205138888510980100) (lf 1144052854756982908) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 3691421747) (lf 8265006131814288850990) (lf 3691421747) (lf 3691421747)) (node (lf 16577667287) (lf 1044909887320621064) (lf 16577667287) (lf 16577667287)) (lf 9482770506746634698944)) (node (node (lf 1220629) (lf 16912449564) (lf 1220629) (lf 1220629)) (node (lf 4362543159) (lf 1107970729612066824) (lf 4362543159) (lf 4362543159)) (node (lf 140752589652184) (lf 1153029266813255702) (lf 140752589652184) (lf 140752589652184)) (lf 3391797)) (node (node (lf 1400995) (lf 139650191573046) (lf 1400995) (lf 1400995)) (node (lf 8523341855) (lf 1130494776941264932) (lf 8523341855) (lf 8523341855)) (node (lf 16980484331) (lf 9076770962947600744504) (lf 16980484331) (lf 16980484331)) (lf 3449251)) (node (node (lf 128105521160329) (lf 7379472335485979164702) (lf 128105521160329) (lf 128105521160329)) (node (lf 15906611397) (lf 127553751547984) (lf 15906611397) (lf 15906611397)) (lf 113039213249465437307715638) (lf 16912449603)))) (node (node (node (node (lf 1204359) (lf 783718705078321192) (lf 1204359) (lf 1204359)) (node (lf 7315234829) (lf 8855220874082240544808) (lf 7315234829) (lf 7315234829)) (node (lf 16309199059) (lf 1130533264412213352) (lf 16309199059) (lf 16309199059)) (lf 1693418338862825528)) (node (node (lf 11476770955) (lf 7379409277394614468624) (lf 11476770955) (lf 11476770955)) (node (lf 99517816152213) (lf 9298167918430513791028) (lf 99517816152213) (lf 99517816152213)) (node (lf 123709622509769) (lf 1153011673955860492) (lf 123709622509769) (lf 123709622509769)) (lf 3260681)) (node (node (lf 10256777044238822162438) (lf 109962437656616) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 1564861) (lf 1107970729880502284) (lf 1564861) (lf 1564861)) (node (lf 7315693637) (lf 9076626836764408348708) (lf 7315693637) (lf 7315693637)) (lf 3375433)) (node (node (lf 1368103) (lf 131955757547606) (lf 1368103) (lf 1368103)) (node (lf 680003) (lf 882796796832153638) (lf 680003) (lf 680003)) (node (lf 1925295) (lf 1062968266563715152) (lf 1925295) (lf 1925295)) (lf 783715955024183312))) (node (node (node (lf 4630814725) (lf 1080958479508570156) (lf 4630814725) (lf 4630814725)) (node (lf 25841409253391) (lf 8855337967672552390696) (lf 25841409253391) (lf 25841409253391)) (node (lf 117112149942421) (lf 828737101985071112) (lf 117112149942421) (lf 117112149942421)) (lf 141304224719085)) (node (node (lf 774698310208405636) (lf 7822230214356251344912) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 1499191) (lf 9371909876321398472788) (lf 1499191) (lf 1499191)) (node (lf 6510321749) (lf 140748494503950) (lf 6510321749) (lf 6510321749)) (lf 3162391)) (node (node (lf 1302683) (lf 138550008840236) (lf 1302683) (lf 1302683)) (node (lf 1548349) (lf 129752774836238) (lf 1548349) (lf 1548349)) (node (lf 7986815079) (lf 9002983975657512042532) (lf 7986815079) (lf 7986815079)) (lf 3424599)) (node (node (lf 1384489) (lf 1008898681950502940) (lf 1384489) (lf 1384489)) (node (lf 14430052487) (lf 882806692436803640) (lf 14430052487) (lf 14430052487)) (node (lf 16577880275) (lf 1153055659521900632) (lf 16577880275) (lf 16577880275)) (lf 11543273516))) (node (node (node (lf 1543626759) (lf 954868679756505152) (lf 1543626759) (lf 1543626759)) (node (lf 7583670313) (lf 7822320301741961707564) (lf 7583670313) (lf 7583670313)) (node (lf 9003002017000365523092) (lf 1153012773199069192) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 141304359002337)) (node (node (lf 5435957261) (lf 10603446300) (lf 5435957261) (lf 5435957261)) (node (lf 135801968320663) (lf 882790748243132424) (lf 135801968320663) (lf 135801968320663)) (node (lf 6376054815) (lf 9002839851673342902292) (lf 6376054815) (lf 6376054815)) (lf 3309861)) (node (node (lf 15101075615) (lf 117659824472116) (lf 15101075615) (lf 15101075615)) (node (lf 16980091053) (lf 1130531059751780372) (lf 16980091053) (lf 16980091053)) (node (lf 128108407095464) (lf 1153049059096592422) (lf 128108407095464) (lf 128108407095464)) (lf 3178857)) (node (node (lf 3825541129) (lf 1080980466318344220) (lf 3825541129) (lf 3825541129)) (node (lf 14564270277) (lf 1044942876092203076) (lf 14564270277) (lf 14564270277)) (lf 134705544077493) (lf 14228414548))) (node (node (node (lf 9740205152083120300036) (lf 94567664025616) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 12282388627) (lf 9371846805035894243374) (lf 12282388627) (lf 12282388627)) (node (lf 14430134423) (lf 140746615816200) (lf 14430134423) (lf 14430134423)) (lf 3195139)) (node (node (lf 46731190509573) (lf 95668115193886) (lf 46731190509573) (lf 46731190509573)) (node (lf 3825639465) (lf 85221546508300) (lf 3825639465) (lf 3825639465)) (node (lf 843843) (lf 1153049058022850582) (lf 843843) (lf 843843)) (lf 3359035)) (node (node (lf 88253503491431971867082756) (lf 123158187999296) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 17114341567) (lf 1130511269615927332) (lf 17114341567) (lf 17114341567)) (node (lf 132507057823917) (lf 1153049060304551992) (lf 132507057823917) (lf 132507057823917)) (lf 3375485)) (node (node (lf 8560118005452542083208) (lf 8264952079822667284510) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 14765555852) (lf 134150821412944) (lf 14765555852) (lf 14765555852)) (lf 140204310192311) (lf 92369915805724))))) (node (node (node (node (node (lf 155653) (lf 117658683621404) (lf 155653) (lf 155653)) (node (lf 11745468587) (lf 9298167906335885885470) (lf 11745468587) (lf 11745468587)) (node (lf 53331750363153) (lf 17181925456) (lf 53331750363153) (lf 53331750363153)) (lf 7986913385)) (node (node (lf 110510650499205) (lf 109960827043856) (lf 110510650499205) (lf 110510650499205)) (node (lf 31339638579221) (lf 7822239241346715402292) (lf 31339638579221) (lf 31339638579221)) (node (lf 53332287348821) (lf 1153049057083326472) (lf 53332287348821) (lf 53332287348821)) (lf 3326211)) (node (node (lf 98966046916740) (lf 116558836432926) (lf 98966046916740) (lf 98966046916740)) (node (lf 106115288719529) (lf 747682759690207244) (lf 106115288719529) (lf 106115288719529)) (node (lf 1876131) (lf 747687703466000420) (lf 1876131) (lf 1876131)) (lf 3408193)) (node (node (lf 125905692598437) (lf 117661166649416) (lf 125905692598437) (lf 125905692598437)) (node (lf 17114325167) (lf 1044925283906158628) (lf 17114325167) (lf 17114325167)) (node (lf 15906676909) (lf 972885277557784644) (lf 15906676909) (lf 15906676909)) (lf 3539325))) (node (node (node (lf 729663413244969092) (lf 954855490918711336) (lf 729663413244969092) (lf 729663413244969092)) (node (lf 130304812884133) (lf 7379508369780556333096) (lf 130304812884133) (lf 130304812884133)) (node (lf 1089988771796639890) (lf 1099008061853302892) (lf 1089988771796639890) (lf 1089988771796639890)) (lf 1040507)) (node (node (lf 24740957888517) (lf 7822176171160722800656) (lf 24740957888517) (lf 24740957888517)) (node (lf 101716973625493) (lf 9371954895824997842998) (lf 101716973625493) (lf 101716973625493)) (node (lf 123159866671304) (lf 8707836057283482812428) (lf 123159866671304) (lf 123159866671304)) (lf 3244301)) (node (node (lf 118208171532423) (lf 138549740404776) (lf 118208171532423) (lf 118208171532423)) (node (lf 1564851) (lf 137999715434510) (lf 1564851) (lf 1564851)) (node (lf 15906709733) (lf 8707745998485074772004) (lf 15906709733) (lf 15906709733)) (lf 3342667)) (node (node (lf 88859811120682653817520134) (lf 139653010145376) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 97926681115941660810297348) (lf 1130522264866586662) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7584194665) (lf 1108013059601662032) (lf 7584194665) (lf 7584194665)) (lf 963859940119330832))) (node (node (node (lf 13221568645) (lf 954858789453594670) (lf 13221568645) (lf 13221568645)) (node (lf 4362461229) (lf 9372026945722454507560) (lf 4362461229) (lf 4362461229)) (node (lf 134704738771141) (lf 9002677715489687502856) (lf 134704738771141) (lf 134704738771141)) (lf 9445872513900345000124)) (node (node (lf 9961448974183116652550) (lf 8855301925681393827856) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 93696104730989123407855654) (lf 129752774959212) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 8389369885) (lf 127550328799246) (lf 8389369885) (lf 8389369885)) (lf 3440925)) (node (node (lf 10478164998020038606868) (lf 109962840309806) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 4094074925) (lf 138005219033102) (lf 4094074925) (lf 4094074925)) (node (lf 7584161865) (lf 9076843009546522525732) (lf 7584161865) (lf 7584161865)) (lf 3490139)) (node (node (lf 2751782921) (lf 900815587817930780) (lf 2751782921) (lf 2751782921)) (node (lf 57729796874309) (lf 1130522266074546232) (lf 57729796874309) (lf 57729796874309)) (node (lf 8389566549) (lf 1153056760107286632) (lf 8389566549) (lf 8389566549)) (lf 12080930868))) (node (node (node (lf 1122439) (lf 1080980466318344259) (lf 1122439) (lf 1122439)) (node (lf 7583834153) (lf 8855392013067104190508) (lf 7583834153) (lf 7583834153)) (node (lf 65427317907479) (lf 1153022668803866632) (lf 65427317907479) (lf 65427317907479)) (lf 141304224686305)) (node (node (lf 10134659219) (lf 12214255644) (lf 10134659219) (lf 10134659219)) (node (lf 9076653869361651826838) (lf 1130522262853320712) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1585320401457348688) (lf 1153049057888632852) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3260711)) (node (node (lf 15033958544) (lf 105565330604086) (lf 15033958544) (lf 15033958544)) (node (lf 4362592287) (lf 882790749182656534) (lf 4362592287) (lf 4362592287)) (node (lf 1941613) (lf 1044936275599687736) (lf 1941613) (lf 1941613)) (lf 3482023)) (node (node (lf 92919941079177) (lf 1144046255204073500) (lf 92919941079177) (lf 92919941079177)) (node (lf 15638012041) (lf 1107993270875504708) (lf 15638012041) (lf 15638012041)) (lf 9298262528114529304756) (lf 15033172003)))) (node (node (node (node (lf 548875) (lf 783713201077731358) (lf 548875) (lf 548875)) (node (lf 15772016811) (lf 7084324435803647606824) (lf 15772016811) (lf 15772016811)) (node (lf 1513271052884049936) (lf 1130533263338471512) (lf 1513271052884049936) (lf 1513271052884049936)) (lf 7986815033)) (node (node (lf 900799099506311300) (lf 131951059927056) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 64325255864357) (lf 8855337974269622157364) (lf 64325255864357) (lf 64325255864357)) (node (lf 5973401673) (lf 8707529812508821061644) (lf 5973401673) (lf 5973401673)) (lf 3449251)) (node (node (lf 1237015) (lf 138549069316126) (lf 1237015) (lf 1237015)) (node (lf 105565532897448) (lf 85221547048972) (lf 105565532897448) (lf 105565532897448)) (node (lf 133056612303010) (lf 9076545771971115532324) (lf 133056612303010) (lf 133056612303010)) (lf 3522881)) (node (node (lf 125906229502117) (lf 139651399532616) (lf 125906229502117) (lf 125906229502117)) (node (lf 17248559295) (lf 1098968479434702884) (lf 17248559295) (lf 17248559295)) (node (lf 1974507) (lf 1107993268392165444) (lf 1974507) (lf 1974507)) (lf 3441023))) (node (node (node (lf 2483101701) (lf 783720904101576748) (lf 2483101701) (lf 2483101701)) (node (lf 1062944631225090188) (lf 7379517376979811090472) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 64327403610133) (lf 140753864188020) (lf 64327403610133) (lf 64327403610133)) (lf 2056427)) (node (node (lf 95117487743115) (lf 7379472327789397770256) (lf 95117487743115) (lf 95117487743115)) (node (lf 134702322458773) (lf 9371954901322555981888) (lf 134702322458773) (lf 134702322458773)) (node (lf 104576584825608356753915930) (lf 828752495148040206) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3211535)) (node (node (lf 963857191810515078) (lf 100067101294636) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 1466539) (lf 138001863180302) (lf 1466539) (lf 1466539)) (node (lf 16443613413) (lf 972867685371740196) (lf 16443613413) (lf 16443613413)) (lf 3260753)) (node (node (lf 100616656707719) (lf 756691601501437980) (lf 100616656707719) (lf 100616656707719)) (node (lf 13490495621) (lf 1130533259983028262) (lf 13490495621) (lf 13490495621)) (node (lf 17248952557) (lf 1108019656671526992) (lf 17248952557) (lf 17248952557)) (lf 1335324))) (node (node (node (lf 11074183301) (lf 1008905283517022260) (lf 11074183301) (lf 11074183301)) (node (lf 3154452497) (lf 7822230229749414133804) (lf 3154452497) (lf 3154452497)) (node (lf 121510330671253) (lf 738665111048454152) (lf 121510330671253) (lf 121510330671253)) (lf 1720444884832141406)) (node (node (lf 9346855575561) (lf 9298059812248247402512) (lf 9346855575561) (lf 9346855575561)) (node (lf 101717107957927) (lf 698139315229851656) (lf 101717107957927) (lf 101717107957927)) (node (lf 1810645) (lf 1108004263508508686) (lf 1810645) (lf 1810645)) (lf 3408159)) (node (node (lf 10551816850382935736334) (lf 131953073193006) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 8389107757) (lf 738675560972320788) (lf 8389107757) (lf 8389107757)) (node (lf 132506789388489) (lf 8560118003799113007142) (lf 132506789388489) (lf 132506789388489)) (lf 3408225)) (node (node (lf 57727112241161) (lf 864791188308672540) (lf 57727112241161) (lf 57727112241161)) (node (lf 57729259970569) (lf 1130537659237564472) (lf 57729259970569) (lf 57729259970569)) (lf 112434676543674628493180980) (lf 12214362166))) (node (node (node (lf 1122313) (lf 1135030262339436640) (lf 1122313) (lf 1122313)) (node (lf 11216124835161132302352) (lf 7379508373079091216430) (lf 11216124835161132302352) (lf 11216124835161132302352)) (node (lf 14564384979) (lf 9076680864566774104072) (lf 14564384979) (lf 14564384979)) (lf 1157564759124345056)) (node (node (lf 14161207443) (lf 14362001436) (lf 14161207443) (lf 14161207443)) (node (lf 31339772813353) (lf 1130533257969762312) (lf 31339772813353) (lf 31339772813353)) (node (lf 15101305049) (lf 738672807629848598) (lf 15101305049) (lf 15101305049)) (lf 3178801)) (node (node (lf 417827) (lf 123157516910646) (lf 417827) (lf 417827)) (node (lf 8523341879) (lf 140747891458070) (lf 8523341879) (lf 8523341879)) (node (lf 139104396091627) (lf 140749837041720) (lf 139104396091627) (lf 139104396091627)) (lf 3252619)) (node (node (lf 128104447402121) (lf 7084306415907579953182) (lf 128104447402121) (lf 128104447402121)) (node (lf 128107668906121) (lf 140754334285892) (lf 128107668906121) (lf 128107668906121)) (lf 8523800631) (lf 16107462768)))) (node (node (node (node (lf 1204357) (lf 1144003926154002462) (lf 1204357) (lf 1204357)) (node (lf 4094009381) (lf 7379481348182792060968) (lf 4094009381) (lf 4094009381)) (node (lf 1728595) (lf 140751984877656) (lf 1728595) (lf 1728595)) (lf 7852466233)) (node (node (lf 900812294115631236) (lf 819734300642738192) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 93091568025198314593337380) (lf 9298113875234985246772) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 6510288969) (lf 738667310071709708) (lf 6510288969) (lf 6510288969)) (lf 3178761)) (node (node (lf 47830836371463) (lf 98967321215016) (lf 47830836371463) (lf 47830836371463)) (node (lf 516147) (lf 1062934733606715404) (lf 516147) (lf 516147)) (node (lf 7047258181) (lf 7969822192339821985828) (lf 7047258181) (lf 7047258181)) (lf 3227973)) (node (node (lf 8412490009117514285188) (lf 138552693194836) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1153027620231151800) (lf 140748495478820) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1974447) (lf 9076843027138708570180) (lf 1974447) (lf 1974447)) (lf 9664225296))) (node (node (node (lf 4630618117) (lf 864785697394393132) (lf 4630618117) (lf 4630618117)) (node (lf 1433647) (lf 8855301938875533361192) (lf 1433647) (lf 1433647)) (node (lf 119311307530437) (lf 630578719991365640) (lf 119311307530437) (lf 119311307530437)) (lf 14020088513050675216444)) (node (node (lf 9731940485) (lf 7895990169053459496976) (lf 9731940485) (lf 9731940485)) (node (lf 9002839869819446395028) (lf 9298239987019668127816) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 2056403) (lf 1044925280483049486) (lf 2056403) (lf 2056403)) (lf 3195157)) (node (node (lf 1269787) (lf 117659287601196) (lf 1269787) (lf 1269787)) (node (lf 2056363) (lf 138003205521422) (lf 2056363) (lf 2056363)) (node (lf 16443547813) (lf 1107975676206120996) (lf 16443547813) (lf 16443547813)) (lf 3539285)) (node (node (lf 783718705347707014) (lf 1144001175226662940) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 1026937276696404100) (lf 1130538757541249062) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 16577896691) (lf 9076843038133824847960) (lf 16577896691) (lf 16577896691)) (lf 11275624488))) (node (node (node (lf 1006706695) (lf 1080963977066709046) (lf 1006706695) (lf 1006706695)) (node (lf 7583686673) (lf 7822284272944942678060) (lf 7583686673) (lf 7583686673)) (node (lf 8117540287063797563540) (lf 747672310303211528) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 17249067255)) (node (node (lf 44531361898505) (lf 9298113855443775946768) (lf 44531361898505) (lf 44531361898505)) (node (lf 135802102669479) (lf 747682759421771784) (lf 135802102669479) (lf 135802102669479)) (node (lf 8523620447) (lf 8560027921910960783380) (lf 8523620447) (lf 8523620447)) (lf 3195173)) (node (node (lf 104464276209814) (lf 105565196386356) (lf 104464276209814) (lf 104464276209814)) (node (lf 16980123837) (lf 882790749048438804) (lf 16980123837) (lf 16980123837)) (node (lf 131957033566408) (lf 1098969576328790054) (lf 131957033566408) (lf 131957033566408)) (lf 3539297)) (node (node (lf 31338833158153) (lf 1008916274136809500) (lf 31338833158153) (lf 31338833158153)) (node (lf 57730333745161) (lf 138001863278660) (lf 57730333745161) (lf 57730333745161)) (lf 139104664461525) (lf 13423108168))) (node (node (node (lf 79791760605864921497911300) (lf 9663905808) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 12282405043) (lf 8855301942174068244526) (lf 12282405043) (lf 12282405043)) (node (lf 14564384919) (lf 1062924286098538504) (lf 14564384919) (lf 14564384919)) (lf 1157564758318907584)) (node (node (lf 29139004465171) (lf 17046683676) (lf 29139004465171) (lf 29139004465171)) (node (lf 3825655849) (lf 1130538755527983112) (lf 3825655849) (lf 3825655849)) (node (lf 843877) (lf 1098960780235767830) (lf 843877) (lf 843877)) (lf 3424565)) (node (node (lf 1466531) (lf 109964048269376) (lf 1466531) (lf 1466531)) (node (lf 12953575607) (lf 828752501791981604) (lf 12953575607) (lf 12953575607)) (node (lf 15906726061) (lf 1153040264211398712) (lf 15906726061) (lf 15906726061)) (lf 3539321)) (node (node (lf 828755251310133384) (lf 7895981169550786134046) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 14832672909) (lf 138004279394384) (lf 14832672909) (lf 14832672909)) (lf 140204310421719) (lf 17046683683)))) (node (node (node (node (lf 1335431) (lf 810740295393411107) (lf 1335431) (lf 1335431)) (node (lf 59926403915789) (lf 9297942731852075089960) (lf 59926403915789) (lf 59926403915789)) (node (lf 14295916691) (lf 1130537662458789992) (lf 14295916691) (lf 14295916691)) (lf 1693418338862694456)) (node (node (lf 93468824273035) (lf 6346436645261274316816) (lf 93468824273035) (lf 93468824273035)) (node (lf 134702322573461) (lf 9371954894725486215220) (lf 134702322573461) (lf 134702322573461)) (node (lf 123709622493385) (lf 8707691942095406694412) (lf 123709622493385) (lf 123709622493385)) (lf 3293449)) (node (node (lf 100615985488019) (lf 116559507521576) (lf 100615985488019) (lf 100615985488019)) (node (lf 1548467) (lf 140747891376140) (lf 1548467) (lf 1548467)) (node (lf 7315693605) (lf 1153022670682914852) (lf 7315693605) (lf 7315693605)) (lf 3408201)) (node (node (lf 30239724216359) (lf 138552827412566) (lf 30239724216359) (lf 30239724216359)) (node (lf 1613893) (lf 1130511269750145062) (lf 1613893) (lf 1613893)) (node (lf 2089135) (lf 1098997064119550032) (lf 2089135) (lf 2089135)) (lf 783705504496336912))) (node (node (node (lf 78582687194285503361908741) (lf 1135001675037114412) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (node (lf 11745452199) (lf 9298059825442386935848) (lf 11745452199) (lf 11745452199)) (node (lf 134704470319253) (lf 74772159512584) (lf 134704470319253) (lf 134704470319253)) (lf 141304224719069)) (node (node (lf 25840603766799) (lf 9297969740255699828752) (lf 25840603766799) (lf 25840603766799)) (node (lf 31339772698647) (lf 9298167936022699835476) (lf 31339772698647) (lf 31339772698647)) (node (lf 8389402717) (lf 101160438923278) (lf 8389402717) (lf 8389402717)) (lf 3211543)) (node (node (lf 1269907) (lf 139649520484396) (lf 1269907) (lf 1269907)) (node (lf 4362575925) (lf 138004547862542) (lf 4362575925) (lf 4362575925)) (node (lf 7047274535) (lf 9076770951952484466724) (lf 7047274535) (lf 7047274535)) (lf 3490135)) (node (node (lf 2751782949) (lf 1134999473395925020) (lf 2751782949) (lf 2751782949)) (node (lf 1761415) (lf 1130511270958104632) (lf 1761415) (lf 1761415)) (node (lf 16309182643) (lf 1153056759033544792) (lf 16309182643) (lf 16309182643)) (lf 11677319203))) (node (node (node (lf 2617368583) (lf 963875879145463872) (lf 2617368583) (lf 2617368583)) (node (lf 4362444817) (lf 7896107278036934131756) (lf 4362444817) (lf 4362444817)) (node (lf 9003002018649834291348) (lf 7231952413996934955016) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 141304359002305)) (node (node (lf 5435957257) (lf 11274616860) (lf 5435957257) (lf 5435957257)) (node (lf 7010591510958326464662) (lf 1130511267736879112) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 8523603999) (lf 9002983966861419020308) (lf 8523603999) (lf 8523603999)) (lf 3326245)) (node (node (lf 15101075601) (lf 123157382692916) (lf 15101075601) (lf 15101075601)) (node (lf 1135012671898681516) (lf 1062934734143586324) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 131957033337000) (lf 882806687403638840) (lf 131957033337000) (lf 131957033337000)) (lf 3211625)) (node (node (lf 7046897705) (lf 1135023662652096540) (lf 7046897705) (lf 7046897705)) (node (lf 15638012101) (lf 1130531062973005892) (lf 15638012101) (lf 15638012101)) (lf 1135041812513980628) (lf 14227767363))) (node (node (node (lf 92918464454791) (lf 95667175669776) (lf 92918464454791) (lf 92918464454791)) (node (lf 16308953267) (lf 8855446057362144362542) (lf 16308953267) (lf 16308953267)) (node (lf 135804116164759) (lf 8560262102494514708488) (lf 135804116164759) (lf 135804116164759)) (lf 3219847)) (node (node (lf 46732801187861) (lf 98966650126366) (lf 46732801187861) (lf 46732801187861)) (node (lf 4362543145) (lf 698139315498287116) (lf 4362543145) (lf 4362543145)) (node (lf 942147) (lf 1153055655092715542) (lf 942147) (lf 942147)) (lf 3391803)) (node (node (lf 88255274378863047984037892) (lf 131954281152576) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12819292335) (lf 90170356006948) (lf 12819292335) (lf 12819292335)) (node (lf 16980517101) (lf 1153051259327840312) (lf 16980517101) (lf 16980517101)) (lf 3391869)) (node (node (lf 1044936279962468488) (lf 8855337962174994251806) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 15839297676) (lf 138005084799056) (lf 15839297676) (lf 15839297676)) (lf 139654554599638) (lf 94568939094044))))) (node (node (node (node (node (lf 548869) (lf 138549404860444) (lf 548869) (lf 548869)) (node (lf 11611234443) (lf 9371954882630858309662) (lf 11611234443) (lf 11611234443)) (node (lf 62127843385361) (lf 1044953871208480856) (lf 62127843385361) (lf 62127843385361)) (lf 7986913369)) (node (node (lf 110512261111941) (lf 116557896908816) (lf 110512261111941) (lf 110512261111941)) (node (lf 64324987412517) (lf 8264961099116549947444) (lf 64324987412517) (lf 64324987412517)) (node (lf 5973401685) (lf 738667307118739468) (lf 5973401685) (lf 5973401685)) (lf 3350935)) (node (node (lf 116558232961156) (lf 117658348077086) (lf 116558232961156) (lf 116558232961156)) (node (lf 106115288703145) (lf 1130504670935449612) (lf 106115288703145) (lf 106115288703145)) (node (lf 1990891) (lf 7969741127546529169444) (lf 1990891) (lf 1990891)) (lf 3440961)) (node (node (lf 99517145063557) (lf 123158724870216) (lf 99517145063557) (lf 99517145063557)) (node (lf 17114325151) (lf 1130531060825522212) (lf 17114325151) (lf 17114325151)) (node (lf 16980484269) (lf 1044942872669454404) (lf 16980484269) (lf 16980484269)) (lf 3359103))) (node (node (node (lf 1089541) (lf 1008898686447255592) (lf 1089541) (lf 1089541)) (node (lf 130303739076749) (lf 7822230227550390878248) (lf 130303739076749) (lf 130303739076749)) (node (lf 1744981) (lf 1130537662727225452) (lf 1744981) (lf 1744981)) (lf 2072827)) (node (node (lf 9887652990688889487364) (lf 9371702673355143708688) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 134702591025317) (lf 8855337980866691924032) (lf 134702591025317) (lf 134702591025317)) (node (lf 778333) (lf 1153040261258608652) (lf 778333) (lf 778333)) (lf 3260685)) (node (node (lf 118209782210711) (lf 139649252048936) (lf 118209782210711) (lf 118209782210711)) (node (lf 1564843) (lf 91269867290638) (lf 1564843) (lf 1564843)) (node (lf 16443580645) (lf 9002893903664964468772) (lf 16443580645) (lf 16443580645)) (lf 3178833)) (node (node (lf 88859811120685952352403462) (lf 138554572243056) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 11953940565910645915652) (lf 1044926383417786406) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7584194641) (lf 140753058463824) (lf 7584194641) (lf 7584194641)) (lf 1080953530431176720))) (node (node (node (lf 10000375941) (lf 954858784151855150) (lf 10000375941) (lf 10000375941)) (node (lf 3154485265) (lf 9372080988917983051816) (lf 3154485265) (lf 3154485265)) (node (lf 119311307415701) (lf 1153003977105915912) (lf 119311307415701) (lf 119311307415701)) (lf 9445872513899808129212)) (node (node (lf 9961448981879765196810) (lf 9371810759746200797200) (lf 9961448981879765196810) (lf 9961448981879765196810)) (node (lf 93696104730989123407855638) (lf 698134917183275016) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 15101305045) (lf 129749620490254) (lf 15101305045) (lf 15101305045)) (lf 3490077)) (node (node (lf 10478164998020038606860) (lf 116559910174766) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 4094074909) (lf 17181138958) (lf 4094074909) (lf 4094074909)) (node (lf 7584161833) (lf 1153049058962374692) (lf 7584161833) (lf 7584161833)) (lf 3539291)) (node (node (lf 7046766631) (lf 1008901980485435420) (lf 7046766631) (lf 7046766631)) (node (lf 44535120437257) (lf 1044936279022436408) (lf 44535120437257) (lf 44535120437257)) (node (lf 8389566517) (lf 1153056760912593012) (lf 8389566517) (lf 8389566517)) (lf 12080144436))) (node (node (node (lf 11208417415) (lf 1135023665269669972) (lf 11208417415) (lf 11208417415)) (node (lf 7583637521) (lf 9371900847131911159852) (lf 7583637521) (lf 7583637521)) (node (lf 12618104422856315822162) (lf 882780299124572168) (lf 12618104422856315822162) (lf 12618104422856315822162)) (lf 141304224686273)) (node (node (lf 12013707411) (lf 12885426204) (lf 12013707411) (lf 12013707411)) (node (lf 9076653868811560468630) (lf 1044920334828765192) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1585320401457315920) (lf 9003074038853966594068) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3309863)) (node (node (lf 303139) (lf 109963377180726) (lf 303139) (lf 303139)) (node (lf 8523358271) (lf 85222218137622) (lf 8523358271) (lf 8523358271)) (node (lf 68727060930667) (lf 1062950674377605176) (lf 68727060930667) (lf 68727060930667)) (lf 3195253)) (node (node (lf 128104447402149) (lf 6420223629252828135454) (lf 128104447402149) (lf 128104447402149)) (node (lf 128107668906181) (lf 140750642249755) (lf 128107668906181) (lf 128107668906181)) (lf 1135041811574325428) (lf 15033720928)))) (node (node (node (node (lf 548883) (lf 819744752982736926) (lf 548883) (lf 548883)) (node (lf 8633859947400709554314) (lf 7379472340983537303592) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1513271053890756624) (lf 1130537661385048152) (lf 1513271053890756624) (lf 1513271053890756624)) (lf 7986683961)) (node (node (lf 7379454313395251101828) (lf 138548129792016) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 64325255864341) (lf 9371846808334429126708) (lf 64325255864341) (lf 64325255864341)) (node (lf 53332287332425) (lf 6125057699778824273932) (lf 53332287332425) (lf 53332287332425)) (lf 3514795)) (node (node (lf 30238650327059) (lf 139648580960286) (lf 30238650327059) (lf 30238650327059)) (node (lf 105565532881064) (lf 972862741059141644) (lf 105565532881064) (lf 105565532881064)) (node (lf 1876069) (lf 1153012775078117412) (lf 1876069) (lf 1876069)) (lf 3547567)) (node (node (lf 125906229436549) (lf 117661971955796) (lf 125906229436549) (lf 125906229436549)) (node (lf 12953559225) (lf 1130537657895387172) (lf 12953559225) (lf 12953559225)) (node (lf 16175161519) (lf 140750642348100) (lf 16175161519) (lf 16175161519)) (lf 3506559))) (node (node (node (lf 4630585349) (lf 783720897659125804) (lf 4630585349) (lf 4630585349)) (node (lf 1062952877763674252) (lf 8264961092519480180776) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 64327135043605) (lf 140754334679156) (lf 64327135043605) (lf 64327135043605)) (lf 2072701)) (node (node (lf 9731940491) (lf 7822194185559232315408) (lf 9731940491) (lf 9731940491)) (node (lf 6936804533563976614036) (lf 8855392028460266979400) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1810643) (lf 882795691481792526) (lf 1810643) (lf 1810643)) (lf 3244303)) (node (node (lf 963870386419851410) (lf 105564659515436) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 1466523) (lf 10402529294) (lf 1466523) (lf 1466523)) (node (lf 15906676933) (lf 1044925280483409956) (lf 15906676933) (lf 15906676933)) (lf 3391829)) (node (node (lf 100617059360903) (lf 963857187447488540) (lf 100617059360903) (lf 100617059360903)) (node (lf 125908377215173) (lf 1098969578946330662) (lf 125908377215173) (lf 125908377215173)) (node (lf 17248952553) (lf 140753998102608) (lf 17248952553) (lf 17248952553)) (lf 548892))) (node (node (node (lf 13221666949) (lf 1135006073083625524) (lf 13221666949) (lf 13221666949)) (node (lf 7583686697) (lf 8264952087519248678956) (lf 7583686697) (lf 7583686697)) (node (lf 134705007206549) (lf 8560027915313891016712) (lf 134705007206549) (lf 134705007206549)) (lf 1720444884832141374)) (node (node (lf 1140973581) (lf 9371846788543219826704) (lf 1140973581) (lf 1140973581)) (node (lf 105015777091751) (lf 698140414741495816) (lf 105015777091751) (lf 105015777091751)) (node (lf 16980353237) (lf 140751984590862) (lf 16980353237) (lf 16980353237)) (lf 3440927)) (node (node (lf 10551960982613777399830) (lf 138550143057966) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 8389107741) (lf 1130493676355878932) (lf 8389107741) (lf 8389107741)) (node (lf 132506789388457) (lf 1153022670817132582) (lf 132506789388457) (lf 132506789388457)) (lf 3440993)) (node (node (lf 3825541157) (lf 1135007169977434140) (lf 3825541157) (lf 3825541157)) (node (lf 57730333810761) (lf 1130538758749208632) (lf 57730333810761) (lf 57730333810761)) (lf 139104664576213) (lf 12886237248))) (node (node (node (lf 40133315338247) (lf 1135039055815114819) (lf 40133315338247) (lf 40133315338247)) (node (lf 11216124835160998084624) (lf 7379517380278345973806) (lf 11216124835160998084624) (lf 11216124835160998084624)) (node (lf 135804250415315) (lf 1153029265873731592) (lf 135804250415315) (lf 135804250415315)) (lf 1157564759124345024)) (node (node (lf 14161436819) (lf 15033171996) (lf 14161436819) (lf 14161436819)) (node (lf 3825655861) (lf 1098963530357309448) (lf 3825655861) (lf 3825655861)) (node (lf 17248821469) (lf 8560027923010472411158) (lf 17248821469) (lf 17248821469)) (lf 3211569)) (node (node (lf 1351843) (lf 131953610063926) (lf 1351843) (lf 1351843)) (node (lf 4228243487) (lf 140754333909014) (lf 4228243487) (lf 4228243487)) (node (lf 16175177963) (lf 8560262128882793775160) (lf 16175177963) (lf 16175177963)) (lf 3408249)) (node (node (lf 128105521160357) (lf 9297915704756752678942) (lf 128105521160357) (lf 128105521160357)) (node (lf 1044953874296242312) (lf 118757658394704) (lf 1044953874296242312) (lf 1044953874296242312)) (lf 7986667575) (lf 16107044931)))) (node (node (node (node (lf 1335429) (lf 1144001175226966046) (lf 1335429) (lf 1335429)) (node (lf 3020201997) (lf 7895990182247599030312) (lf 3020201997) (lf 3020201997)) (node (lf 5839167571) (lf 140754334449752) (lf 5839167571) (lf 5839167571)) (lf 7047159865)) (node (node (lf 1138699) (lf 954842291477118992) (lf 1138699) (lf 1138699)) (node (lf 93091568025198314593337364) (lf 9371900851529957670964) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 123709622509781) (lf 8560027917512914272268) (lf 123709622509781) (lf 123709622509781)) (lf 3211529)) (node (node (lf 47832447049751) (lf 100066832859176) (lf 47832447049751) (lf 47832447049751)) (node (lf 1007679) (lf 1130533258238197772) (lf 1007679) (lf 1007679)) (node (lf 7047258149) (lf 8560118002699601379364) (lf 7047258149) (lf 7047258149)) (lf 3293509)) (node (node (lf 8412526037914533249156) (lf 139652204838996) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 565315) (lf 140754334023716) (lf 565315) (lf 565315)) (node (lf 2089195) (lf 1153049061109858372) (lf 2089195) (lf 2089195)) (lf 774708755769425936))) (node (node (node (lf 2483200005) (lf 900814494413422636) (lf 2483200005) (lf 2483200005)) (node (lf 3154468903) (lf 9298023796645367906344) (lf 3154468903) (lf 3154468903)) (node (lf 134704738771155) (lf 7969624018563054534664) (lf 134704738771155) (lf 134704738771155)) (lf 14020088513050138345532)) (node (node (lf 11611021453) (lf 9297942718657935556624) (lf 11611021453) (lf 11611021453)) (node (lf 9002857884217955877012) (lf 9372026963314640552008) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1728667) (lf 1098968476816801806) (lf 1728667) (lf 1728667)) (lf 3277077)) (node (node (lf 237595) (lf 123156845821996) (lf 237595) (lf 237595)) (node (lf 2056347) (lf 127553751547918) (lf 2056347) (lf 2056347)) (node (lf 15369543845) (lf 140748494864420) (lf 15369543845) (lf 15369543845)) (lf 3359063)) (node (node (lf 819747502366670982) (lf 810740295393411100) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 1761481) (lf 140748629696550) (lf 1761481) (lf 1761481)) (node (lf 16443662547) (lf 1153049062452035672) (lf 16443662547) (lf 16443662547)) (lf 11274838056))) (node (node (node (lf 1543577607) (lf 1144014371850010678) (lf 1543577607) (lf 1543577607)) (node (lf 4362444841) (lf 8265006130714777223212) (lf 4362444841) (lf 4362444841)) (node (lf 9003002018649834406036) (lf 7969741112153366380552) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 1153061709118619838)) (node (node (lf 5435957263) (lf 9371900831738748370960) (lf 5435957263) (lf 5435957263)) (node (lf 135802102669463) (lf 1130494775062216712) (lf 135802102669463) (lf 135802102669463)) (node (lf 6510338079) (lf 7969741118750436147220) (lf 6510338079) (lf 6510338079)) (lf 3227941)) (node (node (lf 12953313425) (lf 109963242962996) (lf 12953313425) (lf 12953313425)) (node (lf 12685058221) (lf 85222083919892) (lf 12685058221) (lf 12685058221)) (node (lf 131957033566376) (lf 8560262118987189125158) (lf 131957033566376) (lf 131957033566376)) (lf 3228003)) (node (node (lf 57728185999397) (lf 1080973869248479260) (lf 57728185999397) (lf 57728185999397)) (node (lf 12101532535098593321028) (lf 972885282054144068) (lf 12101532535098593321028) (lf 12101532535098593321028)) (lf 139104664461493) (lf 13422362691))) (node (node (node (lf 9740205152082650513412) (lf 86871082516496) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 12148170899) (lf 8855337970971087274030) (lf 12148170899) (lf 12148170899)) (node (lf 135804250415255) (lf 1098953083654373384) (lf 135804250415255) (lf 135804250415255)) (lf 1157563658807279808)) (node (node (lf 46731190509587) (lf 92369580261406) (lf 46731190509587) (lf 46731190509587)) (node (lf 35737953542185) (lf 140747891343368) (lf 35737953542185) (lf 35737953542185)) (node (lf 827459) (lf 140747555340310) (lf 827459) (lf 827459)) (lf 3424567)) (node (node (lf 1351717) (lf 116561118134336) (lf 1351717) (lf 1351717)) (node (lf 12953575599) (lf 1130504672546062372) (lf 12953575599) (lf 12953575599)) (node (lf 139104396091621) (lf 9003056044246666379320) (lf 139104396091621) (lf 139104396091621)) (lf 3187075)) (node (node (lf 1044936279962468516) (lf 8264916051025648255006) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 15906414733) (lf 129752774836304) (lf 15906414733) (lf 15906414733)) (lf 140204310421687) (lf 17046986878)))) (node (node (node (node (lf 1204363) (lf 810740296400142376) (lf 1204363) (lf 1204363)) (node (lf 90673421238057828838834188) (lf 9371729708147047514152) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 16309215443) (lf 1130538761970434152) (lf 16309215443) (lf 16309215443)) (lf 1693418338057388088)) (node (node (lf 1155085) (lf 6715371526736136437776) (lf 1155085) (lf 1155085)) (node (lf 103916265447589) (lf 8265006136212335362102) (lf 103916265447589) (lf 103916265447589)) (node (lf 123159866687700) (lf 8707745985290935238668) (lf 123159866687700) (lf 123159866687700)) (lf 3326217)) (node (node (lf 118208171532435) (lf 117659019165736) (lf 118208171532435) (lf 118208171532435)) (node (lf 1548459) (lf 140754333827084) (lf 1548459) (lf 1548459)) (node (lf 7852564549) (lf 882795692287361060) (lf 7852564549) (lf 7852564549)) (lf 3424585)) (node (node (lf 56628003282983) (lf 139652339056726) (lf 56628003282983) (lf 56628003282983)) (node (lf 11953940565910847266882) (lf 91269867634726) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 139654084772014) (lf 1108004263508508752) (lf 139654084772014) (lf 139654084772014)) (lf 810737552788455440))) (node (node (node (lf 9463472261) (lf 1144008874291871788) (lf 9463472261) (lf 9463472261)) (node (lf 12819226791) (lf 9371846801737359360040) (lf 12819226791) (lf 12819226791)) (node (lf 121510599237829) (lf 972852292208410632) (lf 121510599237829) (lf 121510599237829)) (lf 141304224653501)) (node (node (lf 25840603750411) (lf 9371756716550672252944) (lf 25840603750411) (lf 25840603750411)) (node (lf 65424767508519) (lf 9372026969911710318676) (lf 65424767508519) (lf 65424767508519)) (node (lf 6510321693) (lf 972878680487821326) (lf 6510321693) (lf 6510321693)) (lf 3277079)) (node (node (lf 1269899) (lf 98967723868206) (lf 1269899) (lf 1269899)) (node (lf 4362575917) (lf 134150821412878) (lf 4362575917) (lf 4362575917)) (node (lf 7986798631) (lf 1153040262869221412) (lf 7986798631) (lf 7986798631)) (lf 3359067)) (node (node (lf 22542605918217) (lf 1144006672784883740) (lf 22542605918217) (lf 22542605918217)) (node (lf 14362935430) (lf 101165472284728) (lf 14362935430) (lf 14362935430)) (node (lf 9224480056519836713138) (lf 1153051262549065832) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 11678277678))) (node (node (node (lf 2617434119) (lf 1080969474624847936) (lf 2617434119) (lf 2617434119)) (node (lf 7583834157) (lf 8855337969871575646252) (lf 7583834157) (lf 7583834157)) (node (lf 1761367) (lf 828737103596027912) (lf 1761367) (lf 1761367)) (lf 141304358904033)) (node (node (lf 9731940489) (lf 11543085084) (lf 9731940489) (lf 9731940489)) (node (lf 9076653869361651925158) (lf 85221278613512) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1843297) (lf 9076770943156391444500) (lf 1843297) (lf 1843297)) (lf 3162407)) (node (node (lf 12886196368) (lf 131953475846196) (lf 12886196368) (lf 12886196368)) (node (lf 1564735) (lf 1130537656821645332) (lf 1564735) (lf 1564735)) (node (lf 1941739) (lf 8560172056890246201400) (lf 1941739) (lf 1941739)) (lf 3309929)) (node (node (lf 7046766601) (lf 1144030862041055260) (lf 7046766601) (lf 7046766601)) (node (lf 13490495625) (lf 1062957274601717828) (lf 13490495625) (lf 13490495625)) (lf 1135041812513980596) (lf 14362001443))) (node (node (node (lf 110510650499207) (lf 98965710602256) (lf 110510650499207) (lf 110510650499207)) (node (lf 16308920467) (lf 9298167915131978907694) (lf 16308920467) (lf 16308920467)) (node (lf 16577650839) (lf 1153040260990173192) (lf 16577650839) (lf 16577650839)) (lf 3227907)) (node (node (lf 10182981059645083369476) (lf 100066161770526) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 11511056563710617616424) (lf 698140415009931276) (lf 11511056563710617616424) (lf 11511056563710617616424)) (node (lf 106994141370981130044981282) (lf 1153056754604359702) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3522875)) (node (node (lf 88255274414891845003001860) (lf 138551351017536) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 12819292319) (lf 137999715794980) (lf 12819292319) (lf 12819292319)) (node (lf 139104396091565) (lf 9076897063737167347768) (lf 139104396091565) (lf 139104396091565)) (lf 3416479)) (node (node (lf 1044936279962452104) (lf 8265096195010743402526) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 15839494284) (lf 135250333057104) (lf 15839494284) (lf 15839494284)) (lf 139654554599606) (lf 95668450738204))))))
set_option maxRecDepth 524288 in
private def p29679 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3c142aa4f1f83d63c142ab4f198b6a18ec2ee4f058b6234da002cd2f1e0a34b40028d0500b23c6468980790d3a1d2437386970ef21c4c78f83dd1a3e0e5c7774f1f80b205a478f8d350a7e3c8678d81a29e3f3a9468f85291e3b3bf42aa4ea5872e00bc1d28ee908563a9469982a919a53c6e11c8cb09e333c14696860f0c2a34dc69a8d330b6a149c7894f1788fe33b2789c5af0caa1554227c3b70bf900167828d2d02e2113c6898e4703d633b40db805705760b5403c8d350d2e1a5423187790eee1c4c35d811b001e00140f586071a663b641ee83a31a3d113e2278f129e2b083419c4f139e0a34b430786151a6e34d46998f118b6a3a7a787c02f1dd13a9601783a51dd2109c69985271d49113e15d8f051a5a183c30a8d3505b633b402b80790d2a1ddc35d844e9e1b11e425c444f9a6a34cc2da85271a6e2dfc5be8f0b08be11e408d80e319a612e4227863d0bb93c2e32a85fc9e0b0f841df847508e633b469a805700f21a743a486e71e0a3414784c1690a7e0b0c0d24f0587c20efc2398d3502e23c1468981eb1e0f06d42ca855c9e0b1824781cd331a6e149c780c5af0aa93bfe02783e707693a460b482bd1d2201e277ec5af1a6d3bee11c81a28233038c08c4ef983f6246a77bc0130036111c0834ef589463bce2788d369de3141c2cf4eef805e0e8a776c47109713bae2c485070bb93ba61cb851f08520e92773c6551a6d39e61ef8e789dcb16d4299850c9dc713ac770c4a5076e127a73dc533088a39ea76fc2c31da93b76016802919293b6e3a4869c85cb01941df42e385c60c941724ed98a4e156a76bc05b0132004276ac1691d893b4e03280909da30304767c6e31d9b1db43574ecb88ea0efa764c015002604aa763c01302593b1629e805f03493b0e0b480e3057a069408d8ec18dca0ae63b186be856b0ae418e82b49d7f04e431284d506e619446e6814e826701ac0db412f8266006c097419182de01240c84ebd85fa25522f3c0e5020917862f385030bc13aee29b8198887710ec25c4eb98b6a3ade29985de9d6b0dfc1c181b89d670df416e4eb18a160092757c0e502593ab6280859e9d57108c25c4ea98e021d8210ec52f1c1905f60b38033043a05f2663ccc70b4a3312753c6290c4e19c2752c5b50bc53a8e3c886ff86321c3c37f46f78ee61bda750c5ef0bd625ca74fc6550bfd3a7620d85be8ecf1de43b34e9b82e6081c0124db9857e06926bfc01d0a1935ce6bf86130c2235ca6bfcd7f0c2e36e274cc27506713a5e30486071add3a5602781069d2705c42864e91834a3a3e38686949d1b03b42388424917b3a3445e85c511753a362e385c911a93a2e03a86d58daa1de434b46f18eda1bc2744c70d0eb53a1e3bb86ec9d0b1ddc34a4e83840a09025afcbcd05162d7a740c5c5144d39fe2188e7d8f021cc63b987309cf70fa473cc045076939de286862b0b7612e273ac3e70aa91df617989708c631314318868b8efa1a2c739c74d09c518c626286309ce30d041c547718f021874346c68d0ee139be1cb83a29cdb12cc1fd4a2d857e28b2735c16702f918ce31186328c63188c3184e699112220408b88769cc718ac7314e67872e14541e283a29ccb38ac36b4e638b6e12e2730c5d90c89397e07281069cbb13341d483fa9cb718a42fd86569cb317542e7850c9caf18942f5864c9cab1d443a9870a8c8f18a41bd86630cae0d5426586471ca7157c0844e5188d638643674e4f826e138c21681449c9b134432341098c4e191432385b50a5a143204ac109002a042a049c0950026024a33ec0110cfa19ea725c4e50ca639263c3874a9c8f05c416981eb036d1ae628b817c8d071a0c35c4e4588e60efa225c439089612e2721c27d0671390626683fe9ad709d416f4d639c82358c6b2860b1ad539067208d990c1e3692720c6170c1a367a71fc0e502611be63b186f89c7b05bc02880249c77106425c4e39899a12e235ac7790d6938de23d84b88e2f1d2438b4e358ef21b5236ec5b50c011a1e34386dc813b04fc04e46cb9c6a1b2a349c6cb0d261d2c2724e358f121d2a719c4cd08a938c60ad88da9c5f386c2724e2d82e206e2715c76d0d491ade3b186b69c5316d42ee4e2789920fea712c65d0b0e295a711c6270c8d38863bc87129c3f1d2c39bc7890e6d3876361874c8dd71dfc3754e1b9ba61d3239ec7530e793866346873a9c2f1c5c3a486da9c2b13442004e1386a637ea708c6f50ee61b12459c26904a622ca707c5c7069218d2706c55f0b11382e37a87730f0138261028585030a08aa138c229067205dc13882949c0f1a3c3c14e05813e15946fd4de9869637a2701c7870ef538066e98df7868e37da6ffc5c712ad37f60b98175067137ee102822e9bf3189c1ad85870c9137763118ddc9bef188c26285c70c6937d66f0838a9be71c14361c77f0d8537c60c08357045137be38286f38efe1bca6f6c487082e10ca6f5c3b3004937a6262856b0c6d379e13a8de5840a0d5c19c4de3826e13140a24de19ba61c126efc2f912ad377626286349bb7149c2aa4dd98a660ed2386c7770dbd1a46348870c9baf0e141bb866e9bab106422b4dd38efe1df26e8c7031b9f1e243654dcd8f1e1b463a986d08f0f1e243c34dcb813e08ba6e4c35704551b1e3c387890e051a3e34786c689d304dc25f83410289139e27484a709cd) (ReplayFast.packedGroup 6 0x2df479584eb877e0e8e23684b880e7313402b800503be01cc1e083db1a3e0e5c28a802f074601da21fc17105aa06e42ce860280e73134002854303fe07e403982bb00d638b41df847308da34d42ce843f079a347c35f84a516fe2df469b84eb09711afe00284450d5f1814699469b9d521a7a21fc5ed131901ee34a807700023c7c69885110b4a152a039c057000a077c5bf8b7d00f6334c01580e300d60efc22f846d02361afc3b1869b00ee0f3468f84b9087e01ca03dc06b000a2dfc5be83bf08e611b469a807b079a347c22384a508f3132425c407b800a259c1818305035218144ba89451a6634dc12984491312129433285e0800b01ec0028c4d1a5e07cc77e40059e260714789805902d234bc00283c108f233b40348f55077e3c9c7658d3508f634b429f83cb1a3e3c6c7a98f59034511e635782bb1e2634bc00283c116fe2df41618d351e0634b41e58d1f0a5211e400983b5099a3c3430086dd0b763cdc22b44799a5e00143578f13058634d47818d2d0796347c28d8529057601640b483c116fe2df41df8f2708f23cdc66980e31e363d4c03886970d3a1de43a4867b0dce068c27d8011012e164465885ff1dae142c7904f5396fe2df47a94f1b9e363c4a781c6af057634bc00283c11e053d6e0348eca9eb31b7c3bb8f578d2a01c27a9c0d91e0a3252357cf1300b205a4658823903421b7c37187770eda1a543578f529eab01a423f83be9ea73c4c02c8cb101a608e479880709e9b034c0384f139e26341278ec06b1e0d3c4e0358d2f00f600141e081eb1e0f05c47834ee7899a115a03dcee71a5a344c7a68ee71a5a344c03d8d2f0a4e16d469b8f131a5d3b9e6978ee700ca3c7279bc04f076a113425c4ee79a2631346978f370a4e34cc7a980051a5e14a468f83cb1a5a140c2398ee70bf93cde79b8d2f000a0f040fa855a9c9713547254f219e42325279bc005078234bc0358d131e6e07b42ad85271a663d5430a8d2c9eab34bc00283c10ab6149c6998d1309f23d4e3048d349e6f344c7a98c4d1a5a01ec6968d2f000a0f2c68f851b1e6e3d327a9cd2f00d63c7668984f91a6a3c742938f529e3b00141e08f1d1a5d3d4e3048d329ea30e240af4f4f808a0242797c7770d553bf600283c11a5e3bf42ae4e8782d23a1a78bc04101213bee22284a08df714a437d4ea58472068c371876d0d5e3bec06280991d493bfe6698f5101963cba77dc0cf1d4b3d1464a46fb888e3bfa03cc7890df60c62002cd2f000a3bec6588065189a01a4676806b1a0a014c03c8d2d038a034c747800105861a5c34e8d350ef21d2438986e71d8613d47528d1f1dfa146a03cc3e102d20714069823900f21a743a486e71d86068429f82bb1a6a3c0e23986030c02164428185549df701ac6588065189a01a40298d051a26072467682bd1d1f05a4069823900023a3c0d04ec382d2071477d46a58b6a17f2002cd2f000a313435280cb07ca3b0c0f980929d870f941df8d131e06344c1f283bf08be032c6768f531a5a3d3c0dd81ed1a0a02343eb8f1700be01140208d1f19a63d0427a8ec29e9f156c2938f4e9ea7344c1f283bf08be13e469a8f5119a6024c0dd81ed1a0a017c29f8ec29ea301040464f4f9a263d3630a8d328d4b001462686a51a5d3d2e0b881329e5f05a406f8c951962026411c805d034e3b3c06246a587ca0efc3528ecb08fe34b469a8f2f1a2607cc76c86071a653cbe1f283bf0d4a3c0e23f8d351d963cba352c3e51e0607cc76c8f350ab634cc68f850f0a4a0e5c6988091004e010401f8cd3192a10bc1d287150eda1a9410d80a7013232c2781c3e51a263d2c69686151e053d2e1f284f91e9a024476c80411e953d366768d131a6a0b040f682e312cd1176020808a88b31164257845c9e97334c6898d33056a0a3c4ab4f49865a09027a3c03f01be022a743c1a304da3a1c36f4f45807e037c0464f4387d63cca7a0c0390856038c1d2811b0e221aee3bb86ba800b14640024f3f860e057a79ec47705ae04ba79dc2d7061936e60b48db89e4f3c9c76e4f17857e0af478b8d349e73038c08d4f2f8c1e34b2795c4ed08861292793cb7f16fa009c017802b1a3e334c29483dd076a0fd421d4ecb87c23b2a790c52900960f741da83f5004a107425c4f1f81b2325401783f71a3d3c161fa84b88a3714a4793451981a632c227cc3e11c890016697800509f206ec28785570ab60f7468f851b1e0a34c227cc4f909ea3cac28785191e4234b47978f1f00f6344a797c4f509f23cbc795cd0500b23caa797c5191e0a05c428785190aaa0f7468f851f1a6616d4791c55f0a193c861f08f228a33143c27c84f51a62146428d8d331a3e3cd47978d2d1e7234d479080591e763412790c0790d3a1d243738f3b1e42341279dc1eb0c1e344a79cc3dd077e15542da847f19da015c03c869d0e921b9c79b8d05034a0aec2c885fe9e6f05c42c68ee49e5f0f7422283b500960ffc039c4c90949001669780730009391e1ee8558836f05c40db476b8eee1daa039cf2f03763cd468f81db1a26391c0398cec9e6b0f74799c5290ab501ce02b8397005e01cc1d1c6970ef21c4c1d14f3180060312797c1c51a093cb61db891a9e5701e434e87490dce3c8278fc5251e3d36e629f8db880f7183c69a400180f2000403d4f298b561552793c3dd0aa93c9616a81b69e47)) (q (ReplayFast.packedGroup 6 0x343468586ab1a1d1b7e0dd853d1a4214f40dd860b0c2216a469b870d0eb634d42a58d291a4e34ac28785110dba16d469283030dbd3ad626f8ea987260592752c48b111134866908e9d8a2a16a42a5875b0e1a34da74bc4c907f13a466918d3901ca03b466a842b1c66221a039c0c500e60e82747c10101e13a2601a8e669d0b0dd41ca831d05b9147e28f83a49ceb111c1da4e6186fe055272dc2390345389671280c49caf09d4158477f84721dfa727c0d71a6539360b880249c6305c40db802504f603c23bcc7791a2e071c6804e259d9a19fa707c72b0e2919f604c867c9bf314bc1ff4d2d88a2376268dcd2d1a36182c68b45598a4a16ac2ac4de98e2a1cac2d4840c9bcf34d428a80390eba38841d24d418916261269bc05d047214f40d14d358a2a152a699c05d0472068c76780c89a6314942aa4d2d8c1e185c6a247898b52169c6a0477f818a3b3c0d1477983ba070c68440118d6e00423bbc0bf0cf91dce25f8e4e8edb0714747476583923a423acc65b1c491d5e1f38f4e8ea70154779475180b23b0a3a4c6051d2d1ae60b386b88e8f189c730474589b2395a3a1c5291ce91d0671888e6828b04dc0a2414d827205320a8c13902a118e6311863882f7059c0bd417f82ce05fa0a3c137028d052609b8148828304dc0a04143826e050a1cfc397073d0e861cb83a0874f0e5c1d3414f8272053a0d3c169034d06860b481a0834705a40d1464f8c4a193a328c6250ca11936312864c8e7f188c6f4470f8c46383a31ac6230c6918de31186368ca7189432946c98e1e1b2237ec7530df91c063a987508d0b1c0434246a98e021aa234fc7010d3d1ac63a486b08e431d9439045418ee6150238fc7730e3d1bd63b986f48d131dfc34443198efe0c62391c7890e451a063b686808e571db439546a38ef21a8a33cc7770cf115063ac854089ff1d5c27f44ad8e8e12b2392c74309591c8e39f84ac8dfb1d1425646898e8212b21f8c72507e11a0639183f086331bf418c403d8d1200f2008c681002119fe33f80108cf319e400846858d0a004268fc63b0a5a3baa689c5070b1134160b88eb499db05bc75d4cb18c563a720bec51d02f932563138e4c81e304f407845bf8c5616fa107c173041d195e3148656836b05c40da41b382e206ca0ccc16f0331065e0b78196832705bc0c9419582de06520d8c1710361191631386448c87189c32146418c4e1902140c1750501055609d81548c93189c32446af869e377233dc3811cb514660358e2c889f13446fc4233865a0c9c16f40739e5e1c42002c23300e6001469684751de901ce03983e3000a34b2220c1e90265001611980050c2e182c3088d131a6a34cc23f82d70db90a7614e8338887f1ad407f42338882344c0398005046634c46964233888210fa116c22d063e08ca220c44f088234b2227c51919da341433d8d2d000a1abc30586111a6a34cc69b85b50caa113a626c05f02d23ce47608ec48d5f32c400281c700e6017c032853d02d23a9233dccb100e600146698d350a7a0b0c03283e3038e3b5435786e10ef219ec77f807307c601940b480e31e8a313464a46af80e600141cb8d1f1cf61aba5bfc04507be02425bec01f01751106039800516fe2df46698d350c0a34dc69983e300ca0efc23684b908823b8a698cecb19a70f8c23982e4989b00c476b476386fa379a397c06303d21cba3b0c6550c050a86744854a82170a84085472f82e23c92389c74d0dd31dfc39746df8c76177a35fce630972113607684248877113421d43a5872e0e920d2c1690349033606680748373019c0b882db037101ee2968f1880e73134039807b0d7e00140ef83d51e591afe3898073000a150c0fc8519800a1d8c28c80050c2234cc7888d368a33001416a8762887f1464002407b800a313403983d503be1c4c21f86bf00f633b403481331a0a34c436f87770d2a34bc6698e3f05ae1d8a099c1711df901ee35f800507aa077c0998d050a7a34c437486df0e021ddc3b0807a9a6300147798cb0826705c409982d51a6a118c48f443f8e2600140398543087e07e2697c02b00ed10fe0358005087e1d8e3058d348e27001403985198c2e344a039cd2d189a001403983c1079a347c28c84731a6a00143028d371a6613c422284a48a3334b403983c11de901ce626851919a61d8c689802b00e51afe02c8f0302e23412039cd2d00e6313400281df0f6a246c78180770d2e1de438986be8ec734b4002860d1a6a11cc698473b88ce12b439d87730e85146669680731d52344c28c84731a6a00143028d331a6e0aa41c9830e8a3334b47548d13189a00140ef851919da01a4072813105760b4c16b8d051a6a05a429e8059034a1b843bc87130d7e1d8c25046bf800a0f6c68f869d872e1454777451980ae34bc682800503be1afc34e851900e91a76002853d0d3a1d243738e848d7f00bc68f8ef707b61afa781c05900ae34146768efd85a604ca779c53d1d853aa669680051d5211cc765c60d1a693aa669680050c2634cc69b844909e2127a742cec3196134c600286130c1a34cc69a8d370d5716d47854437886e110425c4073800a150c0ff81f9189a077c0398ced00ce0b4c23a8e2d077e04bc11a83c107b6052c6588d1f00aa034c01780c900ea3a143554d2f80d610fc69a8d2f1de63b82697c0050ec7112435746bf96fe) (ReplayFast.packedGroup 6 0xffa7e6c13d027e20b40124747899e0d643a34cb580d632d22b7c56f0af214327e5c52f0a5a114a7e4c4bd1bea18da7e3c6f70e0d3f1631684b89f8705cc0b882409f830eb41f74fbf823e0494012457789aa189409b84bf0d1115b62bb856d0a193ef62e885d70a193eee26a8f211c92138a7dcc4bf1f5d3c861b68f209f6f12fc7d78e1d09c53ed625f8faf1c3a13927d9c1511f631b2c2714faf8696028c0a34fad878e0f146424fab9b1e31bc1e98d969f530c7c18d81ab04812a0e17c82f315053e462f58f909f4f171c2e48ab09f3b132c7ce4fa5897a1c3a078c42101e13e8e1aa8e229f430dcc26e86529f3f14c40ca4f6781e63d9a7cec6691c453e6e15485de9d4718942f682731d4619427ccc5bb08493e5e1d184a09f2b1dc435741938a62064a7c9ce031e6d3d4e0c985350a621922790c4d51e41172e2e58f529f23105c243846a9f1f06bc7594f8d8af615c42864f6d89b23db27c5c3670ca13e263c28f2c9f0f0d242e586349e37136c1b985eb1e363cb27b2c35b1ec93e0e0598f829f0b06041574f83815a00927c0c27505653dfe1fd8f7d8a5e0ed27bdc1ad05b93de626e8f249eef132c3224f7583360b127a9c3491ea618d27b9c6f70d9d3d962658f649ee31e1c3294f6f835e090239ac6c90e691dd634887749ecb19947b24f6d8bd619427b5c34f098a159431b4f6983020ac24e4c70f13913d9e2e082b2951717142e38a8a9ecb15fc7114f638b0202dc1174f618916139a7afc3730ca23d766e681509eb3398c2f14f539c160a5a7a7c78b1e9b374c3874f39864e08aa79bc4c10b8a18d2796c5c50d5d3cae70186349e4f1cc421845f18be21942792c36d1e4317b43284f1f84e601e20a4c0fd02913c6e70186508e7b1cf43c74f19821a17a41704f1383520902691c5231a453c462958f0380860652723c5291c8d325e2938c969dff01547a64efd80721b540004ef581ba0002779c4f503453bbe01680d91d163b0a775c53d0a2e16a42a5451f885e147a771c28302fd348604f83fe8eef01240ca41198d2a1aec386869702d2348415e80e309f606843bb81189daf0a2c0bd4e918a6e3a42767c1d10a420a447674d43809a350a140c5b9050132d629b805119693b3e0bf8ecb8db63b6c0384ec5809a14d415681969ceb0f6c73a4ec38a2e348a643c075190e1a5a760c0e908490336014805501993aee06c80009d3b11d41ed83be9d2301441da46d98db205fa743c2a50209393e2918d029a5b013c6964cb783ce32da6f4c40d1a8b1cac34c4d4383de14ac15281969a7b0a34290817e9a770a2c5124d398a4639ba695c27505c11b6636c80fe9a530f842ad4d2787c60242350c6790d42029a692c6db0e2e0e9a691c033042e39aa01cc039051605fa690c05f057a069268dc535032d34661ab8dfa9a1b018c0484d0b8a560652683c03b0a46340c1458d058e321a1c0bf4d0388560e92677c05d047214f47434cd587ca023265dc03f011932e6021808c996f14ac65ac1b7036a065c3b18194996714dc0cb467f9c5619fa657c53703291b6635b86d8990f388473745618a7a3a721d0c53d039a068a040c039074100d600282e5006a02042b0806307ca32d41f18cb3019632dc045803f01b6321a2b0c081006a0b941e0800507c60f941ef8cb3196a32bc2b08cb783d2185c656456180c63d1c6438de91d110206040822387ca0b9204dc2230ac2026a039c09900e518fe1ba8394859f138c344874c821709d4157408185ca0f8c172863f010a020401a806303d206d47a582cd059e04cc06382e507be3d1c0b8823d013a009409e8cab196e03a40854cb79c6212bc1fd4cab89620fea085c33909720e3c08584c702c518fe0028035010207a40318f47011601147a581b5059e0b342ce80d7019216842d48789170e2e1411e863e8ce71e2c329463f8672351c1c8863f1c4e19ca45ac20d0a1903262ca888c81030b940648081116a3452064cd1b0192345c30a8d430d56351a064cd1b0c2e184468e86ab1a31031e68281548013032400480c6992f16bc2ab4c938ac6026e04d820e916b18343098d3d1a761aac69f408187c60f9469c403585ca00140408035116a32aa647c48b133522d61e083e500ca0f7c65a8caf0a7a071c2d48d350eba38847448f47190d00d604082e50782001401a80d707ca01941ef8d091e8e340c2d48c8f081a383c744403581020b9400283c107ca01941ef8f4700691d6e29e81c70efd00d606b805d006a14f40e385a91a6e1dfc38680990eb634d46494035847201746918c97013200d406286ad1e5e388435187271cde029c20684f504b61dfa3d2c4df02c51d8629285ab0aad1b962928556874310ac1d046df899a0fe236ec38106710b5e26f816085a3018404540e78552114a043c7230d81020617283e505ca0204044808703760f0400281f70dbe32d468483e307be34e469182d701ce14fc6a28761060a0b4415cc15502bd039e0dd8d090472035c02e8e5b1c9e1dfc37086e50296025c0018e2105723ba46a180e71a8a1b74182815e81cf33bc68485e90586118c44087a5116a3ce4012837d19aa039c17342d785ae035c65b42d78a7e351416b87618ec2351a65bce4f02963a4409646df85ca1b7c1f18cb30c16184465c8cb70d5632ea36fc00505ca07dc1e083e307be1b7c683860b0c22))) (q (q (ReplayFast.packedGroup 6 0x302a060c1691e5e1c340d181a1018213ec0878678968f13740a84b1b809a3f5a57fc4c5069e18da57ecdd107152b1e03581b4941304ec0af48a9838a077c5d348938eb221e2423cb911fc609aa3bfc2391411065e0cb8ac88eb7084479f8198832f2b1c3ac807b00a602640358ad5032e1d6c573419780f601ac03483290666090456a82390efe2bfc0b48acf158e0264029801306422bf44498525115208a4423819695ff2b3c56a8329065e2b6416e81c3057a2842423c283096612dc6948d43054e2b8c566845715de10b40718031108e004600880fe9153342c4544afd8efe01ec0358ad504720ca41998241158e004c190822f15d6342c10d88a99fa628223bfc07b00d62b5411c832906660904563875906421dfc1178aeb04360384454477f8efe16ac03d83b91a621dfe0dd807b00d62b5456380990eb2014c573853d0efd224e1088892915f04ec0b04893842e3e7c5684837827a00ac57f8e8715f91d663ac8afb01b62cba3acc0cf01ae2c32050c03b0a460284691467f8a0a0092050ce171cdd01ee259807b014205c445741678b62155a050c321066637ac114816700f63f3c19482410cfe02845db8b010066085c5878b910dae1b6c71587170eb23a247ec47599fd2224c29783df106e1d642d68b46961f2cdc11c8ba68eb3157c2c4859f107616a412984030eb23082580cb7104722c8a050c1670cfe036c194833304820c846f582291f9e2c0441687ff042e02845b88b2300ba39b406286b10dce2c745b88fd11a6e2e12580c07b096622be1fd8893827a04fc02280248cff01ec09e84b3027e19fc0128799808a0fea33fcfcf00f6059c1948333048237ac5808b05037a2bec06b82390a0a206c3cd8089077e210c7368e790cfe2c74588467f81ae04ec1e785a919de2c3c1c4849702c5059e03d813d027e059c0b780430049059e0b38b9f161a01ec1998321065208a40028217037a090459782391412020c7e64167961a2cbc0678b9f161a01ec199813d06420ca409f8241165e08e43cd8025008608a40028217115101ee25983fb00f63aec588813f027a2c6c0b8802506660c8471e8229170a059c10b804f16b22b9c7f08b11004e0ecc0708b37115e224c3cc805501323fa407b867e9d772edc7e74e4583d61d826f4cde917ae0f1c5f74de987960f445e94bfb89ba3d7a5dbc4b3163a0fea599cb9f078e2e6a58dc4b307f62c6c7e78b1d8b56146a58dc07b066604f4190813f16222b9c5f98ba701b2071458d8bdb1c7a08a45c281f9042e038444e4b1b80b2071406c8029078e2c6603a86970d2a38843868e6f09ea1d4459b4b099fbe2da257fc02d00522c0203dc07b027a04fc34e8e3d15fe2b1c56882170066074c76186d71c563fa45644aff827e04f403d869d1c7a077c1e98b0d1dba3f9a34ec69d079a3f7234ecadf078a2b6a03dc69d03be01ec7e78fe116122c3c58685a916362c040168de915fd2c26259813f027a2fec34e807b16122c745994b09800a16a403d8b810d3a3f8458481df16321a5c7108e8916f20f6c07088ca96131a747e7807b1612077c09e813f176e2fbc5998b811c7a2f5c75d8e889667077c777805516652ede7e7807b0d3a2edc5844deb827a12cc09f8bfb9c7a0fea5dbc5a11fc22c7401481df027a04fc2af85ad16321a5c76d8e210ebe2e540b785311c7a2edc2868be91d1234d428f853b17f616d45ff4bb7827a04fc0b78e3d004a01345ab8e8916a92c6601480cd163201d258ec1df1dde015458cc0571fe22c82584cfe10b42077c5878b0d16362c0428b802d15fe1a5c76d8e211c6a1d7c0bf8eeb160a05c458c854b161214ec1ed8e4516392c662d081df05062c040168517064212cc1d28d35084e172429d8b190abe16b458e81090bc12bfe03a805715fd2c6e0ef813d027e05bc2988e3d004a2c24013804d15fa2c6c7f58aff9fe22bfa58dc6971db638843af851f1a6a2c6429d853d0abe2c6c58285b51d251a7634e8e6c9723074c761469d958e3f3c199813d064204fc71e822915a2085c34e85ad15ed1a7609e813f15be16a452f883b075a009203dcfcf066604f4190813f0d3a01ec56d852f1c7a08a42af861115de2bdc31d8b8d8b5a162203dc1df09063f3c199813d064204fc30b86110c163bd471e8229163a01ec58c8b8d1dde015459f4b1d83be2c6c5c88eef00aa2d0a03dc13f027a38f40ef8deb00f62c745ca8eef00b22eda6f5c13f027a38f40ef8deb163a3f945ca4deb8c7616b4297813d027e16242848dea9deb12cc25b8bbb17c22fa477a8be48d3b120c7e7839d0c2e18443058f9b03be1a727cdc4b3096e2b645778af715e63bd6296807b0b6a18ec7cd84548d3b1a7477a8ff49fef1454737469d8d2e388434e4ff5961a03345974bb78a5a16d403d8bb71fe7157c74940e7827a12cc25b810701ce04127f8c13d027611d40964fef831608a2758c13d027e3ac275dc7190d3e3aea794c5251e51288615f8a209fdb0f9c2ad4feb80ae01c27f4c099019e029a7f3c0051d861b6c76d8eff165d3f9676186db1db63aea7f1ce350ddd3f8606e80d916193f7e1698ec89f67135c7d94fdd87a62f4a7edc47305c13f665cd823916553f5e09e813f02de00927eac36507153f4e7e981bd03a22b527e9cb71038a2b427e8cfd103a6071c5b84fd1970a06f45d34fcf8966) (ReplayFast.packedGroup 6 0x16ac286859f018202e42c4406f9bd201643b0811916aa2de45e980dd1a5e3b3c34a8be10e1a157c28685b517ca14fc3a88b2a8073144c0378029002601ec024804700961d8408c82130072037435d81eb02ce300a01cc1190052004c03d804900de144c109804b004e1d843ac875b106e000434b8e211c6a00e45dd8e4f16e900e6009807b0096011c02484b709661154013803901022de201cc761023200e476b8d3d04222f845f485b11a3d20de5eb8b811786148c77e40398a4600e23b6c87f01fa21d23adce4502311d66037801300f601240238b4d00962d54013876100021b5634b8e211a711aee5e98b57000a2efc6838bee8a2701bc014801300f60124023804b004e1d8408c8b9b16a22dc42918b9f01ba000434b8e211a062e8c109c3e11e5101be014801300f60124023804b042601bc5998029002601ec02480470096009c08c85250ec20f1c6f48b57000a3d6c136852316ce2efc7f586d5007101be1e381190a4a1d845cf8b5700de0f1c1e083bf08be37a400284f91eb6148c5ff8b6701c609b45df803905821b4c35d811a84db07ac6944213802601ec0258b9b042603745e94213802601ec024804b16f2011c5aa80290782009c3b08de9077e117c27c8f5b17ca2d9402b8feb01c63b3c34a8be10d763b6408d81eb05822eea014c06d023200a410983f70d3a084c014811907ee2f6c1e38bf28427084c3ac8ba700b200a41368bdb005e1d842898b188eb3084c014826d17b61d8409d8a17008e01245ac8b850a46144c77e8759178e015c5844759842600a41368bdb142e01245c28523005e1d84643451381ba2fca136c3f70231084e01481190426144c017826c8ea7034c03a45138426144c33cc0d3165d144e3b080290426046400086971c42144a152c0fd11d1084e01482a5042619e42d4804b01ba0124023876102321d645bc8b551656145c02a80750d2e3b6c71a875f02fe152c148853b17c21d4c5f247598b5203743b08e6702761c64710869f0eba01d469a805500ae14ec5908b4305b63b223a9c55f0b6a14b4749467981ba1d84000802904260124023804b002e0a943b08edb0ebe19e43a98edb0ebe1a5c710876102322e6c5a885a90abe147c69a8baf0a7614b45d985b50a191d4e3b08edb0ebe3baa33ccb7916e214542d4853d0a95084e15280290ec2046450b83f701ba19e43ac80750d2e1a54710870d1cce2e6c3a982128eb304f409f805300b200940b78b708cf300a415280dd142e1d843ac807500aa19e403a475982320fdc3b086971db638843af8e671dd62e6a33cc059164d0a96014806d0232009c017802d0056285c1fb8b7916aa14c44f3822703320a940fe45139fee09b61fb8bd284270fdc59540c1819a030408440cd86520cbc25b85bf0c76195a060c55f0caa16b42cf402980f601b43b0806b005207e40708892805301b403d806b0eda07f403480530eb203840668029166e0f4c59740298ec203041e98b67161a2e7c014809904d903065888b69174e2c3c014809901810336034806b00a61d840668b1116d22cdc5d38b0f042503363b0801300a601ac0348513165e2d9c5868b9f019a00a404c86788a27007408c855f0a621434034806b00a61d842d4875b164e2c8457d853d005201d434a8edb0e1a1d7c76f854b1686144c2da8b3e8eb701ac02980130ec2033434b86950d461c3469b8b050052026408c8531002604ec3ad80a6819b01d40668836915338bc31b476d80f601ac3ac806d0ec21db458788a90772038445148a987a62e7c11c8b2e8edb0ca403d833300d609044894761823206ec3b0876d11522b144f38bb6958b077c0e88b848edb1d843b681bb032e2b9c4f381d315a11d860dd876093cf01244f341678a4a059a537cac514de2b9a562cac5174e06fc5c24ac5839a07645b84a6f95aa070456849e78a62089c0ca476d8eda2716009803f00f519fe09e813f0cfd1db603281bb01161b6606f807a823304645fb44138a420a4436c426d847203060608f56842700a4066809901821a5209ace2b0d31046609a8b91162a046419983210456037c0b4413595d604d459d805501aa04645c4802d17222c543b6804b07820f4c1e88c19181614a473a83b516ba11147678c24826b2e4458a876d00960ccc08c8b8903a22cec02a80d5005a2b1409a832900ea1a5c34a86991c6a1c34378872b13ce104c50b8bab048234dc72d8239183213d40d0826d04d60f740bf8273067e0d8410989c500f212fc3608146942f04f409f817100d600924f3c76d0b4216a428d8c188edb12cc1fc4765845605a215ec52300763a2c7354169896604fc05d804b07f104665c88b15027a04fc0b78049004a12cc1fc806916d62cec0328aeb00a604646e88bab06660ca409d8169048208e40e289e7142a0eec50b81170ed905a659d80d516d604646e88bab17222c5402481bb02d2306429e8765179608e43a985a90dc61b9c3788edb04d601d4108802b19da0a945ae416996d62cec5d5833306520cbc1ee81ef04822f2c16e8239057a29ba08ccdd11756350c0298deb15d60f4c1e383d102d230645ef8c0b16d61bec59d8b5d01aa00ac71e81bb03de3fac08c8bca9c7b14ac6944deb80ca350a6e8c06b1a872e4458a8d2380923f5a5dbc06b00f52e4604f8fce8cf31a5411c80c082d30f4c1e88c191eb6)) (q (ReplayFast.packedGroup 6 0x9444a54e2f802606c2715c0cb02c92e8e6f186af01e62e8a5e5c3871795039613b80e5055d385e1a186349bf317b43274deb89a20ffa6f4c1810459379e2c0822c9ba305dc1584d738afa32526b8c5811a05350e5ae87909a83289c69dcdcd029d34e65138f19029d34de25784009a5f05d45d34d0b813e1452682c62d04120ce25c8c4dd17210b061608b5c9a07027c7204cef898a18da676c36f02a132be09e82771bc93096262834f1816051260cc0bd06de2d62605ce070d5d28be17e8a2e887710ec1594bff80ce06d25fbc5dd05652fa6179896c945f0bcc5174be58b8218725f0c2fd12412f7e2af822a97b70d5c196829b04512f5e128826914f92f2e7168bc780ce05525e1c09f0a3d2eee13489a0976f0cb418f833311692ece196831f05612ebe13c85be97570ac4159804d03292e9e13b80248a270d342628513167d2e8e2e082b682d312cc0b483fe916b37f445a8338973f01246854a7186c60d845384b9b84f20ce25c8c0bd02a114e61d785db0a712e262818600846308c415b4b7986ae2de20c6c18d04592e1600f81309703062c1164b7984562dd614c833896d717dc2864b55899a2d525b4c41b08a52d961b08df496bb1a441c54b5989b605425abc37f06712d561d483f896a3045c5a6c4db029d2d0e0c481fe967f13147d74b3b830208146e44b378e7e13147038fae84630cb41184b338b1a1432597c18103fd2cae102822a8b1f163c2864b2786863f22591c1c719dd14861b8865281cf14840734b1d80563faa58cc5291fd92c561ab8f68962312546a04b0f80ba396a340c3990d010fc61cc83f0944f137451345f186da17c228fc34f0a3d2c3626483fe961300ec69c4b0589823e1a580c3cb1e1d2bee0308eae809f013c73a4af380d23a72577c1c71a6d2bae6b986050c1a182c6b84adb80a232ba56cc3551f3907c60f88f1095ab01ac1df4ad180a233b2566c3731b9e1e1c26e8a27029e17a4086848095931dec562c7871f41289e1b98650938b0d3c26286c31ba605147b386ae912706a475945f189b217c2422c3810cad210e2618fae858313746e78787029e0b0432848378706055240dc4d509c51e6e6fc83fa8ebb134c25f84e28eb7049c7304759899213ca3abce51029d004604c803100211d463128e4a8db313442c383fe8dab138c72486508d770df4789469d870e195a33cc32d063a0604115456186863cda28fc4c5028d14560a385138d921e1431b44f58b0e32521f9c69302a10e861c3815485970fcc25c42c98a5a3fca150c2cb062a0b22113c0590741079e03181ed0ead068e1118529032f39e408cc4cd1c75039e148817e818310bc037c291144d00e60348ff080530a840d1402782320ccc09e8329027e00a40138039032e2b8c5648adf044e0fdc56d83c303ce2b54120823900de03044218513004903060f38227023204f409f806f018205bc27a40c18052009c01c8227032e04641fb83290666079c1208ac915aa08e403785150ec20ee419483330482030407381f48a2b2b6c571813d096612dc09f8acd08aa10ac42284f5877200920f3c027005200e45718adf044e065c08c83f715b60f0c3b08a1703ce011c5688acd1a0e1d6c56c4227804e00a401c8ae315be2b9c1e78ac9032e1d8408c8227142e2b542b083f715b5089e5718adf15ce0f3c2d48197096612dc009804b008e2b6c1f78acd08aa158436a842b15aa2abc6f3853b15e6165416a8e2c807300e403286d88073271409e813f00ca3934032807b138a0464113851507820fdc09f80bb04221d84199813d0652090427a803916021e6c01240398ec214541e08119138a019403d822707ee04fc05d821109ea00e409e808107ca2f6c5e980250b521e9a27ac679010213d228ac9c5054902062918080854b01940464027804e01941f186ba804f00a43b08119032e0a941e083e107b62b7c5738adb0b52145434e8a17004e011c0248acd15a2147c577852d0ea21d742a5853b0abe3a4c2da8af28ea33884733469d87b62b6c1f08ae715be0f043a842a5854a00a40cb811907ee3ca434e8ae6854b00a408c82a51e522b9a152c0290232065c56f83f715b61d842d482a5142e1d4656a856115910a9628a8013054a1d742a5853b077e11cc57946d595b2065c190832f008e012456682af15a207fc69d42a59c6a388428a8027008e01241d28acd15a20a940bf46bb9e8a01ea113c13f044e02ea040c03b0101147e28f82911a0919e65e980d7165513d600280d71645084e01d85231cd5030609e813f1036009201cc13f0b0202ea014c039078204647948028807300e450b80c100b2015459340c1865200e450b83330482030409f813d0cf200940b78eb1042604641fb876109ea2cac5cd8b79047200b44218075076e1a545f4870d1e16396c29f8be489eb05bc08c83f70072285c3b0802f00ea1a5c34a8e210e1a13d469c8e6f16023bca33cc0290232144e29285ab0772155227acb71173600b427a42139cda046458e802883cf079c4f340c181ba19e2040ce6f1c2e39aa037c01300f60ccc1948241010100e6009807b0052046401c821300b20124023804b004e005c08c85250ec237a403780c1169a2d5c06e84f58daa01d2060c04b1bd2016401387611a5e1a5c34a8e210e1a39bc3b0811909ea068c11a8081802e149419084b30abe) (ReplayFast.packedGroup 6 0x9cc436905305260a5c83ec5c9157921b61a983770cda0e5436487851c1241f42b28cef10da405a83ec35306ee081459581e30481405e266813b1ff218ac80b507b840a1aea83cc33d20c535c66b88cd4a0ef1b0c81b5075a06e381c58250738b0216ca838c34f0f161e445aecf7316b941be0b7817103ed35c66b88e2aa0d70de418583949ae324847c48d7120de41aa708c0fd1c2141be1a9839309e941b60c180b9045941ae4a5837906a60e543338edc9c2b04ec31384d10972113c2c3843920d638526b8c67912ba35c4477506b817202c47f881549f3b04644cc4d719f3a3e2433689a31bee1e0c34790370a3e35c44c8506984f60b820d2c53d0349419e04f822885270d1c26282931bc53e764778f8906a6415c4d2896d12963e743bd90659bee268a7cec5ed1f39418e1b3906185f20e2a82fc57d0c81417638187871ed93dd62f68f749f133e2449b4aa586c20d9c5524fed8aa616ca7bac36d05de09cc09c84dd144e3a8c3c682010dee3dd41204f899f1216547f6505b8aca3e8a82cc2010336090282bc375060a0e5282ac4d10afa0ffa829c0fd132141462da85fea09f1aec7fdc32d1ff537366e6830506e613740a7904d821a412e35d832d11253dce1a78f729f3f027c7cf5049835208cc35d504785de25b216cc2d90481411613d8338a08734e43bd8df6a083381481fc78b1f4140f66fb8e031ed940ee295822ca0731b243c28df6a06f0d1c26180fd0289172e26280fd0b9540d6382903386c20e2a702c34f098a1b0c6e98e0485271b1436486f50f0a0a4c31b81770aca08aa5a8c36b16a140c62e38c0aa05f1714605502d869e1314360877b1c0b147c70286369e9f13147a78f78a05708147c3c3831f0d40a63618144996701446594f738d86374c6f1828f0d5d0b1e08b84db058e3dcc0a74281850203ac41b50278a4e177a812c3770729384670882969daf13141a78ed70a3d346e117822b0092346a811c1d303a2318a560c049008e0aba551cac115462a92560c5ed0bde2b027e4cfc90e0540863c38f8aa03f004c0834fd786b23f5c324501d9cbe3ff280dc3591f7a0136159804d0561406602081f4a02f106c25c50158c06360a809c4dd06e6053a808c3590bb2133c3244b4786e62d1a807c3b3020638ca200c4cd0801403602283fca0173ff402182aea01334e438150079322124c4c350058f0e3de25f4cbe912f5072e0e58c5a945f28bc4bd5003893210641d48e329f1f048c7c750018a5a16220c7c18f0569350e6a186529ff719547fd4fff841602727aecfa106e613747ae4ffd855e3f740ca4f158c5a3c527fdc23d05bd3fe62cd850c9fef106424c8ff5899a0ea42294ff1824604740124f87906e06dc03382408cf319e47f68f868cf3165433c4fed84c226825cdc62b173506de0db82409fd71b0c7d74fe787ee116a7f2c5eb1eda105c7f1c73d08cd3f8621084b89fbf0acc7ee8e630bb934e626e83731b9e1e1c69c4fdd855e14d41594fd980d204c27b3c58d1ecd393e1bf8e4e96af09d45ab4fd7856214c45d54fd183ee07fc0318e2c9f9f0e541bc81609f9b13442be86489f931e1c5134f9f8aca39027cec3691d653e6e6f086ae8cf319e47c4c94b048e24da7c3c679126d3dee347878e9817302c59f4f6986f619841ca4ed78d923b5a503c36f06e2281a7b3c50d0ade3d7e29983f89eaf02747df4f3f9be60e2a79cc5ef17c3105c3abc4db0ead2f1e2cb8fbc8cf319e47154a7d97c225ea33cc67906ae29f40c08bc7040a161c1154ef39fe609025e3c67906ae29f41838181178e268412a894a978f199c2bf8f39072929f65e38ef314f90a9e313835716f208ac25982a70c913bce065816106ee3bcc7414a7d94fa24826fcc3691bf129f653e867906ae3c663338d72978f19e431380cb1e3222bc3b18f1906ee3a0c66a8bc7036d3ca605c82289ceb0d5c0c58e749e33248433c835719aa0de41ca866714f93c4632b859716d506c600c81b09a8317a40868d4094fb09341338a7c9e1f076c0ef81c51a993bf62f68d829deb17ac5fd4e87869e378a33cce870cf20de466a4d3b86e6137469d8fa08cf319e47434bbb990a074c628467999aa2eec33c83071de704cc0aa4aa38bd62a8a777c62b0c5a1432728c59d0cd919e61ab8679072a16747284eeb98b6071c6424ec384ea0b725ddce830cf32eec33c897a97470d3c5d146798cf20c1c7614515869e131428a4ed78f0a18e2722c03f011519e65dd867912f5335606581608cf3268c66a867911dd33565638cd49a1717741584cd59346032c76181610cf233544e3467983020d5c1a78679162a0abc2e080f30d5e381c6f14679898a0d3c19686791be215946854cd59d8606040fa8e4503ee0d5c1ca813b19aa3b5c58a82af1a0a149c775801b003a041c2e9850c9dd7032c04685531dbb09544d04ed78cf216c41d0866c99ab06040fa8e4503ee032c0308cd49d9f034c62f4ec3929609344904ebb865a08a2722c18106ae010401f8e449d671e1c3274e9d869e378c3648f889d17109425c4e8989b60dcc2f881171a752e461b78b909d0f2eec4bd4e75807e08a2737c06105a200540984e5b80c606da728c5950cd92e465c88dcd9b9a3e82727c1231ef538f67df8836977738f45dd4e4d89b21482725c3831bc938f62ca8e3c9c8b37c419682ae9c7b)))) (q (q (q (ReplayFast.packedGroup 6 0x127c5ba8b9b1fe2324c04b909b15aa0f04061840d1ac5030e393872d1e5e1be417f8cbf18c201540614ccd8ce23ef445384af00d63a4c06381b9175d332e75a84df0b5e42d41a8837902aa3b842ca90bf158e3d54629906510f237e45068ccb0c1a33326b7d09b1ade21e285fc3ef15b60edc1dc80e51f8204c413a901c9e1f0d642c684d11f9a42447af8f0f076942f60118424a17709e465850b981d2041a853c16f214d42de57280dd17e142d62ca886ca1670d9c3a849eb93d63eec4f84277802a09dc0808ffca10b12544424e8f883a3a3a467c279210923064678fbb118142c61e68d8496af04ec5ab50af8afe4042856c107056942ae02583b4a1530d040a350a782e608aa852ce9107f9428e2448888a14315940134d6f9ade076c0ee8c7c9adf31840ef8d6ea137426c650cc7101b2328284fcf5505bd4276293852b0561426e06e8c3781b630da6abc1c503be355a84cc5290769425e1838670a12b2654242899ca127386c31a4fdf86ea0ddc28c48959f762252787c017114f0d647de8648913f229c7dd889e9d173a2c7ef46d589aa1b52629cf0f2126071c0ee8c52a1273c3c62c81c318c5424626883f89d1709dc19882791d15423e1b9836b12e507ee0b7817103f541fe0b7907ea11b02d40124e8f84ee3a3a4dec4bd097e26f2845c5311e0542262ed82b0a10f008c28650858ba632c2156cadb08aa0ab42295083883e17d424049dd897a12fc25d89dca0ff05c40fa507186820cfc1a189c09f63135c7d8814ea0cf12444754b75891612444c7429f853e2dd236ec62904ea1b7248bc91705e62462832c49512352aa6245849115513e762e28f94974f14ac2ad4a4989be059244ec4bd1c2d21b644e886c91a337f45d38338919323441db8491092a2322468c48b09222342506c0d301ae31c2436ca4910da3e745064a499492284c12c88b09a1705bc0ba8d0aa0b712444824d0b8a16141468550538ac20d0c6fa5039892224727cec243048e2282751c48b1269382e12689429bf332fc0698c609afb0acc2da8bf79fba2fda677c25104c6244a5c2c70109cd22764e3889d10f9271e128825d125122ae00c8b84913b0914125889c90db093412188aa858b02dc72041938972106c7fc410983262684084859d19de24820c9c2c510da26840c9810919de0ddc1028f4b048121b60848920832721b44ae419195b6064c0c883fc90db0dd4436862706aa0e541628109134224844e3907f19df093c4a549c78966416c3b0486da0a60b14477815712122694436894b1bc6268a436c4dd0a421e2c6e99064858b2684084892104b624da084c2c50b3a04241bd82e9072a0d4c84189a0821304244ae46ff869e1b0c6e9851f19de027c7054109a0a6055c162837b0cae165c2ce89c70dfe0d54477896d04e61f9c08484cf0526264237fc9a313421bfc1a990828dff26844a5890911de17a44b68d7d04e60b1c3f389990bea40e437f850d10da08040c290669afb092449b49c786f62684182905706aa0d4c4d187e7126e271c78842938b920a4a4e3c5c70ad636042968d7c858b25744d289c720a6055c8388f9d210a0b144a58377208e23ba162c4dd04e60db417488ef068e17b46fc8ea317f61e3411d86f7058942160ab89089f3b0c144b649c7938e414c7ce895d134a0d541ca837706be055c8388625121213744a585210f161e343c786f70da22d1c4b6827311de17b41778347058a08ec18c4f9d934225740ab8f9d06a626944d18909158a1dec477873f126d3e761ca8377134a268c48484dd1f3a14844a54f9d86560ca43c5878f1ba61b444b68b0516a23e744c85083926e4206124894aa0a709c444549c784e2415c1ba831d063e0d541a9888b02ae3c4c4e34a7f9c0618da4e3c9a114fe242449b82491502271c69c905294ff29fc1248a6a852f170414b507f840a0b3619c82cd048141f62928e0c95232a4483e8a9a9523171c54841998a620662163c36b058d05261a384c3029141c609b81391361414e3bd873ea08f0d1c7ba42719342099c1385041838231ca548c5c5152140b60938836a02f0d0c31b4fd1883e12e27e3c203068a0c626a0c5311fa10a5e079829691270df40d4837309ba224c6a082de9f13157c2cf44f586b613d2794c27306c240cc7e382c49e3f060c7944e1186b60ce2149c3471c2240da138ce2b04e21674149427184e20a4c7c48edd8cba0d4c27a427192420a4c7c48edd11de09c466a4e0b8aca08b21b4c3691e3d09c633c895d205a268c4a5862906a60dec09d904704e2080437fc623068e04dc4b6836904e61bfc80b4271868e171c8328e0b04e140b604f902d10d93b761498f8906a6415c4a586611db940b636490178f0a41927abce050e090a4e14989a49c7b0bac8194e0986b6161c68d844e9bc70d4c8204293852624826b8c2730529350e1b38d429533108c2df4a87a0e2194a426ccc901a631ea149ce2b052633522dcc32f19610a4e47786791f1235c4149835302760ddc1028627067237f4704844f0b72178c1a98e09202d0a4e1a982050cf20a4c54d884d205a1e1c83d8de3150e08a42f8818315323d5c41b4de3816202e4426907b150e17c471e8a9885270d4c7048205052621b404f822902de405c81b834720a6378c55e486d8a3e268a149c5950d8a1bd41a38353040a19b482b904712da) (ReplayFast.packedGroup 6 0x448e865822aa2430dcc3964fad9f5a3eaa88fc34b0436051a87fc42921fd44768658335064608aa5f0c36b022e2f8288dc38902c544660bc8034a22f39541c55115898617246f6511386b615fc3215111a06e1cd42194b2b8afe2caa886cde11fa941761b3905c8c7f0c0431f506386a2443282ec33d20ba418a163c27305de17bc163510f8a7e069a6f9cdf30289443613a83010565442e13a830122130dd416e51079c3a139a882c3710e59440e3a691019ba62c1287fc42b19d143f6265865b09e543ee7018560a1f30ddc74150c98a3a4322827c381209d2e165c28782a1ef13443224e079c0e3a1a7c2c27506ae3e1287ac16b02da0c621f9c36f07e543ce1b3838a9c0f381c57f50f18b8203cc61250ef813e1452876c0631e2d43ae02a80d507a601d27f4c34d0ad612f431b417d842e00cc0be8e659cca3fa286fce230996058a1d2c03b074942b626590ac996b01448658a17196943465e886171845433630990e7181d304686690d1182137d61a78df515fd14f627890de80b3073429e80dd0b520162874c0651a4d439e3088617179943965fe86050c22300457a8bf0a1c70dc425e86d49733071c0ee8b98a1c318ac31482d50bfd1ade3028c2e8d4f1adc3534fdb9e963f6c56a4af58c5618a48704ae595c20f3c5724af195e21844572862b0c52181457a90e188e617f234dcbe30c222f622a5caef166101662a5869b00b1437e1c98ea6a1bb2f741e38bf48bbb11142ee50db8c4e18a4278866ca1b318ac31485fea1af11242ee50d597a2183461850d3a1a62f641e28bf0a1a70f241e78bd4a1a3182c30b8bcea19718b431584b102de432c286853107f1433e23b85fc976b2e643068bb4a19b18343058bc4a19718b4315816f0a6e1432856c3552159023e03181e9011d432610c8e6a805301740e382390a7a00a216cc32d05b1428e1b384bd21450fce20480bd07e5431e1a6856b03f50fce26b84bd07e543161a98e04a1871b0c6e987010ee71dcc35750c185e640ca85fc28b051a33a202cc059038a01d285ec29119b142ee242875ca16f0d4437c8394a16b264c4d0848f1311407e00d901ea15f02dc11650ad8cd219126eac4c7092e3752118c357030208c2855c54705ea1882851c34310361b543a687551ba61a4484dce170c120e2a830c2791ff13c661aa8f189f8312fc43a4f418b0617543244f0f86e63db2758c33d20c13aa632e867a9b97134c24584e29ac70d1c0a24b4386e21b5254cc3052091039e01b80e684ff09fc54c4a418666009c2b28321045d22a6016800481a30dcc3a8407381a201ca17fc3971e8107ee25e88a8812f025c26f85910ce20bfc0fd45398682358a0fdc4df02c6025e1c981fb012e126605b80e083f707ec33384df02c60bfe09d85ad20220d64313858d1e1e13447e683b705fd07ee04b80e10a7216bc0ff8187168607f40fd859109be12643384a33828e278a24cc59519260d441c68a17093114e626f85910a7219c2396c4d50e5a138a4f5c47518ad14e6520838d012e055c1a885950b5e16b42c880e119262b1c1dc83b718a626f44f583ef00962b6c29c8d2f07520eac1fa82b11a162ccc7588e628a73007c010813f17362ccc29c8533215927ae50184df09063b8427182770e9604b46e787871d8628cc4f54a41871a025c0ab85950b5e16445638c531d5241944de8dcb1482249a7b8c98d0912267a754cd6b1eaa3b0a745c1710add31f623f8ec298d331a41e28c7c9ce30d3431a4df98696051a6e5c4d509ae27c2520c9eb09c639247d04a339f4228cc5a88a409ac73cfc0a34d578a5242aa501c4d509ae134c5014097812e0b5a676c6c30a3e027c1ab822f065a2712666c9c50a3e0cb46e54ccb86ca39c265fc0bd19d9318683f855a986b034c06780d7186930ce06e80db1865315e03483be987f006400980ba91830f4c460449997362cca21dc49513190ebe851888485ff12e445385d1217906fe0ec81bf1aa5025e2c884df012e0bfc21d83af215e126221dc2ff0b5a0ebc1ed86de875f137c77082ff8b5e10ec2ca8097165e0bfc62983af20ca21e4506ca0d1756037461f443b875e025c2d6859109be0e4c33890af1e1d0ebe04b83570b5a429c2d7813b09be0fbc7548c57075e2ccc31582790ba610ea62bc5af09be164404b85ad0b1a0fbc7548595165e0bfc62983b706ae04ec62b866706f205547e08b7510f2397c84d83f51d15315e1ab90a70ce213444534bab941a330a44fcd5718fa071c62b4499913e19c204bc0970932137c524889f86f2055423a84a2812f025c24c8bab0b22137c3388379072616bc2ca815502763d5403480c3077e07f46298d6b137a419444f90b702312ede19a8bb6975715f48084499812e137c0b2835106f20e4c63084990b1a16542d78155027632fc5d585d3089210dc599833102de0aba65fc1550a062d0c785827705fe35ac7ec4c6186f205541c983510b5e16542c683ef075e0edc5d585d30d562ccc7498d6b00463f625d5cbab20fe07f428681b921752eae13b8bab04ea3f6204bc5ad012d1cb67b8874a8e4f13547c546f9864a0c6c15842ff836606d41bf812302a9030e28c875b15a9025e75a814b027616442d0828309be332c0dd907f0b5e16542c681fd03fe2d0c0c38ccd07120d44333837902aa06e40338e5f1c5a0aec13a875b17ee)) (q (ReplayFast.packedGroup 6 0x7620f3c1e71955023e13680530962023c2d683fb03cf0cd419584b5007e0bfc1208ad503d21cbc22090e90901023e029807704da023c31581e705860b2457842c380a609b404781df00a601dc0f383c50b521594174862d066a0cac3138629058628ec55a8ab70b3e3c4c550839306da2a9c6fa89d6858718ac74541e7878a16a486581f905862dcc0e981e685870f142d481c703cf16b451d408f8b52432c5bd8517011e085c58581e7173a0b0c56e83d3005a0162161c03f173a019404680cb165a2c8c1c485ad2289079e0b88eef0a5a14f434d408fa1962dec28b81d30b5218ac313862903ce023c56e83d301ba00b402c86b9173a1b5c0b88eef0de21cac7c6852d04de2ad455b841117c61844851408f83ce0cd419190cb045200fc25a85ad05fe0b0c0f4813321da018c04780ad1c610bfe31686290b3d0b0e19a832b0481079e2d481e70b5a297a136c4b107f1079e29e90d283b330048708ba081830f0c29e8c0880ef014c316862b096203040b881eb0a1a059c03b41c184362c0a060c0530c5a0cd419586290b5e09042cf40778a520fe203ac54f1ddd01be0de81d115ad014e8658b9700a601bc0e98c2280df014c8a48b63037601bc61890cb172e0c8c19584b10c520cc425a8ed9185e0adc148807517da116c2178a970c0e305c7ad855d0bda2a14173806b0b2a06d203acb6321962e5c617829106620c8c15b862d0c5612c425a85291632143460b8457085a212a029c06f1862014c316862b06560cc403b8c1700ea03046118f5b0a522dbc136850d17720b9c16187ca81cf01947a240c1a1962e5c28b807500ee305c0378c31096203045b781c101ce2d8c02784470a5e0ffc77b8f4515f202540168ee283831b4c3868edf0c0a2ee461781a582e214cc77740e7a1962e5c01b862b0c4e05fc07382831d6e30ba060c077182e01d40378c3108ea3bec35b4075834a2be406090cb172e2fb4291803b00ee305c60280dd00ea308c7ad8b6f00ae321a03ac1a515f2301406e80c121962e5c5f68523007601dc60b806f186214ec02c85a91a6a2ee43af8ad51db611d403a805716dd06960608bed00ca432c5cb80a11e8a2c7a060cbed0182308c1e28c0481832fb40608af9078e3012060cbed00a6432c5cb832309620cc425a806503e63c5c76c8b63056e30bc22d80c080ef01dc5f681a5078630120d2c06f1862182c611862d0c56079c2938607185d01de0378c3100ee182c611407780a618b431585290a1a1f5479a81f3034901be03b8c2321b201bc0e081d883cf1f5428641d980a618ac313891b0606409c61781d59bfe262a0e0c06f1eaa2dbc0298077184643845dc805f0c5218ac2fe845f21b20aec57a8c170376452479a855b16c62fb428782fe80df014c03b8c2321c22ee457a8c1721962e5c0e081bd00dd0706316862b00ca35fc57c852907962fb2037caf5182e01bc0d2caf907a23012037c05300ee308c57a8c1721962e5c19184b1066212d40f98f351db23c5c5f68453185e2d8c15b90ff00dd01de57a8c17229e432c5cb805300ee2be43978bb903820b9422f85171eaa2dbc57a8c170c4e184486c8c2f05763b5462686e116c6388469682a917da178421383a480ef3d545b7805315ea305c8658b97005a076402b83d500ee1a5438690e121b22ee415d81a480a7014c5e881d521b230c4304860f185e371c60b41d58c5618a461185ff21a9014e5a48ad500a6308c86890d508e6305a029cb4902e23bbc0298bd121962e5c0f38af903aa00b419583310a4e14a46178bed1a7a1b6c38b8b01182e13e44f582e096930cac19882df1eaa0b72029c32b0662014c035806905b9014e035805321b230c2029cbd121962e5c0f38af903aa00b45dc80531b721b9c76d80711692035460241e780ca2f44783914b22a245348658b97039e0c8c2588627066212d46e38c2f0562433c0f381ed1e2e28a422d8e80a19f18ac195862906620b7c86782dc9b8f432c31583230c4e0cc46e35151a1962e5c315862705060a348138c2ea29b452c78390cb064618ac3138331229a371e2938dc7204d453686c8c3117a21824617514b9e0e334c86a8c229e0f452c5dc914d03da3c1a8a6d14b1772453460b8c23229f0f3c602514d82e23bbc60b90d121962e5c5e881cf0646189c19881ed0a4e427451e8c2f0b8e28928a5d14b06560cc40cd82dd21b212d424083bea297305c5e88f550c1e30c2516c32b066217a416f8a2ca29306ec8658b9703a206f457c90ed177132be1be820504ea1d8c657813f14822b047b78024a28f0cb418f82ae908f074c10b8846a28b189c314866ea11b02bc846514392320be448a4aa9955225ea7f9c5311fe54506691807a9d8f005476350bb92b642ec4ae513f868243027c5c5eb1f15395625f881b1caa43ca89ec40909cd43ce1a090f2a26b0dd489a513b860235aa89cc4d50a4144de204875186e21d4289ac3011a553fae1c981fe9a9b3fac3a647798ef2073c0e981bd1a9944ce26a8fb6a2631a2c31b512fa19608640025123866a448a62cc1d1037a074c62c512d86460cd4895d0cb045144a668081c51895435e0f783949b8f435c157463f86a218fa64dc2191935370e6a381c71a1d29fe53f8fa09b07370c6c18dc50c1235ea6c1c6050c26360a6e1cd811b8e18346e15127813e0382892c0b71c4d) (ReplayFast.packedGroup 6 0x904865854303ee2e6424186270c520cc416f80a101822ed427881d71432287c50e8a11097a3eea0ebc239165a0f1459841a5810200cc2a18029219607dc0148033010209b20bfc4bd09aa44c2050c0a10c26183461540a1979a18145e7408180a600a403a833115aa11cc19589eb05c214642ca90da80eb00cc014862d010205c403a8c111dca09ba03ac1a5010205c4019802901422f6477780750e522fc459a85a901ae103203ad0cb170600ec5e281d70a2e38d4109817f00ea14b410c8c0c814300cc01490cb0142185c5bb422781ae0312050c081034a00cc0148053044e2ef40e9826b01420bfc25885ad07f102860e98bc10b52028458385951652035c06f88ca84d7150c86581ff158e2f042d485951475089e30b8032834b00a40198081034a170413741a5834a0f3c0b88eef17fa14cc86941a5981e069486940818066089c040826a857b380c513426fa19a439c5e2426d9732246a135c02900662e642a190cb1df2089e01490cb0066150c0fb8b99044e0184048804521a6246a113c02900660cac19882dd21b2304210ac62b0962189c25a85df0bc214cc22a4075978a0a346074033806601d401482150a521494136421598c23bba0bed0cb02fa2ddc5c7828f169d05f65af828d05222d4a03ac03300a601d40f6817b8b5e157203ac053005205ec1958331213e189c31480750b5e19b203ac62d0c56189c314817d002e3b240ac815b012601d4337417d80c20244046815d02b219bc095854f210d05ee02980e7096205ec86d85b107fd05ee014832b066205ec86c82dd03da3c720bdc4b50902088a047c5b10b1100ce01490cb06460cc410a808f03ee018c0be8033055e3d148658b87066a0c8c5898229042e24aa019c17d042a432c04781f700c62e1c5e481cf0082432c5c3808d01be2ce45898033042e39940bd417d842a432c04781f700c641bc5c38bc9039e0a341458c1d16b6010404680df16722c4c0be8eef0a5a306a047c21521962e1c5e481cf011e089c512828b04d62d6a113c227042909ae0208ed2811f08548658b8717920194113808f05163c5c5ad422780ca432c19183311e2e0aba047d0cb170e2f240e7862b065618a4198808f17ba09ac1138ba917920cac1988c1f05be2882135c32b06622b545fa83c3181211d47ed4215a1962e1c5e481cf06460cc457481ff04d60ac460e828d144a4374047d0cb170e023c5058219042e0852135d0cb03fe2ba45c38bc9039e2fd413782bd175209ac5168c1e857b208c7778ac70a5a165460d85a7147509be1e883c7181203045ee426b8c560cac3148331044f3d5416e85fe842b2c4c1fb8c1a83d3432c0e981c716e5079e86581d303be2b4a060c62b0c4e14cc2ee408195ca0f4c1ea8bf08053014c31686270102023c060802880b3131429c40298102016401481e7008a023c04680df038224c20f3c06500b101de0e981bd175100a602c806500a601dc0408059008a024401481bb03d2079c5fa8c1b0b4e147410c8ba9167208e402e80d704d61bbc3768e351e5e3cc473541e783d2079c5d083cf0a7a2e920f3c02903d206ec047862d066a0cac31482410b3e16840f3821504722cc41e78b3515ea39ec5a2860516810856316862b105a1434299821516622d041e78b3515ea18145a2421595de1b8c378826b01ae43920f3c26f04320f3c29e8c0c805301148658005170e00a41e78b8315ea39ec5c98605171d00a68658b8700ca2e2c28880050f1202440f4802880b3020403b80532196079c113821500b22e1c10c8c1a842b432c569821915d9016602980770102079c113826f0b52432c0ef83d305862e2c28b802d042a01645d682bd07a628ec8658b8b005a145c17480530c5a0cd43148b3d0b3e43ac1c9853d0d761a5c5538c0d154238d43058f2902fd0af656a806b096a0af2161c26f07a616a4865851104320b0c014cb7300522c92161d0cb02e23bbc2998b8f0c0a43845c9426fa25e2fe2113d0cb04de0b0c0028ae103a600b411386b8858709bc865808f05862b4c0e983a51596432c19a832b03f209043bf8ad6874b18b43158e930a662bc2161c5a9219612d41e981df141e297c0fc806b15aa0af62ca8e2d0a7a0b54169848084df079c8658b8717ea306c57485a70a3a03740e8802d1cd61b5c378872b04de0e2420784df1d4d070686582bd03822e2a15ec219042e2c5a113c6d30e1a152c5d081711dde14cc16141e7811e18b431380c18a5e2e32047d0cb066a0c8c11483f72245020603b90cb01022e1c5fa8bdd011e08440608ae9078e03740e882bd00aa2ce2060c3350646432c0738228811f01dc0408bdd17ea014c060808e83b316b47c4408f80ee0204136805303b214f48658b8703a22ba40dd81bd175243b45ad8bdd096212d460484550856296c12d85ad011d076603b808117ba432c5c38523007609b4029862b0962189c25a853d1812076458487190d0e05fc14185df183a114c21482830c56189c2f28ab10b8e30720ecc0771812432c5c38523007612c431384b50a5a3f2c60e8ee90e321a1c7d3817e811f302431684b10c4e12d42c490011f9630742148aae810309b402990cb011e00140e98bd52196001431686270c5216b40f38ae1079a02041088f89200208d45fe8b090e221c3411381d881030f34865808100090b0e5fe81d98c0a))) (q (q (ReplayFast.packedGroup 6 0x5cc01181590f5a1ec412182ed0255090e837817304860b8c17987cb05db1aec16842e38bd20b8c2fd87f71f9243ca171c50b0bfe164c168c2450f7d090e0b882e30f960bcc12287bf0b2616bc77e87f6820f1fb43e7825f0f7101de03b86e30f2e097c3d340778f46217c1308834804300841bd87f7004201dc1bb8107060e1ed43df82430f71041e0b78021063601dc0ba82b10b820b441bc835f020e1ec426e85ed0ca21e2c6e987f10f721eb41a68ddc820f01dc0b78021063605d415782b1002e008c2ec810685a300841ba87ca811f0d342b5840303f501de01083790f6201dc010837b0fed01de010808f00420dd416887cb06be1f14312813900ed0b4626e80210f160d7c329408f86ee1efa03bc2731f8e1ee2039c49d09e5008603980210046005c0828077011e07a6282850b0c4e177c25884b502de2e5c617821704320b4458f8fe71851023e0118017020a141428586270bbe0e4c0be87c480ef0084282850b00e6189c2ef85090c2630bc03b866b0b1220ec61385a717f901de0b780210a0a142c03986270bbe184c5c78171176206f440c883d0c5220fc6178029106220e433684bd09aa154c387906f0ef60c143c38f251065008603b80730646189c284850502ea05bc0f4830720fe0e5415882af011e17040798021038220f461287fc83d301dc03983230962189c284850502ea05bc0f4839505620abc685808f08a20fe20f4c07700e607a403985050aae05c40b785af177206f45cb41e9860207a203bc0730646189c03b838f07d60c0417643eb905205d40b782b1055e17040798c250ff50e3e183906e85db18a441583230c4e142c0ba816f0bfe20842f681e9183e0ac41578d0b089230420f4c8210a1618a42ff882b0bda0e4c618407782e205bc0f48077170d01ce0b9817500e60d5419c84b3004e1bc42b28ad90c923c641769011071e10ac00e807b013e04ec0b8816f1fa607e43fd880b104a209c40c84d70922130c2718e1d1bf10e3e28285571bb60c1c044907e85db01cc0b9817506aa0ce478c84b3004e159432485050a16178c1768ddb07524242176c17302ea01cc1aa8339004e159400e807b192a05bc1c980211fd607743da407380e60bb40b9801d02ea0e3c1f5407385da10ac0398351107a141428585df0c260d4441887fd02de0e446128d811a9203cc85f407385da01cc215c173003a05d41f5c339004201ea039c39105da01cc010816f0436326a010c0170042037c05d42ed85da0e3c1a8907f0c621ed2176c2ed00e614140b881730a1605d40b78339072a3f4c3da83070bbe05bc5ca8c2d0432184a176c17302ea0e4419c839302de05c47e9907f0f690b46168884f0b92219a168c5c70b8a212a039c0271bfa18241a88171002e00740b7861103760e3c1c887790f8a1bbc16880df01220f041f683eb05f6008c00b81050dc205c40b78005195a33446808c911a22345411c805d006210ac03942d18376005c0b7879705a205e435b87a105da3472377c3510c2218c63e2838f02e205bc37091290386076c62446118e221ed41a885050a160e442ef87ad0fe218c430887e68c6305743c9461182de18443cb86ef1dae085c6a446118112055c3ea86110f62125426b86308e2305c40b787190f6918260138dfd0c121ed4388817102de1c661c781f48e23032c00b801d01161c441c7906e8e230d440b7871101b6001410b87b88e2307cc0dd80170042032c05d85090a0a0074011816f011a04141e0855307da0fac2c48c9f193232746528d0719191bc600b801d004202ec03d46ef8f56171c3cf46ed8b0e0d6c85346e384ba09a441d46e182f21ee236bc6ff206906963618dd303491ae61b0836310811ade0b8817522111a6e1b2836710291a2e26384f28d0f19d471146139062171c41e46118f8a171c3f8460984b20934133882d0b2a20ea2f2c1a91ad5177661a8c33187a0364644454b827a04fc7e1802485370ddc1a882050536152c1978a410c120aba2a5c5dd06ee08141a8854b016202e42f288d08c1743143a645dd86a2081411483770a9634642988b9b1bfa3fe214dc2050a960d441bb829b17b6290419c429b86ee08142ee8dc906a2152c14d83390c13348c2f2c06b048117762c285dc83bb179430481dd03b6313a304c5e51a2e077c62545e5839e408a2eec3770a9615940138de506a237f4830454b86a20cc486582b10c5a0cd431584b106ee090474982c91ebd150e13a8caf0c56432c89182c9056114f62438f388a772bf40a7452d8c461304344452389a609b228ec5c90865145e2fa850c8a233db436390f289f312fc40d447389ae32fa21cc4d11e82189c09d8e39083611cc79184390c9111ce79186de88af135425d868b1609114e10282411bf63fcc11444418cc60dec32b4411868237cc879440d8cb60e961ac86448657132c17fc2bf0cad0b7626180fd222108962cb850c84430884112833885872b6c84583fc857f394c711426f80aa1d4a136c4bb09c509ae3c5878f0d861b440a880119d0e004428f41d78d821dec0d24197898a14e40cb8df4834b147c57f8197813e159458640a19aea36f415f8d588103105c269846880eb180436e85fc80a707bc5d3403380ca0f7c0cb83be805306940408075006600a4029862b014211cc78540c1897a135436a84e30622424a050c3350656) (ReplayFast.packedGroup 6 0x743d1c21102dd1e867d58fad1b4e0f3463d479f89ae1e223cbc38914911e4e6e781d68f131024863477f9e563c3a240c419092e12023bcc3830515192626886488eeb157c2d9475f831634ba3a9c1fd008607da397c05b01323892078c27b01e11ae603586b8826b04d4053471982322b52209c0e308251c2e20d8e388a870054009813084fb04f47c18a4084d70df47e18205048206bc316854304fa1c2c35d80b714820ce41a9826b02b2167449388dd124a246448a892106770d9c26a8a8684d70df47e18205048206bc13e862d016e290419c833b0a861c2c35d871904d627bc4d689e90b8e0be401183670b3a27c2135c37d1f86081412081af04fa18b405b8a4106720cec2a1870b0d760d942ce872f0ea628ac40e881f136e13743298d3b1a7213143c786c10ef60514368856101c62d1c02d826a8ea70d942e382f91faa008c3818ac5137d1cbe5148a47201241e2395c22d0e5332cc1fe471986fa3f0c1028241035e09f431680b714820ce41a985430e161aec4f68a37144626e4821859d14711c467f888368c5b0df4315911d0c5a081412085851d2509f61be831d04f609f47c184528e170df41028241035e189c1ad870b1f0604f4822470b86b6189c1be82051482390c229454386ae150a378c2f9039d178e19e85e28ddf0e047fd4081890a0202110d0cb04410a8e1b582a28ddb13547c546e381fa4452370c13b1c950b6619282d88d73432c65b4073898e01ca35bc5ab20f91a6e1a990248d170dd489d465189a23d02318c327176d05c60b88eee8c3f432c5b94611a1962b4a2f2d0cb170d0b361be82cc8bc70bac79445df86fe38522c4c5251a81005e00b901a853f432c14f450987023c421d9c119027e04f41de908d004a0ecc73644ef8a2e195a258c35506f60bfa1f5c27d0b7d0cae202840914750bfe32e82fe85ef3d847248f0e85e319646b942858e023d8211bc3b705c5073e88b84e282eb196c1954173816e379a0b7c7b90a12073c11b8353214e1594013817302de15fc2cf417382e605d4314837b067105be3f8817302de0d4c114809f214e159428a87ac846f073c3dc817302de08dc853822d1b920d6c3e787c5013e0a141288363016e1eb43d584c505f214e2142c7ad1092131428f86c90f0a1c3a11bc1cf0f721f3c11b82848517189c70842858f7e094c3f642378f7e15fc3f883630f5a0d0409b856502e205bc3118aff1bea1dec3c182e90d1e0fac74387c5050a0a2c03c82370b5a343a0e7c1cf0f721f3c0b890f8839f1ee43d6816f06820bc40e782f71faa1c1437f86ed0fe10bde258880b0dda0d040b781730962204c36b86bb101d073e1a084b1039d0bc625882f10f6a073e0e787b085e341ec27741cf8b3a1624132816f039e21c44048fd50a161c1437f8872839f05c40b782f10386073c17b885716e62dc43b188508b1309940b8816f1f86162418d837d05d20bc40e181cf214e1de442a85b11a1d16260f48fd48a7b14fc6994511837a074c6ad450b86b62caa282c0970cf1104626180fd05f21042277c2f30f9513a604f8e26820b04146ea44b38b8216221f5c35707d5114618185e487d705d40b78385856243c4157430986ce1442168c2eb06862d9431a4243897a088e1a182f9221a1c3a083c65f0eb101de70d8dca80473e6c1c5401d8046170400e82e90042141428580770bbe0c0c3e787f10f961eb48388f9b206501de03b801d04860c0c11180210fc21f1482e87f70b22041a121c22300ee090c011801d0042184418485d90f621f2c3f087db0547045c29e422380ee090c3138023003a0ba4010816308a20b4418182a321be15940138dfd07d60e1411143eb8c220faa228c021048600740b1807705d2196c34d83eb8f5a0d041c587030f0e1fdc7d087b085a3141428586090bc5090e01087cf0962088e16887b883d32b143814023848613bc011879302b21f9a011c0230c4e13bc09d81e906b237f41af817502de0adc0798223003a0c0c03b82e907d60cfc1c587050d8613a43d641e9803a0084184807708a213bc00e82e9096207a430f875b0965187e25f87fd048a1ffa259cdcb0fc107a63aa869107160d8c3df402389be13bc09d801d0042005c01184b3061204141ae837f044637f433881e90f7112ce27784b100ee007417483030d7241c409d838b0e061c2c3c387010c3e200440384b31e4212f44048dcb0c520464402461f8f720e2c38286c30c3e37d43f8461f897e447a309c49104d918461b28361101d13be03b801d05d200843dc87b1067e0d947ea87030e0a1b0c30981630f5a13bc30f87f11bea184428f461f8cb62b143fb46138f720cfc3d88fd50e0a1b0c1b2802102c61eb426486130fe2131488f8df48c270084320857d020d18462b28d208c13125c34545ff897a138a2c4c0f31ba912ce4019053100d12c60b8817307060902228c33d067e20c2224c4d50ca510ae051814087d720cc3fe883f06c20d042f6838b08221c0c2539020871f0edc21242ed8996199427942e380520462121c07704ba1ee2111c629070e37f203bc0210f9d007600e907f20de00843ea80890aa601da095c2430715007683f83c120de14142aa80210f9e1ee4111801d02561f9a121c7750c3d04ae09584950f960bcc3d68e550b221fda095c17305d9007683f8017003a023483785050aaa)) (q (ReplayFast.packedGroup 6 0x20a43e040a794120462038c8250fb9013e24987dc800f001c3f7807109921034014804f0eb21ebc05380c50c1220b43f940c589421fcc6b9857d064210dc32040a782720e6c1cc8623098a075c40987230fba136c24b87e2809f197c332804f0f5d01c600384830eb21ebc3f7865f0cca013e3fc87f3001f2b140eb40078f5e001c09a8341081a00a41b2800d0e062b1421687f8801b430412f838b05d20be412987f30f9a1eec3e387c106b61fb2003c5a10a8a13c4005840709da04d40068427000d003627884ed081a0e5c00683f91a62365a006c4f109da1034014851b18423e5a005c3971b1e146c6d340078682120c07f86c3014e01c425385450b420d941cb800f001a002c00380c507b21c6c6e7815104a6089c356843f009d03fe382814c818b120c1a085a106ca03140a886cf0d1a13dc02740c586821684007800d0016001c02780ff018a1aca027c04f028101c62538483068215142d08365081a0e5c17c8fd50e061c243838dcf0e421a340a883d707b2188420380711002013e04f8e270f36146c0278ce480e30a0c2d083970016001c148846500e206ec2ae84fb1b2d1196006800b0d2a031679782530189029e1a085450b4210341cb800d0016001c23287050e121c1c36187210d1a051485483d707b2027c2038e2709ee0a0c17c8621052213ec0dd80710d2e1a8c12f80a689f715746598d4689ef13f4007800b000e13dc07f86b50d061a5c3b480710b9a0bf4310446586820d94007800d000e097c1c5826905f205343618145215203fc35380a6829b0d94129838b05fa0be4860854509fa0e5c006800b000e13ec27b878b0d9a1c743b783d900e23e8434b86950ece3cbc3b585cd018a18640a8814d08ca17ca09ac54506ca0e5c006800b000e097c40787590906065c0d282fd0e3a09a41eb83d90b4e01c409a8514901f16841c4862f101e19ba418c029076520b6264857d0cca4154848864100963762415c463144d20a6264813b106e315c23d80290971209e2f48466904b204c3f948238a661902410c865102621ba40fc045054920660ac87948ec70ca419081748d13366428d8d84885b43f43f9440d881a1ecc0ac8795085a1a2426584f30cca1d8a344c6890fe5202e1b3880a885b1a242168483093612743d7881906ce202c3f14819881a0e6c3f987f90fba1ecc1c3817506b21f1c16ec5c905b9202e1cd84d90bd63f8c7b648038d862f0a3b1c80308591a263d787b7085a1e54344840d0f661fe409d86290fba15842e290750f0a302c3e387bb0d22094489f87628f6f2d542b290ef1cb91a2621683b70f5e1f8c2628367026e188c1cd839909b21a243c58f6c8e4b13141cb839b0b8a10c2216c7d102b610b231cc4c5072e0e6c79685c51cfd10b63d9840d885a103487e87f9085a1c9433487d10c721e54392842d158a1c0c33287af0fde097c3dd8253016e0ee403d862720f244fc3e387bb0ec71f043b187cc8e4b10b4265840d09e518e621684cb081a13cc33486650fde09a43e8452d86863f52216c7250fe610b41c4852d0fba18e426d87e30f6e01ca31cc7f30e4a10b440588188a5b188c09c839b0732130429687230ef61582296c4dd0ff216742c887c104a61fba216c81f0fa205743ca87af085a136c40a442d869e1304311813907360e6429687230d9a1b043bd8cbf1d0e3ebc28f87c1085a1eec04f86390aca384a40fc7dd103601cc3e8881d8cc61fe240dc4dd0c4604e41cd83990f5e131439181d690330d0c311813907360e6439187030ef63f5430a8e168e4b1c9440ac3b70fc5204e1cb839b0b8a130473f85608f6f1f4420684190f6e1fe432f87ef101f094c2ce87c08f6f1fcc3e883430c962b3433787031faa430483c82e905fa1f343e387b704ea154c44987c104a209143ca87bb01122cba392c7f30e4a202e26287ae900709a43f7473d90061cf478747258272136c311839b07321a2437e87050e721e0c23385e90bd61fe422087d106860d9484d440d8272120c24d849d0fc61f7426d82a30f9a10343f984c10e49103626d81390736202c2338739081a130c3d7480b8bd217ac3fc865b10891c961cb839b0732188c2e28f270e4910361cc839b0a5a1fcc26586e9072e201421886250b8217243fc840d0f8d20261a88e98900f174c286477784ea3e0415b83030eed07266bd8c850392356a402c39907361a22401c4a9094e17ac23348019e7e05020fdc34f03f51ffe2b9850c8ffb0bcc17789548ff70d9c1a190a3097a0e2c30786151e561c9a17fc37b06aa134417f47f7897a2c44271427d88123ed20d0c23900ba068200ec01d04f90bfe00e82fe8963007425844ef803a13ba388c01d0e210ece00e83b28873007421c4225803a089228bc01d0a2d1fc600e8f22857f007415f4175803a05d23f6c01d195d1f9e00e908c8fc3007477747db803a229a0c9c01d03251f5600e8e768f9f00747f845df803a177a3e5c01d1ff11f1600e8bc68f7f00747b347b9803a2cca284c01d0a111ed600e8b6a8b1f00742c747b1803a3efa2b6c01d0ad915be00e856e8f5b00747de47ab803a3e0a3d3c01d1cb1191e00e86468a1b00742864025803a009202fc05f1e111e8e4b2892d048a2502209c4d120bd05be0e88c5a80430714628401d803a1e8c010401d8f9e007412b816e806f00dc209401d8f6a) (ReplayFast.packedGroup 6 0x10147da41e18a8e0bec31041cb83c2072a344c34d081911ce26b869308e513de4ce888909ee1a22359c4c1202d1ab61d583f88d4f18ac72146a3877e006c21246a18f6a1a72003c0070e5d004600380108d0b001c34244ff800e13fa34bc5c515751a26232888912f21a242ca899b11da1a5c476815b120e378c2ce899e8d2f2cdc49a468992f21194444894911da1a240ad8907017a16444cf8793168d1a2644484b38966252233ecb7d025918f621a8e388c772c347be8e2681b7036c64545ff873a10c2232c4650bab22244bc84f784d2266c1288595129111964cc84f70b3a119227bc4f708c915de3618dd309f7147c7cf8afe80eb2e6c03a44f7911225242c884b384aa266a232c99f133a23b426a84bd069e10344c784650f6e1fda232c74b0e9a1e1c3618dd31e4a3a1c38786af12d603cc232895a895b12fc4f044a79c0a1d32148c30105211166123894887370d6421c438586ae060413a838481d703ac1cd440d9e6e386c30943d781d643e416c839b80ce04c21ccc57f0276113c26890911cc614cc3dc43978f6e0eba18bc05b017e0b3e36182ce86271c0c3a5877b071617fc30a889c859f001c1a784c51d0e051c07180310d410a461a88275138a0032113c2750606224a095c3431e4a1b1c860411b898a1b043bd911f15fd029e0a58160810f001c2e3805b1bee30943c180e301f21a3c08d851f0cfa1af2006c6cd0f16289c80985e9021a44d2003c00709ee001c27d8290800f1a5c2c88291044e134c053812b10ba003434b8087000e053633b814182820e82095c291044e134c3f187af0522001c34b800d014e021c1c383d9059e204c2fd812b09ce1d54348913f029904ae0038697001a029c043838707b217ec3d782910bd20b3c40983410c5204ec0a682f306c21644593840d0256168c3d483b310410b3e00687f2844f00343d78291097e04dc1cd839908b20b3a006c6970b221fbc113800d0d2e1674227825304be20ba0a6c6970c52021c09d811910a500363d78291097e0e6c0a684e3073204dc16783130eaa1a4418b862f0d2e18a42c88397001a1fba1cbc6970b821ebc14884bf07360e5c0a684e30e9a1ba421880a710b617542e78224829b1a5c053829109a60f5c42e859110c205341db885887af0a4426984a707ae1f8a253c7af0682170434b8087052212fc86082f306c21c1c29c868d013e18742f4869d0c7a18ec1ff43d78f9a1d6c0434227814e1f420a6c291072e1514201814d07ad029e2bb87f9094e12cc3d780a70fe60d3c3118291097e04dc1cd8399044e12b437e86c90f06147c7cf8636844f18a425382270965129e2538087810e1eca253c68905221ebc05387f30aee055c3ca87dd094e102427387130e491a2614887af097e0e6c1cc80a70fe6188c09b82cf010e15dc35188170d1204ec08c87b700511a8e14887af097e0e6c1cc80a70fe6188c09b82cf0c52089e14884d3010e1f8c3d9813b0231029e17f8696810f1ebc14884bf014e021c22c82268d2b17ec89a4087810e12ca22cc6230fe5021e04386230d29021e3d7813707320e6c14884bf09ae1bf43c1808708b217043578695814e1fca043c29109ae029c07980870fe511663d780a70d2a120c22c87af026e0e641cd8291097e135c37e8783014e1a8c2b28aff07523b9c4318419091221a2351c7af052212fc26b8399073604dc25686c91a06051a053c6a3014e133c34b84b10fa11a5e2bb87f8814f029c0a58577000e1a5a053c29109ae1ebc25f80070966089c0538c1507b61292351c14b000e446a259c4b305211a5e0b1865d0ff113de27b82908d2b0d3c3f945778f5e0a4425f839b0732189409b84d5059e12543eb85770e9a372c40a46898522134c26a886a8d07165c277454d8a9a16ca31cc4cf0f4e190230cc09f20a9021e3d7813707360e640434607809a1f3a2f9c341022e136c29d429384e60bbc14945cd8762089228dc6070c6913f626c8d42857f195415f44fb892a0edc3eb44f789161f8a259c4910fb9129e3fc85910fdd11962e09062887f0e1c216c7b102a91036314862f04d2164408c882087b3195c2c886768523001c3f4422787360e6409c84d7059d0536273871f0e9d050623f869c80ef12f403b870e81ff1c0489e40a7872e0e6c1cc8beb17ce0b3a038c4cf0961001e00387d1014e1fe40ad87b30c8e1fcc03887e30c4604e422085e9081a0e6c26d87d70f5e13144028739091a119a053c7af014e0534206815b02821ecc09b873d01fd053603887e2828312343eb40ff8c4a0e6c1cc84d90bd61cea038c07101fe1e5209ac66909e903fe0ae80a680e301c424b87dd00e2120c3d786390f5e04d43f987330e42029c0388483081a3c641cb87d70fde101c07f41358986029c0388483072e0e6c21885c1215a1fca07fc54507ad03161de808c80e301c4053c0070fa101c60388758810f3a1c262808680e320740ad86690fe6206c3d9400b9ba61b0c74384b30d5d001e20687d7018a001c278840d02b220a4005800709061034053882d00e1029e003813b09da103401484b90e1610d4027c56f07f1002e3f785450016101c129879c800f1d6400387b31032029c02780ff0cca01c207fc04f072e1fbc2a284070d11031600387b2814f0e2420680290196029c0038251018a2044406848d1016167440b40c5881a))))) (q (q (q (q (ReplayFast.packedGroup 6 0x49c89a4855876e262a429c3b711d115ee2488932831b15ec0c648518a9e16ca427c1571219063e24a89028207176c081818e8107020c070467386f617ec3398301109b2ffc695484b892a2512424c4df216921063d68bae9043091c49e481f86e223ea40dc4950922260a40bc491128d17ce1b585f2902b0e4c0ee48138cc220822e6c13b0b99148e242852290130dd4404470b8c561c2a3fbc33d0fed1c8e021872287bf0f7c172480f87be207a35cca170d7111461be845080470d04011453b86ca14ea2a5c3290a951f8e25e8343039d1f3629785b28f670d643d686448f53094c321c245127115c624a83b71289141612288de887f092449742a586ae025a117c3570ae20a94117818b040e10fa1f6c3590bae190a11cc2391ab10b8e12988f0854b15c411641db9e4224b20d8c9c7125e091c4a141838a0a3d62090c1f7197207f2021ca49102a010a062c127074103067dd8880812f374c0d8404385ae0edc021813b05c5010e26f81610242292404b837909be010c3d98183119221e41db84a50126203a021c4df02c2137c40b812109be29240218353012e0254464876d0f9a0a942bf9113018212940a5906b20a206ec66f851919ae14f465440c186a60de41ca8fed102e0c2a04bc0c51036030404b8042818329240218667024222f42f080c50f9a137c1c988790fc61db404a80c1094a336c1f681db188918365758db2818323243d488910bc21db404a88bd19b6338c3068b43018222da062c04309be3b84524866702420e4c3f18181012e031403183b7011a01048a38e74818b048452486670fc6025c40985b1018a37a23f1c8c90fc5204e464839303ee06043f1c5e10eda025445e8cdc8f9b164402146218cf606ca021c121008621f4127888c83633dac31041838eb606c40c140438242010c43c42a58bc222f46744043876e010c27a81210052292426f88af0f66046484284df094a0a923d9c3530e490a962f087b280870edc26f88170a32137c5248eb50fc61f3402182a48f9b07dc6ed844f0cda376c40987cc907f077c0e28d5a907b44745bc483b83be07446a348218b16208241cc5a51b5520d62c08fec82430b5c524812106f2055408f81250ed202e406d48338abe16ac2cf482186f613ba104c20917bd1a0e1bd86828f3b0dd435341cd909a037406b8c4281b71e7406d81cc90370edc04948199f7628c2146c28d217904865248121102b08141a984df02c2206c41b8125023e3c7c3b44805835e43e2282c6270a0919ce2fd868a8a0b133c71d44058c5212e2195c8dd124a3cb448e41c38a4a40ea090c3b70241060e3ad8e2f085904860c1809309be0cac2828a490cce19840c185dd013e070c20281210b5e0e4c40c4121937a285451e8a3f06e2048426a8672838729241c98183100a2b1c0e1480594920cac333818310090cae0c1855d14920e4c19581830aba29241c9838d09be05840aa875b0a32314c40a432b90320caa402c821100920be7678cbc904b31cc0698cc4904329241c68155102b419423a8baa8bf322bc11b45898302451c6f8445588320a94022804108a90fae470851f129d079e20f83ea8243374c361851f1391031601f80c481e30484078418394923ad426f83b7077a205440b8cbb0a32060c2c48f0103cd0fae2fc83ea8307060c11647e383fa1f8c0fa481d83fa07d42958f008f9b0d4c11682290b0a0cb432a85bf0449070e3e681db038507363ce8cc8839718ac3d7911c839307240e58c65039a353a40dd02d205520665638c52902f1d6c0b047738d9a373c3618dd30e961dca402c9bd100920562ee8813817202c40b0838d085920460c08bb31be1079e0fb81838306023206cc1e715d1033e0678c4301b2322a067c0d3019e30e2407cc7f038a3562406c947091e25120e1c1c318a9202e62a81c718e52016489847311ed2006117853104511ff635387ae8faf3bc42cf87af0fad03161db80c48ff3341428647f786920d1c4e943c987aa0f2463347f3869e1e2c861878e8fdf12bc1fc461384d209441318a1a895712ac30947ed844a1ebc0c647db89a21f6a3f4cf2d09222e123f1c52b0aa91de610287788e131d343aa86910e111cae05c906d0e551f7609e8fe08ed31da405880248edb1db444347d7841208ba3e8c3651d611f3662f81c51a951efe3df87fd0f811f1e094812100491f0617c89528f7f1ff44b247bb84aa25f22b8c3870ae215ec2d684ee85830d9c3a582c10ea91ece45e8dba8f6309d417347af8b0a15d428647698ed200923d4c4bd097623520e5c1cb03911e7606b80cf194510ce2e284328f2b0a7c114476f960a265a3b5c26913511da674d809c8ecf0944134894c8e7b095450945bf883e16fa39dc33d1c791cce24889968e5f09444a8416f82de343a392c3071f9d1c8e27b84f50503175427b8669133222242ea84f70cba199c14088ed126a1c8c2048ac3191e44ca391cfb5096713544cf42818baa0e4c259829b071a13dc334835502c222bc102862706720a043538e091e164122140c281089d12ce44485d509ee199c259472196ea266238fc2f912b503ae07582408e3b398c3df471b81da3f62226c5bb08991c4e7e4913e8daf0bcc36b470986863dcc7ea4707868e051a363c5031a251af62b28d368d6b12e4349c5bd08491736314870b0b9918863618ccc8a8f) (ReplayFast.packedGroup 6 0xf66129895e86c305043cb836106c60f644b184bf0e5a2564242895a87b304ec3e285ff0f510d860a0879702760edc0148119048a24ac05b81cf1f123ab41fe803301c1073e05b8581214a05ca0a0c7970282073c470432786b22872103c48b1291073e1038387039e087c50f4207839e1bb44a441cf87b20e2426f81cf0cea081c1ac8850840f254425f8313129d073e0e783570b023d8c1b08327040e10b20e7c951097e13541b38313129e15f4808875b128e12440e74a1f82aa043450f89471292020470f875c943f251c24289488f8b1c2c3dc856f07621b7a1ecc3870712137c0668a3107b105060a08796831b122c4764141831a050450f87c4952f0bcc4b747c589a20d641c3862902762a5c3e286dd089e2aba50fc141019a06320a0ca1f031a0e1c1c484df0cee1a740a08acc94630e1c0aa83b71ea9287e2c8818c9383122c3ebcb1116ea1edc4ce41cf897e0d041c481cf05e61e8a0c6c18d0fae287a428cf8919291f5e0c6850586b21f5a0c6c505031a1ea2282c38909be19c428280b70b020ff46f485b31e860382282c505146209144e18851138128c625f82451d4624f45188b428a0b14141b184bf048a04ec1db8029023215ec396893c959b055410f81b9093e2dd411c8cce9597097c46f421f870e18a4266821f152d2886201898a845f02dc1174a1f87121a1e26f86868faf13447e6813b0e3918e62688638831b02dc1ab813b0bfe1f5c05b858107fa063473c80e08803027c2e68400943b17643a38fcd0ce91bb6245875d0e961e1c376895090a312f4189472993ae223236ac5eb0da9196626883590c731c747e64619816e160439481728bff0b1438587ae843b1334720821d07f5178e7b582c48b170ec41fc456d8ada0f262c583c91415162e1e183cf07a231aa2b6cc6918e10216034812c80ff021403f802486c302cc5c0422186b6176480882b10aca009c110407980f2083605b86d880f3083478c897b0b1615b44778367041a01e41ac8fcd0b8215f48088f191322130c2f189990eb62fa41b045f78986178e24384171eda1e2c37485ff2121162e1068f1902c515b6106807906b20bc44d243618c3214e212bc7dd0fcd01e61068f19126e25744bd816304ae0834477896d04e60d8409b857d068a0a4c4c8856d134a189483c85ed143e1c0c2f1838320b201e22b6c6590b1618e212bc20d1e3225ec49b856d04ae24822b6c1630ada28844ae456d841a269432c858b02c61a742fb87b50ada2142106c20d134121ae1808275213a155a343c4d10d0d08361068157143916e61c1813b106e38dc54b421f870e05542dc8123023a1f9a106c86b126d080601383550c4e15fc13a83010402083410f486b921242045668acb0c4e25b447785ed1d12289c5fd8ac513321e3c36086d12026043c3f2823501960ecc4c884c310d5087e10f87ad1ba12b2e56589a4959b28745659081134a373412d892095970bfc50e4ac38972107c3e546879f121a1a55dc5d91fed2ac63ad8837024604743f383bf1ffe0fec1d68710955f13443ad8c9307f60f7c070468786b21a1a553ce3702a92a5e09d81550e3612e22dcc5cd07f5145e3ee8f89077a2a5a066c4d10c4e1f742cb83bd0fce0ffc3cd82250a2e107c0668404857f19442688597057e08943d385b90e15208e41183f8954315cc2c187b4952f1f9c1ff47db8b061f6a173cf4905cd1cd619682791de51b8e0a487350dc52a1e1758d70909b0e044268d6a950b081c04e416d882e121c16e416b82d605b403c481f86e6207a52dc5c706921dfa523c8db022e239251ec34f069a237a51cc349069e238a219c417086528de1b390fb1ed9190e2f6896a887f10fc321897c887f094c21f417586b205d2518c5eb126928b62f588ec8a5b3d5c2964a2b8296057a514c04d217120460c08df1102243c48a34a25a0ba2582153c667054d288e7968010944325ec82e875b1331287e122894a943b25ec4d0825f126d119e2f5841708cd286e124893c943309144a64a13a0f2095c4af82271245284617588e49373097c4dc47138bda1c4a505cd871b320f2c63949f184d224624f7c269110927b647389e992ee03f44aa49e1a2860bec75e49d793ae250c3b3887c93af094c12a888293a7056c48549c982b6243a4e3c255112126fe1338924937b038c00840238b8e0be401149b984d221ea4dbc261125d26b60ac890a890304342404953897a405a1f6c62906b22d5c32e83010d3a158c3da87ad07da14c45d94915899e17647eb4913958a1b022f7c36b0bde1d5a46ac3031d8501d603a820f11560e820c5c35303160c0408548bd86a6062c1808e56916f197431f48a786a204bc76382750602415c80e489d83a234fa439cdd30d862e8a0c5c62906ae2d5c103818b0f9e0e82438c357040a44ac370486f8d1a2f923fdd1350d163b1c0338eaf1ff90a2e14583d787ae20da393c07f01c1146e2f58b42854b0c04152431386860d9c26a90a30ff60c4c38287871ba6146c393486b9bf2029400340879bee1dec6e79013010e2d1a434cd4d09cd219e12c88dc90cb097c4d4486381120382430c9a91122098449e485f876e206a42ec307204915fe1be8e9888bb117480542a786aa40941bb82052226142c2bf82a71a3607bc2d942a78afe0a9a42dc301053521663ee802490af10245c28fe8824f)) (q (ReplayFast.packedGroup 6 0x188440985790a9a16cc29486df06de137c4ee881b094a1b521cdc113066e217c3a984bd0736032c88289a911ea1fd428b475387360cdc42f840113ba44144d5439b86de1ba43a9885f05fe1ba44ee84d709be138c7d8874d021a0edc6e984a50ee628f41cd8fe913263cb447847538dd2217c17f86e913ba0dbc26f8fb1021a0edc25287530ee702dc84187ec8ea7269c124893a8e4b244c0a246ed80e20b5a36ac2391f6519ce118811300e219cc37686d4831f416c027818e8ddb19cc2c88337121e416c78c857122091b560388f190b22137c02188af046e08be47c890d120a08bc48743eb86a20faa339c2d712161b54200857111b623e448680b714821bb411b88f720b6241488285c51e5a243c3c086730d1a42ac47f46ed860e2042374c62907651b56124890a8d7b0d3c26b8fb31f62138c70e82f08ca70d3c3b94639813e39722b8c4bd097e26ca256c4bd09590d362b5834d14fd11ce20484728a2f12fc1b784d71f623ecc271805b017e1d346e98516866f08dc19b83b28a2f1cfc1674465897e12ec4ed44018c4e13440668516864f169c53f42f180b626f40a2420785e20c9a089c93f00e223ec0898951103e238425f8505129215c4890411391c2044c4258817040e1edc55d894e8227238425f807111f6135c118835109c61d34089894104ea0c044e2894f0cba3b747548747192a229c2004113897e01c447d84d709c61d346e986c30f7a0dac7d88fb3021e044c17f8a23129d1006550913487d70c1c7b4423180e21e920a0c25f1251049e1ac8d72809f13341d48ff70ba6013a038c14100e2049c0ab8942824f01c4093893e843f0d4c82b4127824e087c038823106a221f44a8894d09aa102447084bf1f6a1394494874b0e9a1c8c3c386c30a0a3c841888941028e09d4180809f138a1b644a74231929a21f420482ff129e23843f48b37128e24a439184d31ec207ec3a685650d8610041f5421f8b22087c0ab8126843f01c4093893f1e32253c26f8f190462119426984bd12a2081c470821f0b021d747dd874d12820c0467642319e3204ec4a7804312a228f426a8237081a251a117c34d0c71087e43e88e11f6e24a2093c0710282250a038c12702ae01c40a08954824f01c443f8071043e1644093421f80e205041178723043e22fc7e0851a843f1c8c10f896306e208c489b84bf11c508c61f689ca843f1c8c118821e87db12fc282422f80e208bc4b1887f09aa257c495827d11c508be0388141045e08c678c8954845f21fc09d84df12c624ac471821f09aa11947db823710bd087e4b18961033b122c2f590e2824f09544af412183fa0184090408183ee1d4c0cc40758e9a148a038c127028201c40ab88e7097e0674497807512f2372c3a58737070e0554086814d010225da0cec1570b2209244be407589be08bc03a418b8aee1d320a6c6290276046410f4075841a0532038c075024e194c118887500e20fb40c588bd21e2223a038c8751f821c8c269804306a2137c5e588811d4a138c3a686c31ba61af444780710cba127c3928d59033a21e235ec62902763cb428f8aff110e027c2b28e390b9a34da118c0750ca608c4093457b89a62dd44ee84e30e9a1ba42bd89c51bda26522bdcded11d508c6118859105fe09544d34231897a1c8c314813b046238e42e6857b1b961af43a64637897a10240fd84e50aca1d344018d36846318bc25e872309a6010c5ba84e30e9a1b0c6e9857b0a3e3a1c3578aff013e03cc2e0856504620934195457b8b2218da03ac1270b2201d436a888c80eb194c09380750cba16442bd893b04c2269a2bdc6290276137c25e857b046e38e42e684651b96122c3a687bb0d7b1b0c6e986bc8af71bb42bd84911092419a428c18921111af628f8aff013e1af203ac1270ca616441a8862902761a742cb85e910a20ba4180830700ea046417f8857119221844478f9d10e92186452824f11a5215e12a885709221bb242bc24714c92146093865306a20e1c1ca46ed90a224ec47986ed134d21463dd88510b8a1fa46058409127121464998849966e264a3ddc8df10ae23c23d4c4831fea2c4203ac387027601d236ac24910f51a1e4788fb71271194e09381410b221eec441450589161b52093c141024e14140ab88e68c7313542064505824e0504473850510ea3c6431bc25511e1141609d88f509aa141402188df11e60d3411b840d11d514164798a2d031a438a1d7cf2d12d10e6e79b8932824f049c1cd83590276055c31c86868737049c0a0839b06e2135425f815712fe0d3c329878b1ba618dc796856512ee0b143cb892f1fd225f21cdc1571301049e09385050736224412a89a887370dc425f839b16ea1cb21cdc39b06e212fc39684f709121ea41d787b7111d1ea625f9137134e1edc4c44505827608dc021850510c11bb620491071f7114161b884bf0e5a232425f9137076e2122093c505097e049c27b86ed09a626ac1a787a90eba1d343618dd30a3e18dc04f85651c8210344cb47a996ea1e5e09d87c48ddb13dc32cc4bf0a350d8624487b71319049e0a0813b0086196411b83610af624f425f84d516863eec2f486ed069e1034528812714a91bb652c812714a50d8609d82370cb20d844d58891205e265a1b0c4bf06e2217c3964141828224fc1b0814107b10d862c8814106c2238a28dc48b0a35) (ReplayFast.packedGroup 6 0xad20dbd0290e9904c64cd897904be24d2091c4af07fd04765cf81f101c1040e41d8bba819f20fc77540a189c61d2c3a687870d861934519409981be3dfc041c0b50f3100ae44e8c7e8013002414185950031005e1a584bf028900261418019106e0024041845f0506006400b84df0262047c0b284cd0056122c60b819c805700ac2518863075213341dc8fd907f238fc07680991fcd00261418019002e00ac2ce8008805706a435d812306060474105818700490026098808308be137c24f8b750506006400b811f02ca150c72f8ce101423ea426f849f16ea333c06581bb029608d41df8009078202247668c7f0d3200ac13740a18262020c22f8b7509be127c60b828300320e0c075813b067204c4041845f16ea137c24f86031b7a333c1418019002e047c0b280cb0376052c11e853d1ab1005e1418019002e20da04cc5db0ba61f2a02ec04d0206201a00bc05d002e0a0c00c83830142033c18f824100ce06dc099811d0fce3ffc07087cf201a0b0c02080990569033e02e8017019e04c4041845f0506006411084cd033a2ac419a8f86844302841c1813b09be127c5ba8221182e09d4091811d0afe1f9c10580e10f9e4034161804101320ada02ec0cf1491005e06781310106117c14180190706052c11a84df0c4e0d643a3849f16ea059466780cb106e002435886e7002e03ac3708220802f20dc66783590c4e0e0c09d8235057609d4091857f023a3c541058025002e3cec1698dbd1ab201748874221861a08820d6c62703590cb609d86be819f0a0c00c859d050600641c1813106a20e5409d80cf040a20f42c28b9b1de5033e09882830032055c31f8083106e134c22f8e6f1156150c05d80cf1d4a3f04271874b0f0e22442f8888082630a0c00c84df0262167433a4187830e40648a3413182ae04c2195c6290c4e19b2098c283003220dc0988307050600641a8808308be0e0c26f832d01d60cac2ce8851070604ec33686030c4e176419c8cb10c610cb6183835104ea2a6435d820b0d56181a195c08308be0a0c00c8131060e0a6c1a883830a8622ac72f80bb01d616741598d1f09be37ac336413187260cac1a8828300320e0c26f829b02620e84336891504ef4044328873482630a0c00c829b06560d4409d84df026209d448a866d0dde1b72098c08308be0a0c00c829b06a20cac13b813100ce0a6c1c184df04820cb448a8e5086570e4c1418019106e020c14180190536117c5ba84df093e0d441c1822104ea21ac7c7901d08ba2b046b742218a864074075c32d01d5049678c84f681070a0c00c85950106055c04183510506006409284f70502069e26886450bae17443e54125827608dc3ad82830032020c09281a7023e16744ee84df10be0edc25280930aba333c6d08c7f1b6e0354460420f89ce07263a68dd30655069e141801909be3942092c4d10c4e0a0c00c838302762a9a08fc35110b9020e14180190b2a29241078221010612b44bc899d0626267a050c383027608141ab80b71736114a04cc55f2001020e26f8677050600640658383029608d40aa875b024a047c3f38fff085a11d40c48083061a11fc7a58099103640e41d6807f03921b941fe4099999e329c6de8d590142026402e853f1da2069a1bac20506ae3fba110c2830b3a0062107c6270506006452481ad89a2067655885b88313106480740979d12259a00cc231012e134c0898071041e0dd413a83010312006431f8667033a06d41b781ad084e372c3a5874d1b9e34e4361814f16b21fd447a89ab022a044400841ad835a1d2c3a68d390c410676486819d121d006626f80190cda18fa0f2c48b0a2d006622f84df03ca088400c43af8a0e17f2110c30104ea0dd411041e588be0ebc1b784d316ea07943a5839b8a461d7447541e5860209d41ba8dcf0e6e34e40a78997021a105c41391348313025c118820f116e06d40c486cb1b9506d625e839a8313044c04b8231041e01c445b81e503120dbc180835109a6053c086910b226a09d42cb87b510a22b1a0c4c36f060209d41a8845f16ea27747d8810d221644d46be80f3203e15ec0da85c1056206242cb87b4847324344e288da841f025c0898071041e0ebc11c84bf09160dbc26984e31f621d2c08b87871c9a25ca1d7c90f0cb2236a107c23105fe025c089807103ca0dbc1078427075e2d4408b8dcf0e963d846e584a909c217ba1d7c7c912e2239424584bd0d79083e22f8b75035a27747d8874d148e045c6e983af12e107962698571121a236c6e5834f0e9a10343618dd309f624120d6c52309a6117c5ba84e3097a265200cc30104ea13341a88627202217643288fd70aca15cc83182b1035a442c7578019041e009c40441ad86ea0d440d681e50a1a45045cd816101360382339c4bf0cc312ec475439b897e23ca11cc8f51d12239204bc07104620e6c04b89071e32164433084d7095a1f5c271874b0e9a374c4ce82390d5e2b1434b4661873623b211cc7d70aee39ca04bc11300e208c41cd86610ce6241c2568723016e29041b784df11da1f5c7d9809706020c1c1c981b30bfe3b8411c409789ae12b4271874d06a2025c4ce4673841a1c8a330c113073624d4124899a87d715e42d9439b8ce61bb4118839b02260fac19b885f1e32277426b84e30e961d3456286219ba626ac4cb8f2d11e90fae78c866107d6))) (q (q (ReplayFast.packedGroup 6 0x238c4b08a390012134c0c542438b2201dc1188f19135608c478c81b50a0a0dcc427423189c2002412189630b2608c20c5c40d1b96062c4ac4243801213844aa836707da238a11cc24300ee24341b282388487236c12188f289c316542704511a0ba12ba270c59109c114064a888e10676253a270c45f08ca138427dc8e70cb22602270c36320ba08e447a44a9895224ba257c077135512b612f892a895708044c942e385c62382254c93520ba24f2235c94900ee253a232c94908bb250c82e895088a70d1c3a68b5d0ea908e61a384bf0471047e08f870488670d8c162ceb11bc23e920e7c581058a073a1e4ce6304fd08961a184bd044a42ca1bac4c108650d662d089d6866b0cf4543432b807e4032193c5790a990c7e26c8f908627120c1e441918c320642188c81b200d0b760598374858704ec3bc401985060062056c0b1150902ae0568a84815312fc85940038156000c05442ad94b6021e7a78086853b3fa414e80a484171b0c10540fb8ca20ea42ab83ee81ef135c3f9865300ba14844898b47202603dc07d80070a3d0aa61a382a885572a543c48a92855312ec07e81b6853b081c3bd41b789ae06dc271427786e63ecc2318bfa8473134c24586f0845f2b245824225897a0c9a100d1030a45038e3c586cd0e9a080427140a589ae12fc2719105002f1d2c6e790130e9a1b0c25f834b002e37e405280e302d7373c09c81018c4a0dcc0b58100841f0c8438582250762160c848420b8c7237e2103cdcf0f0e0806415901283e3027c38341c98432359a0e3d0370d861d3424884ab05b9069e2448978831f1dc473841898b8a1dfa0c3c40913c9054605e8ef482871dec3c18dcf0d1e050a08fc6c3023d050e0a7811f9b9e188c09c815102d60bc208ec565004e0b2a080d013000e2d1a050c4e709c61024232404f888a07c2026c2ab05390046321899e8013013400882830032002426f8357040a0ddc14d8161016e29043ca402b920e12244814011802200ac26f811d0202013c4e0818c809f0474008802b0506006402780a10b2610ea050c02b0022047402784df020202840da849512ea0c4c4c540a180560a0c00c859309be00ac08e81010022122c05087d711d90286004802b0022122c08f8495050600641a884df023a040426684830832013c21d898b0142259c13a8227001a0ab443988e8814312f43e9842705060284474411f831e241a08ec011021f217c5ba40a1869e17b45628ebf17f61b04178401180560a0c00c859309be00240b1811d09be00ac0508101002206d4180827506a2135c271874b0e9a2b144d589c511e9004626f8101036a137c08084270506135c271874d0d86423c7d88fb300b6047c7dd810f13561fd400888f4823f1f244b886bd11c9047626f802b01420404004811d0b22243a08ec009121a12f426a8fbb009a138c47f83510e9a09d4180823882030d6478c8206814300ac2c880a1001208bc26b810113ba4482080c9ab127a1a244cb40a180563c64026405d897a0d3c392404d80121e92015c04d00120a0c00c84df005613340b1811f00ba15740508483162241940c48419055a040c686833481430a0c00c804d09be00241698163023e01742ae80cb046a02842518db7020231fc06f82c3006a329c6d085a9108d04060ef891b07a63682050c2d3005620c402ec2d3005600241418019009a137c0b1805d06ee0d441ca82a9025e3a3c72e807d87721f9a015c04d0506006400484df0056058c02ec37d06a20c041ca402b89be00240b182830032167402e804d16ea137c24f800905a60a0c00c8351023e0284080807d1b6e155c35b811d0a520ff406f802a8203280c5ba89dd0392138a050c04d0506069c00c405d850600642ce885f05060064026811f09be0edc25280290aba36dc02e845313ba028403ec1c703be356472d8c7e80bb0a0c00c804d023e01744ee807d0143083c2d484ac80fb074c0ef8d3f1e0631fa02ec04d18260a0c00c84d115850136169818709be0024141801902c60e4c03e8275009a0284336805d0bb224543d4845108363c2a050c393209e1954270405d89be0a0c00c82d3030e00240b1807d009a09d41c9837706a219b450190110bb2194448a85651f0206a422888d501e62bec0fe85e90aaa0434431809f00ba224c05084a9097e278c4e1846b0eae1ce418886eb040102862718fb10e9a0c4436186eb028a08044e1405d9406017405084a9097e11ac4da8e190f1a1d12050c4e30e961d343c386c30c9a050c4da405d940626bc4fa84bf06960282026c27507260ddc1a8809d009a1a542cc805d0f8d027610580af013901f60c380090506006426f816306a211742ce866d0c06194446787ca809b0cac33690110bb215940138277122a013415983390202082c012807d03560c7a0c3c2830032167422e80090506006426f86750cda0d441bb839309a212bc27d86bb0352114446a86a5030e397c7c044af88a6180c3e58507095d13ee13a8fd70ba217f4270c27506a21fea257c7ad04f2210451482b2895b2064522445d850600642ce845c88ff15ac28a445d89be0cac1698283003219b42688453158604f41de87e700f5114e28087da85533fdc1549002866b14446e1431f876e2072169c4df00120582137c2750afe432c15840e5a1960392110c26504b624ba0f8cadb088e) (ReplayFast.packedGroup 6 0x71c4f2407588ca100201ec077007a23d403b800100e241d44cb862f027612bc11b899e807b0004038813b00ee26ac313811300ea260401e893d04ba22441188119133d01d608980771356189c47a800102763c644d480cd127a01d403b827d023212ca066c00102ae01dc4d588f5097e000403887231b9603343a6411380ee23d40008071038e265a03ac157112100f6000807709be13d41cc8674803301d481b4001800223ec01e800105ae006408988db097e146c0a6c337120d044e48288fd0472236a071c6c10f0e44e201ec03d00030b5c000814d03ca23840cf84bd01960cdc0898949129a0a7407189291ba6178a089c18b1292044c19b903f2202251a0f2c14d00020b5c4a788e1033e12fc08980cb041a0cdc494894901c61b0c05287070912027c72e8944833f044c4a38223055225241db880c829b0794000c2d7029a067c000801904020cdc105818b0fbe021c4ad420b897a0dbc28284bd13361d4420184d28403135c00c8201041625643f98fa08417062c83a820a84030064065820112b21f0c07b4201a0ea0804105c7d9010d00060cf814d05ae0064000818b045e082c11dc33711d908be00c88e2800312f4471800111e223b43a883b7080623a2000c0cb000223c2105c22f11d5080606580010955067e0a682d70032067c0c5800300ee258c4cf9075132e1edc418419f829a0b5c00c8003019601dc4b189a90fea41d428b899706c21edc418899e829b0b5c0a6819f0402082c0c5823b04ef0cdc4ce423b83163c641068465126a09144bc420b85ae05340cf82010032062c13b8465131e071c4ad42018476080425f820b133a269c1db8a210ea1082e25f8401041a266c49a91390ea2100c3c5820b130908ee00c8201047609de4ca896120ee40fa11dc0190802263c4ad8239a2723dec81b4201897e0dbc282419f85ae01dc0cf89ab05ae062c2328077133d067e03b89a91356083450d414d85ae05340c588f308ca23b20a6c2d711e223cc106824911bd04560a688fc81c7135c071411180ee12ba05fc077097e12ec4ef403d80ee243a001c07711e9000625e8201069218941b784d7027214841a68751220a1e2c3c6878f0f0e34ec53f840308c611846e990f5022a044413b85690ace168c37e8635017e0fc434085c3059e1a7c35486850e2a13fc001839f0a8208ec0cf831900020a24143803c83cb254403bc5910b3a006403b811307b201dc0f2801912a9088e24282a8829b41d448240758d8601d203bc3f300ee053420640cd8d861c1c04f86d880ef0fcc03b840d035a088c0e380cd131d088e06688ec841f23c40e38992840726e4446825d127105ce10782be80ef103423980770472080c05b8349097a079426f85c71f4a088c16282f905a21e041af83150dea0a540bb8173045a19dc2c2857509de241c350896a847306b411c407783ca239c03b907512f21ba44bb42038b3a079410188e711c210cc479420387e607943fb840d035a11cc2488623026e3e943bd87850d2213ec101892e89f744fc3d1449183ca12440118363018a11aa248c0c512f111ce1f9840d029a14f2206c1e514910fce0f287a48407250c101896483cb16740f242ff840a0d4c7098a410ff9079617f81e502ae0fcc02181e5081a11cc038825508d511ce0f2807107e6010c27d84f6881b0fcc02184f703ca01c42c88077134d079626f840d03ca044c4709075128e05841f98629016e2904089811908d5079626f8cd508e6103400c83f3036a079439180b71482144447188fd0f86256c28b8491046e2562288c6291f4a1e0c38085110ae20464483451189ae139427184030a2215345ba45118c520464269c8ed0f6e26120f2c07711c623f43e181e488e7103400c83f30b2218a44af88f1111a41d405b8993148201dc08c899a881b06d400c83f30b22269c4a7890d12c211cc44780b7148217fc29e43f387e6164420684d3129a23844948b3702ae21f2269c3f302ae0fcc038840d0a2204ec314857b11be21ec83a89330b9a08dc71c84f709a618da2bdc3f300e2103412485118b2224e4478903102ae2232206c3f30b22269c49d826102ae223a1f9c591081a0fcc089894d11c2253c494846b0f3e41d443e86e9128d103600488fd121a23e448588db0ae201dc59b89070dd221da1f9c1b50012135c1b7851114720fcc471892b12be1cfc206814287e700242888a390af624e446f83f320ea01dc43d89330dd224d22bdc4d7049223c420680770b8e264c4cd8c0b0dd22232288c1b50012269c4b0853d08e6223c37485108ae3236c0e389048a9b135c42f84e28a7b23cc0e389948a2306d4479899d038e372c4ca874d043a1b0c0f844fb80ee223a270c07711e50b4e169887e8967134c25944a99f5e40dc53343698d861c1a101c20306d10fae2a783ea88cb13443139055077a095a1cdc19d02c50e1e0b68992835b08c40048387046201c400488e3035a25840c5895f0b3a258c1b380a90892169c3c58dd312a50e1e0ab8954835b08c40d68070846301dc118818b070e269c2ce8157129e094c4bf438788be0e1c0a68b74870f13441c3813b09a610140a68155082a04342348e190e9e0e6a121c0b70b0e0d6c6fd423182ae08c4288897e8463062c26f867508be189c26884f5095208c40ce84648463091427d418b84623c640da82430012)) (q (ReplayFast.packedGroup 6 0x28425f80c1006a3eec4b287bf1ca9028600380190142006401a8007018203d426a80ff06da23cc07c88e681ff13544e789cd06ce03e650887e281eb13440008627033a236a060c0030182006403b89ab20ea044407f89968183006400384d10c4e000403b819d121d001e00c80cb000e03d40608373036a1cb207ac4d70272000411a84bf068e06dc27180f901ea1d2c3a6810106d1030600c8007006a000412188e511be0d1406088e706ee3dd2060ce8911da000412188df068a135c160833704da23aa003c0350032135c0658001046a01dc00184bf068e06dc27180f901ea1d343fa908f0d863ecc7d880070e0d00d600c8001046a032c01a84d5018204dc25f834709c61d2c3a686c30e0e40dc6b180f901ea04043c3818702ae24143a2814c830f000411a8019019600d426a80c1026e12fc1a384e30e961d3436187071ac603e407a81010eaa1a440c382310eb625e438f8e54830f41e448041019b9e04020b5c0b71c25030601a80c1003200d40b588eb0476000412188df031606b447888db030e239c6e6825b11b9061e0c588f10002090c565416b806a135400c8001097609b4141874f11ce1a3478c88f10b92078446e8dcd0143055c46d40358032000c01a80a100ee26ac07f8111897e000403b818b0eba06b44d4874d121e1b0c6e987090e0e2bfc39f8981013e1594709893c814302840014035806a006400180a100ee03fe19b899e806b006400184d10002090c25f875d0e9a1b0c383809f00ee24f422f83fb01c2085c56880348143061c03b8997133e0aa43ad890e8033006407f811109aa028425f84e30e9a374c38784d5097e138c3a58787111e25c47db85f10e4624ea060c4d511e612f406041118032000c088816a81ff006452480ff014105fe000872306a6129c3ae40ff897e05fc07f811182221c8c03b8891206224f20bfc4bf00020df40b584d509c61d343618707111e027c05182ff127505ae03b89aa8143028425e800301ff1354060c4e31e9a1d32050c01911e500c610283530f3a1ebc88e80a0803305fc26a8019149200c425f84e30e961d343c386c30e0e027c0608fb703b600042c38e12806300c40b584d511ca3c8478c878f01fe1a1a0b5c00106ee137c0218205115e0a2c0b040319f82225200cc17f09aa0064524819f097e0d1c271874d0d861c1c6b1803101ea05ac78c84d51f6e0d5426f80cd0d0e10240f285f91269079621c81e482d71354271874b06aa000411a816b087221da0cfca4906aa000443a819f054e199c46f905710cd067e43a817f000223c420484e70e961e1c3a288ed205a0b5a0bfc003033e29240bf80770e461d7475089730e9e113c177886e833f000c52480cd02ff12fc03b8891127a3c6443484091351033600084df017f189c2c380a1819a058200cc01913ba000405084d509c61d343aa86c30d2202fc1a387071ac640dc04f819f0eda05fc7b98b3f0aca43cc4998e1313d902fe00c80a1017e23aa066c13b06fa08141a98e13067202e4058827b100a009205fc9dd09aa138c3a686c308ae067a050c0190006061c05f86c90f0a01dc3b789aa8033033426a822f00320a1433080cd045e006426a82851f76239200cd05d014200643ae874b0f0e17c44b440a189aa02843a587870be22392050c52313a2225c78c80a0845f033426a822f04720a1639184bf09c61d343618d63206e1db47db893285070d9c396422f819a135411c8019110e3edc1178932847329241178f19019a21d426a868704c2237a117c001040a1aec704418780ee08ba066ca491e3208e4361874d09ce061c0668077038e235a0c3c077030e226211cc239000602fe39180bf00ee12a4448423980ee23d4117c019132d088e1eb82c2841f1bcc80182971fed082e004826912bd080612e82631221079617b88f881c70c148254075931608944c4407184be24c201ec25b10f100060718001027601d401e8237129100f600080e300e2117c0f2846b1e3200f203ac03d01c60004038822300ea23844a390751e32253a03ac0e300ea032c391820e80eb038c000807504150796000807101c601dc22e403d807a135400080e300e208040ab81e5045e1c8c0218223129a238420484bf09ca1d2c3c385f11282177c235422f9252253413e88e08447038c000807111c200644a341e58002055c0f2420181c608044a682691285083e494825d1285080607180010402082e03880770a02250a100c0e3000201d40d6887c80eb038c0f2807512910796071887c822724ec2a3898a81c7038c0658113007a0dc4000807102760794100823704160fb4092420b91da3c642704201819608041f687231e3214f42e39075181624ca100c8eb0976419c39641e581c600f41b8800100e204ec0f28201097e44dc11b8505133508060008071007a038c0f2813b11e244e420482370f1e0a1447641e5841e19cc89b419f91e640dc4ca40e3822600f41b8800100e204ec0ab8fc101c608dc282888881c721d41a38fc105061db407181448227137c715803d06e20004038813b0226067c11884490f16374c58281e506760b8c3cb88ea83cb25e411b8976833f0004038803d02260dc409d8875110641d422984f9110e08dc1cb4113807a1354000807102260cf417c8d42822701c4441897f046201d44bc40cd80ee1ccc2738409157e) (ReplayFast.packedGroup 6 0x257c27990fd12de269c82982e905fa248c8278f8505f310fc4a6417591e20b8c4c4899306820d9415184c302da25bc4af838102ea269c79b90530f060bf43478923215202260449126828b0d044c983870546121c261895f12de05141c086c502ea1cc41ba89a685ef121c7f242ef86ce3db43c68e19090e136423342e3935a067a16bc6630cf50b4e26583a485a307841298224859f1f3c8348024858b0894124822e858705640c642c1801203fa15fcb55071d0abe1d18424855730fc1df42a9804e033c49182a78b4a308214ec07b22820a5e1998321004e15943b242958662432c15742898b8a062a138c487041d08ee11d828903c20ba417c81d3033a09c40b18001031e0a2c1178295033e046c3c38297048a089214bc2970b261d6c0d38f6d03690a5e1b18367044a164c0d342958002063c145825f045d0a2e05b88108513078407f82f90012074a143c0010ced02ce29487cc80f30d5c19c88d10ebe02cc03c4285898a296a141cd09038a313a03cc31d1d750006000807884fb000454841098002042213bc001154909c60008be884db0004517423b800229f211cc001140d08d60008a7084630004484422f800224da112c0011295088e0008a9e842f00044ff420f80022642105c0011579081e0008a0083f7000455541f1800226c20f2c00113f50786000897a83b7000452741d3800225720e8c0011535071e0008a9c836f00043f241b5800226620d6c00112d9069e00089a4833f00044d0419d800223ba0c7c001134506360008986831700045354187800227da0bfc00114ad05360008a628287000449041378002290a08fc00113a9045600089d8822700044dd41118002103a087c001081503fe000888a81f7000453940f98002281207bc001155903d60008a8081a30d2c21540cd86e61374005878b0d9a289c0a785e9090103060e981d115d101661b380588153093c12588c4814b1c6474840a1816e2c32047c365098a0d04665853b023e1c0a03bc0770c1a2bac6bb860f1b8101de2e0874915d636d430a8d7880eb13040c7405d8ada0c4c02e8a0b078e364202ec3d32161010e41780d701ba30ea01ac00117ad00ae000827080330d9c7b64017890e39f41ba4009800219e2003c0011545000e102835710e21d7c11440018012001c021800102ae006400080350086000c4af81ad12aa256c0548403076e255a000c01909aa00ac01a84bf0086032c001800112be1f0c47e8373002e25841a780f71bc6050c7f4892a802f010c0018035097e13540658001046a090c4958017014a13942018957076e122c4ad402b80ba000c015895512be089447e405d8006010c000896112aa257c12184ac8087006401a804300ea135402e800309be24ac7dc85470a261b0c4ab85650e9a2d541db90bb12b1010e524804300063c644b0405d9492000c391803500ba05fc242848912b21edc4ab405d800629240218001054e2582021c00312be017401a804300ea000c59b892a80bb006401a804300ea292402e84270e4603340bf407580060b4a02ec0030002006426a80430c5e12f401a807700ea22ec549805d055610240608a4c80ef00d402184bd0032135400184e30e9a1b0c743807702fe1db47db892a80ef000c169820b12a901d600184850e46257c169827d1255017645d8a8904d22a4a021c035097e006426a80030002257c4b082d3081209f4134892b12aa010c068822311f900d600188e2805701dc4b1401980ee000c4b140078b2a0002001c0010b2a028400c80350006001c02e87b7066e000403b84b301ea00ac244899b0806023c0fd80a9126a15940b581a6805703d40658001131226140d6802b00ea0a744ba8de3126103d603b8f7080bb028400c9075006a000403b89971326135402e898f076e260c201808f067607ec49980f512ed017601a80770142006483a8997019600040d6811500ba0a7411289ed1bc624ca00cc0a1006a000c00380f90032262c2448276803303e413b84bf01f201dc4d581ad0032243207cd095132a123c42a40f58aca05aa050c007014200d2066c489097e135400080cd0f6e26241348409018225d2066c45f097e135400084df132609a42048aa90183182c2724019840e006472e40358006001c01a80c109aa071c24584950e4613dc06680f50f6e171c8428c0b126103d644783b70225033629e8887206224ca060c03500ee1ccc21d87b7135500d624584f7092a214a001c0070006043c19b80070006000401a80c109160ddc03b899f019a25ac0ab9047120d033600180071622000401a8f19021e122c03b899f04863a8c26883550906055c4838dcd01f63d4c88c891e8183000c00380a1a0ce122c11d4003806a0d5400380c11e32000c05084d509161c8c07f885f09aa1c8c07f82d7027608da050c0770e6610ec24587230141000e245872311be0d140c6800320ce23941398f2105de12543c5820f11d1030601a8f190c4e001c06084d5019a1c8c07c84d101fe03d442f4101876e0c4207fc889191e09f475140f98c4e001c83384cf031a03d620c82d7027612e2066c48b000d030601a8355000e01dc00187330876033424580a18142135c21c890e81430edc03b888914d209f4647403594921344313800109be0e6a00cc6c103e1001e05084bf0182001c01a801901ea3eec0ab88fe81eb)))) (q (q (q (ReplayFast.packedGroup 6 0x634038c15d09ed002e0c6808300161d8c26590fd02e6101423684a08017002c12988e9001605d41618097031a27e453c836500e206940cb870505d21f441328a6d051628520bac9ef0017025c0e0800b14ee2ad41b1824504960d0c52f8a3b02ea23a2005c591012e002c53d8ab906c60914125834314c228fc474802303022a3a0e0c1c1012e071c1228944838f06347b289308383025c005818d14ee2adc122865b09ea297a0bac175030306f40c086d712cd05d655a80231519025e2ce8083931a002e005893104ba05d2005c00b012e262a005c8e90016259c0c6913f034a1c12005c00b02ea098c48d400b837a002c6ef90f28017020c1b3818d07121c0c38287871ba63db435785d500162a2a0dec303070905d60418884812f05d40c6808311d2025c0d7cf650afa05a4332841309961c7204bc0970106232c4fe871304a2259c53b8ac50e06098c83c8a3b044e257a0bac18d0276132c04b8829013206bc4168174835f0634265813b013220a4313809701060464093857d02eb29dc1228a5e824f0aac1ff40998c4e026204bc265012d0266227858706b61b641fc80b9089605d204bc083012e09a4451409791d2025c041818d04d222cc414889a812f020c04b8ac50d821c0c3bd826904be332c46688ad05d2147c74386af013e0a3c40888b8812f07a404b808304d2097c66588ad06b6161c83d82050456060454140979166020e0d7812700520b0c0c684c9010627cc05080b70b0a290412989f901c2064c04c4083831a13240d788e90682049c0148367158a003c129870307160ba413281bd013a34ec0868097077a1f743f38025010603820deca79041a292a04bc1bd141e29748258096837b090c1358097156506be12f8127931206bc0de818d0cca2614093905d12ad06f64c481af031a199430488e9130606343328411024e255a0d7c1af131623a4007818c835f06340ac8902832b1dec7964191a09a2d320bccf1902bd05de0ce81d301fa083a0a4c5a91b7d00c6053822f0462032c09d80310449029e06580a6826f07c40a48216810f0a14043411f898a0d3417b4115844617b407b4009833e044c0c780091e3207840d681d304ba09441178225089e142c2e08177066a37bc39d411385fe063a026c2f30be623c200ec15d0039010628185fc803b06540ab8231026e069c020804d035e18640c88277069206f400e85e9144e1e2c3c68dd30d1a2c140e088df022604540bc85c7000a18cc30e861b079e15945aa811e838300742f48a270f16374c6fb8276809b04dc0268276826f06bc0e081c70d36164c09b41c78b26007416a90f9035e04da0e0c6550039042e08581da837b01040d781d305f6050a0d7c157046216746e681a682fb187c0e28610803b0574000801d031d05be2658000803b00740d7804102ae13140db81d304620ab40d3402182de06f4010404d808218bc3368108803b01341828593026e08141a9817d003a013431482cc835f05740ce41958082074a026c04d008216540ca412d8b7e09fc096419582ba0422085c1d10ad6257a026c10b02fa0e44026417d86fa3dba026c04d021708f4119404d809a00543f3810b0d760574070832b0b5a04de0a1819f04b608ba085c37d040a00743d586a710021f2a026c04d04f60274012404d8a960574000815706fa010416f82e1035208f408685e706721a9c31490cb0c5a042c0be9027009a3d1c40a81428217079469d81c6809b0b240e0822e80830df41a88275060218fc0ae8001021603cc026868b226a11440d7823d04de17047628c97026e205406f804100f6397c78a86a70bb63a4a026c195035206bc08580f302ba000431f830106a2216c1be8655047a09bc2e08ec50b6a325c09b82c90cda20542c780df008219fc02681c10316309446f426f835e09d41588b1b04dd0656085815d0002055c31f830104ea0d4442d837d1d86195413986ab15f63b1c158866d0caa16bc2fe81fd0a060652139c37d18f9042e1a8827502160c0415985b51fba0574000837d0c623dbc139410b86a20c0408582950d1606bc8a0823d101104de09b8c25022509ce13a837d052a042c1598fdd1afa45042e988b4845b057413b420b86fa0b9a0c1c00301f1040681b820a81eb03d407d837101ed03d61b3836301e9039608080e50276060c11b820e830741d40ce40e581ca074a080c19d02020bac0c7837901ca04ec268844f0b0e060c29a822d017202c42164101845e063c09d862709a212e420a80e504e608dc0e9820f0986210c07e86c50e62040428e42eb9c5609ce17f818f01fe055c0f0875b01ca074c001819d035a067c3cb82eb04e6172c10742ff800203fa16ec00105810396160800301ca067c1db81ce81cb0b0400180e5044a0b462ca819e81cb0b040ab81e1048a08ba055c5830ffd01e61818f848007000c0ab82d0800709dc09d859d05fe0c440ce84c5000617fc0e99075041d000e41b8383040a090403380ab0276000c16e835700f20ba40728024862308bc12f82ff82ae078213bc001031d000e41b8383040a090403380ab05ba000c388809f04ee14e217bcfa11a763d7418b878a837f00140df904118a90b8e1de83b9094105d67be8dd90c9105164c982e3033e051426d836505ee26a20a2c2e311e2051407981750782117c25083650712264c1c384c90546) (ReplayFast.packedGroup 6 0x25407e8b60840709bc11f8da682d7267c0b5890f09b6069c47a8353026a26ac1018377040a04140d285650b0a1b34779802716a21a9c4b942039356224448781a712a21e4c65f41c182ba22420b5c15b034d04160d38135135623d41a98e131c0a027c366851f0d921e1435785c1040627244b98e13017205ac1a98205045644740d384c916a203241fc83b70fba07040828e908407069c09a89ab10b6171c4b141e58992224405b80e1224a1e6c0f28e7881fb265c07e88f481a7034c10189b711050b3e167826304ce25f2167c9f1124509666778e0b12310806100891904b224ba166c3f70b620172165ce470ab20fe207dc0cb0c2602a201ac035033e095407d42c980ca3d1a087ce671c1e043a008cea100210b0e48e891f124e23dc4928f1b11b90afe26482b187b60fe20c4c4c103110ab67638c3f0cf90a8656d8e9713ce389a14ac2c103a50a4e2c080a0830700040c18008802f005c79b41fb83f63db407b41db847e3662054c29303b6228405488b083b7076c39e4293946a076c446428f9cc602aa087c3c1021d002e1e5800a84f715240054279879a002a139c493001509be203800a84d70f1c005425b878a002a129c3d100150936246800a84970f54005424387a6002a120c3cf001508fe2a2800a847b0dfc16740eb864a03aa054c24d015108ce16e909680671f8401941d5899e07520b7c16f0f65089e23e844c84470c8c14a421785a60b720f8c159000507a61a782f081d70b6407541e5816e29042ff41e38baa191c27b41a98786002a064c2810baa3e8c27b40a5805603fa03bc20506a60ddc19c404380ee141c8658051142e029429b8033008603840648519196a078c03583a9016e1f9c1fb8ad104f6324c4048f05084203a407685970b1a17f4170831b06be1ddc2e082f917ee06a40a0c43f028106a64bb88e712f217dc4c04077a196014450b85370066010c070806b0a1a1f9c1fa8eaa8087010c07f853700a213248658a17014a0f6c27980c9196a078c35c81a90a1a07942cf86551cc601da0f2c5370352010c07f80510992432c50b80a507b632d40f186b90e3a1f5403b41a9808603fc02884c92196285c05283db09e6032428c806b0a0e157c2b18fc521960afc13d80ed02ea031e063815e8193432c02885370192285c03583f71ffe009416584230fe1032602190cb00a2285c29b803300d608f411f80c9035203fc00180e1016e02740b18ad106a223420d4c53700a213248658a17014a0f6c2798cb5035208f403583b7161a1f2c23c85bd084605d43f38fd9024720dc0af40c9a19614dc0288a17014a010c11f83db0066048c06480e101fe223426484f30cd60ae2064d0cb0a6e014450b804301923c1421187ca819301ac3f380c88247432c0288a17196a06a40918f0508f61c6a091d0cb00a2285c29b804300660384091847901fd034e101897c808732d40f18051142e432c29b8033014a010c1ed8a0d0d72079406980dd0c2e33120f2ccb503c6014450b90cb0a6e00cc052804307b6283435c81e50c2e20920f2ccb503c6014450b90cb0a6e00cc052804307b6283435c80d70c2e31020edc26304ce093453a4091802a006c04841d58b9e2da202ec05d07de002a0e8c7cb1f11071e3d0800a82df05bc26582c0822304446a28b1c833715e42b787e11fa1065e45585430175063648b82fd05ea25920c0c15900060b42003c007202905d61c683910671025e2438083898a0d3c2e28f37082e1e043c187310d1e10c40a3839d09d101c60d2878a8017002c4ba818d02b60634481807112ae23a40ba809701062634323898b110a2cfc4988353088217a41bd866303aa0e541748f9509061d62041c8e902ea40dc4c1818d11d2020c007898a8107063456c90ad0b9e02aa038c09700e205d40c680830cd223a44c1888509ea210c498408380e2240c474817513163a1c0798351031a020c4b3827506020a446be84411319020e474898b069e020c7bc8f931305020e47481751316147c04f818d131a260c442844110860a8c49889850bea065a038c90300e2020c3a3898b00e2240c041830104ea0d440ba88e91d0e03cc7ee82910a122632041c18d11d2198c04182911319020e0c0818c80e305d40c688e900e203cc7438083030319a44c5408391d205d403880f31d0e1d1c4c540719206259c1b5818103362634038874701062d44368878f1eda2632038c967031a19a4744807083370604481818d11d237542ec898b019a2632034c47900d20a720c0c967031a240c33181811baa176c341418182ba191c27b8b51022e1b3c37b815d088217a43318629098e0d4430085d304f216ec15b82b308b6014c174830715b60a8483980930302066c1548f04832f1ebc58641818882131c2dd8a41080905d60c681970302255c0c681750c8e1b043c386c3131a289c00685ed12cd07061a88377040a0a6c1158307196a09020bac18d1316056c360818d1206070433181748383240c3608dcf11d20d3c0c089570d921e140c681c1130a1d6424b8f37130507065a8863f12cd065e0ad8902830306340c081971316191c4c686c10f0e056c4818f0f1309065e36487851bee23a20c0c6c90f0a063447481810cd237dc4c54181831a23a40c08967052618244c14181831a056c481818d05ae1b040bacac51319025e0ae818c8107)) (q (ReplayFast.packedGroup 6 0x1b440a780cd034a21d45238b9111c2038c13388dc819b3a2444789711722253c07189be810b056c33488db121a075c3c3874480e30214334828109b217ac69d864d11b601c448640858c9601a43ac8483010a13dc5b68b6f08f2105426c84691a761ce446d81a5121902163ac84c900d242b456c85730b063e243e587a702de398c250809516962d9c59083e30eda03545674069819a05740ad84c9010a04f407684790fc21e6c03482ac819b06d406682dd09a20004258835503a6042407f81a701ae08945c88e4d04621e2c361819d206e10e410740d7800222bc16e81d306aa189c0da819d02da03ac10781750ca21c2c31840cd809a063c06680d183e20292066c1b5021a04bc11884db02c200740ce822506de053c3668dd30aee3cb4107408f997e38043664069839605740ad806908f203b40424069896e01a2037c06f02f9021e8508168809b013432580cd010e19bc043897d009a0d9c0cf84c90c4e23c404789390b0e113c1fc8b0d013e034409d844b1326130c29c82ef05e6266c3ad896e81a3023c49c820d010e057a047c8f1033e0134043897d01a222340ac890b0e262b144b78703011e2862068c08704ba25f2066c0cd033e269c06b856511e20344274851481af067c26483f901a3021c026819f0eb206cc0ac81c115e620da066c19f0eb2132406683f9161a1904299844500960afc1da40cd819a23c410b895f033e3ddc19087590b06189c026864b033e13247c4819307460e1c4cd40cd8b06159427a89390c4e067c066802708f10336043897d0b6e1f2c50c404d833e021c26480fd009a196c3b180cd0cae0c6c711828f21ed03360cf80fd010e013406686290ec611e487e848302e617a4237822707420792066c65b0992211455088230a11023e0438a1312f9021e0cf80870cd203bc0ad81b2810f067c3ac81411216021c4cd819f11e2023c0398993070e0a8c4af863f12dd023e0a0819f01de06cc0cf814102ba014c0438627215a128422284371c4e30fc14e4087833e035c0cf88f10c96021c0ae8141011e223403b890b01e624e448980d0810f067c4e9819f11e219a44d3834f0fd60334043899312be3cdc148877b200a25ba047c08f132603bc0cf88f10986057444681411216014c49c89131f5d05060ad819e81df067c06bc0fd02b6067c0ae888d0cc6014c49c82470b3a2532047c19f092e023c06b80fd0cc61d62047c19f092e1324279808f009a19ba047c19f1baa176404740d7833e035c334860881af067c47889a7019a274a047c19f092e10646ea8215011e03f471c83b30eb204ec0af86690365023e0cf8497083238cc6ea808f009a3ae4220408f8cb61822026c04d1216023c2ce81c0811f05640cf404d934e25f41b280d711e2008c4af80ef084e1ba44cd84db009a023c4b782e905fa248c0de8939087e046c4a68dcf032103be4be802312be264c0a2905313360bcc17e896f124617ec0de845105f1035e478888d12fa0d94011825d12be24e41ab81c1059e14b40de8a968173169c0a440ad887e05044a1405380ee18a4264815f06f611041a980530eb2127424d81e3015a12e405c85bb0f5d02e631484c909723a5c7cc85bb075603bc3fc40ad8eb2126c24e8483088217a41a9837b072a009c2b28e9707ce08a447881e5070e0c044af405380ee057c220864b0992014c2b285750b0a009c3ea4077817202b407e875900e6126c0af84f50366072c03b80270b4e300a03bc07708f203bc34940b9805202b4264875902be43e456a806b053a0e8a056c0fd09ea13243ac80d7005202b40d98f891d5a0b2c58683f901720ed431e818504f6308206bc4c91f120ac2056c759099200a40af835320ae035c3ee86091f1202b4171906d004906ce48589a7001e23c206bc0fd002204bc3018cff1b5e39a406b826f17f6242a029c0fd0992014c33d84f30942162c284405382be03f41bd835300a60e520c2c55d1246080c43c405381fa0d4c12284c9030a13cc02982091b91014e26484f3060e06cc049835306f6014c14c907305523414131418581fa0d4c26484f3030a08ac104c2090666098e22084c9080a1f542378b88830b03f422084c90616014c0c290730b2e1a0c3ea81e3045225bc48582c712bd09162ce80fc84530a9c01341e592de242c4cd8be1132507061ac888d0ece25f2082c0ff04c2067a07ec0fd135202ac4c0816b1122165439740fd81fa069c2648105121e13cc0e0816b112220a41f181cc83831684082890f034e03f409d84c909e63e2458683f91d5a0f6c02587e10c7a0ed207ec0ab130205ac44880fd127a1dac0d380ab130205ac44888f5068219944d581c10e0a094413190c112a2249c83d8972838302ac4c08dd30aee15844cb416b820a243c0ac81a6820b069c07e893d020a032c0f2410581562604448876b0156069c0a580fd127a0a4c0af40fd8156260443280ab1302165412289508157069c47a81c106ee02ac1a9813502ba08144d5816b020a159428a80271c0e027c11b80fd0452258c14f829a815707042ca89a9015624f20e0c1a712a2070444882d11352208414bc4c90cd613cc1a9858120e62c341fc858d0a520f9c05c850d076a1c2c194829721ae156a168c951138e07060ae81a68157069c0e081a711ea132459b89ab15b242b4334857301561eb43d38e6312c6) (ReplayFast.packedGroup 6 0x74c0ce8591000601a417f800701fe0074112823900ae020c07c81870b8e40f46fb82070f061a3c03885e102ee025409b821b19cd020e003801703a6015c03482ff00e209f40ce806905fe2b140bb86c1184a040202bc5910006058c02b819d0006020c15280ab001b00341184057800e0d4c03480ff05fe160405b81cf1ec61cac72087271d36015c04a80f0811f16440d3408380d2044a003c163000701a407f808300a6055c17f823b011e000c003408f80d203fc0ab8083061a029a001c05300d203fc0c080f505d2023c041814b030608cc0ce834f000607bc054878b0f221e1c37f869102360e2c0bf40a980d203fc041814b03060674262834f00a6060407a80a9018a0e2c29c870504361bfc11740c581ee045432740a9833a01a402980ff030203d4041814b030637d40544003833a01a402980ff030203d4001819f0106052c0c185b30aca2bfc6fa877b01ee045475940a780d203fc0ab805301060bfc1368006811f01a407f8157033a020c03480ff03020bfc0f08235011d001e33880e5000d01a6053823100d238aa000c55d0002155205ec0bd018a2fcc1258ade818b094c1208ae6817b02f457140bf8bc2079a042c49b09e5020e0428083018a005a041c083010b01a404240a981ca07ea047c18f0046074a042c16501ca055c11d819d03c2069c18481b480d3039400b405f91d6117c00b88f3146e239a02bc27d093e01a41388720807716bc32d84991c1900de0bd80011e0100d621e8ec0805702a4132888c80170fd412b40018a4a00ac29580bf0002002c293854f1ada08ec85b8108805714a474b40018a4a14a474b800101fe153c01540018016153c01a80bf0a5214942938551000202dc0e14001806e00040cf82770dbe15ac0a6828904e6367201bcd671b5218546cd403581a2153c01b828701fe167401a40378a5602fc00280d1001614a42928527037600dc0f6803b1b16355406686d30e1a19546d6805f1eb633d201dc03b01a2197429580bf000a153c00585250a4e15442528057056a0a3408583530456128c199823680af14a4292844307f100de29580bf000a002c29485270aa206ec02b8bbf1ad235747ad8cf1006e33640fa802915aa129422183a280af14ac05f8529011e00ec06880050a9e067c29381bb010a31dc7ad8cf500ae00b412a80d58b3a0892042c52b017e00140dd8d3d0db61c5c29580bf000a154401485290a4a143c2528427010a2f4c3f78e38807714ac05f8005001614a429285270aa2143c0dd8d671b1236a401d8d3d0db61c5c25284270109034629285291d2e1494293854f0cda19d41aa8648819b00ec10981c91a7a08646d4405580aa00b2042c03b074d00b60168ecb2191002e068852b017e07cc294808f000a07ac29285270aa2140c28781bb01aa03340058c7518e243242148d24801703540058d511b364324369870d1986068458782bb0a7e367c74f808481ab362463390c90db63b6c77f8cc081a314a429286df0a4a14a42a88e97094900de2178036819b31dc0058d9c817f02fc2a7804c817f14a429280cd07fa027c05f819d0b4e1452066c55104de14a429280cd1d2e03fa066c22d0aa209bc2958525017e03fc000897f215e097c0c540bf8a52149474b40bd97de090c60340a3814631946b682431e6a35ea052c0bd014a09ac12d8c62817b357462f82791ac9029662e82431abd028e6328d6104d635b2047c005115200ec6334085810a364c6d0826b18fd02160428d8f04a631ba042c1a9001631ea041c05302c501c619b8087046d01a62f08177012a3372029c0530b220132029c5a101a21674029801702b20d62029c6290276039423c847b074100f609d83a28063130c4ca401780a60d4c01e81b5006200040ab80b7033a063c1188a41069e17fc10782a302da3c6c00b81ad03a603f4079801d037a0c0483182751fba38a44264031807a06d416081d300d200c4107406982da0672018c03d0582074c0da806904620b1c0d684db00a613340ce82c101fe084401884b1017e069c5c882248063074c0c7808f006101a601e82c103a606d409d819d02da083c3e280a480a700f4034805301fa1644162804c80a700f40298001031e0674117834b02ae08c40da8f0f03121e2c2bb820e80d300f40298157046206d400e859d035a3a240d34053807a01a402985950449014e01e80690b22069c0da805301fe1e5c0a8823080d300f40344053807a014c1174069820a08ba029c03d041e03fc0da819d01461b8c14a403d80d2057402984c9007a01cc093815b00e2020c0bc86471f11020e034815d00a6132401e8073024e020c2b780870e15020e034815d00a600f403982ab043901c6034815d00a6132401e8073024e1d642ce859501fa013411f802900e213dc2f586c70bfa34c46e240718aca42b40138436807b01a402987590906056c0ae84a1007a0afc038887b11be24d447c89331252020c05e893b1dea191c07e407182b60574042807110ee091c47d408588b22222038c56502ba01c443a888702da0a8c43f863f110101c612388e1128e144c421894f0d82191c56280fc80a7056c0ae829700a500f60348759094205740ad85950b3a01dc07e8071009a0f8c0e6887710f639a46e6803c80d3198c07e815d05021364335806902b6013433485eb010a0dcc513878b0f1e))) (q (q (ReplayFast.packedGroup 6 0x6ec0558009003e04fc09e87610aca0ffc056804b05c6009200fc0ab037600241718015002200845bf801e804302ac0dd800905c6005400883fb00c63d1c010401f87b601bc275401580d6005400dc13d00f61f9c14e4015837600540358b7f158e004400f801b01c21f9c005859b075600ea00ec7e1075600a200dc01d0376006c5638133024500760dd806b002a2dfc01f8043158e3d2c008801d053a007c40a8032803f06ec035801516fe00fc00883db01160e8c56a401583760044035803f07f6007c05685650ec200540b883a315aa0f8c021800d0205007e7a3805c802b02b42c185850af2140c00883fb037600fc563859d1e96010c048801f002a43a405d801d0cde040a048c1bb001202b42b2876100220fec01f806b0fce391404582af01c5022e06080d903be179201fc0d51a522c6429280ac803706ec00d8f350376006c00880ad07f614946948525007e004401982cd0aad00fe035801107ca2dfc04883fb0fce024a00dc1bb008601ac00881dd16fe0fec01f808b002201ac5bf83fb007e349c00d40438086018a064c475025d02361db801680c702b44f38006808f03a485c8e95008e001a022c045011a018c04981f71d22004407b85d5050213dc06480eb0e8e020209bc055025d03de05080f6826b13141a7862309b604e42f58373050a3c6c7878bfb0f161e3c36190f50da207a40a7411fa0a6235a08ac011020a3df400984ea81f331bc1218d96819f32ec00340a599ee096c67d40a38012013e23a84a0801300240508016801304540af804f061a00247ad8e60809f0274004800d022a024c7ad8ed90ab6047c29586f905710026004809d022a024c05080f9009e02940c680a306fe057a051cad518ae3b0a027c09d022a024c00480f9061a013c1bf80a115aa028c62b87b081470c341bf8f3b02a9013e08a815e801300340508017022a0274004830f13c2024c0514009888e10d42228009061a013c111835705660cbc07140099e6a028408a8447086a111404e809304ea04d415b90cb026e2b540048565004e038a004c0cf0012248a09bd07315b504d6190832301c5047e4f080a2822b047c04e800d026a045400241358aba04c62ca8591106602b208fcf35000a046e00681158b66159401387c482270194275410b801a16ca084c0ad002218f41d18104820f11b407141058152038c02583b50a061a8a080c3e90201035605581671e6a02b2065c3411a85002e06582e50015032e00580cb01be011419b80d48203011406f80d480170044019800b0b5e0012005c00b017a1f14002400b81960384014804b076a426428180bd01c61a8c1de800a8197032c00240ff833602b2065c0cb015602b42ca81d881f3278418780a481ef133422a40f595b602c405440f1802204fc25c408583fa010c0ff4003810a000a077c2a1000503b6176800280ef01dc00140eb826a000a04bc097000503960d7800281c711e400140d785ae000a007c00f0005035631d800281a3069400140cd9052000a065c10700050316304800280e701cc00140bf8882000a05cd0ad000502b674b800281571d6400140a9961a000a053c7410005028624b8002813b127400140958936000a041c665000501fe32f800280fb19ac00140698cd2000a02dc663000501560ad8002806713cc001402d89da000a008c4c900050016002804c801302e441c8da6800b000c0088b0d01be000c008803300aa028426483f900121684065815d09e227ac0568221045200a405c8069199233dc63d8dab000a016c01640558006028426483f90012168405e815d005202b4110806900aa169c2d48c8104a636c202ac0cb198e001402a8da318ea092c6cd40558b4a015463940699d2214dc0c940338006004458684c907f20eac0ae83b90fc21f9c09e847908461f2c0414011800613242b2802700221e6c1fd803301c1004606f807d00120fdc00d8565004e27ac04a859d000613240148479074601a456a807f0416004204ac00302ba020a03ec00300120fdc00d849b002e020c001800907ee006c1f184f107721f9c0ac849b002e127405b809f0aca009c2af84c90b4216740b5803b0b0614c4053810320e20b0c09881ff05d213f201dc7cb0faa0f2200dc0df00b90026001803b012a01f400d83e507ba038474b852500121fc400180b5099202743f340a791ce25fc23f892e813b152c75540958b42000201dc5a100760f84000403b80061d6404a800307ca0f7474b8525007620ca04ac003006e1d62047c15d0005020e2d080b7015901fe03f808318f2096c641408384f209ac6d2407f9b2a31b41218d8c80fb027403f807d01c101c600184c90b061ab2034c5bb0bf9015e0ac8002801b13c400140098a4a1f82003ce27000701a417f818f033a001c00181d3002e03fc83a8337041d000e0018231036e01a417f818f033a00240cf80ff001a05ac08f822500ae378c117400d833a01a417f818f01fe0034183828b045e03540048249033d00362ce800d0285015e03482ff031e13141a78003046200240cf856b14fd00361128009049e067a004c591034e000c118800d000e1684004806901fe005c19b819d041e2b140ca400d80d20bfc0c7800700ae0674180835104ea000c4e2800d011d015e02b8565000e01a401382ff002e15bc11b80be80af01a407f859102d6) (ReplayFast.packedGroup 6 0x87c182801300a201ec31f808105b6415c02a807300561784033831d025a15ba00ec00b07d6004c03d87f1008e1654002800b07d6004c028801f01560f6c1f1807b0afa008403a8565004e1dd4016848300e616443ea82e3000e008c04d802503f207f4174804903320a7c183835f039a21ec00e833f09fa015a012c00500c6031a011c3310d69007e1db8013803e01f4009802508ea012a009cc57003e002c009807d060a2b547424013800a007c012802309ee015403e8013005d008e78c801f804600a400c8119003e003462b804a803f001401184cd006600640af8029023202442d7801f00b9008e00280230026221a011c04f01060164002804f00fe018407e806d001a004c011806f0baa093406e8ca080c30014027807f002603f402c802300de17541268005001a0194407806080df001407b85dc804725dc4ca88eb06ce008c12e8959126616040374059809e01fc07e80130016027c0438977132a23ac1b38059004609741798959126606f44b44087800a1e5c0af4061986e31c2027c0050096036c0e680611975004e0098131009d004e002804f084e42646ab8011002601ac1df83ff010e066a027c04f01230244073800681230014407404f800a109c0148091009e01f40af801f000a109c027807d02be024c41b80c3084e024474881f90015024e213804f00fa0064014847b01c5013e055804f0095024602e808f801a071a045cbf30745018e0318ac681130044202407b9fda002a03ac835001501be6f4800a808f04f402340358b6e00d2035c58120da002a032c00701ce16bc02e405f800a220a02bc005023e2362028c553001500c60028a2a805f04bc017804b013a241408b8968803b001400e400b8b2a00c402a82590015007e09d80e30f8a007a018c005006200442c083f900a216cc03e815e80a316bc79983e7015500c6002803100fa021c2c680510fc21434071841f002d0146008857901660fe2018c00510d900ae00280e4803f007c25a8f7d0209007e00983be803300145044015800a057a005c005001221e2002c00b011e015c48080310016023c028897f002a00144bc8591026a05aa00ac00b011e239a005c0150aca006400285910afa002c02b816b11b623cc4758ac90d65002e002800b003e00ac72e40198032014600a857d0009006600c8591000900c61db800a8057003400a80df0599006600280190b5a005200cc015001605ac2b2801100a2000c055809d224e0d0401885150d8200644ce401f80e6002a00ac00b16aa004400a8033001600147f683271a5216ca00ac0050b2205ac0088057010616bc006802b1f421e2c36183ff001600142c8816b0022023c04f80df016e02bc05a805d003e0eac00a803100be23b2018c51f0062051a031c5191fbe0c1417040478c56108c0714039808e038a005c00b00c6002c00680650016003401c81c680cb3d6c0254063801a014201cc029000a00e40058063094211b408e810a80c700e408d800a80331e1c00c403980160034031800b0a5201443f0843501c23c1400580390095018e6ab9099002601ec005802d001a12840148eed0095014605583e3009611d4172404b80c601440258065019d018e02580df00960194005802900f600b408940518096014400583df018a0402028c80f009702ac025805118f6096c6378af700c5014601482790486363c601805080c700a4028c63d020e1282025c04b15ee3214055802900a1012e05580290096300c6d3805180a201aa025c04b00c601ae098800080c702ac01780011e6a16840dd806301ba0442031c6fb00522d84028404b84d603e461080ab0052012c31e84a08097308401481068087005c2ea402f99ee012c021802f19e62db45b781a3188e094c67c80518e8616ac084404b808600bc6798cfb048609046238cf91cf6334c67e860519fd010e0178cf3007f0f6c055402f807e0044017839d16da09ac62382e501fe000201fc02f07c202aa017c02f0b5233ea017c0a519f600fc623802f021d00fe05583e3014900ee04a80aa805703b40478901121a00ac01d89050ac21e0c34783670016414c17e88db11ee022428f403b80161edc46d402b8b2203f2012c07d0155008609285d4803f28f4838897e803b231c461897f0b8a17ac03a401587761f8442c40098376005400f803b007e3cd401080130772009400e83b50012002c0158c52803b00ec01081bb007e3cd400983b9004a010c00e83bd002a0ec429b8a6f020900ae3e587b9072600aa021c52f0fe1009628183b50e16002405e40218096001400f81bb00763cd402183ab003a006c07180210846005401f8c530726012c3e5802a804300ec0dd8f350086007c00a803f18a60e4c02583ad004a01441fb87e7016203d410080211119014601d801f03763cd402183ad004a005401f8c5307263ffc070876900a100ae0dd80fb005501460dd886c8097007c2d6801f00fa06ec01d8f3500860eb4008801b07561ee4731801d01c616ec13f8595004a0ffc3f380b110d9010e014803b002206ec00d804300120e8c08a40438052006c0718015037600ec01f889f18b2010c0258253189e01440778e91083a1da2025cd53038a202a021c89f0482077c405403f80ca2dfa01dc01103760fec164803b003e003402e403b837600fa010c1bf18b216a4141401f8022)) (q (ReplayFast.packedGroup 5 0xedc0078033005224944a787dd004208147418f1f03561da2001c0450022052c055859d002a000c05f80010096028c79e81b9008d000e0018016808b052c024403f80e602ac062803e80871a7409d80ab01120e842dd8e8c807f001c01f8efb017100fe0548007086a00fc896811c800b0014022400b800a010a000c00b0001013e00282ac809b001400581c08093002c0028076802709bc0094047800a048201fc00b043900f60028358807720940094035800a1752019cb91002500be59b8012805b0984009402b84d2004a013c2550025008e005866e8043002c6eb401980160132009c0050032004c1c4805302bd0066005802100260e240558019004e160c337401980160084055802300260e245aa80290cde00640028b550022046404c8126804f002c0108013071202ac3378627004e006407140278016008c20d81d0804b002c0388b55075207540e8402380460014005802500260e2444683b7019a0d62012c00b000a004c4468025001600840558013071219bc00880230026189c227832d106e002c00283890e5100860028021004e0014010888700260e24014802b003218f2015c00b00020284172808e804f027444340218022109c0108029094200f4011402584be21ea011c0051ea2004a010c005012a2224006800b000a004c1c48875012e223c27a80d28027001400988830042035c00b4021802e0014011809500520034025812908e20082011c0ab000a015407e806910ea223c00788768027004c02f80fd003f016c00f803b002d007e02d80ab002e02fc02d84770095004e0028883000a015400b801d076e0ef40148013003e008614e80e2803f106400f401d80d2007406480aa803f001443b82bd000a21d44438f2d111d007601d804a802700142f68880801700140098591003a007c1408021004a03f451b800b110e1edc43a400b800a00842c880fd003a007c140905d00fa09440058595036224fc011815e80170014010801d003e0a0401283430b2203f4128825d09fa1364095800b125a25043e085811675009600280250042007400f82810106164451280fc804b0014010801d003e0a04041807d0b2203f444784d904ba24ec0af88f301961df4011c00b04ea0c0c727801f003a2c5403c858100d600d4355911d01e208f2010c0050042007400f8281010601f42c880fd110625fc726878b0f1e1b440688c19014d00862ca801d00fa250a00ec595000a007400980510046009400f802102be054c00c802b0016004403a8197015a1c742c6857901361f543f886a706ba0c0c6c1402580260fdc03d4023800e00fc009402180260edc005801d026e) (ReplayFast.packedGroup 4 0x300020044005809d001a010c0028009076e01041d787d4800b000c004800500020edc01a800b013a003402180fd000e17ac618803919d60f6c17780ad11ce27a42af816f0041002e001800500020edc01a80190156002c07e8023004a001c3a2878d1c320c7c08688370079002e0298002801304ec0014007800a006401589768007000c002801900562402000c0010006002400380290032004c11f803317e609cc12689050232002a004c005019a0132003c0010032120c00740058032005c0028095047e004c00880010052022a002c01b0006005400b845f0156001c00480010726015447b80050109006e001801500320e24055806907260154053890d0f6e00bc48288f920ea3a7447e80f30b12002447b40158032005c05583b7006e039c009823f0075003e009823f1b3200346d340038032000c007801b0b3a003c0a580fd002200241db88dd005208fc00980151b9a23942f6800117e63c346d2401b8296005c00a400f804e2382001c003029600c400a801f0296006c00c80fd001e00b449d401b8052004403480ab009600fc00e8eed0252006a01fc0ab0942013c01f4031811a00c2001c003006100ce00981da804325fc04b89768007000c008835301d6016c004801701fa))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29679 : (runProg 6 (evenMask 217) (s29679,get4 s29679 0) p29679).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.H4 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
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
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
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
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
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
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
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
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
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
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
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
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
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
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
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
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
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
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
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
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2600 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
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
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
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
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3329 := (m.bitC 1 0 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4059 := (m.poolC true [11, 19] [32] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4069 := (m.poolC true [11, 25] [16] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4073 := (m.poolC true [11, 26] [16] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4081 := (m.poolC true [11, 35] [16] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4093 := (m.poolC true [11, 41] [16] 0 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4097 := (m.poolC true [11, 42] [16] 0 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4105 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4261 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4263 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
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
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6565 := (m.poolC false [33, 63] [12] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 63] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h12 h24 h60 h64 h76 h78 h80 h88 h99 h102 h103 h104 h119 h124
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u35 := (R u99 Z1765 99)
  have u38 := (R u102 Z1924 102)
  have u39 := (R u103 Z1977 103)
  have u101 := (R u119 (R u103 (R u99 Z2015 99) 103) 119)
  have u111 := (R u119 (R u103 (R u99 Z2020 99) 103) 119)
  have u71 := (R u119 (R u103 (R u99 Z2022 99) 103) 119)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u115 := (R u119 (R u113 (R u99 Z2613 99) 113) 119)
  have u55 := (R u119 Z2787 119)
  have u97 := (R u113 (R u99 (R u65 Z1701 65) 99) 113)
  have good : Claims4 f s29679 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4142 u78 78),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1042,Z5298,Z1042,Z1042⟩,⟨(R u102 (R Z1975 u101 101) 102),(R Z6624 u104 104),(R u102 (R Z1975 u101 101) 102),(R u102 (R Z1975 u101 101) 102)⟩,(R (R Z3049 u115 115) u124 124)⟩,⟨⟨Z177,(R (R Z4739 u12 12) u76 76),Z177,Z177⟩,⟨Z1304,Z5580,Z1304,Z1304⟩,⟨(R Z2238 u111 111),Z6869,(R Z2238 u111 111),(R Z2238 u111 111)⟩,Z3323⟩,⟨⟨Z495,(R (R Z4926 u12 12) u76 76),Z495,Z495⟩,⟨Z1440,Z6046,Z1440,Z1440⟩,⟨(R u113 Z2507 113),Z7490,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3613⟩,⟨⟨Z920,(R (R Z5011 u12 12) u76 76),Z920,Z920⟩,⟨(R u93 Z1592 93),Z6374,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u102 Z2776 102),(R Z7731 u64 64),(R u102 Z2776 102),(R u102 Z2776 102)⟩,Z3876⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4266,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1128,Z5340,Z1128,Z1128⟩,⟨(R u109 Z2122 109),(R Z6670 u64 64),(R u109 Z2122 109),(R u109 Z2122 109)⟩,(R (R u60 Z3078 60) u64 64)⟩,⟨⟨Z255,Z4788,Z255,Z255⟩,⟨Z1345,Z5668,Z1345,Z1345⟩,⟨(R (R Z2292 u76 76) u124 124),(R Z7009 u104 104),(R (R Z2292 u76 76) u124 124),(R (R Z2292 u76 76) u124 124)⟩,Z3372⟩,⟨⟨Z554,(R (R Z4947 u12 12) u76 76),Z554,Z554⟩,⟨(R u93 Z1487 93),(R Z6106 u71 71),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u49 Z2531 49),Z7524,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3656⟩,⟨⟨Z957,(R (R Z5047 u12 12) u76 76),Z957,Z957⟩,⟨(R Z1734 u38 38),(R Z6420 u104 104),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z2840,(R (R Z7802 u64 64) u104 104),Z2840,Z2840⟩,Z4002⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4374,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R Z1195 u71 71) u88 88),Z5407,(R (R Z1195 u71 71) u88 88),(R (R Z1195 u71 71) u88 88)⟩,⟨Z2174,(R Z6742 u71 71),Z2174,Z2174⟩,Z3205⟩,⟨⟨Z321,Z4839,Z321,Z321⟩,⟨Z1370,Z5856,Z1370,Z1370⟩,⟨(R u45 Z2335 45),(R (R Z7129 u71 71) u104 104),(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3451⟩,⟨⟨(R Z692 u16 16),(R (R Z4967 u12 12) u76 76),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u29 Z1503 29),(R Z6160 u71 71),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R (R Z2600 u35 35) u55 55),Z7552,(R (R Z2600 u35 35) u55 55),(R (R Z2600 u35 35) u55 55)⟩,Z3735⟩,⟨⟨Z993,(R Z5100 u78 78),Z993,Z993⟩,⟨Z1818,(R Z6504 u104 104),Z1818,Z1818⟩,⟨Z2946,Z7840,Z2946,Z2946⟩,(R (R Z4067 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4539,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u24 Z1217 24),Z5472,(R u24 Z1217 24),(R u24 Z1217 24)⟩,⟨Z2193,Z6832,Z2193,Z2193⟩,Z3299⟩,⟨⟨(R (R (R Z402 u71 71) u88 88) u104 104),(R (R (R Z4907 u12 12) u76 76) u78 78),(R (R (R Z402 u71 71) u88 88) u104 104),(R (R (R Z402 u71 71) u88 88) u104 104)⟩,⟨Z1409,(R Z6000 u104 104),Z1409,Z1409⟩,⟨Z2446,(R Z7277 u64 64),Z2446,Z2446⟩,Z3500⟩,⟨⟨(R u80 (R (R Z825 u76 76) u78 78) 80),(R (R Z4989 u12 12) u76 76),(R u80 (R (R Z825 u76 76) u78 78) 80),(R u80 (R (R Z825 u76 76) u78 78) 80)⟩,⟨(R u29 Z1554 29),(R Z6230 u64 64),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2714 113),(R Z7696 u64 64),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3800⟩,⟨⟨Z1009,(R Z5181 u78 78),Z1009,Z1009⟩,⟨(R u99 Z1852 99),Z6558,(R u99 Z1852 99),(R u99 Z1852 99)⟩,(R Z2995 u124 124),(R (R Z4098 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R Z4186 u78 78),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u93 Z1077 93),Z5313,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z2050,Z6632,Z2050,Z2050⟩,(R u60 Z3056 60)⟩,⟨⟨Z186,(R (R Z4745 u12 12) u76 76),Z186,Z186⟩,⟨Z1317,Z5601,Z1317,Z1317⟩,⟨Z2247,(R (R Z6893 u71 71) u104 104),Z2247,Z2247⟩,Z3329⟩,⟨⟨(R (R Z508 u76 76) u78 78),(R (R Z4932 u12 12) u76 76),(R (R Z508 u76 76) u78 78),(R (R Z508 u76 76) u78 78)⟩,⟨(R (R Z1462 u76 76) u124 124),Z6062,(R (R Z1462 u76 76) u124 124),(R (R Z1462 u76 76) u124 124)⟩,⟨(R u113 Z2517 113),Z7495,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3617⟩,⟨⟨Z924,(R (R Z5017 u12 12) u76 76),Z924,Z924⟩,⟨Z1606,Z6382,Z1606,Z1606⟩,⟨Z2782,(R Z7743 u104 104),Z2782,Z2782⟩,Z3881⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4306,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1142 u88 88),Z5350,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z2150,(R Z6688 u64 64),Z2150,Z2150⟩,(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨(R Z271 u38 38),Z4799,(R Z271 u38 38),(R Z271 u38 38)⟩,⟨Z1349,Z5732,Z1349,Z1349⟩,⟨(R u45 Z2298 45),(R Z7046 u71 71),(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3380⟩,⟨⟨Z558,(R (R Z4952 u12 12) u76 76),Z558,Z558⟩,⟨(R u93 Z1491 93),(R Z6128 u71 71),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u113 Z2551 113),Z7529,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3690⟩,⟨⟨Z967,(R (R Z5053 u12 12) u76 76),Z967,Z967⟩,⟨(R u102 Z1749 102),Z6428,(R u102 Z1749 102),(R u102 Z1749 102)⟩,⟨(R u24 Z2859 24),(R Z7809 u104 104),(R u24 Z2859 24),(R u24 Z2859 24)⟩,Z4035⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4414,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u24 Z1205 24),Z5420,(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨Z2178,Z6793,Z2178,Z2178⟩,Z3209⟩,⟨⟨(R Z325 u39 39),Z4861,(R Z325 u39 39),(R Z325 u39 39)⟩,⟨Z1384,(R Z5958 u71 71),Z1384,Z1384⟩,⟨(R u109 (R u102 Z2357 102) 109),(R (R (R Z7151 u64 64) u71 71) u104 104),(R u109 (R u102 Z2357 102) 109),(R u109 (R u102 Z2357 102) 109)⟩,Z3458⟩,⟨⟨Z696,(R (R Z4973 u12 12) u76 76),Z696,Z696⟩,⟨(R u29 Z1507 29),(R (R Z6168 u64 64) u71 71),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨Z2647,(R Z7565 u64 64),Z2647,Z2647⟩,Z3756⟩,⟨⟨Z997,(R Z5117 u78 78),Z997,Z997⟩,⟨Z1832,Z6512,Z1832,Z1832⟩,(R u60 Z2962 60),(R (R Z4073 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u99 (R u65 Z129 65) 99),Z4687,(R u99 (R u65 Z129 65) 99),(R u99 (R u65 Z129 65) 99)⟩,⟨(R u24 Z1221 24),Z5498,(R u24 Z1221 24),(R u24 Z1221 24)⟩,⟨(R Z2211 u35 35),Z6841,(R Z2211 u35 35),(R Z2211 u35 35)⟩,Z3306⟩,⟨⟨(R u65 Z441 65),(R (R (R Z4911 u12 12) u76 76) u78 78),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1413,Z6008,Z1413,Z1413⟩,⟨(R (R Z2461 u16 16) u64 64),(R Z7291 u64 64),(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,Z3506⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4995 u12 12) u76 76),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1564 29),Z6270,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨Z2745,(R Z7709 u104 104),Z2745,Z2745⟩,Z3848⟩,⟨⟨Z1023,Z5195,Z1023,Z1023⟩,⟨Z1859,(R Z6566 u64 64),Z1859,Z1859⟩,Z2999,(R (R Z4103 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4231,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1095,Z5328,Z1095,Z1095⟩,⟨(R Z2055 u39 39),Z6648,(R Z2055 u39 39),(R Z2055 u39 39)⟩,(R u60 Z3066 60)⟩,⟨⟨(R Z191 u76 76),(R (R Z4750 u12 12) u76 76),(R Z191 u76 76),(R Z191 u76 76)⟩,⟨Z1327,Z5633,Z1327,Z1327⟩,⟨(R u60 Z2254 60),Z6948,(R u60 Z2254 60),(R u60 Z2254 60)⟩,Z3339⟩,⟨⟨Z525,(R (R Z4937 u12 12) u76 76),Z525,Z525⟩,⟨(R u29 Z1468 29),Z6078,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u49 Z2523 49),Z7512,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3632⟩,⟨⟨Z930,(R (R Z5037 u12 12) u76 76),Z930,Z930⟩,⟨(R u80 Z1648 80),Z6394,(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨(R u119 (R u103 Z2821 103) 119),Z7748,(R u119 (R u103 Z2821 103) 119),(R u119 (R u103 Z2821 103) 119)⟩,Z3886⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4318,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1146,Z5359,Z1146,Z1146⟩,⟨Z2157,(R Z6712 u64 64),Z2157,Z2157⟩,(R Z3179 u64 64)⟩,⟨⟨(R u102 Z283 102),Z4815,(R u102 Z283 102),(R u102 Z283 102)⟩,⟨Z1355,Z5772,Z1355,Z1355⟩,⟨(R u109 Z2316 109),(R (R Z7087 u71 71) u104 104),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3388⟩,⟨⟨(R Z562 u76 76),(R (R Z4956 u12 12) u76 76),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u93 Z1495 93),(R (R Z6140 u71 71) u104 104),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u113 Z2555 113),(R Z7541 u104 104),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3710⟩,⟨⟨Z983,(R Z5068 u78 78),Z983,Z983⟩,⟨(R u102 Z1755 102),Z6440,(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨Z2877,Z7818,Z2877,Z2877⟩,(R (R Z4054 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4466,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u24 Z1209 24),Z5447,(R u24 Z1209 24),(R u24 Z1209 24)⟩,⟨Z2182,(R Z6805 u64 64),Z2182,Z2182⟩,(R Z3234 u64 64)⟩,⟨⟨Z357,Z4883,Z357,Z357⟩,⟨Z1393,Z5974,Z1393,Z1393⟩,⟨(R u109 (R u102 Z2363 102) 109),Z7204,(R u109 (R u102 Z2363 102) 109),(R u109 (R u102 Z2363 102) 109)⟩,Z3465⟩,⟨⟨(R Z748 u16 16),(R (R Z4978 u12 12) u76 76),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u93 Z1527 93),Z6182,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨Z2670,(R Z7605 u104 104),Z2670,Z2670⟩,Z3762⟩,⟨⟨(R u24 Z1001 24),(R Z5141 u78 78),(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨Z1836,(R Z6532 u64 64),Z1836,Z1836⟩,Z2979,(R (R Z4079 u12 12) u76 76)⟩⟩,⟨⟨⟨(R Z162 u12 12),Z4718,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1254,Z5527,Z1254,Z1254⟩,⟨Z2219,(R Z6856 u104 104),Z2219,Z2219⟩,(R Z3313 u124 124)⟩,⟨⟨Z455,(R (R (R Z4917 u12 12) u76 76) u78 78),Z455,Z455⟩,⟨Z1418,Z6020,Z1418,Z1418⟩,⟨(R u80 Z2480 80),(R Z7345 u104 104),(R u80 Z2480 80),(R u80 Z2480 80)⟩,Z3547⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z5000 u12 12) u76 76),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1568 29),Z6350,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨Z2764,Z7715,Z2764,Z2764⟩,Z3860⟩,⟨⟨Z1031,Z5207,Z1031,Z1031⟩,⟨(R (R Z1894 u38 38) u39 39),(R Z6604 u104 104),(R (R Z1894 u38 38) u39 39),(R (R Z1894 u38 38) u39 39)⟩,Z3018,(R (R Z4114 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4254,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u24 Z1108 24),Z5335,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨(R u109 Z2110 109),Z6654,(R u109 Z2110 109),(R u109 Z2110 109)⟩,(R (R u60 Z3073 60) u64 64)⟩,⟨⟨(R u1 Z195 1),(R Z4767 u78 78),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1335,Z5638,Z1335,Z1335⟩,⟨Z2270,Z6954,Z2270,Z2270⟩,Z3353⟩,⟨⟨(R Z533 u12 12),(R (R Z4941 u12 12) u76 76),(R Z533 u12 12),(R Z533 u12 12)⟩,⟨(R u29 Z1483 29),Z6090,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u49 Z2527 49),Z7519,(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3641⟩,⟨⟨Z934,(R (R Z5042 u12 12) u76 76),Z934,Z934⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6408,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u119 Z2828 119),(R Z7797 u104 104),(R u119 Z2828 119),(R u119 Z2828 119)⟩,Z3991⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4350,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u24 Z1154 24),Z5372,(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨Z2170,(R Z6730 u64 64),Z2170,Z2170⟩,Z3183⟩,⟨⟨(R u102 Z292 102),Z4828,(R u102 Z292 102),(R u102 Z292 102)⟩,⟨Z1359,Z5788,Z1359,Z1359⟩,⟨(R (R u109 (R Z2328 u101 101) 109) u111 111),(R Z7093 u71 71),(R (R u109 (R Z2328 u101 101) 109) u111 111),(R (R u109 (R Z2328 u101 101) 109) u111 111)⟩,Z3418⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z4962 u12 12) u76 76),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1499 93),(R Z6148 u71 71),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨Z2574,Z7546,Z2574,Z2574⟩,Z3718⟩,⟨⟨(R Z988 u115 115),(R Z5077 u78 78),(R Z988 u115 115),(R Z988 u115 115)⟩,⟨(R u103 (R u99 Z1798 99) 103),(R Z6448 u64 64),(R u103 (R u99 Z1798 99) 103),(R u103 (R u99 Z1798 99) 103)⟩,⟨(R u113 Z2928 113),Z7830,(R u113 Z2928 113),(R u113 Z2928 113)⟩,(R (R Z4062 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4515,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u24 Z1213 24),Z5462,(R u24 Z1213 24),(R u24 Z1213 24)⟩,⟨Z2186,Z6812,Z2186,Z2186⟩,Z3292⟩,⟨⟨(R u24 Z365 24),Z4903,(R u24 Z365 24),(R u24 Z365 24)⟩,⟨Z1400,Z5986,Z1400,Z1400⟩,⟨(R u45 Z2394 45),(R Z7240 u104 104),(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3493⟩,⟨⟨(R u80 Z812 80),(R (R Z4984 u12 12) u76 76),(R u80 Z812 80),(R u80 Z812 80)⟩,⟨(R u93 Z1533 93),Z6210,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R Z2677 u115 115),(R Z7617 u64 64),(R Z2677 u115 115),(R Z2677 u115 115)⟩,Z3787⟩,⟨⟨Z1005,(R Z5173 u78 78),Z1005,Z1005⟩,⟨(R Z1842 u35 35),Z6544,(R Z1842 u35 35),(R Z1842 u35 35)⟩,Z2991,(R (R Z4093 u12 12) u76 76)⟩⟩,⟨⟨⟨(R Z166 u12 12),(R (R Z4735 u12 12) u76 76),(R Z166 u12 12),(R Z166 u12 12)⟩,⟨(R u93 Z1287 93),Z5549,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u99 Z2229 99),(R Z6861 u104 104),(R u99 Z2229 99),(R u99 Z2229 99)⟩,Z3317⟩,⟨⟨Z476,(R (R Z4922 u12 12) u76 76),Z476,Z476⟩,⟨(R u60 Z1426 60),(R Z6028 u64 64),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u49 Z2494 49),(R Z7382 u64 64),(R u49 Z2494 49),(R u49 Z2494 49)⟩,Z3585⟩,⟨⟨Z894,(R (R Z5006 u12 12) u76 76),Z894,Z894⟩,⟨(R u93 Z1582 93),Z6362,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u102 Z2772 102),Z7721,(R u102 Z2772 102),(R u102 Z2772 102)⟩,Z3868⟩,⟨⟨(R Z1038 u88 88),Z5225,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R (R u102 (R Z1971 u101 101) 102) u104 104),(R Z6612 u104 104),(R (R u102 (R Z1971 u101 101) 102) u104 104),(R (R u102 (R Z1971 u101 101) 102) u104 104)⟩,Z3041,(R (R Z4119 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4162 u78 78),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u29 Z1044 29),Z5302,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z2047,(R (R Z6626 u64 64) u104 104),Z2047,Z2047⟩,(R (R Z3050 u115 115) u124 124)⟩,⟨⟨Z179,(R (R Z4740 u12 12) u76 76),Z179,Z179⟩,⟨Z1307,Z5588,Z1307,Z1307⟩,⟨Z2242,Z6872,Z2242,Z2242⟩,Z3326⟩,⟨⟨Z505,(R (R Z4927 u12 12) u76 76),Z505,Z505⟩,⟨Z1441,Z6048,Z1441,Z1441⟩,⟨(R u113 Z2508 113),Z7491,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3614⟩,⟨⟨Z921,(R (R Z5014 u12 12) u76 76),Z921,Z921⟩,⟨(R u93 Z1593 93),Z6376,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u102 Z2777 102),(R Z7732 u64 64),(R u102 Z2777 102),(R u102 Z2777 102)⟩,Z3878⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4274,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1131,Z5341,Z1131,Z1131⟩,⟨(R u109 Z2128 109),(R Z6672 u64 64),(R u109 Z2128 109),(R u109 Z2128 109)⟩,(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨Z261,Z4789,Z261,Z261⟩,⟨Z1346,Z5693,Z1346,Z1346⟩,⟨(R (R Z2293 u76 76) u124 124),(R (R Z7015 u64 64) u104 104),(R (R Z2293 u76 76) u124 124),(R (R Z2293 u76 76) u124 124)⟩,Z3373⟩,⟨⟨Z555,(R (R Z4948 u12 12) u76 76),Z555,Z555⟩,⟨(R u93 Z1488 93),(R Z6114 u71 71),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u49 Z2532 49),Z7525,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3665⟩,⟨⟨Z959,(R (R Z5049 u12 12) u76 76),Z959,Z959⟩,⟨(R Z1735 u38 38),Z6422,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2852,(R Z7803 u104 104),Z2852,Z2852⟩,Z4006⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4382,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u24 Z1202 24),Z5410,(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨Z2175,(R (R Z6747 u64 64) u71 71),Z2175,Z2175⟩,Z3206⟩,⟨⟨(R Z322 u39 39),Z4852,(R Z322 u39 39),(R Z322 u39 39)⟩,⟨Z1380,Z5859,Z1380,Z1380⟩,⟨(R u45 Z2336 45),(R (R Z7145 u71 71) u104 104),(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3452⟩,⟨⟨(R Z693 u16 16),(R (R Z4968 u12 12) u76 76),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u29 Z1504 29),(R Z6162 u71 71),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨Z2628,Z7554,Z2628,Z2628⟩,Z3737⟩,⟨⟨(R u24 Z994 24),(R Z5101 u78 78),(R u24 Z994 24),(R u24 Z994 24)⟩,⟨Z1829,Z6506,Z1829,Z1829⟩,⟨Z2953,(R Z7841 u64 64),Z2953,Z2953⟩,(R (R Z4069 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4583,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u24 Z1218 24),Z5489,(R u24 Z1218 24),(R u24 Z1218 24)⟩,⟨Z2199,Z6833,Z2199,Z2199⟩,Z3300⟩,⟨⟨(R u1 Z408 1),(R (R (R Z4908 u12 12) u76 76) u78 78),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1410,Z6002,Z1410,Z1410⟩,⟨(R (R Z2458 u16 16) u64 64),Z7280,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3501⟩,⟨⟨(R u80 (R (R Z826 u76 76) u78 78) 80),(R (R Z4990 u12 12) u76 76),(R u80 (R (R Z826 u76 76) u78 78) 80),(R u80 (R (R Z826 u76 76) u78 78) 80)⟩,⟨(R u29 Z1555 29),(R Z6232 u64 64),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u119 (R u113 Z2720 113) 119),(R Z7705 u104 104),(R u119 (R u113 Z2720 113) 119),(R u119 (R u113 Z2720 113) 119)⟩,Z3823⟩,⟨⟨Z1017,(R Z5182 u78 78),Z1017,Z1017⟩,⟨(R u99 Z1853 99),Z6560,(R u99 Z1853 99),(R u99 Z1853 99)⟩,(R Z2996 u124 124),(R (R Z4099 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4190,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u93 Z1082 93),Z5314,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R (R Z2051 u38 38) u39 39),Z6634,(R (R Z2051 u38 38) u39 39),(R (R Z2051 u38 38) u39 39)⟩,(R u60 Z3060 60)⟩,⟨⟨(R Z188 u76 76),(R (R Z4746 u12 12) u76 76),(R Z188 u76 76),(R Z188 u76 76)⟩,⟨Z1321,Z5610,Z1321,Z1321⟩,⟨(R u60 Z2248 60),(R (R Z6900 u64 64) u71 71),(R u60 Z2248 60),(R u60 Z2248 60)⟩,Z3331⟩,⟨⟨(R (R Z511 u76 76) u78 78),(R (R Z4933 u12 12) u76 76),(R (R Z511 u76 76) u78 78),(R (R Z511 u76 76) u78 78)⟩,⟨(R (R Z1463 u76 76) u124 124),Z6064,(R (R Z1463 u76 76) u124 124),(R (R Z1463 u76 76) u124 124)⟩,⟨(R u113 Z2519 113),Z7498,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3618⟩,⟨⟨Z926,(R (R Z5019 u12 12) u76 76),Z926,Z926⟩,⟨(R (R Z1629 u16 16) u64 64),Z6384,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u119 Z2815 119),(R Z7745 u104 104),(R u119 Z2815 119),(R u119 Z2815 119)⟩,Z3882⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4310,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1143 u88 88),Z5351,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z2151,Z6704,Z2151,Z2151⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨(R Z273 u38 38),Z4802,(R Z273 u38 38),(R Z273 u38 38)⟩,⟨Z1352,Z5738,Z1352,Z1352⟩,⟨(R u45 Z2302 45),(R Z7082 u71 71),(R u45 Z2302 45),(R u45 Z2302 45)⟩,Z3382⟩,⟨⟨(R Z559 u76 76),(R (R Z4953 u12 12) u76 76),(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u93 Z1492 93),(R Z6130 u71 71),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u113 Z2552 113),(R Z7530 u64 64),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3691⟩,⟨⟨Z968,(R (R Z5056 u12 12) u76 76),Z968,Z968⟩,⟨(R u102 Z1750 102),Z6430,(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨(R u119 Z2867 119),(R (R Z7811 u64 64) u104 104),(R u119 Z2867 119),(R u119 Z2867 119)⟩,Z4042⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4442,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u24 Z1206 24),Z5421,(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨Z2179,Z6795,Z2179,Z2179⟩,Z3211⟩,⟨⟨Z353,Z4864,Z353,Z353⟩,⟨Z1385,(R Z5960 u71 71),Z1385,Z1385⟩,⟨(R u109 Z2358 109),(R Z7152 u71 71),(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3460⟩,⟨⟨Z724,(R (R Z4974 u12 12) u76 76),Z724,Z724⟩,⟨(R u29 Z1508 29),Z6170,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨Z2651,(R Z7580 u104 104),Z2651,Z2651⟩,Z3758⟩,⟨⟨Z998,(R Z5123 u78 78),Z998,Z998⟩,⟨Z1833,Z6514,Z1833,Z1833⟩,Z2965,(R (R Z4074 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u99 (R u65 Z130 65) 99),Z4691,(R u99 (R u65 Z130 65) 99),(R u99 (R u65 Z130 65) 99)⟩,⟨(R u24 Z1224 24),Z5501,(R u24 Z1224 24),(R u24 Z1224 24)⟩,⟨Z2212,Z6842,Z2212,Z2212⟩,Z3310⟩,⟨⟨(R u65 Z446 65),(R (R (R Z4914 u12 12) u76 76) u78 78),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1414,Z6010,Z1414,Z1414⟩,⟨Z2473,(R Z7292 u64 64),Z2473,Z2473⟩,Z3528⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z4996 u12 12) u76 76),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u29 Z1565 29),Z6274,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨Z2749,(R Z7710 u104 104),Z2749,Z2749⟩,Z3850⟩,⟨⟨Z1024,Z5196,Z1024,Z1024⟩,⟨Z1860,(R Z6567 u64 64),Z1860,Z1860⟩,(R u60 Z3005 60),(R (R Z4105 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4246,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u24 Z1096 24),Z5329,(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨(R Z2056 u38 38),(R Z6650 u64 64),(R Z2056 u38 38),(R Z2056 u38 38)⟩,(R u60 Z3067 60)⟩,⟨⟨(R Z192 u76 76),(R Z4753 u78 78),(R Z192 u76 76),(R Z192 u76 76)⟩,⟨Z1328,Z5634,Z1328,Z1328⟩,⟨(R u60 Z2256 60),Z6949,(R u60 Z2256 60),(R u60 Z2256 60)⟩,Z3341⟩,⟨⟨Z529,(R (R Z4938 u12 12) u76 76),Z529,Z529⟩,⟨(R u29 Z1472 29),Z6080,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u49 Z2524 49),(R Z7514 u104 104),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3633⟩,⟨⟨Z931,(R (R Z5038 u12 12) u76 76),Z931,Z931⟩,⟨(R u80 Z1651 80),Z6396,(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨(R u119 Z2822 119),(R Z7753 u64 64),(R u119 Z2822 119),(R u119 Z2822 119)⟩,(R (R Z3974 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4322,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1147 u88 88),Z5362,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2159,(R Z6713 u71 71),Z2159,Z2159⟩,(R Z3180 u64 64)⟩,⟨⟨Z285,Z4816,Z285,Z285⟩,⟨Z1356,Z5777,Z1356,Z1356⟩,⟨(R u109 Z2317 109),(R Z7088 u71 71),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3412⟩,⟨⟨(R Z563 u76 76),(R (R Z4959 u12 12) u76 76),(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u93 Z1496 93),(R Z6142 u71 71),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u113 Z2556 113),(R Z7543 u104 104),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3712⟩,⟨⟨(R Z984 u115 115),(R Z5071 u78 78),(R Z984 u115 115),(R Z984 u115 115)⟩,⟨(R u102 Z1756 102),Z6442,(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R (R Z2892 u88 88) u104 104),Z7820,(R (R Z2892 u88 88) u104 104),(R (R Z2892 u88 88) u104 104)⟩,(R (R Z4055 u12 12) u76 76)⟩⟩,⟨⟨⟨Z88,Z4487,Z88,Z88⟩,⟨(R u24 Z1210 24),Z5452,(R u24 Z1210 24),(R u24 Z1210 24)⟩,⟨Z2183,Z6807,Z2183,Z2183⟩,(R (R Z3235 u55 55) u64 64)⟩,⟨⟨(R u24 Z359 24),Z4885,(R u24 Z359 24),(R u24 Z359 24)⟩,⟨Z1394,Z5976,Z1394,Z1394⟩,⟨(R u45 Z2383 45),(R Z7207 u104 104),(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3488⟩,⟨⟨(R u80 Z756 80),(R (R Z4979 u12 12) u76 76),(R u80 Z756 80),(R u80 Z756 80)⟩,⟨(R u93 Z1528 93),Z6192,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨Z2673,(R Z7606 u104 104),Z2673,Z2673⟩,Z3763⟩,⟨⟨(R u24 Z1002 24),(R Z5146 u78 78),(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨Z1837,(R Z6538 u104 104),Z1837,Z1837⟩,Z2982,(R (R Z4081 u12 12) u76 76)⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4730,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u29 Z1255 29),Z5537,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u99 Z2223 99),(R Z6857 u104 104),(R u99 Z2223 99),(R u99 Z2223 99)⟩,Z3314⟩,⟨⟨Z459,(R (R (R Z4919 u12 12) u76 76) u78 78),Z459,Z459⟩,⟨(R u60 Z1420 60),Z6022,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R (R Z2482 u104 104) u111 111),(R Z7361 u64 64),(R (R Z2482 u104 104) u111 111),(R (R Z2482 u104 104) u111 111)⟩,Z3564⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z5001 u12 12) u76 76),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1569 29),Z6352,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u102 Z2768 102),Z7716,(R u102 Z2768 102),(R u102 Z2768 102)⟩,Z3861⟩,⟨⟨Z1035,Z5212,Z1035,Z1035⟩,⟨(R u102 Z1967 102),(R Z6606 u104 104),(R u102 Z1967 102),(R u102 Z1967 102)⟩,Z3025,(R (R Z4115 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4258,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u24 Z1111 24),Z5336,(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨(R u109 Z2115 109),Z6656,(R u109 Z2115 109),(R u109 Z2115 109)⟩,(R (R u60 Z3074 60) u64 64)⟩,⟨⟨(R u65 Z226 65),Z4774,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1341,Z5645,Z1341,Z1341⟩,⟨Z2273,(R Z6958 u64 64),Z2273,Z2273⟩,Z3355⟩,⟨⟨(R Z536 u12 12),(R (R Z4942 u12 12) u76 76),(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u93 Z1484 93),Z6094,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u49 Z2528 49),Z7520,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3652⟩,⟨⟨Z936,(R (R Z5043 u12 12) u76 76),Z936,Z936⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6410,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u119 (R u103 Z2829 103) 119),(R Z7798 u104 104),(R u119 (R u103 Z2829 103) 119),(R u119 (R u103 Z2829 103) 119)⟩,Z3994⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4354,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1160,Z5378,Z1160,Z1160⟩,⟨Z2171,(R Z6737 u71 71),Z2171,Z2171⟩,Z3195⟩,⟨⟨(R Z294 u78 78),Z4831,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1360,Z5842,Z1360,Z1360⟩,⟨(R u45 Z2330 45),(R (R Z7094 u64 64) u71 71),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3422⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z4964 u12 12) u76 76),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1500,(R Z6150 u71 71),Z1500,Z1500⟩,⟨(R u49 Z2577 49),Z7549,(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3719⟩,⟨⟨Z989,(R Z5083 u78 78),Z989,Z989⟩,⟨(R u99 Z1800 99),Z6494,(R u99 Z1800 99),(R u99 Z1800 99)⟩,⟨(R u113 Z2933 113),(R Z7831 u64 64),(R u113 Z2933 113),(R u113 Z2933 113)⟩,(R (R Z4063 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4527,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u24 Z1214 24),Z5466,(R u24 Z1214 24),(R u24 Z1214 24)⟩,⟨Z2187,(R Z6817 u64 64),Z2187,Z2187⟩,Z3293⟩,⟨⟨(R u24 Z369 24),(R (R (R Z4904 u12 12) u76 76) u78 78),(R u24 Z369 24),(R u24 Z369 24)⟩,⟨Z1406,Z5990,Z1406,Z1406⟩,⟨(R u45 Z2395 45),Z7245,(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3495⟩,⟨⟨(R u80 Z813 80),(R (R Z4985 u12 12) u76 76),(R u80 Z813 80),(R u80 Z813 80)⟩,⟨(R u93 Z1535 93),Z6212,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R (R Z2678 u115 115) u124 124),(R Z7622 u64 64),(R (R Z2678 u115 115) u124 124),(R (R Z2678 u115 115) u124 124)⟩,Z3793⟩,⟨⟨(R u24 Z1006 24),(R Z5174 u78 78),(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨(R u99 Z1846 99),Z6546,(R u99 Z1846 99),(R u99 Z1846 99)⟩,Z2992,(R (R Z4094 u12 12) u76 76)⟩⟩,⟨⟨⟨(R Z167 u12 12),(R (R Z4736 u12 12) u76 76),(R Z167 u12 12),(R Z167 u12 12)⟩,⟨(R u93 Z1292 93),Z5550,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u99 Z2230 99),(R (R Z6862 u64 64) u104 104),(R u99 Z2230 99),(R u99 Z2230 99)⟩,Z3319⟩,⟨⟨Z477,(R (R Z4923 u12 12) u76 76),Z477,Z477⟩,⟨(R u60 Z1428 60),(R Z6030 u71 71),(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R u49 Z2497 49),(R Z7387 u64 64),(R u49 Z2497 49),(R u49 Z2497 49)⟩,Z3589⟩,⟨⟨Z904,(R (R Z5007 u12 12) u76 76),Z904,Z904⟩,⟨(R u93 Z1583 93),Z6364,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨Z2773,(R Z7722 u64 64),Z2773,Z2773⟩,Z3873⟩,⟨⟨Z1039,Z5242,Z1039,Z1039⟩,⟨(R (R u102 (R Z1972 u101 101) 102) u104 104),(R Z6618 u104 104),(R (R u102 (R Z1972 u101 101) 102) u104 104),(R (R u102 (R Z1972 u101 101) 102) u104 104)⟩,Z3044,(R Z4126 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4166 u78 78),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u93 Z1070 93),Z5305,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z2048,(R (R Z6628 u64 64) u104 104),Z2048,Z2048⟩,(R u60 Z3054 60)⟩,⟨⟨Z180,(R (R Z4741 u12 12) u76 76),Z180,Z180⟩,⟨Z1310,Z5591,Z1310,Z1310⟩,⟨Z2243,(R Z6873 u64 64),Z2243,Z2243⟩,Z3327⟩,⟨⟨(R (R Z506 u76 76) u78 78),(R (R Z4930 u12 12) u76 76),(R (R Z506 u76 76) u78 78),(R (R Z506 u76 76) u78 78)⟩,⟨Z1444,Z6050,Z1444,Z1444⟩,⟨(R u113 Z2510 113),(R Z7493 u104 104),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3615⟩,⟨⟨Z922,(R (R Z5015 u12 12) u76 76),Z922,Z922⟩,⟨(R u93 Z1594 93),Z6378,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u102 Z2779 102),(R Z7741 u104 104),(R u102 Z2779 102),(R u102 Z2779 102)⟩,Z3879⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u97 97),Z4286,(R (R u65 Z34 65) u97 97),(R (R u65 Z34 65) u97 97)⟩,⟨Z1139,Z5342,Z1139,Z1139⟩,⟨(R Z2133 u97 97),Z6678,(R Z2133 u97 97),(R Z2133 u97 97)⟩,(R u45 (R u29 Z3121 29) 45)⟩,⟨⟨Z264,Z4792,Z264,Z264⟩,⟨Z1347,Z5701,Z1347,Z1347⟩,⟨(R (R Z2294 u76 76) u124 124),Z7017,(R (R Z2294 u76 76) u124 124),(R (R Z2294 u76 76) u124 124)⟩,Z3375⟩,⟨⟨Z556,(R (R Z4950 u12 12) u76 76),Z556,Z556⟩,⟨(R u93 Z1489 93),(R Z6116 u71 71),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u113 Z2549 113),Z7526,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3670⟩,⟨⟨Z960,(R (R Z5050 u12 12) u76 76),Z960,Z960⟩,⟨Z1736,Z6424,Z1736,Z1736⟩,⟨(R u24 Z2853 24),(R Z7806 u104 104),(R u24 Z2853 24),(R u24 Z2853 24)⟩,Z4026⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4394,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u24 Z1203 24),Z5414,(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨Z2176,Z6761,Z2176,Z2176⟩,Z3207⟩,⟨⟨(R Z323 u39 39),Z4855,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1382,Z5935,Z1382,Z1382⟩,⟨(R u45 Z2339 45),(R (R Z7146 u71 71) u104 104),(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3454⟩,⟨⟨(R Z694 u16 16),(R (R Z4969 u12 12) u76 76),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u29 Z1505 29),(R Z6164 u71 71),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u60 Z2645 60),Z7555,(R u60 Z2645 60),(R u60 Z2645 60)⟩,Z3739⟩,⟨⟨(R u24 Z995 24),(R Z5105 u78 78),(R u24 Z995 24),(R u24 Z995 24)⟩,⟨Z1830,Z6508,Z1830,Z1830⟩,⟨(R u60 Z2958 60),(R Z7842 u64 64),(R u60 Z2958 60),(R u60 Z2958 60)⟩,(R (R Z4070 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u99 (R u65 Z118 65) 99),Z4659,(R u99 (R u65 Z118 65) 99),(R u99 (R u65 Z118 65) 99)⟩,⟨(R u24 Z1219 24),Z5490,(R u24 Z1219 24),(R u24 Z1219 24)⟩,⟨Z2208,(R Z6838 u64 64),Z2208,Z2208⟩,Z3304⟩,⟨⟨(R u65 Z434 65),(R (R (R Z4909 u12 12) u76 76) u78 78),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1411,Z6004,Z1411,Z1411⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z7282 u64 64),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3503⟩,⟨⟨(R u80 (R (R Z829 u76 76) u78 78) 80),(R (R Z4991 u12 12) u76 76),(R u80 (R (R Z829 u76 76) u78 78) 80),(R u80 (R (R Z829 u76 76) u78 78) 80)⟩,⟨(R u29 Z1556 29),Z6254,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨Z2734,(R Z7706 u104 104),Z2734,Z2734⟩,Z3830⟩,⟨⟨Z1018,(R Z5189 u78 78),Z1018,Z1018⟩,⟨(R u99 Z1854 99),Z6562,(R u99 Z1854 99),(R u99 Z1854 99)⟩,Z2997,(R (R Z4101 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4199,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u93 Z1083 93),Z5316,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R (R Z2053 u38 38) u39 39),Z6636,(R (R Z2053 u38 38) u39 39),(R (R Z2053 u38 38) u39 39)⟩,(R u60 Z3061 60)⟩,⟨⟨(R Z189 u76 76),(R (R Z4747 u12 12) u76 76),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1322,Z5613,Z1322,Z1322⟩,⟨(R u60 Z2250 60),Z6912,(R u60 Z2250 60),(R u60 Z2250 60)⟩,Z3333⟩,⟨⟨Z512,(R (R Z4935 u12 12) u76 76),Z512,Z512⟩,⟨(R (R Z1464 u76 76) u124 124),(R Z6070 u104 104),(R (R Z1464 u76 76) u124 124),(R (R Z1464 u76 76) u124 124)⟩,⟨(R (R u113 (R Z2521 u97 97) 113) u115 115),Z7499,(R (R u113 (R Z2521 u97 97) 113) u115 115),(R (R u113 (R Z2521 u97 97) 113) u115 115)⟩,Z3619⟩,⟨⟨Z927,(R (R Z5020 u12 12) u76 76),Z927,Z927⟩,⟨(R u80 Z1642 80),Z6390,(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R u119 (R u103 Z2816 103) 119),(R Z7746 u104 104),(R u119 (R u103 Z2816 103) 119),(R u119 (R u103 Z2816 103) 119)⟩,Z3883⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4314,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1144 u88 88),Z5353,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2152,(R Z6706 u64 64),Z2152,Z2152⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨Z276,Z4803,Z276,Z276⟩,⟨Z1353,Z5746,Z1353,Z1353⟩,⟨(R u45 Z2312 45),(R Z7084 u71 71),(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3384⟩,⟨⟨(R Z560 u76 76),(R (R Z4954 u12 12) u76 76),(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u93 Z1493 93),(R Z6132 u71 71),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u113 Z2553 113),(R Z7539 u104 104),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3692⟩,⟨⟨Z970,(R Z5057 u78 78),Z970,Z970⟩,⟨(R u102 Z1751 102),Z6432,(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨(R u119 Z2868 119),(R Z7815 u104 104),(R u119 Z2868 119),(R u119 Z2868 119)⟩,(R (R (R Z4050 u12 12) u76 76) u78 78)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4450,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u24 Z1207 24),Z5436,(R u24 Z1207 24),(R u24 Z1207 24)⟩,⟨Z2180,(R Z6798 u104 104),Z2180,Z2180⟩,(R (R Z3232 u55 55) u64 64)⟩,⟨⟨Z354,Z4866,Z354,Z354⟩,⟨Z1388,Z5962,Z1388,Z1388⟩,⟨(R u109 (R u102 Z2360 102) 109),(R Z7156 u71 71),(R u109 (R u102 Z2360 102) 109),(R u109 (R u102 Z2360 102) 109)⟩,Z3462⟩,⟨⟨(R Z745 u16 16),(R (R Z4975 u12 12) u76 76),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u29 Z1509 29),Z6178,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨Z2666,Z7582,Z2666,Z2666⟩,Z3759⟩,⟨⟨Z999,(R Z5127 u78 78),Z999,Z999⟩,⟨Z1834,Z6524,Z1834,Z1834⟩,Z2971,(R (R Z4075 u12 12) u76 76)⟩⟩,⟨⟨⟨Z141,Z4702,Z141,Z141⟩,⟨(R u24 Z1226 24),Z5511,(R u24 Z1226 24),(R u24 Z1226 24)⟩,⟨(R u99 Z2217 99),Z6846,(R u99 Z2217 99),(R u99 Z2217 99)⟩,(R Z3311 u124 124)⟩,⟨⟨(R u65 Z447 65),(R (R (R Z4915 u12 12) u76 76) u78 78),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1415,Z6012,Z1415,Z1415⟩,⟨(R u80 Z2474 80),(R Z7312 u104 104),(R u80 Z2474 80),(R u80 Z2474 80)⟩,Z3545⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z4997 u12 12) u76 76),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u29 Z1566 29),(R Z6290 u64 64),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨Z2762,(R (R Z7711 u64 64) u104 104),Z2762,Z2762⟩,Z3854⟩,⟨⟨Z1025,Z5197,Z1025,Z1025⟩,⟨Z1864,(R Z6568 u64 64),Z1864,Z1864⟩,(R u60 Z3006 60),(R (R Z4106 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4250,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u24 Z1106 24),Z5330,(R u24 Z1106 24),(R u24 Z1106 24)⟩,⟨Z2083,(R Z6651 u64 64),Z2083,Z2083⟩,(R u60 Z3068 60)⟩,⟨⟨(R Z193 u76 76),(R Z4756 u78 78),(R Z193 u76 76),(R Z193 u76 76)⟩,⟨Z1329,Z5636,Z1329,Z1329⟩,⟨(R u60 Z2259 60),(R Z6951 u104 104),(R u60 Z2259 60),(R u60 Z2259 60)⟩,Z3351⟩,⟨⟨Z530,(R (R Z4939 u12 12) u76 76),Z530,Z530⟩,⟨(R u29 Z1473 29),Z6082,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u49 Z2525 49),Z7515,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3635⟩,⟨⟨Z932,(R (R Z5040 u12 12) u76 76),Z932,Z932⟩,⟨(R Z1654 u88 88),(R Z6398 u64 64),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u119 (R u103 Z2823 103) 119),Z7757,(R u119 (R u103 Z2823 103) 119),(R u119 (R u103 Z2823 103) 119)⟩,(R (R Z3975 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4326,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1148,Z5369,Z1148,Z1148⟩,⟨Z2164,(R Z6723 u104 104),Z2164,Z2164⟩,(R Z3181 u64 64)⟩,⟨⟨(R u102 Z286 102),Z4820,(R u102 Z286 102),(R u102 Z286 102)⟩,⟨Z1357,Z5784,Z1357,Z1357⟩,⟨(R u109 Z2323 109),(R Z7089 u71 71),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3413⟩,⟨⟨Z618,(R (R Z4960 u12 12) u76 76),Z618,Z618⟩,⟨(R u93 Z1497 93),(R Z6144 u71 71),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u113 Z2557 113),(R Z7544 u104 104),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3715⟩,⟨⟨(R Z985 u115 115),(R Z5072 u78 78),(R Z985 u115 115),(R Z985 u115 115)⟩,⟨(R Z1762 u97 97),Z6444,(R Z1762 u97 97),(R Z1762 u97 97)⟩,⟨(R u113 Z2921 113),Z7821,(R u113 Z2921 113),(R u113 Z2921 113)⟩,(R (R Z4058 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4498,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u24 Z1211 24),Z5457,(R u24 Z1211 24),(R u24 Z1211 24)⟩,⟨Z2184,(R Z6810 u104 104),Z2184,Z2184⟩,(R u119 Z3242 119)⟩,⟨⟨Z360,Z4887,Z360,Z360⟩,⟨Z1395,Z5978,Z1395,Z1395⟩,⟨(R u45 Z2385 45),Z7209,(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3489⟩,⟨⟨(R (R Z776 u71 71) u111 111),(R (R Z4980 u12 12) u76 76),(R (R Z776 u71 71) u111 111),(R (R Z776 u71 71) u111 111)⟩,⟨(R u93 Z1530 93),Z6194,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R (R Z2675 u115 115) u124 124),(R Z7609 u104 104),(R (R Z2675 u115 115) u124 124),(R (R Z2675 u115 115) u124 124)⟩,Z3764⟩,⟨⟨Z1003,(R Z5152 u78 78),Z1003,Z1003⟩,⟨Z1838,(R Z6540 u104 104),Z1838,Z1838⟩,Z2989,(R (R Z4082 u12 12) u76 76)⟩⟩,⟨⟨⟨Z164,(R (R (R Z4733 u12 12) u76 76) u78 78),Z164,Z164⟩,⟨(R u93 Z1281 93),Z5538,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u99 Z2224 99),(R Z6858 u104 104),(R u99 Z2224 99),(R u99 Z2224 99)⟩,(R Z3315 u124 124)⟩,⟨⟨Z465,(R (R (R Z4920 u12 12) u76 76) u78 78),Z465,Z465⟩,⟨(R u60 Z1422 60),Z6024,(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨(R u49 Z2490 49),(R Z7374 u104 104),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3566⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z5002 u12 12) u76 76),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1580 93),Z6358,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u102 Z2770 102),(R Z7717 u64 64),(R u102 Z2770 102),(R u102 Z2770 102)⟩,Z3864⟩,⟨⟨(R Z1036 u88 88),Z5216,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R u102 Z1968 102),(R Z6608 u104 104),(R u102 Z1968 102),(R u102 Z1968 102)⟩,Z3037,(R (R Z4117 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4261,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1114,Z5338,Z1114,Z1114⟩,⟨(R u109 Z2116 109),Z6664,(R u109 Z2116 109),(R u109 Z2116 109)⟩,(R (R u60 Z3075 60) u64 64)⟩,⟨⟨(R (R Z244 u71 71) u101 101),Z4784,(R (R Z244 u71 71) u101 101),(R (R Z244 u71 71) u101 101)⟩,⟨Z1343,Z5646,Z1343,Z1343⟩,⟨Z2279,Z6987,Z2279,Z2279⟩,Z3357⟩,⟨⟨Z550,(R (R Z4945 u12 12) u76 76),Z550,Z550⟩,⟨(R u93 Z1485 93),(R Z6098 u64 64),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u49 Z2529 49),(R Z7521 u64 64),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3653⟩,⟨⟨Z941,(R (R Z5045 u12 12) u76 76),Z941,Z941⟩,⟨Z1712,Z6412,Z1712,Z1712⟩,⟨(R u119 (R u103 Z2833 103) 119),(R Z7800 u104 104),(R u119 (R u103 Z2833 103) 119),(R u119 (R u103 Z2833 103) 119)⟩,Z3995⟩⟩,⟨⟨⟨Z61,Z4362,Z61,Z61⟩,⟨(R u119 Z1187 119),Z5380,(R u119 Z1187 119),(R u119 Z1187 119)⟩,⟨Z2172,(R (R Z6740 u71 71) u104 104),Z2172,Z2172⟩,Z3196⟩,⟨⟨Z308,Z4836,Z308,Z308⟩,⟨Z1368,Z5845,Z1368,Z1368⟩,⟨(R u45 Z2332 45),(R (R Z7120 u71 71) u104 104),(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3424⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z4965 u12 12) u76 76),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1501 29),(R Z6152 u71 71),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u49 Z2579 49),Z7550,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3722⟩,⟨⟨(R u24 Z990 24),(R Z5086 u78 78),(R u24 Z990 24),(R u24 Z990 24)⟩,⟨(R u103 (R u99 Z1809 99) 103),Z6496,(R u103 (R u99 Z1809 99) 103),(R u103 (R u99 Z1809 99) 103)⟩,⟨(R u113 Z2939 113),(R Z7832 u64 64),(R u113 Z2939 113),(R u113 Z2939 113)⟩,(R (R Z4065 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4531,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u24 Z1215 24),Z5467,(R u24 Z1215 24),(R u24 Z1215 24)⟩,⟨Z2188,Z6829,Z2188,Z2188⟩,Z3294⟩,⟨⟨(R u24 Z372 24),(R (R (R Z4905 u12 12) u76 76) u78 78),(R u24 Z372 24),(R u24 Z372 24)⟩,⟨Z1407,Z5992,Z1407,Z1407⟩,⟨(R u45 Z2398 45),Z7275,(R u45 Z2398 45),(R u45 Z2398 45)⟩,Z3496⟩,⟨⟨(R u80 Z823 80),(R (R Z4986 u12 12) u76 76),(R u80 Z823 80),(R u80 Z823 80)⟩,⟨(R Z1552 u78 78),Z6214,(R Z1552 u78 78),(R Z1552 u78 78)⟩,⟨(R (R Z2679 u115 115) u124 124),(R Z7689 u104 104),(R (R Z2679 u115 115) u124 124),(R (R Z2679 u115 115) u124 124)⟩,Z3794⟩,⟨⟨(R u24 Z1007 24),(R Z5176 u78 78),(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨(R u99 Z1847 99),Z6548,(R u99 Z1847 99),(R u99 Z1847 99)⟩,(R Z2993 u124 124),(R (R Z4095 u12 12) u76 76)⟩⟩,⟨⟨⟨Z173,(R (R Z4737 u12 12) u76 76),Z173,Z173⟩,⟨(R u93 Z1293 93),Z5577,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2231,Z6863,Z2231,Z2231⟩,Z3320⟩,⟨⟨Z478,(R (R Z4924 u12 12) u76 76),Z478,Z478⟩,⟨(R u60 Z1431 60),Z6034,(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R u49 Z2502 49),(R Z7396 u64 64),(R u49 Z2502 49),(R u49 Z2502 49)⟩,Z3591⟩,⟨⟨Z906,(R (R Z5008 u12 12) u76 76),Z906,Z906⟩,⟨(R u93 Z1590 93),(R Z6370 u104 104),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u102 Z2774 102),(R Z7726 u64 64),(R u102 Z2774 102),(R u102 Z2774 102)⟩,Z3874⟩,⟨⟨(R Z1040 u88 88),Z5273,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R (R u102 (R Z1973 u101 101) 102) u104 104),(R Z6620 u104 104),(R (R u102 (R Z1973 u101 101) 102) u104 104),(R (R u102 (R Z1973 u101 101) 102) u104 104)⟩,(R (R Z3046 u115 115) u124 124),(R Z4130 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4182 u78 78),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u93 Z1076 93),Z5306,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z2049,Z6630,Z2049,Z2049⟩,(R u60 Z3055 60)⟩,⟨⟨Z183,(R (R Z4744 u12 12) u76 76),Z183,Z183⟩,⟨Z1316,Z5593,Z1316,Z1316⟩,⟨(R u60 Z2245 60),(R Z6887 u71 71),(R u60 Z2245 60),(R u60 Z2245 60)⟩,Z3328⟩,⟨⟨(R (R Z507 u76 76) u78 78),(R (R Z4931 u12 12) u76 76),(R (R Z507 u76 76) u78 78),(R (R Z507 u76 76) u78 78)⟩,⟨Z1450,Z6060,Z1450,Z1450⟩,⟨(R u113 Z2515 113),Z7494,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3616⟩,⟨⟨Z923,(R (R Z5016 u12 12) u76 76),Z923,Z923⟩,⟨(R u93 Z1595 93),Z6380,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u102 Z2780 102),(R Z7742 u104 104),(R u102 Z2780 102),(R u102 Z2780 102)⟩,Z3880⟩⟩,⟨⟨⟨Z35,Z4294,Z35,Z35⟩,⟨Z1140,Z5345,Z1140,Z1140⟩,⟨Z2136,Z6680,Z2136,Z2136⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨(R Z270 u38 38),Z4798,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1348,Z5713,Z1348,Z1348⟩,⟨(R u45 Z2297 45),(R Z7021 u64 64),(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3376⟩,⟨⟨Z557,(R (R Z4951 u12 12) u76 76),Z557,Z557⟩,⟨(R u93 Z1490 93),(R Z6118 u71 71),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u113 Z2550 113),Z7528,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3689⟩,⟨⟨Z962,(R (R Z5052 u12 12) u76 76),Z962,Z962⟩,⟨(R Z1737 u38 38),Z6426,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u24 Z2856 24),(R (R Z7807 u64 64) u104 104),(R u24 Z2856 24),(R u24 Z2856 24)⟩,Z4034⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4395,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u24 Z1204 24),Z5417,(R u24 Z1204 24),(R u24 Z1204 24)⟩,⟨Z2177,(R Z6778 u64 64),Z2177,Z2177⟩,Z3208⟩,⟨⟨(R Z324 u39 39),Z4858,(R Z324 u39 39),(R Z324 u39 39)⟩,⟨Z1383,Z5954,Z1383,Z1383⟩,⟨(R u109 Z2356 109),(R (R Z7147 u71 71) u104 104),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3456⟩,⟨⟨(R Z695 u16 16),(R (R Z4972 u12 12) u76 76),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u29 Z1506 29),(R (R Z6166 u64 64) u71 71),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u60 Z2646 60),(R Z7556 u64 64),(R u60 Z2646 60),(R u60 Z2646 60)⟩,Z3741⟩,⟨⟨(R u24 Z996 24),(R Z5110 u78 78),(R u24 Z996 24),(R u24 Z996 24)⟩,⟨Z1831,Z6510,Z1831,Z1831⟩,⟨(R u60 Z2959 60),(R Z7852 u64 64),(R u60 Z2959 60),(R u60 Z2959 60)⟩,(R (R Z4071 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4666,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u24 Z1220 24),Z5493,(R u24 Z1220 24),(R u24 Z1220 24)⟩,⟨(R Z2210 u35 35),(R Z6840 u104 104),(R Z2210 u35 35),(R Z2210 u35 35)⟩,Z3305⟩,⟨⟨(R u65 Z440 65),(R (R (R Z4910 u12 12) u76 76) u78 78),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1412,Z6006,Z1412,Z1412⟩,⟨(R (R Z2460 u16 16) u64 64),Z7284,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,Z3505⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4992 u12 12) u76 76),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1557 29),(R Z6262 u104 104),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨Z2736,(R Z7707 u104 104),Z2736,Z2736⟩,Z3843⟩,⟨⟨Z1019,Z5194,Z1019,Z1019⟩,⟨Z1858,(R Z6565 u64 64),Z1858,Z1858⟩,(R Z2998 u124 124),(R (R Z4102 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4206,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1091,Z5317,Z1091,Z1091⟩,⟨(R (R Z2054 u38 38) u39 39),Z6644,(R (R Z2054 u38 38) u39 39),(R (R Z2054 u38 38) u39 39)⟩,(R u60 Z3062 60)⟩,⟨⟨Z190,(R (R Z4749 u12 12) u76 76),Z190,Z190⟩,⟨Z1323,Z5616,Z1323,Z1323⟩,⟨Z2253,Z6946,Z2253,Z2253⟩,Z3337⟩,⟨⟨Z524,(R (R Z4936 u12 12) u76 76),Z524,Z524⟩,⟨(R (R Z1465 u76 76) u124 124),Z6074,(R (R Z1465 u76 76) u124 124),(R (R Z1465 u76 76) u124 124)⟩,⟨Z2522,(R Z7500 u64 64),Z2522,Z2522⟩,Z3620⟩,⟨⟨Z929,(R (R Z5036 u12 12) u76 76),Z929,Z929⟩,⟨(R u80 Z1644 80),Z6392,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u119 Z2817 119),(R (R Z7747 u64 64) u104 104),(R u119 Z2817 119),(R u119 Z2817 119)⟩,Z3885⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4315,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1145 u88 88),Z5358,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z2156,(R Z6708 u64 64),Z2156,Z2156⟩,Z3158⟩,⟨⟨(R u102 Z277 102),Z4806,(R u102 Z277 102),(R u102 Z277 102)⟩,⟨Z1354,Z5770,Z1354,Z1354⟩,⟨(R u109 Z2314 109),(R Z7085 u71 71),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3385⟩,⟨⟨(R Z561 u76 76),(R (R Z4955 u12 12) u76 76),(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u93 Z1494 93),(R (R Z6138 u71 71) u104 104),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u113 Z2554 113),(R Z7540 u104 104),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3708⟩,⟨⟨Z979,(R Z5067 u78 78),Z979,Z979⟩,⟨Z1752,Z6438,Z1752,Z1752⟩,⟨(R u119 Z2871 119),(R (R Z7817 u64 64) u104 104),(R u119 Z2871 119),(R u119 Z2871 119)⟩,(R (R (R Z4051 u12 12) u76 76) u78 78)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4462,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u24 Z1208 24),Z5438,(R u24 Z1208 24),(R u24 Z1208 24)⟩,⟨Z2181,Z6800,Z2181,Z2181⟩,(R (R Z3233 u55 55) u64 64)⟩,⟨⟨(R u24 Z356 24),Z4867,(R u24 Z356 24),(R u24 Z356 24)⟩,⟨Z1391,Z5966,Z1391,Z1391⟩,⟨(R u109 Z2361 109),(R (R Z7157 u64 64) u71 71),(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3463⟩,⟨⟨(R Z747 u16 16),(R (R Z4977 u12 12) u76 76),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u29 Z1510 29),Z6180,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨Z2667,(R Z7587 u64 64),Z2667,Z2667⟩,Z3760⟩,⟨⟨(R u24 Z1000 24),(R Z5136 u78 78),(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨Z1835,Z6528,Z1835,Z1835⟩,Z2978,(R (R Z4078 u12 12) u76 76)⟩⟩,⟨⟨⟨Z148,Z4715,Z148,Z148⟩,⟨(R u24 Z1227 24),Z5522,(R u24 Z1227 24),(R u24 Z1227 24)⟩,⟨Z2218,(R Z6847 u64 64),Z2218,Z2218⟩,(R Z3312 u124 124)⟩,⟨⟨(R u65 Z452 65),(R (R (R Z4916 u12 12) u76 76) u78 78),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u60 Z1417 60),Z6018,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u80 Z2477 80),Z7314,(R u80 Z2477 80),(R u80 Z2477 80)⟩,Z3546⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4998 u12 12) u76 76),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1567 29),(R Z6292 u64 64),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u102 Z2763 102),Z7712,(R u102 Z2763 102),(R u102 Z2763 102)⟩,Z3859⟩,⟨⟨Z1030,Z5206,Z1030,Z1030⟩,⟨(R Z1870 u104 104),(R Z6602 u104 104),(R Z1870 u104 104),(R Z1870 u104 104)⟩,(R u60 Z3009 60),(R (R Z4107 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4251,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u24 Z1107 24),Z5334,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨(R u45 Z2084 45),(R Z6652 u64 64),(R u45 Z2084 45),(R u45 Z2084 45)⟩,(R u60 Z3072 60)⟩,⟨⟨Z194,(R Z4761 u78 78),Z194,Z194⟩,⟨Z1330,Z5637,Z1330,Z1330⟩,⟨Z2269,Z6953,Z2269,Z2269⟩,Z3352⟩,⟨⟨Z531,(R (R Z4940 u12 12) u76 76),Z531,Z531⟩,⟨(R u29 Z1476 29),Z6084,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u49 Z2526 49),Z7516,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3639⟩,⟨⟨Z933,(R (R Z5041 u12 12) u76 76),Z933,Z933⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z6400 u64 64),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u119 (R u103 Z2827 103) 119),(R Z7758 u64 64),(R u119 (R u103 Z2827 103) 119),(R u119 (R u103 Z2827 103) 119)⟩,Z3990⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4330,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u24 Z1149 24),Z5371,(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨Z2165,Z6724,Z2165,Z2165⟩,(R Z3182 u64 64)⟩,⟨⟨(R u102 Z289 102),Z4824,(R u102 Z289 102),(R u102 Z289 102)⟩,⟨Z1358,Z5785,Z1358,Z1358⟩,⟨(R u109 Z2324 109),(R Z7092 u71 71),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3417⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z4961 u12 12) u76 76),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1498 93),(R Z6146 u71 71),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u113 Z2558 113),(R (R Z7545 u64 64) u104 104),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3716⟩,⟨⟨(R Z986 u115 115),(R Z5075 u78 78),(R Z986 u115 115),(R Z986 u115 115)⟩,⟨(R u103 (R u99 Z1796 99) 103),(R Z6446 u64 64),(R u103 (R u99 Z1796 99) 103),(R u103 (R u99 Z1796 99) 103)⟩,⟨(R u113 Z2927 113),(R Z7822 u64 64),(R u113 Z2927 113),(R u113 Z2927 113)⟩,(R (R Z4059 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4510,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u24 Z1212 24),Z5459,(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨Z2185,Z6811,Z2185,Z2185⟩,(R Z3260 u111 111)⟩,⟨⟨(R u24 Z363 24),Z4888,(R u24 Z363 24),(R u24 Z363 24)⟩,⟨Z1396,Z5980,Z1396,Z1396⟩,⟨(R u45 Z2386 45),Z7220,(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3491⟩,⟨⟨(R u80 Z811 80),(R (R Z4981 u12 12) u76 76),(R u80 Z811 80),(R u80 Z811 80)⟩,⟨(R u93 Z1531 93),(R Z6202 u104 104),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R (R Z2676 u115 115) u124 124),Z7612,(R (R Z2676 u115 115) u124 124),(R (R Z2676 u115 115) u124 124)⟩,Z3769⟩,⟨⟨Z1004,(R Z5153 u78 78),Z1004,Z1004⟩,⟨(R Z1839 u35 35),Z6542,(R Z1839 u35 35),(R Z1839 u35 35)⟩,Z2990,(R (R Z4083 u12 12) u76 76)⟩⟩,⟨⟨⟨(R Z165 u12 12),(R (R Z4734 u12 12) u76 76),(R Z165 u12 12),(R Z165 u12 12)⟩,⟨(R u93 Z1286 93),Z5547,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2225,(R Z6860 u104 104),Z2225,Z2225⟩,(R Z3316 u124 124)⟩,⟨⟨Z466,(R (R Z4921 u12 12) u76 76),Z466,Z466⟩,⟨Z1424,(R Z6026 u64 64),Z1424,Z1424⟩,⟨(R u49 Z2493 49),(R (R Z7376 u64 64) u104 104),(R u49 Z2493 49),(R u49 Z2493 49)⟩,Z3575⟩,⟨⟨Z883,(R (R Z5005 u12 12) u76 76),Z883,Z883⟩,⟨(R u93 Z1581 93),Z6360,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2771,Z7720,Z2771,Z2771⟩,Z3866⟩,⟨⟨(R Z1037 u88 88),Z5217,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R u102 Z1969 102),(R Z6610 u104 104),(R u102 Z1969 102),(R u102 Z1969 102)⟩,Z3038,(R (R Z4118 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4263,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1120,Z5339,Z1120,Z1120⟩,⟨(R u109 Z2121 109),Z6668,(R u109 Z2121 109),(R u109 Z2121 109)⟩,(R (R u60 Z3077 60) u64 64)⟩,⟨⟨Z247,Z4787,Z247,Z247⟩,⟨Z1344,Z5658,Z1344,Z1344⟩,⟨(R (R Z2291 u76 76) u124 124),Z6996,(R (R Z2291 u76 76) u124 124),(R (R Z2291 u76 76) u124 124)⟩,Z3359⟩,⟨⟨Z551,(R (R Z4946 u12 12) u76 76),Z551,Z551⟩,⟨(R u93 Z1486 93),(R Z6100 u64 64),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u49 Z2530 49),(R Z7523 u104 104),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3654⟩,⟨⟨Z943,(R (R Z5046 u12 12) u76 76),Z943,Z943⟩,⟨(R Z1733 u38 38),(R Z6418 u104 104),(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨(R u119 (R Z2835 u115 115) 119),(R Z7801 u104 104),(R u119 (R Z2835 u115 115) 119),(R u119 (R Z2835 u115 115) 119)⟩,Z3998⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4366,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u119 Z1192 119),Z5381,(R u119 Z1192 119),(R u119 Z1192 119)⟩,⟨Z2173,(R Z6741 u71 71),Z2173,Z2173⟩,Z3199⟩,⟨⟨Z314,Z4837,Z314,Z314⟩,⟨Z1369,Z5849,Z1369,Z1369⟩,⟨(R u45 Z2333 45),(R Z7121 u71 71),(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3427⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4966 u12 12) u76 76),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1502 29),(R Z6158 u71 71),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u49 Z2590 49),(R Z7551 u64 64),(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3733⟩,⟨⟨Z992,(R Z5087 u78 78),Z992,Z992⟩,⟨(R (R u99 (R Z1815 u97 97) 99) u115 115),(R Z6502 u104 104),(R (R u99 (R Z1815 u97 97) 99) u115 115),(R (R u99 (R Z1815 u97 97) 99) u115 115)⟩,⟨Z2942,(R Z7836 u64 64),Z2942,Z2942⟩,(R (R Z4066 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4538,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u24 Z1216 24),Z5469,(R u24 Z1216 24),(R u24 Z1216 24)⟩,⟨Z2189,(R Z6831 u104 104),Z2189,Z2189⟩,Z3298⟩,⟨⟨(R u80 Z390 80),(R (R (R Z4906 u12 12) u76 76) u78 78),(R u80 Z390 80),(R u80 Z390 80)⟩,⟨Z1408,(R Z5998 u104 104),Z1408,Z1408⟩,⟨Z2435,Z7276,Z2435,Z2435⟩,Z3498⟩,⟨⟨(R u80 (R (R Z824 u76 76) u78 78) 80),(R (R Z4987 u12 12) u76 76),(R u80 (R (R Z824 u76 76) u78 78) 80),(R u80 (R (R Z824 u76 76) u78 78) 80)⟩,⟨Z1553,Z6224,Z1553,Z1553⟩,⟨(R u119 (R u113 Z2708 113) 119),Z7691,(R u119 (R u113 Z2708 113) 119),(R u119 (R u113 Z2708 113) 119)⟩,Z3799⟩,⟨⟨(R u24 Z1008 24),(R Z5177 u78 78),(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨(R u99 Z1848 99),Z6550,(R u99 Z1848 99),(R u99 Z1848 99)⟩,(R Z2994 u124 124),(R (R Z4097 u12 12) u76 76)⟩⟩,⟨⟨⟨Z174,(R (R Z4738 u12 12) u76 76),Z174,Z174⟩,⟨(R u93 Z1299 93),Z5579,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u99 Z2235 99),(R Z6868 u64 64),(R u99 Z2235 99),(R u99 Z2235 99)⟩,Z3321⟩,⟨⟨(R Z483 u12 12),(R (R Z4925 u12 12) u76 76),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R Z1434 u12 12),Z6038,(R Z1434 u12 12),(R Z1434 u12 12)⟩,⟨(R u49 Z2505 49),(R Z7397 u64 64),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3596⟩,⟨⟨Z907,(R (R Z5010 u12 12) u76 76),Z907,Z907⟩,⟨(R u93 Z1591 93),(R Z6372 u104 104),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨Z2775,Z7730,Z2775,Z2775⟩,Z3875⟩,⟨⟨(R Z1041 u88 88),Z5293,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R (R u102 (R Z1974 u101 101) 102) u104 104),(R Z6622 u104 104),(R (R u102 (R Z1974 u101 101) 102) u104 104),(R (R u102 (R Z1974 u101 101) 102) u104 104)⟩,(R (R Z3047 u115 115) u124 124),(R Z4134 u78 78)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29679 ok29679)
