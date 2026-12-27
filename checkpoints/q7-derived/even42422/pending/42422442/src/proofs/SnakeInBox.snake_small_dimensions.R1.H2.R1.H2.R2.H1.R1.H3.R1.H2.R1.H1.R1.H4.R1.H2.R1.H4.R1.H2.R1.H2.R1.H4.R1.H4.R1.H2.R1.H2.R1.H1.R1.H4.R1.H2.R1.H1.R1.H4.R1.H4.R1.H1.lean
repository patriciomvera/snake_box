import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H4_R1_H4_R1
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
private def s35166 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3350935) (lf 9002749779680795328532) (lf 155653)) (node (lf 1368227) (lf 1008901980485607470) (lf 1368227) (lf 1368227)) (node (lf 4094009373) (lf 7084333445201925619756) (lf 4094009373) (lf 4094009373)) (node (lf 6510321741) (lf 828759098861748272) (lf 6510321741) (lf 6510321741))) (node (node (lf 79791760533807327459983364) (lf 3547567) (lf 8560226081394077073430) (lf 79791760533807327459983364)) (node (lf 59926672416781) (lf 1144037459110920259) (lf 59926672416781) (lf 59926672416781)) (node (lf 8412670170696942895236) (lf 7822284277342989189172) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15369543845) (lf 1130537660848177232) (lf 15369543845) (lf 15369543845))) (node (node (lf 1140973577) (lf 3211639) (lf 8560118003799113007142) (lf 1140973577)) (node (lf 3288702993) (lf 1134990677302804504) (lf 3288702993) (lf 3288702993)) (node (lf 130306155323595) (lf 1130534357481406472) (lf 130306155323595) (lf 130306155323595)) (node (lf 139654017630382) (lf 6493992579054663139336) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 5838921751) (lf 954870333587488792) (lf 1153049060304551992) (lf 5838921751)) (node (lf 135802505339063) (lf 819749693805658140) (lf 135802505339063) (lf 135802505339063)) (node (lf 102762974726246480931749908) (lf 1130517865612050452) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 2023657) (lf 7674584201973245181964) (lf 2023657) (lf 2023657)))) (node (node (node (lf 1597579) (lf 3326229) (lf 9002839851673342902292) (lf 1597579)) (node (lf 3154436103) (lf 864791194952532022) (lf 3154436103) (lf 3154436103)) (node (lf 8523341879) (lf 7379562415175108132908) (lf 8523341879) (lf 8523341879)) (node (lf 17114603743) (lf 1107982275759226928) (lf 17114603743) (lf 17114603743))) (node (node (lf 9597722763) (lf 3391821) (lf 1153012775078117412) (lf 9597722763)) (node (lf 6936768500368374268044) (lf 9371630615761105649680) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 57729796874311) (lf 8265042165009354391606) (lf 57729796874311) (lf 57729796874311)) (node (lf 16040911015) (lf 1130537662727225452) (lf 16040911015) (lf 16040911015))) (node (node (lf 97316511015053) (lf 3383707) (lf 8781713119864653971494) (lf 97316511015053)) (node (lf 12148170899) (lf 7527055291976643887128) (lf 12148170899) (lf 12148170899)) (node (lf 8707854109071898083468) (lf 882790748511567884) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1657384043480219696) (lf 7231916385199915925512) (lf 1657384043480219696) (lf 1657384043480219696))) (node (node (lf 1677910025) (lf 100066497314844) (lf 9076843027138708570180) (lf 1677910025)) (node (lf 4362543159) (lf 1008901980485435420) (lf 4362543159) (lf 4362543159)) (node (lf 14430134471) (lf 1130511268676403222) (lf 14430134471) (lf 14430134471)) (node (lf 2072827) (lf 6493992582353198022670) (lf 2072827) (lf 2072827)))) (node (node (node (lf 10000375941) (lf 3211559) (lf 1153049057888632852) (lf 10000375941)) (node (lf 3825606695) (lf 1008911876090232867) (lf 3825606695) (lf 3825606695)) (node (lf 106115557171377) (lf 9371954890327439704108) (lf 106115557171377) (lf 106115557171377)) (node (lf 106994141370981130044981282) (lf 140754334187576) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 95117487743115) (lf 3408215) (lf 1153022670682914852) (lf 95117487743115)) (node (lf 91277957943850287122169870) (lf 7822194185559232315408) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 128107132035271) (lf 9298167931624653324364) (lf 128107132035271) (lf 128107132035271)) (node (lf 9224444023324234301610) (lf 5460875831733246869512) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 5570224147) (lf 819744752043212816) (lf 7674737344151785357360) (lf 5570224147)) (node (lf 93091568025198314593337380) (lf 7527091320773662916632) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 5436448785) (lf 738675560569667598) (lf 5436448785) (lf 5436448785)) (node (lf 139104664576181) (lf 7674728314962298044424) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 12416393365) (lf 123151745048604) (lf 1153052359779008582) (lf 12416393365)) (node (lf 864792845495992472) (lf 963870381587218460) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 15101239497) (lf 882795697320525860) (lf 15101239497) (lf 15101239497)) (node (lf 9335178535360133824700) (lf 1153018271159943182) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 9597689991) (lf 3522869) (lf 1153018271696814102) (lf 9597689991)) (node (lf 10920940896786848186376) (lf 1008918477656555596) (lf 10920940896786848186376) (lf 10920940896786848186376)) (node (lf 1663171) (lf 7896125293534955274286) (lf 1663171) (lf 1663171)) (node (lf 1876069) (lf 1044943975603830854) (lf 1876069) (lf 1876069))) (node (node (lf 3154255887) (lf 3162467) (lf 8781695104366632828964) (lf 3154255887)) (node (lf 8781505959783715618958) (lf 8265060158517142978576) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1663051) (lf 1130494775062216712) (lf 1663051) (lf 1663051)) (node (lf 1135037413930401964) (lf 8707529810309797806088) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 83418980840614172431630340) (lf 83567380234264) (lf 7305793459875714990136) (lf 83418980840614172431630340)) (node (lf 9002857885867424645268) (lf 7822338305145354944536) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 114912656949392) (lf 1062934733740933134) (lf 114912656949392) (lf 114912656949392)) (node (lf 17114783987) (lf 9076842994153359736840) (lf 17114783987) (lf 17114783987))) (node (node (lf 794649) (lf 900827139401121836) (lf 9076897092324469669996) (lf 794649)) (node (lf 1564827) (lf 954875276826345500) (lf 1564827) (lf 1564827)) (node (lf 1810643) (lf 882796796832153638) (lf 1810643) (lf 1810643)) (node (lf 17249067201) (lf 1153051256509267982) (lf 17249067201) (lf 17249067201))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3514795) (lf 9002758786880050085908) (lf 77978150488493595035746308)) (node (lf 3557138469) (lf 819754099167117364) (lf 3557138469) (lf 3557138469)) (node (lf 12953559213) (lf 9371729710346070769708) (lf 12953559213) (lf 12953559213)) (node (lf 8389369941) (lf 891809493645049904) (lf 8389369941) (lf 8389369941))) (node (node (lf 84122371432581) (lf 3260741) (lf 8781695096670051434518) (lf 84122371432581)) (node (lf 90673421184014633310388236) (lf 684626310076760080) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 47833655336967) (lf 7822320306140008218676) (lf 47833655336967) (lf 47833655336967)) (node (lf 7047274535) (lf 1130533264412213352) (lf 7047274535) (lf 7047274535))) (node (node (lf 5435957263) (lf 3342711) (lf 1153022670817132582) (lf 5435957263)) (node (lf 4362477585) (lf 6715389545532692463640) (lf 4362477585) (lf 4362477585)) (node (lf 130305886871693) (lf 1130538755527983112) (lf 130305886871693) (lf 130305886871693)) (node (lf 7449976881) (lf 8707601867903835865096) (lf 7449976881) (lf 7449976881))) (node (node (lf 100615582834823) (lf 1008913529116033048) (lf 1153052358839484472) (lf 100615582834823)) (node (lf 105015642742935) (lf 954857684640038940) (lf 105015642742935) (lf 105015642742935)) (node (lf 16443482325) (lf 1130533258775068692) (lf 16443482325) (lf 16443482325)) (node (lf 2105589) (lf 8707655913298387664908) (lf 2105589) (lf 2105589)))) (node (node (node (lf 1089541) (lf 3391773) (lf 8560172037099036901396) (lf 1089541)) (node (lf 100617059360903) (lf 1008906378532118582) (lf 100617059360903) (lf 100617059360903)) (node (lf 12953575607) (lf 7527172396562072010796) (lf 12953575607) (lf 12953575607)) (node (lf 193520556802128) (lf 1130511270958104632) (lf 193520556802128) (lf 193520556802128))) (node (node (lf 13624500363) (lf 3359055) (lf 7674638258362913259556) (lf 13624500363)) (node (lf 8707709974640019669132) (lf 819734300642738192) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 44535120437257) (lf 9371954895824997842998) (lf 44535120437257) (lf 44535120437257)) (node (lf 9076870068535266164902) (lf 140754334613612) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 97316510998665) (lf 3506559) (lf 7305739412282139934768) (lf 97316510998665)) (node (lf 8929043885775664726162) (lf 9297942723055982067736) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 5436399631) (lf 1130517865075179532) (lf 5436399631) (lf 5436399631)) (node (lf 16577896691) (lf 8707655911099364409352) (lf 16577896691) (lf 16577896691))) (node (node (lf 3825410069) (lf 105564055535644) (lf 1153051260133146692) (lf 3825410069)) (node (lf 3825639449) (lf 864790088797028380) (lf 3825639449) (lf 3825639449)) (node (lf 14967038103) (lf 1130531059885998102) (lf 14967038103) (lf 14967038103)) (node (lf 2072701) (lf 7674584203072756809742) (lf 2072701) (lf 2072701)))) (node (node (node (lf 13221666949) (lf 3391789) (lf 6125057705276382412822) (lf 13221666949)) (node (lf 7046897703) (lf 1135012670153392192) (lf 7046897703) (lf 7046897703)) (node (lf 869299194305118384) (lf 9371756733043346669614) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1876163) (lf 936856485035114564) (lf 1876163) (lf 1876163))) (node (node (lf 112709673787525) (lf 3359067) (lf 8781532974780047196196) (lf 112709673787525)) (node (lf 131403519221931) (lf 7084333429808762830864) (lf 131403519221931) (lf 131403519221931)) (node (lf 128106595147913) (lf 9298167936022699835476) (lf 128106595147913) (lf 128106595147913)) (node (lf 7315497005) (lf 8559928836122088685576) (lf 7315497005) (lf 7315497005))) (node (node (lf 7748434236364146507923) (lf 900809545336029200) (lf 8560226095687728234544) (lf 7748434236364146507923)) (node (lf 99517816152213) (lf 7379562404179991855128) (lf 99517816152213) (lf 99517816152213)) (node (lf 794705) (lf 792718756098211854) (lf 794705) (lf 794705)) (node (lf 16443547829) (lf 1153029265873731592) (lf 16443547829) (lf 16443547829))) (node (node (lf 1269899) (lf 138549404860444) (lf 1153049061915164752) (lf 1269899)) (node (lf 516147) (lf 900825483422728220) (lf 516147) (lf 516147)) (node (lf 14295834777) (lf 1130531060825522212) (lf 14295834777) (lf 14295834777)) (node (lf 14093884496544902529086) (lf 8707745986390446866446) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 10134610055) (lf 3506487) (lf 8781478923887937257494) (lf 10134610055)) (node (lf 7181017131) (lf 1144026468625399884) (lf 7181017131) (lf 7181017131)) (node (lf 97926090784102505085681668) (lf 9371900848231422787630) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7315693637) (lf 1071965573368102982) (lf 7315693637) (lf 7315693637))) (node (node (lf 96216999387271) (lf 3285391) (lf 9076861023945032040484) (lf 96216999387271)) (node (lf 35737416622125) (lf 9298167898639304491024) (lf 35737416622125) (lf 35737416622125)) (node (lf 15772246155) (lf 1130504670667014152) (lf 15772246155) (lf 15772246155)) (node (lf 909419) (lf 1153002877594271752) (lf 909419) (lf 909419))) (node (node (lf 117110136316053) (lf 810737553325326360) (lf 9076680890955053170744) (lf 117110136316053)) (node (lf 65424633258007) (lf 9371864807339775852568) (lf 65424633258007) (lf 65424633258007)) (node (lf 5839167571) (lf 1130538755930636302) (lf 5839167571) (lf 5839167571)) (node (lf 17114783927) (lf 1153051256106614792) (lf 17114783927) (lf 17114783927))) (node (node (lf 1946361873) (lf 1008900880973979692) (lf 1946361873) (lf 1946361873)) (node (lf 2056371) (lf 1144026463994478620) (lf 2056371) (lf 2056371)) (node (lf 1827027) (lf 936839992360697894) (lf 1827027) (lf 1827027)) (node (lf 141304224555201) (lf 7231799298206673846292) (lf 141304224555201) (lf 141304224555201))))) (node (node (node (node (lf 1335429) (lf 3211529) (lf 9002803822876323872788) (lf 1335429)) (node (lf 125905692565637) (lf 954870335466537012) (lf 125905692565637) (lf 125905692565637)) (node (lf 16980091053) (lf 7822230229749414133804) (lf 16980091053) (lf 16980091053)) (node (lf 8389369885) (lf 1044931880975925296) (lf 8389369885) (lf 8389369885))) (node (node (lf 684626317392527492) (lf 3211591) (lf 1153052356557783062) (lf 684626317392527492)) (node (lf 130303739125925) (lf 6715299469142098378768) (lf 130303739125925) (lf 130303739125925)) (node (lf 963880284776317062) (lf 9298077846437966217268) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 7986798663) (lf 1130537662458789992) (lf 7986798663) (lf 7986798663))) (node (node (lf 44531361882121) (lf 3375485) (lf 8560181054193896308774) (lf 44531361882121)) (node (lf 106114751766673) (lf 7822194189957278826520) (lf 106114751766673) (lf 106114751766673)) (node (lf 130306155323533) (lf 698139315498287116) (lf 130306155323533) (lf 130306155323533)) (node (lf 7315726417) (lf 6494001586253917896712) (lf 7315726417) (lf 7315726417))) (node (node (lf 963870386017198226) (lf 1144003925751349272) (lf 1153030369411907652) (lf 963870386017198226)) (node (lf 9076653869361651925142) (lf 1144008871808172060) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 134704470204565) (lf 140747891441684) (lf 134704470204565) (lf 134704470204565)) (node (lf 2007225) (lf 1153035863212032012) (lf 2007225) (lf 2007225)))) (node (node (node (lf 1409392645) (lf 3522845) (lf 8707754996888236507156) (lf 1409392645)) (node (lf 1035927981531652258) (lf 1144014369366499382) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 17114325175) (lf 8265060173910305767468) (lf 17114325175) (lf 17114325175)) (node (lf 17248821469) (lf 1130517868027969592) (lf 17248821469) (lf 17248821469))) (node (node (lf 24740957921293) (lf 3490127) (lf 9002803831672416895012) (lf 24740957921293)) (node (lf 26941189316623) (lf 954842291477118992) (lf 26941189316623) (lf 26941189316623)) (node (lf 12101424440460528091144) (lf 8265105220901695832128) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 128108541542600) (lf 140754334679156) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 792713258540826760) (lf 79169333723152) (lf 9002839867066505691184) (lf 792713258540826760)) (node (lf 64325255864371) (lf 7379508360984463310872) (lf 64325255864371) (lf 64325255864371)) (node (lf 7449665551) (lf 1071941932861472780) (lf 7449665551) (lf 7449665551)) (node (lf 2007157) (lf 7231952413996934955016) (lf 2007157) (lf 2007157))) (node (node (lf 84122774184073) (lf 109955995164700) (lf 8781587036667273412678) (lf 84122774184073)) (node (lf 12416639157) (lf 963869282075574300) (lf 12416639157) (lf 12416639157)) (node (lf 15101255893) (lf 140747555692566) (lf 15101255893) (lf 15101255893)) (node (lf 14020088513050138345532) (lf 9076536752677232869390) (lf 14020088513050138345532) (lf 14020088513050138345532)))) (node (node (node (lf 1543577607) (lf 3359023) (lf 7305649325995941199894) (lf 1543577607)) (node (lf 7046832165) (lf 918844280247222307) (lf 7046832165) (lf 7046832165)) (node (lf 1153027620231119024) (lf 8264961095818015064110) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 1892547) (lf 1062957274601717828) (lf 1892547) (lf 1892547))) (node (node (lf 918813498284261508) (lf 3490139) (lf 1153030367264423972) (lf 918813498284261508)) (node (lf 105015240155279) (lf 9371729694952907980816) (lf 105015240155279) (lf 105015240155279)) (node (lf 15638012101) (lf 698136016694919176) (lf 15638012101) (lf 15638012101)) (node (lf 130307900154029) (lf 5534689829625983565832) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 29139004497941) (lf 1008895936393117712) (lf 8781695110963702595632) (lf 29139004497941)) (node (lf 134702591025317) (lf 8265006119719660945432) (lf 134702591025317) (lf 134702591025317)) (node (lf 5436448785) (lf 882790748645785614) (lf 5436448785) (lf 5436448785)) (node (lf 2023543) (lf 1153030365385375752) (lf 2023543) (lf 2023543))) (node (node (lf 516119) (lf 139646432993308) (lf 1153051260938453072) (lf 516119)) (node (lf 11585104751533025017898) (lf 1008911876090232860) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 1843353) (lf 1071946879522947108) (lf 1843353) (lf 1843353)) (node (lf 9445881521099734106302) (lf 8560226076996030562318) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 13355901063) (lf 3473723) (lf 7674728322658879438870) (lf 13355901063)) (node (lf 11611234443) (lf 1008922877850550356) (lf 11611234443) (lf 11611234443)) (node (lf 125907840344261) (lf 9371954891426951331886) (lf 125907840344261) (lf 125907840344261)) (node (lf 16443580645) (lf 140754334302278) (lf 16443580645) (lf 16443580645))) (node (node (lf 95667176464522) (lf 3482023) (lf 7305703377987562766374) (lf 95667176464522)) (node (lf 3288719377) (lf 810731499300290584) (lf 3288719377) (lf 3288719377)) (node (lf 44535388872717) (lf 1130512367248523272) (lf 44535388872717) (lf 44535388872717)) (node (lf 8523735147) (lf 7305586267904576503816) (lf 8523735147) (lf 8523735147))) (node (node (lf 7822230218758660702340) (lf 864780748853870616) (lf 1153030368606601272) (lf 7822230218758660702340)) (node (lf 93696104730989123407855638) (lf 8265105198911463276568) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1744981) (lf 738675560972320788) (lf 1744981) (lf 1744981)) (node (lf 9372058511608756486326) (lf 7674485122781442850828) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 6509797393) (lf 1144008874291871788) (lf 6509797393) (lf 6509797393)) (node (lf 9224227824150015983770) (lf 1144030862041055260) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1728715) (lf 1062940781927301158) (lf 1728715) (lf 1728715)) (node (lf 3187075) (lf 9002686729286012026900) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1335431) (lf 3244301) (lf 7674674278363839266836) (lf 1335431)) (node (lf 1026919682161262724) (lf 1008913530995081268) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 532543) (lf 9371756731943835041836) (lf 532543) (lf 532543)) (node (lf 14832804045) (lf 1071953478740197424) (lf 14832804045) (lf 14832804045))) (node (node (lf 900803498022609030) (lf 3375433) (lf 7674593222366639472676) (lf 900803498022609030)) (node (lf 130304007577741) (lf 7822104113566684741648) (lf 130304007577741) (lf 130304007577741)) (node (lf 1646665) (lf 9298167918430513791028) (lf 1646665) (lf 1646665)) (node (lf 15638257863) (lf 140754334580840) (lf 15638257863) (lf 15638257863))) (node (node (lf 3288473609) (lf 3473789) (lf 1153035864956862502) (lf 3288473609)) (node (lf 105564995944592) (lf 9371720692151699734552) (lf 105564995944592) (lf 105564995944592)) (node (lf 8117504253868195217548) (lf 1130494775330652172) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1657385143260479536) (lf 8781397851398063046664) (lf 1657385143260479536) (lf 1657385143260479536))) (node (node (lf 1253401) (lf 107213926793244) (lf 9076734940747651481668) (lf 1253401)) (node (lf 1515577) (lf 900815587817930780) (lf 1515577) (lf 1515577)) (node (lf 65426780905495) (lf 792718756635082774) (lf 65426780905495) (lf 65426780905495)) (node (lf 1908921) (lf 1153051256375050252) (lf 1908921) (lf 1908921)))) (node (node (node (lf 9463472261) (lf 3473695) (lf 8781587009179482718228) (lf 9463472261)) (node (lf 3288653861) (lf 918839888039215168) (lf 3288653861) (lf 3288653861)) (node (lf 11806208975238779568176) (lf 8265096202707324796972) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 827427) (lf 1130533261190987832) (lf 827427) (lf 827427))) (node (node (lf 80999653353768227677749252) (lf 3424597) (lf 7674674287159932289060) (lf 80999653353768227677749252)) (node (lf 61026049777679) (lf 1143993478645252112) (lf 61026049777679) (lf 61026049777679)) (node (lf 13490512069) (lf 9298167929425630068808) (lf 13490512069) (lf 13490512069)) (node (lf 15906726059) (lf 6493884492663606050824) (lf 15906726059) (lf 15906726059))) (node (node (lf 936845489248256136) (lf 878296495001272336) (lf 8560172052492199690288) (lf 936845489248256136)) (node (lf 64325255864357) (lf 9297969744653746339864) (lf 64325255864357) (lf 64325255864357)) (node (lf 1504262754050555918) (lf 140754333827084) (lf 1504262754050555918) (lf 1504262754050555918)) (node (lf 13724936101522781798452) (lf 8707691939896383438856) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 10268893321) (lf 116553870237724) (lf 1153049061244076102) (lf 10268893321)) (node (lf 106115288703129) (lf 864791188308672540) (lf 106115288703129) (lf 106115288703129)) (node (lf 15101255833) (lf 792723704772952100) (lf 15101255833) (lf 15101255833)) (node (lf 9445872513900345131228) (lf 1153012773601722382) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 4764852231) (lf 3522863) (lf 6789194535126662774806) (lf 4764852231)) (node (lf 3825606665) (lf 1135017065582231619) (lf 3825606665) (lf 3825606665)) (node (lf 614467) (lf 7822284274044454305838) (lf 614467) (lf 614467)) (node (lf 1925283) (lf 1098986071620747332) (lf 1925283) (lf 1925283))) (node (node (lf 918828891648401540) (lf 3408225) (lf 9002947946860493013028) (lf 918828891648401540)) (node (lf 7010555477762724118670) (lf 8264961079325340647440) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 14027399305) (lf 1130485978969063432) (lf 14027399305) (lf 14027399305)) (node (lf 139104127393965) (lf 7231790284410349322248) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 46732801187861) (lf 1135014318145765392) (lf 9076861030542101807152) (lf 46732801187861)) (node (lf 9002857885867424759972) (lf 7896107267041817853976) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 114912724066449) (lf 936833944174329870) (lf 114912724066449) (lf 114912724066449)) (node (lf 13798732086116386258998) (lf 9076734907762302648328) (lf 13798732086116386258998) (lf 13798732086116386258998))) (node (node (lf 532509) (lf 810742501865848876) (lf 1153051262549065832) (lf 532509)) (node (lf 1548443) (lf 954873077803057180) (lf 1548443) (lf 1548443)) (node (lf 680011) (lf 792724804284579878) (lf 680011) (lf 680011)) (node (lf 17249067261) (lf 8707908115977032499214) (lf 17249067261) (lf 17249067261)))) (node (node (node (lf 4899020805) (lf 3375425) (lf 7674737329858134196246) (lf 4899020805)) (node (lf 8633859947400709554314) (lf 1135030262339436640) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 125907840311429) (lf 8264961099116549947444) (lf 125907840311429) (lf 125907840311429)) (node (lf 15906676933) (lf 1130533262801600592) (lf 15906676933) (lf 15906676933))) (node (node (lf 9346855575561) (lf 3228021) (lf 8781442903887011250214) (lf 9346855575561)) (node (lf 4362477613) (lf 918817891967795224) (lf 4362477613) (lf 4362477613)) (node (lf 100344827885064449117683724) (lf 1130531058946473992) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 139654017663206) (lf 8781325793804024987656) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 1677910035) (lf 900827138058944536) (lf 1153035866164822072) (lf 1677910035)) (node (lf 101717107957927) (lf 9371954879332323426328) (lf 101717107957927) (lf 101717107957927)) (node (lf 64327135043605) (lf 828747553519894548) (lf 64327135043605) (lf 64327135043605)) (node (lf 16577896633) (lf 8559955859918876213260) (lf 16577896633) (lf 16577896633))) (node (node (lf 303139) (lf 900815593925050414) (lf 303139) (lf 303139)) (node (lf 8389140541) (lf 1135030259721961500) (lf 8389140541) (lf 8389140541)) (node (lf 1663131) (lf 1098969578946330662) (lf 1663131) (lf 1663131)) (node (lf 3260675) (lf 6789140490831622602772) (lf 3260675) (lf 3260675)))))) (node (node (node (node (node (lf 90119) (lf 3416479) (lf 1153011674492731412) (lf 90119)) (node (lf 1400995) (lf 1008913530592428078) (lf 1400995) (lf 1400995)) (node (lf 8389107757) (lf 7895990184446622285868) (lf 8389107757) (lf 8389107757)) (node (lf 8389402717) (lf 1130504673351368752) (lf 8389402717) (lf 8389402717))) (node (node (lf 84122371432583) (lf 3178821) (lf 8707800033984021921814) (lf 84122371432583)) (node (lf 59926403915789) (lf 1144037463741677664) (lf 59926403915789) (lf 59926403915789)) (node (lf 8412670172895966150788) (lf 8265006135112823734324) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1892455) (lf 1130538760359821392) (lf 1892455) (lf 1892455))) (node (node (lf 26939175854089) (lf 3252619) (lf 8707691956389057855526) (lf 26939175854089)) (node (lf 4362477585) (lf 1143997876691763224) (lf 4362477585) (lf 4362477585)) (node (lf 114912724082829) (lf 1098963530357309448) (lf 114912724082829) (lf 114912724082829)) (node (lf 1144045712696983726) (lf 6789140484234552836104) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 84023517546404981246148614) (lf 963859940656201752) (lf 8781713129760258621496) (lf 84023517546404981246148614)) (node (lf 101717107859607) (lf 864785690750451740) (lf 101717107859607) (lf 101717107859607)) (node (lf 12544308438262509764628) (lf 1044920335634071572) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 16577798329) (lf 8560027917512914272268) (lf 16577798329) (lf 16577798329)))) (node (node (node (lf 1335443) (lf 3277079) (lf 1153022669609173012) (lf 1335443)) (node (lf 6912598055) (lf 864791188510081078) (lf 6912598055) (lf 6912598055)) (node (lf 516143) (lf 7527136367765052981292) (lf 516143) (lf 516143)) (node (lf 17114587351) (lf 140749300785200) (lf 17114587351) (lf 17114587351))) (node (node (lf 11476770955) (lf 3457357) (lf 6789194542823244169252) (lf 11476770955)) (node (lf 8707709976289488486564) (lf 774698303697944592) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 44535120453641) (lf 7896125297933001785398) (lf 44535120453641) (lf 44535120453641)) (node (lf 16577781959) (lf 1108015261108060268) (lf 16577781959) (lf 16577781959))) (node (node (lf 97316511015049) (lf 3408255) (lf 9076861025044543668262) (lf 97316511015049)) (node (lf 16308936883) (lf 7822203197156533583896) (lf 16308936883) (lf 16308936883)) (node (lf 5436432455) (lf 891797947766325260) (lf 5436432455) (lf 5436432455)) (node (lf 7986913395) (lf 7305703361494888349704) (lf 7986913395) (lf 7986913395))) (node (node (lf 3825410071) (lf 100060054863900) (lf 1153049061109858372) (lf 3825410071)) (node (lf 3825655833) (lf 1135002771930857500) (lf 3825655833) (lf 3825655833)) (node (lf 16577650899) (lf 891797948437413910) (lf 16577650899) (lf 16577650899)) (node (lf 2089211) (lf 6789140487533087719438) (lf 2089211) (lf 2089211)))) (node (node (node (lf 11074117765) (lf 3326247) (lf 9076861015148939018260) (lf 11074117765)) (node (lf 3288653833) (lf 1008911880586788928) (lf 3288653833) (lf 3288653833)) (node (lf 141300197728441) (lf 9372080991117006307372) (lf 141300197728441) (lf 141300197728441)) (node (lf 1892581) (lf 891820488761327684) (lf 1892581) (lf 1892581))) (node (node (lf 112709673787531) (lf 3424599) (lf 7305793448880598712356) (lf 112709673787531)) (node (lf 91277957943850287122137102) (lf 8264916043329066860560) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 114912455614601) (lf 9371954907919625748556) (lf 114912455614601) (lf 114912455614601)) (node (lf 1941613) (lf 6124958618387998687240) (lf 1941613) (lf 1941613))) (node (node (lf 10134659219) (lf 864780748316999696) (lf 8560181059691454447664) (lf 10134659219)) (node (lf 93091568025198314593337364) (lf 8264961083723387158552) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 6510223433) (lf 738668412469018638) (lf 6510223433) (lf 6510223433)) (node (lf 16980549861) (lf 8707745983091911983112) (lf 16980549861) (lf 16980549861))) (node (node (lf 12416393353) (lf 123156241842204) (lf 8707908152260916215888) (lf 12416393353)) (node (lf 516157) (lf 1008906378532012060) (lf 516157) (lf 516157)) (node (lf 1843413) (lf 891802896575283236) (lf 1843413) (lf 1843413)) (node (lf 2089087) (lf 8707691943194918322190) (lf 2089087) (lf 2089087)))) (node (node (node (lf 10134560903) (lf 3359031) (lf 7231952421693516349462) (lf 10134560903)) (node (lf 1400875) (lf 1008918479804039244) (lf 1400875) (lf 1400875)) (node (lf 1728707) (lf 8265060175009817395246) (lf 1728707) (lf 1728707)) (node (lf 7315726437) (lf 1130531063107223622) (lf 7315726437) (lf 7315726437))) (node (node (lf 122891) (lf 3195235) (lf 9003056033251550101540) (lf 122891)) (node (lf 8781505959233624260750) (lf 9298077826646756917264) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 630859) (lf 792718755695558664) (lf 630859) (lf 630859)) (node (lf 9298226494919463764140) (lf 8781316786604770230280) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 83418980840616371656237060) (lf 107212584484888) (lf 7674728341350577111096) (lf 83418980840616371656237060)) (node (lf 1499191) (lf 7896125281440327368728) (lf 1499191) (lf 1499191)) (node (lf 123159329734800) (lf 1130533258372415502) (lf 123159329734800) (lf 123159329734800)) (node (lf 16577880247) (lf 1153049057083326472) (lf 16577880247) (lf 16577880247))) (node (node (lf 532497) (lf 918828892922937388) (lf 1153055660864077932) (lf 532497)) (node (lf 2056383) (lf 963882476215304220) (lf 2056383) (lf 2056383)) (node (lf 1810635) (lf 1130511269750145062) (lf 1810635) (lf 1810635)) (node (lf 141304358772929) (lf 1153052356020912142) (lf 141304358772929) (lf 141304358772929))))) (node (node (node (node (lf 1106053) (lf 3547567) (lf 8560081965106489327636) (lf 1106053)) (node (lf 88255274414894044026257412) (lf 864790095440904244) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 16980123837) (lf 6715425585324827770924) (lf 16980123837) (lf 16980123837)) (node (lf 6241820701) (lf 1130512369932877872) (lf 6241820701) (lf 6241820701))) (node (node (lf 110510650499205) (lf 3293509) (lf 1153049058022850582) (lf 110510650499205)) (node (lf 90673421238059478307651596) (lf 6346364587667236257808) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 98531217821732469624815622) (lf 8265042163909842763828) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7986864231) (lf 1071984265065775208) (lf 7986864231) (lf 7986864231))) (node (node (lf 44533509398543) (lf 3449251) (lf 8560172046994641551398) (lf 44533509398543)) (node (lf 106114751783085) (lf 7084324427007554584600) (lf 106114751783085) (lf 106114751783085)) (node (lf 121510062301381) (lf 140747891343368) (lf 121510062301381) (lf 121510062301381)) (node (lf 7449944145) (lf 8781388844198808289288) (lf 7449944145) (lf 7449944145))) (node (node (lf 118209782161559) (lf 1134990677302861848) (lf 7674737355146901635140) (lf 118209782161559)) (node (lf 135801968320663) (lf 963864884028997660) (lf 135801968320663) (lf 135801968320663)) (node (lf 16443416773) (lf 1071941933398343700) (lf 16443416773) (lf 16443416773)) (node (lf 17248985273) (lf 8781478918390379118604) (lf 17248985273) (lf 17248985273)))) (node (node (node (lf 872488965) (lf 3440925) (lf 8781532965983954173972) (lf 872488965)) (node (lf 127005875364007) (lf 1008913531129298998) (lf 127005875364007) (lf 127005875364007)) (node (lf 12953575599) (lf 8265042159511796252716) (lf 12953575599) (lf 12953575599)) (node (lf 15101321425) (lf 891813891691561016) (lf 15101321425) (lf 15101321425))) (node (node (lf 7453250302387237781643) (lf 3408207) (lf 8560081973902582349860) (lf 7453250302387237781643)) (node (lf 8707709976289488437388) (lf 864770297587531792) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 57729259970569) (lf 8265042170506912530496) (lf 57729259970569) (lf 57729259970569)) (node (lf 1908841) (lf 140753461534830) (lf 1908841) (lf 1908841))) (node (node (lf 114908697043081) (lf 3539327) (lf 7674674293757002055728) (lf 114908697043081)) (node (lf 1482805) (lf 9371729699350954491928) (lf 1482805) (lf 1482805)) (node (lf 7449747471) (lf 1044920335097200652) (lf 7449747471) (lf 7449747471)) (node (lf 16443662547) (lf 8781442887394336833544) (lf 16443662547) (lf 16443662547))) (node (node (lf 31337759285257) (lf 105557613084700) (lf 1153052359644790852) (lf 31337759285257)) (node (lf 4362543129) (lf 900818886352863260) (lf 4362543129) (lf 4362543129)) (node (lf 16577650887) (lf 1062934734277804054) (lf 16577650887) (lf 16577650887)) (node (lf 14020088513050675347548) (lf 8560027918612425900046) (lf 14020088513050675347548) (lf 14020088513050675347548)))) (node (node (node (lf 13221798021) (lf 3440941) (lf 6493992586751244533782) (lf 13221798021)) (node (lf 7046750217) (lf 1135012667535679552) (lf 7046750217) (lf 7046750217)) (node (lf 9445602264933595545776) (lf 7084369475098456277038) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1876131) (lf 1130517868833275972) (lf 1876131) (lf 1876131))) (node (node (lf 112711552868493) (lf 3391835) (lf 7674737337554715590692) (lf 112711552868493)) (node (lf 105015240155303) (lf 7379481334988652527632) (lf 105015240155303) (lf 105015240155303)) (node (lf 14027399365) (lf 9371954912317672259668) (lf 14027399365) (lf 14027399365)) (node (lf 68726792233005) (lf 8707502788712033533960) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 1220629) (lf 900827137522073616) (lf 8707800048277673082928) (lf 1220629)) (node (lf 134702322573477) (lf 7527136356769936703512) (lf 134702322573477) (lf 134702322573477)) (node (lf 663569) (lf 1130500273023090702) (lf 663569) (lf 663569)) (node (lf 16443416757) (lf 7674737322161552801800) (lf 16443416757) (lf 16443416757))) (node (node (lf 1946329101) (lf 138546787147804) (lf 8781713142954398154832) (lf 1946329101)) (node (lf 516139) (lf 918839882200645660) (lf 516139) (lf 516139)) (node (lf 1745049) (lf 1062939682415673380) (lf 1745049) (lf 1745049)) (node (lf 141304358953199) (lf 7674737325460087685134) (lf 141304358953199) (lf 141304358953199)))) (node (node (node (lf 11208351879) (lf 3359035) (lf 9076626829067826954262) (lf 11208351879)) (node (lf 3154468875) (lf 963886879429279828) (lf 3154468875) (lf 3154468875)) (node (lf 97926681079912863791333380) (lf 8265105211006091182126) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7852564549) (lf 1130534361642156102) (lf 7852564549) (lf 7852564549))) (node (node (lf 783705509597364358) (lf 3375473) (lf 1153051257985663012) (lf 783705509597364358)) (node (lf 26941189365777) (lf 9371954874934276915216) (lf 26941189365777) (lf 26941189365777)) (node (lf 1053954476615417994) (lf 882790748243132424) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 1040495) (lf 6051207670890045292552) (lf 1040495) (lf 1040495))) (node (node (lf 810731505810817156) (lf 810731500307120152) (lf 7674737348549831868472) (lf 810731505810817156)) (node (lf 65424633159703) (lf 7896161310237346398232) (lf 65424633159703) (lf 65424633159703)) (node (lf 14295916691) (lf 140747891392526) (lf 14295916691) (lf 14295916691)) (node (lf 16577781943) (lf 1153052355618258952) (lf 16577781943) (lf 16577781943))) (node (node (lf 4362313753) (lf 1008913530458210348) (lf 4362313753) (lf 4362313753)) (node (lf 1400987) (lf 963886874261880860) (lf 1400987) (lf 1400987)) (node (lf 1827019) (lf 1130517866820010022) (lf 1827019) (lf 1827019)) (node (lf 17248821441) (lf 7305586274501646270484) (lf 17248821441) (lf 17248821441))))) (node (node (node (node (lf 1597573) (lf 3326217) (lf 1153018271562596372) (lf 1597573)) (node (lf 810742502000967812) (lf 963869287243235380) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 1564735) (lf 7896017206044386557996) (lf 1564735) (lf 1564735)) (node (lf 15101305045) (lf 1130531061630828592) (lf 15101305045) (lf 15101305045))) (node (node (lf 7379382255801213173892) (lf 3260743) (lf 6494001601647080685604) (lf 7379382255801213173892)) (node (lf 103915728511141) (lf 7084234350616960499728) (lf 103915728511141) (lf 103915728511141)) (node (lf 1035937878814244998) (lf 7896161325630509187124) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 7986798631) (lf 1108013062084804712) (lf 7986798631) (lf 7986798631))) (node (node (lf 3288473613) (lf 3391869) (lf 8707755006783841157158) (lf 3288473613)) (node (lf 105564995961004) (lf 7895981166252251250712) (lf 105564995961004) (lf 105564995961004)) (node (lf 121509793800333) (lf 1130484879725854732) (lf 121509793800333) (lf 121509793800333)) (node (lf 7315726385) (lf 6789149491433807593480) (lf 7315726385) (lf 7315726385))) (node (node (lf 7896026202252887867526) (lf 1143997876692082712) (lf 8560226106682844512324) (lf 7896026202252887867526)) (node (lf 9076626847213796245654) (lf 810743593928343580) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 9003002017000365523092) (lf 140754333892628) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2105577) (lf 8707908114877520871436) (lf 2105577) (lf 2105577)))) (node (node (node (lf 4630618117) (lf 3359007) (lf 8781541973183208931348) (lf 4630618117)) (node (lf 1035923583015338118) (lf 900825489529700416) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 17114325167) (lf 9298077842039919706156) (lf 17114325167) (lf 17114325167)) (node (lf 17248821457) (lf 1044936279022436408) (lf 17248821457) (lf 17248821457))) (node (node (lf 42333143965709) (lf 3539279) (lf 9076590807967389319204) (lf 42333143965709)) (node (lf 61026184060967) (lf 963849490866077712) (lf 61026184060967) (lf 61026184060967)) (node (lf 99135754491495030974873608) (lf 9298167925027583557696) (lf 99135754491495030974873608) (lf 99135754491495030974873608)) (node (lf 7449976939) (lf 140754334695542) (lf 7449976939) (lf 7449976939))) (node (node (lf 936828446616682632) (lf 107212047613968) (lf 1153022671488221232) (lf 936828446616682632)) (node (lf 64324987412517) (lf 7527082313574408159256) (lf 64324987412517) (lf 64324987412517)) (node (lf 1504262754050588742) (lf 1130534357749841932) (lf 1504262754050588742) (lf 1504262754050588742)) (node (lf 68727329415221) (lf 7305739390291907379208) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 101715094462613) (lf 109964249595932) (lf 1153035867104346182) (lf 101715094462613)) (node (lf 106115288719513) (lf 1008905279020367900) (lf 106115288719513) (lf 106115288719513)) (node (lf 1761493) (lf 140754333909014) (lf 1761493) (lf 1761493)) (node (lf 114852565098911132447113276) (lf 1153011674090078222) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 2617319431) (lf 3408175) (lf 7674584207470803320854) (lf 2617319431)) (node (lf 3825508361) (lf 918844288233209928) (lf 3825508361) (lf 3825508361)) (node (lf 1153027620096901296) (lf 9297978763947629002798) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 1892515) (lf 1130533261996294212) (lf 1892515) (lf 1892515))) (node (node (lf 7527046280383705464964) (lf 3539291) (lf 8560226089090658467876) (lf 7527046280383705464964)) (node (lf 131403519221903) (lf 6715425569931664982032) (lf 131403519221903) (lf 131403519221903)) (node (lf 13490495625) (lf 1130481580922486792) (lf 13490495625) (lf 13490495625)) (node (lf 139104127590605) (lf 6051198663690790535176) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 46731190542357) (lf 1008885487811190800) (lf 9003056039848619868208) (lf 46731190542357)) (node (lf 103915996881045) (lf 9298023787849274884120) (lf 103915996881045) (lf 103915996881045)) (node (lf 6510223433) (lf 1130511268139532302) (lf 6510223433) (lf 6510223433)) (node (lf 69826975260759) (lf 8560226073697495678984) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 157234323701774) (lf 139651063988252) (lf 1153052360450097232) (lf 157234323701774)) (node (lf 1564861) (lf 1135012667535654940) (lf 1564861) (lf 1564861)) (node (lf 1646745) (lf 1130534359360454692) (lf 1646745) (lf 1646745)) (node (lf 9445881521099733975230) (lf 8707800029585975410702) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 13356032135) (lf 3506491) (lf 8560172038198548529174) (lf 13356032135)) (node (lf 15772000427) (lf 1144030864524427348) (lf 15772000427) (lf 15772000427)) (node (lf 112713432342661) (lf 9372080992216517935150) (lf 112713432342661) (lf 112713432342661)) (node (lf 15638241477) (lf 1044949473161969744) (lf 15638241477) (lf 15638241477))) (node (node (lf 95667176464518) (lf 3506545) (lf 7674638259462424887334) (lf 95667176464518)) (node (lf 401455) (lf 819738698689249304) (lf 401455) (lf 401455)) (node (lf 59928820162573) (lf 936833943771676680) (lf 59928820162573) (lf 59928820162573)) (node (lf 8523735087) (lf 7674521149379438624776) (lf 8523735087) (lf 8523735087))) (node (node (lf 954862087049461892) (lf 864774695835664408) (lf 8560226100085774745656) (lf 954862087049461892)) (node (lf 93696104703966975552176150) (lf 9298122867041077215256) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 64327135158341) (lf 747682760227078164) (lf 64327135158341) (lf 64327135158341)) (node (lf 17249001717) (lf 8707502790911056789516) (lf 17249001717) (lf 17249001717))) (node (node (lf 6510092317) (lf 810743601377476654) (lf 6510092317) (lf 6510092317)) (node (lf 1548349) (lf 1008923970718318620) (lf 1548349) (lf 1548349)) (node (lf 2056403) (lf 1130533259983028262) (lf 2056403) (lf 2056403)) (node (lf 3195139) (lf 1153003977911222292) (lf 3195139) (lf 3195139))))) (node (node (node (node (lf 1597575) (lf 3260685) (lf 8560117993903508357140) (lf 1597575)) (node (lf 8412526040113556504708) (lf 1135006073083625524) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 8523358271) (lf 7822239236948668891180) (lf 8523358271) (lf 8523358271)) (node (lf 16980353237) (lf 1130534360165761072) (lf 16980353237) (lf 16980353237))) (node (node (lf 900803498022609028) (lf 3408201) (lf 8560036937906308562980) (lf 900803498022609028)) (node (lf 103915460010125) (lf 7895891089861657165840) (lf 103915460010125) (lf 103915460010125)) (node (lf 44535120453701) (lf 9371954894725486215220) (lf 44535120453701) (lf 44535120453701)) (node (lf 15638257831) (lf 1071986464089030764) (lf 15638257831) (lf 15638257831))) (node (node (lf 5435957257) (lf 3506557) (lf 8707908129171172032550) (lf 5435957257)) (node (lf 1466419) (lf 6641611576436974796824) (lf 1466419) (lf 1466419)) (node (lf 8707800064226900869260) (lf 792718755963994124) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 13577299093589848621104) (lf 9002758780282980319240) (lf 13577299093589848621104) (lf 13577299093589848621104))) (node (node (lf 1677910037) (lf 95668450738204) (lf 1153035866970128452) (lf 1677910037)) (node (lf 35737953558581) (lf 918829986595848220) (lf 35737953558581) (lf 35737953558581)) (node (lf 1540295949585891398) (lf 1130500273559961622) (lf 1540295949585891398) (lf 1540295949585891398)) (node (lf 1153056760913526968) (lf 6051198666989325418510) (lf 1153056760913526968) (lf 1153056760913526968)))) (node (node (node (lf 10000343173) (lf 3490079) (lf 8707908119275567382548) (lf 10000343173)) (node (lf 3825524773) (lf 918841539252813888) (lf 3825524773) (lf 3825524773)) (node (lf 106115691389105) (lf 9371900847131911159852) (lf 106115691389105) (lf 106115691389105)) (node (lf 942183) (lf 1071957876786708536) (lf 942183) (lf 942183))) (node (node (lf 81000833945388945089052676) (lf 3473749) (lf 8560118002699601379364) (lf 81000833945388945089052676)) (node (lf 91276186993368266130636814) (lf 6420241635954756255760) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 128106595147973) (lf 9371954905720602493000) (lf 128106595147973) (lf 128106595147973)) (node (lf 16040943819) (lf 7674476113383164837896) (lf 16040943819) (lf 16040943819))) (node (node (lf 936845489248239752) (lf 783715955024183312) (lf 8707746005082144538672) (lf 936845489248239752)) (node (lf 64325255864341) (lf 9371756720948718764056) (lf 64325255864341) (lf 64325255864341)) (node (lf 1712209) (lf 698139315632504846) (lf 1712209) (lf 1712209)) (node (lf 13724904574675183108148) (lf 8781478916191355863048) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 12416393367) (lf 116561319460892) (lf 8781713137456840015942) (lf 12416393367)) (node (lf 12953526453) (lf 900819985864507420) (lf 12953526453) (lf 12953526453)) (node (lf 1761481) (lf 1130500274499485732) (lf 1761481) (lf 1761481)) (node (lf 9445872513900345131196) (lf 7674638246268285353998) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 2617434119) (lf 3375413) (lf 7305703369191469744150) (lf 2617434119)) (node (lf 7046897713) (lf 1135017070347386952) (lf 7046897713) (lf 7046897713)) (node (lf 680003) (lf 8265006131814288850990) (lf 680003) (lf 680003)) (node (lf 1990851) (lf 140750642962500) (lf 1990851) (lf 1990851))) (node (node (lf 1171471) (lf 3473761) (lf 9076734923155465437220) (lf 1171471)) (node (lf 8781505959783715651750) (lf 8265006115321614434320) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 128107132035209) (lf 738675560167014408) (lf 128107132035209) (lf 128107132035209)) (node (lf 1135037413930598604) (lf 7305577260705321746440) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 83417800140907063963435012) (lf 1144003925214478352) (lf 1153051258790969392) (lf 83417800140907063963435012)) (node (lf 9002857885867424759956) (lf 8265042148516679974936) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 123709085556881) (lf 1130517865209397262) (lf 123709085556881) (lf 123709085556881)) (node (lf 13798700558169410289718) (lf 1153035862943596552) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 794653) (lf 819749701120606252) (lf 1153052362060709992) (lf 794653)) (node (lf 2056381) (lf 1008916274136809500) (lf 2056381) (lf 2056381)) (node (lf 1007691) (lf 1130500274633703462) (lf 1007691) (lf 1007691)) (node (lf 141304359002337) (lf 1153049057485979662) (lf 141304359002337) (lf 141304359002337)))) (node (node (node (lf 40133852274697) (lf 3408193) (lf 8560181045397803286550) (lf 40133852274697)) (node (lf 1417261) (lf 1135030259721961539) (lf 1417261) (lf 1417261)) (node (lf 8412670172896167502018) (lf 9297978767246163886132) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15906676901) (lf 1071971070926241872) (lf 15906676901) (lf 15906676901))) (node (node (lf 1140973581) (lf 3277173) (lf 9002803832771928522790) (lf 1140973581)) (node (lf 3288702993) (lf 954846689523630104) (lf 3288702993) (lf 3288702993)) (node (lf 100344827939109294114947084) (lf 1062934733338279944) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1144045712696983726) (lf 9076473698983914684424) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 3691192343) (lf 918841536568459288) (lf 8707908139066776682552) (lf 3691192343)) (node (lf 135802102669491) (lf 9372080980121890029592) (lf 135802102669491) (lf 135802102669491)) (node (lf 12544308438262509879364) (lf 882790749048438804) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 17249001705) (lf 6493992581253686394892) (lf 17249001705) (lf 17249001705))) (node (node (lf 319523) (lf 918829992434565166) (lf 319523) (lf 319523)) (node (lf 4094074925) (lf 1144037459110920220) (lf 4094074925) (lf 4094074925)) (node (lf 9224371956932425629850) (lf 1130538757541249062) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3293443) (lf 7305649324896429572116) (lf 3293443) (lf 3293443)))))) (node (node (node (node (node (lf 548875) (lf 3449251) (lf 6494001592850987663380) (lf 548875)) (node (lf 1466531) (lf 1135002774548742190) (lf 1466531) (lf 1466531)) (node (lf 8389107741) (lf 8264925065921484406828) (lf 8389107741) (lf 8389107741)) (node (lf 6510321693) (lf 882802294390292528) (lf 6510321693) (lf 6510321693))) (node (node (lf 110510650499207) (lf 3195205) (lf 8781587010278994346006) (lf 110510650499207)) (node (lf 90671650296583557193433100) (lf 1144052854756982908) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 1630279) (lf 9298023803242437673012) (lf 1630279) (lf 1630279)) (node (lf 7449944167) (lf 140754334384208) (lf 7449944167) (lf 7449944167))) (node (node (lf 44531361898505) (lf 3277175) (lf 8781478932684030279718) (lf 44531361898505)) (node (lf 532529) (lf 6420241640352802766872) (lf 532529) (lf 532529)) (node (lf 130305886871749) (lf 1130537656016338952) (lf 130305886871749) (lf 130305886871749)) (node (lf 7449976937) (lf 7674584199774221926408) (lf 7449976937) (lf 7449976937))) (node (node (lf 100615582834835) (lf 1008895936929988632) (lf 9076861034940148318264) (lf 100615582834835)) (node (lf 135802102669479) (lf 900814488306286620) (lf 135802102669479) (lf 135802102669479)) (node (lf 14295916741) (lf 1130531059751780372) (lf 14295916741) (lf 14295916741)) (node (lf 2023609) (lf 6789149493632830849036) (lf 2023609) (lf 2023609)))) (node (node (node (lf 1597587) (lf 3326231) (lf 7305793440084505690132) (lf 1597587)) (node (lf 3691307015) (lf 954863187500105782) (lf 3691307015) (lf 3691307015)) (node (lf 8523341871) (lf 7822284272944942678060) (lf 8523341871) (lf 8523341871)) (node (lf 139653010940118) (lf 140754334122032) (lf 139653010940118) (lf 139653010940118))) (node (node (lf 13624254603) (lf 3490125) (lf 7231916400593078714404) (lf 13624254603)) (node (lf 8707655931444491223180) (lf 783705503086903312) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 57729259986953) (lf 8265060179407863906358) (lf 57729259986953) (lf 57729259986953)) (node (lf 16577781927) (lf 1130538762238869612) (lf 16577781927) (lf 16577781927))) (node (node (lf 114908697059465) (lf 3441023) (lf 1153051258119880742) (lf 114908697059465)) (node (lf 12282388627) (lf 7895990173451506008088) (lf 12282388627) (lf 12282388627)) (node (lf 5436432399) (lf 1130512367516958732) (lf 5436432399) (lf 5436432399)) (node (lf 7852679251) (lf 7674638242969750470664) (lf 7852679251) (lf 7852679251))) (node (node (lf 31337759301641) (lf 107214597963804) (lf 8781713136357328388164) (lf 31337759301641)) (node (lf 4362543157) (lf 1144009971319816220) (lf 4362543157) (lf 4362543157)) (node (lf 14430134423) (lf 1130512368188047382) (lf 14430134423) (lf 14430134423)) (node (lf 2056435) (lf 7231862345302922264590) (lf 2056435) (lf 2056435)))) (node (node (node (lf 13221601413) (lf 3424553) (lf 1153051256911921172) (lf 13221601413)) (node (lf 7046832167) (lf 1008911876090257472) (lf 7046832167) (lf 7046832167)) (node (lf 141300197728433) (lf 8264952088618760306734) (lf 141300197728433) (lf 141300197728433)) (node (lf 1925349) (lf 891820486613844036) (lf 1925349) (lf 1925349))) (node (node (lf 112711552835723) (lf 3473751) (lf 7674728330355460833316) (lf 112711552835723)) (node (lf 97318524510375) (lf 9297933711458680799248) (lf 97318524510375) (lf 97318524510375)) (node (lf 15638012103) (lf 9372081008709192351820) (lf 15638012103) (lf 15638012103)) (node (lf 8389501005) (lf 6493893499862860808200) (lf 8389501005) (lf 8389501005))) (node (node (lf 14161191059) (lf 864770297789153296) (lf 8707755012281399296048) (lf 14161191059)) (node (lf 93091568025198314593222676) (lf 9297978751853001097240) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 663625) (lf 747682759824424974) (lf 663625) (lf 663625)) (node (lf 16980549845) (lf 8781532959386884407304) (lf 16980549845) (lf 16980549845))) (node (node (lf 828746454143238280) (lf 123151745310748) (lf 8781695128555888640080) (lf 828746454143238280)) (node (lf 499763) (lf 1135007169977434140) (lf 499763) (lf 499763)) (node (lf 15101239449) (lf 1130512369127571492) (lf 15101239449) (lf 15101239449)) (node (lf 1720444884832141374) (lf 8781478919489890746382) (lf 1720444884832141374) (lf 1720444884832141374)))) (node (node (node (lf 11208302727) (lf 3424567) (lf 7305739397988488773654) (lf 11208302727)) (node (lf 3154485291) (lf 1135019267223158860) (lf 3154485291) (lf 3154485291)) (node (lf 1613893) (lf 9298077843139431333934) (lf 1613893) (lf 1613893)) (node (lf 7047258181) (lf 1062958374113345606) (lf 7047258181) (lf 7047258181))) (node (node (lf 385039) (lf 3309923) (lf 1153049058962374692) (lf 385039)) (node (lf 1450033) (lf 8265096187314162008080) (lf 1450033) (lf 1450033)) (node (lf 15772262603) (lf 1130500272620437512) (lf 15772262603) (lf 15772262603)) (node (lf 1135037413527748780) (lf 9002677715489687502856) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 99516071190675) (lf 774708756306296856) (lf 8560172056890246201400) (lf 99516071190675)) (node (lf 31339772698647) (lf 8265060162915189489688) (lf 31339772698647) (lf 31339772698647)) (node (lf 123159329702032) (lf 1071941932995690510) (lf 123159329702032) (lf 123159329702032)) (node (lf 17114783975) (lf 8781713103371979554824) (lf 17114783975) (lf 17114783975))) (node (node (lf 794641) (lf 918841537910636588) (lf 1153056760375722092) (lf 794641)) (node (lf 1466539) (lf 1008918473160097820) (lf 1466539) (lf 1466539)) (node (lf 2056413) (lf 891803996086911014) (lf 2056413) (lf 2056413)) (node (lf 17249050849) (lf 6051207677487115059220) (lf 17249050849) (lf 17249050849))))) (node (node (node (node (lf 1138821) (lf 3383707) (lf 8707655917696434176020) (lf 1138821)) (node (lf 99517413499013) (lf 864790088998453300) (lf 99517413499013) (lf 99517413499013)) (node (lf 12685058221) (lf 7084360466799689891884) (lf 12685058221) (lf 12685058221)) (node (lf 8389369933) (lf 936845489918836784) (lf 8389369933) (lf 8389369933))) (node (node (lf 110511187370117) (lf 3342661) (lf 9076861016248450646038) (lf 110511187370117)) (node (lf 90673421238059478307602444) (lf 6420151563962208682000) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 127008023044231) (lf 7822338320538517733428) (lf 127008023044231) (lf 127008023044231)) (node (lf 7449927751) (lf 1130534363923857512) (lf 7449927751) (lf 7449927751))) (node (node (lf 1140957193) (lf 3187075) (lf 8707745999584586399782) (lf 1140957193)) (node (lf 97318524526737) (lf 7379472332187444281368) (lf 97318524526737) (lf 97318524526737)) (node (lf 130306155323589) (lf 140754333794312) (lf 130306155323589) (lf 130306155323589)) (node (lf 7449944113) (lf 9002749773083725561864) (lf 7449944113) (lf 7449944113))) (node (node (lf 819738705199775878) (lf 1134996726496591896) (lf 8707755023276515573828) (lf 819738705199775878)) (node (lf 7010591510958326464662) (lf 1008900880973791260) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14295802005) (lf 1130534358286712852) (lf 14295802005) (lf 14295802005)) (node (lf 2007273) (lf 8560226075896518934540) (lf 2007273) (lf 2007273)))) (node (node (node (lf 1409359877) (lf 3473693) (lf 7674737328758622568468) (lf 1409359877)) (node (lf 127005875298439) (lf 1135007172595253302) (lf 127005875298439) (lf 127005875298439)) (node (lf 17114341567) (lf 7822338316140471222316) (lf 17114341567) (lf 17114341567)) (node (lf 17248821471) (lf 1130512370469748792) (lf 17248821471) (lf 17248821471))) (node (node (lf 1155085) (lf 3440975) (lf 8707655926492527198244) (lf 1155085)) (node (lf 1433647) (lf 900799095143366672) (lf 1433647) (lf 1433647)) (node (lf 57729796874249) (lf 8265060184905422045248) (lf 57729796874249) (lf 57729796874249)) (node (lf 860233) (lf 140754334629998) (lf 860233) (lf 860233))) (node (node (lf 114910844559501) (lf 734170311808974864) (lf 8560118009296671146032) (lf 114910844559501)) (node (lf 31339638579237) (lf 6715425574329711493144) (lf 31339638579237) (lf 31339638579237)) (node (lf 5033746447) (lf 1130531059214909452) (lf 5033746447) (lf 5033746447)) (node (lf 16577880275) (lf 9002803816279254106120) (lf 16577880275) (lf 16577880275))) (node (node (lf 3825410057) (lf 107215269134364) (lf 8560226107782356140102) (lf 3825410057)) (node (lf 106115288719541) (lf 918833285130780700) (lf 106115288719541) (lf 106115288719541)) (node (lf 14430036119) (lf 1071941933532561430) (lf 14430036119) (lf 14430036119)) (node (lf 14020088513050675347516) (lf 8781388847497343172622) (lf 14020088513050675347516) (lf 14020088513050675347516)))) (node (node (node (lf 1105927) (lf 3457325) (lf 6789140491931134230550) (lf 1105927)) (node (lf 3825606693) (lf 1144019869408149568) (lf 3825606693) (lf 3825606693)) (node (lf 1153027620231151800) (lf 7527091332868290822190) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1925351) (lf 1044942876092203076) (lf 1925351) (lf 1925351))) (node (node (lf 112711552835717) (lf 3440987) (lf 8560181053094384680996) (lf 112711552835717)) (node (lf 97318524477583) (lf 7822203192758487072784) (lf 97318524477583) (lf 97318524477583)) (node (lf 128107132035269) (lf 9372081019704308629600) (lf 128107132035269) (lf 128107132035269)) (node (lf 139104127639757) (lf 8781289765007005958152) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 29138736029715) (lf 918841536031588368) (lf 8781587024572645507120) (lf 29138736029715)) (node (lf 103916265447589) (lf 7822284261949826400280) (lf 103916265447589) (lf 103916265447589)) (node (lf 5436448841) (lf 828747553117241358) (lf 5436448841) (lf 5436448841)) (node (lf 139104664461493) (lf 8707754990291166740488) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 10478164998020038557708) (lf 138551552344092) (lf 9003074071839315427408) (lf 10478164998020038557708)) (node (lf 417835) (lf 954868679756480540) (lf 417835) (lf 417835)) (node (lf 1843401) (lf 1130533259848810532) (lf 1843401) (lf 1843401)) (node (lf 141304358887615) (lf 8707754993589701623822) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 13355835527) (lf 3391803) (lf 1153022669743390742) (lf 13355835527)) (node (lf 7181033515) (lf 1008922875703066708) (lf 7181033515) (lf 7181033515)) (node (lf 97926681115941660810297348) (lf 9371909855430677545006) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 6778560549) (lf 1130538759688732742) (lf 6778560549) (lf 6778560549))) (node (node (lf 79174434898054) (lf 3408241) (lf 1153052357497307172) (lf 79174434898054)) (node (lf 3288719405) (lf 774702701744455704) (lf 3288719405) (lf 3288719405)) (node (lf 1679437) (lf 1130511267736879112) (lf 1679437) (lf 1679437)) (node (lf 8523735087) (lf 6789077433839769534472) (lf 8523735087) (lf 8523735087))) (node (node (lf 954846693886673028) (lf 819744752580083736) (lf 8560181064089500958776) (lf 954846693886673028)) (node (lf 93694038668630720082395158) (lf 8265096191712208519192) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 14430134419) (lf 140754333843470) (lf 14430134419) (lf 14430134419)) (node (lf 140204310421687) (lf 6051171644292049518604) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 6509797401) (lf 1135001675037114412) (lf 6509797401) (lf 6509797401)) (node (lf 2056363) (lf 1008922871206674460) (lf 2056363) (lf 2056363)) (node (lf 2056415) (lf 1044926383417786406) (lf 2056415) (lf 2056415)) (node (lf 1157564759124213952) (lf 7674521155976508391444) (lf 1157564759124213952) (lf 1157564759124213952))))) (node (node (node (node (lf 1138823) (lf 3178765) (lf 7231952420594004721684) (lf 1138823)) (node (lf 1026919682631049378) (lf 1008905283517022260) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 4362592311) (lf 8264952087519248678956) (lf 4362592311) (lf 4362592311)) (node (lf 15101305037) (lf 1062946279485440048) (lf 15101305037) (lf 15101305037))) (node (node (lf 900799099506311300) (lf 3293511) (lf 6789149506826970382372) (lf 900799099506311300)) (node (lf 97318390243469) (lf 7379382255796850196496) (lf 97318390243469) (lf 97318390243469)) (node (lf 8486466154191170060422) (lf 9298113875234985246772) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16040927463) (lf 1130538761970434152) (lf 16040927463) (lf 16040927463))) (node (node (lf 5435957261) (lf 3416479) (lf 8560226090190170095654) (lf 5435957261)) (node (lf 97318457409680) (lf 8264916047727113371672) (lf 97318457409680) (lf 97318457409680)) (node (lf 130305886822541) (lf 738675560435449868) (lf 130305886822541) (lf 130305886822541)) (node (lf 7315529777) (lf 8560036922513145774088) (lf 7315529777) (lf 7315529777))) (node (node (lf 963870386017198214) (lf 94568939094044) (lf 8707800059272789360708) (lf 963870386017198214)) (node (lf 9076653869361651826838) (lf 819750793317302300) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1761367) (lf 738675561106538518) (lf 1761367) (lf 1761367)) (node (lf 17248886969) (lf 8781713105571002810380) (lf 17248886969) (lf 17248886969)))) (node (node (node (lf 4630683653) (lf 3408159) (lf 8560226080294565445652) (lf 4630683653)) (node (lf 1035927981061849222) (lf 900825483422752832) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1581121) (lf 9371864818334892130348) (lf 1581121) (lf 1581121)) (node (lf 1153045214564942032) (lf 1130531062167699512) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 42334217707533) (lf 3375445) (lf 1153018272636338212) (lf 42334217707533)) (node (lf 61026184060943) (lf 1008885487810871312) (lf 61026184060943) (lf 61026184060943)) (node (lf 12101532526851584983048) (lf 9371954901322555981888) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 16040960235) (lf 5239505895649074839560) (lf 16040960235) (lf 16040960235))) (node (node (lf 7674638247921714299016) (lf 774708755769425936) (lf 7305793455477668479024) (lf 7674638247921714299016)) (node (lf 64324987412501) (lf 7896017195049270280216) (lf 64324987412501) (lf 64324987412501)) (node (lf 1504246260973486094) (lf 1098963530625744908) (lf 1504246260973486094) (lf 1504246260973486094)) (node (lf 68727329300533) (lf 7674674271766769500168) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 10268893333) (lf 112163272884252) (lf 8707908146763358076998) (lf 10268893333)) (node (lf 12953526455) (lf 1135006070465789980) (lf 12953526455) (lf 12953526455)) (node (lf 15101255881) (lf 747687708499165220) (lf 15101255881) (lf 15101255881)) (node (lf 141304224719085) (lf 6494001589552452780046) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 4764803079) (lf 3457327) (lf 6494001593950499291158) (lf 4764803079)) (node (lf 7046897701) (lf 954873083104755784) (lf 7046897701) (lf 7046897701)) (node (lf 565315) (lf 9371765740242601426990) (lf 565315) (lf 565315)) (node (lf 1990891) (lf 1071964473856475204) (lf 1990891) (lf 1990891))) (node (node (lf 918828891648401546) (lf 3318163) (lf 8707800041680603316260) (lf 918828891648401546)) (node (lf 131403384971431) (lf 7822230214356251344912) (lf 131403384971431) (lf 131403384971431)) (node (lf 128106595131529) (lf 698139315229851656) (lf 128106595131529) (lf 128106595131529)) (node (lf 139104127590573) (lf 6124985639985762959368) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 29138736029701) (lf 1008913528579162128) (lf 1153049059767681072) (lf 29138736029701)) (node (lf 134702322458773) (lf 9371810764144247308312) (lf 134702322458773) (lf 134702322458773)) (node (lf 5436416017) (lf 891797947900542990) (lf 5436416017) (lf 5436416017)) (node (lf 69826975031351) (lf 8707800026287440527368) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 237593) (lf 783720904101576748) (lf 8781713156148537688168) (lf 237593)) (node (lf 1548467) (lf 1144019866924613660) (lf 1548467) (lf 1548467)) (node (lf 1008923978503880856) (lf 140748495478820) (lf 1008923978503880856) (lf 1008923978503880856)) (node (lf 9445881521099197104318) (lf 8781587005880947834894) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 7305658333200028598407) (lf 3522875) (lf 8707745990788493377558) (lf 7305658333200028598407)) (node (lf 11745452171) (lf 1135024762163740739) (lf 11745452171) (lf 11745452171)) (node (lf 125908377247941) (lf 7822239241346715402292) (lf 125908377247941) (lf 125908377247941)) (node (lf 15638241445) (lf 1130531063778312272) (lf 15638241445) (lf 15638241445))) (node (node (lf 95667109314694) (lf 3539313) (lf 8560081975002093977638) (lf 95667109314694)) (node (lf 4362477615) (lf 864774695634042904) (lf 4362477615) (lf 4362477615)) (node (lf 59928551661581) (lf 1130517864806744072) (lf 59928551661581) (lf 59928551661581)) (node (lf 140203773485231) (lf 8559964864919107715080) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 954862087250813060) (lf 878307490654584856) (lf 8707800052675719594040) (lf 954862087250813060)) (node (lf 93696104730989123407757334) (lf 9371909843336049639448) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 64327135158293) (lf 792718756500865044) (lf 64327135158293) (lf 64327135158293)) (node (lf 16577896681) (lf 8781289767206029213708) (lf 16577896681) (lf 16577896681))) (node (node (lf 4362280977) (lf 819750800632234030) (lf 4362280977) (lf 4362280977)) (node (lf 4362575925) (lf 1135024762163740700) (lf 4362575925) (lf 4362575925)) (node (lf 1728667) (lf 1071947981182058534) (lf 1728667) (lf 1728667)) (node (lf 3219847) (lf 6125057704176870785044) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 1204363) (lf 3293453) (lf 8707691946493453205524) (lf 1204363)) (node (lf 1368103) (lf 1135006070465912884) (lf 1368103) (lf 1368103)) (node (lf 4228309039) (lf 7896026213243641315372) (lf 4228309039) (lf 4228309039)) (node (lf 16980353229) (lf 1098975076504469552) (lf 16980353229) (lf 16980353229))) (node (node (lf 1006739467) (lf 3457353) (lf 8707610890496253411364) (lf 1006739467)) (node (lf 130304812884133) (lf 8264825971336519286800) (lf 130304812884133) (lf 130304812884133)) (node (lf 57729259987013) (lf 8265006136212335362102) (lf 57729259987013) (lf 57729259987013)) (node (lf 16577847527) (lf 1130534364192292972) (lf 16577847527) (lf 16577847527))) (node (node (lf 44533509398537) (lf 3539325) (lf 9003056034351061729318) (lf 44533509398537)) (node (lf 3691421747) (lf 7084333434206809341976) (lf 3691421747) (lf 3691421747)) (node (lf 8707854109071898132620) (lf 1130500272888872972) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1657385143260282928) (lf 1153012773199069192) (lf 1657385143260282928) (lf 1657385143260282928))) (node (node (lf 13745439023113) (lf 107214061027356) (lf 8707908145663846449220) (lf 13745439023113)) (node (lf 3825655861) (lf 954858784151683100) (lf 3825655861) (lf 3825655861)) (node (lf 1540278906820018198) (lf 828747553654112278) (lf 1540278906820018198) (lf 1540278906820018198)) (node (lf 1024123) (lf 6051207674188580175886) (lf 1024123) (lf 1024123)))) (node (node (node (lf 11074084997) (lf 3522847) (lf 8781695095570539806740) (lf 11074084997)) (node (lf 2617548809) (lf 954870336271843392) (lf 2617548809) (lf 2617548809)) (node (lf 141300197744825) (lf 8265105209906579554348) (lf 141300197744825) (lf 141300197744825)) (node (lf 843811) (lf 1130534360702631992) (lf 843811) (lf 843811))) (node (node (lf 81000834017446539126980612) (lf 3539285) (lf 8707691955289546227748) (lf 81000834017446539126980612)) (node (lf 91277957943850287122169894) (lf 7084324422609508073488) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 110514274869385) (lf 9298113888429124780108) (lf 110514274869385) (lf 110514274869385)) (node (lf 16040943787) (lf 8707493781512778776584) (lf 16040943787) (lf 16040943787))) (node (node (lf 1204243) (lf 878297594512916496) (lf 8781532981377116962864) (lf 1204243)) (node (lf 64324987297813) (lf 7084369463003828371480) (lf 64324987297813) (lf 64324987297813)) (node (lf 5436448841) (lf 698140415144149006) (lf 5436448841) (lf 5436448841)) (node (lf 16980549875) (lf 9002839845076273135624) (lf 16980549875) (lf 16980549875))) (node (node (lf 101715094446217) (lf 117653516083228) (lf 9076861042636729712710) (lf 101715094446217)) (node (lf 12416622745) (lf 918834384642424860) (lf 12416622745) (lf 12416622745)) (node (lf 14430052505) (lf 828752501791981604) (lf 14430052505) (lf 14430052505)) (node (lf 9445872513900345000124) (lf 8560081961807954444302) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 4764917767) (lf 3424565) (lf 8560081966206000955414) (lf 4764917767)) (node (lf 7046832137) (lf 1144024264971190339) (lf 7046832137) (lf 7046832137)) (node (lf 1614019) (lf 7527172397661583638574) (lf 1614019) (lf 1614019)) (node (lf 1990819) (lf 140754334285892) (lf 1990819) (lf 1990819))) (node (node (lf 3154255887) (lf 3490145) (lf 1153035864822644772) (lf 3154255887)) (node (lf 8781442908838841073806) (lf 8265042144118633463824) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 15638012041) (lf 1130493675550572552) (lf 15638012041) (lf 15638012041)) (node (lf 1135037413930598572) (lf 7674512142180183867400) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 83418980732527781374738436) (lf 1144021517400522768) (lf 9003083061446384140336) (lf 83418980732527781374738436)) (node (lf 9002839869819446395028) (lf 9298059816646293913624) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 123709085524113) (lf 1044920335231418382) (lf 123709085524113) (lf 123709085524113)) (node (lf 13798732086115580952630) (lf 8707908112678497615880) (lf 13798732086115580952630) (lf 13798732086115580952630))) (node (node (lf 204817) (lf 864785697394393132) (lf 9076870070726705397868) (lf 204817)) (node (lf 1564851) (lf 1135017065582231580) (lf 1564851) (lf 1564851)) (node (lf 1558312547454173258) (lf 828753601303609382) (lf 1558312547454173258) (lf 1558312547454173258)) (node (lf 141304359002305) (lf 8781713106670514438158) (lf 141304359002305) (lf 141304359002305)))) (node (node (node (lf 4899086345) (lf 3473729) (lf 8707754997987748134934) (lf 4899086345)) (node (lf 26941055082509) (lf 1135030264486920288) (lf 26941055082509) (lf 26941055082509)) (node (lf 7822338331541218279556) (lf 9371765743541136310324) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16443547845) (lf 1130534362313244752) (lf 16443547845) (lf 16443547845))) (node (node (lf 26939175854093) (lf 3309941) (lf 1153018272770555942) (lf 26939175854093)) (node (lf 401453) (lf 963853888912588824) (lf 401453) (lf 401453)) (node (lf 100344827939109294114897932) (lf 1130533257969762312) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 131407344877742) (lf 1153003977105915912) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 5838675991) (lf 954852741401444376) (lf 8781695115361749106744) (lf 5838675991)) (node (lf 105015777091751) (lf 783720896249823260) (lf 105015777091751) (lf 105015777091751)) (node (lf 12544200348022960848916) (lf 891797948303196180) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 2105591) (lf 7231862344203410636812) (lf 2105591) (lf 2105591))) (node (node (lf 352291) (lf 954870335063883822) (lf 352291) (lf 352291)) (node (lf 4094074909) (lf 1144052852273938460) (lf 4094074909) (lf 4094074909)) (node (lf 1810525) (lf 140748629696550) (lf 1810525) (lf 1810525)) (node (lf 3318163) (lf 7674584206371291693076) (lf 3318163) (lf 3318163)))))) (node (node (node (node (node (lf 548883) (lf 3482023) (lf 6789149498030877360148) (lf 548883)) (node (lf 1351717) (lf 1144009973803499566) (lf 1351717) (lf 1351717)) (node (lf 12953559221) (lf 9297942734051098345516) (lf 12953559221) (lf 12953559221)) (node (lf 6241820749) (lf 1130511270421233712) (lf 6241820749) (lf 6241820749))) (node (node (lf 110511187370119) (lf 3227973) (lf 8707908120375079010326) (lf 110511187370119)) (node (lf 90673421238059478307651620) (lf 1144052852273938499) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 5839069255) (lf 7527172400960118521908) (lf 5839069255) (lf 5839069255)) (node (lf 7047274567) (lf 1062977065811017832) (lf 7047274567) (lf 7047274567))) (node (node (lf 3288473615) (lf 3309943) (lf 9002839861568947552294) (lf 3288473615)) (node (lf 401425) (lf 6641602569237720039448) (lf 401425) (lf 401425)) (node (lf 112713566560397) (lf 1107970729612066824) (lf 112713566560397) (lf 112713566560397)) (node (lf 7449976913) (lf 8560027915313891016712) (lf 7449976913) (lf 7449976913))) (node (node (lf 118207768879251) (lf 1008889885857701912) (lf 1153051259327840312) (lf 118207768879251)) (node (lf 100617327796375) (lf 918828887084204060) (lf 100617327796375) (lf 100617327796375)) (node (lf 16443416787) (lf 1062934734143586324) (lf 16443416787) (lf 16443416787)) (node (lf 17248985321) (lf 7674638245168773726220) (lf 17248985321) (lf 17248985321)))) (node (node (node (lf 7158066364012550996100) (lf 3375385) (lf 7674728321559367811092) (lf 7158066364012550996100)) (node (lf 88859811120685952352403462) (lf 1008906383028650038) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1040447) (lf 8265006130714777223212) (lf 1040447) (lf 1040447)) (node (lf 1843297) (lf 882806692436803640) (lf 1843297) (lf 1843297))) (node (node (lf 13624270987) (lf 3539277) (lf 7305703376888051138596) (lf 13624270987)) (node (lf 8707709976289488486540) (lf 810727101253779472) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 57729796874309) (lf 8265105215404137693238) (lf 57729796874309) (lf 57729796874309)) (node (lf 15503777959) (lf 140753327317100) (lf 15503777959) (lf 15503777959))) (node (node (lf 114910844559503) (lf 3473791) (lf 1153052357631524902) (lf 114910844559503)) (node (lf 16308953267) (lf 8264925054926368129048) (lf 16308953267) (lf 16308953267)) (node (lf 7449747527) (lf 936833944040112140) (lf 7449747527) (lf 7449747527)) (node (lf 7986896979) (lf 8560081958509419560968) (lf 7986896979) (lf 7986896979))) (node (node (lf 1677893641) (lf 105557411520540) (lf 9076861041537218084932) (lf 1677893641)) (node (lf 35737953542169) (lf 819754091852234780) (lf 35737953542169) (lf 35737953542169)) (node (lf 14967038151) (lf 1044920335768289302) (lf 14967038151) (lf 14967038151)) (node (lf 2056427) (lf 7305649321597894688782) (lf 2056427) (lf 2056427)))) (node (node (node (lf 11074183301) (lf 3375405) (lf 1153052356423565332) (lf 11074183301)) (node (lf 3825524745) (lf 1008913531800387648) (lf 3825524745) (lf 3825524745)) (node (lf 141300197695665) (lf 9297969756748374245422) (lf 141300197695665) (lf 141300197695665)) (node (lf 1990885) (lf 1130512371275055172) (lf 1990885) (lf 1990885))) (node (node (lf 95117487743109) (lf 3490135) (lf 8560172045895129923620) (lf 95117487743109)) (node (lf 97318524510351) (lf 6715398548333900709904) (lf 97318524510351) (lf 97318524510351)) (node (lf 13490512009) (lf 9371909876321398472788) (lf 13490512009) (lf 13490512009)) (node (lf 8389500973) (lf 7674485120582419595272) (lf 8389500973) (lf 8389500973))) (node (node (lf 14161207443) (lf 878307490117713936) (lf 1153030368069730352) (lf 14161207443)) (node (lf 101716973740197) (lf 9371765728147973521432) (lf 101716973740197) (lf 101716973740197)) (node (lf 5436416017) (lf 1130494775464869902) (lf 5436416017) (lf 5436416017)) (node (lf 16980549813) (lf 9076680864566774104072) (lf 16980549813) (lf 16980549813))) (node (node (lf 1269907) (lf 123158389325852) (lf 9076843033735778336848) (lf 1269907)) (node (lf 499755) (lf 1144014369366392860) (lf 499755) (lf 499755)) (node (lf 1745097) (lf 1044925283906158628) (lf 1745097) (lf 1745097)) (node (lf 1720444884832075838) (lf 1153022669206519822) (lf 1720444884832075838) (lf 1720444884832075838)))) (node (node (node (lf 13355786375) (lf 3473719) (lf 7674674279463350894614) (lf 13355786375)) (node (lf 3020251147) (lf 1135019269370642508) (lf 3020251147) (lf 3020251147)) (node (lf 46734412161093) (lf 9298113871936450363438) (lf 46734412161093) (lf 46734412161093)) (node (lf 7852630117) (lf 1130533262130511942) (lf 7852630117) (lf 7852630117))) (node (node (lf 96216999387275) (lf 3342691) (lf 9003074047650059616292) (lf 96216999387275)) (node (lf 3288719405) (lf 8265105194513416765456) (lf 3288719405) (lf 3288719405)) (node (lf 13758980235) (lf 828747552714588168) (lf 13758980235) (lf 13758980235)) (node (lf 1957999) (lf 9076464691784659927048) (lf 1957999) (lf 1957999))) (node (node (lf 99516071190661) (lf 783715955561054232) (lf 8781532985775163473976) (lf 99516071190661)) (node (lf 65424767508503) (lf 9298077831044803428376) (lf 65424767508503) (lf 65424767508503)) (node (lf 1728595) (lf 1130534357884059662) (lf 1728595) (lf 1728595)) (node (lf 17114783959) (lf 9076861008551869251592) (lf 17114783959) (lf 17114783959))) (node (node (lf 794689) (lf 1008900885470511148) (lf 794689) (lf 794689)) (node (lf 1466523) (lf 1135019264605519900) (lf 1466523) (lf 1466523)) (node (lf 1810587) (lf 1130512369261789222) (lf 1810587) (lf 1810587)) (node (lf 17249050817) (lf 6789077440436839301140) (lf 17249050817) (lf 17249050817))))) (node (node (node (node (lf 1204357) (lf 3178761) (lf 8781442893991406600212) (lf 1204357)) (node (lf 125906229502117) (lf 954862087988478004) (lf 125906229502117) (lf 125906229502117)) (node (lf 16980091061) (lf 7527082324569524437036) (lf 16980091061) (lf 16980091061)) (node (lf 6241755165) (lf 1130517867491098672) (lf 6241755165) (lf 6241755165))) (node (node (lf 110511187435657) (lf 3162439) (lf 1153051257046138902) (lf 110511187435657)) (node (lf 97318390292645) (lf 6641512492847125954576) (lf 97318390292645) (lf 97318390292645)) (node (lf 1035945575462789314) (lf 8265060178308352278580) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 7449927719) (lf 1099005862830047336) (lf 7449927719) (lf 7449927719))) (node (node (lf 26939175837705) (lf 3219847) (lf 8781532975879558823974) (lf 26939175837705)) (node (lf 106114751783057) (lf 7527046284777389129752) (lf 106114751783057) (lf 106114751783057)) (node (lf 114912724033677) (lf 698136016963354636) (lf 114912724033677) (lf 114912724033677)) (node (lf 7449747505) (lf 1153011673687425032) (lf 7449747505) (lf 7449747505))) (node (node (lf 963853893275631750) (lf 1134990677303123992) (lf 8781541999571487998020) (lf 963853893275631750)) (node (lf 9076653869361651925158) (lf 1135001672419213340) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 16443416725) (lf 1098963531162615828) (lf 16443416725) (lf 16443416725)) (node (lf 16443580601) (lf 8707800028486463782924) (lf 16443580601) (lf 16443580601)))) (node (node (node (lf 4630585349) (lf 3490077) (lf 8560181044298291658772) (lf 4630585349)) (node (lf 819750800901554310) (lf 1144014371850010678) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 12819292335) (lf 7896125292435443646508) (lf 12819292335) (lf 12819292335)) (node (lf 15101305041) (lf 936849887965347896) (lf 15101305041) (lf 15101305041))) (node (node (lf 24740957888523) (lf 3457359) (lf 8781442902787499622436) (lf 24740957888523)) (node (lf 61026184060971) (lf 918813493921284112) (lf 61026184060971) (lf 61026184060971)) (node (lf 12101532530700077023300) (lf 8265096213702441074752) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 15638257865) (lf 140753864188020) (lf 15638257865) (lf 15638257865))) (node (node (lf 114910844559497) (lf 89619861569552) (lf 8707691961886615994416) (lf 114910844559497)) (node (lf 31339638579221) (lf 7084360455804573614104) (lf 31339638579221) (lf 31339638579221)) (node (lf 7449698319) (lf 1062934733606715404) (lf 7449698319) (lf 7449698319)) (node (lf 9224480056519836713138) (lf 1153018270757289992) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10330428896601853558792) (lf 109962102112284) (lf 8707800060372300988486) (lf 10330428896601853558792)) (node (lf 101717107974297) (lf 954862082686615580) (lf 101717107974297) (lf 101717107974297)) (node (lf 9076798001593970114710) (lf 1130534358420930582) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 14020088513050675216444) (lf 9002749776382260445198) (lf 14020088513050675216444) (lf 14020088513050675216444)))) (node (node (node (lf 1006706695) (lf 3506477) (lf 7231862349700968775702) (lf 1006706695)) (node (lf 3288637449) (lf 1144019866924638272) (lf 3288637449) (lf 3288637449)) (node (lf 1153027620231151792) (lf 7896026214343152943150) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 1990887) (lf 1130531062973005892) (lf 1990887) (lf 1990887))) (node (node (lf 774698310208405636) (lf 3473755) (lf 8781541981979301953572) (lf 774698310208405636)) (node (lf 131403519221927) (lf 8264925050528321617936) (lf 131403519221927) (lf 131403519221927)) (node (lf 114912455598217) (lf 698134917183275016) (lf 114912455598217) (lf 114912455598217)) (node (lf 139104127639725) (lf 1152999579059339272) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 46731190509587) (lf 963877532305375248) (lf 8707908134668730171440) (lf 46731190509587)) (node (lf 101716973625493) (lf 7896071238244798824472) (lf 101716973625493) (lf 101716973625493)) (node (lf 6510223437) (lf 1130504671069667342) (lf 6510223437) (lf 6510223437)) (node (lf 9298262528114529304756) (lf 8781541966586139164680) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 188431) (lf 139648916504604) (lf 9076861048134287851600) (lf 188431)) (node (lf 1007659) (lf 963875879145439260) (lf 1007659) (lf 1007659)) (node (lf 15101141145) (lf 1071946881670430756) (lf 15101141145) (lf 15101141145)) (node (lf 9445881521099734106334) (lf 1153030365788028942) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 11208417415) (lf 3440955) (lf 7305793441184017317910) (lf 11208417415)) (node (lf 11745468587) (lf 1008922871206674499) (lf 11745468587) (lf 11745468587)) (node (lf 117111747322053) (lf 9298167915131978907694) (lf 117111747322053) (lf 117111747322053)) (node (lf 15906709733) (lf 140750777180230) (lf 15906709733) (lf 15906709733))) (node (node (lf 783705509597364358) (lf 3457393) (lf 6789194543922755797030) (lf 783705509597364358)) (node (lf 4362477615) (lf 783709901133414424) (lf 4362477615) (lf 4362477615)) (node (lf 59928820162629) (lf 891797947497889800) (lf 59928820162629) (lf 59928820162629)) (node (lf 909359) (lf 7231799291609604079624) (lf 909359) (lf 909359))) (node (node (lf 954862087250813074) (lf 819738699561877528) (lf 8781541992974418231352) (lf 954862087250813074)) (node (lf 93696104730989123407855654) (lf 9298113859841822457880) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 8929188018558074372242) (lf 698140415546802196) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 140204310192311) (lf 6493893502061884063756) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 4362313745) (lf 1135014320024813612) (lf 4362313745) (lf 4362313745)) (node (lf 2056347) (lf 1135023662652096540) (lf 2056347) (lf 2056347)) (node (lf 1826971) (lf 1130531060959739942) (lf 1826971) (lf 1826971)) (node (lf 3162371) (lf 8707538824106122330132) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 1204359) (lf 3195149) (lf 7305739396888977145876) (lf 1204359)) (node (lf 1026915284114751620) (lf 1008905279020490804) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 4362592303) (lf 9297969755648862617644) (lf 4362592303) (lf 4362592303)) (node (lf 16980386013) (lf 1130533260654116912) (lf 16980386013) (lf 16980386013))) (node (node (lf 900803497552822404) (lf 3342663) (lf 7305658340891777351716) (lf 900803497552822404)) (node (lf 130304007577765) (lf 7526956208386795044880) (lf 130304007577765) (lf 130304007577765)) (node (lf 1035945575395639430) (lf 8265105214304626065460) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16577798375) (lf 140753058881640) (lf 16577798375) (lf 16577798375))) (node (node (lf 44533509398541) (lf 3441021) (lf 8781587019075087368230) (lf 44533509398541)) (node (lf 105564995960976) (lf 9297933715856727310360) (lf 105564995960976) (lf 105564995960976)) (node (lf 8707854109071898132676) (lf 747682759690207244) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7047094321) (lf 8707610875103090622472) (lf 7047094321) (lf 7047094321))) (node (node (lf 963870385950048390) (lf 94562496643100) (lf 8781587035567761784900) (lf 963870385950048390)) (node (lf 9076653868811560468630) (lf 864786790262095900) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 47834326425623) (lf 747682760361295894) (lf 47834326425623) (lf 47834326425623)) (node (lf 2105529) (lf 9076861010750892507148) (lf 2105529) (lf 2105529)))) (node (node (node (lf 4630814725) (lf 3440927) (lf 8707800032884510294036) (lf 4630814725)) (node (lf 8486322024707295297670) (lf 900827140743299136) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 4362543153) (lf 7896161321232462676012) (lf 4362543153) (lf 4362543153)) (node (lf 843877) (lf 1062950677531951160) (lf 843877) (lf 843877))) (node (node (lf 42334217805837) (lf 3391829) (lf 7305739405685070168100) (lf 42334217805837)) (node (lf 25841409253391) (lf 1134986279256293392) (lf 25841409253391) (lf 25841409253391)) (node (lf 114912455614661) (lf 8265060189303468556360) (lf 114912455614661) (lf 114912455614661)) (node (lf 15906726091) (lf 5460866824533992112136) (lf 15906726091) (lf 15906726091))) (node (node (lf 936845489248256140) (lf 774698305241579536) (lf 7674728336952530599984) (lf 936845489248256140)) (node (lf 31339638464533) (lf 8264952076524132401176) (lf 31339638464533) (lf 31339638464533)) (node (lf 1504262754050588686) (lf 140747891376140) (lf 1504262754050588686) (lf 1504262754050588686)) (node (lf 68727329169461) (lf 8560117987306438590472) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 101715094462601) (lf 116559171977244) (lf 8781695123058330501190) (lf 101715094462601)) (node (lf 12416639129) (lf 1144013269854748700) (lf 12416639129) (lf 12416639129)) (node (lf 1843415) (lf 1130494776941264932) (lf 1843415) (lf 1843415)) (node (lf 139104664527069) (lf 8560036925811680657422) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 1543626759) (lf 3506479) (lf 8707610882799672016918) (lf 1543626759)) (node (lf 7046733833) (lf 963880277192015939) (lf 7046733833) (lf 7046733833)) (node (lf 581699) (lf 7527136368864564609070) (lf 581699) (lf 581699)) (node (lf 1925315) (lf 1130534361507938372) (lf 1925315) (lf 1925315))) (node (node (lf 918828891447050372) (lf 3375457) (lf 8781587017975575740452) (lf 918828891447050372)) (node (lf 131403384938639) (lf 8264952072126085890064) (lf 131403384938639) (lf 131403384938639)) (node (lf 15638077641) (lf 698140414741495816) (lf 15638077641) (lf 15638077641)) (node (lf 130307497500845) (lf 6789068426640514777096) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 46732801155093) (lf 1134996725959720976) (lf 8781713125362212110384) (lf 46732801155093)) (node (lf 6936804533563976614036) (lf 7822320290746845429784) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 123709085556937) (lf 1130512367651176462) (lf 123709085556937) (lf 123709085556937)) (node (lf 13798732086116386390070) (lf 8781587002582412951560) (lf 13798732086116386390070) (lf 13798732086116386390070))) (node (node (lf 237585) (lf 878297596391964716) (lf 9076861061328427384936) (lf 237585)) (node (lf 1548459) (lf 918844280247222300) (lf 1548459) (lf 1548459)) (node (lf 761931) (lf 140754334023716) (lf 761931) (lf 761931)) (node (lf 9408965512754617893054) (lf 1153035863346249742) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 1122313) (lf 3350935) (lf 8781532967083465801750) (lf 1122313)) (node (lf 15772016811) (lf 1144031961552699459) (lf 15772016811) (lf 15772016811)) (node (lf 117111747289221) (lf 7896026217641687826484) (lf 117111747289221) (lf 117111747289221)) (node (lf 16443613413) (lf 1062963871671484496) (lf 16443613413) (lf 16443613413))) (node (node (lf 1187857) (lf 3178869) (lf 8707655927592038826022) (lf 1187857)) (node (lf 3288719377) (lf 900803493189877784) (lf 3288719377) (lf 3288719377)) (node (lf 100344827939109294114947140) (lf 1044920334828765192) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 140203773452463) (lf 8707538817509052563464) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1237015) (lf 900809545872900120) (lf 8781587028970692018232) (lf 1237015)) (node (lf 93696104730988573316399126) (lf 9298167903037351002136) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 51132995510293) (lf 1130500273425743892) (lf 51132995510293) (lf 51132995510293)) (node (lf 2023669) (lf 6789068428839538032652) (lf 2023669) (lf 2023669))) (node (node (lf 6510092313) (lf 864786796906020910) (lf 6510092313) (lf 6510092313)) (node (lf 4362575917) (lf 1144031961552699420) (lf 4362575917) (lf 4362575917)) (node (lf 2056395) (lf 1130534359494672422) (lf 2056395) (lf 2056395)) (node (lf 3227907) (lf 6493992585651732906004) (lf 3227907) (lf 3227907))))) (node (node (node (node (lf 1335435) (lf 3277077) (lf 8781478922788425629716) (lf 1335435)) (node (lf 3691372583) (lf 1144013272338382900) (lf 3691372583) (lf 3691372583)) (node (lf 516151) (lf 8264961094718503436332) (lf 516151) (lf 516151)) (node (lf 15101321431) (lf 1130537658700693552) (lf 15101321431) (lf 15101321431))) (node (node (lf 2885787659) (lf 3375437) (lf 9002758795676143108132) (lf 2885787659)) (node (lf 130303739076749) (lf 9297843639466133225488) (lf 130303739076749) (lf 130303739076749)) (node (lf 40136939708425) (lf 7896107283534492270646) (lf 40136939708425) (lf 40136939708425)) (node (lf 16040911047) (lf 1099008061853302892) (lf 16040911047) (lf 16040911047))) (node (node (lf 79724190736521) (lf 3359103) (lf 1153049059096592422) (lf 79724190736521)) (node (lf 12282405043) (lf 7379481339386699038744) (lf 12282405043) (lf 12282405043)) (node (lf 8707854107422429315212) (lf 828747552983023628) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1657385142991847472) (lf 6789194527430081380360) (lf 1657385142991847472) (lf 1657385142991847472))) (node (node (lf 31337759301653) (lf 98966985670684) (lf 8781695121958818873412) (lf 31337759301653)) (node (lf 31339772813337) (lf 963865983540641820) (lf 31339772813337) (lf 31339772813337)) (node (lf 1540295949585891350) (lf 882790749182656534) (lf 1540295949585891350) (lf 1540295949585891350)) (node (lf 1040507) (lf 6125057700878335901710) (lf 1040507) (lf 1040507)))) (node (node (node (lf 13221568645) (lf 3309861) (lf 9003056024455457079316) (lf 13221568645)) (node (lf 7046750245) (lf 963877535526600768) (lf 7046750245) (lf 7046750245)) (node (lf 141300197744817) (lf 9298167914032467279916) (lf 141300197744817) (lf 141300197744817)) (node (lf 942115) (lf 1130538758749208632) (lf 942115) (lf 942115))) (node (node (lf 81000834017453136398098436) (lf 3359063) (lf 8781478931584518651940) (lf 81000834017453136398098436)) (node (lf 91277957880799342247591950) (lf 7527046280379342618640) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 14027399367) (lf 8265105227498765598796) (lf 14027399367) (lf 14027399367)) (node (lf 15772246187) (lf 8781280757807751200776) (lf 15772246187) (lf 15772246187))) (node (node (lf 1543675923) (lf 810737552788455440) (lf 1153029268558086192) (lf 1543675923)) (node (lf 93089501971846011145191444) (lf 7379517368183718068248) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 663629) (lf 1130485979371716622) (lf 663629) (lf 663629)) (node (lf 16443662517) (lf 1153022668803866632) (lf 16443662517) (lf 16443662517))) (node (node (lf 10268876937) (lf 117660831105052) (lf 1153051260267364422) (lf 10268876937)) (node (lf 12953526425) (lf 954863182198259740) (lf 12953526425) (lf 12953526425)) (node (lf 1761433) (lf 1130504672546062372) (lf 1761433) (lf 1761433)) (node (lf 9445872513899808129212) (lf 8781442890692871716878) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 4765048839) (lf 3473717) (lf 8707655918795945803798) (lf 4765048839)) (node (lf 7046897673) (lf 963882481382768716) (lf 7046897673) (lf 7046897673)) (node (lf 1630403) (lf 8265042160611307880494) (lf 1630403) (lf 1630403)) (node (lf 8929278100447367282850) (lf 1130517868967493702) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 139279) (lf 3514795) (lf 8707908128071660404772) (lf 139279)) (node (lf 8781505959783715651726) (lf 9371846788543219826704) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 8560226109437932765320) (lf 747682759421771784) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1067481769849749676) (lf 8559955857719852957704) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 83418980840616371656237074) (lf 89620398440472) (lf 1153052358302613552) (lf 83418980840616371656237074)) (node (lf 9002857884217955877012) (lf 9371846792941266337816) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 123159329734856) (lf 1130531059349127182) (lf 123159329734856) (lf 123159329734856)) (node (lf 113039213249465437307715638) (lf 8781695088973470040072) (lf 113039213249465437307715638) (lf 113039213249465437307715638))) (node (node (lf 532505) (lf 878307491996762156) (lf 1153052362329145452) (lf 532505)) (node (lf 1564843) (lf 1144024264971190300) (lf 1564843) (lf 1564843)) (node (lf 1827037) (lf 1130504672680280102) (lf 1827037) (lf 1827037)) (node (lf 17249067233) (lf 9076861011850404134926) (lf 17249067233) (lf 17249067233)))) (node (node (node (lf 4899151881) (lf 3522881) (lf 8781541974282720559126) (lf 4899151881)) (node (lf 59926672416805) (lf 1144037461594194016) (lf 59926672416805) (lf 59926672416805)) (node (lf 8412634141899923931268) (lf 7379562419573154644020) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16443547813) (lf 1098992668690514000) (lf 16443547813) (lf 16443547813))) (node (node (lf 44531361898509) (lf 3342709) (lf 7674674288259443916838) (lf 44531361898509)) (node (lf 4362477613) (lf 1008889885857382424) (lf 4362477613) (lf 4362477613)) (node (lf 114912724082885) (lf 1071941932593037320) (lf 114912724082885) (lf 114912724082885)) (node (lf 139654017663150) (lf 6125057697579801018376) (lf 139654017663150) (lf 139654017663150))) (node (node (lf 47832447000599) (lf 954846689523949592) (lf 9003056044246666379320) (lf 47832447000599)) (node (lf 105015777091735) (lf 810742494416699420) (lf 105015777091735) (lf 105015777091735)) (node (lf 12544308438262509879316) (lf 936833944576983060) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 17249001657) (lf 7305649320498383061004) (lf 17249001657) (lf 17249001657))) (node (node (lf 1351843) (lf 1008901984982138926) (lf 1351843) (lf 1351843)) (node (lf 8389107765) (lf 6715398563727063498796) (lf 8389107765) (lf 8389107765)) (node (lf 6510321749) (lf 140754334040102) (lf 6510321749) (lf 6510321749)) (node (lf 3326211) (lf 8781388850795878055956) (lf 3326211) (lf 3326211)))))))
set_option maxRecDepth 524288 in
private def p35166 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4c961c28234a6371ad437e52b188ba4c6a3aec27707e11d6695888848c771d7431d8758a6471a6498ec45f098a124a869d31d21a54c8686b85311f514c6e024931aa63f1a6c939531d8f26437298dc4d109014c66167926ca1ab4354782806300c2414c98bc1cf1f514c560e18098a1ab435407b810102323ea4854870521ae4c4e16980f0a623002c00d867d0b161202987c58d02d94c3691e889088d717ac28b40d38532034c2768515218a00bc23546638016005433190d50cca0a64862851501a516a62d485a50bf54c2e3cb90dca54b117c25e92a4a61301cc901530788aa017424e859926074c049818182a60b19f42c592a68dff117437f5303a5ee224a980c6910b32122a97fc1b925fb018c04b43958d46019c24a439387260f741ca52fb801e002c0c652f98016063a247c45f091d4bde4748822a5eb137404c52f380da124a1b0c7670ed206421aec36107aa0d7291dc073247532162d5848e981b4bcc642840318194bce1fc83f507ee305a0cac5e50bbe10c43e94191832a005c0c8526f8ed249ba372c1ff0086084a370c6e50c8a1b82978c4d90c694bbe1ed83d30fb61f52976c919109b23c442652eb84ca0b02489c6810435200e2a5830110050e061608913122a214a1bdc38106f60fc2974c42f07194b9e0a1818ea5cb190c32286faa5c7228448a88aaa5bb0b04902c79f2409212696e8848a5c31ad43f386dca5bf0284069514ba29645343829148a5470f449518910a5bb245449144fd885613f296bc1e525ad4b6e495887587a2220443a52d9924a21964858864a5af07740eb8afe8f9b1f3496ac42b0df54b4e0f181dd03ae2bd20f7c1e503dd4b4605080d0a59f072406852cd814203b23e5c7cb0df14b2e1018271004d4b2654481db15394b1e2158448a58b006432f52c38d421bf247dc8e911f54b0618f83f0a57f06e494252bd87b20fac15052bb809205b295cc2010d42197a95bc1470b4a15ba95ac09701324ace0308136a563243c40852af911e243440752ad895a128467852ab84de0b62954c9171173242c45c51fd8f3a47f2953c45d09a64a9601f84808e5b197c3d2872d0bf54a8e490886a882f105c21c47ab8c061eaa950c45508d54a7e486888ea53b0784577529b8bce17e428c52999792077c57b47ad8f3a1eb27f3c1a7034206b47f3529783b22a4a3d5c79d0f552a4654d818115214a566c181a7033633dc0318da6a52735bc66b819b19a935be0d381a11add1cae3d2872aa523115433284a708d51cae39585fa81b3050c0b640d581aa003406c528f8c3211bc28c476f8f46188c3b787d2a51b10b43d187610fc21f4a945c4030d961ec23dfc7a3085a18843f187d30d3a102c30b87bf0d6a05d2943c621250d13f6137830b05bd13e627c85d709f94a2630686c523f94a1e3d187e30e5310b43ea41f5900a20da0f7c1f515fe07bc5a841f583d207d45e844538c3a1efa0bac7a10f7a1efc39486770cbd05be0b7800f02e911460ff803d0cfe0d4410c409b88a60f4c22840998136002c04c528580c60262941c04908f91fd600487f50fe54a0635d84eaa4ff1e8c3b087d30bd21cba93ed1f511ad49ee1859220a4f310cc3eb52778ce611ea93ac6750d6149ce10083830469208622f8820a4e31a9c932526f88621f42936c2010d3608ca935c32707e149a630c851ca4cf0c7c1c747d78f461f5a92ec45f24b9499625f9252a4c711740ff804b004d23f628685608ffb1ff447e52619ace35942fd525f8d02012c23f525d8b5a12fc248525b8982496634c9252904316b425f84949003200441040ab839202aa165c2cb058a0fc292bc0a701d9495622f8490a4a7117c249524d8d4e0b6a901c45f249914d629a8839900e20e2457d203115d494635a86f8a49f4904488524d8d4e124a11bc201046d22a6454892111ad125e22f8496a497117c3538496a49318542ab8518a48f1b0c1434903910e20664818818a48b102c22752438cca19a43905241924222a240fc8e9103d218630a85189017202c430523f8f421efa91ec90f110948ee3538234917f248445f4807900e22ba463c9151091230e46f88c6900b201446152398c3a147a91bc409243547a632091e911051f463d187d0a46b072407652338d6a1b7248fc91f0e3948c642e890b122d48be13782daa45b193c32a86f8a457190c32286f8a45323ac38f52278e3e247e48f892111d5489690486c712321c74477c80711dd48262009208a44747d448852218812112290fc3b923d54876101820507e1486e13782a6a4331e8420886d90f811c063ce8700905324544145217901a10e290ac46108c617ea909c94b1292009a908c5690afd483e2b4859ea41b0d1c8f7520b8d8e0a2a904c6110d8e1ec2903c31f23df09bc20683f0901b47ec43d48038f3a100c363871d11d623b440688031152244c8f747018c221eba37fc67d090103ce37f864d0e0103c6078801501e52386495843910ff202c43f4859901621623e3c79f0f8d1fc63f888e10c8148168ff87c6a40723c44935201858247fe493885591e22152428c92110a147f638e87b111da47ee48a8912a3f301840764833924220ca8fbc9291077237c41d51f59242247a8f9c3d5071d47c648f8927101a201c48888af23df1ec48f6c5d70a6d47ae2038448a3d324344704809901220ba8f3c4e50a2d) (ReplayFast.packedGroup 6 0xf42436c87107a11fe643683d080131fe400447f78fee00223f7c7ef00111fee3fd80088fff1ffc00452838caa1b72940c69f091d49ee0e192f4872b117c1ca527788be4bca489c1ff1225497e23192b6a4bb1884977521988c24a02229c7a108a5435622e9282a1a710ac93d47298f461ca2865c07124b942e622e9276904301c441050a98d3649d20a4c1c702911cbe3d2872e84f3080c13c47cf8f461f3a3e9c7a30fa51f563d187d4846708041194231840208c2275c46109d5086e0ff821a843307fc10c421583fe085210bc1ff042d08be100822e88fb117423e448388ba120a360c7a70d811ef63d087bc8f771e843dd47b98f421ee224ac45f09290ca610283288adf118c2b7421383fe084a3e0c7a10f811c06202870088ff117423f447b88ba11ea84cc06f263d3ea603593308edf10c43b7482f88ba497a331c61d24311246287847e846b0f941ef838e81a71244865866300b23ea406990d5105e017c84c90d3024642a412d90b90706018c10082350d424d2a86ad34901a620bc86a85bb25094d2686a84912196198c02f909900b23ea4069882f21a64d24091819121520e0c12d90b8a693034c417806321aa0244007818ea68f009c3288232a1ab034c0dc882ea0a704a40484491a0a6117c069882f00c616b42485053898e034a417c0d3105e019482990d500ba432c353925301a6414c86a805d098e432a155c06504020b3411942a5854a0f5c15553358d4e131c9295321897a494a417d05321324c84417532d82460242990c0d300b6198c26390d3039e3ea4990824521514c860919314905f20bc84c5207803a033a86ad05321aa481a985c06724f31a7c92950d581a6070c33184c721a643541229335013143560698663098e019c86a5207a1a6034c33184c700ce42e412490d5a4064262862c4c708be16ac1ca4ffd8d6a1b6a289c6790a25198e985866290e710bc90346638cc620be86a90b88eb720bc1e888df10e5198e84c9279261642e40698ffd007601943ad81992196431433153038d421be293cd30b0eb606a485c488580ca4c92421c87710851d6e3ad8885219543760df803b21ad436e273851ca1b30de41f84885a1b2426486a8884a1b34c2c0698065037e00ec86c8663a15202440918662a1b342e4862c25b21a53c1609180ec91c700fc26992fe8eb74c2c3ad488f8c4649e2412c69d0d6a197a3add0b91ffa434c865868701a6223c24e90c5260a436478281b920a604fc86e872306ce16640c1875b11c62092782d0b921a63c14069849921a6432c24e90c5007e435e0328096911f42e4869888f1e0b092484c488f81a63c1482981b900c6432c44790d70cc7198c7d450d781a6018c09182cd1f03024400680ee8cc70804331853104661a8486b4f05a1723ff486580d3027e3e0486d90d521320194782888ea1ab09248694f05a1961a947824f8188ae4c0a782c20121a9223e85c90d304b642a2411c77d0135034e8698f0504be42e406980552692432a069d0d31e0a092c84c820104be42e49a390a901a648ec03986a720a64d5411940d3a1a6432c782824b2132080412f90b9268e42a4069934d20a5034e78281a121a63c1412590991f02434c865868708ae3c1425280d30b2a122c44988e91046092c84c8201268e42a444780012641223e78290d321961a1c22b84a501a61654245888f121a203c1259099268e42a404080f7265a4c5e16680f081a7434c78290cb04964264100825f21724d1c854934d21a63c14125909920a6034c7c0c06b262d221698590b8870b08041c286a50461034e8298f050342034a071c201046a08cc1bc82ca81a73c14869825f2172034c7fe81c12196115c252824b21324c9486d9301112623a4411859904021aac5ac84df0b1a0124071822f06c6060c09e816c81c7432c8698f05049642649a386632151034e865935701a64d6486d40d3a1a63c14125909900d63ea4005819d094a115c98085991122038c48780f9110a034c7c05359a1a63c1412590990402097c85c934721520e14352866304614d5e782819d027e434c86584a508ae092c84c820104be42e49a390a9264a436c9808599112623a4411932183060d8c990532584024c92642c6a3190922de48a88b6a6ab0b3498b53538e5617ec0a3856ea6a301cc925534f8af211b622a846ca69b0e0c03793218cc608ba86ac2330cc70b34167932081a703dc9a390a91e0a434c00a866301a6435291dc2012475437686d877d21b94d2e38690d6a693014c9a4820121314d2602980512132414c91dc38324754d1e782825d21a54c9635293248f971ad43e55345837a4ac29a1c8430c8221dc47353418d321264929533f8d2a1ac299ec66b0af21cea99dc1bf256300ec04b486b8ce6163495847f3924221ac1e840e3805a04fc07180808c7b19bc99340e3902621dc44b8811121e1fcc22b848b0c7a038c00453038b320d9c981449388be1a642648492a673080491d53378362025a99ad0a902464c5a240c45d09014cce32286fc8a2711740228512a3d31acc8f45331859a49b2997c6510ca6009a996c1011f51144e28a847e8a0f144c28385faa6571ad437c89098ec2197a483c4bb0d61238e43b8908912b243c47186408ebf1a4422b93010b3222543af88d5120d222e10082348ffb1ff444553298eb20202993c6b50dbd)) (q (ReplayFast.packedGroup 6 0x4c5e8eb8717239d4a2e34d8675111608cc10c8873042d43463408218a19f10242248fa787be0a9a7c0d2db0f911fde40c87f680134344891936123ba3e047ef80092515062e01f84cf0129060e340821680134344891936123ba01940048f97007204a404a84c90986475c38591ce80134344891933906c6019486790431f023f7c04e80311f4e04bc261890b012a02642ca803f007a06640c591a721d2423422a81f900ae04fc00481829f4f3e047ef91cf21a23e9a980c295042d4bce0e78fdea523018c0db8090a1a33e047ef90d1098e136485b91bca1a343448679043252204a49799185038648248eb93010336423497f803d047e43a2980d0431f2e072c57b52f5807a084a979d2090492475a948cf811fbe4bcc04c50d1893243448e7812f262a4614948823b21d14bce0dc8520a52312647c08fdf007a4bfc290528b8a6246f2868d0d1244b475c904c79323c9434624c84a1094e46f48d38067007e025c0e182492309433e01d81bf219e46f403384c7012d433e7c08fdf219e06fc04c84d9239e3e042948fdea19f04bc85bc529239d124e03384929f5714a48de4fa7a2464d8429591dc9f03048c0308fab230a3e040e180909f033e048918fa702460184006803d21d208fc8eb84c909b646f48e7852701de0b4c8ee4f819f5646140918061059a070c7c04fab82463eac8eb8249262e448a7d5c4dd1f4f01840918095007a43a404c8fab23ae3ea4891823b1f4d3eae12a8fa7838646127bfc03f09aa0252290c1cf2119146e28d85e30a4115de16b8920813f1cf432f405b9efe15dc02d80d309ba3eac04f93612601027e7bf80d3013e482c7d3509787661122829c4ed0db54146214844aa09f1c5c38590ae9ff71a941194fb184ee197a7d2c149004d3dfe7bf8fa49f5f193436d4fa580b63e947d740a38d7a028c13c4fa581a61c5c7d24faf898e13748664fa58aee01947d280d30aee01948f8809f219d3e9692590a698ff1a5498d49038cd202740198281017a240c950457780b613742bb8c7e9f3f10c41f84577813e034c2bb8529219a092486890b69f3b111c18c4f9b8c2e1ee27b6c6790db5350e01c9052991310ac22649058c2a145a04fc4c700b7027c02d80650132025c01c813726b2034c04f928b00b6019498f8f9d12163e9c04b803f1f4a00e47b689051f564c64905490580ba4c342cc8fb1264a3e8c90591f104b63e82291c0332521016e6448d4300b61e64291405ba63e350c7ce8f9f00b632244828fa72516027c069809902523db4905933f0cc219cc7d2803309e24a844418fb3253e1dec46a8fb09eff14a4069446d8cd611b26a1d3571911327e0be817b193d32269ac8c7f9f3e3eac12492f51f4518e62c684808b2f00fc339847e8aef14a484b415b8bd618d204fc0d3013e4a2c0df81c326b23e6c7d1815b02523e8421b93011f561e341ae8faf067631fc04d87eb1916076c5d545239f463e841208f9e82b74d649a9928b013e00e40e88f9f01a63e9c0df8f9b03863e8c1248fab24164cfc3c6867306ba3ebc0ad8fa4865f1e4c04d41d180ca02520aed2092176425412290a2813f066498f80d326ba06fc0e19225209e4d4c31c8d431eda3e947ce8f9b1f463e9c04f8fab0f1a3ebc1ae815b867615e42e58c88813f01740e5813f09e200cc98692910b2e221c4448819103e02ec05f815d02b6148c04f83fb0aee0cbc2ee81d110e918e606993530c7214a47bf463981a64c7c9ae81bf209e48949a9905108aa4d7c02b809d006613c42948ffb26aa04fc05d881510321fbc44386392541414629490c2a09f413c97989052659413e9a981cf20a2126c827530d80661a1c948930d09154d8603291f0a6bf14a4828535da5164d647b681bf03864c147cd8fa31f5e0d740e5833b17554d6e1db8392a6af034c482931f26ad4d669a9931f01a64d5e29481cf20a14d567bf81cb1ff5433e2958529219d16462c886fea6a7019c92a490580ce24129a6c69b0d614d2e27380aaa5ef370c6e285fa80134bdc00453498cde1ac2998c063031d4cb67d3849b1f494c7e97f800f00c606e40c753018e2e3e8297ac7971f6543463cb90d0a5e73eac2538fa4a1c31c5c38790e0a3e747cc225529189e24a42977c67908fd4ade34a86b10fbe48aa945c54501a54a263f5809aa50b018c0dc8092a44b042408a8f6ca41714a42938faca4134824855824121354826124825b212547c616789218d4208ca48ac7932169243e5a881d915fd24363c3809a92171a9c24a49058d321252478c79d23e123a690a935291cf1e7494448e58f3a48923afc05d0ebd237e201920a8923117424848dd80c24cb246ac4572601234e3ce928a8f7f1efc94347b38f3a1eca105c1f9041511a622a8468844f07ec113448b88ae122a3e4c79f0f911f163cf87c491031e7490447af8f3a1eba3d8c79d0f6120f6440883c90632204418487191be21c2458c8df11b9229646f88b090ef237c45247ff90ee1ffa409c87710251fee46a87fa903b235440e48a391e2228a44ec8f111392176485885c908b242c422486f922a21ba3fcc9150ff1228648a88a09193248446448639242218a468c8e91209205e48788168fdf24343f7464191ce1902467c8e50c81177646985dc919b23342ee48cb919e1772464c8c90bb921c646885dc90df232c2ee43d190de) (q (ReplayFast.packedGroup 6 0x4e8e0ed81d919554e863638881273f4bb4143539d863a087c436885505793e063cf8755063a3e029cdc429076a11329ccc40b270d4e5e351848e915f22bc29953958de61f1a29ac181090e14d40e95379a6f214da1a1d23106854e4e3e388af0a6d4e461f282a2a71f10b43f1844ea71b1fac1dd809aa7171d1c3de538990e224a227cc0b709f11d163a287bca70f0c3c9c2c42b089d4e0e21582dea703161c2fd53738eaa1f1227cc46726fe4dcc27c50438ad2410c27b537f87f6181c05b937d82b207329bdd22b267d4de641c81d2a6ef1a6c118537590b222ca9b9c8a310594dc601e80969187230c494536f90ee246a9b6c67f04294dae27585faa6d3246445184fa8cab195436d51eb88520eb48f55367876a026a9b2c04704254d3e1da9288a65b109c0e987c502ee1d441c8531f8cea085298cc2150426190c0058232a62f01c492a52f388520ecc22652af8cea4a2e01e8216920f19cc4835273808205ca2c0c8b50b014896160885510d9475e1fd831d083a09943fc885305da0b028c2c6210fa5448e036927888db15e4236457780d615da7b3c0e51519038e3f9884705150026071912300123d9c8eb8247230947960218216a3af479491291d6a37b1a048de522581c6448c004824b1ecd3f7e0238fde81c7038c9125209801608628acc06f24e50d56023867f06aa0862874c8c10b353a96022847c8c7312e431c40e380123d9c071825d22b10de6340804b09050a4e214921e851f029490c40e381c60b3c350933301c60b3c3508233001608c40048f671d4a3a8c14791d704be095c8c290e906fa0de4957428f80123d9c0718ea51d4647948c2825321d2085c10c8293051e0c7c1f8843101e5125e0398496a3c317ec8eec1450add125e24b85bb24a50a6e166829aa39f050c1a78170a37b012c24045a78b4e16842fd51a78b1a435285bc68109961242266c673099a12422c8c0490b2112460228490a11b13ec821c8a311953f7e33a8f97869e0862360c07124b10b4634c82d08a43133435844c189ca1b02165c31f07210a6e093831481c7477414d80e323ae00247b382cb22b2096498b42cb81c6475c00580091ece0b2c98c42d1898249da165cfa91fbe14c498f91bc81c700a4005800d00123d9c125825d04ae448c8ac90e90096011c02191a720863e5c07191bd0a4e14c48e78fdf059a049c07740e38cca00247b384ab04ae43a412e915904be461412591231d4a3a8c979923b0d4e3f7c84680e3009e03e40ce8293069a020410a88110cfe48f49a791e0853747740048f671d4a3a8c14d8f9705960b44874852123ae092c12f825d094a448c8c2915926ca46f2290c2d121d212640048f670f32461412390a9224512ee34c86b085a300242908f66859700247b382d10596475c25d90e9047a094c89191852132068484644bb80123d9c7528ea30cea086425d908d263201bc94544bb80123d9c0d2819d230a0d3c82142cb80123d9c7528ea30496097c12e8257224646148ac90e9216e4cb407186430432085c1a3828f05960fc41be822e85a300247b3802b1d4a3a8c16891bd24123f7c02780f90102204440b84bb23ae092c12f825d04ae448c8c2915921d24d9603986a701c64cb6149834d042512ee0048f6701f2027425d90e9047a448c039931f8a564c7a25dc69900123d9c0158675042e09ec05e84ed0976469c27891cf09821ac225dc4bb08fd48260048f6725e6475c90491591f524c668918247262f46148f2c79523c94bce03680091ece092c12e912322b20b3495ac6a704650b460048f671d4a3a8c29391cf0a623f7c16891d70496097c12e8257224646148ac90e900d60b34117823306f20df432192af8432085c1a6828f07e10b460048f671d4a3a8c9049159024e3ea4891823d048e43a48c286750432085c149828f068e0fc4168843b062d48260048f671d4a3a8c121824f224643a4035928a853700247b3829b21d2148611e9123049e456412b91d71f523f7c12991852132148214dc0091ece4abc8c2829b2246092c1219208a55f00247b3825904be48268ac91d7052a4d5214dd1dd00123d9c7528ea30536456412e91d7251642de039806b237a14c47ef429b85360a5410b86e50c8619141a380e305960054118827906fa0fc27d5d2af01010a6e1a6829a80134ad426391bd1f5600e49049185038600248ac84dd23ae091489180650122047c7ef84d9216d4ad67d58039241246140e1800922b2025c03292b522453eae98b908d241246140e18fab239e13649798098a56b09143cc91d69f57002429d9209230a070c7d5803f09a64ad27d5c00922b23e5c08b9317211a469c22a803309e24c649968fdf013a015c9b280671f554d9698b908d1f2e48248c281c3001245649a28097208600f409f90e903f209f43f7881501794cb6904918503864c5c846800900c24d1404b9043007a066c99690e8a63300248ac84c709ba46f48eb82452246149c294806523ba15dc7ef53178012456498c84d909ba4c5a98cc00922b24bfc01e931921d14d8e3198564a41300248ac920904b6475a9afc31f085e0e429aec64324a54d66206921aa6af032c28d4187830e05229aac675042d4bce09292f2a65b14ec8d3820722b23e5c152851b04fa13c4587531fa4b6473a98cc251047209348eb91232132461214dc29b0425) (ReplayFast.packedGroup 6 0xbf4104828ca77f1f8c2058617277e1ef2a20c42701be152c478543f88161fa4979543d877e1fac226543b881648faa1cc42725b92d6e213875516b550de20383b9089950d6035822ea8670994a17c21f057950ae13280e505814fee84381cf1fb14f169fd8916a40b1bb4645c4270f8d219e21687dd08991de6311872887a30f4443394290ef21f9c3f093c7285e322c9f6892323f64ef436387b11102180c5ed48f18dd623c2650c42b061e1122645c40308022f723bcc3bf01360b941879205085a11341ea83f30816101ca1793c508460994a158cb919161e743638209167e0a1c18e8847194221443b4838f043a1de2a15c1db17ba2eac30186c704124e7c3d85205877e026c187920527892d7e3648b5ea40b108c1df809b05ca4f1ca17826528564bcc9028ca0a86319ec10b542d8c2250b2a15c3f30816101ca15542f9856076c5c2542b84ca108c376942b03b62f74301942d8d8e50543d8542b97b6322c65c820927412d7e2a78b5ea85317441e8542384120e7485f537988461bbc27180e526f1502e21182650dde138c072937585824dd429b51f78856502a808c40126fe1cdc418891d280d32ee3f4923e973318343d84b5f85da4eca5aec40708992d6e0c087c916af47dc0e94b3f8fe6211c1434b1f8806180c586c6c715ef109c9f54a958846039437784e30a7e4de2436c3bb08991de607282ba87a3219c54a8b5b0fd60f4404d83b507762cfc436841f16be2c3410482fd0ef22c7c9c3840b16ba1b1c4bcd0b522b61efe33d82148ef32bdc4bc89770fd6026c1dd842d0f7e18843e98b5d0b861de45ab816f0e6e05648084b5f96b61fac43383d101360ed459f83bb10da07540bd8b8504120bf483090b525f6084a1e8cb5b0fd62a54172830f28464e6c5af8b3f07320eec436831d285207545c289b3135e2e641fd8265043e0f4465d879f0f7e2f7aa14cb5b0fd62d7c1dd886d28464e6c59f841f152a0c3c1728b0d12ee25e458f83fb0f7e32ea5adcb5b03aa07845ed4b5fa8462a5418782e52736113459f8413085a2c7c0ea8b85173250a45ef4b1f961a2c7c5af942984ca481610f86ed240a0af2a11ca95061e0b941f9840b080e21b4a118b0d163e2bdc5ae9427841209949d054258ed21f4aa11c86d03aa2e145ee8b99274f082421182650d8e0a1c423885101ca1bbc1604a95a74e2a5265dc39d19752cfe59f81d5177532ee18e942303aa2c3458f8cbb16b9508e5c28bdd173232ee3ce826505ce2cc610f83d090db2cc40ea8baa87a3107c1e8886d10ca215465d54219076215aa0fd2310681507617e8209050e0f341a0541b9102506648891f5282f108456f541584ca244448c8851109a23bc15e8287047e1c62a09c3cb15bd500e3638403110202c4a015411909e20240e6540f842a19fc33d87c0a81b102c3f39386a8170c3c90f540984ca0bb414554078d9618343d954058c1a234aa01d2ed0519500645893ff8a9218a227dc4e309f54ff63f2938aa7b7106c9ed53eb8f624fac48853fb917215fa9fcc22925d14fde3fd88cea7eb022409d50978852425a9b5c55b26d54a261df9288a7530c449d448c387fe1cdc3d7459f9186167a9f9c12301554fc648891f527d94f3e30b84110c421f6c218923f0fa61f5436793cea7d3031c9f453ef84de0c3421982dea7db109c56f48bd874a22f2433c86716932b742e88b48a7d747d456f53e98182009a9f3c5eb0a394f9628c93e38cf2120248dc871123522f618284389017202c45e53e182ee0e4a9efc81101014f7621c880d0f614f6e375891ea7b31b143d653d788221f9430b87bca7ab1d541b887c5a5b21f129e9c4e309ed0d0e39b83ff06861eba41bc1d306e2219441b53d18d4208c29e7c69d02e94f368fa87c6a79708f487a53c1845203a416c53a3917a202c1a24adf8dd61f1a56ed3a31792079c5ed48678812219c56f831115ba10b41df844899770db40e782ba95bb2b7c56e8867278232ec1df831125114f26150867b04314f1e65d93c183b62f7a9dfc42d0c4211343bc87d295bf219c56e85d115be4ec621687e1081232de1df844c95bf32ec0f28ade95bb4ec49df8cb706222ab655693c115b92ab60f281db155932de8698cb7278b317c0ed8b98996f026c3f393c1084e1bb43e38923124e47ec42a8cb703b64f143768bdd17ae153c36282f3123d4f160ed8409089210a46508aad17ba032c30190cf0d861ec41e3821f27870bcc15e4cb795ba32e49e18cb701962f6c86784050c221b0c3d853c38c1a1b143d8840517b54f060eb81e517b54efe1df8866a70b10241859384a77b32e40ed8bdc994332840ed8bba86df087c1b753bb89c614da9dcc16906b54ede1b681cf05854ed60358026a7671bb448f46558c8e19529d8c5d110cd327e1df809a90cf327c4338311152b2a540eb8af690cf327c4338b5b96b6076c57b4867993e10249c78b5f15ee075c54a86eb0fd6113c04d938708522c7c59f80e505e6219a478c8f10f8d2d6603080f490cf0e6421383bb0b6e2cc45ac831d043e06043aa8373058621544335299923622c43144c9f833207540f09299274e2d245ed831103321fac2db93872736064464f8b99275f0bcc83053ad81ca074a9d5c42d27531f8422753a783aa0774556491f923e1f1a9d2c429076a112294cc40916934a640ec81d51691)))) (q (q (ReplayFast.packedGroup 6 0x3aac4818c11050217e42f38c331a6a147467984f3022e396269ac90307b20fac15381f318220a042fc85e71a6a119427a851f170e0f641f081db03b230c46118633089d34d61ec83eb054e07cc755890318663044140948d19d6012466a811303962a8c103813129120b5ca404c3398220a0401f803b186652346bd811303962a8c0448aed04720934128819b1bc2389c72690991b3d30ce2f385f9007e147c01d803d050213d46888c330e2a35fa619c4f50bce17e428f83d907ce136493c8c291afa12746c1878d06be1e646194d1183962e1a608cccf007e00f401d946f0e2634ac60887871a6d30466888d151a420f642f383e70bea34d41af85931821240e48187131a561e4c69b49039d5607cc1ec83eb054e37e4a4a947512061c4c6ae948905ae526e1218dec92071c4c4818e4d009652661278dc69207043c24f8902a8eb51d43898e60a8eb0a042fc85e70d3e494c24c84b70a3e51d4a4c92350aba526c27a8b8703b630c2a4dc25d1c9952663898d5ca8eb043c4819474a92b37e4a4a84f30e2639caa4ac5f90bce1474087828100ee0f641f582a71cb304ec55f4df9849e37e26c7c7931cdd30ce2f385f90a3e0f642fa87c10b2639646078b87186630b439b81591b1d396627a8e271cb235ec19d86c5182d524e3ca8dd49bf3524c03b9481050207cc1ec83eb054e17e40e385e70bea072493180470cea147c12c949528da164c1218de11ae637e427a94978af230b2a4ac2431bb9524e12c8eab0d2a043c1ec83eb054e071c0e485771116524c931931f21520ec424c8d4d1c4e240e27a8902a9271e646de54918e7e0d6aa47c3e70bea4c94a36872e982315e419e8c10a91b5234025803f19b55236675803d1b813aae38987091d161e4c75552fb87064beaa3bcdc1093e370aa39d489026151ae0e4947293af16ac1c841f387b20fac15389df03e524e63868e8683e707cc1ec83eb054e071c1f081c928ee51aca37948713ae0b7c16d8201004e24e4a4687091a61523627a948c927351bc4cc845d1a5e372c72880b309e224e473b812528e3093c67d49d7a8de071c0e489d728e23a6c1598df1268f08049a3547193ae072407a81c70392522c100802708ba51c2a46c45d0e123952a37d48d28de34baa35d47703e60f641f582a70bf2071c1f085e70392147c22e802704020b6ca44948b13ae5234a358d2ea91b09f41408dcaa917522c15a82b11be9522e2fc85ef0bce17d46a282b324c152260e480f4a8ef07cc1ec83eb054e17e40e383e10bce072470a8d1b1c3236e4a4482830a3e1174013820105b637644eb82b901ea35220f9c3d907d60a9c2fc81c70bce07240f98e151a3651dc6dc94890a3a147c22e802704023764329864b047e148470854899b720a0c0e381c9290e13cc27a8e0d1c0a117401382010c96376423f84cf28f308f4671547787b20fac15389dea8d7345c6878d15056209fc4eb49df838e07244ef41f3a8ee0f641f582a7038e07240f9827f050234544efc21703fe192401341f387b20fac153947728d6179c2fc851f290e071c1ec85e7039251e401386510cae266437c86c513de48fc3ee87db13be07cc4f5547987b2179c3298659132a1be436289ed247e1f743ed947913b9521e0e381c913c62794013548583aa2592a38c9e501ca354427a8d0ea8d70f641f582a728e2071c0e4926328d6520ea3f84d52903520411c824f19bd52066da824319b551fea3f8251048a36d2a3fcdc7047237b2a35c3d907d60a9c0e481c708ba009c32594710bf2179c23f851d28d6194c325825104721ac46f6546b8392071c22e8027132a498c6da946b246a156ca3ec1db13cd51ae0e481c708ba009c93183e128d6350415889d6a8f7049491a547983e6279aa3bc3d907d60a9ca3881c7039237c4a3b802703fe51e2a3bc3d907d60a9ca388df128ee51e611c8dcaa8ef192410b5473824a03aaa38c5f9038e179c0e48201004e1174324851f28e234bca3982171b9551ce22e8e510c921a8413e89e509e239dc1288e87049e1ac426d8cfaa8e3179c2fc845d0a3e51cc13f89e528f251c42f385f908ba147c13f89e528f20f6436294771a6d51e613f845d07b2179c27a87131c9a1b1472d947793de1e1c3e054738c921174a39828113ca13d410b8dc0a8eb1c4c7265473842e3452a38c7131a55275e0e381c913ae2754013546f84fe3452a36c35104291aee3d386bb0bf551ae101820105b11d3622e84610a2d1d063a0874d0cbd0bae13280e105d54b7640388c485d70bac146c42525b90a2614683c7051151a60f2946783b62aaa7a9d1931ea6127c8d6546583ce26224c2c1e71309518e25484a71ec52d268cd8f49095a468a48dc79d12350f461e88b48a553182439b87b325524842a30c2ed0dda455aa03c60d26d2501a5abc42716ad48c678490df049642721a2d2310689517e21982e18ece188c3e942dd85c20f7c16e48d38c024a64469545d815a04caa2dc5691191246e48d87b0a8b3036c0e953db8d8e0bfc9ed545785fe1b24a2ac53f27b5514e31087df28a310cc3ea544f8c2e18843ed863485831bcc1605131a2624db4851544d885a1f8ca1b4cbb8c2e32ea900c6f324021f22a14c42b05b52ab6352823087a30f44a148aaca897108c13280dd25bb1bb496e544988560c52a23c3bf288b1f9c226544387f6) (ReplayFast.packedGroup 6 0x2ec44984d721521ac434c82431bea37942988d44a65f38ac24f8e269c430b6ca444acd8cde0f642f386b10c9a1e343c987bd0db5224e1ec83eb03e60a840bc81c907d60f8407a82db09ae42a20f9c003017607cc566811902f2000c0f98acd265e224c33783eb07c238849a682daa8df309c0ed8b829c4305e405d9473291251ba449c5591c42224a55ec2ed1579224e05d889307d60f8416f946fa8de49b4a45546f85fa2aea997c00300b21b82926c24f04b236f2566c0bb02f2000c3378ccf00b21b8436e864d0392071c32c8657004e2b343c38d0a959b0fac1f08acd249a0b7c119524d8d6238862ac9234959b33fc1f583e119be0b6c159948919a203f4a408d0319d6179c2fa804719aa164c35885790ab22b323bac3d907ce4c7c4ef804706b51d7e1ec83e70d364c7c4ef888b0e8e011c1d8835a82f3000c35a81790eea1d7a02cc3d90bce0162702c6f90fb250923bac66f0dba1a541ec85ef07c2179c37c87d90f7a1dd43e9475f800605e402b80bb0ebe33da69bc499093e49e4730475f8d6a090c12782591bda371c71982010d4219ec4ef948f0026197a0bcc00300ae02ec1f583d905423814710924d1a5607240e392631c9a05e4350949a8c7f165424541799a6e398402a8455021e00ac35a932f1d26090c12c8ded1c6615dc44591591aba0d8c6d3809d11aa224444b88130df202043e181790ebe18fc3fa5341848609646f693251c654cbe3c2926584b238ca926c78100061ad42f783e124761e4c3e9523b8d2a1be2710c05700060f641f582a11c4233da7d5c77b1a15388634a867b09ae1ac2702c1c9038e498c24c92790c7633dc6c7c7931a1518ee31d849f1b1e398231dce4d0f26396a02bc00307d6071c1ec81c900ae18ec7d58e2124c60a847024e21893249e490184ab094a3882901ccef093a33aa7d5c0570176071c0e48eab24c63eac84cc25119b53eae12e80ba9d573aac25584ad1c913aae67984a719d518ee05d825d0c7539661f583e1039203d4926927680af02ec12e80569c4334dc7214e058cf2381270ec4bf07a138362c5847a91a304740878d269127040c0878d0e8c7733fc38680ba80af02ec02b870d19fd015e05d80030d6a091412d8cdf19ce1a844458577264a45641b18cd11a0e335c02b8e0d1a6e33bc2cc88d511261be446887c30c75383638b8cf29c0b1434993448b80aa122a444c1c7008e05b239cc6b525711a1e4b181d912e9148e11f8db8817702ec7088d1b0e72222470486871c3a338c01f803d1c0a36e424e8255047e34d47008dd91c1a070c442852325f638844418d99253e01742cc848a9c3b00a412b825f094a092c02a8db91c02376402393251aea388470e8199037636640868fab11a9387602a8029021a4bec6cc88d5033a3eaa444c739005202ec7088d1b1c3a338c12b88891b72011c6ba4e1d8e7202ec708803d098e36e411f92031bb122260e381c904ae097c1258db91c023764931923b11121a9c7028d99095606749328e0d0a4604449944df98c9a1b7a6bdc1c70b5a063a619c20d0541222602a805300a238246ec923b1b311ce60e381c91112009c3248739017638440018c111c0a07240e38889004e117c704849d1a6a338c3f7825f04ae092c7008db91bb230cc10c48898176222269ac4d907a1304633c84cb11f7143423f4739817607240e38739004e222670881ff1b72080411f8dd88e73383405d8e111a36000c2fc83eb07b2179c22e86490cae381428c8523111223ec36f86db1c460a843d487b51c3a117470286650c92086419587390efa1c8c71040598f1a016249cc5190dbd20fe0ec8a428fdf071c0e4932e8503382470685291a9107ce1ec85e70a1a1e3437080598f261ef2001c1f300b2000c702804b007e1fba105c7991c0102ee3c98e228007016468d8e1503e60f641f582a70bf2179c232866909ea147c10582831b72011c6ba803d19c6119401485e70bea02ec14092a1110e223440c8813042a19fc70e85930af232345f080b102a2000a140c4990956127c1408e10817700f4671804707b20f9c05d84ab1c221e6440ac78d06b502ee0238d75007a338c01492a1110e223440c8813102a0434001c0810006072c05d4815808e35d401e81a719c5082e2f385f908ca147c02c8d1b1c2a13d40f983d907d60a9c105803d008e338c40a883f1c02097c3c68e10907f205440ec67f28d920566ba84650bce17d470e8593292d082e2f385f908ca147c02c8d1b1c2a13d40f983d907d60a9c10587ef8fde1e5c71147ef99c636e41298e0085034964704420b970e00ec0e58d7480b307cc1ec83eb054e17e42f382811a5e304428f8e511a6a33ec01e946f1272016404580b909b239da05cc11709e22afa02cce6500b23584a3d8e7709e2126c61440599cca00f46e5866d03f200ec6c384550052027407e805903962a8c05c8089102a207457687ef107e0534105493985020f641f582a703e630447288d3519f600f4a3785e70bf2147c69789391af6358407e92790116130c55f84f11ced35ee0e49123011603b249cc2811d3624e41408d3519f63a6c9a0870d1d0e13241e84d3585020f641f582a71a6a09747434d37897e49e269ac24f1b9619d41218259042a37c471b869b18670ec44454c11809600fca388dca9207027407e80bc85030f641f582a703e6)) (q (ReplayFast.packedGroup 6 0xf8444581f31a56122e3378e050db507ce38b80ba8173122c05d80b91cf61c3473940b9809e016410089f90006071c0e480b90cf600f410c87ef004e222c22f91eb11a218dc27881f28c6f117c31b48d18bf2179c28c89b503b228ea05cc0bb009e01642458a530bf2179c10089f90a32000c1f583d905422b0464386a711a2348405c808b24a534867498e54990f17e42f38519190d345e72682511b81321e0f9863709e202e40458c290936129c73046378c6e390a560c1c70392009c32486570dbd294e13d89df1582294a4efc03d13bd2b06468827d21c1294e693827d01a527ee34d9348926f023c358448b809e137424548979112076c5234889938e079c4d6448b80b21a6c9a4800282f3055c954405980b20fac24580bb00060f8416c8179291631fca3f4179817622241f083eb05b205e41ec848b0542013c44b865313aa266c13e80b71b8627ec990929a912f02ec0bc848b009e27e449b849928fe17e42f785e70bea496444b49f9838e072422e803f004d24de05d888907d605e41ec848b0542013c2fc85ef0bce17d428c947f126e132444bc8971bc924dea3f85f90bde179c2fa92591b1e225e11c92f69113122c05d8d17047234523acc7d90f7905e60bc80590eb20f841f5805905b217e444b83d909160a840bc804f0176179c49b89f90a3222242788a5314a209f4614808b0171294e529948693f30f841f582d9126e071c0e4803f0fde009c32c89f90dfa522a529c27d14a314a46a049f9a90627e249bc1c70392126c444803f0fde009c32c86fd2916275413e920a80b3122c05d893700b251fa49cc49b1c99016600183d907d6122c1508058926f0fac1f08e2091a31c5c695489787b20fac24582a1000617e42f3845d0c92195c49c48898a5235423acc5291a1d122e0bc81c9038e498c2fc85e70a3207fc027803d004e122c05d87591a42345c24d83d109ba091469547f7931207544e347598392071c0ff803d004e498c3ac8de10fee09143cc8e4c8fef09047134759822e13c424d894d136a294c04781d512f5122e22f804f07b20f846918e4309e226d40e581d503b235f44bd8a3b037a1122234c1ff007a009a0bccde91a4e013c05d81c70bce17d40e482450472090473980d31c5e07fc931803d1fbe11440138e491afe39fc2c98579039626ea0a7d485132902be24e83d080af1be43ca87d2809f05e40a78cf30176015c02780af04b21e64717414f8a7e053a0f9c1f31a45053e00180bb00ae05e402780af0bf2071c2f381c9029e11a466d92630a32122c34a81ff0cde1ad437c86db07ce17d42a48d0b0f6a1f2c3ed872f14c6197a234c14f08d1122e2458cee88d3013c67784690917149c67f446987b20fac10382a10176000c02b8179009e02bc33786950c7a4a6c26886b080b319bc02c414f800602ec02b8179009e02bc33783eb038e0f640e4814f094612a4721926305421c3c73480598d6a016436e414f817605e402b804f015e053c12c87991a3d07ce2938d30829f02ec12780bb02f2015c02780af000617e41f583d90bde179c2fa814f05424bdc33785271b9e1ad431e86dd25361d64a40414f817605e402b804f015e053c12c87991c55053e0bc81c9038e498c0f9802b0176234402b804f015e01542458891112e48f440b8813120602fc040824304b2066429387f708d215c40a98889029d1fde72a87f71aa1053e0a78d730aee34ea245c17903e602ec4688057009e02bc12c848a8fef15dc6f0448b8f32122a31bc5271ca9122e02a802b0486377449b88110102122c44388190fed122e0cc81c9038e498c71392a108d218dc2b8848b111216546bc818f033a367249bc8170fef240c6a685770a4e38ea3acc45d07b2179c1f385f51cb24ae223bc2591c5507ce17e80ba829f373c71d8fdf1b1502be2fc81c70bce07246958cf71ce6398401588d10946115c02a853f03e609f46e381ff24c6146426f8e4d17ae294452980af004e011c6c1814f102202041218259033206746f68e0d1c65053e91e87f5029e11a20f9cd2b19ee39cc73088d10a7e0154251802b0bf2071c2f381c9049e371c0ff92630a32137c7268bd71852294c0138047041a360c643815102b202043ac8468809f05e402b80bb264639cc027870f1d15013e05d817900ae4c8c67b88d11ce634ac0e481c708be07cc10080270bf2179c02785191c9a13c41278dc7008e360c2bb813503962aba239c73d0f79013e00186b500ae4c8c69581c9038e117c0f98201004e05e405d83eb07b219e493182a11b8e07e413e86df0092360c67b88d11a5600a4276847308ee448c09a8d5d15822a8c49b804f013a240c0a787f6a9131cf439754758f32339a9a0c66f07ce17d435a865f0f1e1e0c3974e938e1e39220f9d32303e5396639e872f0ef61ef26c7cde91bc236d4278827d185107ce02b80bb293633da0bcc0bb00ae07cc67b8d8f07d605e41f084bf1cb20b7c12192b51bd9363e02b81f319ee02ec695817907d6071c1f081c91cc2363c16d8e9324c65262749ce8b1cc21a3467b810f0056393424f8055038e093c12c93411b8e38cc74994731b06069c040880f253e122c46a85951b4e0e0c0cb5473838e011c1a781c102d5383697d8da69b1f015c0f981791d16072429880f51ab9224e2658e0c83e7363c1ec83eb03e60a84001866f02f2) (q (ReplayFast.packedGroup 6 0x179c0e480d5019e011428b4597901e34bc29d85f9038e179c0e480431d4e37c42cb92630a2e4b3c06b82951c2a335c08f824319f5335e4078d2f0392010c0e3859703fe009c22f93208b2f4ad47328f05101e34bc02181c90b2e38540908295019d165e2cb83d119ae134438b8e8699af3a7c66b8daa9d3f4ad473280691e09335e4078d2f008614ec2f385f90a2e4b3c07b8e51256a399402685971d4e14a46b0811f19f6335c1e884df0cea3a7c10c52b580ce33ec7538df1101e34bc29d92b5052a090c70a4597901e34bc02184992652165c67d84ad09523a1c728886b262219d4a34c3d907ce1e641ad82188b2f4ca424c880f1a5e010c1ec83e700ce3994250849b1d0e394433a93550b2e21ac9888219019649ec1ad5329901e34bc02181ff038e0724931802708be394424d8e649d4f3a9c035807326434c3c6b04e9f805e3f7c1a88d871d3e0674994846ca56b010c2fc85e70392035c0c185169d4f203c697804303fe071c0e4802708be39947538f058a523582753c80f1a5e072402181c703fe009c22f8e650aee3a8e2938e9a901f02b47538d611d46203c9908df09d474ad47828cfb0a7617e42f380ad0a3a1264254882f1ca1203e7828cfb00a6087495a802b02223a9c6b08247224638dc7ef8d8728d201b40348e651b560674040880f253e23543c18ea2a8d34ad47ef8d870cea3c1467d802b0222071c0e492631ca213c40e581a70102204491e881708da02fc74f827b28d951962e38378a56b3c1467d8dcb256a4d0612b8e86a64301ac0018fab859a3eaa95acdcb1e0a33ec7538d61049e38547d4823d1be13c167538d61015a07240308f05000511a60e381c908d13a9e0e381c91d4e33ec95a8df10a5614a474d8e6508be1a7c033925309923a1c990802724e307fc9385321807a49c295acea719f602b4032800326c24ad2753c0ad1d4e4c840278073261d4c7634d807326394c86753932125694c8e0378383045d4c861678e21261f14a47324ea79d4e37c295ac52b1d353a9e12391231c6e1e5475352a98fde494a938c23f1b95448e6f8824b1d0d438600580f49d5733dc75583d09f5707246a8c06b01e923ee6a888fa9d27075455a4e7f8c2210143d84e239c46090c6fe4e7b9c32090c6fa4e699c2212947044e599bda0ae47454d559aba12846aa4e559c1a37824c2c1c703920f44045808f004e26144d4895f03ee270a4c2c9851c9307544b8498583d62612444c889112e07aca324e2180e64ad2706c52b0a5239a2702cdcf04ae3a2a6f0c5f90bde179c2fa8d5924c2149c6aa4d8f9aba09146a24d8b9aba18dc7394d5183b2079c55a4d31838e4c3a693c3e107ce0f043c283969a47348c6ec825d1bd9348e121824b1c2134863c887bc9a0f09646ee4cd79be2091c71b4075809e002c671807519a201ac68383d907d6335c15393552901335e683804f00ea3344036806b19be01a467183eb07c2348467f82db05663eac66b4d219a0e013c03a8cd100d6337c671824119ce345e00c801b0d2a4d02683c04f00ea33446718d1719ed335e66b8cdf19de17bc1f083e70bea341c1cb85af0b320dac6274d1780d6091466f4075809e01d46778071020d34463de86e09a1f1a7c98d4119a40633da03ac04f00ea01bc0834075890a036c671804f07d60f8466f82d900ea0ac466780bb02622a940e581d519aa06d45464107839e335a05dc04f0176346c08680fb19c601846a440bb8232044c0838ccf00c2343a027c003009e01640f980ba933b076c4ce4c8792662b060ec8946947717442b248fba8d22b6a267c6490c96009a245cdcf0a6235020f9c679007e133c47d40bb83e602ec51d848a94a7136404c448b809e2b0401d803d091607cc02c80bb04a234546b88c87009e02ec08981cb07a2022c5294c87a8fe49c46434ac1891602ec0e481c7004e192422f81f300b2013c26c824504b61fbc04b83d1190e0864688849d1bc22b047134d119bca2b047154c8784a2345c24e8dc295830ebc445448b809e2b044fc848a958307cc05d8a3b83fe0804a3f448b83e634ac02c804f0176000c245947b1aba28ec56083eb038e0f840e4867b007a08643f7802705e60c144ce89ad05b247ac4454ac1a8fe371c350824d039e38cc8ac8da694a7013c05d83eb038e0f640e4893305fa009c551803d054128ee0e58d83007627f60df84d9012d122e0f9804f0176000c2458a3b07d60f8416f89fc94770164a3d804e93fb07cc7458059009e51ac95a8d5d0a623982245ce8b1c9a0fac0e383e10bce17d40e48ded05b60acca3f82410cf600f410c8e33004e11441a78e8f0b26360c2bc89fc83e7016402780bb00060fac1ec85ef07c219bc26d86b10d2a1a6c34b87ef05b61f5c01e946b0542522c1f583e105b60bf460486eb1b9e08e46fa40b98fce113a02cc04f000617e42f38059040227e428c80b90d4207cc51d8e730916222a51dc04f00b207cc05c86a10176000c4458a3b0cf600f410c825b076238ba51dc1f30176094406948d18942129c72141f381761c5c00180590bf2179c027820113f2146405c86a11116122c2bb80bb03e60fac0e383d90392393427888d108be009c01e803b0542371c6c1827d1a2123466ae86378a523982245c6a10d6a17bc1f0848a83e7016405c86a100061ad42fc85e7009e08044fc85190bde) (ReplayFast.packedGroup 6 0x36b46d1849d07a22944155859694a3368c6d681c90fde08ac04580eb0b2f14c469e4521807a11a202bc0570a42193435a800b0072013c52985968f6b4b4c5284597801600e402785970132048c9298de11c1a1ed22cbc5cd0b2d148602b85210bf200fc2f380390016013c52985191a4f1e5c6c74a53825e294a3dac1cf1ab112ee33784ba8b2f002c01d808b1a5e066c26384d91afa48d46bf85291a75148602b800b0072013c01d803d0bde179c2cb80990f6a349c223938525e208cc697819b1ae613742904d2781324b4c2e688fa94a34a5c54447b58b2e015c01c803d00161ed404c804f088e4e1426381c901d6026426e84d91a4e2942697d2d72591349e1da822e8f6b190c04c8057001600e4027803f062e1ed436d84d925351ed602b803b007a05dc1f083e70f0a1ed41e0822b072d1ed61ec83e70e8e0d7a2cbc057001600e4027803f0bf2179c0978311061a14642cb86430db61e441ec85e70c6f1e5c3de459780ae00ec01e800b02ee0f641f382330b2e19dc1af8d268b2f004400983d90bce0f9c2fa865f0db61cf43de877f0e5d015e0bb85f90bce165c697805711ba18dc04b8d430122361c6d584d30a32133c36f830d012e1fbc26982331b961fbc1198d87099e17e42f385190db6025c24c8091038e0f642f783e71a4e261431a85c10f6a05b41af4dcb88be4c6c6f08e0d09ba016406944cf838e07242674dab8622111c6c784d32535363e1ec85e70dc21b7c33b87bc9b0f071c0e486570cb2009a31bc63700ae23742cb806700ca34bc93d8a5194a2016467dcd870a5233ec6f24d879aba08fc6a24a518bde17e42f385f501a6294497b463780ce019402b88dd1a5e165c2fc85ef0bce17d404287990c6e034c97b8dc71aab12841e8463780b20f446aa8637050308fc2508de480b337a411f8e7280af34bc02b80650f32148a02bcd2f0b2e025c0488059023e015c26e852280af1fbc0bb83eb038e17bc1f085f5039208049928233004e0b7c22f86570b5e016c140825100ae362a291d47f1c22148c6ec4d2f8b2e0fac1f0867b043211a410b834f053e02ec027806100ca0b643cc8d871b1e3d9c697819b1ae9363e959804e9b0f363c6a44d618d3a1bf2697d295033609146b9459783e6294c095812f009e021403280670b2e19ec10c834f1a5d165e1ec85e7257a165c33786b10f1e1e5432687bd0db9165ea3f83d11c2237642cb849d19f534be529812b025e013c0338085024a07cc2f385f508a2164c0bb85ef0bea34bc3c285ae9a5f175431981cf1ad533ee730823f1b85165e6e0823f1c9914866c1823f1ae111a614b94308007165c73b80030a4211a46e580030b2e39dc26b934088d3000c2cb8e7708d2135c74344698006165c73b84690a43136467d44698006165c73b8469097e3992234c6ab2246097412f8e151c6e51cc6c384691d3614c47d58d6088d311a472891f10d420b3c0378231070a36ac1b18009027e067498344698006165c2658e768007000c00584691ca20f442908df11d3e358403680611a5d3a7e2908df107a211a472880030016073c6d5806300e234be67d8e65094a3a1c9888f0510d619cca344cd78f320d6a290c3d108d23944001807300ca399467d84a51d0e19cc9a6446987a2000c005801b08d233ec255849f1d0e399474f8df11e0a1a6493a4469800601840318d61039e36aa001c3d907ce14847438cd71a5e000c7518e5108d248d46b083d1095633ec01d803d262a361c6e58e3706ae072c07d8337154d11a600192351d4639440018cd71a5e148474383eb038e0f640e483d1093a12ac7328cfb08be49e40138469055235841008df107d60f8474d82e3057224ec4cd80b113a93a8e7bf8cfb00063a8c04a4f7f80063dfc91a8d609eff07240e3845d1d46009c1008df10006335c69785211d0e0fac1f080db01f2484c2528e6524f23a6c17182b912753a8e0e481c724c6372c2908e87007e095c67d400399ae000c2908e870b2e39dc0e381c9025e33ec1e884ab1ca2498c12b8dca912719f44494cd78a423a1c2cb8e7707d6071c1ec81c919ae04ac0968cfb07a212ac7289263008a143c7514cd78a423a1c2cb8e7719ae39447bf803919f6496e25583d09eff14847438f7f1cca117c0e381c91d3e009c9388df09eff14847438f7f07a1335e0228cd69eff165c73b84a5093a33ec728803919af143c96745218b2e39dc66b8cfb24b639940e48f7f00063a9c72886730a421a5474d85311ac2049c0764f7f8b2e39dc66b8cfb24b613347288ea71cc93c1611e8dca9d4f127c1e84cd78bf2179c4838003025e3dfc28f8560920f04ac407c0390129165e4838d61261e165c4078d2f008a335c25e80672551335e67d8cd7120e4c8274fc1c70392080403980268b2f241c6b0930f0b2e14ec2f385f90a2e203c6978e9f1d4e335c67d4ea787d60f640e4803902523a8e15180d699af165c66b8dca9d3f14ec2f385f90a2e165c6e5880f1a5e4b3c01c8cfb19af08f412b8df1263a3a1a483c5971b96203c697853b0bf2179c0e48cd71c2a048474f806d120e03ac28b82cd259e37c401c823d19f53a7e66b8e15101e34bc09093131d463992483c80f1a5e011466b8e150242072403680eb0fde0b4c74d89070e163a1a66bc5971b96203c697853b07d60f6417282a319ae047ca384cd78bf2))))) (q (q (q (ReplayFast.packedGroup 6 0x14c447dcd5d04ae3502468c6a1059e4c6a343ce6104ae370a25dc059024e015c66884bb19ee1a1c25f855919de234466d823f19be23ec16788fc91f7015c677853119fe1a8498d48d180ae19ec14b932711f91a1e02b84bb19ee132635683d08977015c1ec85e70cde1e6426b86b10f1a339c1e884bb0f2619343de88d1052e1b7218cc8fb13f10a064fd8107820e094c1238db4820f377411e8dbc80b3132426b810714a60c64005806b00de11a402c82570501016602c8d5c8633294c08384c9097e135c34391f10632122e24582570a4524e671982571b79017e12f805e8633132c1ec83e107ce19ec2348297008e24e410a8a510631294e08384c90996135c51f8469052e011c18c8a53001624e2529c4d7147e19ec10a83d907c20f9c528c35b0f12113251fca3f1bda08f46e34a3f8496095c6da49f99c66092c6ee4939852e0c6433d821508d2010c02385f9038e0f642f3946d075a0ee4223818d0f7a35bc37092491a5d041e26484cb09ae015c0e385e70bea33dc675810719be092411f8ce719b619ec234829728e651b4021800b042a0c6466a85931a06333c1d683b9039615e40c6929315f5041e2648057127201ac037810719a124e625f8cef0d0e47c466888fd8a6233fa264c4c911fa24e249eccdf047e336a49cc3d10976015c3568cf691fb132447e893890430f841f3839904be091c6f686a7267201cc41089d7092924e61e886ad07a212ec1f583e11c9a4c246f6823d1b8e11a414b800b062a34dc91a82e289930f4402b8939127a27e447e84c9265e095c3cc8a3b9cc2127c72649f987a224e402b8ce70f3223f408c493d80ae19ec23482970096085418c893d28ea046249ec3bb265d24e61ec83e10732234414b831926c6113247dc25f048e37b2468c0570556017c4fd8acd0a1a132411d825319bd1326a3b8cda8557095412f8cda80bf33dc1298dc680af017c29082ab09920f4447d820100ca27e44fd80570d4e234202bc05f0a42015c47d806509920f444fd820113f20aac445893d11a323440978a3b0131234649c825511a2034a49cc9391ce524f603283e107ce347a47dc2ab00be148402b8a5114a623ec3c98dfc91f7017c29082ab00ae2944529823b0f263752264c2ab00be148402b84c914a2137452944c9898e017c155852100ae1322343c1c9059a03aa291cd5d1cc214c4745448b8bf217bc2f385f509164bda264d36100ca080426e84d91f56132434388fb0a464b5c2de805b04aa35740848e7291f7136426e85b500b609546c54523838e072429180270076023469781a91caa35fa291c93303b62552264c0650932132449e852311f524f60328201038e072496989df011a009a264c4d909ba16d402d8e5504aa39ca155c05f00ae0aac9b08e3b099233ec1e884c71c5624f42938e2e927b132467d83d1147e131c71593611c7604bc49e831699f7019410089f907c20f9c67d93391a3f492c2d689d6947f131c34393611c7638ac51f893d859a24f251fc06526c238ec0e480eb127b14c46a6468780ca0f64650808b0fde08ca264d3610cde1a6c7d486b11a9a136c2648e0d1c5d0aae02b81c90d0e353403082ab01d906c60d880908d0f015c02f852114a238cc6ee83eb038e0f840e480db0d0e018c51f8d3d0532347c07d8d4305c638ec15c893d154a24ec0e58027007635e26a1c66f09ba4cfa69ec66f07d60f641f0831506320b8c970844c947f04bc7178d43147e34f26a1c12f1c5e0c3463f8d3d8a5638ea51fc129025e19bc99f863d09aa4a6a343c057039e367202fc0570d0e017c0308a3f1b3a073c6a64d159a9a38ac2988e3a947f017c0308065147e35141208d4899f738cc715849d1c4d28fe02f80650d0e073c67d49858cf60a7c10b405f87c2015c1ec8449009e00e402f8097012212642e68523912e261202fc04f0072133c3f7805f038e072451f80270402148c26e86b0947f0f8402b83d90892117c4ef8c87011e0f4468a8487147e16e444bc8971a7707640f389c6947f26fc0ec8a3e9a2b015c68a8e2a8d0f0f8402b83d90892071c0e48063009e00e402f8d3b0a46080401381b900c6071c0c780970d0e16d40f081df148d34ee031804f007206e426e80969a2b17e42f785e70bea3824027824d00be4bda67dcd97048208ec6cc85211b29294e6e3823b1bd929465288255049236d2528cdbd047e377202bc1c300ad277e0eb81e3135922264a8859783ae270a155c11f0246013a140cd95039e350202cc1cf1b4d015e02b805905560184032806700c6365c6cc8d3d1b46091414042ab80b2015c0278039012e1fbc02f84dd0a4645646ca8d9904a2369a02fc29f13bd016602b81c70a4201646ca8063031e06341c18d431b6a34543cc8dc714a6034c6bd85950bf217bc2f385f525ee128402f88e3261a370202cc05900ae0184032806700c634f46cb8da3047e0a066d38d170a6236b202cc52100ae17e42f38d430f320aac2cb8a51070634ec471828109b216d428c8059111248d467d48898932022c6c384cf0dbe0c444448984850302641e8812f00b20a0449cc9391cc134ee02b8799055635ec528c5ef0bea369c11f8d97264a4cd42d74597838e17bc2fa818d1b4e08fc6cb9325267216ba155c1c7031e369c11f8d9726c236b49258da3055608bc1668596855708044fc8d9f26c2) (ReplayFast.packedGroup 6 0x49fa679c60d0c222f92447c767111d33be190802699d710348f7921d0646197a673c2db19b60b7a671d21d1f620fc266fc04326a9336e035888a81df11dc32f802101dd05861f8921d04e6197a003c00702c1120e022848299ab01941174cd184de103402b920d05410d1e1a383f0999f0fe45664cbb8dee197a642c0b50a83150427d4b9980864c02566c6c517312a9e32f8a5304560e3a529c7630ed6197a29ac41f0a69294620293a0947f136c9a6477583ba1dd20bcc3ff02f127e620594468ebf1d7c901498588424dca468c40f11a120460338810918701c46bd48678c12230a236c40b10cd00d601a846c8c73012431c48d588be321202ec05d11a9060e02581829227102c65d490b80e6242a412c04b12251ca62168729104a1f4a49cc82f0a260a82484c62108621f4a47ec769072123ee27186070bb923463a387ba81430b6c16f80a127692086206939106b1205e36c845287931d9448443758cee1ce21b9c37507920dca408c4c3120d1f2e3e5881104ba092c7da48119f7a090c7db47cb9d863b141228ec88417071c0e4820a8f071a7c37c477583aa078455a475f894a12ac72146878a1a1b6a31dc06901e918de0ec8cac898b27fc0ed899a896f032c36d448b80da48d223bc01b258911a60ed8af486a30d445478153154d0d460ac81571511082e0ff8043004d02ee005923480eb19949504059896e143441740578006016410580571a4601d418c804f00e6082c02b80750cf60c64027800b042e09ec234821906a20d3c691806b00de013400d80bb08ee09746c18d2b1b4e3574016819d013a398433d83d90bce0f9c2fa85310a523a2c73986b50d424ae439787cb0f7a1b6c276850d017a18ec40b93de88ef082c02b8d2300ea0c64027806b0cf6002c10b827b08d208641a8834f00de013400d80bb07b2179c1f385f51cd238246a48d751a36366404e8531005a067470c80810d6a1a8495c88110e5e1f2c40b87bd20a602f203ac0751c22095c6dc407584ba526202bc20b00ae01d46718cf706324262234c46904be09747004469a4ca3842105c66f041607fc18c804f0036122c34b932b04160c6402b8075098a11a470c82591c7511a602b820b063201d4262804f08d201cc23b806b0a6218da23bc4771c1118de6a682591a9113163c1848b8916015c105831900ea013c037807100d211a468b8e7b098a14c470482431bc913166a482431a89122e245820b0632015c03a869b08d21e54711448b84160c64027800b0cde086402b807509161e5468b83b11c460fac1f0806b05be08c2245c66f04160c64027800b0432006c02b807503fe0fac1f083e70bea0e44234806b04620b7c35a865f0e7e1cba234c4691a0e3762234c243048e380218cc0431309082e02b820b19c6336c02b824d28e9082e1058db929264932105c253049e082a140d4811bb251e46dc405f809611a202cc00300ae0f641f3828100be19ec2348297008e08541ad878d05563eac02c42ab863233dc66f824919cd01662fc80590bce017c234804b00861464005828100ae47c41558821098a122c717825f1ce5131671d825f1d15122e2958d5d04be3532155c2970ebe1b8202fc28100b2015c0838fab00be33cc6688ce7055633dc4fd84c50a5233ba02fc05900ae0a040838fab00be24e46a68e2f13f613142948e2a80bf016402b8281020e3eac2fc85ef0bce17d4129805f01a627ec26292f711a2482a083c10719b6337c11d8ce68503016402b82810c6e1e6424546378bf20f642f3867b08d20a5c021946d009614647ce8d10891712fc7d5848b23e2208470288fb0a561dd2245c4bf00e6122c6798cef0a523342245c8fb0d0e14a43ba42818502002c234805900ae1e6425f807300d6234424586368eeb034c12b8e728c6f395467944bb9baa08f46fe428180b2071c1ec85e703921dd41408469052e498ca3684bb0c6e1b82140c79905011fbe07a81328503016402b84bf11fa08cc71087ef00ae12fc7d581330502011426f48fd8f2e23f249ec0491a610a0602b8513050123f602b84bf00b23eac10081c7039223f422e8027008a04ca47ec057097e080402c81c7039223f4013845f09be0a0247ec30d00b20f642f384bb1a421b82410ccf319a214ac67f477580b2015c32186450cf219bc33d84cf0976208425fca3f127a33da25dc5f90bce032428c428193f23aaa02cc05700b212ec47e828109ae156425f805f147e24e43ba86430c8a2086119830d1a4d1dd647e828109ae12ec25f8a3f00ae017c49c80590ab20f642f38775061a08cc32685230db51dd614084d7097612fc02b805f127201642ac83d90bce1b84291c7910c6d12fe02c82810ab212fc26b84bb024e0f642f3867b052e4c9c370852328da18da291cd1504be148a140c8fd09760164093812d050219ec2348297008e20843cc878d0ee91ff63fe933c90430f4435683d10392071c93183eb07c2179c2fa8e4d1a56360c6ae8d37093e072c73088211c6651b498485931d1e3964171857917390a0647e84bb00b2049c1408a3f23e238142648d5d261214c434349f987a227e412b84ab1b8127e61e88a3f1c9a4c2424f868685030a0425d48fd8976002c2348c1111fa27e4140c799050127e651f807307a21a1c24f84a51c9923f625d8059001611a409384d7097e28fc34388d11c0a)) (q (ReplayFast.packedGroup 6 0xe74020932905323e1407d82bf10aa249c3a485bf197d3e167c293d11f154ca68c193d1220501061df89f907ba026c6f483df0816186c9c2881725e61b0c3dd804122120d561178cd500de0712020c355055249cc0209328a8e7045496b8fab25ae0efc07b8315013551c6491856910dd35be6b78438822b0454a34546d8ba60f42a35c3a1178525e61048978a8d3078c0eb8bd0a89323844c24115822a500e1df92d6822b0454204844d0852026c1729385284a4834376821f01ba322c8ffd1ff057d4ee63a593b8822b4b5c1df8115279b075c5fc4115822a20d60eb8b8c822b4b5c41a8115085650dc905411581360b9408a520d83ae2f0a41ac8350d8e026c172832b04124f34a01839d178504562018115284920d696b8429286e20d4905c1d7176520d696b92f307aa10a404d82e50412500c363920d051203ec90588352659482e9058922a88f248c902542583ae2e829fcc265252d49c66ea88809eff06049384e2f9efe23b208ac6ed0d8e38bc42388eb2812045438e53eb88421d229f3c40927354c860a89320a7bf4db43df86e5104a4d9477d53d5a89211329e6d1870f7e43029e5d36d0f7e1eea42fc85f04c62134143474588521d12988c40b08524c429dac6ed274309949ce53958816186a9c8c87923ea3e729c5c3f90f611cb6351872ca423055c908537384ca0fec3fc4d73863a0e7c6b947b387fe1eca9b7d1fb0f5a0cce46387f906660a1a9a6c26508061e7446387f9065a348a660ccfb19821b2461f4cfb8d8a33ea40bc411102d11ce2088472a68310441f84d6189ca358299ec2a10d6a399633d86da81d7007c00c80ea85770f3418d8e6505750dc61cf8370a66b0c9c1c74341863a0d02997c42f245d32fe65f80b317e54cae32986590df14ca600e80d0a64b0e7c19f532182ae2fb298ec3ff15994c463f38745876a112a30dc61b0e894c3e37586ef18e14c361928390a60f102422753018a9614ca97bc4990ac91b4e30e86d2a5db1b0ca1d52e1843a0b62369c6d3259f1d0c3dc409f8c3a114c3de86cd0da6027a962c6990cbd4af63778536a56b0f541c848df91be31442108c70a56710c43b487e10fa547ce21487e10ed247ca954c21d01b60b6294dc5cb195d4a5e20e86ed1f0149ee16c821d06d949c621093d4a4cb19ec161526384520b62926c32507e1492e137921b24930a8c02192138cea086211ac2c5046920d641a920ba3f6482a906c84d1232482e43392038b962fb2161c03d04310afe16183cb057d479633a82a499b71a6c66d43438c2205641a147d7955a4f443eb50d180964342415c82b10ba0cfa891d12318f20e9464e5123873a0e846415099873a4422829c01f002203427ddc40f27153ede3a3861d1e953ed6021804106ad3ec620783bb28893eae21589f89f3b106c56f4f8787ee0a1a65dc6f519753dfe463828a9edf002c0b64f4b881e390c3e04f059c861eea77fc0210026033a0e8c03903a13bee30c851f0be2164a764ce8f007a0d5a6a6cd4d193a0e8c5a84ec58c124faa761c2491e393ae633a867106b93aae33b86dc9d47080c10082da9d3f23bc38c4e9b8c461f5a747c3571caa085a553c67b0db91d263aa87c88e7f0c7c3a4873f154d1d763d3875c9d171bac2a5891e9d0f193436e4e7ba3ea322a73bce7300de0b62739c2df05b21a844454dc78c3a1d6620787470eb136f66de8dc701f204147c34e69843e4012732c21d0719398672a91e506ad058e39881629c6f50149768e369cb310c4a124e5586ae19fc1ad4e5188060a2c97687b29c9b0d641f8820704c60a1a721c3590cf633fa71bc0b50d960a22719c67b246538be21293cc850b09941424e2b80c202426cfc42d1b3d0b0621282c091bf10742128ca8905b20b442688de9c4f095487a4e239e263bfc12a8f149c3307142df81969c2b0bdc21293b29bfb37f485593cb1e4d37f66fe824b04ae424a708c5d319553836030806505b138262df8cb09c0b06249fc4e019e5e43f411e90b49bfb3c0411f8f109be3194432b86f89bdb1a8437d4de9881a1d1c468829706b1379612c825d048644026f0c75502fe3bea6eec49d1e95376618f838c9bab24446e5d1f51309371e7628f6f02223eea6e1cdc119d2096c67c4dc199ca380c12f8e129b7b3b1475c80ff1e4936d6031818c9b5b0f941504dab8072024a6aecd5d1e39369e7208e9904aa375a6d1ce411d32097c6864d9f8fc211326cec56f0bf50d261a483f09b2f442478e82532141363e18f8769071d362e3628cac9b0701bc8f84821841e20826bfd3d1155a1f426bdc2df05b21a846bcc065111533ae2198cea9ae705ec1b84d6f90f247d49ca4d5d9e1e08fc7b14d45863e34ac43987a51a89356615d83cd06d935361d583a11685352619083589a8b0c7c439842f0f4e2a9a6a1c74b02d20d72675c6f70dea33aa6a0c7d90ed206543de4163840e0d620afc0b1051100060b1800102bd34f62f085f10a3d34de1028cee9a63177c9f34d2b881a083c3a483589a4f018404a4d238d8e09941434d21841e1d241ae4d1f838e0c848f74d1b841a059c1ae4c85a80a4dbc6424d178e461ff268ac06f0465321630686cb19093446321933299c70f941eb83eb19c5341e0c08b70994f2d0c0be8ca69a0718243d847fd8ffa00d267fc35906b6011c10b4cfb8d8e30c267bc3230e7e) (q (ReplayFast.packedGroup 6 0x16aa4ebd33913ae242aa80c7131cf153fe7488e4f1d2a361439194c4a9fb1c5c70554978f4e1e9422f9496a9f71e8c37c4103a37a163408154f98f4e1e8c98154f78e2e1c2c70d51cf808e473a343c7a70f421c5c3898cf50d0e33f2a7ac04b07da0f6ca7a47038f4e1e8c38154f5a16e304415354f39d2a1dfc74c54d7a99a384c34f8e8d29e634b414f94d6a9e7533434f8e8d1c260fb41ed80ad054e0164a78c70f1ce953be3c98e70a58b1e9c3d2845f25894b7e021829502424b7a689c2d301e500b6015802d1a2553b608191bca9d713d495046a38f4e1e8435154e98f4e1e0e3d18782a9cf1e9c3d0870519fa1a8e14b8aa68b571a8c2d58770a9cb12942558e46a9c712941e854df86d61664a6f54e19cba127c68654df8566313a31cc6810c712aee55d946915b6076455a490f88d2243ca6ec1df03aa2f42a6dce0f0e1a39f2a6cd4d90942129c72354d99cbe12747254c4b9c2637bc1f683e305b63a341598e131c6a0f6c1f18449086e312aa6bc7091d11535626383d0a9a716b498b54d189860f42381c69f0e05533e74a877d1d3153363d387a503fe1174340865ea9971c3473554c99cc6393c24f8cf8a953102ca544f1180ca3c42a63c16d286e05ca571c6c90d8e2b8aa62c33b0ff933ae3d18ceaa7fb103c30b93fca66f018c01d93369b2f365c123823b1e1d530e11d90fca9830a540c154bf852a337aa5ec42b16b94c4e0919312a97708241d490a2a97313d41418c0ea96f11349cd842d0ee1203ea4c880ea96b04a428d54b3a9663c2479c823b1e2d52cea598253048e4272a59d0bd047a440aa58c065046552be8c390eb04764492a56c12f01353dbe00b8f6ea957522ca1b47bb88161eeaa54c7e90f79529e20587e9089d50ee3f3943aa91b1d1ca4654a585fe10e2789cabb0c0a17fc5588f13272b1f9c9ca46cd88661f4234cc699091d130636684c0a5b71e7c13292db24094f1643387372789528e035926ca943109c0e95495a92a12ac2529134a41308c411786432411527e10982150016190c4454d8f8762363a41bc411106d51ce20f947283a304a40e84cf38c0633caa0ac3eb00ae1b0c1ec82a6a73b10749ce4ea385e65052050cea30141246e1fc891a9f0310847c0541d87f65072a4ec25104724452a3bc1db03c2258a410c67110413aee2d6949a9d6b100c3d74d4383ce51da0c3c5d30b7e125208ec3bd1a85005600a800b01ad042e0b281868207162c1ad40fd9b7a040c07e810b1d75045e08e81171d69526e0388494a933005400580cea92f1a9c32f44838a2a120aa4ad139093e450aa49c7b123f6106c43d8438a91f3c9c790849d1e45523620787c0a9170f741e98358a90f05140b6548583fe52126e1cdfd068e384c672824b1bb537066e18dc0a90701aca4152c7880e4b1a789c6030c0a2ada6f2c6271e25370e6e1825904ba38d26eccde51bb1521610182a28adb1b0c02b41878ada061a610cc2108ce3092a41d4351ff60b2aa40c6710cea0d623e2c67309010dde21087c506ed51fe30286010bfe2f82789d2d70eea076c5444741881e1d043e04de59bca51fc122825b1e2551fe6f28f1504823cda6cec32107d20c8c6ce547b8192009aa3cc31f08620e329c0c67b2515061e19081868b1316249c04161881a0582a3bc1db1351519e30186050bfe2fba99ac1e703b62f2a234c1e703c211a285dc67908f5120e33c8482a1370c841af476d88621db499a4f9f80ce3c4601e8094869b00f46934347869a0d1a783c7a3063e3e7a711cf0721363c4411f82571c45426e783825f0492388a788cf0304964252783cf071e2208ec1298e229e23440411e8f369e0f42ec84d82471e0d37666ec90ef21ea097c7884dd99bb23c9c1248f1e9bb3092c123912c99df193c2b74c0180d201ac6ec4abb83ca079ca33430386062aea564d21d19de0fc255ec06702712aee55e8c0105f62b22181c30315752a4e31381ef03c2079c5494abb85de0be455d54078d96100ca034abd85e22af2a3ac017001605caa39c18103a5212642492049d3f3a7c49353b588420bf41fd879f276950ce17e86ed286550b610482fd1fed500e3638b3ea79b073c1b6537d8dda1004a16533380b604ca15dc1d302ee0aea976c5e725da015a994c20905fa42d2983c1d516294b6636480b7051148ce902920da4462b32905cb7903aa2fea80dd2230f61401e18e93729ff308248254fcba0be1efc8254ca78cde19dc3cd47498e92329a077c66f246503ae07580ee86cb0d948304d8b890e3f2a683cd8b19651d260bd8d0682f31b140bc4041a8d21d24020842d0812500c2264fc38e6e05647724fa3885a4c1a7c5c00d001603b27c2c03d012137a634a9332997f401c80d823f1ff1237e19483f0906f1b543a187ba8e931d24a344835a6da1efc3dc47498e92010421689f925ad1d26a3492d7008210b4a1b920b279a20d4020842d25ae50dc07b86c704120efc170809b089a0c541ea81d717e6037c3a487d1059e0b4c1c7920d073a3e8c3df8fc28e931d443b4920d063a0e7420f8181106d0106020836f83ae2fea14cc4210eaa1d2496c836e845b06241db847314a6197c1168392822b0ff408a4041808251a208ac60b26f9010608a840b25ae4bcca39938511be4e14a1282f70dda102c979920d102e03dc1df89f901360f746f4920b043e) (ReplayFast.packedGroup 6 0x1236a728cf1093a33b2038c071000a013497b82b4872f1a8c2244303a5ae37947498a9c83df07bc5498a9d15b607ac55a42b5a55a33d42528e5e80e3001402692ad09320ad4252849d19da01c467a42b5800a0134956849919e2397c2558e4700e3060c41783970ab60146188890e809b001424c83ed07b600f402680712426084c86882190cf6014473194d90c720264158c12b025e0a9a028c07121a200f4909804d00c2018c032800509320144158814902560264246849d1c26070c18142b1800a01c4868803d24260144026806100c6019409782b1093a162a158c4991c9e378c98a82491c5101c60268061000a126403882b1056a14840288675267e16ac24d8d5b0a6239f22d5cd530a62395a290c007105d0146a6c8050856b01c400282b50cea1a04a6c8e62856b001415885211cce01c472f803d093217dc2f28217052a147441794d91cc64cfc3838e6a85630014026807107c60fb4030806505b21e8c07982b11cbe355c2958e6a85630f8c1f682d90f4603cc1588d5b0a4e359a158c7a301e614c42948e7c80e301340308063000a12641f683db00e20264095812f05620ad424e85ab0b5e060c0f982a68b5f073c6a945ab9b420e5ea7a8182856b0014026806100ca018c0388499013204bc15883e307da0b6400d87a70f4a17b42f981ff072e36a46cd86750cbe1a5c34a85af0f320ad21cbc2b10f4e1e940ff83971bde351c33a865f0d2a14c46fb439785620f8c1f682d90f4e1e942f683e90be607fc0e78d5f1a9619d432f86970d2a0e5c2d78d6929be359a158cd57039e3692038c3e3009a01840318065003600143d383ed0f4a0fa40ff808300e2355c6f38da50cce398c33a85ab0cbe0b64705869705620e5c736836b01be2b1a333c04d000a18e60328de70492070c7164071809a0194038849d0cce0e6412483db07d2378c0df86388ccf0f6c1f481c3037e38a431cd30506b501c6026806100c601c42c585ab809a020c032806109320fb41ed83e30cea4cfc1718565287a0c5a038c04d07c601842f6806300ca00141f685f305b201c42c586970d2a16bc1de82b51c3614c46a542b587c60fa41cb82b51b5e14c469f42b5856a351c1208d4e856b16ac6ef8dfb1bee16641b382b5189d16ae29882411c79162e6af81cf1b510c0e6f782411c6901c61f183ed009a018403282d90106006c3d387a503fe197c33a820f1c26487c181404d807a001402686490432126404b809508ba01c4097812507b60fa497f81c310861e243c68e990b161274716825b1c15162e22e848d9aa6073c6d0407189320f6c1f494d910861e3402cce6300a3393c24d8e74809b126401e809707b60fa4026807121a1013624c803d012a013400e809707b60fa40ff933b038601449f48e610425014601e8499012e17dc1f68095009a01440e1933b0f4e0f6c2f287a107d202ac28c812302923b2472a86db054d014648381250155013601e849907d217cc0ff8058800b12641f685f707d217cc0ff845f000a014401e8f9f00ce013409481230156016602c8026809b12640028051007a019c04b8f9f08be0fb42fb81ff009a204409280ab004e0524085935282930fb41ed8213043219ec1534059a5fe4cec0a4404d89320134002805100b200f4033809707c60fa424692ff0386275c71482491bc5123624c804d000a014402c94cd0d3e53dca6d4071a60a210a02ccf9f258a0fb41ed8e4f03065334417869f01963a3402c8e13054e07cca784059825e001a002c04d258a12643568e4f105e46f4015805f000e3a2400286670b163a42015d2c529ae060a003c5f70bca017ca60851c800b1ab4962804d1c9e1a0424c84911a5a00aca66869f1d1a016474486b3030607fca4b8def03f617b422f85e50f4e17dc1f7872d1d2a46f42b8882f09da1a0c868832b04f618e42c58d851d221c8c39d88f711fe00143f8880100f6001a002c8f711f21fc440c8005017901460268ced299a1a7c6808499258a33e43858cf5299a1a7c68081830d024b1467c83ed07b6016424894e7054d013622f87a707da17dc3d283ef0bda0f8c2f287a307d207fc22a80510cca12ac2d594970e5a197c341869f1a0a0134038806d00ce123466c839705c6334c6708d091a020dac15c81fb189e315411386f10ea64d0a682c051095607fc2d594970932129c68287a50f4e117c32f869f1a02539c670824519c934160ff845f292e0fb42fb83e90be600f47cf821725fe4cec0a4802727d202ac09181251897383c1228dea90874cec0e1835a8b57014425584990cfe19ec321866508aa0f8c1f4927726ba0134038807300ce33646708cfd1a0a334c34494e91a021acc15c88431a121e141c685aa908707ec391836b0c82210c1134051a58a12640288cf900ce4d74962805119f21264033803d012e3e7c22f87a707da17dc3d283ef0bda0f8c2f283e90be607fca4b872d0cbe085c74a869f25fe4cec0e18da90722052471a8367004e4fa49f98c4aa58b07fc33a92c480a312a422a84991cea54143c887851d223a543358723219636a40289507267237bc1b5869329d2542403692552a16090c709550b824e16dc2b255099abe37bc0fd83ed07c61e8c74682e30572089c62a88410de22252a83c78507c60fa49848396aa0b12648658e3507c60fa44eb9503848e37ba2d5c7a50f46)))) (q (q (ReplayFast.packedGroup 6 0x1c142284035a58a39d434481fb0cca115422f80050f4e17dc3d283ef0bda17940ff872d008e197c7418d810d3e1c8c01a91e91cf902060148e5f258a39d422f87a70f4a07fc33f865f0d3e0ac202ac25b04be09247078cf526c237aa014c0290a2e200402a80811cea044474081491cf202f41a78d290086085c3fe87a325be356c2988451a45639f21a7c0290a2e200402a80811cea04447408149017a39e43d387a308a24d941a78e310492096c6f58e0f0e0a0e5c73e445189ea3a042f287a10be636042c98579185a1b1c65e4149800a0c6433d86e31c1e097412d824519ea38c46f5803d110a011c0a48e831022360205ec02900aa020473a8e79017a0ac63828e7c817b01540148e79010239d405e8d29052a1ff205ec055005239e413d8801010239d433280050f4e0fb41ed87a3015a00cc27a873b054e221c1cb88191bd6092c1248cf51c62206c6ad809d01f602f2088c7a70f460ac470786e31cf21c1473e83971bd6092c12481108563097412d811199ea114471840818052145c33a804d0cea015440080290a2e00143d387a503fe39e40888e7d0d1a1acc158865f0d2e1a6c7418deb0b5e34a466f82951c1e090c67a80810a62356a2d7c1fb0cd2115c39d88830fe21c8c3c68e80856301540148e79022239f440086750a2e1e8c1588b991a5213d43758a68856301540148e79022239f43848e0e82231e9c34a94fa80ab1e9c3d180552476015401485170de2044474482b1069b1c5470942b18f46344c07f411180aa044431c80290a2e1bc43888df30496092467e8e39103616ba088c0290a2e1bc402a83ed07b61e8c1a68111015a0a9c158803d2456085a158c71105610d363d383ed07c61e8c37c80f30d420b62088c5770222204c6ed825d04b633841a68dde9027092c122824919ca380c1a6c061023e070c7c241119a3a091468c40ff8a52357a040c03d023e4b4202ac5270052200428b86f11d3a207c74680550e2a386a02ac6750de23a742778669000a2e6469980330e76221c4468819102603fc6808055022202042948d671f5237dc1238e3d1fbe069c6c640ff8cea2e6469985f70bda17942f992af04f60d3493080ff013a02f21a6c12309ba0d3240fc5270052145c37887111d3920461958d16900300a428b87a70f42204472786751002204472780291c961e9c3d187072476395a371c7a70f4219ec14b86e2903700f40e188dc902300a472585270a52395c6a985771bc6092c1228ced2626381a400c6db1ca51ff63898e0e8ea7399473c473b806653aa378c7a70f4239922d7c5291ac50ac667e825d1c2d00a601480bf09b20ac42d78da280531bc415880290efa38fc12f86611a111bc601485af299d19860028d34856300a43c287971d6500a605f8029056216bc26c87970cc23a3467c8e3529f2540a330c0290f2e136415886610f4e1e8c9818d010d23097c71e466180521e5c26c866119c2097c6ef46618492092c67446398f4e1e8c1cbc2cf1bd900a615885af1d323ab472e83971d5200a43898e2480530e5c75487a3245600a202ec1c30ccd00a60028029173234e427a807511064a7c02e8db30c7219846c18dfe8cc309241258e411a1a04bc94846398f4e1e94009803d257234341258dfe805300a40198217052a34e21cbc665000a1e9c3d083190cf61a8c36d8aa71a723894276827b00664a844438819120635b42bb82451bfd0ac615883970e1a1c1471286a31d51011e0238f96872f0ac43d087a30c661e243f68797072e18e231fc3db07c6112231cc7050e750ac63a886e70b5e121415886a90c86001474c87890f2e38d4a7f8047042e18e435185311abe01ac4fe8dc08c731e5c3d187a10c661fb41ed83e308923a243cb8e350f461e8431987ed1c9e17dc2f283110de20a542b28cf91a5a147c0d6810d0ba613d454b439787b60f8c1cb42b18b5e1e9c3d281ff0c72197c23b82b10c7e1e2474c463f8e0a1e442d786611b8218fc351825f1c71198600984d9012a1c343c4812f1c490ac60ff87a50f4e197c009821908ee16bc1ed83e905621c14330869106b627f431fc63f19f91a46382832b069e00143484661800a1c141958661069e1a4639d870d0d4635dc7038d171c3d19862d780771b821a8c39d42b1802608641958217000a393c74887230ffa36141a789fd19f20ac4744863f8d463702158c6c30bee17943d087a30e123a6470986330fda0c4414a8d2d0a3e043415846398d221d442d78457000a1e84330867b0cfe1cec38286b30e12393c7488e991c261c8c3cb8e3529fe1bc467c802f035a18e4448946d0ea518e6348863f0c711d4e91e889525421b144c5473b8b5e00147448e531d421c343918e171d521e5c71c94c51b12097ca7386f189b206fc333c12f013118e602e85311b52357c03481b525cd16be26b80be8b571c7c73d88ea85632564362894c817f00141e8407187da0f6c158404d8f4e1e8436d400580e200148688499237a21ac05f400580e20014a778071009a1e4ca70458b8bee179435194bf0a3d145e2fb85e50a320c6428b40bf87b60fa43a58cd680e301c402680050932532467c8e630306434441791bd094609ec19584ed0ae239d485b858d1a5a36140168001821a072c0d380bf0002207c40d4071809a001424c848d237a172c002804d091a12648de85c300e1) (ReplayFast.packedGroup 6 0x3a9a088c45f08ba0fa41ed80011ce213bc1af8111037e5384a3641118002375c22e8e5d08c6364c2c9811086bf0d7c0e0835889df117472e800107b60fa4012801309de15c42bc8d9302e20d640008dd70ca2006c27844ef88ba009400d801308c613bc2c985c702d600046eb83db07d20d643cc93451d32095c68644ef8002375c1ed83e90ca2006c2778a1106b213c61d887991d32222c11f8dfe89df00046eb802500260cac19e81711b25134623084631d5e3ac42fd44bd8862363a25cd27d0c51125e0728fe2821b04344ba81d5135904360ef81d912c504060868ebf02023dd2086c10d01f63b3223bc0fb02023af2228cecb021a3dca1cbc30b246d0df645288f286f314c47f0434f8d8a1b1c4f2434d8036004c04b42b387724b1a158c42b25550976a3b87f68293522c93341118af20cf450841038c2a1d3207cc4ab1bb902fe18791ea817b101c2274081906223ea03ac7a30c424852038c37d21b1017e35a86b905bd01763218df880ab01949a2404ba92a523a01ac4030d8e180c3d8403184a200ac12a912a805745cc126914880531354339933e800f0bcc9d940058c2e52a2000c00521a20f6c1f48001000e132c0814007805600a40038e748057000400290d107b60fa4268886b29d9001e014802b000e3a02015c0290f123a12003c001005238c400294cd21a20f6c1f4873106b616341bc80071c1e1c3473e86a1049237aa000c029000a1a0422e87a70f4a000495c802b006239f43828e790e1a017c7074031800a00043d3845d0f4a1a0495c87971d5a00140258c110f2e00ac016c7051d5100ae00294cd00021a6c0148183005653d473a4001805200140c1800129ea00b43cc8e74805b00a40028183000253d46254001800a1e64015803109961e5c000805d1a1900063cc802b006200143408047298200b426591bd0ae220bc276879721a2060c195827b1b26000469c4031800a00a46f5852109a6092c67a402b800a43440c194c10d02011c014832b04f639d46c28d2d09961984018882f237a33e42768571000100a600290d10306012c1ed83e90a7600a401584d3260a1634417852106b6070c04b809900c2032c09b402f897a4d4a015c0050d024a9c014c055000a00a401a802f00e24b14015805f1d1101c600294cd1cce398c02f869b0102382a017c005005201540178e6700be53f2017c53b000a02f40174035800a00a402a94cd19fa33c402f92c50d3e53dc67c402f800a533434f94f6805314ec00280bf0f4e001422e87a50d0200a495c94cd0d3653dc01a4029800a5334340802919ca1a1c3878cf90d2a3402014c0290e2e1c3c03a8005299a1a540174029800a5334868802900e2384a014c695005102fe00383790b8e148205ec4b90a4101d670d82431bed015629d8005017e01543888005017e13441a6407180ee0fb41f783e31b8209746e14055800e5192026ce63006b149c74640298a4e386a002c029000a1a9c24b400580e200a4962804d006a00143888e13005f090c6f7400580e200a4962804d006a00140ff80551c9e37bc017866909de07ec9508883048e38d43c88e9101f23a3405e868f00e903e622f87a70f4a1e8c34f922b0cbd02f66af852b1d1901d6727866908aa01d474686b30fe21c8ca79407585a61c0a02ac05500e300a496280350a76145c0388075005101c63788e888053013401a853b0a2e00a40388e63017a399c3718110817b00a40388e63009a1e9c3d1825d0496382c6f383970e0a39aa038c02929dd0136014804d258a01c470580350a76145c38a86f11ccd01c60268029258a00d429d85170f4e1e8c3718e670e0e02f2026c0350052013473180f90e22399a026c04d00e201d603a80f90f4e1e0c74e40f9806a14ec28b86f080eb1c2c01a4071809a117c01a853b0a2e00143d383ed0f4a0f8c0ff8e891c9e33e418c867b0dc634b4a4b865f1c2613c46f7869f1d1a0b6c15984c718b9013600294d5009901563888034809b00d43888cf8806b00a401a804d0d860ac402a80711cc601d467c40718cea4b1467884db255e4cfc03881491cd5015615880350052015473180f90f2a39c207cc029069e1abc0148e2d009a07fc3d287a70cea197c0099355004a008423b80291c8e09641238e0b1bce162c7d48b99268e355c692830d09ea03e44a6434fa4ea38b434d82471bcd015602a803485630ac401a834f08a200a43308cf08363018c0d8445180ea53a4680434f856200d4014834f1cd6013401487131ce2382c31c8de70f2e0924716434f85620d3ca7487971d590d3e15894e90d210ac601a87050099052601e86e7000a0fb41f18f111a4e379c6ab82e30572037c5654075800a5342026c02900aa391c73386a31c16013473194cb029233c49c0827b06323494019804d1cc61a8c70580050de213b403a88871032240c6ab8577048a379a0a4c04d1cc61a8c088ce0b0f4e1e8c3868e6b260602061218de6809b1a8c70583191a4a19ec3d387a50f4607fc026808119e2043c1218de70d3642a432f85591be225743758e6a817b48ec73540819c1628fc6f382411ce21e547164055800a387201ac7a70f42145c3a980291cbe4b1473a82b1006a38c40148e5f258a015473a40358052397c9628e75006a37ac03987051cfa47c43fe40358052397c0408e811c9600d49628e750f46)) (q (ReplayFast.packedGroup 6 0x192435841118b9a18ac1a681110f1a0f4422f845d091a1d7c90a484381961462416c025002617442e1816c903f1e44002481b8b9a025a396c45d0e591346304856902ae4f12088c11109a1204e127823904a23c52408d0952146090c78147fda1de08fc89647f78246016a3f8c3b321a5198620386608f0742d4872824521411abe7a486af1ea1040e80d8c8a81a31f74922407581a237c43fb853b289e01d408185d10fe21e0c4da47f18a76040c0ea897b0f07153440c46a38fbe18d203ac6570c921b0c36d861500ae01d2068cdf101a21e0c35146af893a3d8a068cdf101a21a8a07dc6570c921abc36f40d181f620443fe8df1085a034432b8649004a004c22e8021298e204c36e87f10c2a18bc06b834f1f1e40dc8ca81cb136a26ec23388198b9a0f423f8c6571be218843d187f09027195c32893990df903ee40887fd01a237c407d93bf0fed03ee32b86490dba3bfc21687a3004a004c230845d298e1a340af862101f6485428f834f000503ee32b86490dba3bfc00d80210c2a18bc1a78f8f206e03b40e58fd301f624ca408c7e11be120060ed89990d8e27321a7c34f13de1b2453347fd9be21a342e1815e8fe3194490a86fd07b24e1a068cdf10d4603446f8844b0f051d7e3af8e968f071744086444b8622112a08cc75f0231034606889331be2195c32886fd0866117c012801b00261fc40af86210fbe396417085d10b9a26944df8963032626cc049807b02fe121c778444b88124e3a068c7830cae37c432886fd0042004c068844b03ae2b023fbc6a31be1112e13784330f46195c324801308120c2c15382a10d861b6c2258cd104311fc63468df08f07195c32886fd1be21fc43c18c868fe3195c32886fd1be207c40af861500ea0f644ef830b271d1e0e204830b271e1a8a3a9c01b002617442e680930ea60f442aa86888ea7252c4a6854d0d111d361e89477011e04e23a2c42b05b20f5c650473ba33646cc24e91c88e5b1a24a318b48823328ec08c470387862b32246c48d29911bc69c387971941112e20587dd08950ac618582b08dc71f9c9cd46d98cae1924230845d1dfe146428d86af8c3a1b72353c1db03ca24ca351c15f0d1b1a34a3b469784f2237a346c6970d1a189c44b842d0fc2327c4fc83110a92076c4e6899911a626d234bc68d0ba6172c31386570ca21924012801b0026196c22e8897085a1f8464f83bf286e531c4fc86b106221d3c3cd86dd0ed2386409794b48d13117c22e86891ea61274348c4a51e811a3e3ec88168d1b16fc34681e5129d1a360f38021003603b42e986270aca174c22f85490d1e1f8451b868d128d1a3e22f8fd72366037c243894a8d1b037c6c5468988be11748c580f9235919a62438532806322a4314402b806200aa30cc431076a1da495a874482bf34ec523815f138d164e29f84e326d1148648c88ef0d5a1c820b4c61902d2164a28bc16b0b2513ee29f84fa84370094009868882bf145c32880250036004c334815f1406086c29083bf076a05ac1198a2b05e639a2290c21b088e1104172815f140619a450c83fd0a2e195c32886490d19086e10d8a7d0fce192432886570a420b9410d8a7d0816057c501866914320ff428b868d804a004c02086fd12aa1bbc188821913d608241328dd11ffe4e740b592f31455148604d821b0fce29f210dc15f140619a410d85210c92004c4f587a90a2e195c01286dd05da1b1c806868982e6172c0b545218c2219a450c83fd0a2e148405681cd106224740eb895501962b3453145218436026c10d815f14061f8454186ed219e1b0c73f92231915086e10d83110a41086e3d4815f0cd2195c32886490036004c22e89eb04361a2405680b1016e255453182330dba1b1c28d812f29651a260af8a0304ca0b94308866914320ff428b882d0399057e0af868901360efc0ea89888d130c3c020895482bf192400986690432286432b86890fce0ed453e90d313d61b7410482fd11021b1c8568919061e21340af89548d1319240098669043228ac3348a19073a1f9c3cb86490cae29f486989eb0dba082436390bc8d0f09941768a508cd3148433487e11506194432b87e714fa09741dd84070036328450182330df6108c17986ed26fa27ac188829321f2087c515466984ba0eec2038649286e14849c3809b07ba104c2168a0305ca0c4454189eb19fe4df43a38a7c8a2f145c12e46658f1a1e4479b4661875a414231cd04d049e4162231c40708c5145e28b88968bdb103c1ad45c7863e10c447e458ba162427c1218f0c8a2f271c28b852183ae255228bc58b14fa271c0a5851714320564290451780261f9c28b45af88c2117436c80cb2471162e4e3814b002610142e58a7102b228641dc840723ee145c50187e10f122a0c1ad842506360f7496d8449062227aa290c5cb14e1145e20383b9286e026c1ee83111d1d13c61ff921710cd13be8cd84f51f21118e18f83ad06b50d7e18f83ad038310a41c64111822248540e0825d0b86117472d8025002605b46c88579137607544c041c188ba044490a8e5b08be39bc1ec83e106be118c0df81c11a16113424f88970b9e0f42231c45d1cb60f641f3846306b636442c983b90af226ec0ec8a3c86bf044490a845d1cb6118c1af8d910b2615e44dd81db0ba229c21afc45d1cb6117c7378025002606fc0b98d0b0b92) (q (ReplayFast.packedGroup 6 0x62e0008cdd04aa33a202cc3e307d201943af81b911c6199c02c402d856a0744016804d26121aac3d387a30c7e18cc2e184f300b237b49538679031518fe1ed805507c611243e842b5805a015402693090f421e8c15a86330c7e1fb20e8c02d009a4c2410086ab07da17dc1ed87a10f460fa42f987fd059a20b403281d1267602ac44186f10fe1220e00988e3007e3e92416c02d009a4c241ed87a10f461bc415a83d08de318cc3f686f10ac91ff602a804d0d561ff46e048018ad218249e247fd87c601541ed8449005a013498486ab00ca1e843d187ed0c66174404b803f0fe301641e847d1805a1e843d187ec8ee300fc23e476d800238b412a8dc48ebf3fec1c8822e8ea700043af87531b7d1d7e0008255049236da3a9c255047e377a25ac4b50d8e1b1460744b599221b2460b404d809a1e4c01643378d3635e207fc19f165a060459a404d80aa01340008dc91c6a0934709404d8002372402a8e35009a094c67c404d80aa03fc02680011b9238d411d8dee809b4d843339309009903fe0dc8055005a1d4c1e8875f1c9e00fc73a80011b9238d41ed83e9037e0d5c6c28337096a398c07f81231a4d12d66d480771c6a0f8c3d087a307d2121486284b51d2a0e4444c889b06ce47d48fd8c7d18f62e9c64587071cfd1d7e6d48e750002372471a83db07c60fa42328059218a06fc74a839106ae36141b38337039e15546af812315a51d4e09793628e9b0b2c9838b8c8a53000412882451b6d0166a6c805889e7384c70784a11c150a0e12882391bdd062e17294f72a0101360268e7480ab1e5c016c02d05063a62016c02d1ce201540008dd704a2095c7128d0d262a04bc6aa8e84805b0154294818b00aa0f440168e85095a3434033803f0386025a016c18b29d23ab401687a70f421c147b68ea8805b1434016418b87a2397402a82831d3212ac2538d0d1d0a070c9858ead0cce062a141c79900a9062e3868e2480ab39040008dd700aa094c68640559c8200046eb8055049a389202ac283025e39040008dd707da17dc1ed85e507d201546d3823b1b260d5c6ff833703a201944fd8d3903163aa4154851f29723972141c0011b4e13cc72080011bae1d340e889fb050513ce72080011bae13cc3a6c23b1bfd13ce74283e307d24d842798e990942129c7388e5d11c6275a279cead1d0a3ea42958d6c80ab00046eb80551c82094c11d8d0d21ba37fa02ac0011bae015471284f31a1a095c294c7991d3113ce0de934500ce199c0308e711d0a14a46b640558002375c12782391a1a01546ff42839d523a140008dd707da17dc1ed85e50a3a34e415484f3050630a2396c013085e09bc18f88731a3e0724a0a8fb5004e300493146d9885a3a6a25cc4b928de1a9e0ec8b8c8d1b004c061947a8d133f9c76b819b1dd919b6009867b0e71082e009820b009d195e00792f88ca3004c3b68cba8c6f4cd431b8be48b5f1b245c644b983b6079c5c142cb83b60784576425d875e4d7a01bc1f90cda00dc9fb415f87ea22f2088c8170f12198a010d4011251004e00980210ba2225a086c26f061a0b7a07dc55300eb12e490240218026043200dc6210f9d004e088815f0d1a006c07d811100ea0d34009825c8037006c088815f0ca216bc46b91f5240a076c4e9401b8222057c07d82cb0622006c010853b0aa603d43a645af8222057c2d786288ca304444ce815e8c931f9c64f45af859603ec088815f0c06181430089b50b5e2732277c7e7102d0b2e08886a702bd009621482ca802703ec03a8651002610ac185826f0fe2339a009c0250036004c0109346869b10ac185922e81f703ec1a64461a08e069c7b543ad8fce2342165c3ad059511766ae823d04ae447a0aec15d08ba09341288239220111763fe823b1c4d0d3e9ea809a8437109496d40fb8ba6086c07d81110ac9086e10d87e708ba086c223801b004a004c010830f268e03ec0978649042e195c32886dd1c4652cc3588559069d086e00d80250026008422e830f268e03ec0978649042e0efc10d842925e60f541c787811c45086e07d845d025e006c012801300420c3c9a38461077e009400d821b1c3111861df80130c92085c088815f0cae52ac3a386dd100252ba22ec45d193d117e21687d088bb1f9c2e980fb0a7604440af845d13c2296c30192990069117632486510d62195c36e811102be1ab4400914f05fa076c4cc40fb869a174c07d434d8222097207dc3d10ca2192407d86b109de1a2207dc34d0db20d3407d811f0ca2192435884ef08bd03ee230845d0a3203ec28d445f80ea117c35691c5235a14c47e844ef8222150c0af448d9d4e3d521a6c649002612341a6821701a50d3632b86490dbe12341a687e70e5a195c32486df091a0d3c3a991c30f2e09548ba434d8026117401091d101ae13bc1a68f908ea7195c32486df0ea51cb63c986570c921b7c246872d0ea70d3c8e8472d8cae192436f878d0f75196e7ad823d22311236088854902bd0d3614189e482231fac08885d10b9a0d34317848d0f321cb2246c5cd0ca2192435885d10b6e009400d818f091a044404d862f0c2a01d494386510cb61e6c3b894b708520f541c68233061e1d4a246c111013620b431786150c2e184c32480130cb61d3c3c68407089a0f7474783110ea504462e885cd069a0444246872d8e5a0f42246c5cd0ca2) (ReplayFast.packedGroup 6 0xa06011842b085210b4209828108061e745178a07063a00d41edc26525450a0632c864b0dba194c01187cd085610a41ed828128c227d21edd41900690a0e1278371004610ac214842d13ce29fc51389ff142a29e418e83ff0435093e1b88731004610ac214842d08260f4c3f393950f7a187412789e714fe289c4ff8a15138629b4530879f063a09941fd875b26fd093e3f381db193e07844af402380460f6c227824f004607c63ca81f0849f008c1ed844883e308040ff81f11c2636ec11f8dda83e308040ff8529050637220c6c81113da1b144f1414f87761122011c203040a008c20583f10bce226c02b402383e2008c20384430b1607c40118443193d008e0a781f1049e23f4101820507e20eec0e181ff11ee006401183b5031a23cc49b827f1ae2066c6ca49379aea066c6cc414f83e224dc1dc814e926f07c44a6844f0fd60efc4a548f78022008c0de816a8b170dc44a341f1849e162c409809b132a194c32587eb13ce252c0f889371269204e10081ff02b9204636386c914c9162e47e809b0d8e27243f581db14f10a063638a2c849f23f4140858b0136101c408820103fe093c3c78dfd10261e0a408c94f193e23dc10081ff102225a4700833d12a9253e0088023193e0dc40b5894f1295255678782432141253e0ff900304fe404a408c81104fe069c7874811834e3cba2c5c44f050323f41008203040a07fc2c5828107e1162e2218407040208140ff815d06e21dec1c7858b28fa26522c5c6c7040207fc50d8a2d04120e74408424f8b16093c87d823d1e5923f602b921d080e23f44a6c44306e2327c4a3c94d128e267a4a6c94b03fe4ca24a5c99513ce07b44b24783840207fc3c14947942a07b44b448fd840207fc197815c81230efc048483f94f21b1c4f3456d8406081420494850ada0fc240dcd43107e270a3a7cd431385093e12782391e3507de3a781f703da26a23a7c9c303d6290a1b8c5d10c96197403e85c30e9e206c008802302e20dc44b4897d131a1cdc10081ff12be3f0c0ac9001047a402240dc0110032206a1b8c0110ba200642e680970ba2170c008802302e216dc1b88799128e12567f38689034606a476843718032194c2e888fd0c96170c008802302e2173424085b7092a08040ff894b03260f4403f8e230f0a22a44a683711412287c6f08a12929b28945398de114d5252e47e820103fe0ed471144b7a90a12dc15049478032008c0c748fd928e075447e49478ba2251c4b849498a764f6a4a3c5d103b2257a499c5cd0ac124b62e686b0921303dc48149078d5a3d7a45ec3f508364e4445e447783ae11464e486c7132907a623b84508383080410281c0822f1d5408b407d8ca60064011865d0ba2170c2db85cd0ade1254484807d07a2241c4c189690022008c0b886170f42257c0ac84871afa07a42a2902c920f17442e185b70b9a242403e83d10032194c24a864b0022120432e80230ade05c430b87a1125a01dc4a38933120e35f40f4492d87a2192c0088481004605c4496894782a6055c4cf492d8032194c24a8011125a025c76d41e98cb2007c0f4492d8032004449680971db124b600c8653092a0044233892d0ab6025c499492d890e297a0f4c62b26d501f62e685d100fa25dc4a481e9135d241e252849f205206b43cc901480fb174401185c30b9a004400c80931212194c2db84950c9612040b8807d06e224fc0f4899e86e301fc0ab83a91db63b6476b849d0f323b7a03ec7e50ba2008c2e189070b9a004400c80931212194c2db84950c9612040b8820103fe25a4496895f00fa056476d8ed91da63b5475b849d04760dc433293d6926724cc4a3902d095240924a3c49f0946409a499cedb1db2126c76e49098b8616dc2e885cd14aa29ac507897d0032194c24a8011004605c40be818f136e05442438fea920f004400f80cf102e414a481c90303b2078c49749039352075c4a148ff89c6423247ec1df135123ee99582e291f31b1c50d48f793b225940a8899491e71b1c4c6437192be02c44b24117863a0dc2087c53f277503f66de80fd022e3b1c0878f7091bf2b8c55f86c5158918fe31f8ef320ce06ac7f6463f8c7e3b740d290188c7f067c0ce8f3485bf0b7c31f82d891bb1e74304886e91a7121c29c44c184ee1302351c6210d451ece0728fdc86670ccc3d9466d84de043418682d9243619b415048a98c421f8c21687d291371b0ca1d429d8c42185c3e981750fa90a46148829d07e1023629f88e6810f02340438026912f1ef42ef85e70fa648741e44891881e1d1c782488d83064e0428d46b5882211cc41b923f0d9e01520bac69d247e1ad40ba48878ed22422442c6952691220e0369254905b146c41280d28ffb15a42ce47f18c2a156c31a40b9881602e23e8c18503121a323b6c6a1059e01c411841618d6e02942754013802605823a0c0130e811d7e0098d368ea7004c564422d802608b204fc013013d1cfe009873e8e73004c65d4729802633aa378c01319c5197e0098d448143004c05043c980260f2231fc0130e710dd6009837489e7004c52943e380261ca215ac01327d1074600993ce8317004c965418780264ae20bac01302e90156009865e804f004c013404d8762499a016c055009a00b43a9405980ce172c0c38643254900b61e881d100aa013498486ab005a01640c584a50ed9)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x8f47b5430988065014365939e840b11746ae90a1049643920d8c5e50bce4872076c6032532219a075c31d0ff1024692f85fa80230244484801081bb10cc3ad40918b2e192c32c809108121b742228441002208040ff8477295d024604881b10b2e192c32c830b0dba004400c801f01ba23f40768201040623ea06ec477000502460d880110cb2194c325865d01d6024406e81e5111208143f18d6b11f9081632c86530df603740eb8205243a1cd46b242058dde359a048c09103ca27fa048c7eb089a079404880408363197432586590ca610ac075842d0852226c21f80110362081406e86ed1fc508160eb899a836308045178a0701ba087c7dc4011836208144a1843b0882111c008409187760dc2008c201002200640ff8091243a179c2f784bb125e342c0ed809525e22542048c201002200646ff8955047a02446864205886a0c220d8c3090b2e25f4222843f036224fc102830b127624d43f0895a926b1964329820103fe1f0c37d86ed126a487471d8df50476373a49ac95d1c7a08ec6fb420592ae196432586dd126a1b1c104800312be48720d8c43f088a165c4ab86590c96080400882030032007c0d886dd126a1b1c00187530383257c71c823b1be506c621f84450cb2194c00882030032007c185893b0fc2256c37d86ed036238ec71e8752836324ec10281ff06ae196432987c30dda1bec4c0821f0476091c4a08f0b036207024c0c2010022080c00c801f1bea37dc3a9497d840225f4203844d113610a4216842b1282256c49d86ed043e449a4bec37112a2076c497497b8fce102c04f49778c3a1f02470c41b15be0c14470475f8fca3e6a1c4c20d0ebd0e1e1c4838707e1011e340804692eb1d8c19383908bbb183427185dc92db002c92a496988fe120428584ff0b0a17ea4b3c03d21ad2596204938692c7071c15a94148b27183436285930f6100ae01580d28cdb10bc13782d904521e84208866d056a071c926466d88221e84217826f282a49ac336494d8c461d9c3ec84330fa52436212894c8e7f0ec439f429180020a4230cc7e10c3103e625380f8910f0bb448641b1807606c22e3c3b10b8d06ce0d991ce87db0f7c1f645098fbe221a0b0c50902c10b0e33a82c28987130c985495f800237324aec0011ba525660008dba92ab00046eb422d803208b24a7c2ed26992536176937c92970fec9fc473f885e1cfa4a3c3e71b3924de20e9432921b100c691465f8762197a481c425240120863378820868f00041a348f983ca51a247bc3bd2771204620f8d728de30ed48f943ed87da1bc225bc7d90c350b8621687e105c10d36192818525d10a763ed829c804720440114309849e250a011c30900460b9447b84b712060d344cd81d7127523de204840d11ed0c26184802291ef0dc440d430991ee23e415682f5061123e647b881b05ca23e440884b691f310341b848f788120b94a4286c300ae23f426284b711f223dc73f891123ea0bdc902895a91fb080c10287a3085a0fc247cc2f712ad23de17b892e86130c244a147cd8f424d021a6c201069a1f343d1932a91e710cc1f8402385ca008c18289dc91371964329842d25a912de32c864b040607fc25b4813863a3dfa1b2c81303b20d923c1c2010f06226c87e823f22a9226e11c8251223d204e72489a8902313143eac74f103513163f384c48adb15b401144c588161e841018205098a4bb41f844c58b2e4e6432c8653085a1bec2148201098a281c517821f0dde449a262c6590ca610b437d820103fe1d3c26286ed05e643b4893915f047610ec8c445978b2e24bc3a781db12a11f36215830b0ad9165e3a781e50b2d0c2618482f713ed1d6e31087d48e9f4ff41b8473593361bb44e7473381ca1bbc29f8fd48c831bb4902821f23fd162e74f8c8a8a531cd43998640870309943778381110111463c2877706b9093e0ec824f06cb077c4af42af81961034154424f886a17443a7407da1fa0d948994023804601f41e98201040a07fc1dd8359121a05720f6c20103fe42d4a61913280fb01f43ce824f004610ac216841306e2162c0f689f113b227544f383ff063a180c10f87af0a5224448fa87f3055e1f1a0f6c58b004610ac216845103da287a228c07d0806162c1b8824f004610ac3ad89f313fe0c74104839d283e11423adc58b043e0b9c294c023040243f421e824f004610ac21686590ca61bec294458b849e008c2158429040207fc4ed8a0913ea0b9c10490b5216210f43c3815c8a53204c376915f0f0e4572228c6031d6901f6011842b085210b403e8a1f13e228bc0f6ca07040207fc173821f0412424a03ec023085607b450286490856259c0f0807d13fd07b6a23879f03d90a0e379828181ca2d6a0f6c0230852104c1b8828103da327c3f389ed200e28b20f6c1ed200e252a140c371143628543f3852883db07b4513424f804610ac214842d049e0a044f68a85143628b49da8a0485030a0c011842d0502114464f81e11321114614082830046114464f842b03c2259a228d20505020a0c2288529993e07844b444518f3a008c2148451193e07b64b681ed13411146491802308260c749b98c9f03c22592140c0230506180c127842b085a0a044f889d913aa0ffc902892323f61ec4221c1db08a10a0632c864b049e1b7432980230f9a0a0c215842d0502287c4f988f928c1) (ReplayFast.packedGroup 6 0x261c4a98c9f05ca0c3c1888a0113d215ee37784232855115622a845b0faa1602258d2051401115e9c8852a837706ec21381bb00f6271422b84590dd61f1c49388070a9214ca0ddc1bb137a27442be82e1135506ee2be89ab0af612c40dd89d10f3e1f543c185ef077e24440bb81810ea2268c214839107aa10a403d89c503ca27e484b893113960c4401a8996837715f44d5842d0af612c40dd81770302268c1d9846d13961e742f7875107220f543f092f2837715f44d5857b09621ad43ce89cb0fba11b40dd8db08afb01ec0f389c48af701ec4e285ff1372172c258c4b112c115c63f680408adb0ec42f64373843e0dca258c07b03c2271203dc5b70ae226f42b884b113a21cd42b6807a8ae315c42db807b096229dc9df8a75250e1b9c39a878b08b6115c22c88dd115614ca2b8c4b10afa15ec2b8817d132515c603d84b10afa15ec0c08a31085205dc3c5860b0fa20ecc979943f07aa2a1c2b883908af71e2c305807b08aa116c22b859d0d6a23043ce88b7150e19642bd457d8f16182c03d845508b6115c9df88a90ea2166c2f788c10f3a22dc32d898f0afa51340ac8a1c8adb4a1c2b688a8896317341e887910cda1e7c3c5860b03aa1f5445a88990e6a01ec22a845b08ae12c43c185ef0afa01dc0bb81810ea2052c2f283bf03891e46336879f0f2217443e047918e6a115c22c8817118a201c3c848178f16182433687d100f6116c22b859b0eaa272c205939b13451f463f5807a8e6b1cd43c5860b0b9a15144d8473580f61fac2db85cd0a8a295c3e8873514b91f462db85cd0a8a295c03d93bf115215c452c47358f3e174439a87c18fa2258239ac79f00f61e2c39a85ef0d6a10a41da939b0ea205dc95a47358f3e115422d8459119a17bc45c87550afa054c4b745e580f61e2c4b0896f02b200944b545718f3a1d442f7407b8e6a01ec2e889728adb1b9c3a887c080f71cd44d5878b0c16054c22a845b0afa22d422c807b14961e74464407b8e6a26ac3c5860b02a611542e68a3508b615f445a87d5149e22ec44e81990ae2513c3ed853b00f6251428493fd0bca156c5118a0d02de15b41cf90148fab116c22c879f11911f460be86b48f83116c22b84590a664b742cd45ef88b6115c2f747918dd614ca3c5c78b0b8626e2336c5b70b9a19b452b478b8ba2170c0ea897e8f071e7c35a475b8fd2205a336c45708b21514336474f89ca015235ac45b08ae1ad20fac1f50b391d0601685fa8e7f1f9440b4739891e4954321800b08fd17be2f790e880f7115422b807b09611cd60ec81df0ba22582396c96d08f90a76219829c8df70bd41fc853f0dde239a36fc53f27251ad62f788c10b391a362f788ab08ae1164375930087c70c341f1466da7da1bac457465f91ba22aa32ec6c51cfd196e2f7879d03aa272a32cc7310009194e20392c08ca3103c3a38d408c9746047b18247223d17e62fc91a3093e46e22fcc4ab094a46422fbcb8d17f250145f245ed863e17b22f7c45908b621ba2f2c7db0c2e1e443c287bd07a646122e7c6170f8115b630b854b259e11ea2a5c50d217514ae1fb94a489e73cbc12390fc898b0eec9ca816e892f0c14899445d88660c3491744438fc2117a21fc7df003510f656f854b244d10ee37591de802300444bd43e3802219b21e4c01112c5021e008808686e300443e84175802205d21b2c0110d690a76008829c856b0044396424f80221a32100c0110ca107fe0088740813f004404f41f780221cfa0f8c0110e7107b6008865e83a300441e441c1802213ca0dec01107c506de00882b4836300440e8405580220152013c011004d008e14882168023004401181bd06c90046008820103fe06c2011c01103fe080401181b182ba1e4c0d84023877a06f401181b6837b06c400881f103ed06de0d8879503da282c0d8878b037a004410081ff1bfa07040db824f067a1dfc1db9093209642cc1b58a20849f004410081ff216243ec11f915283ef06c4008843d0ad906f60d88011040207fc0de87951bf907b61b8843510350706008820103fe3fdc802823f201506c60d8802385fa008a0d8c0110f061e640f6418d8ab204ea00fd2310033006488d823d1eb9006612b823f1e2d004600886590ca6192c10081ff00320c3c18886fd0362070400f820508761b74358845d031a1c1c2ac865b01a507060d886590ca6004400c830f0dfa0c44325812f0246131436e81c123a2477c2958fe08383004409781c10362006418884c5031a04a432586590dba14742f58635088507060088019062213140c68615088506c632c801100320c443258447088a10fc26281b10dba125c09781290382093c90e41c18c96196436e82010bee07dc0e04497840207fc3c98e22849f17e402b81f78a3a063200fc4c500331f5440d824f03ee19643298019003e125c37e89f701ea1f7c1574497849e004418689dd10360b9452484970dce26a41b288e50a8a173c519449783ee514c40d42038d8e080a157c6ef092d080e2a4860323f907de12785ef0bca00444b893ed124647ec0fb874f06e229244d4820303fe101473f8881159a1b0c4ee82af147117be1278d430ba2290a2f2c24f14990b0607282650581165e1de889089771ef430e86de88ef365c88490c1047a3cfa221c443107d117610081ff224a43ac11e8f68887708040ff912721da)) (q (ReplayFast.packedGroup 6 0x2c54364890f15fe183c20080b709f6228c48c940d159a2dda4dec4fb1146246473f49bb816e5024427887709f526e6a178b42936f2d945938b15136b14fc4b649b3990a2dda4d8c3a515e126be1d083a5165926864d0848e935b231c92349ab8fd24e624d4d25324ee2af24d0c88313411f36137842f0f9926960698f5704ae47124d1caf5169a056459749a18d3e4c2416e46a586ea1a9400d459f884a167a059c9a1016a02cc57649a1951202dc545499f8fbe517a4cec5c316991d9e3b3843e928b25149f6499b97ce1b1c5c3499993322eb40ab8be0933305440a98c8c8b3f1bb4751417f930a05fc2cf4997924a20149074995880e4e6a4c9c42d0ed24e6c1da92b4850b0b9c142421184220eb24c8c73724211ad635a8bb102ae2faa4c7c311131922d620e88b4912f10343d187d90e8e234441b86cf112d263620493aa931709d44c4497b87ea0be41048f87079a0cfa2b6c7470ad922d61d188b48b3f1d542cf43ef88161b8a1d8c1ed07de0ec24adc20905fa1b1c8564187830e25ea4a9c7e71f7522de1048286830f11a417084691bca254c2158187061e02e20c3c469116e254c0f0818691e34fc45664187861e076c313895b1602109c2a786c5030e2c7c3a6418780ae102425893a515e2061c1ff88f0931310bc960498781ce03a4013498386360cfa4c0c46727a50ec61d882b492ff0bf4a5d497d85fa456a478c0db11e1254e23482e112a5080e377820292f707844bd495383c2254c4bdc1db15f125ce176897181ca50e24a9c95312df07840ed8aee92db0bb4a05495383c2153c30080e50062254a4b5c4052465258e18880b892c3076c578495f84122cfa4aec1db1601256e0ed8b0286e70e8c1b9495788120c449d246bf8d7e13aa4aac6a11a2909ce36286c9162d08461ee8e42831706dc40b82a7054a09cc0c5821100a91afe35f83f092a7043c401c6eb0dde2caa0ddc3a1037517763ce85dc85830bb416040238cf6008a1a9c71510050d261a9834890db1f6443646538852194a262c3bf0989045e2108116864f1d8c1934659880e196249fd0d304de10ac1859415081224fa1c0c2ed0701225e3ec8896845b20dc1164007884a001a08bc17f022d0ad620682b48f572bbc32e8b288ae71eac27b857311b925460a98c8084070bb41014945880a4832467c6c5188513ce8d891c5093a465a12cc259226644241218f3e84b313cc12c88ce928325040694939905e24e41514889911241b24a1c18b05412506a4e90f3047e452249fc347054124ee33791e488d7177c23546db854e188c36d477fa4920a9a325c64b0efe3cfc1259108926b034c49a82550476445249ad173047e43fa498c30b04de10249e48396925f177c2f5851e9213190c7d748fd8c8e193c35848fba5ca4cfa479d14b1006470c38691ca90071c2438991c48563180c3008b66830f10ac20484fd0562200c916922b0eba061a401c42b04de39cc27e80171005233e1208f1c8c470a9c33d82a08c0b188c3ec8e588bff18142ff8bcc8da3472438291d08d531aa436847fb8ff60314013435186a22ac454c815115a923163d1826f11e52306362938a8da31b5c36880548ff72304013477f8ff6192a357c7890f2e0d6a348c7730efe0d6a1a4c001069103e67a980f90d22462a2fcc5f90d5d23060c5934a871b0c941c647cd864a1f3245dc3b91f621d1c1d68649052e522a45bc6270b7e0c0a45ac21f06d91b669e88aad0db122be10f9098913b0ffc919489b85e6481437691fe912b079402048918a460d3a0b8c017001605c2444c19d20451f062f681e30f8217b40ee85d1169d21c6208861a90db20dc0e846cd83a21b3241fc7d9106e0d9423981f10eca1b323b0c76103e1206e37792ea902f1b543678054901b1bbc0874803a45a0ca2346c64725050d0e18e83428cdb19b42e8868c8f8317b40f187c08fff0efc869466d8bda19b40eb8bf28f8317b40f28cb085670c2c159478b8f161f023fdc25f1d851fd65cf821f17811f5604c8e228fa31b9ca2945298f4a49aa03dc7d100f614a201bc07b006d1f4603d87fe8f8301ec467479180f622523c5c07b0ff51e0e03d87f48d1b1a342f681d715f91cd6903818e8e071c4c74b46b582a2054c64945418d8a18342a0889f114647d448c870315bd1a360ee85ec81c31bbc07088028407100c101466d83ca17b232dc7e12709196621687e110d917b655985ed03b6174457345ef9102203429544578836115a2f6cab303aa2a6a068c42d01a117963f08c9e8b0310ac05c457d8fd64e12258c30b08b70eec96341bb90c6214420a82ef043e356203dc1bb03b601ea22cc311193d11561ba8392864f0c9ca44407b80f617b403d845514de179403d8581150215f43cf81bb08b6116430884b110e224444949205282e22045008a2913d20c3c20493a48afb01ec22a8a6f0376254c2be86110bcb4e5453d457d80f61604540879f0d1911560dd807b08aa17ba258c07b0b021f545404455837601ec2588a1702b2182c2c08a810f3e116c22c845510e21cdc42b8a7b0fce15f2258c07b077e06ec305858115021e7c22d8459080e075c438895312523284258458180f61794522842d0376160453d89f90bdf07544c3458180f616042f6ca450bcb07640dd4581837618443ce845b08b21f8443888570afb06ec03d81d503ae) (q (ReplayFast.packedGroup 6 0x50741a8c57909ed0c9e0ec8b8d136a2e820b3c16502ce009a148c83f0bbe51443e986f510d906f60f89450822739643b4926f076e17a42ef86f70dea0c9c02a8743194e1ee2080c5e10d9e205c3db886d0e5d02ce61380b717a101f6148807d016a0f0c05981bd020211cc362860d06a21b142138e8b022615021a8ca89080a2bda080c61f0202112a0dec0b305c2197a080c5b50ac102ce1e185c3020206f43f584730d8a02cc9c283510aa238540eb8aee86a32a244b58a8c837b04043f5866d0cbe1b7c239862111524acc94686590ad21b141b081bd03ae2bcc33b80df0bba107c41e81d2837b05bc548835109f206f47f7467783022bca27cc16f15222a3c1a88fef0e6e19dc7f840b38dc203540598f9888e72a7c0eb8b00820304041e1ca9703ae2be2080d39512261b0c3f48005277e102c32f87470dc605bc35293850dbe11cc29f80f101e61bac38e94a701360f7c3c783c309f202b41509265241204047b387ca8e3b244c00282970c5617343c6809913491b7e54c81d715f51a963f480d5016611cc29f862b1f21197e550859383ae2c0a27cc5690c0e1e7c47f444b8c2e1fa431a40b5852216dc05a443b880a040a139c1cf210503fe202840315d902d603e829101fe09cc18884090fd64e1421d87c301e61bac05a915f05e62c8221dc7eb0136185c29143c395fa2c9459a89b316d502d637584271916248c8fd80b50f550ba61ff840515e109ce07f807d052217341e88273161e1bac2a282fd0d5a16aa139c7eb0b9a0ba43708273078610ac1879387134202f404d83f307320ed40c8843b16262c1c4098b08887710ec3068af688772dcc5a2848705fa060482d43c384e61f0c079843a85d3102c4d58913272a1b8c9fe86c30dd60ba45898b0505022c22174c54d12da2bbc58d84f9164503fe03e829101fe1024225831116ea1fac2e68957271a4e1422783d103222d1c59583df03021ab4179821f20ba41544fd877e81ff01f414885cd07a203fc5b18b69161e121c9df88a90cb21b845b385c3272e2be4599816f0d8e2d840ac903081ff17341e880ff16ea2c64174854d0d8a121c4b687a905fa2cac370830f1342451207fc5cd07a24efc94388a90cb21b8437385c3272e05bc2c9879d0c1a03fc29d82730cbe1a941e1871d0dbe2c4a1e1cb6b09f64b8c1e1471d8c1a1e748088b350dbf15a447f46a5816e072c58984872061197e57e8afb078615a4271865e81ff18842e193bf01fd164e5808b1716de2ce429f827309f103fe454865925660d843bb878502de153413991752106473481b833b01fd0ba658c8b7b135614fc4b68b2a81030994174869c80fb0a4403e808088e7185c38e433589c61bac36f407d80fa1ed214ec3f90b2501f603e829d16961b14306879d0a7e138c2e18b4d0b9a0f442db846720862d3a14ec07d066a0fe4566891123ea0a740ec8f9d16050a763ef85c30d8a18340ec8afb09c61bec1b2891b28be15a457e41b183b22bc203ec07d16962d4c0d88b55084e2bd4271853f0dd64e4c06d81cf01ca2c741f187e527fa16dc4388b2f02de06445a681591fe506c657a860f0822185c0d8944f0fb60a7459e853b0aba48fc58e83d10d86039427186ef0a6a14dc5a788ab0b6222844c08b4c80fb197419a807d0fca16dc43881d916062bf457d879f09c63e74303947080fb104430b944f0fb60a743de889306ca0bd403e436583b22bba03ec1b111ea104430b87db247e513c2ae83d10f7a0a742db836508e6148c3bb878d03221a9421f807d1a1e04bc2fc48f583b22bca38ec7e5126618d2040c0810e391f46376810281030a4404087d113062c745859405122247d492093ed16aa514c2e686e70b6e23d41e847d181020a444c1860d118224448fa83f903b22bbc57682ff0a7e3e7447387d1160526761fc9232930718343d482730df62c2c20189bb15e90206040871d96960cd60ec8af881031ed4148833501022d4c58b82730cd30bfca2a408185220cd43cf866916164ff42db8b2f15ea2d3c040899c8cd307645769457066b19a419a86e116f62ca413987df0a12517c0c88b4516e6060484743358e3a2c2c5aa8b1d0d92513c3ed833501ba14ec2ae840f0dce0f445978af50c1e02dc27c84fb169a227c2d8924111eb0f0c5a7471d83b22bb41fb86c905fe10640ec8b0315de513c3ed83350a76037420786e70e3a23d443f89b108710cd614e83348cd30ab44c18669161e2d9c13283350d3a2da2334c9710cd1260e17a82ed161525c621289638dda02d6271853f01691d7e132869d8de625c2334c669136a2c62334c2ad066a2d4c32ec1d916010cd63ef8621066a0f4c92e87d30d3a1ddc98d875e866b185c3ef923f0f7a01743bb931b087d038e19a80e28787138c29e8668860306448304081a6fe15a404042919a5e243c020840916ca0c44180842b04de434c1cc8aff0c1e0f0c5bb86c5080a197402b89171232217445184fb015a072c1cb893f05422cdc103898305210f0e21589628603243c0208b65164e138c29f830116ee1bbc29f82f30d8a0c44473871d078e0f0c1ff88eb166e21448f589b886032c9c188830093670bcc0ac900e860303445bc84250dde02d607293928083243c5b28b150d9226dc54e80410aa202d418089b316f21bac745871d07960f0c71749b38fba26ca4dbc9b716ca) (ReplayFast.packedGroup 6 0x3142111d30f05ca0c9420082650f3e088c63c893701ca215c481922510760da4a50422384ca1e7c104939d04460b0422989ad10a50dd617281f108da102c6208c9b18e20fec13282090fce1b8c9e58ca901e64c3c6e8939c808301040f882118776102c7d8874704210bbe17781ad03463be2177cf3b034241a2020c1f1281a1d3417781f10816112c02080d124164e543f3816f27960dd422e404183e2010422582ef0c3a102c172940f272a05bc22a82e1241603cc987841708bb2c9c9da8b4288ab06443a48455264208247f24455964e2dc45a1841f03fd112e2258b3688a307545d0404183e25034020444b83aa2eca20bd32104123ffa192cba117662fec9da8bc285df0fbc0f8422398a226d46524041808207545d0832517c907c61118417033202cc30e81f11b8e32d4a4686eb0d86371c65a8c2705fa162c3568e10844707c420b81990166114465a86eb0b96382465a822301b6322c49388070895088e30e8bd1195e15a42ca860b184e320c10482fd0f3e322c491882910de045427080ad05de0b7c29d822285df0bbc999445188a2105c0cc809f016511460f88c5b08a232d43768c2704ca25ca228c1f118b6108c613826505da320c20b8bd10802114464e831d03fe1bbc0728cb1244a176c9ba85450b7a32aa228c60503e2316c2118c2705da105c65886ef01ca4bac42b88a5089709b4708441783e253745a843cf8fce3ec41ee8596878f0c3c32443c58c3a254a1bad321285907c60f8843509710cd62e58c3883e307c421a94dc85df20943df851e85bf023c2ac813284db1514469426b8872105c20d8c7083e310d405981f104d607645fd8435121e187417f8bf304da0ef416f8bc3074207f216fc747063e3d2a136d3ed089624aa0f8c1f104d710d4110c5bf121d07c621a80b303b22fcc0f88bc30442027c5d0422188320bfc0ffc0e50dde51cca1092ea83e3027c0ec8435121e106417f8ba1086218743ec876924de0edc37380e525d6215c41d81d302ee4ad40ff409f88661f643698221013e0f5413581f109820152135c7d90e7a49fa110c64d0dee1b320ffc4310fb21da46a0897524de115491f41bd87ba057e1f2832305bd044e9bf8159105502ce31b80b30226057c65988f1080a2f420afc0b3022606f43e187ed03fe09bc18683c30c1a1b144608057123a21fc0af8305081a38944c4845083ff33041829454837b02cc08981d917f226745d0414b8d8a2bda089c0b300fa044c11081ff0dd6109c0de8bd10c1e382464e929b09c6052a111c5ab0d5a32aa110cc270dd6109c17e86c9123e153470841ff92e2316a089c0b3022601f20a5c79f0ad24e249f541138226052c0ff81d9083606f4a3541ff883607640de8305178607f45f9853f0dd616ac35685bd07a107f67bf83c503f906f60de83e283fb106ca2441cd87422382089c1d9022506f606d83348297106c0ec89631741044e2d78669171902ce03e8113196a02cc0a58cb30d8a138c29f805703fe316c5e88405037a073464e8433061a09bc041808f1ce632ac06d85351c11073665986c503fe316c1868bd1080a1834271853f0f3a0dd405684fb211a229c4518831123207340fe93d8837b07b40de41ff94820506072803385e61bbc29f84e30d8a18343ce8423021e4dd445588b3078e09ac13688a123f621bc41e885909f64f4c9ec81d3057e00cc335872502820884111878a832b2034927931c829701f408980b3196a052c64e84e30a7e08ac62d86ef01ca14dc459883d28e63822050c41104de0a8c90d84330f46347c10780a10dee1bd439485e703fd062e41c94728297062c0ca40b3984e1b240a58cb30f3a18342018bd10166138c29f88ff09f6501c4538831039a07f62ba929a837b320c94d84e30c1a1e7439b93d91222516c704414b996a07f42198c270d921f645e880b30c1e100427d88a7106207340a582ef19061d643a383bd11a233dc2ef835d0cf606f2177c115253507f661389b518b5044e08981fd08ba0f3a0ddc1bb07420bbc43c841688bb1b141e143cf85220f3c1e1860d060a11461fc841927ba0764a3543cf879e015c3d1887307860fe4566891d089721fc0afc41903b2057c5d943cf8786076437d8ba0878707645fc41fd852207f4353437586a204ea0fec419022607f40ec837510f651ac2954375a3f617da1b1c083004d07f617f83f70832044c66086e106c61da400481d917f21e74306938b1222246448e88a311de21fc29584e30a7e4f4c46488e70e42490c39386850dd209543ab8309120207f43c843518ba6157a192c9b5171908b660a89b51889044e089822d052307645fd422d845a08ae21987d90521062e219830d04de10441f180e907921f34294818b04561bdc22e422d80fa065411681d9174108b603e81d91786039440688b3107a51cc2df8bf2832b1f642088431076e1da46a0926f032a1cf491f86cf06ea31fc116838f07260c942e981b9036e157c09d82971c450c9e072880c822701f40ec8b8d064e2fec29f835102262eca1a8c94d0fb210cc3ac88d119ee177c02e94510fa618f40f8867b0cf2174c228855f17b6123c0df80f882271f640898bc3129a2fcc901853f09c615a4303839b063a1b241fb82090786212c427885d10ee0d041a8833e8787082430386c905fe0fdc14383cf119a232c42e88a312f6)))) (q (q (ReplayFast.packedGroup 6 0xb941428c3f18de32e4377842303d61ab44289228850b14ec1728285016a105c1e38c2b0fc21ab4157837b1fb50a166028ba118be1b1c29088808147010417280290622006419280b507fa028c61f8209084607ac0ea885316ee231c14280ad070a0b7c2a28cb88147010417280290622006419280b5061e1e8c20b83c70fc20abc6b5844b02521b940518ecf1f66094c11e8fc71f7211043b6444b9fae1d342a282df1855105e1fe9426864b00a4187831105ca01046378c0517421b1c440820912320b84426832528ba0a220fcc6ef03f10e1606987bf105909e60bb899283f31b1c13292eb022b09e442940b597f22e341ff93a6805302d4641801905ca04541868c5b0052036c093804119662f4430880cb0dde07e4361935708ca0e1465788670e6e05641e7c9171172160a1c2d26908de138465586ad0a8a14dc184c37d0e3d07e63778bd10c22108c1ff8e7f020624444878cb51066214415f821f03f23272014c0b5022a00641868c5b05ca1bbc07280290a76156465586ad0e3e243c475924104da3822014c0b5022a0c3462d80e50dde0c243618019019604cc9ab890f05be32ac35685451fa200a47ea4309816a045400c830d18b6032c641804119660ffc172804119662f4430886ef23fa243c2a282df1955045605a8c83008232cc1ff82e5184e0e14104811501b60b4c1668bd1110224448fa93ed196a223c65886c717a22204488891910662134a398287193a0f2c3b481d3121e05dc9ad4115816a309c0208cb30d8e006417281150a76156465586ad0e4223b48fd888117a1045605a804119660c245e88115121d0c2605a8c83184e0824184813325ea034c2a285bb19550e1605a82e518b6108c61380411966320c363826505230a441ff879d26dd0dee6f4933e866710c43b483b70663061498641159906309c10486c7015a1b94a2180d3109e151440483d1022a17246574309864a04ca148c85303d509e61ff879d23f60cca135c60915ed02d605a824b83b22eca0f5c0e5103502d605a8041078502d61fa82e503d602d418683a504d621e48fa829103b248145d041eb883202d418681eb07ea0b941d2843910f220cc428890f03b22e840fcc769076e1bbc07282bf03a608749f040b588320e9417284f1016a12e20f5c3f505ca448c20c843909e221e443181eb061a07645d08bc317da087c18e836d030216cc5f941eb89720b9420c912309e202d62f79203121d02ce28d926908ea1d3a00cc019008202d40598311061e30fc60a8c31180a227462040b380320b9402080b3079e07ac64c8c8f1906326c1fc860d08aa524a0f5c0b3079e02d400c82e5008207ac1868cc1187e30c46208c2707fe0dea0f5c01905ca07ac05983cf0082114426083ff0c1a1ec4488891d23ea21fc1358c5b240a32d20f5c0b30082341c1fa81f90d8a07ac66141f981660f3c02088e1199902d600c82e5008209ec3708cc104960c3c13c80b51932323c6228c9b0806167ca0240b5861e010413d8cc10dc20b9410490eb070a111c1d480b503f21e1c873833107f6105c1848c630436330a20bcccd043631ba184c309280a099448c884d25b22e820fcc1f90b7e13da13cc21525ca4c3c13c4385a1d6111c85e424b808209ec66086e101661fb40cc83cf230e0f0412590eb041232646478c83193630341bdc60d2925092e9b2931f25ea41148ec8f69033a092c8478383224909e698f92f5263247547b2824b224101c67a78f5f093a3d12019cf39034e407200cc041082e0c44187801925ea048c097803300e1065e0cb8247848e095411d911a848f437c124909c832f45ec85e823f2205006620b8311032e4c7c00c80410dc2330418794b30d3608c468a87e11325065e20b87e1032d08b622e822d0492097c78b422da236091c7ae41f983f208b412982551eb908b679c825722f5065e00c8041082e0c4466086e1061e00cc0fc821504264d943218645001e002c37e823308be1de422e8769032e071403e83a9089507e685e90df04be3c2200cc799003101c6170805a8033010420b8311061e111c019844119821b8400c92f5024604bc02d876f0db201c2019c1f9045a082461f8c31180a0f1c019422d845a323a038c3bf05c206443a4805b20ae08fc8434019800610b43d1801900e2007c10a82130c86191400686fd04f20dec22f40718f460e14038845f0d7a4b0a00cc0030f4635fc00c9231042a084c3238645001a003c34b44f7824604bc02d44c183be32b222ed17b1e72092c88144558d8a3262228c1df1965106e006800b0fdd022e00690e0810b022c0428026882f537405943cf87520eac64143c781ca3012087c61d287501060208111021d07c618282f318b5043e020841706221604020841706220f1c988819901a2482c22881d517862f94376817b01ca043c41c94a082d7002c0b541eb88360f3c17a81eb03e22ecc1fa8d6e882f0f1c0cc890e879f07ac5d043c78082044402080b506ea02ca1d3c6432456339a1bac3110c910da6188909685230a4465a4325a5ea1fda111cbe50a7a2f6a0f8c3a703d62eca020c1f100820f1c11142c18dca4bd40984223808207c41e7804103e20efc02081f10c9207c4236804108160dd43f386e313f24f2c20980f3261e088c60a8c05183e0e7410f80e51f8a50d48824223a61e03cc1118c452846) (ReplayFast.packedGroup 6 0x44401a434f83ce2f4a01ac5cb00690d160928d7a81f70bb420b403581f600d40ed8b8882970ffc0a5403583b603ec01a834f171e03b42a985d3170900d607d8035077e11b420586e303b60d142cb434f896e076c5bf40fb8ba603ea196c1e503b62ada07dc32d01f607940ed85dd156d0cb601a87e708160efc1a780fb8b7e03ec30085ae81f70cb401a83bf09ee112c2148453081e076c1df946717fa174c213842917ba154c07d86291746235c1878ca1106647d41ea83d7265a1f1c06d86e72705112e01a83bf0ba616cc21687e1193e0c3c6bf84f903b611dc2ef844b17b1177e4338737122e21741a044f983b613e22d9c5b30bbb112c1e845b383b614065fa8bc517fa11445f744f7896e13dc0ed844b0ba62eaa27bc1db1769114e3b487e124de327c4c992f303120f548f8838e865b00d41df846d081612dc3f393cb19421b8c31381db0bba13dc2298549065913de5de8be917c6252c5cd44538c9204bc4fc83e1077e11b43f3840b0f42004430e84530c9e1ef4280862511d217ec8ee81c4865b0fec0699179065a13dc10d85b28bbb2edc5d78bb108a22e9a2dad29926390b9e13282e70b690d061fd8209068116f63638cc48a87150c0764341873a0d021e7c737079e219a0b9c1c50b9205ca27ad1c3232613d47c645b5863a0e7459845b384122eda01ac5cb006909d60108274806b00d4a3f862709724cd42d7c54f0c52236c47786c905fa1c842bdc6ad28d900d60f385ff27fe076c0f386270972235c4288035172e14f6176857a806b076c0f38627097223648fd8035013e152429e456d83ce076c5d4453d83ce17fc31488d723ea076c13a44f9978a22bc5d14299873a0a6227bc20916f912de27b8627121e0cac1408407096e379227bc1e70b960744a3382110bfd0c861908086896f0eec65040858186021216dc53d1c9907460ed81e103ce074457a81e703b6074416d8bd30c4e12e4207c44b28d90aee419885105761fca0e8c65903a10a1606184f701d2093c9fa802683a3079c0ed81d10c4e12e416d8bd308062c345ea41d1880e0cac1dd81d1050232846f241d1850a0b6c0ed840f23ee07449028929116218a42a9946c881f47dc0e884f917210a1616d81db03ca2ae49f88284868b2e442288b8085b70b6c2b6840f03ce076c313890f0e8e1d6425b87d91b8e19441a283bd0bbe2f342df933517722f3c2a781810c52235c45f920f0ea21e6c31e87ce83ff0bb40ff456d865611b43ee83b905024e646f242db8c4e084448781e703b62f542e58bcd08be11445dc83bd063e3edc0f381db0422189c4878bd508be4cd416d854f03a218a42b688d71b962ee201ac03517a516764678c348b2f16fc5c5456d877a103c3d085970ad914b6296859c8b3f16fc3364597863e38140b3858b8392262a0afc7a30866347c206830d0196057ca0a88c482bf1034137830d0196030c29582a70c46057c013458389b215922c0c427083e2d1a13ad3ed17a9030e13a80e709ce030c05540858ab2021409c813b01d2093a0afc0e902bd15e6706809685ab0b5c16a8d7b027115d68f386f88a8344a4791825f228514f600083588a6f0c1417e8b0a868b1f6446841f78eba07da0d2c1a5068914d6a408cfe8a2304e428881308a570c34137840d1865130613a934a8503080c1c284691bca13040ed865903c22c0c3769205124647ec580803515da255c1408af289830eec3f384c1042114a606f8f668a4307840ed8afc817b10b405e4203855e117c1c281e103b607942f68203062247ac57e921f085a2fdc3fa80e51135080e0ed82111716080c5fa44f984062ff227bc139026e020c12742af8b7e117c1c281db03c20b84581920512521bb40728549055d1306188809a88ef2e042258bba86c702241b1447581f60f42237c13716b204ea22fc45f03ce076c5e7445f8c4e088222ec6c708061f4222ac0cb05490e160e881db172507464b78385080e19640ed83c703a2255c1888ba5172a487c1ee88f7173a16fc5cf8451930a1d540c08996831b023c0c641d1870a19640ed81d10c062df45d28403161907460e881db174507461c288bb042104063a387d90eb2225c46888370bbe0f74367810103a21e6c34a87ce8897180c01a855325310f1e0ed81e515490e160f381db172d0dee176881a834b22240d581a51fe50dde0ae92f51bb10d1677e8f3f033e3ba219ac477263e192a192caed04062c02184c2f30d5a1c7a16dc42517062d7c5e542af916222948f68628850b2adc01a8aa284f322fc3fe41eb84f625e2090c1810eaa0dda05ac423275900a61f682da803301040148311061e006405a8c99182a2ecc622890d193502d600c8029061e0c441728041016a048461f8c4127da1d3449191fb10ce0cd2090c12118de1d7c6664121910224448fa841727da31c205ac0b51741028e433873702b20d1200cc04100323264014830f188a0c4460a8bb31102244442882e50af500660518121024e00a400c8311008207ac61f8bf9041207541c28b770a8a174c65c41eb85ca00a4188830f0146036c0f58041016a105c37782e104f230f4615826d0a8a1ab4184427980520c4402082e5016a07542e98b1483d70ffc6028ba104121b1c440891112321f841708833109a31ac14394730796314413c81d2814700a418780190622010405185590a76)) (q (ReplayFast.packedGroup 6 0x1c0ea807c86df077c192432d84de4cf490d4325800e32cc2e88b5303aa2f4a0a5c7c9124a249c40288070296166a07cc54501f10ba63378ffc85cf1d541d1906a85971e943d3805485031f7c14082b188664612140c76128a509e61e98fa684eb172ca3a4195800e0dba08ac007284903ae003824b19062f4462d80eb000e309c1328423008232cc30880e505da1b1c08a837a81d7001c658800718b603940208cb30032320c3778195195a032c0c68cab04da22ac8fd80ea8497001c2e8804104560f0a076c1811066218c076422b800e174412580070ba2076420c83a5060a13c490141eb8c2a210a0f3c0070ae107960038c15187e219c61c41e1800e309c1048c82824303c409041dba792433a018c00715ae00c4574412181e6158c0038acf0e662b8203ac00707fe307c61c8c410e6e182403a40eda8e64aa41b640eb90ce4a6a03acdd50f5d00c64338ae480431b1c3628c22800f079c0ed8021000e01d40758de501da0ac40188121096d03b60f081eb16060ffc30180ed03d62c0c1ff80eb1bca00c43018101053103b65868aec81d707841408aef01da3794174803103d62c0c21286030f3a4814376845d1246040c16586c301960c4420490cf054e0ed413180eb15e501d60038468806b0e744094007804208ac01a87ff03ca001c1e38549000e07ac55c860300e908ae003862711f22aaa010c1e500422adc003822a80430b9c13c8021281a0b9c0f08007253a4814492886507de0a04158827515e5008678983ef15520084a0b42798c4e09e455542e783ca0b9c00381eb03c22c0a173c1eb15710a66065839684f3001c48741eb83d6189c4878007157507ae13c865b053209e418780d1096e0a6400382b10fc212dc14c8279061e001c165822b0d8e0bf40f542b183c2258214cc2790fc24e1401a8de484f309e4158800703c203b213cc1e103b60cac14c87dd081610b423680d105c227e41f78d7f05620c442628afd15de2bcc9e5827885630a643d4842d05610a660f082e70532102421693a91bc90b9e9d8829885bf10b43f08cb6853300d40ed829885ab16342ea42b5a93236aa158cde513f20cb2089c3fb0412044a157c3fb05cd0a661928aee83ff107c0ff42798b2a0644165821f04123fd4824819b0ced08ae0f0895c82270c741ce81128407268c4a881d182a2055c5e641bd970608245d4418ba6a649540c3c06d0261052e2ec85328243032c49f40ed85022582018c0ed000e076c0f0812116022be43628031061e052c3f093850dc225f416540ed83b6001c0f0828115e2048400381db03c22bbc58080ed15f1052e0ed800703c20484158803116022c0c57c818702962bc425881d0830f0a0457782e92465048601881210fba001c0f081db2732034457c8aef062226d4165412180625034018800703c204840c587e7272a061c0de8b69168211445b041bd8b02076c1658b0316be2bba0c3c007030e06440ed803103c20c445778677275d062e00381870a4104861f7803188d2001e0ed8121000e062c0768299006a00c418885e5031625c45fe418b806a00c418885e50c02001c15a82991746052c5d24121800e0a6401a803106d20c441df85e5040604845e38bbd178a1bb4065860307fe433c3618102824300d40188007077e0c44101822b0c060ffc0c586ed0242040c36190cf019606f20c5c3110bca2fa406586ef01ca06345ef818b0b7e2fda115c03500620a641df840906221794101844908262ff42a486ef01ca4e4c2eb807482431bb418e929702420adc5ad4203806a00c418883bf0bca001c15a829917462e945cd860307fe032c86781018d862bda003c03500620c4420483bf08920f742f282030c020ad41c2829906d208ac15788f7000e2efc0808500845725c45db4007840600d40188409056a0c442f283bf08920f74157829906d223dc28086c50ba6001a101c2b5070a00d414c803106d20c442f28203178e2ef45e280cb0c06063423a4203856a00d414c803106d2102418883bf0bca112411583dd07be032c0c682a70d86001e2a4838505aa180c003820311ee06041e8854908ea18a45f888d7090e09e2003c007176d062e0c5826c85ab001c5fe42b5806a1ffc0184299806a0dd40184275863a108c1ce821f279a226a115c385175a2ef45f48283040506f62df8be2828305dc05a41018d8a153c2718327115622848fd857281db4c740a089108063079c0808b9701da4cd42a7860100620c9a080c0ed266a079c13a80350202153c300822b0b6a2f4a0a0d241064d040601a81e7175203b499a82750c4e04045e981bd172e269c0a041bd877a1e8c186826f0866105c15a8d1f130e4fbc16c835105a902863d1830d0866105c68f80a1130e1b0c36a81bd00ae47ba080c3bd020109d60f380ed266a180413a4111863a0a62076c4ed0222079c2a482df0b9603b45e642df806a079c229844b09da04443018ba908be0b7c46b93fe85bf2e5c07286ef019620cc92080b528e609b40bb8bb917920ebc21882df290651e2229c44b09da00d408880cb061a057c0c6856d07a2079c2a185cb1799112e27681110c06079c13a43cf8c120f3a051c3fd014510f63048990882f031c29542af8b2a0aba1b4c40906d10ac6158807c85030cac14042038656080a207c6eb08790d3e26589688223076c3138637069e) (q (ReplayFast.packedGroup 6 0x14043ef862103be2e0c3f893bf0b8619645c38b8f171205e45bf40bb96fe26545c0400181761bf41858001020e010a0b4c7e1288213da08ec5cb0a9d041e083810f8fc22252083c1d70c461b1c20194410329033e0eb860481771be40004087804e021c0c481728087075c28040018dfa010c000830f0176015c06781071f564b2424583a3021e192a083c6fd061e000405d80cf08be0c2c2a18403020e047402b804305ca043c3f085af078e08240b48911123247d44269413050d05a622f888108d10476325839d074616bc9648659023a0f1c2ff84211d89041e18780bb0616010c000842b020e2d741e385430b5e082487586eb0b7a4944876410f8856101c18f81f706b1041e06780bb00860004215830f0616150c22f8107021e2d742d7410f84120ea41ce92c90c96172c93785ff059e1cdc12382010ce2439a083c30f0616150ca5e85af04120c3c185839d0c960b84087926e819f0c3c18585430086000408385af0412033c22290c0821f0b3c16980ef1c46160c02d40cf8176010c000830f0616150c08385af041242f408785bd019e1f841e392510dd642fa087c04308565112083c30b0002010c05d8407020e0fa43d087a71c723aac1ac4107880e0c3c05d80570086000408387e70fc20f1c087864b063e194c1ac87730469043e185830f08be150ca0d8468820f101c067c043191102ee187830b0a861b0c08386c7021e117a021c30f0085028e20094110515010e1df830280030c3c185842b05ca000402184470882207444a80a300ae02ec3df867b28620d1c00582c7059209dc25d82e2817710ac3dd845f0776150c20180570002081c10982150b5e003c3238469076a0efc194864b25920fc442f86de81471b0c06740438616010c05d816926da4bd49b2931f040e060c363866b0a0216cc9ef852101461cdc7e1815904be40fa0c1c89503061f9c2954183912a4bd49b2931f0dca1f9c2b986690c464f7c05885e902b23de47bb825f1d6d05a605d830b00864bd498f87bf045a1efc97a86e5059a07a205dc30b00864db43df830f0176033e2a181070d8e117c20589768177010c18785af06164db497a9365263e1efc000822d293e0b1405d9187208a0cec8f140bb80060b9422286f5070e07149644043861e010c23483ad061e010c22f830b0a8608440c18001040e0b943638003080639fc488891923ea2134144828725b202b4131861f0ca6146c497864b0a7623943739417078e1f84a284043875a08442038001040e0c3c18582e5017602b4a5f80431732190c96b9499019e075c2c585010c46222c3638403045a0a24407884d0b922464681847481770eb41088407061e0c2c21580bb0306081c17292d703ae140431186c7080638dc00181e9096e4a2c4468d3d098219fc0b484750c121ec448c884d05b60c842b240bb880e0c2c0c18001040e0c3c21582e501b60b1c05d83490ca60fc41a592d703ae140431186050d8e100c71b84b71df611d430487b1122220cca39859e875b08441d643ed83ae12da108c30b04220c2c33d830f0d8638cca18800b0002015c7c582e388561a342de83ed05c6194c4454725a6321efc98f92f504591c7632c80188dfb1bf4020862508a60c4431486c70806006432c80410c4a18441e187178d2e040a37ec1150c791be63f388948def174403e45bd8c863a1a2ced08122e6067c81a4575a082422c0cf9180897f411c848819f2311122e1d485ae855749442ba41198b3a1b242de410791be244c30f86c90a8502ee08c83bb05560c3c166830b017638ac083411986160b3418782ab039247e437b83030f32122c2e6811907a10aae1df82aa823312fc868811885570f64650923500c201ac005842b05560c2c08342ab87b21122083c10726aa0aaa37bc107263e0aaa37ac033088e40340d38f288dd33d5c0d09084806700cc0d681a91dc11b8e86980f30d2e45da36fc31d02a24c92278c0e50c4d0e2620683f10ea60e2406384f08db317540ec86228dab24249a446cd88a2087c300435386a623cc387871723a91af61ce80a289e30f546d644558196115428d443ba77a13c421d93c68d4f0fe49ee4455a37a1152191c323077a5242352c083046513562e585ee8447135401f8480800f001c1114697800e4c3a0f8c00703e1006600380188083001c020407d800e01f2342c0070e9119de00391228cd7001c67d4669800e330232fc0071a9919460038b148c97001c56c463d800e2b3a314c0071809189e0038b268c4b001c6374623800e2fe230fc00715c118160038bc28c07001c63c4601800e32722ffc00715c917de0038b6c8bdf001c65745e9800e33222f0c0071995177e0038c3c8bbb001c5f945d9800e32c22ebc00716a117560038cb28b6b001c65645b3800e30522d7c00715ad166e0038b368b2f001c64b4581800e320a2b9c007193115c60038c9a8adb001c5b84563800e2d0a2a9c00716f1153e0038afe8a93001c5bb4543800e2b0a299c007183d14ae0038c3e8a43001c61c4501800e2e3227cc00717a113de0038bfa89e3001c5ed44c5800e270225bc00717c911de0038bb288eb001c5f64469800e2ad222fc00715d1114e0038ba088a3001c62d444b800e32d2209c00719990f1e0038aea8787001c6384397800e31021c2d11d21c608ec8bf437ba04e40d424e902c86eb) (ReplayFast.packedGroup 6 0x110c20942d396ae4fb205fc30f01361fac187827719420f5c9c180db085e0f5420590d3017e15cc2d98881122220cc8fa932d088615c213bc30f04ee026a145c59b0a92256c32842878d8e15ca13bc30f0dce10bc05f8ca107aa0fcc2058409071e0e4416b82c104ee030c3f582870e9a0a2c2a785490c221b1c08187e10aa50a2e4bf828983aa11da143c37106620d8c09842778fd60c3c650840b08121b8433480bf085e0f541c782d705821e4c12dc277050e42b412d90de850f0954126914e84ef44bc8bd8251217909b621793c0848f069c0d08ff284073ba40cd8efc83a3080c0e88ba8841b3da43828f6a82e709dc36887070e1647620a4c0f302e5050e028922081670bf445b40718d5a0a22028c07104da0142038c30d062202cc038813383aa1bbc0ef8b9680e3173418880b307a2050c038830d1a220834310813304da1f7c3f88247289e3ff42db928101f204a40a482c90d5a13d2123c30d062214ec16481df03aa0a2c5cb40718286188409980b304da0c4412387df0ece1fc40a485cd07a208d4038812f09e5091e0a18781087d08f6688820d8b9a4cfa0f5c55b03d506ce0ef81d5179e2e5c0be937882930dd429f81df1795050e18680f3026602cc13681490286459c0d99197025e0c220a1c1a9034606b4815907702863d120d9c149061a03cc09980b3041a3d140d381a1205641dc991910f048e0f442e081b3047a4322123c4990946534c8c7420d82920c3407981330b9a0f44106918f09421e648cf420d8932064e2db935282930c3407980b304da05240978193041a17341e884a70936091c8be849322dd091e0d481a3048e4cdc81e84932065091e844849320fd08368bb81a9034640e48428143828600ec99b85c102d9064e0a4812f061a03cc09981930b6e17341e893530f3213ca0c9c149061a03cc05985cd07a2129c24d819309264d4c03393450b5a40f40cd908883271e648db4149861a03cc0a481931032129c25487991ebd064e05982ef03261264254849b29a63d3a0c9c0b305de14ec099826d061a0f442e081931c4201bc93684de83270bbc0c981a7035a407c882814302da05bc106823d217d064e1778f191e7606a4771814302da05bc106823b1e15052618680f3026602cc13682d3067a0a1c12382ef09320c843c086c1068e3cec0d48ee30f1a170c2db814302da05bc7b78193041a05221a3c1ad093e45ba19ec30d016604cc07982d3067a3d5c3749117034e40e41a38499093e534c8d8434787a217040d9823d01a50cf618680f301660c262ae83088643432c038430987a201fc3cc890685a73884169807124da01bc3cc82ee85a70b4c99182470dd10b4e12382879eae06b48bb42478aba0f420cbc4c726a504ce2e685c3061204cc094803f08fa091c9538673061a344413680971ede4f8c8de90d7068e02cc18887970efa0e4c0cb893505a632fc0cd870720d104ce1a38309016609b418685c3067a032c30a82870266022c24093e30c86344486d927701ea3dbc3cb8320868f0c2418688e30b9a0d1c31885c3067a032c099808b0c764f8c86d434791c60c2418685c3050e0cf623e8ea508350c262e183090ab61574136847d0b6e195a184c55d0ab6469c319882f025e02cc18685c308f611f485c8643001608cc18481a48653173423d43218d1218fc1778fe70346149c7784297835a3b4a059c26d00fa156c0598321052e0ca49ab432184da01f42ad861501960c3418883210a32139c0ad807d0ab616dc2e687970f2608fc1a3935307a2121c356833c868f04cc6a88e22867b15148d6432981960c340fe4321861a09b4059807d0ab6032c0fe423f969e076457e41fd8b861734953841b090102ce136807d0ab61854065830d0dae436c9ab851d08e211e40ad85b70d461e5c3be80b31aa2435c09940b384da01f436b93570cfa198c23c84710ce61a0423286430196191c059831105ca388c09188e300b6025c1c98f6f1a4207f45a98b2f13460f3c5a641fd935e32fc11f833d16762cb40fe8b34847f441c11f83848617195c97f43098f2e0812171c8c325250b6e840907b093641ca169c3ab074607545dc42cd8a9a0f42164c1df03aa2f2a163c6c513790b1633e85ce85171bbc193924111d60c22136c5d104d90a262a684f4850f156c06581330116091a136c5bf0ba609b213bd1df23b61c448e9426d861a0c441728add0d5a09dc22885d90dde1514072871f06fa09b213bc6ad04ee076422942778dde151438f88eb24821bbc0ec80e504da1772138c6110205056e2f1815a848f18543f88d310bd64f92055c271018202ac27486da846b123c9cb869f087d08463f2861a84030c1417e946e83ef06dc49d4183830651bc17a862882971d540a541e98c4e0bb432841af8b7a4d220a7c407029d060e17682ff08a105fe37584f682e71fb40b9407180e205fc252849f233d05fe8db84ab231d05e634b80f302e707c48af41178a5601042a140bb8a0202ec2e88aec817714042db8173172214040ef8b830fd62e2c0be81dd154617345c2807f0176045c41381af02f22e240ab856916fe26540bf8b8082f3170c28041178a021fac8fa886302f22dfc08b8b81076a026c187920516f905e628087eb080e0eec4ca8ca117022df43aa837281770ea41d180ba82e7077c5c182e1171605cc0ee8aa282e7))))) (q (q (q (ReplayFast.packedGroup 6 0x66c026c37b009a40bc24d9028809b1284026408785b6021a051c1d5179d021e8409071093a41e2026c4a72049010e07b8043000e0c0a009c2f307fe1e7413282092805001e003803108120efc16f90d3060e01340038031077e434c08a840905be06542128307002610a49028925124e211442a88ef010e103c08a86ed060e09240604087822a15ec37683070e3e1c642aa81090aa2046c36183d1051a0afc1f6826104c6087410382a9018a033404381850719004e009800700620acc05187e1060e013608a80cf01be19040ca40138026028c0c4877d0049004e00380310146004c3f081948027001c01882b3022a481400380310566249c42a86590026045417880cf032a087c37680c08027028c00380310cb2249c42a83b9081210a484b82e5000206543768013009a0874060c0df057d004e18f8d2b0ed61d8c3b981c10596004c68d8d86800f048407182b306d2020c117808f0112014490f842d07be0f741dc80a3081203cc003812b024a157c153934b0ff6059c085835b06461a440c587870d51001e090808900a2038c90f83dd0772028c21680411a56023c20488f709020acc34b80f306d2020c11783df01820a9c09b86c301ea029c00386e3222e09048a64007800e14642fe85450875001e2a28007277a184421d40c180a203040b3835706b60a7c3c380d48243014407182b307720da4051815f00a250d40a6813101960d42071c12101c60efc2048ca106d20144051920902bf1e4c6ec414d80a204ec09c80c11aa104861df814300820f7c02884090542032c151890919420da411885d30241038e1df814307be10246508369008201440418089011e08bc0ed80cb0256038c15181218daa0572071c2c324ca086468880d591e602ae2a283d08147225422c803188d20c0c01880a31576038c06a80e30242187c2a180b70d920ab400080ab0dc20bf47c440e3877e434c09040a3829a108c23480310c3e183c1818abb0cb20b7c1df87e10b5e0fcc20584090136117c2a182e50f3a02dc36582650146038c728414d86062aec1df87e10002026a018c031029a1f8455d414d957600c41818469077e10b464f844d286e11b41728001081216bc22f842301ca150c30881f880630f1c181846915760efc0a6845f0c22101401890d3161a150a018c3c70c7a00c40af864a84cf0bcc10f839d276d057e902892710aa1bb4179821f02ab039415f403188d20c0c1e384271576053431e845f02aa4814491892710aa057c13191fb0e021cc437684050c22040c3618409077e10a484b85bf0bda099c2ff80310ad20c7c23188dd06b20d2427082950bce147428f84cb0ac9099e2e5830282bf117c8fd87010e6210141df879f0ff20c6c0af85cb0061057e37684091a360d6c0b282f328720af406d821d043e1fec325818906bd055631e861108ba150a0a6c3c7084e1e7c1e2864913f20fbc27780ab0b5e0b94215864b0a861a5c1fe93a08157000432440a18ad24fb41698923124a2374402852c80e710343d18051082e10cc0af826f0142347c4c3810d05b202ac0a68e0d02aa0d1c1338269064a0c14028840d0156053403981390aba2f7449c804b267e1e64410426982be028421984170f46347c4c3810d04de014420680ab029a09b40aa834704ce3834373826917962ef420c830507420fe421c887d11de04e429d855d0e3e1ab45eb42698f3a057c0508433082e1e8c68f8987021a01442068155068e099c310832d015a0a3c306829d0d8a14fc02b88ff0ace17ec3098bcd0ad2267c5e7426784d2099c0af81d500fa10cc13780510f4602840af840d082e347c4c380ab029a383409c81550c420434196828f0b8a18bc2dc89470d8a015c462426982aa0d1c0af82c90ded099e0aa8347014208960ec832482ab105c3d184331a3e261c02880a102be1034086832d015a055425886d919e60b1c31b4155882e1e8c2198d1f130e0144050815f081a043419680ad096e188c30686c509f6228c48c8ccf096213e20a6c3c9071101ee0cc890f03320c0c132845308560004302817b079a0f2c13183a9029a216c03d414d9066218ca2c927a80f70104311826508a610ac000860502f6099c13483cd0796098c1d484c504120fec13d832b06820cfc03d8869107651641608e771af6069c775407b829a055418e83a902f620441b68693044a01ea1a5c605043e114a054c0a907e10d1e3f5833d861e327c038432183aa02ea038c42b061e113c1eb809b017e17340388321067a156c3c285c311520e9c23d433d88560c3c22783d70136173405f87850b8622a409d8045074e1202190c03f0af10b6e16d84a7094241ba038c30f0856113c1eb8965294e02fc03886150ab61fc423586a30b7a0aac673407192ca10ac18794a70dc201f404d85cd089e0f5c05f85b70f3206444d083d10bf235ec08f83450d5a01c416d817b02fa328a188c6c913350c360d08ee0817f02fc1da830f10450c2614385b285af453c383915084ef185c02040bf876a0c3c2178277013632841ea83d707224e0c0bb80db017e1fac169844309ed02fe187827719420f5c9c180db085e0f541c8817705a60c3c04d87eb04ee434c05f8443072d02fe187827719420fcc205842f07aa0e441eb9383017e026c0bb80db05ae1b1c4408911123220cc42681d3079602ca16bc2d30fd6) (ReplayFast.packedGroup 6 0x2cc63b8c0b01ca02ac05e821d0a7902ce05580e50166307426480bd0e360df429c40b384ca14f442988c7016500160288019000a4db49df830f01e602dc08886ef183631d405580e504123eb409380d28223044c08882831925044e66381ff1875044637693b5022230da05bc30700320c3c02880b7019e4efc28485c30cb2301c5d18c6518a6319c0898c46816f0c1c00c830f00a202dc6398c09174a170c00282890b6e0fbc6348731189231b462a860b02b215a41a0880b0afd02de0a583070032173418780b7174616dc1f78427173e04b45ca414b860e00642e6830f00a2301c2db83ef084e300c5ff812d815602f4375814a816f0c1c1878019016e04b40aa85d1063505560aa855b0ba20dd20aac0050e860fbc2db840b0c2e1fac2e8815b032207f4291877710c2318462681b300f904b618380190b9a0c3c0288129025a174418d861708160014489828907de148c3c6936d0a260554711431b83aa2ca205bc0190b9a014427686c9059a02dc18d8129025a16dc2e8807d0b863a94194807f1ea90ca602e93490647123c07b431b80321fac028831b0dc2185c2e1840b051216dc1f785d102de01f40c88f91025e148c24a431b861e1bac0798f94860f0c1c18bc5b700310c1e1878307062e2c940ea8b9e862f174400c43078032174400c85cd061e01441728307160a01f407f86c7019e2bbc59586110dd602ac8fe430780320c3c18383170b8607545ce4317861e13440ea8b92860f00642e687eb132a0c1c0c884c902fa422a189c40304120ea40ab8737274610f2046c6eb01190c1e00c840700a21fac1dd844d07ba0b863c6853485af170c150c5cd27c5008e18f840d00a25054137841726b210bc01182a0836306c459742758cae526439a4235845e09d41aa421d90ae229429c4207846a02f47e74019803201441728141040e0004020852b04ca196434e8412840f01040a086d882ab38849bb8cd501ed050600c8051040e1b1c18382e1072e4814494883b124e215437682d728de055410e821f0a6605041af415585ca0552170c05105ae081c363871d28dd081e16b830700a2086c10386090f6224448fa82e128de481438e839685c30c1c028821b040e182417087b085af014412486c7060e10d4028821b040e18243d8891105ae12e2183c00100a2086c103860905ca243c25c86c70f620bc648c88ef0ba60b9a175c52f0a4a2392173c0ab09921c82170c91105af214429e424983b202ea10dc405080602ea103c2070436172c16b85ee8437243c103c0190cb2000400c83bb080e0104028842305d61d2c2e582e1040e0d6418d821b08260e5c12484f68437086c173862284371d34201821a85d701042f485210bc2098422e42e185c202ec31184f71092221a170c2e105cf07542a442e18d0e1d3216fc2d705b7172c48742d783b211d2165c6cd03b20d2a163c557251d0b168a1911104724332160d10b227208e4863418b80a2062a15fc4af07a10af625983d080f301e41e842b389520f42154c4a707a10a7e25183d0852b12241e84247895a0f4208ac7e10229080e123820281670fec059428f80a21152146c109134501c63f580708087010c47c41f780a207da11ac26d0469088e339822285134ff406f4277833606a4833416b802e05aa136c5b705c20882134c5810c0217bc1a184f884c318243088474816b508405a4249880a1e741ed8880812f019c04b42118626014418b41f98ba200c20edc5c30c5e18ac8f041c18ab2155c01841b78d7e17ea0d9c17b05cd064e2a383d0831304e4018417586a623cc16b88f30e161c448ab415fa5a6077c0ea8aaa818b1bac3778ad0809b0104026855d0382064c02085d1082209dc02680410c661ef40e0855d018a163c7b792b0818b1044020821100824ff42088277008201342ad81c1025618cc3de878d00fa15740af812507a201440db818904de0f8c150896705ba05d42db81910aea076c062849d22e10626020804d0ab601f40c4853b0b6e06ca0edc1a903463fac24e8fe8836706cc16441d185e6315a0afc03f02bd07060e081b7008201342ad827700a210443d086330c5648fc3de86c30d9e015c0b085fb0b121cac92f856f028a071424a807c838316dc02041b784ee1044291416182c213ac0538130831309dc02884110a4606220cac00f002e025a0c5c1b71285062602087e90135013620882770a4601049fe87e510e2174439f807d0b6e4f5c41b878d00a20ca402693510b9a4d4c6ec404d833205bc40c804d1332153439d415fa5de0b1423f40df8082037a090c5b7185d012e02583d0823719e495340bd890e0f4203dc42d112a00c405e82e10bca01ec2cd811b022a1a140c88d7f0cb61944a4f82fd1ff1045605f81148237179403d859b05c21bc434281911f46194417e86c704123f2a03dc289112a00c408d80bf1f460ffc3ce81d50c0a107c18e80bb05fa1b1c03d895e82371794170842d022a1a140c88d7f02360754229411b85e641540ea834a822b49bc37889550c3104260cc81d081f340840d38f3c80ff01fc1e840f789be03e41e840f581aa00c206fc30300622aec02183b901be11b4175819481c7119c1e840df80024b1c08a40d58fb22252067c6210fc61fc2066c16f03220e54043c08707a103168b4901522c2418c2cc86b48183126c1e84087810e)) (q (ReplayFast.packedGroup 6 0x219c583402f813e01f407080cf00c21bac002834701e600bc5828283269e2c22017c55b019604dc237813b014e07ac163802f017a02ac8d840e1813e03843f580f081c32a2c0eb80ba813f03842b181050a92027c328854f2836024a070c1050a92027c32880e123d6024c04f8651020a1524087892323f622042a740e1828200040708030821f027c08285490b360ed4328807d240a189c00080bf00620bec104805927be17dc39b8059263e4bd49b691311e5a097c8a9410580821be4018409f80fa027c2778548813f10242b6809f0606001408293a50ac5041603e854f080a032c00285530812261449191fb1cfe1b0c14c82a704f2189c13186f31f02053c2cd40fd8cde03da078c09f00c21ed49c280f30a5203c43758fe2813f1f0c049c061013e01f42e687df012603f414086d7020a4e143da41058ab6170c147409381fa024ca29807d0c421f7c2e686150d461fc43c287b5013619641678667066903f631087df00fa1fc4136866d0fbe17340788529040d027e03081050ca2027c0878627084601042a4854f09e20e0204fc0fd00fa043c00c809f0a9201ee3f0807a821f00c4087803103c6175a082c061020a1f8407e410580fa0c0c00c868f0a9201ec07ec5d703b2153a064c0bd228d0186030810516a901862a980611632032459580fd16f61fa4079880305da164c8af8005154103f60648b2b01ca108c0308b1907022c0a064c5530b2601c455040619606018400281d71541018603e80c901e610242a980fd0ab6032c09d846f026e018400e8111001a062a088c07d019203cc07e85530ab6032c09b846f014e07ac09d806109a64dc207ecb2b01ca200c55080f105ee3efa064c57d0aa502de14480b7019203f40028a8f03ae2bc207ec2890362032603e80fd01921f9405b80050816187439f889081fb01f406487e50da602dc108828101fa0e941fa88e1020b076458140fd80fa032439f87e50512187441a8b0b0412170c146816f200503260208031112a1f9c0f740b7851202dc02080310b36225406a87e70aa622f42eb40b780fa0a243f2873f0da60854064839901fa02dc1e08509020a2cec22b8b06820b01f439f83f5073202c44708b1881fb207c064c7e5013601f43f286d305121cfc10a80b700fa1f9436982890e7e08541828059060a125c12a823b22aa43f434d892c816f2c2c59780b185fa082402c40a5979a038c5e54065814a019204bc0bd0a71025691788850549024e3ef82b080cb140c275405b81fa04d4018405980b2016c26c8f01122a0194855405b80b2173402c805b214e131c78080d3122a42ac6fe80931f4204140c4409381a615dc827405b812a034c48a848501ee025c02d80930aee02da049c9150126057204bc5bb00b1025602c89152156134c78080658126097c8514059922a42ac0328111214a02540698d55048e429c02c8f00812b01942e88111214a025c28690ad0a1e0a947bd8065122a42ac04a90a729c63c040e181bf260a428c7fb90b106ba02c419d8476812b36e408890a5012e13fc28589590b4e242c48a8dfd0222429404b850f00ca06fc01f806701920252088c0650b7e2454855925b1e0202bc0cb90a6812f245485580971e02044485280af214e01942df81968223019404b8f010b961dc204bc065122a42aca71925b214e429404b80cd8b7e1cb204bc5cb00cb019448a8dfd122a42ac0328f0129c6049a032c0652146024e3cb90b480cb24548558065012e034a032c399122a42ac03290a5015e429c984815c80cb04440898399122a00fc0f9850f215a0a94090904b034619440ae80650126010406641218a1613fc287803f12b236e494285a905aa0322088c915215601f409090a7015e42948d381108243068ca69904a8227044c069812100fa068c0d4904b266e3fda093d309214d04862ad80988227245485580978552355485290a7007e025a088c1a91fed033636385488163428c7fb90b106ba0cec2d980b10062010414340c980823dec7fb81cb0a1a42b415286230d8e02ea05bc527215d02d6005848081674d4c4418138806717340554011816a14f2002c005003217343f5830f00a200442ad80cf0fe216dc0ad80f30b8600cc09480c9016611ac240867302e502ce2de81af27c60c8a019c6150ab6218428e867903f9004600c85cd016e0b9405980110dda00cc29d84c90b5500ce059830f01e6001402886e100321fac019879902e500ce00c85b70ba201442e68005016600443f580b70dc20c3c07980cd02221e0401981910b8601f4376816f097d00ce2e185d10fd610a49cd803307aa0c2c1c8411180a200643f580050dc202cc18780f302e5033620383bb089a0f741708172806701f40b78033076a064410140338dc200cc25a807f07523cfa059c019250e0c3c2848621085a1f5c32c85c304da22a42e687eb00a208f4688821508f6081409785d1019a01f2008c00500a21b8400c85cd016e0c3c08c801101e602ac8e581270f65004637780b6800b014405b80190b9a4efc2db830f01e60a2448986c30b860fbc00282e50166044437780ab01ca044c0968327257a176c8eb81210992087c2ad8011222e1a6c8e2412d8dde0c7420e88ad1166219442c8266822715a40c080bd03ea51ca088c11118320a0c609411181561bbc29e885111d6132438d40b38dde) (q (ReplayFast.packedGroup 6 0x28e0ef80a2814f3b7c6aa8eda814b029c05282b305523cda053d1631e6a496c8b940a59e62091c8b240a19d4e46e204bd081056641ca03fcea7056646c202ac0ab012d0066078801880a31734028401980fe006414480b702fa00141b781df03aa01ec0508bd480a3146c43085bd0d1a139424780fd00a9006600c86210fbe1fc403f8595016e066400c8509032203c4144817d000a014437080f5014e17340ea80c3014a435483a407f80a2001405b807f06de03c40ef810701762ea41898bcc820f075405b407f81e203d400c87e50b9a001405b8109033205bc00c861702fa16540288835033207540de807f1fca0c2c76940f583be02da078c5c3003102de00c85d1016e00140788325000a03c457a8093003217340288b0b05ca1bac05588e481e3014412480b70032170c32e83f701260764363826b15f503b607680c1053e3d22076cf510566464206fd1c305663d7206ac2a924b63d52068cf69237e3a9c8d440a9815217ea067c0bd237d030e00280510dc2030c0468123025e0b2406782cd04e63f4a067c5cd0031030e0ef80a681730c4405d40a7800a0144010c0210649023604681a703363bda046c30d1fdd02165f78151010332540a98bb480f707540ef8bcc80873a943b8813a808300141494011921e00040118abb0082171c0bb801108a2010c54a85b4808700442e384bd00de0064199824f031a11440f8892124da132437791508023006400885d5076251bc363888105fa0bc2020c26d0046176400885d50002160416d85ef02b22002011c1d90001004e02080308023010407a40018002243c009807b075e010c00880bb004601cc22980e50862103400084f90082188c1fc879d0032020417a86fb0dde505425b8f07031a098c05584c9020e48a2011c0010086004405d807b002602040bf80190082008c0a4407b80f6010a040c0430082188c00880bb000213e405680cb053a12da009c605002613dc00084f90086010431183f90399004e00084f90086010431183f903be153c00880bb04da1774115818100e6114c07281ba80230004053847701be004400981e70061004e0098605014e11dc04283af0032000418f84f9010210bc70282f901720234061828502ce042c0c2834d066217740e29351011e1df4064408d800213e4053847705f2004427b80df0c460fdc04684b68173000427c80a708ee004427b80df1292188a040c001002213dc04084f8810b000448740118002243c00084f9014e11dc00986051576004422982f901be09b42ee80190c460fdc363833305be18242b487b11236246427188ef096e02141734011814e11dc00986050b8e05dc00840818102114a053c0a70087010c01840a7865601ee00084f90496077c2a740438002078c27c4013800213e4009862301be010423b80310736035422b84f68027000427c83a10d8e000427c82ff082a1a9c130800109f2077c08e40018026001401888950fc213dc009800500620b9400084532896010a009c07b0026263405d401380f6034431180a708ee03c4302831d0002114c20e8012814f196403dc07b0732026c27b800108a603c430287e70c46481449191f5017211dc0a780a7000e0e8c2a740b981e218140008453083a0e7c4a7854f000e02ea03dc4f701e218140008453083a01ec1e692050dda249c42a834b278501ee03d84770002114c05c80070c92044205cc07b08ee13dc07886050002114c2a78303019e010431183ff240a1e7c20e8923124a24a43fc886510760db415b94a080f701ec27b80f10c0a000422980df0c460eec902892523ea219405380070a9e033c45a40a787a60f7405d821b021d01ee03d814f08ed01ee05383030082188c2a780f100f61812053c4f70f3e03c4302800108a6001c90f80bb055e11da000c001024e13da000c11301e218140908477063a02e4053891d0f3a107c43a826312220ab4000842b0fc209b404d85dd073203b2093c11301724fc40534121855a000422d411381720ffc10d84b108ed02e61568001085602e431140a781e218143ce81130176001c9c2854f09621f8423b84f7014e0c0a089c6c70f620984156800108b61e74156800101e2181423b81130062048427b85e500f6153a090c03101e21814053811c82271b1c0b48894820b45cc8b180af22d503fe0578f3281e3041407f80f108a602fc3ba40f181fe0774018801901e2044c088c1110175044e204803100324e92088c26505da188c3638423052103fe07f854e821f1b1c4238911110e058c3d6410788460aea07fc623000e02ec36380ff020e00c207fc00701760ecc00c80bf05261c94058847681e347ac23b40e1815e4512067c17b0c0901ee48780190f3a0ffc0ea80a700f613da053c41f02f60e7c18e801915be0b4c491892501b603943fc886508a6098c1b6842b25c1027e89f91471d4e3cba045cf5b1d4e46ca017c09f005e022c04986c704f603fc375944104e22a2204fc08b016e11ca045c02f013e01f406780610dd6322c491892723f6215429e80b700e22bbc4408b28805f027c03e80e1019e0184375855b000a1854645892323f600bc57e8b130eb60d1c0658b7308de39fc36190da805f02dc04f807d01c2033c03086eb1916248c8fd855b000a185401780f1068e032c09b846f0116029c86d82a103d503c658b8b11271a) (ReplayFast.packedGroup 6 0x14009805f0cd201ac0f885cb059601bc99c823119aa50d411793d10c86016c00581c1042e12040918059024101be012814b006200146ec90f5011e1322035c025029600c40028c9f00d60ddc6ec8407243e023c04183dd26761aba035c231046a190c203921f0f12058a02fc025029600c4002801300be08c411786430b7a002c10b825a80bf00940a58031000a017a014c5bf0051017e0ae8dd9011e4e04264911b0252453a014c0010126158c02f80290ca1017e0a5801328361522014c14b0026152430884050126040403e814b0062032c13681030812001413c844f0f2e050a012c06b00521a6c0a58031000a022402f80bf022a0ed4a5882331a2a00940b5879327ce069407981e9020d0096330877b0049017e0448029029600c4002937719b610ac04a805f029e01ba02fc14b00620014009866f00be1b72037c0290d36222c005809526aa01bc19b806b029600c4002801302d60a2c3c98202812b00a434d888b0016336c9bb8089029600c40028013081212c427e89312496032c174408980d6243a039c14b006200141d8807302050166129805880d7174c04485bf029600c4014809502924d4407380bf00d61a6c00280c90d62061433981f706c608040b94149812a528c0144095805202241db8095029600c434d86a50ba600140988139099a16fc9a8855f01961e4c04d8183013d025604a85d3019300a404483b70b7e4d44114842f029600c405f869b000a1ac4854878104ba0cc40fb820102f21e4c064409581120edc2e9802901120614114814b006202fc34d80050d6242a40fb820100b206d475c809481131e4c0a580310112001464f40898112040c01483370d36336c445806f04da08040a58031000a004c0a9802328de18042ec86c70302417c28886e0812b052c018824b03c102263cc814b0062040c01483370d360014044826f086601cc66d888b1cee002c909826d0cee052c0188005049618042ec81810c723bb2044c14b006200a419b869b000a08dc035814d0262135c065855e805300a40b380890586052c018800507760cba014c02902ce0224161814b0062001404a8149097a0ec40ac41498052052c01880050206197c03981f104da055204ac1670112124c1618029029600c4002808f0106082c04a810300e609b40f880230bb21b3405e90f0812b07b425e8158811300a40b3814b0062001404480950022243c047937b265e056204ac14b006200a44ab80898052052c01880050112102404a81650f2a4e1c0a4869701e643b411c912682cb05a40444095805202240a5898f006102260148167029600c4081890f011e0224041826d012a03ac206818b02ca1e3484d4095800a09bc21982d9023e02520bcc14b006200142ef80b10b2d05de0a5801300221fb2014c793029600c4002802902f21e648994029829600c40bb80050052327c17e874c80530bcc0bc817702ce4abc0a58031000a004c3ca802902fe42f433780ef0dba0bf435c94290c5105fe179814b0062001438a80d305fa04943a2862880530bcc0b3814b00620014014827f0e2a18a411c90ff024a1d12014c2f3029600c4002801305fa08e43149103085619bc014417982ee059c0bc879307324abc0a58031002652b412680d30e2a1c3c87580ef21d905e60a5801302f219bc2de86b109ba059a0bcc167255e052c018800500b20e640bb801302f208ec87e878721f60ce41848407291611220bcc167255e052c018800500b208ec87b415582aa1a140c8879520b105de0b392af029600c4002820100b205dc11d879321f905de0b382010f26052c0188005121e070c89940298b7a03bc346802882eb052c009811705da18920b9c793013d05a60a58031000a0cba0b3c14b006200143c9879904b1058e1ee8cfe8207008c08141598296004c3f68031000a05e2081c153029600c40028601089600042028611044217640c0828308a21baca0d894505a6040c25c85b501b61b0c13780cb026e04c413c834482ab052c01880050d0a0c020a9c0010296004c1124151a7da112a09ac7c5007f001401f81348297075c000414981e6041a076d22b02e9022e076808a828305040fc807c828307545574135808a04ea097d45b113d04b68a380af227d049e002809a80b7016c07b848302e902a605481b68143468c0508f6281eb3e743759226816f02dc07a41239e423c8c0578f26824344a478f94e3225903861cb82090ae1018e0318121000a04ac26d869524ea0a943cc8123066e03843c9820122b5048e3c994ae8243018c26d811d8d2a1ac49bd92b70f02006a070c4db000a02fc08a88fa80c7136408e81210246001426180e1024e06e40319371048a08e486f40e181c2453a094c24122f5049e88d80af2225048e002913b221a09148ce4121823a06e400286a112ce456412d411d8986049426c811d27f602bc7e681cf20f904767e481cf20e9044e002813a822346ac8e08ea71ed5043e76b90171d4e405207ec70901f901fe03f8f5681fb03f489b408b8116466a085c6572509042696692570a3d03d607a919480ff01fc8cb41078d2e457a07ecf251d4e450207ac48d235d03c6319801a8187420c0d08f548037006c1588d10817702dc38a8707227a0acc79540b7816e030414f8f42816f46341598f4c80330b0406082c4800b0c5c00c80b7000a)))) (q (q (ReplayFast.packedGroup 6 0x4c2b740a3820602bca718f4880e3009c0498095000a00ec05180bb193e0254049803b000a1b84204844f0852195402e8107263617d42f980330062047c038815281770254049803b0146001404d840b0a4502b600980310bea17cc08f925f0929028e051804d01261b0c0138567015a14ec05d80c900660dbc164879d0c1a23fa05dc6c30ace02b4037804d012614ec019836f00f60b243ce860911fd02e62c388e881471b0c04a809300ba00549298155015a024c04a806f0062004c01980a300f602f4164860701c613ec2718e45025d015e0198093012a01ec05e82c902660472013c15b00ae1b0c002815b00ae0f641f0809300ee113c91f8027018e02e40ec8020804f004c0ac800502b60f641f581c90126035c15181c7004e01bc0b680bb04321e641ec83e710290566002815b07b20fac0e4809301ae0a8c0e3802702aa19d4107867f02ba49cc03780bb812a056c00280770256024c01980bb02b24a520aec0c90a2d05560498095000a1244752882f008a144c32280bf00ca036c2c2815502b700d42fd415587b20fac0aa84ce82b305648a394e31e5d056638980570e810556151801482073d8c75391a280e3024c00280e502060754375807082a702540cc8461032a36d4848819b208d01c65e38be902f6066454a8ba500e2077c5ea4151815646cc05ec0bd014503f6002936681770b8c03e407f817601fc05b80bb01f9053e0a39330829b06a476e414ba26e44e46aa91348293052481a41439de63bbc1548ef481b345040579136811f41bc0cd9024807700ec047806f0131023e01d8023011e242403b806f00261e5c3c9807d217603dc0528ebb035a068c779403b80ee023c00289091352050c02d803100de1e5c3c9807d01ee0364007803b266205340a540d982861df43cb801300de00c402d807d0592028c03d814d01c646648c591630b3206a483880d9204d053616682c88297167413b8149a05a02bc8134143807e4bba0a0c15f0f6904ee88d8fd90572475209bc7831082089a035c067000a10dc03580e303a20bf416e8c2321520a9208ec0e3231d000608e800081e303c4000401b80360002094cf9b00010146028800082430b5c000411f83b6000208bc861000104564828000821b0d1c000407180e20002083c33d0001040e9a780008203056c00040fba71a0002077c6a30001037606e800081d722a400040e7a5120002072d28700010386316800081b718ac00040cb8b620002064c5c5000103162dc8000817f184c00040b18c42000204ac55d0001024e2ad8000811f1f9400040898fbe0002041c635000101de319800080eb18bc00040738c2a0002037c5d1000101ae00282fd05e6309462c82790219019e02e934880c31aac09194e324b644d202ec05d009a242202fc6b702c100ce00085cd000216dc000807d0ab60014030813b019604e406d8033016601ac2648067235a01f4037807300be01fc375809280bf0004077944f00bd01ce0008073120901be2328515057e46bc44c8709248214e2035c00100fa156c00280b300d5018602084c9000200c49a9803300fa156c030806b0e12019c8d691b1256e46ca035c001006601f42ad800500d50186000803126a600cc03e855b000a0184035d14100cf02f403540618002015c0189353005e00cc03e855b00d602f48d691af00c2019c63f86ef23610186000803126a601f42ad803300d602f48d6802d00ee1854002806f08ca00fc28a82230a0a0af409b889901b6261c920856b0a7217ec375862100c101be000803100fa156c30a806f023e1464039c79302b501be000802f00fa156c0028137019614da035c02f047d00ce019800080cf0d9458e405f8002185434a82aa80b71fac000405980b2016c7ac82a91ec1016e92d82b3238d01668d08f47048e466202ac1dd018901062e68000806b00042e6802c806316dc000402982fa1f02012d07120f202bc840402383260b340a040138b860002008c69f000f494c0028067030d000600081d50002008c01483b7000e05dc0088013006a00940a58031000a080424b91550992097c0478f2e806b054ca378881122247d40a8401382a6052c0188013049616040a8892323f6219c26a401380e60562003c001029600c40028013017e16fc2f28007008200d42098571078603ec1cb4035829600c400380bf002600d408b81750ebe189201ac611029600c4002909707e6010400385e5017e00d431486c70e2d00d60a5801308ba1bb490285df1246249c8fd880703ca172407280548053008c000814b002600c42a480930c22243c21480bf076a189c22e81430ca1008e0148023012600bc3e18102804700040a58031000a004c02c805f0046179400391f700de01ac02d8413006a15ca035c025029600c400285330c060ddca4f80b080b7172c02d806a80df00940a58031000a05e4a4f837680b749c402d406b81c215c435e85e080b701d42d9402380b200040a9879d0c22016c03985cb0402008c2f786010bb251bc2b4841f03022204488883311920bac0e9405b82a6052c018824b0cee016a02fc14b00620e641df83bd02a6092c02dc5cb04d101660a5803100b20efc1de80ea80b3000402c800703e2016c03781d90d99016e0f8933919aa50d49e885d3029600c400280250a8213247de853122a10166012814b0062) (q (ReplayFast.packedGroup 6 0x3c00e805b0281002e03e80230016005a00ec00d29a6238c00840198cae048200ac03b002a091c816400f801a238c0098113008a1204323925f1d4a00640028139005a01a4267850701620384289800e803316b4a4d8643008d003603181b925fa01940028039061616b400e800d266e012c0ca8db525fa00f401c8018801b0034002810d08dd006600c894125f600aa00cc053003e0e0c0248019055235548614053886e06a41268af50396014a025c04b0291019695f8063a9a603da02fc143012e496c123907080bb03fc798401180be004402e829f1ec5017e8e491b329c63d6a02ecd550021013e79a8f331aaa3cda00fc01f020900760008005009e0072029cf8305523df2027c14b01820aa48a1404984a2006200fc01f01820aa48b64047800200fc240401fa2ca35548b04017829a3cd2005c1a7035a4062004c0f903523b92001c00b0006002405b8013217201cc3e280451a62020c3c9800b8012000c0058f4d1eaa35547ae400b8016091c14f91b48017470ca7191ae8013000c03b80010062033c3364007806a01d406d91a70092163427f834f02b6191c0038145018a15ba003c049290d000e00b8003000e00247ae8077041a00c49404009a9a6496c03a800108ca15849fd806d0211001e00b800301aa037a001c003000e4c24027800b223607ec029824300f2007c116914f237a011ca6080cb20763e4c247931711064a049cb8683210e3f6409d800906d604fc04e81368017002c027c003233a005e0188698801719cc34c92590016032c24040038006001e7a1803100b9000e123804f002e017c39c8003000e015c2c69037033a534c841405f802e091c00185ad00be001c061405fa34e023200bc2470006005c003805d019646f412b80d280bb004c02bd255091e190c05a401780fa0324066400780ea036c27f800702b6168492a848f002e33ba027c247232a01dc8d4404d89a61dc2025c04b1aaa0aa4812404ba05e0304814403b814e3b72013c0052629008603780330062000400280b30002054200ec001000a03648a4400f800248ac002800f0ce601fa007c0052456003a00ad4e31aaa3b72008d1b9048e3d42007c01d0042013a003c0bf01b616140ad4001802602540038001001e024c04a8067000d003e03b80150022001404a8093001e11ec04f915f228e04942988fc0802b004400280950126003c23d8007002a009c3848111235604943cc809b00d64622013c011012a024c007847b004e03448df812506f1009e0088005012a024c007847b000e00548dd91a51d4e3d940928799013601ac8c14011800e0054002849305a204c2003c0050096001c013807700220072013c00700960254049800f08f6001403b8057003a009c0508f5d233a3a9c8da4027824a015c03b80db00ea0254049800f08f6001c0258015000a018c3818fdb00761aec013804d00b900ee03b81251fb600ec02ec1cf2115015e03b804b000a4552026c09525fd00ee0dc85a5029d001e049805d000e0254049800f08f6013401d804b00ae476a025c0950126003c23d800500be00ec02e804d000e04b4386804a809b024c7fe804d264d017e04a805f00ca018c03b801100c1019604a80050e2601dc008812c80bf001402f80770041017e0028077009f477c386915a803b00848ec400f800a003c9158077003a00843218095009e476c8ec854b000e015e03091b9024a14c47ed404f800a003c9158077003a00843218095009e1c348ad854b000e04b2027c005001e48ac03b801d0042190c04a91df0a96001c025d1ab015e4702010c0210e0a1c4c8af4021a3b61c248aa401d80ee003c00a80050d5619bc338893b0252008400e800f0126001400a893b0cde01dc338812900420464375922b01fa039c07d803302de054a010c077000a00843cc809a804319bc03b8095000a005449d86750ce6024c87591a91f32456c13e83051842308a00ec0930a76008408c830501e9006e0b78494801f003c044801b003a025406e80e5012609b403783610f0a00cc02b877121aa125200ec09511a9003e03b8075000a344400780e90126006c00b843301621e8c3238015026238341f283d707d602a42d1856e801f025493c8015000a003c6888645012601dc0788107006201bc1b0804f0be213ac013801d02da012a027c6470f460054002804f012a49e40788d1100de0d840188077020e003c08f804b8066024c04a807b059202f4071808e801f02c43d1801501260254002847d001a002c90c804f001e01d42fd400f812a024c23e800f0c8e09b42b74011802a02540084007802a0254003402781b601d4006800b09d6013c0ad401581b601d404a801500ca19340138031091d009e00a80650c9a1914002812b02aa0254013804b002a0254095815500ee0194322864d004e028402f4061814646e48c8925b1ea1017e002812b0126005402f807702aa031a013c0950d6100560138015025602540378799006623f40564015806201dc037803300e2009c030814701721ee400a80bb01260b24362836e802b024c002809b03220dfc0c7844f0812005205cc5f50be602e205dc12b00ee01c40aa80bb018f02540684061817601dc037803300e20554095809501a2001404a812b02aa0184050c7130141018609180610342417205dc027012a123c92a864f002e) (ReplayFast.packedGroup 5 0x3dc4858797020201bc03e8115022e0c6410240098002000c3cc80f70082534a003c0010082000c3cc801080030004020803124aa004c0378003032e3dbca6987970012080c0174001800201040378099000e003c020801300de000c0008031001600540a0802f0f2e080a007c0030f2e1e6402080608017000c018806f028200bc1da81912525001e00187970f3201040378061127a001a001c00b000601bc004400b801601040378099001e1e4c02080030041002e0188041001e1a643c9800b0115003e0058041001e03dca69805f00360104018800b001e01bc00c800300be03dc48580a5272e01641c983671522078c59e40198082002c007806f001a00cc00d805e801f00c40cb8041003a002c0078018803b0074020806f0066026200ec00b008200c40cb81a3003d006e0d180a4803302ac012400b800601bc004800a802b00d403a80db0cae120423e864709fe0242005c06f0006050400280410026010c03980ef007e4f8c023813501d900260008140800701040188013002a015c00d805b024e002c00480030082006402f401b802a00c402086988033016c093806f006200bc00bc17d0cd9005602d81270016000c020808b00b6049c005800900de00c4017801510d6069200ac041002646f402d812700160024001806f006200bc00a859102de4aec2038d48801701bc0208098801301bc0188041061601bc001805b008200c40098101013600b4002816f001601cc0c883ef2736102413a805100321472001c031003601bc0c88657004610241e983d5005a0104000821300060e3c3c087d48007008c204801b005a00c403786570426000402d809b062a09d40c8840b0cda004c0b780410056534c017838b053608a48f8818f027a00743c687c513f6000c00b810f052e06b476080091dc63b6c75b8ee71db21c8c34586b3052a027401b401d803600c403781910716004c016816f0082016c01594d3003a00ba011c01b00b600c4037939b032100763cd801d0082008c0d481a700ba199200bc3210d8e005a016c05b006201bc4ca819080570004085401b80b601bc018802f0082004c01580010856113404c8407003500ae00080410ac201d40378031005e004c016802b0cb203943b28d9f02de4c6c6888d610812125495382b50a3d00ae0188041000201bc015802e805b00040378031005e0104075802b813203cc02a82ee80471254a69810f035a3b7c76c80af1db5005e040832b02ae021200ac0170029007632b819107161bfc3cd4017802e18fc0ce81ab053e419200bc015009e18fc0cf8ef51aaa3bc200ac03b002a40bc14f903480231e5c008400f80de))) (q (ReplayFast.packedGroup 2 0xc3cc8041006201bc00983bb001a05bc0cb8086800b00040018799008200c407b8005016600c40378009005e0502004c0030f320004020800900be00c400b40058082000c000879901ee002402f800b000a010401880030f2e01bc0099255001e0eec0b88202801f00c4014400b80061e6400080410062) (q (ReplayFast.packedGroup 1 0x4c02b80068003001400080030f320104009802702364a9c026807301de03b2002c04100de001404c806f0066002400180410f2e0082004c0050002) (ReplayFast.packedGroup 0 0x400280410062)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35166 : (runProg 6 (evenMask 217) (s35166,get4 s35166 0) p35166).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H4_R1_H4_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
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
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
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
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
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
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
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
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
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
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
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
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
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
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1481 := (m.upC 28 0 [20, 60] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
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
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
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
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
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
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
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
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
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
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2503 := (m.upC 48 0 [56, 16] (by decide))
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
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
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
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4113 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4145 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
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
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [60] 0 0 (by decide))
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
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6291 := (m.poolC false [10, 63] [60] 0 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6387 := (m.poolC false [17, 54] [60] 0 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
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
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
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
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [60] 0 0 (by decide))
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
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 63] [12] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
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
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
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
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h15 h16 h20 h39 h56 h64 h78 h79 h80 h103 h108 h120 h124
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u84 := (R u20 Z989 20)
  have u29 := Z1466
  have u93 := Z1467
  have u44 := (R u108 Z2242 108)
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u45 (R u39 (R u15 Z2397 15) 39) 45)
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u13 := (R u45 (R u29 (R u15 Z634 15) 29) 45)
  have good : Claims4 f s35166 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3328,Z7212,(R u1 Z5 1)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4403,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1508 29),Z5420,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 Z2331 45),Z6450,(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨Z163,Z3620,Z7371,Z163⟩,⟨Z1111,Z4707,Z1111,Z1111⟩,⟨Z1762,Z5601,Z1762,Z1762⟩,⟨(R u113 Z2558 113),Z6620,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u16 Z358 16),Z3852,Z7582,(R u16 Z358 16)⟩,⟨(R u56 Z1217 56),(R Z4919 u78 78),(R u56 Z1217 56),(R u56 Z1217 56)⟩,⟨Z1953,Z6016,Z1953,Z1953⟩,⟨(R (R Z2838 u103 103) u120 120),Z6794,(R (R Z2838 u103 103) u120 120),(R (R Z2838 u103 103) u120 120)⟩⟩,⟨⟨(R u15 Z531 15),Z4096,(R Z7722 u64 64),(R u15 Z531 15)⟩,⟨Z1393,(R Z5090 u78 78),Z1393,Z1393⟩,⟨Z2161,Z6204,Z2161,Z2161⟩,⟨(R u124 (R u108 Z3086 108) 124),Z6951,(R u124 (R u108 Z3086 108) 124),(R u124 (R u108 Z3086 108) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3420,Z7245,(R u65 Z30 65)⟩,⟨(R u20 Z942 20),Z4470,(R u20 Z942 20),(R u20 Z942 20)⟩,⟨(R u29 Z1566 29),Z5454,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u109 Z2411 109),Z6486,(R u109 Z2411 109),(R u109 Z2411 109)⟩⟩,⟨⟨(R u65 Z221 65),Z3672,(R Z7500 u64 64),(R u65 Z221 65)⟩,⟨Z1142,Z4750,Z1142,Z1142⟩,⟨Z1824,Z5667,Z1824,Z1824⟩,⟨(R u113 Z2614 113),Z6680,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z382,Z3881,Z7623,Z382⟩,⟨(R u93 Z1286 93),Z4970,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1976,Z6062,Z1976,Z1976⟩,⟨(R (R u56 Z2866 56) u64 64),Z6819,(R (R u56 Z2866 56) u64 64),(R (R u56 Z2866 56) u64 64)⟩⟩,⟨⟨(R u16 Z570 16),(R Z4142 u78 78),Z7757,(R u16 Z570 16)⟩,⟨(R u20 Z1418 20),(R Z5110 u78 78),(R u20 Z1418 20),(R u20 Z1418 20)⟩,⟨(R u108 Z2217 108),Z6256,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7083,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3500,(R Z7282 u64 64),(R u65 Z66 65)⟩,⟨(R u20 Z994 20),Z4533,(R u20 Z994 20),(R u20 Z994 20)⟩,⟨Z1643,Z5502,Z1643,Z1643⟩,⟨(R u49 Z2505 49),(R Z6532 u64 64),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z276,Z3718,(R Z7521 u64 64),Z276⟩,⟨Z1172,Z4806,Z1172,Z1172⟩,⟨Z1850,Z5809,Z1850,Z1850⟩,⟨Z2731,Z6731,Z2731,Z2731⟩⟩,⟨⟨(R u1 Z421 1),Z4002,Z7652,(R u1 Z421 1)⟩,⟨Z1329,Z4993,Z1329,Z1329⟩,⟨(R u39 Z2034 39),Z6114,(R u39 Z2034 39),(R u39 Z2034 39)⟩,⟨Z2979,Z6840,Z2979,Z2979⟩⟩,⟨⟨(R u108 Z607 108),(R Z4169 u78 78),(R Z7793 u64 64),(R u108 Z607 108)⟩,⟨(R Z1460 u84 84),(R Z5132 u78 78),(R Z1460 u84 84),(R Z1460 u84 84)⟩,⟨(R u108 Z2279 108),Z6362,(R u108 Z2279 108),(R u108 Z2279 108)⟩,⟨Z3209,(R Z7117 u64 64),Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3570,(R Z7342 u64 64),(R u65 Z115 65)⟩,⟨(R u20 Z1015 20),Z4602,(R u20 Z1015 20),(R u20 Z1015 20)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5553,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2522,Z6578,Z2522,Z2522⟩⟩,⟨⟨(R u39 Z310 39),Z3765,Z7553,(R u39 Z310 39)⟩,⟨Z1199,Z4871,Z1199,Z1199⟩,⟨Z1871,Z5980,Z1871,Z1871⟩,⟨(R Z2784 u120 120),Z6759,(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨Z483,(R Z4051 u78 78),Z7688,Z483⟩,⟨Z1359,Z5022,Z1359,Z1359⟩,⟨(R (R Z2079 u103 103) u120 120),Z6150,(R (R Z2079 u103 103) u120 120),(R (R Z2079 u103 103) u120 120)⟩,⟨(R u124 Z3026 124),Z6872,(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨(R u16 (R u15 Z784 15) 16),Z4332,Z7846,(R u16 (R u15 Z784 15) 16)⟩,⟨(R u93 Z1491 93),(R Z5158 u78 78),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2314 109),Z6410,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u124 Z3297 124),(R Z7166 u64 64),(R u124 Z3297 124),(R u124 Z3297 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3337,Z7224,(R u1 Z18 1)⟩,⟨(R u20 Z894 20),Z4422,(R u20 Z894 20),(R u20 Z894 20)⟩,⟨(R u93 Z1528 93),Z5430,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2335 45),Z6458,(R u45 Z2335 45),(R u45 Z2335 45)⟩⟩,⟨⟨Z178,Z3637,Z7384,Z178⟩,⟨Z1118,(R Z4733 u78 78),Z1118,Z1118⟩,⟨Z1774,Z5610,Z1774,Z1774⟩,⟨(R u49 Z2579 49),Z6656,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u16 Z362 16),Z3857,(R Z7587 u64 64),(R u16 Z362 16)⟩,⟨(R u56 Z1221 56),Z4954,(R u56 Z1221 56),(R u56 Z1221 56)⟩,⟨Z1960,Z6024,Z1960,Z1960⟩,⟨(R u56 Z2844 56),Z6801,(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩,⟨⟨Z546,Z4104,(R Z7729 u64 64),Z546⟩,⟨Z1403,(R Z5095 u78 78),Z1403,Z1403⟩,⟨(R u108 Z2174 108),Z6216,(R u108 Z2174 108),(R u108 Z2174 108)⟩,⟨(R u124 (R u108 Z3090 108) 124),Z6977,(R u124 (R u108 Z3090 108) 124),(R u124 (R u108 Z3090 108) 124)⟩⟩⟩,⟨⟨⟨Z35,Z3452,Z7251,Z35⟩,⟨Z979,Z4495,Z979,Z979⟩,⟨(R u93 Z1580 93),Z5464,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R (R (R Z2456 u44 44) u47 47) u64 64),Z6496,(R (R (R Z2456 u44 44) u47 47) u64 64),(R (R (R Z2456 u44 44) u47 47) u64 64)⟩⟩,⟨⟨(R u65 Z239 65),Z3680,Z7504,(R u65 Z239 65)⟩,⟨Z1146,(R Z4756 u78 78),Z1146,Z1146⟩,⟨Z1831,Z5701,Z1831,Z1831⟩,⟨Z2626,(R Z6688 u64 64),Z2626,Z2626⟩⟩,⟨⟨Z391,Z3885,Z7634,Z391⟩,⟨Z1304,Z4977,Z1304,Z1304⟩,⟨(R u39 Z1984 39),Z6072,(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨(R u113 Z2921 113),Z6824,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u16 Z577 16),(R Z4146 u78 78),(R Z7762 u64 64),(R u16 Z577 16)⟩,⟨(R u20 Z1427 20),(R Z5116 u78 78),(R u20 Z1427 20),(R u20 Z1427 20)⟩,⟨(R u108 Z2222 108),Z6272,(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨Z3158,Z7087,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3528,Z7307,(R u65 Z70 65)⟩,⟨(R u20 Z998 20),Z4546,(R u20 Z998 20),(R u20 Z998 20)⟩,⟨(R Z1653 u80 80),Z5520,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u113 Z2509 113),Z6538,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z286,Z3733,Z7527,Z286⟩,⟨Z1178,Z4815,Z1178,Z1178⟩,⟨Z1854,Z5845,Z1854,Z1854⟩,⟨(R u56 Z2750 56),Z6742,(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨Z455,Z4010,Z7661,Z455⟩,⟨Z1341,Z5002,Z1341,Z1341⟩,⟨(R u56 (R u39 Z2038 39) 56),Z6122,(R u56 (R u39 Z2038 39) 56),(R u56 (R u39 Z2038 39) 56)⟩,⟨(R u124 Z2987 124),(R Z6847 u64 64),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4182 u78 78),(R Z7807 u64 64),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1473 29),(R Z5138 u78 78),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u108 Z2283 108),Z6380,(R u108 Z2283 108),(R u108 Z2283 108)⟩,⟨(R Z3237 u47 47),Z7132,(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3578,Z7349,(R u65 Z125 65)⟩,⟨(R u29 Z1051 29),Z4620,(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z1734,Z5571,Z1734,Z1734⟩,⟨(R u49 Z2528 49),Z6586,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z332,Z3823,Z7559,Z332⟩,⟨Z1203,Z4896,Z1203,Z1203⟩,⟨(R u109 Z1917 109),Z5988,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u56 (R u39 Z2790 39) 56),(R Z6763 u64 64),(R u56 (R u39 Z2790 39) 56),(R u56 (R u39 Z2790 39) 56)⟩⟩,⟨⟨Z501,Z4070,Z7695,Z501⟩,⟨Z1376,Z5028,Z1376,Z1376⟩,⟨(R u45 Z2084 45),Z6164,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u124 Z3032 124),(R Z6877 u64 64),(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨(R u16 Z788 16),Z4351,(R u16 Z788 16),(R u16 Z788 16)⟩,⟨(R u93 Z1495 93),(R Z5164 u78 78),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2318 109),Z6418,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3306,Z7178,Z3306,Z3306⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3352,Z7235,(R u65 Z22 65)⟩,⟨Z928,Z4444,Z928,Z928⟩,⟨(R u93 Z1535 93),Z5436,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u45 Z2339 45),Z6470,(R u45 Z2339 45),(R u45 Z2339 45)⟩⟩,⟨⟨(R Z188 u84 84),Z3644,(R Z7394 u64 64),(R Z188 u84 84)⟩,⟨Z1128,Z4739,Z1128,Z1128⟩,⟨(R Z1813 u103 103),Z5623,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u49 Z2589 49),Z6664,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z366,Z3873,Z7599,Z366⟩,⟨Z1241,Z4959,Z1241,Z1241⟩,⟨Z1966,Z6034,Z1966,Z1966⟩,⟨(R u56 Z2852 56),Z6806,(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨(R Z561 u79 79),Z4118,(R Z7740 u64 64),(R Z561 u79 79)⟩,⟨Z1409,(R Z5101 u78 78),Z1409,Z1409⟩,⟨Z2182,(R Z6230 u64 64),Z2182,Z2182⟩,⟨(R u124 (R u108 Z3094 108) 124),(R Z7015 u64 64),(R u124 (R u108 Z3094 108) 124),(R u124 (R u108 Z3094 108) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3458,Z7260,(R u1 Z40 1)⟩,⟨(R Z984 u84 84),Z4511,(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R u93 Z1592 93),Z5476,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u108 Z2473 108),Z6504,(R u108 Z2473 108),(R u108 Z2473 108)⟩⟩,⟨⟨Z261,Z3686,Z7509,Z261⟩,⟨Z1154,(R Z4761 u78 78),Z1154,Z1154⟩,⟨(R Z1840 u44 44),Z5738,(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨(R (R Z2677 u84 84) u120 120),(R Z6708 u64 64),(R (R Z2677 u84 84) u120 120),(R (R Z2677 u84 84) u120 120)⟩⟩,⟨⟨(R Z400 u80 80),(R Z3979 u78 78),Z7640,(R Z400 u80 80)⟩,⟨Z1311,Z4981,Z1311,Z1311⟩,⟨(R u39 Z1996 39),Z6086,(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨Z2946,Z6829,Z2946,Z2946⟩⟩,⟨⟨Z593,(R Z4151 u78 78),Z7772,Z593⟩,⟨(R u124 Z1443 124),(R Z5121 u78 78),(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u108 Z2269 108),(R Z6291 u64 64),(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R Z3182 u64 64),Z7093,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3536,Z7311,(R u1 Z90 1)⟩,⟨(R u20 Z1002 20),Z4553,(R u20 Z1002 20),(R u20 Z1002 20)⟩,⟨(R Z1657 u80 80),Z5527,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u113 Z2513 113),Z6550,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R Z295 u78 78),Z3739,(R Z7538 u64 64),(R Z295 u78 78)⟩,⟨Z1182,Z4825,Z1182,Z1182⟩,⟨(R u108 Z1858 108),Z5958,(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨Z2770,Z6748,Z2770,Z2770⟩⟩,⟨⟨Z471,Z4030,Z7674,Z471⟩,⟨Z1348,Z5007,Z1348,Z1348⟩,⟨(R u56 Z2046 56),Z6130,(R u56 Z2046 56),(R u56 Z2046 56)⟩,⟨Z2999,(R Z6855 u64 64),Z2999,Z2999⟩⟩,⟨⟨(R u16 (R u15 Z730 15) 16),(R Z4187 u78 78),(R Z7811 u64 64),(R u16 (R u15 Z730 15) 16)⟩,⟨(R u29 (R Z1483 u13 13) 29),(R Z5143 u78 78),(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨(R u124 (R u108 Z2287 108) 124),Z6387,(R u124 (R u108 Z2287 108) 124),(R u124 (R u108 Z2287 108) 124)⟩,⟨Z3259,Z7146,Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3594,Z7354,(R u65 Z129 65)⟩,⟨(R u93 Z1076 93),Z4656,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1750,Z5580,Z1750,Z1750⟩,⟨(R u113 Z2550 113),(R Z6600 u64 64),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R (R Z350 u79 79) u103 103),Z3830,Z7569,(R (R Z350 u79 79) u103 103)⟩,⟨(R u20 Z1207 20),(R Z4908 u78 78),(R u20 Z1207 20),(R u20 Z1207 20)⟩,⟨Z1937,Z5996,Z1937,Z1937⟩,⟨(R u39 Z2801 39),Z6770,(R u39 Z2801 39),(R u39 Z2801 39)⟩⟩,⟨⟨Z509,Z4078,(R Z7704 u64 64),Z509⟩,⟨Z1383,Z5042,Z1383,Z1383⟩,⟨Z2136,Z6178,Z2136,Z2136⟩,⟨Z3051,Z6893,Z3051,Z3051⟩⟩,⟨⟨(R u16 Z792 16),Z4366,(R u16 Z792 16),(R u16 Z792 16)⟩,⟨(R u93 Z1499 93),(R Z5177 u78 78),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2322 109),Z6430,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3318,Z7185,Z3318,Z3318⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3375,Z7240,(R u65 Z26 65)⟩,⟨(R Z933 u84 84),Z4452,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u29 (R u15 Z1556 15) 29),Z5442,(R u29 (R u15 Z1556 15) 29),(R u29 (R u15 Z1556 15) 29)⟩,⟨(R u109 Z2360 109),Z6478,(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨(R Z192 u84 84),Z3652,Z7493,(R Z192 u84 84)⟩,⟨Z1137,Z4744,Z1137,Z1137⟩,⟨Z1818,Z5645,Z1818,Z1818⟩,⟨(R u113 Z2604 113),(R Z6672 u64 64),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u16 Z370 16),Z3877,(R Z7611 u64 64),(R u16 Z370 16)⟩,⟨(R (R Z1253 u84 84) u120 120),Z4965,(R (R Z1253 u84 84) u120 120),(R (R Z1253 u84 84) u120 120)⟩,⟨Z1972,Z6052,Z1972,Z1972⟩,⟨(R (R u56 Z2862 56) u64 64),Z6814,(R (R u56 Z2862 56) u64 64),(R (R u56 Z2862 56) u64 64)⟩⟩,⟨⟨Z565,(R Z4132 u78 78),Z7746,Z565⟩,⟨Z1413,(R Z5105 u78 78),Z1413,Z1413⟩,⟨Z2209,Z6246,Z2209,Z2209⟩,⟨(R u124 (R u108 Z3098 108) 124),(R Z7030 u64 64),(R u124 (R u108 Z3098 108) 124),(R u124 (R u108 Z3098 108) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3464,Z7268,(R u65 Z62 65)⟩,⟨(R u20 Z990 20),Z4518,(R u20 Z990 20),(R u20 Z990 20)⟩,⟨(R Z1628 u64 64),Z5489,(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u49 Z2494 49),Z6516,(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨Z268,Z3710,Z7514,Z268⟩,⟨Z1167,(R Z4767 u78 78),Z1167,Z1167⟩,⟨(R u108 Z1846 108),Z5781,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u113 Z2714 113),Z6719,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R Z404 u80 80),Z3992,Z7646,(R Z404 u80 80)⟩,⟨Z1322,Z4989,Z1322,Z1322⟩,⟨(R (R u39 Z2002 39) u47 47),(R Z6100 u64 64),(R (R u39 Z2002 39) u47 47),(R (R u39 Z2002 39) u47 47)⟩,⟨(R Z2968 u60 60),Z6834,(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩,⟨⟨(R u108 Z600 108),(R Z4163 u78 78),(R Z7786 u64 64),(R u108 Z600 108)⟩,⟨Z1451,(R Z5127 u78 78),Z1451,Z1451⟩,⟨(R u108 Z2275 108),Z6354,(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨Z3205,(R Z7106 u64 64),Z3205,Z3205⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3543,Z7332,(R u1 Z101 1)⟩,⟨(R u20 Z1006 20),Z4583,(R u20 Z1006 20),(R u20 Z1006 20)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5535,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2517 113),Z6558,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R Z299 u78 78),Z3759,Z7543,(R Z299 u78 78)⟩,⟨Z1195,Z4844,Z1195,Z1195⟩,⟨(R u108 Z1862 108),Z5968,(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨Z2780,Z6754,Z2780,Z2780⟩⟩,⟨⟨Z478,Z4044,Z7680,Z478⟩,⟨Z1355,Z5015,Z1355,Z1355⟩,⟨Z2069,Z6138,Z2069,Z2069⟩,⟨(R Z3022 u60 60),Z6861,(R Z3022 u60 60),(R Z3022 u60 60)⟩⟩,⟨⟨(R u16 (R u15 Z780 15) 16),Z4318,(R Z7836 u64 64),(R u16 (R u15 Z780 15) 16)⟩,⟨(R u93 Z1487 93),(R Z5150 u78 78),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2306 45),Z6402,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u124 Z3291 124),Z7158,(R u124 Z3291 124),(R u124 Z3291 124)⟩⟩⟩,⟨⟨⟨(R u20 Z157 20),Z3614,Z7362,(R u20 Z157 20)⟩,⟨Z1091,Z4702,Z1091,Z1091⟩,⟨Z1757,Z5593,Z1757,Z1757⟩,⟨(R u113 Z2554 113),Z6612,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z354,Z3845,Z7574,Z354⟩,⟨(R u20 Z1212 20),(R Z4912 u78 78),(R u20 Z1212 20),(R u20 Z1212 20)⟩,⟨Z1947,Z6008,Z1947,Z1947⟩,⟨(R (R Z2834 u103 103) u120 120),Z6775,(R (R Z2834 u103 103) u120 120),(R (R Z2834 u103 103) u120 120)⟩⟩,⟨⟨(R u15 Z513 15),Z4084,(R Z7711 u64 64),(R u15 Z513 15)⟩,⟨Z1388,Z5050,Z1388,Z1388⟩,⟨Z2156,Z6190,Z2156,Z2156⟩,⟨(R u124 Z3082 124),Z6911,(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4382,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1504 29),(R Z5185 u78 78),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2326 109),Z6438,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3323,Z7204,Z3323,Z3323⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3331,(R Z7214 u64 64),(R u1 Z8 1)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4404,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1509 29),Z5425,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 Z2332 45),Z6452,(R u45 Z2332 45),(R u45 Z2332 45)⟩⟩,⟨⟨Z172,Z3632,Z7372,Z172⟩,⟨Z1114,Z4708,Z1114,Z1114⟩,⟨Z1763,Z5603,Z1763,Z1763⟩,⟨Z2575,Z6624,Z2575,Z2575⟩⟩,⟨⟨Z359,Z3854,Z7583,Z359⟩,⟨(R u20 Z1218 20),(R Z4920 u78 78),(R u20 Z1218 20),(R u20 Z1218 20)⟩,⟨Z1954,Z6018,Z1954,Z1954⟩,⟨(R Z2839 u103 103),Z6795,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨Z536,Z4098,Z7723,Z536⟩,⟨Z1394,(R Z5091 u78 78),Z1394,Z1394⟩,⟨(R Z2162 u44 44),Z6210,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R u124 Z3087 124),Z6953,(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3427,(R Z7247 u64 64),(R u65 Z31 65)⟩,⟨(R u20 Z943 20),Z4471,(R u20 Z943 20),(R u20 Z943 20)⟩,⟨(R u29 (R u15 Z1567 15) 29),Z5455,(R u29 (R u15 Z1567 15) 29),(R u29 (R u15 Z1567 15) 29)⟩,⟨(R u109 Z2420 109),(R Z6490 u64 64),(R u109 Z2420 109),(R u109 Z2420 109)⟩⟩,⟨⟨(R u65 Z226 65),Z3675,Z7501,(R u65 Z226 65)⟩,⟨Z1143,(R Z4753 u78 78),Z1143,Z1143⟩,⟨Z1825,Z5674,Z1825,Z1825⟩,⟨(R u113 Z2615 113),Z6682,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z385,Z3882,Z7625,Z385⟩,⟨(R u93 Z1287 93),Z4972,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u39 Z1978 39),Z6066,(R u39 Z1978 39),(R u39 Z1978 39)⟩,⟨(R u49 Z2895 49),Z6820,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u16 Z571 16),(R Z4143 u78 78),(R Z7758 u64 64),(R u16 Z571 16)⟩,⟨(R u20 Z1421 20),(R Z5113 u78 78),(R u20 Z1421 20),(R u20 Z1421 20)⟩,⟨(R u108 Z2218 108),Z6258,(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z7084,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3506,Z7285,(R u65 Z67 65)⟩,⟨(R u20 Z995 20),Z4534,(R u20 Z995 20),(R u20 Z995 20)⟩,⟨Z1645,Z5508,Z1645,Z1645⟩,⟨(R u113 Z2506 113),Z6534,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z277,Z3719,Z7522,Z277⟩,⟨Z1173,Z4808,Z1173,Z1173⟩,⟨Z1851,Z5810,Z1851,Z1851⟩,⟨Z2734,Z6735,Z2734,Z2734⟩⟩,⟨⟨(R u65 Z434 65),Z4006,Z7654,(R u65 Z434 65)⟩,⟨Z1330,Z4997,Z1330,Z1330⟩,⟨(R u39 Z2035 39),Z6115,(R u39 Z2035 39),(R u39 Z2035 39)⟩,⟨(R u124 Z2983 124),Z6843,(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩,⟨⟨(R u108 Z611 108),(R Z4170 u78 78),Z7803,(R u108 Z611 108)⟩,⟨(R u29 Z1468 29),(R Z5133 u78 78),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u124 (R u108 Z2280 108) 124),Z6366,(R u124 (R u108 Z2280 108) 124),(R u124 (R u108 Z2280 108) 124)⟩,⟨Z3211,Z7123,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3572,Z7343,(R u65 Z116 65)⟩,⟨Z1042,Z4604,Z1042,Z1042⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5554,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2523 49),Z6580,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u39 (R u15 Z315 15) 39),Z3767,Z7554,(R u39 (R u15 Z315 15) 39)⟩,⟨Z1200,Z4874,Z1200,Z1200⟩,⟨(R u45 (R u39 Z1873 39) 45),Z5982,(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨Z2785,Z6760,Z2785,Z2785⟩⟩,⟨⟨Z485,(R Z4052 u78 78),Z7689,Z485⟩,⟨Z1360,Z5023,Z1360,Z1360⟩,⟨(R (R Z2080 u103 103) u120 120),Z6152,(R (R Z2080 u103 103) u120 120),(R (R Z2080 u103 103) u120 120)⟩,⟨(R u124 Z3029 124),(R Z6873 u64 64),(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨(R u16 (R u15 Z785 15) 16),Z4334,(R Z7847 u64 64),(R u16 (R u15 Z785 15) 16)⟩,⟨(R u93 Z1492 93),(R Z5159 u78 78),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2315 109),Z6412,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3300,(R Z7169 u64 64),Z3300,Z3300⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3339,Z7232,(R u65 Z19 65)⟩,⟨Z908,Z4426,Z908,Z908⟩,⟨(R u93 Z1530 93),Z5431,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u45 Z2336 45),Z6460,(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨Z180,Z3639,(R Z7387 u64 64),Z180⟩,⟨Z1119,Z4736,Z1119,Z1119⟩,⟨Z1789,Z5612,Z1789,Z1789⟩,⟨(R u49 Z2586 49),Z6658,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z363,Z3861,Z7591,Z363⟩,⟨Z1229,Z4955,Z1229,Z1229⟩,⟨Z1961,(R Z6026 u64 64),Z1961,Z1961⟩,⟨(R u56 Z2846 56),Z6802,(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨Z548,Z4113,Z7733,Z548⟩,⟨Z1406,(R Z5096 u78 78),Z1406,Z1406⟩,⟨(R u108 Z2176 108),Z6218,(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨(R u124 Z3091 124),Z6988,(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3454,Z7253,(R u1 Z36 1)⟩,⟨Z980,Z4496,Z980,Z980⟩,⟨(R u93 Z1581 93),Z5468,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u108 Z2466 108),Z6498,(R u108 Z2466 108),(R u108 Z2466 108)⟩⟩,⟨⟨Z244,Z3682,Z7506,Z244⟩,⟨Z1147,(R Z4757 u78 78),Z1147,Z1147⟩,⟨Z1834,Z5712,Z1834,Z1834⟩,⟨Z2628,(R Z6698 u64 64),Z2628,Z2628⟩⟩,⟨⟨Z392,Z3886,Z7635,Z392⟩,⟨Z1307,Z4978,Z1307,Z1307⟩,⟨(R u39 Z1987 39),Z6078,(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨(R u113 Z2927 113),Z6825,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z579,(R Z4147 u78 78),(R Z7765 u64 64),Z579⟩,⟨(R u20 Z1430 20),(R Z5117 u78 78),(R u20 Z1430 20),(R u20 Z1430 20)⟩,⟨(R u108 Z2223 108),Z6274,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R Z3179 u64 64),Z7089,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3530,Z7308,(R u65 Z71 65)⟩,⟨(R u20 Z999 20),Z4547,(R u20 Z999 20),(R u20 Z999 20)⟩,⟨Z1654,Z5521,Z1654,Z1654⟩,⟨(R u113 Z2510 113),Z6540,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z289,Z3735,Z7531,Z289⟩,⟨Z1179,Z4816,Z1179,Z1179⟩,⟨(R u108 Z1855 108),Z5846,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨Z2754,Z6743,Z2754,Z2754⟩⟩,⟨⟨Z459,Z4012,Z7662,Z459⟩,⟨Z1342,Z5003,Z1342,Z1342⟩,⟨(R u56 (R u39 Z2040 39) 56),Z6124,(R u56 (R u39 Z2040 39) 56),(R u56 (R u39 Z2040 39) 56)⟩,⟨(R u124 Z2988 124),Z6848,(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨(R u16 Z682 16),(R Z4183 u78 78),Z7808,(R u16 Z682 16)⟩,⟨(R u29 Z1474 29),(R Z5139 u78 78),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u124 (R u108 Z2284 108) 124),Z6382,(R u124 (R u108 Z2284 108) 124),(R u124 (R u108 Z2284 108) 124)⟩,⟨Z3242,Z7137,Z3242,Z3242⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3589,Z7351,(R u65 Z126 65)⟩,⟨(R u29 Z1056 29),Z4650,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1735,Z5572,Z1735,Z1735⟩,⟨(R u49 Z2530 49),Z6588,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R Z347 u79 79),Z3826,(R Z7560 u64 64),(R Z347 u79 79)⟩,⟨Z1204,Z4897,Z1204,Z1204⟩,⟨(R Z1920 u103 103),Z5990,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u56 (R u39 Z2795 39) 56),Z6765,(R u56 (R u39 Z2795 39) 56),(R u56 (R u39 Z2795 39) 56)⟩⟩,⟨⟨(R Z506 u78 78),Z4071,Z7697,(R Z506 u78 78)⟩,⟨Z1380,Z5036,Z1380,Z1380⟩,⟨(R u109 Z2116 109),(R Z6166 u64 64),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u124 Z3034 124),(R Z6880 u64 64),(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨(R u16 Z789 16),Z4352,(R u16 Z789 16),(R u16 Z789 16)⟩,⟨(R u93 Z1496 93),(R Z5172 u78 78),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2319 109),Z6420,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u124 Z3309 124),Z7179,(R u124 Z3309 124),(R u124 Z3309 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3359,(R Z7237 u64 64),(R u65 Z23 65)⟩,⟨(R Z930 u84 84),Z4446,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1553,Z5437,Z1553,Z1553⟩,⟨(R u109 Z2356 109),Z6472,(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨Z189,Z3647,Z7489,Z189⟩,⟨Z1132,Z4740,Z1132,Z1132⟩,⟨(R Z1814 u103 103),Z5632,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u49 Z2590 49),Z6666,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u16 Z367 16),Z3874,Z7600,(R u16 Z367 16)⟩,⟨(R (R Z1249 u84 84) u120 120),Z4960,(R (R Z1249 u84 84) u120 120),(R (R Z1249 u84 84) u120 120)⟩,⟨Z1968,Z6036,Z1968,Z1968⟩,⟨(R u56 Z2853 56),Z6807,(R u56 Z2853 56),(R u56 Z2853 56)⟩⟩,⟨⟨Z562,Z4119,Z7742,Z562⟩,⟨Z1410,(R Z5102 u78 78),Z1410,Z1410⟩,⟨Z2187,(R Z6232 u64 64),Z2187,Z2187⟩,⟨(R u124 (R u108 Z3095 108) 124),Z7022,(R u124 (R u108 Z3095 108) 124),(R u124 (R u108 Z3095 108) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3460,Z7261,(R u1 Z42 1)⟩,⟨(R Z985 u84 84),Z4514,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R u93 Z1594 93),Z5479,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u108 Z2478 108),Z6510,(R u108 Z2478 108),(R u108 Z2478 108)⟩⟩,⟨⟨Z262,Z3688,Z7510,Z262⟩,⟨Z1155,(R Z4762 u78 78),Z1155,Z1155⟩,⟨Z1841,Z5745,Z1841,Z1841⟩,⟨(R u49 Z2682 49),(R Z6712 u64 64),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R Z401 u80 80),(R Z3980 u78 78),(R Z7642 u64 64),(R Z401 u80 80)⟩,⟨Z1316,Z4982,Z1316,Z1316⟩,⟨(R (R u39 Z1998 39) u47 47),Z6088,(R (R u39 Z1998 39) u47 47),(R (R u39 Z1998 39) u47 47)⟩,⟨Z2953,Z6830,Z2953,Z2953⟩⟩,⟨⟨Z594,(R Z4152 u78 78),(R Z7775 u64 64),Z594⟩,⟨Z1445,(R Z5122 u78 78),Z1445,Z1445⟩,⟨(R u124 (R u108 Z2271 108) 124),(R Z6292 u64 64),(R u124 (R u108 Z2271 108) 124),(R u124 (R u108 Z2271 108) 124)⟩,⟨Z3183,(R Z7094 u64 64),Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3538,Z7312,(R u1 Z91 1)⟩,⟨(R u20 Z1003 20),Z4556,(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨(R Z1658 u80 80),Z5530,(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u113 Z2514 113),Z6552,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z296,Z3741,Z7540,Z296⟩,⟨Z1184,Z4826,Z1184,Z1184⟩,⟨(R u108 Z1859 108),Z5960,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨Z2777,Z6750,Z2777,Z2777⟩⟩,⟨⟨Z472,Z4031,Z7675,Z472⟩,⟨Z1350,Z5010,Z1350,Z1350⟩,⟨(R u56 Z2047 56),Z6132,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨Z3011,Z6857,Z3011,Z3011⟩⟩,⟨⟨(R (R u15 (R Z750 u13 13) 15) u47 47),(R Z4188 u78 78),(R Z7814 u64 64),(R (R u15 (R Z750 u13 13) 15) u47 47)⟩,⟨(R u93 Z1484 93),(R Z5146 u78 78),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u124 (R u108 Z2288 108) 124),Z6388,(R u124 (R u108 Z2288 108) 124),(R u124 (R u108 Z2288 108) 124)⟩,⟨Z3260,Z7147,Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3595,Z7356,(R u65 Z130 65)⟩,⟨(R u93 Z1077 93),Z4670,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1751,Z5586,Z1751,Z1751⟩,⟨(R u113 Z2551 113),Z6606,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R (R Z351 u79 79) u103 103),Z3831,Z7570,(R (R Z351 u79 79) u103 103)⟩,⟨(R u56 (R u20 Z1208 20) 56),(R Z4909 u78 78),(R u56 (R u20 Z1208 20) 56),(R u56 (R u20 Z1208 20) 56)⟩,⟨Z1940,Z5998,Z1940,Z1940⟩,⟨(R u39 Z2807 39),Z6771,(R u39 Z2807 39),(R u39 Z2807 39)⟩⟩,⟨⟨(R Z510 u78 78),Z4079,Z7706,(R Z510 u78 78)⟩,⟨Z1384,Z5045,Z1384,Z1384⟩,⟨Z2144,Z6182,Z2144,Z2144⟩,⟨(R u124 Z3079 124),Z6896,(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨(R u16 Z793 16),Z4370,(R u16 Z793 16),(R u16 Z793 16)⟩,⟨Z1500,(R Z5178 u78 78),Z1500,Z1500⟩,⟨(R u109 Z2323 109),Z6432,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3319,(R Z7187 u64 64),Z3319,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3376,Z7242,(R u65 Z27 65)⟩,⟨Z934,Z4462,Z934,Z934⟩,⟨(R u29 Z1557 29),Z5447,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u109 Z2361 109),Z6480,(R u109 Z2361 109),(R u109 Z2361 109)⟩⟩,⟨⟨(R Z193 u84 84),Z3653,Z7495,(R Z193 u84 84)⟩,⟨Z1138,Z4745,Z1138,Z1138⟩,⟨Z1819,Z5646,Z1819,Z1819⟩,⟨(R u113 Z2605 113),Z6674,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u16 Z371 16),Z3878,Z7618,(R u16 Z371 16)⟩,⟨Z1254,Z4966,Z1254,Z1254⟩,⟨Z1973,Z6054,Z1973,Z1973⟩,⟨(R u56 Z2863 56),Z6815,(R u56 Z2863 56),(R u56 Z2863 56)⟩⟩,⟨⟨(R u16 Z566 16),(R Z4134 u78 78),(R Z7747 u64 64),(R u16 Z566 16)⟩,⟨Z1414,(R Z5106 u78 78),Z1414,Z1414⟩,⟨(R (R Z2210 u44 44) u47 47),Z6248,(R (R Z2210 u44 44) u47 47),(R (R Z2210 u44 44) u47 47)⟩,⟨(R u124 Z3100 124),Z7039,(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3465,Z7278,(R u65 Z63 65)⟩,⟨(R u20 Z991 20),Z4520,(R u20 Z991 20),(R u20 Z991 20)⟩,⟨Z1637,Z5493,Z1637,Z1637⟩,⟨(R u49 Z2496 49),Z6518,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z269,Z3712,Z7516,Z269⟩,⟨Z1169,Z4799,Z1169,Z1169⟩,⟨Z1847,Z5782,Z1847,Z1847⟩,⟨(R u113 Z2719 113),Z6723,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R Z405 u80 80),Z3994,Z7647,(R Z405 u80 80)⟩,⟨Z1323,Z4990,Z1323,Z1323⟩,⟨Z2030,Z6102,Z2030,Z2030⟩,⟨(R Z2970 u60 60),Z6835,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R u108 Z601 108),(R Z4164 u78 78),Z7787,(R u108 Z601 108)⟩,⟨(R u124 Z1452 124),(R Z5128 u78 78),(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u124 (R u108 Z2276 108) 124),Z6356,(R u124 (R u108 Z2276 108) 124),(R u124 (R u108 Z2276 108) 124)⟩,⟨Z3206,Z7110,Z3206,Z3206⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3563,Z7334,(R u1 Z102 1)⟩,⟨(R u20 Z1007 20),Z4584,(R u20 Z1007 20),(R u20 Z1007 20)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5537,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2518 113),(R Z6566 u64 64),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z300,Z3761,Z7544,Z300⟩,⟨Z1196,Z4854,Z1196,Z1196⟩,⟨Z1863,Z5974,Z1863,Z1863⟩,⟨(R Z2781 u120 120),Z6755,(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨Z480,Z4046,(R Z7681 u64 64),Z480⟩,⟨Z1356,Z5016,Z1356,Z1356⟩,⟨Z2071,Z6140,Z2071,Z2071⟩,⟨(R Z3023 u60 60),(R Z6862 u64 64),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R u16 (R u15 Z781 15) 16),Z4322,(R Z7839 u64 64),(R u16 (R u15 Z781 15) 16)⟩,⟨(R u93 Z1488 93),(R Z5152 u78 78),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2309 45),Z6404,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3293,(R Z7162 u64 64),Z3293,Z3293⟩⟩⟩,⟨⟨⟨Z159,Z3615,Z7364,Z159⟩,⟨Z1095,Z4703,Z1095,Z1095⟩,⟨Z1759,Z5596,Z1759,Z1759⟩,⟨(R u113 Z2555 113),Z6614,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u16 Z355 16),Z3847,Z7575,(R u16 Z355 16)⟩,⟨(R u20 Z1213 20),(R Z4914 u78 78),(R u20 Z1213 20),(R u20 Z1213 20)⟩,⟨Z1948,Z6010,Z1948,Z1948⟩,⟨(R Z2835 u120 120),Z6777,(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨(R u15 Z518 15),Z4088,Z7718,(R u15 Z518 15)⟩,⟨Z1390,Z5056,Z1390,Z1390⟩,⟨(R Z2157 u44 44),Z6194,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R u124 Z3083 124),Z6947,(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4386,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1505 29),(R Z5186 u78 78),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2328 109),Z6444,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3325,Z7206,Z3325,Z3325⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z3333,Z7215,(R u1 Z14 1)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4414,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1510 29),Z5426,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u45 Z2333 45),Z6454,(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨Z174,Z3633,Z7373,Z174⟩,⟨Z1116,Z4730,Z1116,Z1116⟩,⟨Z1765,Z5606,Z1765,Z1765⟩,⟨(R u49 Z2576 49),(R Z6628 u64 64),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z360,Z3855,Z7584,Z360⟩,⟨(R u56 (R u20 Z1219 20) 56),Z4952,(R u56 (R u20 Z1219 20) 56),(R u56 (R u20 Z1219 20) 56)⟩,⟨Z1956,Z6020,Z1956,Z1956⟩,⟨(R u56 Z2841 56),Z6798,(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨Z541,Z4102,Z7725,Z541⟩,⟨Z1395,(R Z5092 u78 78),Z1395,Z1395⟩,⟨(R u108 Z2164 108),Z6212,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R u124 (R u108 Z3088 108) 124),Z6960,(R u124 (R u108 Z3088 108) 124),(R u124 (R u108 Z3088 108) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3430,Z7248,(R u65 Z32 65)⟩,⟨(R u20 Z944 20),Z4486,(R u20 Z944 20),(R u20 Z944 20)⟩,⟨(R u29 Z1568 29),Z5457,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R (R Z2433 u79 79) u103 103),(R Z6492 u64 64),(R (R Z2433 u79 79) u103 103),(R (R Z2433 u79 79) u103 103)⟩⟩,⟨⟨(R u65 Z227 65),Z3677,Z7502,(R u65 Z227 65)⟩,⟨Z1144,(R Z4754 u78 78),Z1144,Z1144⟩,⟨Z1828,Z5675,Z1828,Z1828⟩,⟨(R u113 Z2616 113),Z6684,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z386,Z3883,(R Z7626 u64 64),Z386⟩,⟨(R u93 Z1292 93),Z4973,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u39 Z1981 39),Z6068,(R u39 Z1981 39),(R u39 Z1981 39)⟩,⟨(R u49 Z2901 49),Z6821,(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩,⟨⟨Z573,(R Z4144 u78 78),Z7759,Z573⟩,⟨(R u20 Z1424 20),(R Z5114 u78 78),(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨(R u108 Z2219 108),Z6260,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7085,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3510,(R Z7286 u64 64),(R u65 Z68 65)⟩,⟨(R u20 Z996 20),Z4535,(R u20 Z996 20),(R u20 Z996 20)⟩,⟨Z1647,Z5516,Z1647,Z1647⟩,⟨(R u113 Z2507 113),Z6535,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z283,Z3721,Z7523,Z283⟩,⟨Z1175,Z4811,Z1175,Z1175⟩,⟨(R u108 Z1852 108),Z5816,(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨(R u56 Z2748 56),Z6736,(R u56 Z2748 56),(R u56 Z2748 56)⟩⟩,⟨⟨(R u65 Z441 65),Z4007,Z7655,(R u65 Z441 65)⟩,⟨Z1333,Z5000,Z1333,Z1333⟩,⟨(R u56 (R u39 Z2036 39) 56),Z6118,(R u56 (R u39 Z2036 39) 56),(R u56 (R u39 Z2036 39) 56)⟩,⟨(R u124 Z2984 124),Z6844,(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩,⟨⟨(R Z612 u80 80),(R Z4171 u78 78),Z7804,(R Z612 u80 80)⟩,⟨(R u29 Z1469 29),(R Z5136 u78 78),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u108 Z2281 108),Z6368,(R u108 Z2281 108),(R u108 Z2281 108)⟩,⟨(R (R Z3234 u47 47) u64 64),Z7124,(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3575,Z7344,(R u65 Z117 65)⟩,⟨(R u29 Z1044 29),Z4614,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1712,Z5557,Z1712,Z1712⟩,⟨(R u49 Z2525 49),Z6582,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u39 (R u15 Z320 15) 39),Z3773,(R Z7556 u64 64),(R u39 (R u15 Z320 15) 39)⟩,⟨Z1201,Z4884,Z1201,Z1201⟩,⟨(R u109 Z1905 109),Z5984,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R Z2786 u120 120),Z6761,(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨Z488,Z4062,Z7691,Z488⟩,⟨Z1368,Z5024,Z1368,Z1368⟩,⟨(R (R Z2081 u103 103) u120 120),Z6154,(R (R Z2081 u103 103) u120 120),(R (R Z2081 u103 103) u120 120)⟩,⟨(R u124 Z3030 124),Z6874,(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨(R u16 (R u15 Z786 15) 16),Z4336,(R Z7848 u64 64),(R u16 (R u15 Z786 15) 16)⟩,⟨(R u93 Z1493 93),(R Z5160 u78 78),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2316 109),Z6414,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u124 Z3302 124),Z7174,(R u124 Z3302 124),(R u124 Z3302 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3341,Z7233,(R u65 Z20 65)⟩,⟨Z926,Z4427,Z926,Z926⟩,⟨(R u93 Z1531 93),Z5432,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2337 45),Z6462,(R u45 Z2337 45),(R u45 Z2337 45)⟩⟩,⟨⟨Z182,Z3641,Z7390,Z182⟩,⟨Z1121,Z4737,Z1121,Z1121⟩,⟨Z1811,Z5618,Z1811,Z1811⟩,⟨(R u49 Z2587 49),Z6660,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u16 Z364 16),Z3866,Z7592,(R u16 Z364 16)⟩,⟨Z1230,Z4956,Z1230,Z1230⟩,⟨Z1962,(R Z6028 u64 64),Z1962,Z1962⟩,⟨(R u56 Z2847 56),Z6803,(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩,⟨⟨(R Z559 u79 79),Z4114,Z7736,(R Z559 u79 79)⟩,⟨Z1407,(R Z5097 u78 78),Z1407,Z1407⟩,⟨(R u108 Z2177 108),Z6220,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R u124 (R u108 Z3092 108) 124),Z7010,(R u124 (R u108 Z3092 108) 124),(R u124 (R u108 Z3092 108) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3455,Z7257,(R u1 Z37 1)⟩,⟨Z982,Z4506,Z982,Z982⟩,⟨(R u93 Z1583 93),Z5474,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u108 Z2467 108),Z6500,(R u108 Z2467 108),(R u108 Z2467 108)⟩⟩,⟨⟨Z247,Z3683,Z7507,Z247⟩,⟨Z1148,(R Z4758 u78 78),Z1148,Z1148⟩,⟨Z1837,Z5720,Z1837,Z1837⟩,⟨(R u56 (R u20 Z2647 20) 56),(R Z6700 u64 64),(R u56 (R u20 Z2647 20) 56),(R u56 (R u20 Z2647 20) 56)⟩⟩,⟨⟨Z395,Z3974,Z7637,Z395⟩,⟨Z1309,Z4979,Z1309,Z1309⟩,⟨(R u39 Z1990 39),Z6080,(R u39 Z1990 39),(R u39 Z1990 39)⟩,⟨(R u113 Z2933 113),Z6826,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u16 Z582 16),(R Z4148 u78 78),Z7770,(R u16 Z582 16)⟩,⟨Z1440,(R Z5118 u78 78),Z1440,Z1440⟩,⟨(R u108 Z2224 108),Z6278,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R Z3180 u64 64),Z7091,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩,⟨⟨⟨Z88,Z3531,Z7309,Z88⟩,⟨(R u20 Z1000 20),Z4550,(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨(R Z1655 u80 80),Z5523,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2511 113),Z6546,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z292,Z3737,Z7533,Z292⟩,⟨Z1180,Z4819,Z1180,Z1180⟩,⟨Z1856,Z5868,Z1856,Z1856⟩,⟨Z2768,Z6744,Z2768,Z2768⟩⟩,⟨⟨Z462,Z4016,Z7663,Z462⟩,⟨Z1344,Z5005,Z1344,Z1344⟩,⟨(R u56 Z2042 56),Z6126,(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨Z2990,Z6851,Z2990,Z2990⟩⟩,⟨⟨(R Z696 u13 13),(R Z4184 u78 78),Z7809,(R Z696 u13 13)⟩,⟨(R u29 Z1477 29),(R Z5141 u78 78),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u124 (R u108 Z2285 108) 124),Z6384,(R u124 (R u108 Z2285 108) 124),(R u124 (R u108 Z2285 108) 124)⟩,⟨Z3246,Z7140,Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3591,(R Z7352 u64 64),(R u65 Z127 65)⟩,⟨(R u29 Z1057 29),Z4654,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1736,Z5576,Z1736,Z1736⟩,⟨(R u49 Z2532 49),Z6596,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R (R Z348 u79 79) u103 103),Z3827,(R Z7563 u64 64),(R (R Z348 u79 79) u103 103)⟩,⟨(R u56 Z1205 56),(R Z4906 u78 78),(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨Z1924,Z5992,Z1924,Z1924⟩,⟨(R u56 Z2796 56),Z6768,(R u56 Z2796 56),(R u56 Z2796 56)⟩⟩,⟨⟨(R Z507 u78 78),Z4074,Z7699,(R Z507 u78 78)⟩,⟨Z1381,Z5037,Z1381,Z1381⟩,⟨(R u109 Z2122 109),(R Z6168 u64 64),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z3038,Z6887,Z3038,Z3038⟩⟩,⟨⟨(R u16 Z790 16),Z4362,(R u16 Z790 16),(R u16 Z790 16)⟩,⟨(R u93 Z1497 93),(R Z5173 u78 78),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2320 109),Z6426,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R Z3314 u120 120),Z7180,(R Z3314 u120 120),(R Z3314 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3372,Z7238,(R u65 Z24 65)⟩,⟨(R Z931 u84 84),Z4450,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R u29 Z1554 29),Z5438,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2357 109),Z6474,(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨(R Z190 u84 84),Z3649,Z7490,(R Z190 u84 84)⟩,⟨Z1133,Z4741,Z1133,Z1133⟩,⟨Z1815,Z5636,Z1815,Z1815⟩,⟨(R u113 Z2602 113),Z6668,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u16 Z368 16),Z3875,Z7606,(R u16 Z368 16)⟩,⟨(R (R Z1250 u84 84) u120 120),Z4961,(R (R Z1250 u84 84) u120 120),(R (R Z1250 u84 84) u120 120)⟩,⟨Z1969,Z6046,Z1969,Z1969⟩,⟨(R u56 Z2856 56),Z6812,(R u56 Z2856 56),(R u56 Z2856 56)⟩⟩,⟨⟨(R Z563 u79 79),(R Z4130 u78 78),Z7743,(R Z563 u79 79)⟩,⟨Z1411,(R Z5103 u78 78),Z1411,Z1411⟩,⟨Z2189,Z6238,Z2189,Z2189⟩,⟨(R u124 Z3096 124),Z7027,(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3462,Z7266,(R u1 Z44 1)⟩,⟨(R Z986 u84 84),Z4515,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1606,Z5480,Z1606,Z1606⟩,⟨(R Z2485 u80 80),Z6512,(R Z2485 u80 80),(R Z2485 u80 80)⟩⟩,⟨⟨Z263,Z3707,(R Z7511 u64 64),Z263⟩,⟨Z1158,(R Z4763 u78 78),Z1158,Z1158⟩,⟨(R Z1842 u44 44),Z5746,(R Z1842 u44 44),(R Z1842 u44 44)⟩,⟨(R u113 Z2708 113),Z6713,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z402,Z3990,Z7643,Z402⟩,⟨Z1317,Z4985,Z1317,Z1317⟩,⟨(R (R u39 Z1999 39) u47 47),Z6090,(R (R u39 Z1999 39) u47 47),(R (R u39 Z1999 39) u47 47)⟩,⟨Z2964,Z6831,Z2964,Z2964⟩⟩,⟨⟨(R u108 Z595 108),(R Z4156 u78 78),Z7782,(R u108 Z595 108)⟩,⟨(R u124 Z1446 124),(R Z5125 u78 78),(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u108 Z2273 108),Z6350,(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨Z3195,Z7095,Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3540,Z7320,(R u1 Z92 1)⟩,⟨(R u20 Z1004 20),Z4562,(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5531,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2515 113),Z6554,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R Z297 u78 78),Z3756,Z7541,(R Z297 u78 78)⟩,⟨Z1187,Z4831,Z1187,Z1187⟩,⟨Z1860,Z5962,Z1860,Z1860⟩,⟨Z2778,Z6751,Z2778,Z2778⟩⟩,⟨⟨Z473,Z4032,(R Z7677 u64 64),Z473⟩,⟨Z1353,Z5011,Z1353,Z1353⟩,⟨(R u56 Z2049 56),Z6134,(R u56 Z2049 56),(R u56 Z2049 56)⟩,⟨Z3018,Z6858,Z3018,Z3018⟩⟩,⟨⟨(R u16 (R u15 Z778 15) 16),Z4314,Z7833,(R u16 (R u15 Z778 15) 16)⟩,⟨(R u93 Z1485 93),(R Z5147 u78 78),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u108 Z2290 108),(R Z6398 u64 64),(R u108 Z2290 108),(R u108 Z2290 108)⟩,⟨Z3261,Z7148,Z3261,Z3261⟩⟩⟩,⟨⟨⟨Z139,Z3596,Z7357,Z139⟩,⟨(R u93 Z1082 93),Z4687,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1755,Z5591,Z1755,Z1755⟩,⟨(R u113 Z2552 113),Z6608,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),Z3832,Z7572,(R (R Z352 u79 79) u103 103)⟩,⟨(R u56 Z1210 56),(R Z4910 u78 78),(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨Z1943,Z6000,Z1943,Z1943⟩,⟨Z2828,Z6773,Z2828,Z2828⟩⟩,⟨⟨(R Z511 u78 78),Z4080,Z7707,(R Z511 u78 78)⟩,⟨Z1385,Z5046,Z1385,Z1385⟩,⟨Z2146,Z6186,Z2146,Z2146⟩,⟨(R u124 Z3080 124),Z6897,(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨(R u16 Z794 16),Z4374,(R u16 Z794 16),(R u16 Z794 16)⟩,⟨(R u29 Z1501 29),(R Z5181 u78 78),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2324 109),Z6434,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3320,Z7202,Z3320,Z3320⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3378,Z7243,(R u65 Z28 65)⟩,⟨Z936,Z4463,Z936,Z936⟩,⟨(R u29 Z1564 29),Z5448,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2363 109),Z6482,(R u109 Z2363 109),(R u109 Z2363 109)⟩⟩,⟨⟨(R u1 Z195 1),Z3656,Z7496,(R u1 Z195 1)⟩,⟨Z1139,Z4746,Z1139,Z1139⟩,⟨Z1821,Z5658,Z1821,Z1821⟩,⟨(R u113 Z2612 113),Z6676,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z372,Z3879,Z7620,Z372⟩,⟨(R u29 Z1255 29),Z4968,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1974,Z6056,Z1974,Z1974⟩,⟨(R (R u56 Z2864 56) u64 64),(R Z6817 u64 64),(R (R u56 Z2864 56) u64 64),(R (R u56 Z2864 56) u64 64)⟩⟩,⟨⟨Z567,(R Z4136 u78 78),Z7754,Z567⟩,⟨(R u20 Z1415 20),(R Z5108 u78 78),(R u20 Z1415 20),(R u20 Z1415 20)⟩,⟨(R (R Z2211 u44 44) u47 47),Z6250,(R (R Z2211 u44 44) u47 47),(R (R Z2211 u44 44) u47 47)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z7054,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3467,Z7279,(R u65 Z64 65)⟩,⟨(R u20 Z992 20),Z4528,(R u20 Z992 20),(R u20 Z992 20)⟩,⟨Z1639,Z5494,Z1639,Z1639⟩,⟨(R u49 Z2498 49),Z6520,(R u49 Z2498 49),(R u49 Z2498 49)⟩⟩,⟨⟨Z270,Z3715,Z7517,Z270⟩,⟨Z1170,Z4802,Z1170,Z1170⟩,⟨Z1848,Z5800,Z1848,Z1848⟩,⟨(R u113 Z2720 113),Z6726,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z406,Z3996,Z7648,Z406⟩,⟨Z1327,Z4991,Z1327,Z1327⟩,⟨(R u39 Z2031 39),Z6106,(R u39 Z2031 39),(R u39 Z2031 39)⟩,⟨(R u124 Z2973 124),Z6836,(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨Z605,(R Z4167 u78 78),Z7789,Z605⟩,⟨(R u124 Z1455 124),(R Z5129 u78 78),(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u108 Z2277 108),Z6358,(R u108 Z2277 108),(R u108 Z2277 108)⟩,⟨Z3207,Z7112,Z3207,Z3207⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3566,Z7337,(R u1 Z103 1)⟩,⟨(R u20 Z1008 20),Z4587,(R u20 Z1008 20),(R u20 Z1008 20)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5542,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2519 113),(R Z6568 u64 64),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u15 Z308 15),Z3762,(R Z7545 u64 64),(R u15 Z308 15)⟩,⟨Z1197,Z4863,Z1197,Z1197⟩,⟨(R u108 Z1864 108),Z5976,(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨(R Z2782 u120 120),Z6756,(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨Z481,Z4048,Z7682,Z481⟩,⟨Z1357,Z5019,Z1357,Z1357⟩,⟨Z2074,Z6146,Z2074,Z2074⟩,⟨(R Z3024 u60 60),Z6869,(R Z3024 u60 60),(R Z3024 u60 60)⟩⟩,⟨⟨(R u16 (R u15 Z782 15) 16),Z4326,Z7844,(R u16 (R u15 Z782 15) 16)⟩,⟨(R u93 Z1489 93),(R Z5155 u78 78),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R (R u45 (R Z2312 u13 13) 45) u47 47),Z6406,(R (R u45 (R Z2312 u13 13) 45) u47 47),(R (R u45 (R Z2312 u13 13) 45) u47 47)⟩,⟨Z3294,Z7163,Z3294,Z3294⟩⟩⟩,⟨⟨⟨(R u20 Z160 20),Z3617,Z7365,(R u20 Z160 20)⟩,⟨Z1107,Z4704,Z1107,Z1107⟩,⟨Z1760,Z5597,Z1760,Z1760⟩,⟨(R u113 Z2556 113),Z6616,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z356,Z3848,(R Z7577 u64 64),Z356⟩,⟨(R u56 (R u20 Z1214 20) 56),(R Z4915 u78 78),(R u56 (R u20 Z1214 20) 56),(R u56 (R u20 Z1214 20) 56)⟩,⟨Z1950,Z6012,Z1950,Z1950⟩,⟨(R (R Z2836 u103 103) u120 120),(R Z6778 u64 64),(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨(R u15 Z519 15),Z4094,Z7719,(R u15 Z519 15)⟩,⟨Z1391,(R Z5088 u78 78),Z1391,Z1391⟩,⟨(R Z2158 u44 44),Z6198,(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨(R u124 (R u108 Z3084 108) 124),Z6949,(R u124 (R u108 Z3084 108) 124),(R u124 (R u108 Z3084 108) 124)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4396,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u29 Z1506 29),(R Z5192 u78 78),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨Z2329,(R Z6446 u64 64),Z2329,Z2329⟩,⟨Z3326,Z7207,Z3326,Z3326⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3335,Z7216,(R u1 Z16 1)⟩,⟨Z883,Z4418,Z883,Z883⟩,⟨(R u93 Z1527 93),Z5429,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2334 45),Z6456,(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨Z176,Z3635,Z7383,Z176⟩,⟨Z1117,Z4731,Z1117,Z1117⟩,⟨(R u39 Z1770 39),Z5608,(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u49 Z2578 49),Z6654,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u16 Z361 16),Z3856,Z7585,(R u16 Z361 16)⟩,⟨(R u56 (R u20 Z1220 20) 56),Z4953,(R u56 (R u20 Z1220 20) 56),(R u56 (R u20 Z1220 20) 56)⟩,⟨Z1957,Z6022,Z1957,Z1957⟩,⟨(R u56 Z2843 56),Z6800,(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨Z542,Z4103,(R Z7726 u64 64),Z542⟩,⟨Z1400,(R Z5093 u78 78),Z1400,Z1400⟩,⟨(R u108 Z2165 108),Z6214,(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨(R u124 Z3089 124),Z6974,(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3432,Z7249,(R u65 Z34 65)⟩,⟨Z962,Z4494,Z962,Z962⟩,⟨(R u29 (R u15 Z1569 15) 29),Z5459,(R u29 (R u15 Z1569 15) 29),(R u29 (R u15 Z1569 15) 29)⟩,⟨Z2435,Z6494,Z2435,Z2435⟩⟩,⟨⟨(R u65 Z233 65),Z3679,Z7503,(R u65 Z233 65)⟩,⟨Z1145,(R Z4755 u78 78),Z1145,Z1145⟩,⟨Z1830,Z5693,Z1830,Z1830⟩,⟨(R u113 Z2617 113),(R Z6686 u64 64),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z389,Z3884,(R Z7629 u64 64),Z389⟩,⟨(R u93 Z1293 93),Z4974,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u39 Z1983 39),Z6070,(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨(R u49 Z2907 49),Z6823,(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨(R u16 Z576 16),(R Z4145 u78 78),Z7761,(R u16 Z576 16)⟩,⟨Z1425,(R Z5115 u78 78),Z1425,Z1425⟩,⟨(R u108 Z2220 108),Z6270,(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7086,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3527,(R Z7289 u64 64),(R u65 Z69 65)⟩,⟨(R u20 Z997 20),Z4536,(R u20 Z997 20),(R u20 Z997 20)⟩,⟨Z1650,Z5519,Z1650,Z1650⟩,⟨(R u113 Z2508 113),Z6536,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z285,Z3722,Z7525,Z285⟩,⟨Z1177,Z4814,Z1177,Z1177⟩,⟨(R u108 Z1853 108),Z5842,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R u56 Z2749 56),Z6740,(R u56 Z2749 56),(R u56 Z2749 56)⟩⟩,⟨⟨(R u65 Z447 65),Z4008,(R Z7659 u64 64),(R u65 Z447 65)⟩,⟨Z1335,Z5001,Z1335,Z1335⟩,⟨(R u39 Z2037 39),Z6120,(R u39 Z2037 39),(R u39 Z2037 39)⟩,⟨(R u124 Z2985 124),Z6846,(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4172 u78 78),Z7806,(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1470 29),(R Z5137 u78 78),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u124 (R u108 Z2282 108) 124),Z6378,(R u124 (R u108 Z2282 108) 124),(R u124 (R u108 Z2282 108) 124)⟩,⟨(R (R Z3235 u47 47) u64 64),(R Z7127 u64 64),(R (R Z3235 u47 47) u64 64),(R (R Z3235 u47 47) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3577,Z7345,(R u65 Z118 65)⟩,⟨(R u29 Z1050 29),Z4616,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z1723,Z5570,Z1723,Z1723⟩,⟨(R u49 Z2527 49),Z6584,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z329,Z3774,Z7558,Z329⟩,⟨(R u20 Z1202 20),Z4889,(R u20 Z1202 20),(R u20 Z1202 20)⟩,⟨(R u109 Z1906 109),Z5986,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2787,Z6762,Z2787,Z2787⟩⟩,⟨⟨Z499,Z4066,Z7693,Z499⟩,⟨Z1370,Z5027,Z1370,Z1370⟩,⟨Z2083,Z6156,Z2083,Z2083⟩,⟨(R u124 Z3031 124),Z6876,(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨(R u16 (R u15 Z787 15) 16),Z4350,(R u16 (R u15 Z787 15) 16),(R u16 (R u15 Z787 15) 16)⟩,⟨(R u93 Z1494 93),(R Z5163 u78 78),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2317 109),Z6416,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u124 Z3303 124),Z7177,(R u124 Z3303 124),(R u124 Z3303 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3351,Z7234,(R u65 Z21 65)⟩,⟨Z927,Z4442,Z927,Z927⟩,⟨(R u93 Z1533 93),Z5434,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u45 Z2338 45),Z6464,(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨Z185,Z3642,(R Z7391 u64 64),Z185⟩,⟨Z1122,Z4738,Z1122,Z1122⟩,⟨(R Z1812 u103 103),Z5620,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u49 Z2588 49),Z6662,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z365,Z3868,Z7593,Z365⟩,⟨Z1235,Z4957,Z1235,Z1235⟩,⟨Z1963,Z6030,Z1963,Z1963⟩,⟨(R u56 Z2850 56),(R Z6805 u64 64),(R u56 Z2850 56),(R u56 Z2850 56)⟩⟩,⟨⟨(R Z560 u79 79),Z4115,Z7737,(R Z560 u79 79)⟩,⟨Z1408,(R Z5100 u78 78),Z1408,Z1408⟩,⟨(R u108 Z2178 108),Z6222,(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨(R u124 Z3093 124),Z7011,(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3456,Z7259,(R u1 Z39 1)⟩,⟨(R Z983 u84 84),Z4510,(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R u93 Z1590 93),Z5475,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u108 Z2472 108),Z6502,(R u108 Z2472 108),(R u108 Z2472 108)⟩⟩,⟨⟨Z255,Z3684,Z7508,Z255⟩,⟨Z1152,(R Z4759 u78 78),Z1152,Z1152⟩,⟨(R Z1839 u44 44),Z5733,(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨(R u124 Z2662 124),(R Z6706 u64 64),(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨Z398,(R Z3978 u78 78),Z7638,Z398⟩,⟨Z1310,Z4980,Z1310,Z1310⟩,⟨(R u39 Z1993 39),Z6082,(R u39 Z1993 39),(R u39 Z1993 39)⟩,⟨Z2942,(R Z6828 u64 64),Z2942,Z2942⟩⟩,⟨⟨(R Z589 u44 44),(R Z4150 u78 78),Z7771,(R Z589 u44 44)⟩,⟨Z1442,(R Z5120 u78 78),Z1442,Z1442⟩,⟨Z2241,Z6280,Z2241,Z2241⟩,⟨(R Z3181 u64 64),Z7092,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3533,Z7310,(R u1 Z89 1)⟩,⟨(R u20 Z1001 20),Z4551,(R u20 Z1001 20),(R u20 Z1001 20)⟩,⟨(R Z1656 u80 80),Z5526,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u113 Z2512 113),Z6548,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R Z294 u78 78),Z3738,Z7535,(R Z294 u78 78)⟩,⟨Z1181,Z4821,Z1181,Z1181⟩,⟨Z1857,Z5954,Z1857,Z1857⟩,⟨Z2769,(R Z6747 u64 64),Z2769,Z2769⟩⟩,⟨⟨Z466,Z4028,Z7673,Z466⟩,⟨Z1347,Z5006,Z1347,Z1347⟩,⟨(R u56 Z2044 56),Z6128,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨Z2997,Z6852,Z2997,Z2997⟩⟩,⟨⟨(R u16 (R u15 Z729 15) 16),(R Z4186 u78 78),Z7810,(R u16 (R u15 Z729 15) 16)⟩,⟨(R u29 Z1481 29),(R Z5142 u78 78),(R u29 Z1481 29),(R u29 Z1481 29)⟩,⟨(R u108 Z2286 108),Z6386,(R u108 Z2286 108),(R u108 Z2286 108)⟩,⟨Z3258,(R Z7144 u64 64),Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3593,Z7353,(R u65 Z128 65)⟩,⟨(R u93 Z1070 93),Z4655,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1749,Z5579,Z1749,Z1749⟩,⟨(R u113 Z2549 113),(R Z6598 u64 64),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R Z349 u103 103),Z3829,Z7567,(R Z349 u103 103)⟩,⟨(R u20 Z1206 20),(R Z4907 u78 78),(R u20 Z1206 20),(R u20 Z1206 20)⟩,⟨Z1936,Z5994,Z1936,Z1936⟩,⟨(R u56 (R u39 Z2797 39) 56),Z6769,(R u56 (R u39 Z2797 39) 56),(R u56 (R u39 Z2797 39) 56)⟩⟩,⟨⟨(R Z508 u78 78),Z4075,Z7701,(R Z508 u78 78)⟩,⟨Z1382,Z5040,Z1382,Z1382⟩,⟨Z2133,Z6170,Z2133,Z2133⟩,⟨Z3044,Z6889,Z3044,Z3044⟩⟩,⟨⟨(R u16 Z791 16),Z4364,(R u16 Z791 16),(R u16 Z791 16)⟩,⟨(R u93 Z1498 93),(R Z5176 u78 78),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2321 109),Z6428,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3317,Z7183,Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3373,Z7239,(R u65 Z25 65)⟩,⟨(R Z932 u84 84),Z4451,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u29 Z1555 29),Z5441,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2358 109),Z6476,(R u109 Z2358 109),(R u109 Z2358 109)⟩⟩,⟨⟨(R Z191 u84 84),Z3651,Z7492,(R Z191 u84 84)⟩,⟨Z1134,Z4742,Z1134,Z1134⟩,⟨(R Z1817 u103 103),Z5638,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2603 113),(R Z6670 u64 64),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z369,Z3876,Z7608,Z369⟩,⟨(R (R Z1252 u84 84) u120 120),Z4964,(R (R Z1252 u84 84) u120 120),(R (R Z1252 u84 84) u120 120)⟩,⟨Z1971,Z6050,Z1971,Z1971⟩,⟨(R u56 Z2859 56),Z6813,(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩,⟨⟨(R Z564 u79 79),(R Z4131 u78 78),Z7744,(R Z564 u79 79)⟩,⟨Z1412,(R Z5104 u78 78),Z1412,Z1412⟩,⟨Z2204,Z6242,Z2204,Z2204⟩,⟨(R u124 (R u108 Z3097 108) 124),Z7029,(R u124 (R u108 Z3097 108) 124),(R u124 (R u108 Z3097 108) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3463,Z7267,(R u1 Z45 1)⟩,⟨Z988,Z4516,Z988,Z988⟩,⟨(R u16 Z1623 16),Z5488,(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R u49 Z2490 49),Z6514,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z267,Z3708,Z7513,Z267⟩,⟨Z1160,(R Z4766 u78 78),Z1160,Z1160⟩,⟨Z1845,Z5756,Z1845,Z1845⟩,⟨(R u113 Z2713 113),Z6714,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R Z403 u80 80),Z3991,Z7644,(R Z403 u80 80)⟩,⟨Z1321,Z4986,Z1321,Z1321⟩,⟨(R (R u39 Z2001 39) u47 47),(R Z6098 u64 64),(R (R u39 Z2001 39) u47 47),(R (R u39 Z2001 39) u47 47)⟩,⟨Z2965,Z6833,Z2965,Z2965⟩⟩,⟨⟨Z599,(R Z4162 u78 78),Z7783,Z599⟩,⟨(R u124 Z1449 124),(R Z5126 u78 78),(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R u124 (R u108 Z2274 108) 124),Z6352,(R u124 (R u108 Z2274 108) 124),(R u124 (R u108 Z2274 108) 124)⟩,⟨Z3201,Z7101,Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3542,Z7327,(R u1 Z99 1)⟩,⟨(R u20 Z1005 20),Z4567,(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5533,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2516 113),Z6556,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R Z298 u78 78),Z3758,Z7542,(R Z298 u78 78)⟩,⟨Z1193,Z4833,Z1193,Z1193⟩,⟨(R u108 Z1861 108),Z5966,(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨Z2779,Z6753,Z2779,Z2779⟩⟩,⟨⟨Z475,Z4042,Z7678,Z475⟩,⟨Z1354,Z5014,Z1354,Z1354⟩,⟨Z2067,Z6136,Z2067,Z2067⟩,⟨(R Z3021 u60 60),Z6859,(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩,⟨⟨(R u16 (R u15 Z779 15) 16),Z4316,Z7835,(R u16 (R u15 Z779 15) 16)⟩,⟨(R u93 Z1486 93),(R Z5148 u78 78),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2299 45),(R Z6400 u64 64),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3263,(R Z7151 u64 64),Z3263,Z3263⟩⟩⟩,⟨⟨⟨Z141,Z3613,Z7358,Z141⟩,⟨(R u93 Z1083 93),Z4691,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1756,Z5592,Z1756,Z1756⟩,⟨(R u113 Z2553 113),Z6610,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z353,Z3842,Z7573,Z353⟩,⟨(R u56 Z1211 56),(R Z4911 u78 78),(R u56 Z1211 56),(R u56 Z1211 56)⟩,⟨Z1945,Z6006,Z1945,Z1945⟩,⟨Z2831,Z6774,Z2831,Z2831⟩⟩,⟨⟨Z512,Z4082,Z7708,Z512⟩,⟨Z1386,Z5049,Z1386,Z1386⟩,⟨Z2154,Z6188,Z2154,Z2154⟩,⟨(R u124 (R u108 Z3081 108) 124),Z6906,(R u124 (R u108 Z3081 108) 124),(R u124 (R u108 Z3081 108) 124)⟩⟩,⟨⟨(R u16 Z796 16),Z4378,(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R u29 Z1502 29),(R Z5182 u78 78),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2325 109),Z6436,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3321,Z7203,Z3321,Z3321⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3417,Z7244,(R u65 Z29 65)⟩,⟨(R u20 Z941 20),Z4466,(R u20 Z941 20),(R u20 Z941 20)⟩,⟨(R u29 (R u15 Z1565 15) 29),Z5449,(R u29 (R u15 Z1565 15) 29),(R u29 (R u15 Z1565 15) 29)⟩,⟨(R u109 Z2409 109),Z6484,(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨(R u1 Z200 1),Z3671,Z7498,(R u1 Z200 1)⟩,⟨Z1140,Z4749,Z1140,Z1140⟩,⟨Z1822,Z5666,Z1822,Z1822⟩,⟨(R u113 Z2613 113),Z6678,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z380,Z3880,(R Z7622 u64 64),Z380⟩,⟨(R u93 Z1281 93),Z4969,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1975,Z6058,Z1975,Z1975⟩,⟨(R (R u56 Z2865 56) u64 64),Z6818,(R (R u56 Z2865 56) u64 64),(R (R u56 Z2865 56) u64 64)⟩⟩,⟨⟨Z568,(R Z4138 u78 78),Z7755,Z568⟩,⟨Z1416,(R Z5109 u78 78),Z1416,Z1416⟩,⟨(R (R Z2212 u44 44) u47 47),Z6254,(R (R Z2212 u44 44) u47 47),(R (R Z2212 u44 44) u47 47)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z7082,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3495,Z7280,(R u65 Z65 65)⟩,⟨(R u20 Z993 20),Z4532,(R u20 Z993 20),(R u20 Z993 20)⟩,⟨Z1641,Z5501,Z1641,Z1641⟩,⟨(R u49 Z2503 49),Z6528,(R u49 Z2503 49),(R u49 Z2503 49)⟩⟩,⟨⟨Z273,Z3716,Z7518,Z273⟩,⟨Z1171,Z4804,Z1171,Z1171⟩,⟨(R u108 Z1849 108),Z5802,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R u113 Z2726 113),Z6727,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u1 Z408 1),Z3998,(R Z7651 u64 64),(R u1 Z408 1)⟩,⟨Z1328,Z4992,Z1328,Z1328⟩,⟨(R u56 (R u39 Z2033 39) 56),Z6108,(R u56 (R u39 Z2033 39) 56),(R u56 (R u39 Z2033 39) 56)⟩,⟨(R u124 Z2976 124),(R Z6838 u64 64),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨(R u108 Z606 108),(R Z4168 u78 78),(R Z7790 u64 64),(R u108 Z606 108)⟩,⟨(R u124 Z1458 124),(R Z5131 u78 78),(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u124 (R u108 Z2278 108) 124),Z6360,(R u124 (R u108 Z2278 108) 124),(R u124 (R u108 Z2278 108) 124)⟩,⟨Z3208,Z7114,Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3568,Z7338,(R u1 Z104 1)⟩,⟨(R u20 Z1009 20),Z4598,(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5546,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2521 113),Z6572,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u39 (R u15 Z309 15) 39),Z3763,Z7552,(R u39 (R u15 Z309 15) 39)⟩,⟨Z1198,Z4867,Z1198,Z1198⟩,⟨Z1867,Z5978,Z1867,Z1867⟩,⟨(R Z2783 u120 120),Z6758,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨Z482,(R Z4050 u78 78),(R Z7684 u64 64),Z482⟩,⟨Z1358,Z5020,Z1358,Z1358⟩,⟨(R (R Z2077 u103 103) u120 120),Z6148,(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,⟨Z3025,Z6870,Z3025,Z3025⟩⟩,⟨⟨(R u16 (R u15 Z783 15) 16),Z4328,(R Z7845 u64 64),(R u16 (R u15 Z783 15) 16)⟩,⟨(R u93 Z1490 93),(R Z5156 u78 78),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2313 109),Z6408,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u124 Z3296 124),Z7165,(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩⟩,⟨⟨⟨(R u20 Z161 20),Z3619,Z7366,(R u20 Z161 20)⟩,⟨Z1108,Z4706,Z1108,Z1108⟩,⟨Z1761,Z5598,Z1761,Z1761⟩,⟨(R u113 Z2557 113),Z6618,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z357,Z3849,Z7580,Z357⟩,⟨(R u56 Z1216 56),(R Z4916 u78 78),(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨Z1951,Z6014,Z1951,Z1951⟩,⟨(R (R Z2837 u103 103) u120 120),Z6793,(R (R Z2837 u103 103) u120 120),(R (R Z2837 u103 103) u120 120)⟩⟩,⟨⟨Z522,Z4095,Z7720,Z522⟩,⟨Z1392,(R Z5089 u78 78),Z1392,Z1392⟩,⟨(R Z2159 u44 44),Z6202,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u124 Z3085 124),Z6950,(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4402,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1507 29),Z5419,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 Z2330 45),(R Z6448 u64 64),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3327,Z7211,Z3327,Z3327⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35166 ok35166)
