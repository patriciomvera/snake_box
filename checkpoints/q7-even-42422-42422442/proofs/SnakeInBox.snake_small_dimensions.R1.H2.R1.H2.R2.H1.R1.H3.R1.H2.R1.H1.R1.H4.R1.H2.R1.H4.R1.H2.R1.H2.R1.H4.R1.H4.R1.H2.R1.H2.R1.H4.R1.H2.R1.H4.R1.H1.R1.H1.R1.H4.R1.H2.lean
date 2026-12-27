import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H4_R1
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
private def s32052 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3375437) (lf 90165322645540) (lf 57349)) (node (lf 100617059377319) (lf 1135017070347386952) (lf 100617059377319) (lf 100617059377319)) (node (lf 98531217821732469624815622) (lf 7896017206044386557996) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1621353597059760168) (lf 1130512368053829652) (lf 1621353597059760168) (lf 1621353597059760168))) (node (node (lf 13356032135) (lf 3375485) (lf 129749620555856) (lf 13356032135)) (node (lf 846771849111306380) (lf 9297933718055750565916) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 130306960629957) (lf 9371846805035894243374) (lf 130306960629957) (lf 130306960629957)) (node (lf 17114718439) (lf 16845045816) (lf 17114718439) (lf 17114718439))) (node (node (lf 1204243) (lf 900827138461597726) (lf 1204243) (lf 1204243)) (node (lf 93696104730989123407855638) (lf 6641602572536254922782) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 999917328870719638) (lf 9372080996614564446262) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 2023657) (lf 1130533264412213352) (lf 2023657) (lf 2023657))) (node (node (lf 1269899) (lf 963865983540813870) (lf 1269899) (lf 1269899)) (node (lf 16980091037) (lf 7379472340983537303592) (lf 16980091037) (lf 16980091037)) (node (lf 17248821471) (lf 891797947497889800) (lf 17248821471) (lf 17248821471)) (node (lf 3277077) (lf 882782498147827724) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1204363) (lf 3277145) (lf 1071946878650286116) (lf 1204363)) (node (lf 57727112241189) (lf 1144030862041055299) (lf 57727112241189) (lf 57727112241189)) (node (lf 44535120453641) (lf 9298023798844391161900) (lf 44535120453641) (lf 44535120453641)) (node (lf 15638012073) (lf 1130531059885998102) (lf 15638012073) (lf 15638012073))) (node (node (lf 5033287691) (lf 756694358065217564) (lf 5033287691) (lf 5033287691)) (node (lf 96218744414351) (lf 8264952078723155656732) (lf 96218744414351) (lf 96218744414351)) (node (lf 122059348295822) (lf 8264961099116549947444) (lf 122059348295822) (lf 122059348295822)) (node (lf 16577880275) (lf 107762542116932) (lf 16577880275) (lf 16577880275))) (node (node (lf 14295408787) (lf 810740302842593320) (lf 14295408787) (lf 14295408787)) (node (lf 35737953542185) (lf 8264925058224903012382) (lf 35737953542185) (lf 35737953542185)) (node (lf 1810635) (lf 8265105220901695832128) (lf 1810635) (lf 1810635)) (node (lf 17249050861) (lf 8559928836122088685576) (lf 17249050861) (lf 17249050861))) (node (node (lf 10671546511) (lf 918833285130903604) (lf 10671546511) (lf 10671546511)) (node (lf 17114341567) (lf 9371729708147047514152) (lf 17114341567) (lf 17114341567)) (node (lf 1892547) (lf 698139315498287116) (lf 1892547) (lf 1892547)) (node (lf 3490079) (lf 7305649321597894688782) (lf 3490079) (lf 3490079)))) (node (node (node (lf 4630814725) (lf 3162467) (lf 140748629147686) (lf 4630814725)) (node (lf 92919941079177) (lf 6198817663272125448220) (lf 92919941079177) (lf 92919941079177)) (node (lf 128106595147973) (lf 9371909854331165917228) (lf 128106595147973) (lf 128106595147973)) (node (lf 16980484331) (lf 1062939682415673380) (lf 16980484331) (lf 16980484331))) (node (node (lf 112710479093893) (lf 878307490923020316) (lf 112710479093893) (lf 112710479093893)) (node (lf 4362444841) (lf 7527172387765978988572) (lf 4362444841) (lf 4362444841)) (node (lf 16309182611) (lf 9298077846437966217268) (lf 16309182611) (lf 16309182611)) (node (lf 16980287669) (lf 108862053744710) (lf 16980287669) (lf 16980287669))) (node (node (lf 47832447049751) (lf 878297596391964716) (lf 47832447049751) (lf 47832447049751)) (node (lf 2056381) (lf 9297978755151535980574) (lf 2056381) (lf 2056381)) (node (lf 15101304989) (lf 9371909869724328706120) (lf 15101304989) (lf 15101304989)) (node (lf 2105599) (lf 882780299124572168) (lf 2105599) (lf 2105599))) (node (node (lf 1351843) (lf 1008913531129298998) (lf 1351843) (lf 1351843)) (node (lf 581699) (lf 9371810772940340330536) (lf 581699) (lf 581699)) (node (lf 1908965) (lf 1044920335097200652) (lf 1908965) (lf 1908965)) (node (lf 3391797) (lf 1044913185855569934) (lf 3391797) (lf 3391797)))) (node (node (node (lf 4764803079) (lf 3244399) (lf 1071964470836330564) (lf 4764803079)) (node (lf 15772000427) (lf 7379454319987958022172) (lf 15772000427) (lf 15772000427)) (node (lf 13758980235) (lf 7822239238048180518958) (lf 13758980235) (lf 13758980235)) (node (lf 69826438324271) (lf 1044926383417786406) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 96217938911367) (lf 878294296917508126) (lf 96217938911367) (lf 96217938911367)) (node (lf 31339638464533) (lf 9298167905236374257692) (lf 31339638464533) (lf 31339638464533)) (node (lf 65426915254355) (lf 7822320307239519846454) (lf 65426915254355) (lf 65426915254355)) (node (lf 16577880279) (lf 129752774836304) (lf 16577880279) (lf 16577880279))) (node (node (lf 118208171532435) (lf 1135001675037114412) (lf 118208171532435) (lf 118208171532435)) (node (lf 8389140541) (lf 8265060166213724373022) (lf 8389140541) (lf 8389140541)) (node (lf 1843423) (lf 9298167937122211463254) (lf 1843423) (lf 1843423)) (node (lf 3285391) (lf 639588118806249484) (lf 3285391) (lf 3285391))) (node (node (lf 125906229469349) (lf 1008913531800387648) (lf 125906229469349) (lf 125906229469349)) (node (lf 125907840344261) (lf 9372080988917983051816) (lf 125907840344261) (lf 125907840344261)) (node (lf 7449927719) (lf 891797947900542990) (lf 7449927719) (lf 7449927719)) (node (lf 3506497) (lf 7305649325995941199894) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 548871) (lf 3375445) (lf 7305793448880598712356) (lf 548871)) (node (lf 127005875314855) (lf 963882476215304259) (lf 127005875314855) (lf 127005875314855)) (node (lf 127008023060679) (lf 7084369473998944649260) (lf 127008023060679) (lf 127008023060679)) (node (lf 1621353596925313064) (lf 137998642118676) (lf 1621353596925313064) (lf 1621353596925313064))) (node (node (lf 4899282953) (lf 3473789) (lf 140753058463824) (lf 4899282953)) (node (lf 8707709974640019669132) (lf 7084333436405832597532) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 990904631520952460) (lf 9298077843139431333934) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 17248936173) (lf 138004547862584) (lf 17248936173) (lf 17248936173))) (node (node (lf 14161191059) (lf 963857187447791646) (lf 14161191059) (lf 14161191059)) (node (lf 100617327796375) (lf 7527046288075924013086) (lf 100617327796375) (lf 100617327796375)) (node (lf 9076798001593970114710) (lf 8265042170506912530496) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2056315) (lf 1071986464089030764) (lf 2056315) (lf 2056315))) (node (node (lf 1279055281468424204) (lf 1135002771930857507) (lf 1279055281468424204) (lf 1279055281468424204)) (node (lf 4362592303) (lf 8264916056523206393896) (lf 4362592303) (lf 4362592303)) (node (lf 942181) (lf 85221278679048) (lf 942181) (lf 942181)) (node (lf 3277079) (lf 140746884251660) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1597587) (lf 3391835) (lf 1107975676206186532) (lf 1597587)) (node (lf 31338833174537) (lf 1135024762163740739) (lf 31338833174537) (lf 31338833174537)) (node (lf 48933703852101) (lf 9298059827641410191404) (lf 48933703852101) (lf 48933703852101)) (node (lf 7181262891) (lf 747687708499165220) (lf 7181262891) (lf 7181262891))) (node (node (lf 11476787339) (lf 774704902311346204) (lf 11476787339) (lf 11476787339)) (node (lf 855780147877691534) (lf 7379517370382741323804) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1071978770662473870) (lf 7527136372163099492404) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 1990869) (lf 1130531062973005892) (lf 1990869) (lf 1990869))) (node (node (lf 12147990677) (lf 878307491728326696) (lf 12147990677) (lf 12147990677)) (node (lf 1405158271937314856) (lf 7084360459103108497438) (lf 1405158271937314856) (lf 1405158271937314856)) (node (lf 1827019) (lf 9371954901322555981888) (lf 1827019) (lf 1827019)) (node (lf 14093884496544902398014) (lf 1153011673687425032) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 1302685) (lf 1135006073083625524) (lf 1302685) (lf 1302685)) (node (lf 12819226783) (lf 8264952085320225423400) (lf 12819226783) (lf 12819226783)) (node (lf 1925283) (lf 747682759690207244) (lf 1925283) (lf 1925283)) (node (lf 3227941) (lf 8781388847497343172622) (lf 3227941) (lf 3227941)))) (node (node (node (lf 11074084997) (lf 3178857) (lf 108857020432440) (lf 11074084997)) (node (lf 92919873962120) (lf 6715326497336932417564) (lf 92919873962120) (lf 92919873962120)) (node (lf 127556839325892) (lf 6715425586424339398702) (lf 127556839325892) (lf 127556839325892)) (node (lf 139104127639725) (lf 140748495216676) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 918820095354028164) (lf 954848888547205148) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 1369129474180087848) (lf 9298059818845317169180) (lf 1369129474180087848) (lf 1369129474180087848)) (node (lf 48933972254741) (lf 9298122882434240004148) (lf 48933972254741) (lf 48933972254741)) (node (lf 69826975260759) (lf 1062958374113345606) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 10256777044238822162438) (lf 864785690750451747) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 2056383) (lf 7822284265248361283614) (lf 2056383) (lf 2056383)) (node (lf 16980353229) (lf 8265096220299510841420) (lf 16980353229) (lf 16980353229)) (node (lf 17249067201) (lf 891787498916200456) (lf 17249067201) (lf 17249067201))) (node (node (lf 1351717) (lf 1144021519950659638) (lf 1351717) (lf 1351717)) (node (lf 1630403) (lf 8265042157312772997160) (lf 1630403) (lf 1630403)) (node (lf 15906676933) (lf 1071941932861472780) (lf 15906676933) (lf 15906676933)) (node (lf 3178809) (lf 738671706507608084) (lf 3178809) (lf 3178809)))) (node (node (node (lf 2617434119) (lf 3342703) (lf 1071964470836396100) (lf 2617434119)) (node (lf 1417261) (lf 8264898035527627112476) (lf 1417261) (lf 1417261)) (node (lf 44535388921925) (lf 9371765740242601426990) (lf 44535388921925) (lf 44535388921925)) (node (lf 17114718443) (lf 1130534359494672422) (lf 17114718443) (lf 17114718443))) (node (node (lf 783713206178758790) (lf 783715955963707422) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 12148170917) (lf 6420223629252828135454) (lf 12148170917) (lf 12148170917)) (node (lf 65426781003799) (lf 9371846809433940754486) (lf 65426781003799) (lf 65426781003799)) (node (lf 17114783927) (lf 138005219033168) (lf 17114783927) (lf 17114783927))) (node (node (lf 118209782210711) (lf 1144021519279570988) (lf 118209782210711) (lf 118209782210711)) (node (lf 4094009373) (lf 9298113863140357341214) (lf 4094009373) (lf 4094009373)) (node (lf 17114587351) (lf 138004279394331) (lf 17114587351) (lf 17114587351)) (node (lf 3416479) (lf 1153002877862707212) (lf 3416479) (lf 3416479))) (node (node (lf 125905692565637) (lf 1135014321366990912) (lf 125905692565637) (lf 125905692565637)) (node (lf 125907571875973) (lf 7379481350381815316524) (lf 125907571875973) (lf 125907571875973)) (node (lf 16040927463) (lf 85221681332238) (lf 16040927463) (lf 16040927463)) (node (lf 3195205) (lf 8707601875600417259542) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 1138821) (lf 3539285) (lf 891802891542118436) (lf 1138821)) (node (lf 8486322024707362447522) (lf 1144026463994478659) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 8486466154191170060422) (lf 7896026213243641315372) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15638257865) (lf 140754333892628) (lf 15638257865) (lf 15638257865))) (node (node (lf 11342520453) (lf 3383707) (lf 11342520453) (lf 11342520453)) (node (lf 3154468879) (lf 7895990175650529263644) (lf 3154468879) (lf 3154468879)) (node (lf 1062970472097415308) (lf 9371900848231422787630) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 140753462198504) (lf 17180876856) (lf 140753462198504) (lf 140753462198504))) (node (node (lf 1220629) (lf 1134996726899245086) (lf 1220629) (lf 1220629)) (node (lf 1107989974220161190) (lf 9297933719155262193694) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 53332287332425) (lf 7896125303430559924288) (lf 53332287332425) (lf 53332287332425)) (node (lf 2089211) (lf 140753998143606) (lf 2089211) (lf 2089211))) (node (node (lf 12684861581) (lf 1144009973803499566) (lf 12684861581) (lf 12684861581)) (node (lf 4228309023) (lf 6715398561528040243240) (lf 4228309023) (lf 4228309023)) (node (lf 876611) (lf 1062934733338279944) (lf 876611) (lf 876611)) (node (lf 3391773) (lf 6051198666989325418510) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1409359877) (lf 3539291) (lf 140748628885542) (lf 1409359877)) (node (lf 2751766537) (lf 1135030262339436640) (lf 2751766537) (lf 2751766537)) (node (lf 48933166948361) (lf 8265060173910305767468) (lf 48933166948361) (lf 48933166948361)) (node (lf 9224444023324234301610) (lf 891802896575283236) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 3020136461) (lf 878297595318222876) (lf 3020136461) (lf 3020136461)) (node (lf 1071961176664227982) (lf 9371765730346996776988) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 6510223433) (lf 9298023803242437673012) (lf 6510223433) (lf 6510223433)) (node (lf 2072805) (lf 1130534361507938372) (lf 2072805) (lf 2072805))) (node (node (lf 99516339626117) (lf 963877533915988008) (lf 99516339626117) (lf 99516339626117)) (node (lf 516147) (lf 8264952079822667284510) (lf 516147) (lf 516147)) (node (lf 2056403) (lf 9298077857433082495048) (lf 2056403) (lf 2056403)) (node (lf 9445881521099734106302) (lf 747672310840082440) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 1581213) (lf 864791194952532022) (lf 1581213) (lf 1581213)) (node (lf 1581121) (lf 8264961092519480180776) (lf 1581121) (lf 1581121)) (node (lf 1876069) (lf 882790748511567884) (lf 1876069) (lf 1876069)) (node (lf 3211559) (lf 882783597659455502) (lf 3211559) (lf 3211559)))) (node (node (node (lf 13221601413) (lf 3342697) (lf 891820483728162884) (lf 13221601413)) (node (lf 127554691580040) (lf 7822131141761518780444) (lf 127554691580040) (lf 127554691580040)) (node (lf 127556839325832) (lf 7822230230848925761582) (lf 127556839325832) (lf 127556839325832)) (node (lf 15906676909) (lf 882796796832153638) (lf 15906676909) (lf 15906676909))) (node (node (lf 918828892453707908) (lf 1008895937198424092) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 12282405043) (lf 8265060165114212745244) (lf 12282405043) (lf 12282405043)) (node (lf 1531270608053633044) (lf 7379562420672666271798) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 69826975162423) (lf 140750776483867) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 14429642899) (lf 900814488306286627) (lf 14429642899) (lf 14429642899)) (node (lf 1400987) (lf 9371810767442782191646) (lf 1400987) (lf 1400987)) (node (lf 1826911) (lf 9371909871923351961676) (lf 1826911) (lf 1826911)) (node (lf 17249050849) (lf 140746615816200) (lf 17249050849) (lf 17249050849))) (node (node (lf 55528894275589) (lf 918839882200670272) (lf 55528894275589) (lf 55528894275589)) (node (lf 46734412161093) (lf 8265060171711282511912) (lf 46734412161093) (lf 46734412161093)) (node (lf 15369543845) (lf 698140415144149006) (lf 15369543845) (lf 15369543845)) (node (lf 3359035) (lf 8560027921910960783380) (lf 3359035) (lf 3359035)))) (node (node (node (lf 10134560903) (lf 3228023) (lf 1044943972181082182) (lf 10134560903)) (node (lf 3020201997) (lf 6641602571436743295004) (lf 3020201997) (lf 3020201997)) (node (lf 59928820162573) (lf 7896071250339426730030) (lf 59928820162573) (lf 59928820162573)) (node (lf 1958119) (lf 107756703383579) (lf 1958119) (lf 1958119))) (node (node (lf 122889) (lf 810734798842003486) (lf 122889) (lf 122889)) (node (lf 31339772796967) (lf 7379454321087469649950) (lf 31339772796967) (lf 31339772796967)) (node (lf 103367511432038939215151126) (lf 9298077847537477845046) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 140204310421719) (lf 127553751547992) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 1237129) (lf 864786790262095907) (lf 1237129) (lf 1237129)) (node (lf 12953559213) (lf 9371909846634584522782) (lf 12953559213) (lf 12953559213)) (node (lf 17114587295) (lf 698139315229851656) (lf 17114587295) (lf 17114587295)) (node (lf 3383707) (lf 738667310608580620) (lf 3383707) (lf 3383707))) (node (node (lf 8412526037914533249156) (lf 918844280247222339) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 7822338331541218279556) (lf 8264925065921484406828) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16577847527) (lf 140754333843470) (lf 16577847527) (lf 16577847527)) (node (lf 3162439) (lf 82469278318614) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 1138823) (lf 3490135) (lf 9076689887159191650340) (lf 1138823)) (node (lf 1384489) (lf 963886881576763476) (lf 1384489) (lf 1384489)) (node (lf 57729259987013) (lf 7527136367765052981292) (lf 57729259987013) (lf 57729259987013)) (node (lf 15638241449) (lf 137998776074262) (lf 15638241449) (lf 15638241449))) (node (node (lf 900812293645844612) (lf 3539327) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 7449468967) (lf 6715425576528734748700) (lf 7449468967) (lf 7449468967)) (node (lf 14966907023) (lf 9298167915131978907694) (lf 14966907023) (lf 14966907023)) (node (lf 17181802728) (lf 1130512371275055172) (lf 17181802728) (lf 17181802728))) (node (node (lf 10182981046450943836164) (lf 1144001175226966046) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 9076653868811560468630) (lf 7379481342685233922078) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 680011) (lf 7896161332227578953792) (lf 680011) (lf 680011)) (node (lf 208915598884972) (lf 1152998479547695112) (lf 208915598884972) (lf 208915598884972))) (node (node (lf 10551816850382935736334) (lf 864790088797028387) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 8523341855) (lf 7822203205952626606120) (lf 8523341855) (lf 8523341855)) (node (lf 1990885) (lf 1130538755527983112) (lf 1990885) (lf 1990885)) (node (lf 3522845) (lf 9076473702282449567758) (lf 3522845) (lf 3522845)))) (node (node (node (lf 2483134469) (lf 3473761) (lf 891803991053746214) (lf 2483134469)) (node (lf 57727112224777) (lf 1144037459110920259) (lf 57727112224777) (lf 57727112224777)) (node (lf 57729796874249) (lf 9298113870836938735660) (lf 57729796874249) (lf 57729796874249)) (node (lf 68726792429613) (lf 137999715794980) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 95118293049483) (lf 819740898585133084) (lf 95118293049483) (lf 95118293049483)) (node (lf 385069) (lf 7896071240443822080028) (lf 385069) (lf 385069)) (node (lf 16309199059) (lf 8265042163909842763828) (lf 16309199059) (lf 16309199059)) (node (lf 1876149) (lf 140754334285892) (lf 1876149) (lf 1876149))) (node (node (lf 1237015) (lf 1134999476013858856) (lf 1237015) (lf 1237015)) (node (lf 1564861) (lf 7379517371482252951582) (lf 1564861) (lf 1564861)) (node (lf 9224371956932425629850) (lf 9298113886230101524552) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 17249067261) (lf 74772696727560) (lf 17249067261) (lf 17249067261))) (node (node (lf 303139) (lf 954863182198366262) (lf 303139) (lf 303139)) (node (lf 17248559295) (lf 7822284270745919422504) (lf 17248559295) (lf 17248559295)) (node (lf 7315693637) (lf 85221547048972) (lf 7315693637) (lf 7315693637)) (node (lf 3195179) (lf 1153030365788028942) (lf 3195179) (lf 3195179)))) (node (node (node (lf 7231862348606289805445) (lf 3309933) (lf 1153030369411907652) (lf 7231862348606289805445)) (node (lf 7181017131) (lf 9371657643955939688476) (lf 7181017131) (lf 7181017131)) (node (lf 5167996939) (lf 9371756733043346669614) (lf 5167996939) (lf 5167996939)) (node (lf 139104127590605) (lf 91269867634726) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 3154370575) (lf 1135014318951071772) (lf 3154370575) (lf 3154370575)) (node (lf 16308953267) (lf 9298113862040845713436) (lf 16308953267) (lf 16308953267)) (node (lf 121510330671253) (lf 8265006136212335362102) (lf 121510330671253) (lf 121510330671253)) (node (lf 13798732086116386258998) (lf 10402594896) (lf 13798732086116386258998) (lf 13798732086116386258998))) (node (node (lf 12282159239) (lf 954857689941966892) (lf 12282159239) (lf 12282159239)) (node (lf 1548349) (lf 9298059819944828796958) (lf 1548349) (lf 1548349)) (node (lf 8523604055) (lf 9298122900026426048596) (lf 8523604055) (lf 8523604055)) (node (lf 3187075) (lf 6051171644292049518604) (lf 3187075) (lf 3187075))) (node (node (lf 99517413531813) (lf 963875884313002048) (lf 99517413531813) (lf 99517413531813)) (node (lf 97926681079912863791333380) (lf 9298122875837170237480) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7047274567) (lf 747682759824424974) (lf 7047274567) (lf 7047274567)) (node (lf 3350935) (lf 891794095985967124) (lf 3350935) (lf 3350935)))) (node (node (node (lf 11208351879) (lf 3342711) (lf 1044943972181147718) (lf 11208351879)) (node (lf 95119232770189) (lf 7527046286976412385308) (lf 95119232770189) (lf 95119232770189)) (node (lf 12249124497688531386380) (lf 7527172397661583638574) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 1958063) (lf 138001997414456) (lf 1958063) (lf 1958063))) (node (node (lf 5435924489) (lf 864780749256523806) (lf 5435924489) (lf 5435924489)) (node (lf 65424767508503) (lf 8264898036627138740254) (lf 65424767508503) (lf 65424767508503)) (node (lf 135804116164759) (lf 8265105215404137693238) (lf 135804116164759) (lf 135804116164759)) (node (lf 140204310192311) (lf 138005219033176) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 253979) (lf 900827139535339566) (lf 253979) (lf 253979)) (node (lf 12685058205) (lf 6420241649148895789096) (lf 12685058205) (lf 12685058205)) (node (lf 1585320401457315920) (lf 1130494775062216712) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3293449) (lf 1153012773467504652) (lf 3293449) (lf 3293449))) (node (node (lf 88858040197222780681601030) (lf 963880284506996808) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1630279) (lf 7084360466799689891884) (lf 1630279) (lf 1630279)) (node (lf 16577781927) (lf 1130494775867523092) (lf 16577781927) (lf 16577781927)) (node (lf 3342663) (lf 747687704002871332) (lf 3342663) (lf 3342663)))))) (node (node (node (node (node (lf 155653) (lf 3391821) (lf 90165859516452) (lf 155653)) (node (lf 96218610196615) (lf 1144024264971190339) (lf 96218610196615) (lf 96218610196615)) (node (lf 14430052551) (lf 8264952087519248678956) (lf 14430052551) (lf 14430052551)) (node (lf 13282128667113555558440) (lf 85222083919892) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 7305658333200028598407) (lf 3391869) (lf 130849266401360) (lf 7305658333200028598407)) (node (lf 1062952877763674276) (lf 9371720694350722990108) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 121509793800333) (lf 7822338317239982850094) (lf 121509793800333) (lf 121509793800333)) (node (lf 140203773452463) (lf 127553751547960) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1543675923) (lf 918821190502998046) (lf 1543675923) (lf 1543675923)) (node (lf 93696104703966975552176150) (lf 6715389548831227346974) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1108007568553951382) (lf 7527172407557188288576) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 17249001705) (lf 1130534363923857512) (lf 17249001705) (lf 17249001705))) (node (node (lf 1286173) (lf 963877534318641198) (lf 1286173) (lf 1286173)) (node (lf 9298023808193998979228) (lf 7527046293573482151976) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 17248821469) (lf 1130512367248523272) (lf 17248821469) (lf 17248821469)) (node (lf 3162391) (lf 891789697402585100) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1335435) (lf 3293529) (lf 1107975676206120996) (lf 1335435)) (node (lf 3825541159) (lf 1144030866671910996) (lf 3825541159) (lf 3825541159)) (node (lf 57730333745223) (lf 9371810775139363586092) (lf 57730333745223) (lf 57730333745223)) (node (lf 7449976939) (lf 1130534358420930582) (lf 7449976939) (lf 7449976939))) (node (node (lf 5033517067) (lf 756690503801831452) (lf 5033517067) (lf 5033517067)) (node (lf 105015105872015) (lf 9297969746852769595420) (lf 105015105872015) (lf 105015105872015)) (node (lf 130855441318030) (lf 9297978767246163886132) (lf 130855441318030) (lf 130855441318030)) (node (lf 16577880243) (lf 107760394633284) (lf 16577880243) (lf 16577880243))) (node (node (lf 99516339626131) (lf 819747502097350696) (lf 99516339626131) (lf 99516339626131)) (node (lf 11511056563710617616424) (lf 9297942726354516951070) (lf 11511056563710617616424) (lf 11511056563710617616424)) (node (lf 2056413) (lf 9298122889031309770816) (lf 2056413) (lf 2056413)) (node (lf 9445872513899808129212) (lf 738665109437841416) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 14966579351) (lf 963877534721294388) (lf 14966579351) (lf 14966579351)) (node (lf 12819292335) (lf 6715425583125804515368) (lf 12819292335) (lf 12819292335)) (node (lf 1892515) (lf 1130484879725854732) (lf 1892515) (lf 1892515)) (node (lf 3522847) (lf 738668409583337486) (lf 3522847) (lf 3522847)))) (node (node (node (lf 78582687194285503361908741) (lf 3195235) (lf 891820483057057848) (lf 78582687194285503361908741)) (node (lf 128104447402149) (lf 6346391615862070296604) (lf 128104447402149) (lf 128104447402149)) (node (lf 110514274869385) (lf 9298167914032467279916) (lf 110514274869385) (lf 110514274869385)) (node (lf 15906726093) (lf 1130533259848810532) (lf 15906726093) (lf 15906726093))) (node (node (lf 112711552835717) (lf 900805692213452828) (lf 112711552835717) (lf 112711552835717)) (node (lf 368681) (lf 7822320292945868685340) (lf 368681) (lf 368681)) (node (lf 8929188018558074372242) (lf 9371864822732938641460) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 15369674933) (lf 138001997561926) (lf 15369674933) (lf 15369674933))) (node (node (lf 10256632915856606773254) (lf 810742501865848876) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 1564851) (lf 9371765731446508404766) (lf 1564851) (lf 1564851)) (node (lf 14832804045) (lf 9298167929425630068808) (lf 14832804045) (lf 14832804045)) (node (lf 17249067233) (lf 882780299661443080) (lf 17249067233) (lf 17249067233))) (node (node (lf 1368227) (lf 1135007169977434147) (lf 1368227) (lf 1368227)) (node (lf 614467) (lf 7527172394363048755240) (lf 614467) (lf 614467)) (node (lf 15638241477) (lf 1130531059214909452) (lf 15638241477) (lf 15638241477)) (node (lf 3424565) (lf 1153052356020912142) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1543626759) (lf 3260783) (lf 140750642348100) (lf 1543626759)) (node (lf 11745452171) (lf 7527028272577902870556) (lf 11745452171) (lf 11745452171)) (node (lf 1925323) (lf 7896026214343152943150) (lf 1925323) (lf 1925323)) (node (lf 69826438291503) (lf 1130531060959739942) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 10671480967) (lf 774708756708950046) (lf 10671480967) (lf 10671480967)) (node (lf 11363464596172608782372) (lf 9371954881531346681884) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 65426915254343) (lf 7896107283534492270646) (lf 65426915254343) (lf 65426915254343)) (node (lf 16577880247) (lf 138004547862608) (lf 16577880247) (lf 16577880247))) (node (node (lf 118209782145171) (lf 1135001672419401772) (lf 118209782145171) (lf 118209782145171)) (node (lf 4094074925) (lf 9298077834343338311710) (lf 4094074925) (lf 4094074925)) (node (lf 17114603743) (lf 9371954913417183887446) (lf 17114603743) (lf 17114603743)) (node (lf 3293443) (lf 8559928838321111941132) (lf 3293443) (lf 3293443))) (node (node (lf 125905424130181) (lf 1135012667535654947) (lf 125905424130181) (lf 125905424130181)) (node (lf 112713432342661) (lf 6641611587432091074604) (lf 112713432342661) (lf 112713432342661)) (node (lf 7986798663) (lf 1130512367651176462) (lf 7986798663) (lf 7986798663)) (node (lf 3522881) (lf 738672807629848598) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 548883) (lf 3391829) (lf 882795692287361060) (lf 548883)) (node (lf 100617059360903) (lf 1008918473160097859) (lf 100617059360903) (lf 100617059360903)) (node (lf 118210990497927) (lf 7379517379178834346028) (lf 118210990497927) (lf 118210990497927)) (node (lf 1908967) (lf 1130531059751780372) (lf 1908967) (lf 1908967))) (node (node (lf 9740205152082650513412) (lf 3506557) (lf 140753058463832) (lf 9740205152082650513412)) (node (lf 1062952877763625100) (lf 7379481341585722294300) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1062962225558880396) (lf 9371864819434403758126) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 17248936169) (lf 130852286480440) (lf 17248936169) (lf 17248936169))) (node (node (lf 12013723795) (lf 1008895937332641822) (lf 12013723795) (lf 12013723795)) (node (lf 105015642742935) (lf 7822194193255813709854) (lf 105015642742935) (lf 105015642742935)) (node (lf 53332287348821) (lf 9298059838636526469184) (lf 53332287348821) (lf 53332287348821)) (node (lf 1024123) (lf 1130534364192292972) (lf 1024123) (lf 1024123))) (node (node (lf 10478020865789331144716) (lf 1135002774548742190) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 4362592287) (lf 9297933724652820332584) (lf 4362592287) (lf 4362592287)) (node (lf 827459) (lf 137997836812296) (lf 827459) (lf 827459)) (node (lf 3293463) (lf 140746884317196) (lf 3293463) (lf 3293463)))) (node (node (node (lf 7158066364012550996100) (lf 3440987) (lf 140748494929956) (lf 7158066364012550996100)) (node (lf 57728185999399) (lf 1135024766928781398) (lf 57728185999399) (lf 57728185999399)) (node (lf 57729796874309) (lf 9371846803936382615596) (lf 57729796874309) (lf 57729796874309)) (node (lf 16040960235) (lf 137999715598372) (lf 16040960235) (lf 16040960235))) (node (node (lf 13624270987) (lf 878296495806578716) (lf 13624270987) (lf 13624270987)) (node (lf 1071961176664260774) (lf 7527091322972686172188) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 53331750395977) (lf 7822284277342989189172) (lf 53331750395977) (lf 53331750395977)) (node (lf 1990837) (lf 1062957274601717828) (lf 1990837) (lf 1990837))) (node (node (lf 14295474325) (lf 900827139132686376) (lf 14295474325) (lf 14295474325)) (node (lf 516157) (lf 7379508364282998194206) (lf 516157) (lf 516157)) (node (lf 2056415) (lf 9372081002112122585152) (lf 2056415) (lf 2056415)) (node (lf 14093884496544365527102) (lf 747672308692598792) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 12953313437) (lf 1135006070465912884) (lf 12953313437) (lf 12953313437)) (node (lf 17114325167) (lf 9371756729744811786280) (lf 17114325167) (lf 17114325167)) (node (lf 1990851) (lf 1130494775330652172) (lf 1990851) (lf 1990851)) (node (lf 3309861) (lf 9076536752677232869390) (lf 3309861) (lf 3309861)))) (node (node (node (lf 13221568645) (lf 3211625) (lf 108857557303352) (lf 13221568645)) (node (lf 127554691580068) (lf 7084261378811794538524) (lf 127554691580068) (lf 127554691580068)) (node (lf 110514207752328) (lf 7084360467899201519662) (lf 110514207752328) (lf 110514207752328)) (node (lf 130307900154029) (lf 140754334023716) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 918828891447050372) (lf 954870333855924252) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 1466419) (lf 9371846795140289593372) (lf 1466419) (lf 1466419)) (node (lf 1531272257522516036) (lf 9298167918430513791028) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 69826975260727) (lf 1130533262130511942) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 10256777044239291965446) (lf 864785697394393132) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 1466539) (lf 7896071241543333707806) (lf 1466539) (lf 1466539)) (node (lf 14832738461) (lf 9371900864724097204300) (lf 14832738461) (lf 14832738461)) (node (lf 2105597) (lf 8560181037701221892104) (lf 2105597) (lf 2105597))) (node (node (lf 29140078370853) (lf 900825483422752832) (lf 29140078370853) (lf 29140078370853)) (node (lf 1663171) (lf 9298059825442386935848) (lf 1663171) (lf 1663171)) (node (lf 15906676901) (lf 1130534357749841932) (lf 15906676901) (lf 15906676901)) (node (lf 3211577) (lf 7305649324896429572116) (lf 3211577) (lf 3211577)))) (node (node (node (lf 4764917767) (lf 3482023) (lf 140750642413636) (lf 4764917767)) (node (lf 3020251173) (lf 9297915703657241051164) (lf 3020251173) (lf 3020251173)) (node (lf 59928551710789) (lf 7379562416274619760686) (lf 59928551710789) (lf 59928551710789)) (node (lf 1958123) (lf 1130538757541249062) (lf 1958123) (lf 1958123))) (node (node (lf 1006739465) (lf 783713201077731358) (lf 1006739465) (lf 1006739465)) (node (lf 12148056213) (lf 6641584558137745408030) (lf 12148056213) (lf 12148056213)) (node (lf 65426780905495) (lf 7822338321638029361206) (lf 65426780905495) (lf 65426780905495)) (node (lf 16577781975) (lf 17180524571) (lf 16577781975) (lf 16577781975))) (node (node (lf 7896026205551422750854) (lf 810743601377476654) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 8389107757) (lf 9371900839435329765406) (lf 8389107757) (lf 8389107757)) (node (lf 14967038111) (lf 698134917183275016) (lf 14967038111) (lf 14967038111)) (node (lf 3449251) (lf 675616915288408076) (lf 3449251) (lf 3449251))) (node (node (lf 6641602578041397330052) (lf 1144019869408149568) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 125908377247941) (lf 7527055302971760164908) (lf 125908377247941) (lf 125908377247941)) (node (lf 16577798375) (lf 1130531059349127182) (lf 16577798375) (lf 16577798375)) (node (lf 3227973) (lf 7305793441184017317910) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 1204357) (lf 3359063) (lf 891802892078989348) (lf 1204357)) (node (lf 8486285992611741450374) (lf 1144026468625399884) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1646665) (lf 8264961094718503436332) (lf 1646665) (lf 1646665)) (node (lf 15638257833) (lf 747682760361295894) (lf 15638257833) (lf 15638257833))) (node (node (lf 13490004101) (lf 3408255) (lf 13490004101) (lf 13490004101)) (node (lf 7449468971) (lf 8264925057125391384604) (lf 7449468971) (lf 7449468971)) (node (lf 16040681671) (lf 8265105211006091182126) (lf 16040681671) (lf 16040681671)) (node (lf 15973843176) (lf 17181925432) (lf 15973843176) (lf 15973843176))) (node (node (lf 46731190509587) (lf 1134993975838007326) (lf 46731190509587) (lf 46731190509587)) (node (lf 1107989974220161174) (lf 9371720695450234617886) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1549287205854937160) (lf 8265060184905422045248) (lf 1549287205854937160) (lf 1549287205854937160)) (node (lf 2056435) (lf 140754334695542) (lf 2056435) (lf 2056435))) (node (node (lf 14832345229) (lf 1144009971319988270) (lf 14832345229) (lf 14832345229)) (node (lf 8523341879) (lf 7084333443002902364200) (lf 8523341879) (lf 8523341879)) (node (lf 942147) (lf 1130533257969762312) (lf 942147) (lf 942147)) (node (lf 3440925) (lf 6051207674188580175886) (lf 3440925) (lf 3440925)))) (node (node (node (lf 2483101701) (lf 3318163) (lf 7305793449980110340134) (lf 2483101701)) (node (lf 7046766629) (lf 1135030259721961539) (lf 7046766629) (lf 7046766629)) (node (lf 57729259970569) (lf 9298077842039919706156) (lf 57729259970569) (lf 57729259970569)) (node (lf 1941613) (lf 1130512369127571492) (lf 1941613) (lf 1941613))) (node (node (lf 5167620109) (lf 810733698323603484) (lf 5167620109) (lf 5167620109)) (node (lf 8781505959233624260750) (lf 7379562406379015110684) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1728595) (lf 9371810779537410097204) (lf 1728595) (lf 1728595)) (node (lf 2072789) (lf 1130538759554515012) (lf 2072789) (lf 2072789))) (node (node (lf 117108525670533) (lf 1008898686447255592) (lf 117108525670533) (lf 117108525670533)) (node (lf 516123) (lf 9297969747952281223198) (lf 516123) (lf 516123)) (node (lf 1728667) (lf 9371864833728054919240) (lf 1728667) (lf 1728667)) (node (lf 9445881521099733975230) (lf 8560036922513145774088) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 1843357) (lf 864791188510081078) (lf 1843357) (lf 1843357)) (node (lf 4362592313) (lf 9371765736944066543656) (lf 4362592313) (lf 4362592313)) (node (lf 7315726437) (lf 1130511268005314572) (lf 7315726437) (lf 7315726437)) (node (lf 3260711) (lf 891790796914212878) (lf 3260711) (lf 3260711)))) (node (node (node (lf 11074183301) (lf 3178861) (lf 891820484265033796) (lf 11074183301)) (node (lf 127554691563656) (lf 7895918118056491204636) (lf 127554691563656) (lf 127554691563656)) (node (lf 127556839309448) (lf 7896017207143898185774) (lf 127556839309448) (lf 127556839309448)) (node (lf 16980484301) (lf 1130511269750145062) (lf 16980484301) (lf 16980484301))) (node (node (lf 1171471) (lf 1008892084880957468) (lf 1171471) (lf 1171471)) (node (lf 12148170899) (lf 9298077833243826683932) (lf 12148170899) (lf 12148170899)) (node (lf 14295916741) (lf 7527136373262611120182) (lf 14295916741) (lf 14295916741)) (node (lf 69826975031351) (lf 140750776918086) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 10671546503) (lf 900827139401121836) (lf 10671546503) (lf 10671546503)) (node (lf 2056363) (lf 7527172388865490616350) (lf 2056363) (lf 2056363)) (node (lf 6510338135) (lf 9298167931624653324364) (lf 6510338135) (lf 6510338135)) (node (lf 17249050817) (lf 1044909887320686600) (lf 17249050817) (lf 17249050817))) (node (node (lf 88255274378863047984037892) (lf 918841539252813888) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 55531042086981) (lf 9298077839840896450600) (lf 55531042086981) (lf 55531042086981)) (node (lf 1892455) (lf 1130485979371716622) (lf 1892455) (lf 1892455)) (node (lf 3391803) (lf 7305793440084505690132) (lf 3391803) (lf 3391803)))) (node (node (node (lf 11208302727) (lf 3252619) (lf 1062958370958999622) (lf 11208302727)) (node (lf 7315234853) (lf 6715389547731715719196) (lf 7315234853) (lf 7315234853)) (node (lf 59928551661581) (lf 8265006131814288850990) (lf 59928551661581) (lf 59928551661581)) (node (lf 16040911023) (lf 107762541953080) (lf 16040911023) (lf 16040911023))) (node (node (lf 5435940873) (lf 819744752982736926) (lf 5435940873) (lf 5435940873)) (node (lf 34638441930775) (lf 7527028273677414498334) (lf 34638441930775) (lf 34638441930775)) (node (lf 103367511432038389123694614) (lf 9371864823832450269238) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 140204310421687) (lf 138004279394392) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 1220745) (lf 864786796906020910) (lf 1220745) (lf 1220745)) (node (lf 12953559197) (lf 9298167906335885885470) (lf 12953559197) (lf 12953559197)) (node (lf 1843297) (lf 738675560167014408) (lf 1843297) (lf 1843297)) (node (lf 3178761) (lf 8560027917512914272268) (lf 3178761) (lf 3178761))) (node (node (lf 8412526040113556504708) (lf 918844288233209928) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 8412634141899923931268) (lf 9297942734051098345516) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16040911047) (lf 1130485979774369812) (lf 16040911047) (lf 16040911047)) (node (lf 3211591) (lf 747687701855387684) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 1204359) (lf 3539287) (lf 90165859713060) (lf 1204359)) (node (lf 2751782949) (lf 1008922871206674499) (lf 2751782949) (lf 2751782949)) (node (lf 40136939708425) (lf 7822284272944942678060) (lf 40136939708425) (lf 40136939708425)) (node (lf 1908937) (lf 1130511268676403222) (lf 1908937) (lf 1908937))) (node (node (lf 1006739467) (lf 734173611149213724) (lf 1006739467) (lf 1006739467)) (node (lf 7449468943) (lf 7084360458003596869660) (lf 7449468943) (lf 7449468943)) (node (lf 16040648847) (lf 9371954891426951331886) (lf 16040648847) (lf 16040648847)) (node (lf 2023667) (lf 107762542051396) (lf 2023667) (lf 2023667))) (node (node (lf 10182981059645083369476) (lf 1144021518340046878) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 35737953558581) (lf 7527055295275178770462) (lf 35737953558581) (lf 35737953558581)) (node (lf 12765696389844098957338) (lf 8265096213702441074752) (lf 12765696389844098957338) (lf 12765696389844098957338)) (node (lf 1711436586065690684) (lf 7231763262812585050120) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 10551960965571011592206) (lf 864790095440904244) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 12953575607) (lf 7895990182247599030312) (lf 12953575607) (lf 12953575607)) (node (lf 1876163) (lf 140747891343368) (lf 1876163) (lf 1876163)) (node (lf 3359007) (lf 6125057700878335901710) (lf 3359007) (lf 3359007)))) (node (node (node (lf 4630618117) (lf 3490145) (lf 891803991590617126) (lf 4630618117)) (node (lf 3825541129) (lf 1144037463741677664) (lf 3825541129) (lf 3825541129)) (node (lf 57730333745161) (lf 9371900847131911159852) (lf 57730333745161) (lf 57730333745161)) (node (lf 68726792233005) (lf 137999715860516) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 112710479093899) (lf 878301993364799516) (lf 112710479093899) (lf 112710479093899)) (node (lf 4362461225) (lf 8265006121918684200988) (lf 4362461225) (lf 4362461225)) (node (lf 14295916691) (lf 9298059832039456702516) (lf 14295916691) (lf 14295916691)) (node (lf 1745077) (lf 108857020432411) (lf 1745077) (lf 1745077))) (node (node (lf 30238650327059) (lf 1144006675268616232) (lf 30238650327059) (lf 30238650327059)) (node (lf 1548467) (lf 7527091324072197799966) (lf 1548467) (lf 1548467)) (node (lf 15101305045) (lf 9371900862525073948744) (lf 15101305045) (lf 15101305045)) (node (lf 17249067261) (lf 1044909887320424456) (lf 17249067261) (lf 17249067261))) (node (node (lf 319523) (lf 954870335600754742) (lf 319523) (lf 319523)) (node (lf 17248559293) (lf 7896071247040891846696) (lf 17248559293) (lf 17248559293)) (node (lf 7315693605) (lf 137998105182220) (lf 7315693605) (lf 7315693605)) (node (lf 3309867) (lf 78071231807502) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1006706695) (lf 3342701) (lf 107758045757508) (lf 1006706695)) (node (lf 90068884478223274941366282) (lf 6346436651858344083484) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 12175328511995280900106) (lf 7084369475098456277038) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 139104127393965) (lf 137999850012710) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 96217938911371) (lf 1144000075715338268) (lf 96217938911371) (lf 96217938911371)) (node (lf 8929043885775664726162) (lf 9371900838335818137628) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 14295802005) (lf 9298023804341949300790) (lf 14295802005) (lf 14295802005)) (node (lf 13798700558169410289718) (lf 16845045840) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 14429642887) (lf 954870334929666092) (lf 14429642887) (lf 14429642887)) (node (lf 4362575925) (lf 9371846796239801221150) (lf 4362575925) (lf 4362575925)) (node (lf 6376054815) (lf 9298167936022699835476) (lf 6376054815) (lf 6376054815)) (node (lf 3195139) (lf 639588116658765836) (lf 3195139) (lf 3195139))) (node (node (lf 95119098552453) (lf 963875879145463872) (lf 95119098552453) (lf 95119098552453)) (node (lf 97926681115941660810297348) (lf 9371909852132142661672) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7047274535) (lf 85221681070094) (lf 7047274535) (lf 7047274535)) (node (lf 3375425) (lf 6125057705276382412822) (lf 3375425) (lf 3375425)))) (node (node (node (lf 13355835527) (lf 3449251) (lf 1071965570348023878) (lf 13355835527)) (node (lf 130303739125925) (lf 7822194192156302082076) (lf 130303739125925) (lf 130303739125925)) (node (lf 12249124496039062568972) (lf 7896107279136445759534) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 17114718443) (lf 10402529336) (lf 17114718443) (lf 17114718443))) (node (node (lf 663565) (lf 864777994370547742) (lf 663565) (lf 663565)) (node (lf 65424633258007) (lf 9297915704756752678942) (lf 65424633258007) (lf 65424633258007)) (node (lf 135804653068487) (lf 9298122883533751631926) (lf 135804653068487) (lf 135804653068487)) (node (lf 135805189939383) (lf 17180876888) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 1286299) (lf 918841538044854318) (lf 1286299) (lf 1286299)) (node (lf 16980091061) (lf 6641602578033813061672) (lf 16980091061) (lf 16980091061)) (node (lf 193520556818520) (lf 137997836550152) (lf 193520556818520) (lf 193520556818520)) (node (lf 3326217) (lf 76971183112204) (lf 3326217) (lf 3326217))) (node (node (lf 88859811120685952419553314) (lf 1008916274136809539) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 12027736550504451858498) (lf 7379508371979579588652) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 15503777959) (lf 85222083723284) (lf 15503777959) (lf 15503777959)) (node (lf 3457353) (lf 8560036937906308562980) (lf 3457353) (lf 3457353)))))) (node (node (node (node (node (lf 548869) (lf 3457357) (lf 1044925280483213348) (lf 548869)) (node (lf 127005338443943) (lf 1144024269602144328) (lf 127005338443943) (lf 127005338443943)) (node (lf 15503794375) (lf 9297969755648862617644) (lf 15503794375) (lf 15503794375)) (node (lf 13282128667113555558440) (lf 137998642053140) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 1122313) (lf 3416479) (lf 135247849783376) (lf 1122313)) (node (lf 1062944631225090188) (lf 6641611578635998052380) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 130305886822541) (lf 7896125293534955274286) (lf 130305886822541) (lf 130305886822541)) (node (lf 17114718383) (lf 138004279394360) (lf 17114718383) (lf 17114718383))) (node (node (lf 10134659219) (lf 918841536971112478) (lf 10134659219) (lf 10134659219)) (node (lf 93696104730989123407757334) (lf 7084324430306089467934) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1108003719927611542) (lf 7822320312737077985344) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 2105577) (lf 1130538761970434152) (lf 2105577) (lf 2105577))) (node (node (lf 1279038238836817932) (lf 1008901980485435427) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 1564735) (lf 7822194198753371848744) (lf 1564735) (lf 1564735)) (node (lf 140752589668572) (lf 85221278613512) (lf 140752589668572) (lf 140752589668572)) (node (lf 3211543) (lf 76971720179724) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1597579) (lf 3342681) (lf 140748494864420) (lf 1597579)) (node (lf 2751782921) (lf 1008923970718318659) (lf 2751782921) (lf 2751782921)) (node (lf 48933166964745) (lf 7527172396562072010796) (lf 48933166964745) (lf 48933166964745)) (node (lf 7449960523) (lf 1130538756467507222) (lf 7449960523) (lf 7449960523))) (node (node (lf 9597722763) (lf 878294296783290396) (lf 9597722763) (lf 9597722763)) (node (lf 131404458746023) (lf 9371756723147742019612) (lf 131404458746023) (lf 131404458746023)) (node (lf 130856783528078) (lf 9371765743541136310324) (lf 130856783528078) (lf 130856783528078)) (node (lf 16309182643) (lf 138001863344196) (lf 16309182643) (lf 16309182643))) (node (node (lf 117108525670547) (lf 878301994170105896) (lf 117108525670547) (lf 117108525670547)) (node (lf 1405154423445291048) (lf 9371729702649489375262) (lf 1405154423445291048) (lf 1405154423445291048)) (node (lf 1810587) (lf 9371909865326282195008) (lf 1810587) (lf 1810587)) (node (lf 2089087) (lf 738665111048454152) (lf 2089087) (lf 2089087))) (node (node (lf 12819095695) (lf 1008905279020490804) (lf 12819095695) (lf 12819095695)) (node (lf 12819292319) (lf 7084360464600666636328) (lf 12819292319) (lf 12819292319)) (node (lf 1990891) (lf 698140415009931276) (lf 1990891) (lf 1990891)) (node (lf 3178789) (lf 738668410120208398) (lf 3178789) (lf 3178789)))) (node (node (node (lf 9463472261) (lf 3228003) (lf 107757508788280) (lf 9463472261)) (node (lf 128104447402121) (lf 6420178592157042720796) (lf 128104447402121) (lf 128104447402121)) (node (lf 128106595147913) (lf 9371954890327439704108) (lf 128106595147913) (lf 128106595147913)) (node (lf 15906726061) (lf 1071946881670430756) (lf 15906726061) (lf 15906726061))) (node (node (lf 112711552966797) (lf 900827138327379996) (lf 112711552966797) (lf 112711552966797)) (node (lf 532525) (lf 7896107269240841109532) (lf 532525) (lf 532525)) (node (lf 1744981) (lf 9298113875234985246772) (lf 1744981) (lf 1744981)) (node (lf 1135040162306883764) (lf 1044943975603830854) (lf 1135040162306883764) (lf 1135040162306883764))) (node (node (lf 10256777031044682629126) (lf 810742495423397932) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 1564843) (lf 7379562407478526738462) (lf 1564843) (lf 1564843)) (node (lf 16980353237) (lf 9371954905720602493000) (lf 16980353237) (lf 16980353237)) (node (lf 17249067201) (lf 8560172030501967134728) (lf 17249067201) (lf 17249067201))) (node (node (lf 1400995) (lf 1135007172595253302) (lf 1400995) (lf 1400995)) (node (lf 680003) (lf 7822320299542938452008) (lf 680003) (lf 680003)) (node (lf 15638241445) (lf 1062934733606715404) (lf 15638241445) (lf 15638241445)) (node (lf 3359031) (lf 6051207677487115059220) (lf 3359031) (lf 3359031)))) (node (node (node (lf 2617368583) (lf 3285391) (lf 1044942872669519940) (lf 2617368583)) (node (lf 15772016811) (lf 7822176177757792567324) (lf 15772016811) (lf 15772016811)) (node (lf 1663115) (lf 8264961095818015064110) (lf 1663115) (lf 1663115)) (node (lf 1648378493627318318) (lf 1062940781927301158) (lf 1648378493627318318) (lf 1648378493627318318))) (node (node (lf 11745222791) (lf 774706001822973982) (lf 11745222791) (lf 11745222791)) (node (lf 11363464596172608782356) (lf 9372080982320913285148) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 48934106488855) (lf 8265042165009354391606) (lf 48934106488855) (lf 48934106488855)) (node (lf 17114783975) (lf 130852286480464) (lf 17114783975) (lf 17114783975))) (node (node (lf 100615985488007) (lf 1135014320024813612) (lf 100615985488007) (lf 100615985488007)) (node (lf 4094074909) (lf 9371864810638310735902) (lf 4094074909) (lf 4094074909)) (node (lf 15101321375) (lf 9372081014206750490710) (lf 15101321375) (lf 15101321375)) (node (lf 3350935) (lf 6051198665889813790732) (lf 3350935) (lf 3350935))) (node (node (lf 99517413499013) (lf 1135012670153392192) (lf 99517413499013) (lf 99517413499013)) (node (lf 125908377215173) (lf 6715398563727063498796) (lf 125908377215173) (lf 125908377215173)) (node (lf 7986798631) (lf 85221681266702) (lf 7986798631) (lf 7986798631)) (node (lf 3547567) (lf 738672808166719510) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3424597) (lf 882795692824231972) (lf 77978150488493595035746308)) (node (lf 127005875364007) (lf 1008918479804039244) (lf 127005875364007) (lf 127005875364007)) (node (lf 15503909063) (lf 7527091331768779194412) (lf 15503909063) (lf 15503909063)) (node (lf 15638257865) (lf 1130533258775068692) (lf 15638257865) (lf 15638257865))) (node (node (lf 11342520455) (lf 3539325) (lf 140753326932056) (lf 11342520455)) (node (lf 1433647) (lf 7527055294175667142684) (lf 1433647) (lf 1433647)) (node (lf 1062970472097464460) (lf 8265096203806836424750) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 17248919785) (lf 138004682096696) (lf 17248919785) (lf 17248919785))) (node (node (lf 14161207443) (lf 1008893184392585246) (lf 14161207443) (lf 14161207443)) (node (lf 135801968320663) (lf 7895981169550786134046) (lf 135801968320663) (lf 135801968320663)) (node (lf 48934106603593) (lf 9371846814931498893376) (lf 48934106603593) (lf 48934106603593)) (node (lf 1040507) (lf 140754334613612) (lf 1040507) (lf 1040507))) (node (node (lf 10537312397) (lf 1135002771931029550) (lf 10537312397) (lf 10537312397)) (node (lf 8523358271) (lf 9371720700947792756776) (lf 8523358271) (lf 8523358271)) (node (lf 942183) (lf 1044920334828765192) (lf 942183) (lf 942183)) (node (lf 3326231) (lf 1153049057351761932) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1089541) (lf 3473755) (lf 882796790993584166) (lf 1089541)) (node (lf 57727112241161) (lf 1144031961552699459) (lf 57727112241161) (lf 57727112241161)) (node (lf 44535120437257) (lf 7822338316140471222316) (lf 44535120437257) (lf 44535120437257)) (node (lf 15906726091) (lf 882795697320525860) (lf 15906726091) (lf 15906726091))) (node (node (lf 7453250302387237781643) (lf 783715955829489692) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1071952929991475342) (lf 8264961085922410414108) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 5436448841) (lf 7896071253637961613364) (lf 5436448841) (lf 5436448841)) (node (lf 16980533461) (lf 1130533261996294212) (lf 16980533461) (lf 16980533461))) (node (node (lf 12147925125) (lf 918841537642201128) (lf 12147925125) (lf 12147925125)) (node (lf 499739) (lf 7527082316872943042590) (lf 499739) (lf 499739)) (node (lf 1826971) (lf 7896125307828606435400) (lf 1826971) (lf 1826971)) (node (lf 115457101795695841518534718) (lf 7231871349203642138632) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 1581215) (lf 1144013269854871604) (lf 1581215) (lf 1581215)) (node (lf 17114325151) (lf 7379517376979811090472) (lf 17114325151) (lf 17114325151)) (node (lf 1990819) (lf 85221546852364) (lf 1990819) (lf 1990819)) (node (lf 3326245) (lf 1153012773601722382) (lf 3326245) (lf 3326245)))) (node (node (node (lf 10000375941) (lf 3260777) (lf 5906235448) (lf 10000375941)) (node (lf 1044928033423917192) (lf 7379409283991684235292) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 1044945627757707400) (lf 7379508373079091216430) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 16980484325) (lf 91269867438118) (lf 16980484325) (lf 16980484325))) (node (node (lf 918828892453707914) (lf 963856087936163868) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 3691421747) (lf 7822338307344378200092) (lf 3691421747) (lf 3691421747)) (node (lf 12544182333624451366932) (lf 9371954894725486215220) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 65428660084791) (lf 1130534361642156102) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 10671546515) (lf 864785690951942188) (lf 10671546515) (lf 10671546515)) (node (lf 1466523) (lf 8265006123018195828766) (lf 1466523) (lf 1466523)) (node (lf 16980353181) (lf 8265105227498765598796) (lf 16980353181) (lf 16980353181)) (node (lf 17249050849) (lf 74772696924168) (lf 17249050849) (lf 17249050849))) (node (node (lf 29140078338053) (lf 900827140743299136) (lf 29140078338053) (lf 29140078338053)) (node (lf 1728707) (lf 9371846801737359360040) (lf 1728707) (lf 1728707)) (node (lf 1876165) (lf 140746884603916) (lf 1876165) (lf 1876165)) (node (lf 3277113) (lf 738671708118220820) (lf 3277113) (lf 3277113)))) (node (node (node (lf 4765048839) (lf 3162487) (lf 1153049061109858372) (lf 4765048839)) (node (lf 7315234859) (lf 9371702679952213475356) (lf 7315234859) (lf 7315234859)) (node (lf 59928820162629) (lf 7527136368864564609070) (lf 59928820162629) (lf 59928820162629)) (node (lf 16040943791) (lf 140748629434406) (lf 16040943791) (lf 16040943791))) (node (node (lf 122893) (lf 878297595452440606) (lf 122893) (lf 122893)) (node (lf 846776247694688404) (lf 6715371534432717832222) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 103367511432038939215151174) (lf 7896125297933001785398) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16577781943) (lf 17181139024) (lf 16577781943) (lf 16577781943))) (node (node (lf 1237141) (lf 810743594935025710) (lf 1237141) (lf 1237141)) (node (lf 8389107741) (lf 8265105202209998159902) (lf 8389107741) (lf 8389107741)) (node (lf 2089183) (lf 1130480481410842632) (lf 2089183) (lf 2089183)) (node (lf 3514795) (lf 6125057699778824273932) (lf 3514795) (lf 3514795))) (node (node (lf 8412526040113757855906) (lf 1144019866924638272) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 117111747289221) (lf 7822203208151649861676) (lf 117111747289221) (lf 117111747289221)) (node (lf 15638257863) (lf 1062934733740933134) (lf 15638257863) (lf 15638257863)) (node (lf 3293509) (lf 882787995705966614) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 1335429) (lf 3408215) (lf 8560181053094384680996) (lf 1335429)) (node (lf 8486322021408760414342) (lf 963886879429279828) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 44535120453701) (lf 9297978762848117375020) (lf 44535120453701) (lf 44535120453701)) (node (lf 1908965) (lf 1130494776001740822) (lf 1908965) (lf 1908965))) (node (node (lf 110512261111941) (lf 3441023) (lf 110512261111941) (lf 110512261111941)) (node (lf 4228243495) (lf 9297942725255005323292) (lf 4228243495) (lf 4228243495)) (node (lf 13624729743) (lf 9298122879135705120814) (lf 13624729743) (lf 13624729743)) (node (lf 17181819116) (lf 891820483057057819) (lf 17181819116) (lf 17181819116))) (node (node (lf 46732801187861) (lf 1135014319085289502) (lf 46732801187861) (lf 46732801187861)) (node (lf 1107986125593821334) (lf 6641611579735509680158) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1549291054346977352) (lf 9298077853035035983936) (lf 1549291054346977352) (lf 1549291054346977352)) (node (lf 2056427) (lf 5239505895649074839560) (lf 2056427) (lf 2056427))) (node (node (lf 8117414155484147122316) (lf 1144021519413788718) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 4228243487) (lf 7379481348182792060968) (lf 4228243487) (lf 4228243487)) (node (lf 106994141370981130044981282) (lf 1071941932593037320) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3473693) (lf 7305586271203111387150) (lf 3473693) (lf 3473693)))) (node (node (node (lf 4630585349) (lf 3375457) (lf 882796791798988838) (lf 4630585349)) (node (lf 31338833158153) (lf 1135030264486920288) (lf 31338833158153) (lf 31338833158153)) (node (lf 57730333810761) (lf 9371864818334892130348) (lf 57730333810761) (lf 57730333810761)) (node (lf 68726792478797) (lf 90170356006948) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 5167751181) (lf 810733699330375708) (lf 5167751181) (lf 5167751181)) (node (lf 3154485289) (lf 7527136358968959959068) (lf 3154485289) (lf 3154485289)) (node (lf 5839167571) (lf 7527172400960118521908) (lf 5839167571) (lf 5839167571)) (node (lf 2072757) (lf 140750642249755) (lf 2072757) (lf 2072757))) (node (node (lf 117110136348821) (lf 1008898681950724136) (lf 117110136348821) (lf 117110136348821)) (node (lf 1007679) (lf 9371756724247253647390) (lf 1007679) (lf 1007679)) (node (lf 2056395) (lf 7896161336625625464904) (lf 2056395) (lf 2056395)) (node (lf 9445881521099197104318) (lf 1153012773199069192) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 1843393) (lf 900819991971561526) (lf 1843393) (lf 1843393)) (node (lf 4362575929) (lf 7379562412976084877352) (lf 4362575929) (lf 4362575929)) (node (lf 7047258181) (lf 891797947766325260) (lf 7047258181) (lf 7047258181)) (node (lf 3309863) (lf 891790797451083790) (lf 3309863) (lf 3309863)))) (node (node (node (lf 13221666949) (lf 3195245) (lf 8560181070686570725444) (lf 13221666949)) (node (lf 1400875) (lf 8264852999531353325596) (lf 1400875) (lf 1400875)) (node (lf 1663051) (lf 8264952088618760306734) (lf 1663051) (lf 1663051)) (node (lf 16980484269) (lf 891803996086911014) (lf 16980484269) (lf 16980484269))) (node (node (lf 2080497675) (lf 1008913529384468508) (lf 2080497675) (lf 2080497675)) (node (lf 16308936883) (lf 9371864809538799108124) (lf 16308936883) (lf 16308936883)) (node (lf 117112149942421) (lf 7822284278442500816950) (lf 117112149942421) (lf 117112149942421)) (node (lf 13798732086116386390102) (lf 140754334302278) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 12282224791) (lf 918828892922937388) (lf 12282224791) (lf 12282224791)) (node (lf 2056347) (lf 7822320294045380313118) (lf 2056347) (lf 2056347)) (node (lf 8523620447) (lf 9371954907919625748556) (lf 8523620447) (lf 8523620447)) (node (lf 2105569) (lf 140746615881736) (lf 2105569) (lf 2105569))) (node (node (lf 88255274414891845003001860) (lf 954868685058244672) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 46734412128261) (lf 9371864816135868874792) (lf 46734412128261) (lf 46734412128261)) (node (lf 7449944167) (lf 738668406630473742) (lf 7449944167) (lf 7449944167)) (node (lf 3506491) (lf 882786896194338836) (lf 3506491) (lf 3506491)))) (node (node (node (lf 13355786375) (lf 3277175) (lf 1071965570347958342) (lf 13355786375)) (node (lf 7315234829) (lf 7084324429206577840156) (lf 7315234829) (lf 7315234829)) (node (lf 12249124497688531386436) (lf 9298023799943902789678) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 2089199) (lf 138001863180344) (lf 2089199) (lf 2089199))) (node (node (lf 663567) (lf 819741998096760862) (lf 663567) (lf 663567)) (node (lf 31339772698647) (lf 7822176178857304195102) (lf 31339772698647) (lf 31339772698647)) (node (lf 135804116164807) (lf 8265096208204882935862) (lf 135804116164807) (lf 135804116164807)) (node (lf 140204310323415) (lf 138004547862616) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 10067542152) (lf 864786790463569966) (lf 10067542152) (lf 10067542152)) (node (lf 16980123837) (lf 9371954882630858309662) (lf 16980123837) (lf 16980123837)) (node (lf 53332690018385) (lf 1130493675550572552) (lf 53332690018385) (lf 53332690018385)) (node (lf 3211529) (lf 1153011673955860492) (lf 3211529) (lf 3211529))) (node (node (lf 1368103) (lf 954873085252239432) (lf 1368103) (lf 1368103)) (node (lf 8412670170696942895236) (lf 9371729710346070769708) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16040911015) (lf 1130493676355878932) (lf 16040911015) (lf 16040911015)) (node (lf 3260743) (lf 7305658340891777351716) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 1335431) (lf 3178841) (lf 1044925280483409956) (lf 1335431)) (node (lf 31338833174565) (lf 1008922877850550356) (lf 31338833174565) (lf 31338833174565)) (node (lf 48933703852103) (lf 7896071249239915102252) (lf 48933703852103) (lf 48933703852103)) (node (lf 1908905) (lf 1130512368188047382) (lf 1908905) (lf 1908905))) (node (node (lf 5033271307) (lf 711654507528044572) (lf 5033271307) (lf 5033271307)) (node (lf 61026049810471) (lf 7379508363183486566428) (lf 61026049810471) (lf 61026049810471)) (node (lf 16040845455) (lf 9372080992216517935150) (lf 16040845455) (lf 16040845455)) (node (lf 1990867) (lf 138001863278660) (lf 1990867) (lf 1990867))) (node (node (lf 10537312403) (lf 774711505823563816) (lf 10537312403) (lf 10537312403)) (node (lf 31339772813353) (lf 7822203200455068467230) (lf 31339772813353) (lf 31339772813353)) (node (lf 1827037) (lf 9298113881832055013440) (lf 1827037) (lf 1827037)) (node (lf 208915598884924) (lf 639585919246123016) (lf 208915598884924) (lf 208915598884924))) (node (node (lf 10551960982613777399830) (lf 864790088998453300) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 12953575599) (lf 8264925063722461151272) (lf 12953575599) (lf 12953575599)) (node (lf 1876131) (lf 140754333794312) (lf 1876131) (lf 1876131)) (node (lf 3408159) (lf 738668407972724750) (lf 3408159) (lf 3408159)))) (node (node (node (lf 2483200005) (lf 3514795) (lf 91265371340838) (lf 2483200005)) (node (lf 7046897705) (lf 1144052852273938499) (lf 7046897705) (lf 7046897705)) (node (lf 99135164195684672269221896) (lf 8265105209906579554348) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 13429788191944845590572) (lf 1044925283906158628) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 112711552835723) (lf 864780749122306076) (lf 112711552835723) (lf 112711552835723)) (node (lf 385065) (lf 9298023790048298139676) (lf 385065) (lf 385065)) (node (lf 16309215443) (lf 9371846808334429126708) (lf 16309215443) (lf 16309215443)) (node (lf 16980418773) (lf 108862053679174) (lf 16980418773) (lf 16980418773))) (node (node (lf 47830836371475) (lf 1144021519011135528) (lf 47830836371475) (lf 47830836371475)) (node (lf 1548459) (lf 7822239229252087496734) (lf 1548459) (lf 1548459)) (node (lf 15101305037) (lf 8265105225299742343240) (lf 15101305037) (lf 15101305037)) (node (lf 141304359002337) (lf 140746615619592) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 352291) (lf 1008906378532012067) (lf 352291) (lf 352291)) (node (lf 140750441922748) (lf 8265006128515753967656) (lf 140750441922748) (lf 140750441922748)) (node (lf 6778560549) (lf 85221547114508) (lf 6778560549) (lf 6778560549)) (node (lf 3178801) (lf 1044913185855504398) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1543577607) (lf 3162479) (lf 1044942872669454404) (lf 1543577607)) (node (lf 11745468587) (lf 6420223628153316507676) (lf 11745468587) (lf 11745468587)) (node (lf 1679563) (lf 7379517380278345973806) (lf 1679563) (lf 1679563)) (node (lf 9298226494919463764140) (lf 91269867700262) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 10671480971) (lf 1144021518205829148) (lf 10671480971) (lf 10671480971)) (node (lf 1482805) (lf 8265105201110486532124) (lf 1482805) (lf 1482805)) (node (lf 990909030104334484) (lf 9371810780636921724982) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 13798732086115580952630) (lf 127553751547984) (lf 13798732086115580952630) (lf 13798732086115580952630))) (node (node (lf 14429905047) (lf 963877534184423468) (lf 14429905047) (lf 14429905047)) (node (lf 4362575917) (lf 7822338308443889827870) (lf 4362575917) (lf 4362575917)) (node (lf 8523603999) (lf 9371954912317672259668) (lf 8523603999) (lf 8523603999)) (node (lf 3219847) (lf 7231763265011608305676) (lf 3219847) (lf 3219847))) (node (node (lf 125905692598437) (lf 1008911880586788928) (lf 125905692598437) (lf 125905692598437)) (node (lf 97926681115943859833552900) (lf 9298167911833444024360) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7986864231) (lf 137998239203342) (lf 7986864231) (lf 7986864231)) (node (lf 3408193) (lf 738672806019235862) (lf 3408193) (lf 3408193)))) (node (node (node (lf 11208417415) (lf 3187075) (lf 140750776631366) (lf 11208417415)) (node (lf 130303739076749) (lf 7895981168451274506268) (lf 130303739076749) (lf 130303739076749)) (node (lf 12249124497688531337228) (lf 8265042160611307880494) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 140203773485231) (lf 16844980280) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 663561) (lf 878307491057238046) (lf 663561) (lf 663561)) (node (lf 65424633159703) (lf 9371702681051725103134) (lf 65424633159703) (lf 65424633159703)) (node (lf 135804116066455) (lf 9298167919530025418806) (lf 135804116066455) (lf 135804116066455)) (node (lf 9372058511608756486326) (lf 17181925464) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 1302683) (lf 954858789453594670) (lf 1302683) (lf 1302683)) (node (lf 12684992669) (lf 6715389554328785485864) (lf 12684992669) (lf 12684992669)) (node (lf 193520556818512) (lf 882790748243132424) (lf 193520556818512) (lf 193520556818512)) (node (lf 3457297) (lf 76971719983116) (lf 3457297) (lf 3457297))) (node (node (lf 88859811084653856798556166) (lf 1008916280780783688) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12027664485213765386246) (lf 7527082324569524437036) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 1908841) (lf 137998641856532) (lf 1908841) (lf 1908841)) (node (lf 3244363) (lf 1153012775078117412) (lf 3244363) (lf 3244363)))))) (node (node (node (node (node (lf 155655) (lf 3490125) (lf 140748494667812) (lf 155655)) (node (lf 100616656707719) (lf 954875276826345539) (lf 100616656707719) (lf 100616656707719)) (node (lf 13490512007) (lf 9371756731943835041836) (lf 13490512007) (lf 13490512007)) (node (lf 1621353597059530792) (lf 85222083985428) (lf 1621353597059530792) (lf 1621353597059530792))) (node (node (lf 2751537159) (lf 3441021) (lf 17180590160) (lf 2751537159)) (node (lf 1062952877763674252) (lf 6715398554930970476572) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 1062970472097464516) (lf 8265060175009817395246) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 16040960233) (lf 129752774836280) (lf 16040960233) (lf 16040960233))) (node (node (lf 12013707411) (lf 954849988058832926) (lf 12013707411) (lf 12013707411)) (node (lf 93696104730988573316399126) (lf 7379472335485979164702) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1108007568553853078) (lf 7896107289032050409536) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 17181884648) (lf 140754334580840) (lf 17181884648) (lf 17181884648))) (node (node (lf 1279055281468424212) (lf 1008901980485607470) (lf 1279055281468424212) (lf 1279055281468424212)) (node (lf 4362592311) (lf 7895981175048344272936) (lf 4362592311) (lf 4362592311)) (node (lf 843877) (lf 137997836746760) (lf 843877) (lf 843877)) (node (lf 3227927) (lf 1044912086343876620) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1335443) (lf 3359067) (lf 1044925280483475492) (lf 1335443)) (node (lf 7046766631) (lf 1008923977362178134) (lf 7046766631) (lf 7046766631)) (node (lf 57729259986953) (lf 8265042159511796252716) (lf 57729259986953) (lf 57729259986953)) (node (lf 7449960491) (lf 140754333909014) (lf 7449960491) (lf 7449960491))) (node (node (lf 13624254603) (lf 774708756574732316) (lf 13624254603) (lf 13624254603)) (node (lf 131403384938639) (lf 7084369465202851627036) (lf 131403384938639) (lf 131403384938639)) (node (lf 130856783495310) (lf 7379562419573154644020) (lf 130856783495310) (lf 130856783495310)) (node (lf 2072819) (lf 1044942876092203076) (lf 2072819) (lf 2072819))) (node (node (lf 10537312389) (lf 864783498371137576) (lf 10537312389) (lf 10537312389)) (node (lf 1405158271937331240) (lf 6715425577628246376478) (lf 1405158271937331240) (lf 1405158271937331240)) (node (lf 1827027) (lf 9298167925027583557696) (lf 1827027) (lf 1827027)) (node (lf 14093884496544902529086) (lf 738665111585325064) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 8191210140077751713934) (lf 1008913530995081268) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 17114325175) (lf 7379508369780556333096) (lf 17114325175) (lf 17114325175)) (node (lf 1925315) (lf 738675560435449868) (lf 1925315) (lf 1925315)) (node (lf 3195173) (lf 8560027918612425900046) (lf 3195173) (lf 3195173)))) (node (node (node (lf 10000343173) (lf 3309923) (lf 107758045659192) (lf 10000343173)) (node (lf 128104447385737) (lf 6641539521041959993372) (lf 128104447385737) (lf 128104447385737)) (node (lf 128106595131529) (lf 9372080991117006307372) (lf 128106595131529) (lf 128106595131529)) (node (lf 139104127639757) (lf 140748495478820) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 774704907278172292) (lf 918820090991370268) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 532521) (lf 8265042150715703230492) (lf 532521) (lf 532521)) (node (lf 48933972369429) (lf 8265105214304626065460) (lf 48933972369429) (lf 48933972369429)) (node (lf 2023543) (lf 1130531063107223622) (lf 2023543) (lf 2023543))) (node (node (lf 10256777044239291965458) (lf 819749701120606252) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 1564827) (lf 7527136360068471586846) (lf 1564827) (lf 1564827)) (node (lf 14832803997) (lf 9372081006510169096264) (lf 14832803997) (lf 14832803997)) (node (lf 17249067233) (lf 891787498379329544) (lf 17249067233) (lf 17249067233))) (node (node (lf 1466531) (lf 1135007169977540662) (lf 1466531) (lf 1466531)) (node (lf 1614019) (lf 7896107275837910876200) (lf 1614019) (lf 1614019)) (node (lf 1941733) (lf 1130533258238197772) (lf 1941733) (lf 1941733)) (node (lf 3424567) (lf 6125057704176870785044) (lf 3424567) (lf 3424567)))) (node (node (node (lf 4764852231) (lf 3309935) (lf 1062957271447437380) (lf 4764852231)) (node (lf 8633859947400709554314) (lf 7895963154052764991516) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1679437) (lf 9297978763947629002798) (lf 1679437) (lf 1679437)) (node (lf 13503584176538450182190) (lf 1130533259983028262) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 11745353871) (lf 878296495940796446) (lf 11745353871) (lf 11745353871)) (node (lf 11363464594523139899412) (lf 6346436652957855711262) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 65426915254295) (lf 9298059833138968330294) (lf 65426915254295) (lf 65426915254295)) (node (lf 17114783959) (lf 138004682096720) (lf 17114783959) (lf 17114783959))) (node (node (lf 118208171532423) (lf 1144008874291871788) (lf 118208171532423) (lf 118208171532423)) (node (lf 8389107765) (lf 8265096195010743402526) (lf 8389107765) (lf 8389107765)) (node (lf 1827031) (lf 9372081019704308629600) (lf 1827031) (lf 1827031)) (node (lf 3391749) (lf 666609716033650700) (lf 3391749) (lf 3391749))) (node (node (lf 125906229502117) (lf 1135012667535679552) (lf 125906229502117) (lf 125906229502117)) (node (lf 117111478853765) (lf 7084333445201925619756) (lf 117111478853765) (lf 117111478853765)) (node (lf 6912794663) (lf 137998239399950) (lf 6912794663) (lf 6912794663)) (node (lf 3178821) (lf 8560027923010472411158) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 1106053) (lf 3473749) (lf 8560172045895129923620) (lf 1106053)) (node (lf 6715398561535624495238) (lf 1135019264605519939) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 14430036103) (lf 7822239236948668891180) (lf 14430036103) (lf 14430036103)) (node (lf 15638257833) (lf 1130538756333289492) (lf 15638257833) (lf 15638257833))) (node (node (lf 13490004103) (lf 3359103) (lf 13490004103) (lf 13490004103)) (node (lf 3154468903) (lf 7822203199355556839452) (lf 3154468903) (lf 3154468903)) (node (lf 8707854107422429315212) (lf 9298113871936450363438) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 140753462198504) (lf 138005219033144) (lf 140753462198504) (lf 140753462198504))) (node (node (lf 7748434236364146507923) (lf 1008913529518686238) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 855784546461073558) (lf 8264916051025648255006) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 53332287348809) (lf 7822338327135587500096) (lf 53332287348809) (lf 53332287348809)) (node (lf 2072827) (lf 1130538762373087342) (lf 2072827) (lf 2072827))) (node (node (lf 14832345237) (lf 1135014320159031342) (lf 14832345237) (lf 14832345237)) (node (lf 4228309039) (lf 6641611585233067819048) (lf 4228309039) (lf 4228309039)) (node (lf 843843) (lf 1130531058946473992) (lf 843843) (lf 843843)) (node (lf 3375389) (lf 1153051256375050252) (lf 3375389) (lf 3375389)))) (node (node (node (lf 872488965) (lf 3490139) (lf 1044926379994841126) (lf 872488965)) (node (lf 3825541157) (lf 1144031966183538774) (lf 3825541157) (lf 3825541157)) (node (lf 57730333745221) (lf 7896125292435443646508) (lf 57730333745221) (lf 57730333745221)) (node (lf 16040943819) (lf 1130511269615927332) (lf 16040943819) (lf 16040943819))) (node (node (lf 1155085) (lf 783712101566103580) (lf 1155085) (lf 1155085)) (node (lf 1071961176664260750) (lf 9297978754052024352796) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 6510223437) (lf 8265006135112823734324) (lf 6510223437) (lf 6510223437)) (node (lf 16980533429) (lf 1071964473856475204) (lf 16980533429) (lf 16980533429))) (node (node (lf 14295408773) (lf 954870334661230632) (lf 14295408773) (lf 14295408773)) (node (lf 1007677) (lf 7822230222052832739358) (lf 1007677) (lf 1007677)) (node (lf 1728715) (lf 8265060189303468556360) (lf 1728715) (lf 1728715)) (node (lf 9445881521099734106334) (lf 747672310303211528) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 1843359) (lf 864791188308672547) (lf 1843359) (lf 1843359)) (node (lf 9371810785588483047582) (lf 7896026211044618059816) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 8929278100447367282850) (lf 137998104985612) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3162407) (lf 140747018272782) (lf 3162407) (lf 3162407)))) (node (node (node (lf 11074117765) (lf 3309929) (lf 17180590136) (lf 11074117765)) (node (lf 1044928033423917192) (lf 7526983236581629083676) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 1044945627757707400) (lf 7527082325669036064814) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 15906676941) (lf 137999849816102) (lf 15906676941) (lf 15906676941))) (node (node (lf 7527046286980775231620) (lf 963877533110681628) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 92487031301390908245950482) (lf 7896125283639350624284) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1531272257522515988) (lf 9372080995515052818484) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 69826975162455) (lf 1130538759688732742) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 12282159251) (lf 878307491996762156) (lf 12282159251) (lf 12282159251)) (node (lf 2056371) (lf 9298023791147809767454) (lf 2056371) (lf 2056371)) (node (lf 9298167940976408625308) (lf 9298122895628379537484) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 17249050817) (lf 1044909887320621064) (lf 17249050817) (lf 17249050817))) (node (node (lf 55528894341157) (lf 918839888039215168) (lf 55528894341157) (lf 55528894341157)) (node (lf 1613893) (lf 7896125290236420390952) (lf 1613893) (lf 1613893)) (node (lf 1876133) (lf 698139315632504846) (lf 1876133) (lf 1876133)) (node (lf 3309881) (lf 738671708655091732) (lf 3309881) (lf 3309881)))) (node (node (node (lf 9597689991) (lf 3211639) (lf 108857557385286) (lf 9597689991)) (node (lf 59926403964965) (lf 6420241642551826022428) (lf 59926403964965) (lf 59926403964965)) (node (lf 44535388872717) (lf 7822284274044454305838) (lf 44535388872717) (lf 44535388872717)) (node (lf 17114718439) (lf 140754334040102) (lf 17114718439) (lf 17114718439))) (node (node (lf 5435940877) (lf 810737553727979550) (lf 5435940877) (lf 5435940877)) (node (lf 1499191) (lf 7084306415907579953182) (lf 1499191) (lf 1499191)) (node (lf 103366625961301253300994070) (lf 8265060179407863906358) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 16577650871) (lf 17181925456) (lf 16577650871) (lf 16577650871))) (node (node (lf 10134659209) (lf 819750800632234030) (lf 10134659209) (lf 10134659209)) (node (lf 12953559221) (lf 9298122870339612098590) (lf 12953559221) (lf 12953559221)) (node (lf 1826975) (lf 698136016694919176) (lf 1826975) (lf 1826975)) (node (lf 3547567) (lf 738667310071709708) (lf 3547567) (lf 3547567))) (node (node (lf 8412490009117514285188) (lf 1144021520621748288) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 8412670172896167502018) (lf 7895990184446622285868) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15638257831) (lf 1130533258372415502) (lf 15638257831) (lf 15638257831)) (node (lf 3342661) (lf 891795195497594902) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 1597573) (lf 3424599) (lf 8707755005684329529380) (lf 1597573)) (node (lf 8486322024707295297670) (lf 963886874261880899) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 48933166964805) (lf 7379562415175108132908) (lf 48933166964805) (lf 48933166964805)) (node (lf 15638241481) (lf 85222217941014) (lf 15638241481) (lf 15638241481))) (node (node (lf 13490266249) (lf 3506559) (lf 13490266249) (lf 13490266249)) (node (lf 3154436111) (lf 9371729701549977747484) (lf 3154436111) (lf 3154436111)) (node (lf 16040845511) (lf 9371909855430677545006) (lf 16040845511) (lf 16040845511)) (node (lf 17181819112) (lf 891820488761327684) (lf 17181819112) (lf 17181819112))) (node (node (lf 46732801122309) (lf 1144003926154002462) (lf 46732801122309) (lf 46732801122309)) (node (lf 1107989974220062870) (lf 7084333437505344225310) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 778315) (lf 9371864829330008408128) (lf 778315) (lf 778315)) (node (lf 2072701) (lf 630578719991365640) (lf 2072701) (lf 2072701))) (node (node (lf 1302559) (lf 819754099167117364) (lf 1302559) (lf 1302559)) (node (lf 8523341871) (lf 7527055300772736909352) (lf 8523341871) (lf 8523341871)) (node (lf 1892581) (lf 1130534357481406472) (lf 1892581) (lf 1892581)) (node (lf 3490077) (lf 675618015336906766) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1409392645) (lf 3408225) (lf 882796792335859750) (lf 1409392645)) (node (lf 57728185999397) (lf 1144037461594194016) (lf 57728185999397) (lf 57728185999397)) (node (lf 48933703852041) (lf 8265096202707324796972) (lf 48933703852041) (lf 48933703852041)) (node (lf 68726792478765) (lf 90168208523300) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 42334217805837) (lf 878300893853155356) (lf 42334217805837) (lf 42334217805837)) (node (lf 4362461229) (lf 7822284264148849655836) (lf 4362461229) (lf 4362461229)) (node (lf 14430150867) (lf 7896107282434980642868) (lf 14430150867) (lf 14430150867)) (node (lf 1876181) (lf 140750642700356) (lf 1876181) (lf 1876181))) (node (node (lf 7822230220957683957892) (lf 1008913530189774888) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 94905178124558540946620442) (lf 7084369466302363254814) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1663131) (lf 8265096218100487585864) (lf 1663131) (lf 1663131)) (node (lf 9408965512754617893054) (lf 882780298319167496) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 123158188507292) (lf 900827140072210486) (lf 123158188507292) (lf 123158188507292)) (node (lf 1441187619047702584) (lf 7527136365566029725736) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 7047258149) (lf 1130512367516958732) (lf 7047258149) (lf 7047258149)) (node (lf 3326247) (lf 8560181040999756775438) (lf 3326247) (lf 3326247)))) (node (node (node (lf 13221798021) (lf 3244397) (lf 8781541999571487998020) (lf 13221798021)) (node (lf 3154485291) (lf 9297870667660967264284) (lf 3154485291) (lf 3154485291)) (node (lf 7181279307) (lf 9297969756748374245422) (lf 7181279307) (lf 7181279307)) (node (lf 15906480301) (lf 1130512369261789222) (lf 15906480301) (lf 15906480301))) (node (node (lf 2080497671) (lf 1134992876326379548) (lf 2080497671) (lf 2080497671)) (node (lf 12282388627) (lf 8265096193911231774748) (lf 12282388627) (lf 12282388627)) (node (lf 14832804037) (lf 7896071254737473241142) (lf 14832804037) (lf 14832804037)) (node (lf 13798732086116386390070) (lf 5906235419) (lf 13798732086116386390070) (lf 13798732086116386390070))) (node (node (lf 14429708439) (lf 918841537910636588) (lf 14429708439) (lf 14429708439)) (node (lf 9224227824150015983770) (lf 8265042151815214858270) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 6510338079) (lf 9372081008709192351820) (lf 6510338079) (lf 6510338079)) (node (lf 2105537) (lf 5460875833932270125068) (lf 2105537) (lf 2105537))) (node (node (lf 88255274414894044026257412) (lf 954868679756505152) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 55530505150469) (lf 8265105207707556298792) (lf 55530505150469) (lf 55530505150469)) (node (lf 7986815079) (lf 738668412469018638) (lf 7986815079) (lf 7986815079)) (node (lf 3522875) (lf 1153029266679037972) (lf 3522875) (lf 3522875)))) (node (node (node (lf 10134610055) (lf 3309943) (lf 140750776565830) (lf 10134610055)) (node (lf 59926403915789) (lf 7379472334386467536924) (lf 59926403915789) (lf 59926403915789)) (node (lf 12248998395249496195084) (lf 9371810776238875213870) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 17114718383) (lf 108862053597240) (lf 17114718383) (lf 17114718383))) (node (node (lf 106505) (lf 878301993499017246) (lf 106505) (lf 106505)) (node (lf 65424767508519) (lf 7895963155152276619294) (lf 65424767508519) (lf 65424767508519)) (node (lf 118211661586583) (lf 9298113876334496874550) (lf 118211661586583) (lf 118211661586583)) (node (lf 140204310323383) (lf 138004682096728) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 237595) (lf 878307492130979886) (lf 237595) (lf 237595)) (node (lf 12685058221) (lf 9372080983420424912926) (lf 12685058221) (lf 12685058221)) (node (lf 1585320401457315920) (lf 747682759421771784) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3260681) (lf 747674509326467084) (lf 3260681) (lf 3260681))) (node (node (lf 30239724216359) (lf 963880277192015907) (lf 30239724216359) (lf 30239724216359)) (node (lf 8412670172895966150788) (lf 6715425585324827770924) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16577781959) (lf 747682760227078164) (lf 16577781959) (lf 16577781959)) (node (lf 3293511) (lf 747687703466000420) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 1597575) (lf 3211609) (lf 1062939679261327396) (lf 1597575)) (node (lf 22542605918217) (lf 1135023662652096579) (lf 22542605918217) (lf 22542605918217)) (node (lf 57729796874311) (lf 8265006130714777223212) (lf 57729796874311) (lf 57729796874311)) (node (lf 15638012073) (lf 137998776336406) (lf 15638012073) (lf 15638012073))) (node (node (lf 2885804043) (lf 878288799225069596) (lf 2885804043) (lf 2885804043)) (node (lf 61026049777679) (lf 7527082315773431414812) (lf 61026049777679) (lf 61026049777679)) (node (lf 130856783528134) (lf 7084369478396991160372) (lf 130856783528134) (lf 130856783528134)) (node (lf 1990835) (lf 107758045659163) (lf 1990835) (lf 1990835))) (node (node (lf 12147925139) (lf 783718705078321192) (lf 12147925139) (lf 12147925139)) (node (lf 35737953558569) (lf 7895990176750040891422) (lf 35737953558569) (lf 35737953558569)) (node (lf 1810643) (lf 9371900858127027437632) (lf 1810643) (lf 1810643)) (node (lf 1711436586065690684) (lf 639585919782993928) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 10551960982613777399822) (lf 900827139937992756) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 12953575583) (lf 9297942731852075089960) (lf 12953575583) (lf 12953575583)) (node (lf 1925351) (lf 698136016963354636) (lf 1925351) (lf 1925351)) (node (lf 3440927) (lf 7231862345302922264590) (lf 3440927) (lf 3440927)))) (node (node (node (lf 4630683653) (lf 3539297) (lf 1044926379995103270) (lf 4630683653)) (node (lf 7046766601) (lf 1144052856904466556) (lf 7046766601) (lf 7046766601)) (node (lf 99135754527527676485861384) (lf 9298122878036193493036) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 13429720636300764741676) (lf 1130531060825522212) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 95118293049477) (lf 864776894858919964) (lf 95118293049477) (lf 95118293049477)) (node (lf 532527) (lf 9371810766343270563868) (lf 532527) (lf 532527)) (node (lf 14430134419) (lf 8265060178308352278580) (lf 14430134419) (lf 14430134419)) (node (lf 16980418741) (lf 138001997496390) (lf 16980418741) (lf 16980418741))) (node (node (lf 47830836371463) (lf 783720904101576748) (lf 47830836371463) (lf 47830836371463)) (node (lf 1548443) (lf 8264961087021922041886) (lf 1548443) (lf 1548443)) (node (lf 16980386013) (lf 9298122893429356281928) (lf 16980386013) (lf 16980386013)) (node (lf 141304359002305) (lf 7305793433487435923464) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 417827) (lf 1008906378532118582) (lf 417827) (lf 417827)) (node (lf 565315) (lf 9298023796645367906344) (lf 565315) (lf 565315)) (node (lf 15906709733) (lf 137998105247756) (lf 15906709733) (lf 15906709733)) (node (lf 3195187) (lf 140747018469390) (lf 3195187) (lf 3195187)))) (node (node (node (lf 2617319431) (lf 3211631) (lf 1062957271447371844) (lf 2617319431)) (node (lf 11611234443) (lf 7084306414808068325404) (lf 11611234443) (lf 11611234443)) (node (lf 15772262603) (lf 7527091332868290822190) (lf 15772262603) (lf 15772262603)) (node (lf 1957999) (lf 137999850078246) (lf 1957999) (lf 1957999))) (node (node (lf 11745222795) (lf 756694358199435294) (lf 11745222795) (lf 11745222795)) (node (lf 31339638579221) (lf 9298122869240100470812) (lf 31339638579221) (lf 31339638579221)) (node (lf 1761367) (lf 7527172402059630149686) (lf 1761367) (lf 1761367)) (node (lf 17114783987) (lf 138004279394384) (lf 17114783987) (lf 17114783987))) (node (node (lf 100615985488019) (lf 1008900880973979692) (lf 100615985488019) (lf 100615985488019)) (node (lf 4362575901) (lf 7896125284738862252062) (lf 4362575901) (lf 4362575901)) (node (lf 15101321431) (lf 9372081013107238862932) (lf 15101321431) (lf 15101321431)) (node (lf 3260675) (lf 639588118269378572) (lf 3260675) (lf 3260675))) (node (node (lf 99517145063557) (lf 1008911876090257472) (lf 99517145063557) (lf 99517145063557)) (node (lf 117111747322053) (lf 9371954888128416448552) (lf 117111747322053) (lf 117111747322053)) (node (lf 7449927751) (lf 882790748645785614) (lf 7449927751) (lf 7449927751)) (node (lf 3440961) (lf 7231862349700968775702) (lf 3440961) (lf 3440961)))) (node (node (node (lf 13355901063) (lf 3219847) (lf 127550328864848) (lf 13355901063)) (node (lf 130304812884109) (lf 8264916049926136627228) (lf 130304812884109) (lf 130304812884109)) (node (lf 112713566560397) (lf 9298059828740921819182) (lf 112713566560397) (lf 112713566560397)) (node (lf 16040943791) (lf 10402594872) (lf 16040943791) (lf 16040943791))) (node (node (lf 1225023080049508360) (lf 900806791725080606) (lf 1225023080049508360) (lf 1225023080049508360)) (node (lf 93696104730989123407855654) (lf 6420241643651337650206) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1108007568553951430) (lf 9371954895824997842998) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 2105591) (lf 1062977065811017832) (lf 2105591) (lf 2105591))) (node (node (lf 1269907) (lf 954870335063883822) (lf 1269907) (lf 1269907)) (node (lf 16980091053) (lf 7084324435803647606824) (lf 16980091053) (lf 16980091053)) (node (lf 193520556769360) (lf 1130511267736879112) (lf 193520556769360) (lf 193520556769360)) (node (lf 3195157) (lf 140746884055052) (lf 3195157) (lf 3195157))) (node (node (lf 88859811120682653817520134) (lf 1135017065582231619) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 12027736542807803314182) (lf 7822230229749414133804) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1621353597059760200) (lf 1130511268542185492) (lf 1621353597059760200) (lf 1621353597059760200)) (node (lf 3293515) (lf 891802890870915108) (lf 3293515) (lf 3293515)))))))
set_option maxRecDepth 524288 in
private def p32052 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1f4419b47778f1221943bb51ad837608948d651e38ac2161284fc4eb05f2427a8f0c2f5235d179603485e52301207e0e190ce8fd31bbc18a4589899200fc289881f104621fc41987e910ee0f6c2c486daa3af01b48eb51ab80da46ac8a941498292040c8cc51df8dde14128dbc3c707e944ee297852909fd1f9e89d87ae8f0700fc264810307b605243f3887d0f0540768db901ca3bb0be436d51db85ea07fa8ecc52f09fd47361e380512399475e2f191a722a5475622e84a4a2a706ec8a951b185ee0bd48d89022a3a7188c31f51d1820605228e7c0f11f45469e8d387f6a39b12141f951cb81ee3dbc01a803120163f348e4c485232d471e241847f0a71471627a8538a387159c29c51aba3561eda8cbc04d01e2465c7d151c1831a013406451bf8dbe16ba8dec0610bc546ee3ec8878908721fc4218594a373070c10a51b78e0a40928dad02109363e8a8d9c1bb00be454e2f29152a36313f47f146dd8f221e7236cc26506ad163636e858d0db146be0dd85e703fd46b614b81fca3571f643fc914e8bc70f042f184e3080146568ca87b6a30f176c17a9187227a46928d4c87d0ee6022a8d3c8330f6946962d98604a34744bc42451a1806205b47e65133853207f21fec3c107f9141e1e484432265141628285270a0d467e2aa838d2225467625b8502a3371a6c2e685aea33305cc7e6518f89920f6a84fd18f23220522001c0030876406a436c3c7213d000e43687830bae466436d85890c0a213c419877900ba0524001808aa333139c80d5197831a45628cac7d910a21802017c033005e3dba8c9c3c1080205148c8d17b0fe9463e2f184eb080146368b58061109e022c8c5c8330ef10c5e2fb807508210c5618a8343062d46260229162807b06e401e51878376460a8c2c1bb05ee08ac0ff913d0c0d45160dd822903fa451404551838bb601a40ff51818376040c17a81ff22ff05248bec7b322f721943c4517982f21c342aa83990e52425c0ce51778ace100c27f50cf8102433a8bac1570ad6140a8b9c56d0cea1cba86bc3ab21ad45c68b78cb106d62fe28b7c36106b60d7460251078dd2441a8b6c45d094102ae253849f015603a28b5c5d90c0945a62e881f289ab135429c5167814a031a13bc3a3061d074e0dc803904ee074a8b2c0a501d1458e05280caa2c3070c10bc5f9042d457e44c87d7866e1f943eb515d8602456e44a87c790f61f1a12fc2830516097c0645159814a03228abc18102f603228aac1c504be00aa8a9c2f703fd454600e85aea29f179c8a6c3c107fd452e1e0806d080145261688356a28f070c2fa85aea28b1f8c3b951438ac212823d3c06f01511dd63d3887f0ee94506301913f83fa44f63f18848a27721f43de51398fe244de43e8772a26b132c443880d90f62032899c04b07e9220e2d787130d4214e23b4c8830ed244c641b857a87b30efc1ec43fb87820fea897c87d0fe144b60dc81d28e371c2c38d47198e161c62894c713225144ae1df85b508560f62894c69d0a7100f617085b7007a0752893c5b5085e18123e4c3250f5e21f43e440a984ba02a4074512582ae15ac0d340d18ae20eb439a40cd819a004406851238a860f7c24451218e2215a437c8732a23f186c34c511d87421c4436f87450e65446e35e86ad0b5d1c7e1b5863b0e3d446641d883d0fc1445e1d0873489e313c43b5879e8e471524391511588c61c542b6867b0e6a0d14318475d8e1e1c8c34d85c70b5d1d6e006875d0eb5444e2be872b2223223c41a510f87561cda886c5c307dd442e2ea8606a21316dc0e95107874e1cc2882c4d309ae14e2881c573036d1d8605482a101d11d663e487cd0eb21d84436884d22031b6c2c48604a1ff0b641ab50fd8f5a1f2a410c7611042144a39bc7110e6d43ee43287cca1f30f1c0e08057005512062e4848107ed43de2a18538a1eb43c430250c5800e0004862477f90fe1dfa879c87d10b943c63d6884aa1df174402b83f28fdb20cc3f650c58236431428947ad90fe1e9a3b2c7650f5902b60c080ac90332194410479b90321e6a876c45d09114386870879aa1d7197c15747718f361dc441a857ca1d31c4410b85f50bf21cda873c5f9042943960e18216a1c7039c15750e1912220d286fc1a9151143760998125005504be090812f0055436e073825d055d43662a184dca1af1c442b686850e6943560e185fb042d1e06432878090af21cc42b50c5a18a1dfa869c70f0e45434643f87e8a19f17ec10a48139122204a866c791106d432e84e8836903322444404817907a20623b5c76b102d43068608b5103622962860c1ad21811eae3f688330f5543261b890aea18f144c3f490c590fe207a861c7c310f61e4a860c1a9157d1cc63888730a17f181485ec7e910fe212a85dc7c310f6221a85cc25d055542de3b6888aa16b02bc31990aea167223c44042b386960aca858c1c5038e0d5a857c25d050d42b619e82aa8e3b1c2c38e50ab8fba1e464428790a15307641bb82808f8322143e050a787960f3429c50a585a24282851c36106be2b22850c25d06ee0d5a0c3c177030d427e2e683f48fc721f43d7476f8ede1f8a420c7591082165284ec8851105426e3ed909991221e6a84bc8970f4320f43d0488f9122223a84ac3770505424e44788910fb51db63b68796a12305dc1af8186a11f05e42ab838b0339) (ReplayFast.packedGroup 6 0xf242ec711222d12061e3848090a30f1c886476180f21d82087c17f021d099e0e282668e5f1c4439747338e221cca39ac7110e69084e0e182128423070c108419582f606520f9c1c103e507c60e081f083db07040f641ef838207ba107c1c3041d0fc61e383f087ef0f1c1fb46318e2a18c2208c3c908210b6e0e382da89870f3426141eb838207aa0d3c17d034d21361b6871c87e70f1c1f943ef878e0fba3bcc07d0ef120962b691ec8fb317dc43447cd874e4482068c71101a11ede04090d48ef70f1c87744d79fea40242ed828a80cf019c0368f9a89a70d2c1a28310851710bc3e6402f800605c401741ff8d361bf20a4c5db03761dec0ff402fa0363f8c01780631f4601ac80881490bf6000c039828b093640841e484110ace400471a80031c72134c80e842f10990a2e7f1802f00d640440318fa3093640847f1802f00d6404400184432016406c209884d20010a16142833d0515085629084a4805f406c71c80031c6a08540178413029217ec03983c90822159c80e842f09a7402c02583c90b9a141c1f984d709a647aa3c6c0730131181633c86928b1301a40dd91d122fa460a0a4c0031fc63fdc0348215203a176c800802f0456104c80d91e707920524001402fa0363f8c10a83c900064074800802f1fee06ec2ed822b05ea460c3db87d9104a21448938605201616c42218507098a144c0a4c4df09ce0c5c811402f842a17ec7f19001203a000c03a83c9047a162420884df10ba408c17c802f0fb21e340a4485d8dfe40922c4d01d042a070c80d8fe30006025c22190cf20160bbc1df90250dfe408c2eb84e70b124662426d01d047a000c2ea87cd23310c9e01f83268eef089c3bb481d8b924732405c3a321491e5e3cb8337107a1f523f8c7d90f6d06461158190842b000c0b982148f9f089c0dd910b053244fa3c4c45d09191dde0dd829922810fd62b4910e842b3f3480e90110bb2400480d82151fee08ac40587ce842b404480e90012036108c7e685d90782000c0e1807310163f8c08184e50eee100481187f10fea17e443e8865103a1e2428991d1098a1324177900b042a17341e3804b012e0fd2405c17100051f3e7f184e523011f3601f9127217a0c9a3d7d1bb0f191dee89e86048ef3070c18690e68eef0f0484f47738eb61fca3acc52f0a1113f62b3850289b315bc26ac45d093d120e26583ff906e0f6e442880a864f0efc2da918e86170f048fb410da25214e408684c28613136426a402f8bae00ba150c3bf07b5085e0dd81fe832306ec2ed91da820b01f40e1830d042d00c62ec914c805f214443c910080073c9480d800309be00c4808901d087608fc2fe8e372002094c0178fe309fa408c0c8881f1fee017c8d891530f6e1f640824191a00200bc0ae8fe2820b175c3ac882510a221e428a910b233d00be26f80312022407421d823f00ba00bc7fb81bb0bb646c48c381ff203e1ebc8e591a8805f017426f80312022407421d823f0386433c177802f1f9a04140458483006a402a082c2ef203a137c21d823f1c6e1dec3bc87d91066209442888790f9e1454885919f0dde408a017c05d005e1ddc8e84031a03a10ec1e085d900c21dcc200402f8062022a001c3ff07924074792901b087617f4800825323ea114c0c8805500063f8c03f8105005e017c02d8ff71f46070c2fd821304ff037c015402f820a01fc80e802f2046175c13f91851fed09fe02a83c9038617ec109802b01be473a017d01d047e47cc7fb802f2342022a017d01d047e1dec3bc87d9106621443da910b235a46d2001d01d087608fc02e82a11fee070c867808104fe0bbc811802f226e000a150d01d087608fc8c3901f01ee47247b7427f8bee407411f81c30102084c017877b0fb2214488591c4805f01541e4901d047e022c078802f1f46029424c802b0212471a0c8d01d0bfa406c792900104a60ffc21d823f1c7238d47e6817500fe47ec02f805b1fee3e8c0e190cf0bf6084c8f982a705420bbc1858309051a408c81083570bae442c424884d10fa219442e87cd0cca0c9c1928623204a0ec416e80f7203e3dbc390827f03220e0a8fdc07f0062407411f808b0ef61de43ec883310a21ed488590210be6126c7d191ad1fee47e60e18679042547d680d8f25203a17f412983ff079210ec11f8bc723f23f8c03f816d08223f342fd80311fee017c8fa51f98792139c81185f7082201ec8e751f789ca1002899c1bb226547d61e4901d047e022c3bd87790fb220cc42887b5221647d481085f3082147d680e808100f63fdc8d68fa2a3e7070c18690cea35b176c8d651978b6a175430143ffa0223c94030901d084e17641e0877307fd120e02a83c7038638e471a80f101ee3e8c7b78079014a465c015848308fe04248e151c79c7238d407b8f6f238e465a8f8d0bd22d547be2eb8602a3db1a148874773a03a109c2ec823f0fee1fc4419887d109e1dcc04591cb234a407a8e2c679204113ee27d91c490eb126429c4869879201fc27e84108ccf01a48c0429f8376178414f862303fe21a4333486390ea2194431519f8b1a467c19351138aaa444a42ac87f10a947ae22e8538894f012c12280988947128c29484a68f9308a417b87c922a521864398860a3d309d42dc847323a545fe17e84eb22fe46ba8f3d1812331479633288698f6e1f6443447d19122)) (q (ReplayFast.packedGroup 6 0x3e7e18a82f5175d21ce02085b70c06212c86887ad07b244b42338269231112462ed88728917122c29084909f3b179c03682991edd3e4e32b86929f2316d48f88588912343b422e851d093d20f615385f521c91e0e15388908b0f408c2c441458206050a033c1450826442c0338fa1088a110c7d28fa71f3e05cc7c88f9d047a20f2033d10b00ce051420980971f4a161c7d485df02e23e4c03584e506161fd48bd807302e63e447ce91d105de0be48dc85f91f55161e7d28097078201cc20985f523720bbc0b981711f223e4c03584e523a245ec3fa830b0b0e17643c18fa7088e3e7a185c06b06153f7635385ae9fb720d42bd4fd187360ef27e7c57b1f9b1eec41b4fcb85a20bb27e4c2650b5d3f1e293852f09493f1614d86649f37136c1fb47f98ade069a033d10b1f4a442c0b88f931f3605147e28fa10bce019c20984e508021fe43f88f9d04461f927e2c413088a110c7d28fa71f3e176c113901b1096434419381731f213dc6236912a9e4b11742434dd7874e0d5a6eac84523c5064603481909a5b14ec26e4873a042407241ec32721a220be4258606905b16d40a4458980764022253c56f074a069a1fec5c307e5051641784a7028a01140b883fd22163e4c7d28fa109ca01ac0b98f910a263e747cd82f50bce47448c8840087fb20bc2538145008a05c41fe807322163e4c7d38fa51f421764272806b080244bc42480990432181a26bd14d2346181a1fec82f094e05140b8817307fa3e4c7c88f9d1f4e3e6c7d285891f41131e272866687fb128c1fe8fdd1ffe3f248018ff30bce1394081883d01b219e463d43fd90e6018c26b8ff51ff63f1c7fc84e50bb2040c1fe87f522f64744177883d01b219e426344d780c60bd426b9101045640547e8886909ca1fd48bd91d089af0bd4805901520263f2c416901709ad21ce7f28fe11f8a3f9c7ed822b0bb621a4145912f1fbe212440e91a51fd120be03a886b108e051402290ee8f1b129422e85e5814e0322263cc5d028231ea253c02f098e05cc69684a68a2709143c644a7805e21cc8678171214a129c8128701105e10742898fcb1fea179480c482f9f9e40a441790129a5b0514022802f00ea211c7e6809893ef070c01548199e4a40141138ff2828b05140b8802f098e442c7ac8f9f1f263e9423790d51f42139469681731f22132469a85430c13137429784888aeb17d48fc451389ca139c80c44c7910a01d4423900f201a10ac813414582e2442c7ac8f71009600bc7d281450c123e9a179c5e70446199a0a2cf931baa375c86a8fa1078201ac27285d913ee10043f987f522f6206428a857502e63e447ce8103006e47440a2875b05e6144c04e819f098e44363d1851aa1ab3e4c03a831710d63eac7cd82fd09ce0c5467146098b860fcc8db90e921a9129e03984a68c0f18242c38606a21703d4017458984560bd42728588a21317243c45101a006409c1158ff890db136c43650ef84960262874c075108d3dc68748075003a012c7b885c3236e0fcc2a183c7094617a4343848d0c5e1aa42d75025a19e409420e82231ff143a67b888470096170c1f990d5236d439e2b881a6905f3fe4081882ea1ab150c251845d0d0e1232867cfff083a400a852cfe5083a3f8284fc461015938c67188e330a710c661a583189ee300bc7b880fb1eb13dc60778f70a04b3fd41118ffea04742f480d5021a27a406a807c4350852403a80fd01b0b6a00fc42590d10541405e40e90169ee711942524f719ee610d47b8501d80ca0a5c2ed81fca03716d430150118be61042805c869234e38e2804c46f2255400634d87069edf3dbc4344ff78a4e14bc2504fe388ca00aa7e6c24b10d621ca7d1c8690bce0a5c7b7487390e6404c20f90269edf1fe43f881fc9e4b08f41118ffa912317d41094885910a404c20a900c910b10a420e9008908b147442247818ac245b2006c781001921fe31191e490f721843324873886a107480a486b8bf61042423c5ed0821211629084a0821b429c086429f80ca0a7a41ec06b232520ee2ed91849067017c8a24831884e46323bbc5db0eed1f3e2ed87ce8f93017c3e4482f80da45fa416c22b230d20ae0e190e890530f1c8cd47e580da47820dcc1b922111c7e385871e833305e40cc419f82f2067a0ebc1b903ad07560dc81d4831305dc0c4418b82ee062a0c2c17703090f761df83dc833b05e40ce419b82f2066a0fcc1bb03f110061e0840083fb06ec0fe41fb837607ea393c70d0e4d1cb6386872c8e531c34394472b8e1a1caa193c42f064d1e8e3f287a28f331f943cc47bf907a1efa413c83d1075201e41e88068f7320cc3dc476390661d8a411c83310451fde41987f68f1720cc3c5480590d620123fdc86b0ff51df6435877c8f8721ec3e147bb910a1eea3b3c8850ecd010e44280429007221440147d391221f4a3e2c8910f89116e439845a859f21fc167475f90fe1d7a2cac8470b291ffe42285948a3720c428d47fd9056146a3eac82d0a351f4e413851a8f7f20bc28d47bb9052146a22dc7fd08b51ee63ff845a866f1f5419b47678fa60cda167c7bf059d096e3dd825a8ebf1ee412d40438ece010a006c75f00191d8e3b1800c9c7301b48d7431787920c5a71bc425237938d60e0916883a716ec0e9487d8e2245ca434c06d229d21960be91248e471c3c391403d846e) (ReplayFast.packedGroup 6 0x3e8c15581c300560f1c81183c71feb371492a8eaa9f4711044aa818102fa49343fa89f71e120a6c0748dec93ef49344aa853702fe14b40c084711dca127c14c83c913ee3962764c3c909511fd6926817f030237146e482991b52070c01583c72045110622087f51b89110613882751c81019619f8351050e14dc0bf83470a4a06049288ec924c20aa47fa8441038243e492b802b091e0f249318da91b3e36c46da80651f46106420d8dc1048e35aa931c27524ca4932220c347067e0d44143925124c20aa4764853702fe14940c0926304ea1104926802b078e123c932c95508e6394414b8ddea4c736a46cf8da7052e09cc92644419d9209d419f8351050e3b2493092511fea24742ce85370a5a149424684a112aa11048114ff5a4a214dc2928ff5091a498a92bc17f0302495a7fac2191b52086c1138da71fea3702931c17f030209d44aa902308e243e472c821b005d49860c0817d24bf19e4074525783de07042cd802a92af0e2c1db495582fe06044aa89570055408e811847108da36c2811cdb908e63a6a764c33f06a20a1c0bf81811d9200ac6e281c11c8209c40bd88a71dfe02cc4aa4eff8a6e149424644418a6e1494220848d07e51106221844104993b2619f8351050e49446e285370a4a0f1c2478eab1d92495c7204ec98b3607bc7648eff048e496a764c2191cca0f24764806d0bce0f1c75584190b6a408c2f3884f20323b8292cc5fd04a1494629b817f0a4a06040e1802b078e166c24792511b8a496472081ef24bb090492dc0f71b2149661e38eab24af09c44ab925588de3b82928c5250a6e0f1c24792512255494e11990f5037149462928537078e123c139895724a236c42368db8a4a30f1c928512b8b360f241e3912b04ea255c928c47308e23a6a895cdb11b6a369c2dc81ef043209041218d6b22563702927cdc91b8a16cc19f8351050e05fc1a381811b520aac14c924d04e6369c0e090f9005636c41e48db500da10643bb524d82fe06044a0893f00551fd61398da68bc7138c3fa85e2a49702dc0c4524984020942923c61d02ea014c12952458c86193c2d75243879a0f2428051c38e96470a920c56b0dde05a428147df8e960e042a690d30d4e48da3e3c7c70fbd48fe38a862f8c5e14e20b3c3e308a505860b08167005548f62aa870d02ee1eea175c2eb242148ee13182aea4730f1c1e58486a46f193432085aea46b1abc35f85aea467154c2aa8d24a463194c247522f88ba489c243522da43243342bd522ba43248a6866857c881318342048448a44f173443691b7244b03040ca52238a5e14a42815221833e487e870857aa43b223c84c83992392067c32f80d309511d662b387590951486e25b8567080645dc28091798d8e04e48bc521986d202c40c452178aaa155c5a8521584020ab2909c54d238548462e781f2a41f1874383520d84060922905c567081e12a2158c6e70ad21cca156c2b1068a0ab2904c56702a2140a903c679055d48163a086e710f9480e3738824a40301ec20851ff8ca6121a8fec201062947ee3a391f98cee479a8fbc12b09b947d610091f389a60aaa8f8c76f0a35479e1d58734912b225439451e18b9e07ba108c5f90421476e25f810ea3a30dd486951cf8a3e140a8e6c079041d472e40f84a2a3930e642ae872aa38f119405651c58d42130a875c0d321d542ee85d82e2a3870e0486951bd8e8219dc88351bb8cbe1caa8dac20b04ed46c632886450b5d46be1c68728a35b0d9c38e475186fe1d428d4c783062946960ec82eca34714a4246446988d2132a8d0c6c702720c528add15b0e5145ce1b391730e39467e3e3879e8ea314fc3a8519b8b9a0fca8ccc5f50421464e447872aa32312ec08748118f3220423a8c75122f9463e84e871ca31b0a1c14085cb03e14626319871aa30f12dc2805185881a16ba8c1c1f705fd460603c802aa2ff0234129517d8caa434a8bdc3990e52425c0cf5173a1760b928b4c3450505457e3df8896a29f20342655145873a0aba8a0c6d30e5144fe16687d08f2b1e5423b488986c602dc0c5c11503151e564028794902f205c44b4807900e222a0f6c5cf03d911e6444880508f144f609c91398d8e0c4a89bc201055144ce31d8f8e8803017c21285e7011644e420040398b7a00e2863c4c9007e431c15050e9888a43a2083c10705b520f603c883ca25700d4418478380f21e0a893c5db224d449602781eea19f174486751218d3e0b6a88bc0530b9e0bac0f84815902a13b2887c05107e1442e2db8038a203174402b83f6a1df05b418950d58b6e175487a8038a19f015c8db486d80aa21b285fc8050fa93f7e1218fde90eb125443a50a58bc244ca814c5bd07b1117e22f8630a04b0b4418950238fee4532810c5fb0425406620f8602a02f11bc2458b82a02b42fc1ec4039807209c4896500f807e0b840ea421780d20bd410b500d8b9e07c2804c04108320754878916aa00b0b441d18312a00714742814fff86ee42ba7fdc151021d3fd62e281ee9fd312dc8e14fe78a861e227f2c0410b7a3f9417087ef0eca07527f2c4c905410ca6170803d21fa0ca27f0c2d706253f7e2f785c51f5746e410981f1101607ba7d4c5d103e13e9e1a282868e4f457c39348218ba207ba3fac8210fe91dce081809b006e0f043b9830a83d701240f54fa58ace47527d0c56709fd))) (q (q (ReplayFast.packedGroup 6 0x88c2df8219045e38a40f7827d05e534d61118e128ee734d428987731c9934d673f8dfb1c2e05fc29685250a660604223844509ba39cc2808e77142b13242728a19142a023c01547739c2e01a40dd8e7f1bf614b4299809900de01d46ed85011cee13942f38d35103a39ec6d6841d0ee534d673f8dfb0a4a14cc26e8e730992105c69a4da79b4e36a600780450071369e6d48e830432369c1118e609b5308646d3823d044e39326d3c17f0302070c0398eff00560f246d2c4490131364632b80c680cb019477040f986a20cfc0bd818101920334027828281e705fc0c081c3010200aa032c0f300ca37141a8833f050614dc0bd8525030203340638051090d03ce0328dc50a6e05fc2928181009e03e407985370a5a128403780fd1b2103ce03a807b1b2203cc6f640f9a1f2121c8ab406580ca03e46c8406581de37b405780649b4315740cf406580de01926cfc5ff217a16224fbc36d0e35255684d83b68f5702048104575861e088c17a8b90801b003408d434d8dce13fa179c9f7007201c4039807500de15d41a687ab09ca05cc4aa80ed1bb637641798dce92ab36b46d482f31b411eae6da80ed1bc115d66d280ed1ba10d366de80ed1bd100e61a680391d0e01921a6c9f71bca070c77f817f03020d342ba8219048a09043d583c9012200aa3d5c9551d4e38f4762846f007609c42de912d082a1eac1ec49558a6e14b429285331b3e369c2c485870fde17643b289551c61369e74b8e2d0bb225542db90f49b3f107c2158e968aeb37942ba8038869b379401c834d0f06367a1a6c9f71bca070c77f8db1043209141208dc11b5a369c04880410b6a10ac0bf817b030200ac1e48db50bb2406442590d10f5a0a840ea803d098a0b7409b8da0807327dc6f281c31dfe05fc0bd834d1cca086412080391b72369c6e08dc91b6236b402085b70856465c42590d10f5a0a840ea803d098a0b746d08047026d36e64fb8de503863bfc1a68e650432090407d80399b723a6c7728edd005e00e42ea85b51c0539961a685370a4a27dc6f281c31dfe12241a8817f067e05ec0c08e651dda36e476e8d6b079200ac0248281005e08cc52d80b317053bb64fb8de5038614dc0bf852d03023e8c0248eec9f4727dc6f2834d03863bfc7d1804701f637046d8842b1fe93e8e29b817f0a5a0604776c02b1d170f2424f4e6584d23a2c7328fa29d17012492b4e6583863bfc7458e65085637041388e3c9ccb070c77f8e8b02fe06047328eed079200ac02380fb1feb369c6e08dc91b4208cc2ea901f099236f21a6c53713ee379429682450bde46e41a6849e9f4736e4138802e9d173a2c6d8434d868e0d348748f0982ba1bbc1894de586a20d1c0c0817d1bca3c2415580e89e1349846f24eed8a6e14b429285331b6a09c47184de59bca03ec7764eff82fe06041e3804b00553bb66f28d9f81ea367a757c67905553a2e1388e2c9bcb3a2c75e8db91d5603b46f24eab86a20d1c0c0817d01d2126c1554e8b9b7214dc296818102fa0fe40768de501d219e424f4e878d123bb2732c3f91ad5391e3468eec9c8b15748bd4e418d1a391a6cdc68d1b3527de4fb8fa29c0f08ec74142eb80a60baa701c7ad109618023fac4330fe935ae29b852d093d2556119910a90b736543448d9a90b318ac8a3459f878e0f24227448f80c208d404544418452022a200c59f0cb9075e2718400812b29dc0598c2480cb0254032848f1b220124720833f06a20a1c0eb8eab1b8a21642208ee10122405a42cc22f1d0d123e04a80f71b89075e6e2804b24b50256032833f06a20a1c29b852503ae27dc42c89550096123c42d80951ad609d42398b83057a19e45f5485b8a661494025804709ba14dc247804910b209d47228473184a30b442d8e070852380a42dc17b14f20cfc1a6885a9c8b012c6b5c0fb1d35255619f8351050e01944fb8f0910b1216e08a82ed17f9216629b85251ad6012c0248047091e11048118da11b6214942998dbd09ba132461647ed89361ea60788de483af1ea40eb823b1b5a03dc0eb43dd90b21fb41ec41d79f46019402587a912aa075c732822f1ce5075e1a880650092110429285370096123c02387a9005a0cfc14381d71b4e03ec01741d7845e075c2398dac83af16e4311817b14f218fc42c885b0fda1d941ee81d7022a37ea4aace45045e3a2a3d4c065005a27dc4aa8e6504e616ec89687a910ae3bfc6ca804b1d5d3bfe73285bb04e6188c31f8fa30096408a4aac33f06a20a1c29b8525079e123c4aa8eff1f4735ac784c0fb1b093bfe2928537079e123c02484411dfe369a722cd95009239124aac5b9005a09cc89687a910ae25546e48d951dff11cc0488b8292ab16e41e7862312a939967328057009635ca732cd7d009238b24fbc0fd01ee36e24bdc55724412556811863e8feb10ec75041fda3ca07f2032c33f06a20a1c29b817f068e14940c080651dfe07040e490f924ae00ac24783c90fea255413a912b1b9236c46da8da9249e0aac14c8dc1048e187c6b5841b12f125562928537091e0d440bd83471b8a3c2492e82ab1cca0a644bd80b711611fd619f8351050e3bfc0c0817f0a4a14dc87c848f12aa3fd419f8351050e149429b818102fe3bfc87c848f12aa070401581c900ca0d1c89582ab13ee1fd277fc065067e0d44143817f068e060477f844112aa) (ReplayFast.packedGroup 6 0xd5a889c3c707921122885c0d9033d3a2e1e58e8aa2132f4450a8a68a1f301441fb50ed858e0afc5ce50e787be121a86ac571075a1cda09ac13503291bce37985aea17b080404b8250a15b1d0486b509b84c2117a814c76f076d408e1628c02a043156c0cf501d858e2ea280cc7911429405e1be80c5050d403e1be80c5215d402633b86909feb19e42524ee18c3e3b827d1c1410ab606727cdc20504953e66057878883c307841294f979d4e1a427c8c2d102aa0c4a7b7c2c7057e0b145ef8c9b188a076412e90949dff16bc776820d06213bb637186ed0b5d3b9633586710b5d3b8604b8ec583b2094a760c5670949079e1bb81e71d7b09741414eab88061412753c66d0ce616ba750c70d222537162b0803688830e746e240658bce019202fc05f0881123e212848e9d3716f48044e97883e3e42743c5d92031161e2158586892310ac24840f3885e03ca6fbc5cd1bed377e22e8dde9d0712fc9044e7f896e47da73dc549246139de11591269ce708cc86a42cf837e0b3a12dc1bd04b51d7e0de875e88b70f0c22d47b987861ee2732c369249538b62ae8e2c9c270e4c7094e618ac2475272ec5611b9d39661b681889b2315b46c84e558a7a1e22728c041205139362a691c29bcb089c80e486b8ade3792198c5cb066111162e684449043015c4104081810221aa71ac0571c69391e1cc9099111e1574716819d0d8e04e42814e4187561a0c10290b8826704cc0ca4e3d833e0a6c8e44e2d87321ca2714d09d1099385e10082769c2715648a04e078dc61bb49224dfb8ac60e9c3994df787de152c9134ded8aba42644478de9833a0be43944de58752039c0d34de18aaa15ea6efd1090911376e6ec85af0e260b548504dd9840a19cc85c4dd182520bb434f82d30b5e19cc6ca4dbf8aa615ea6dec6770e820342253cdbf1b7a14e20b4c169094d373e29e858489e313c40ce4dc986720a0a04dc571075a1cdc0aa91a90eed00de25285210b09003604d80370019371685683bc9b83034c0cf4db98af636d688887289b630e8c89b4dad8ae20eb43994da982aa0e941874da78cea03426cdc34b067607641414d9585560abc05291809b231a04372872e9b030d1419c8d7d8cae0a1a6bbcf9909c63e5a184cd7707420c243a38d089aef0e846bb83091a12158c2c24d7787420c246848563075631ac1d68b4501b20e1428f85410a7a14fc5598d031a1602cc1b681890f1e42640cf81990ab604e468386e70a0535ce0c48d6b8f32223438d485b80f24582418c83109490c261d083ad068e0ce438885731ae615b46b5885b095e340c22e854b21da12340ca85c90612049c8db4d73875a0e848814d718cb61c8a6b5c5731ad535be33d85ae9ad70e841d68d09168a155c1c283ab18d6036469ac771033d2856059818890b70e845a28385075631ac06c8d090aae067c84c88350afa0e841d584af1a0619d48ea845d1063459403d849e905b0eac33b87308feb1b948df47ed875a15c406887330cde46fa091c2ed024645523bbc3ad21cd0cc6027827d03e50c1601a85b510610c0e1828331060514de01985b71061111602a8f9a854f17e48dc41498a8611747f440f3845620b2032c30b234e085a02dc17f0302016a016c2f50291000e00187771b0a00b407a8d6e805b000c3bb802d00f636046c480791aee11140328d85083a3e7442d402d80061ddc6c482f3088a05f48b2828d1b0a00b46bb8eab1b0210742df402d854e1ddc0018d951b120bcc22280650a6e14b46c2849f079203cc0168051009a013c6be8d711ae610a426485bd0542434442591970fd91fce3f98ec11d7a10a474b47f38fe63a8420e8e9a8fe7105c20a8ed88eef0bcc6d487768fdf05c428147ed9b3636323bbc77700c916fe03685be8f5301042de912c8eef05ec0c080c70ee7195c06442a7830205f4153807901d11d9600f91508b7f179c7b740038006019407e8e46837316f4807400380ca0bcc0018413103a1fd400182f300ca104c40e8ea708623bc202dc1c1009e00aa001c00301fa3b72001c2f3010a01940bd818101fa016c0168035006616fc067827d0005016e07e805b0fda0bcc02d80fd03720f243b280f300a23a6a3b2c05b01fa06e43b9817f03021ddc87c802f1dca39642db87648eef3aac0788dde837303f402d81b90ee701ec3d441b981fa016c3f681b90b6a03f402d8eab01e23764772876580be1dda0dcc0fd00b60bcc3f683c901e6013c222806502f61d9442590d10f5a1fcc0668269037200ba3b2d1971dc9016e1798d6b00b600b401a803301fa1dcc032405b810a1114032817b0302016c07e80c9018e1fcc134827d0fde1d9400147f388ce14942df405b80ca003c3f98a1508ce016c868852501fa16fa3f9c04f001e0214222826900b61eb40dc80fd0005016e02d87f301fa00c475e405b830205f4030805f00b639546f082a701d128560bd80cc8ecb1d940dc47738b7e05ec0c080cf04fa00ba2dfc4851d3514962da83d8888b01942df8525088a08641798d8d088e08cc6b945bf8a4a08fc7034525843214941798447809e111a292c4451b3608c472044478b9609f40f7444582e205cc6d38da904321dcc2df8447088a1494039817b030200e46c891568a4b14b429985011a6a088c299852509ba05fc0c08df71cba395450a8e508b7f08646d487730a26)) (q (ReplayFast.packedGroup 6 0xaa42fa924b80e646e2877c1e70cda19cc9258ea6830b4bf46b381d906ee061416882ed25da349c1cd92f316e64b4c64c80d91c8a1b1c87752fd830a4bb4693839b06ee4bee3a483bca5f305cc1764185a5e62dcc9768d2719fa0e443ab8184a4971c4c92552f786ee063405c925105d94bd68cf8306830b2dcc0ec92ed1a4e0ddc1de8343068a0e841ce82ed2152359c64c8111015e06348858ae10f3a1e440c252f3a5da06b46934ddb83ce19146ed52f184a6092c977c07322c14bb61d880e0a5d7425c8e452e98dd236b2973c25d21c542861d490a083cf19440f350e38752438a972c0bf0501214e8798852a5c742a4970c34b05d904d62a38134a5bf19d488352dd874e4a32238c4710e354b6e062854b0f114b667fb8500a5af08443db820f00fa14121d6c3ad25ab1d049464a318d72202c3898a30a5a70e8c12e837703b2080414190b90d0e092a3bbc571075a1dda968c3610e394b3e587910b17e14b361bd874b2559438e33c90e2a5971b1c71640e18d6a03827ccc65f1f314b260b6886aa58b1b7488552b58caa366a518c2d110160e8c38a8efe8fdb0b1c5ee40e181c24ad43f6825d06ee038451a8a3125894b1e2f886fca58b0b1c5ee81d9250e0a0c10286ab23614b0e36392c18cbe1cb2959c61b08a11fb607092b281a3034433487ec8897101422552bf84ca49528e1d1c30a014af60d48b72a577429c3ae52b9904a46fc2fc82aa907b1b1c41247778eee20f486a52b78d8e21f2946c67525194ad61628c42a5670afc64c52b18e76435a957c56d23a94ab63298722a5570d7c50a50298cd219bc91a4f9981a64752468c6570a863e62432c16b02e9038646880e110ca0b441d191571b53080470b83110e0205c492448659b52219446881a9058a0d84609929b161d22668148898a553100c251440b82b6102c28252a1895a0f4423e4da981c2234485692a290cb234407092a1071a219416883a3058a455c1008e17062236a409c86c7161e1574953ce2d254b425c0ce513d9c5a44f40ce4865836e234407092a1058a304c1d492a50f1e223c709886518794a9607088d1058a29fc1b08a1518624a262b7867925114a8646892a125470b1462252a181c236f40db529f8c3a1a42944c0e723a9374617680b9017e28de0e39250938309741d58677105a46fc2fc90b8921f19dc068486581ce2192468ca3706ee038416388d102f604a448782d10746202c17687130e2a173c0e081d9126e16bc753820d2171243e094838d04ba0ddc1b0929f03b242a4944828305da02fc440888d0b8e19140e383430ede37441db89c11bda06a4487529f86c22ec40d48af925371c74875c38d253523461c6837706c2234416890eb03b2080470b82ed02de0922875c3a304ba29a486d88930f3a499457c8de9a39243ac6d048d1871a09741bb83611bd207648548283015e18cc32b86450ca2000c38d8881111622343b6876f1cb249c41db88d511a237b46ed83a914a937a61c6836114d22ec494290db076e224c3ce8e1317ae4a7457c855d1bd14a760ab886aa52f42748c451a3815e35ca86dd09d0f22396438d80af0c663ffa7b7c51d234528ee34290da946f03841bb929702f604a48568a3714760b1c7b78bdf0c8a19440ec8ddb06860bb294bc361252e2b8c7b786330cae1c6c6aa888b0eda285294bd0ad01c144ae09491e481c3465c89582d106ee038409482ed03b243b294ac71504c20d5a895d12b232d442e2ae910aa527197c349517f81b22dd2895d12b22fe0d8494b82bf19363194590855d25264a5494dc881111a4a666f69028a52b04a41b0928921d94a4e895836115264a540cf879d21da1e449498111030d4a561b08a9301da4a5472c5297835203861b082bf152643b4949811101c14a563cc888d0e394a4e0ec837725120bb44458d9b0eda195c937529180de0262944c37703b24a228f2c0c523c94a3e52a80d9152545fe33a917ea51b15b439a517fa2fe441e3a09106a2ff45fc8cb528b97e24864549414d829a4642415c0e3105545fe8bf874110f945fe8bf90eca5130bb48c48d9aa2ff18740ec928722fe4582943c61d03b2092a942ce290fb94a0e1ca819e84ff039413f528182fe0b4c850527f85da04440948abb24fb0db4070d277030d036e07080daa44b04c4912527b81b20e548105279857a31ca93bd0b7109949d61bb834305da07048d88690a4e7195c3475271955a2854677526f95262854643526d83ca4562935d165001e458a934ce290f39499e03e8212a4cb055443550e78a86439a85ec61f217947861bc8129032a0bb406091e0a4c70f7c2455261827205d2415c0dd00551dde082882b00f21dda41ec83d105601f40d3525d815e396292dc56d0e65495e1a5833d06a23f2206dc0db00553b261e58ec8a1b70eac86d43f58dce0fd292ac4630c614946169802aa49f270418f8936a49b05ec0db524b86ee428485882d50b5d48c660f82b918e5489e913878e9ad70dac6b59218a44f42640cf520985862ef28f2c54b03291bde3c892188de71bdc37951c38a5e127a8dfc2ab22f60aba8d4c05108a53f268588fc906ad469e1c58387167d465e15f9181858a2fc2895c38922550c0e09c81f5060545ee03c91b8a2af0b1c1628b88a2a331cc15e8bbca28302a48b290a8a26f186c3a08696a2570e1c632512785aa) (q (ReplayFast.packedGroup 6 0x4ca625f8538a5174a2c994533d81c2349a8c2c4a50946118c8c25125a6164494176513d8aba0e6484c888f22794c2e2e782ec83471b1c284410d8346043228cc80307b611dc28c84caa4631174252866b2615465e8cb9230a51706c494543378f420cda99dc24b04a601cc8725339911e38b299bc0970c3e094299ac6331fcd4cce3c48487266301448b3532f8572307a996c6e906254a2e9459329808e4ca415c804701c2307a994d19718e54c9e8b2800f22cd43562b8867508ba43543ec849ea64b150c243531f8d721aac772530f8ade4752945c6b5035a0dbc967928aa5f749dc90c52cf87424bea945d28b261e0ae496753138c3a1a62967c0471886311453f9269259d4a2e0238c99152649dc945530f872a0e5c5ba52ed87424bb2985c4a50ce216bc92285cd090d4c1635c85af0fea19bc39853038a62148c26e52ed8e924a32962c78f072e426488552a78caa3af2947c4bf0a0149fe85583b689e312d42ad84f0a4f345940079158a4eb100c280527180de01cc15451b58ade429a8a8c159236943b68769150a2d345a41de526f86ee0794972524d873a43be3a983bca1b71cfc1de42a58ada1cd4399867b0de506163638139254d01f63a986550d21011e35a804700fa0e749768343030a0ddc877804700fa436c15183a3103e0a9425142a7903e05d42828073054d47061b68a14a1b701f49768185008e0e141ce83ab07522d340db912b1a260ddc1a1812905da34a486d8da10f42225c8e082ad0d7644043ce909d249a1c1438c86330d25495611d823f044a40ba926c6bb1a362ef44f0924d24de4954684526f8d5604a430d844f0e0e17dc93a525581120f4479b8f2d84463cb2926c343261601bc04c91cd8c361a5a8e0c65f2391436e0698faf8cf20ab203ec04706860ddc86d81d905da4bb4023807d07420d140c2837702523ebc55d879906da223438d86330505436e976804700fa0e845de92ed008e01f41d0927880fb4bb403e8047068606141bb90db21df076493f50dba5da01f48a84faf822204a455d8ddb86da061a1dcc4050945083e305870680fb011c1cd83b9068a0d0c1bb807d03b242a414182ed0cae470400c90e502e617bc129407d808e0e6c1dc87b7030a0ddc8cc8211239a083c03e839b073e3ebc1c283451bb53ebe63282bd1761376e0d88ddb057a2be45ef92c51f5d376e64d8b2121de15743c79099033a050499343b9808e0d0c1bb90db008e0e7c1cd8385068a06141bb83b918ca2cfc67f910b0f3a1e440d88aad06da39646ed9270a2ff195c34a5109a36249542d750ef95260db472c8ddb24dd3ebe534836d1cb244246edc0af1af90ee6023839f07720e140c290ef1bb63ebc926917f1935493602383b9073e0e140c2924d20620af45908ded03624c84947524d808e0e7c1c2818503ee2c8492681b1152549362ae930f1c520bf49944faf9f5a088c7d74ddb9bb60af464d4ddb81a6011c1cf8385030a0af40d88ddaa1df2e7457c8bdf22161e7471481b114d1436e0ec92f90491376e5908a9324d23682023d31325da4c7c4ee89e1008e436c3888ddb04164c0a6edc04704ba4c7c976931321b627744f08ddb2659436e98992ed263e27744f08047260a4c7c976924d13ba278402390ef2626011c976931f13ba278466c8ddb103e34a4926825d030a46fc2fc8b4d0732157412e82af01a6067c3d088970f3a42744ee89e121b6384c55d8d2104ba14140a887190c663ffc05f8d94a49b011c12e931f25da4c9499782aea2570ddc89550efa49a43ba952c3990aba4a948e4532f93ba27840be90ee9bb709741bb81d9050618cc0018ddaa65b1a1441285f9237d4c960738046a627011c33c90b8a5d70e6497550db86da436a988c2d1061d468e1e8905aa28302bc9894d7386da35ca3b9c773050135de4408123911e384a023d2ed06ee4c7c4f089dd008e45440ec8d7705a2081c10482ed024645040db41238262048a8a0c37705a205f494a81d925da27744f091a302aa094c99283129aef4bb498f804722a207644ee89e106ee45040db8183025235dc176825305aa366c2f791b0a2834bb498f804722a207648d19310808f4bb498f89dd13c245040ec8249008e468c0db808d024707641bb8122a3470764976818506ee05cc0d482ed23462aea8a0d2ed263e45427cac82b0ff135de3db81d903860ddc9778073008e43948a085a11aee048e97b90a90696048a6bbd28f14aa2ab40b8850515ba05046bb8f94a623094c2f7931121c94cae34584a2a6531e740ce53278eb2324a988c07926214c9634d93238b8216ba8d1c36d0696366c854863323454c861b688810e394c7e1bb92fea63b100c98dc567093d4b8e3c88e58808f07641bb8047008a4b8a8e1c56723854c6632f84a2a62f01bc04c801101d14c5626185389adf15b46c88d6f0e693ff62ad83991c2605049524fe38f8a1e3a0a9c56f1056069c25281531fc53cd68188f35046a3ff2989c76d1cb14c4603e87f8a61f1ca4986ce2911254c2e1bb81e502620bb2984c2d10dd20c4297bc0bf25ed4c1e363872ca60b082c10693030e261c540f385aea607202c940818100060bcc0158633018603e2979c077015106160c292ed1a4e0ddc9799301873a4bfe3ab83bca5d7097415490b901a6197c9758da0a5fb034c90352f397ba0af464c52d3855e) (ReplayFast.packedGroup 6 0xd5a5c9c8270af92dfe58282b9162d2de65bc8b93057a2dfa96dc65725b5501e290849ea80b02aca01c07700de05d2574d403057e0b1c5745403962e0af45775401858e2bea9ffcaef162e0ad458253fd895e2c229fdc2bf27d54fe62578c32a7ef0b1415f8afea7eb155c1c58d34a7e72bbc1618b04a7e312bc57953ef872a25ea9f6c5e10ccd2dfe15c8b7ea7d712c42578c78a30712bc5e14b9397260b0c5f3438f871e460a9f4c4af1a210aee15d8ae9056e2b9a15dc2bb05822bfa910c557071648829f3c52f09512de616282bf058e2de29f2c55309d94f8e5f3836b18e94f864bb82b9129d4e1e9b093578dba3e8a88ac6a926ad191e6c8856d270e191c88a53878cb24e1c19c8732a74f0db43c8909d1cb21c6c05793a6a7bf12dc72353dd859a4ee29edc15904160c5292dc12b032939fe1d0925a8eeb151c73f408b81161dd489647658e6e1d942d744d38402134c6d853d98b9607ca9add35b17622ea418d8bbca5cb076c97253d78a8e137216dc1f10036166416d53d58042006c07447658eca009407453d3893611229e8c5cd0d891a8e35182da86030b341c8830083170d940c553cf8b8e1b129bec14f26f945760a0915ca79b0df48f241338a8e0df405f8132a6870e4c9a1510b872e442a9b7c3a326dd43be1ba839b21dd0b9616682e48217042c89053cb89ce06729e4c3610e354f0e37093c2a78f1b8425e84fea78b1b8437591b0a7871bac92248838bee220a9e0c2011f5d4efe298810ea77b0e441cc8cfea77719e434853b984ae0d8c3b350178cae405a9dbc3670e354ed605f81949c2f09143834185874608041cc855d1c2e06141884d71a2521b123e3c37f1ae10bfe166838726be1f1c17f53b38cbe4e7a9d8c37f06ad4ebe0ee824aa75b187412842e586ca0b949b047378046007407446f3874e15b4379867b0e6d4eae373919ca7530dc41de53a78c660a1289fc38f227d1bce2b685af0de61a0439b46f98df24672352c6a5097e0b6a9d2c31b26bd4e8e32a9354a6db0e741b8936ca74308041d192ea85c70b3417142158a3a08529cfc201074642e244cc38d113107fe0ff8706a73b4c343954f19a73a03ec07e8f189ea33efc0788f50a73b3e2407b8f50a737008400980c89bd342644478de8a68715649a1414b90621e220a3c0ed2411001e0a58007028d4e669b090b723594e5e0aa87f8a72b076c9c9c09104a54e460e081c304954e3e377870685cb0454172538d83b6030c142538b808a03229c4c387071a33fa9c3c6b10fe9095612a878ea423092c90882509fbb156c6b1430390d60c0c7d746598e46191c32c8fdca70b17b42d753838a92194c3c453338a92194c22e93329b4f1cec6d352fda4124bf419e90c2a3e70e8c10093830f42225c71691c90d8e197c8f9538387321574904819d01a604e49c0cdb10696385a974c74125d14dfe18d8cfea66b02bc99a537d85ae385a9bdc26b0fa148460249210a6f3080426991fd034236c28aec3930da6457470942558fa20954871409b8dd2026a9bbc20b05514dd61419373809e4dc62e281f0a6df4264447913d069637a29b6c25d216a224c3ce8de8a6d718cc34c4da187321e3c84c8da0a6d31bbc0ae87e90f5614129b3c6c70e0d4d960ae85672339368697e8da0a6c717bc8bd536186ca04540c35173822a45ca9afc387076d42d61b68791213a42d26f4c3991bd13e8e1c88fa2a16b396485a871aa6bb391c3c7519f8f22061a7d4c0571f510c060a0855b0602467c0ce535ba6b632841908cd8a6b70c7418f8caea6b302cc6b950c3873a0ef2172d0c305c94d5e35b85aea6ab0a1c141804f20194d4e011801501914d4640c9351046608c479d5351845e20629a6c04f009a0bb29a0c2d12249011e35a8046a24b0634892533d8032003c0655305804a005c0634ded872637b43c752d98aba0e640ce528b873237b2904c3991b41429e2b390a6a3cf19e48ea45718ae2039c22e86850949098e13180bb213d472e20190d98ace4b627d7c0e71f5d36a69048c1e93c3197c06982ac93bb01cc7d742a7a3960ab2070c3df21b1011e9a682a72516011c0708c1f05862ef41d182d11b510a9e9a6933d054e27749a6934101c206a4982928b19b22d341c88047183e19dc3a089e10aa2479a982d34d01c233649a081a9169a0e440238c1f054e27749458d290aba278616a834b0596071c0bc836b13c21c2c35c8ea7055e034c0cf879d213a1d9c136871a854f4d3499e9341269a2774153837902f61c44858928b0db21d0435580e113c24c12153d34d268206a4153489991321caa153d28b008e038466c8b4d1a520e4415349dda69a4d049458343070a0ea41d580e1169a038469380471a524a2c153cc1f06d60de409482ed261627744f086ab1d4e0a9c930d18f0f390a9e2ae8cd91b4206740698139028249841568d2104820a9a8f0c54b23c14d3e0e281c3055548ee13f923aa69b06c49a0534b88c63fa29a4c2ed261607ba9a3c37902f6449c15582050b5d4d1610282aca6871b4c3964eff85a21ae43558efe8db31c5436c415f82ca057c0155341a68206dc0708abb008e038460f8d2724321e64446928b0e3e4a24689523b855a48ec105802a85f70e4c2ae8e2d05f606729a0c36f26024a2a893c713224d4cfe15782a90bea46e2912c54b06f2489240bc81709d9))))) (q (q (q (ReplayFast.packedGroup 6 0x48bc2a5848d02ce093435592308e43006400780c688cb43842be440190ca1c1411080290ae6509c88484a3079208541bc812902ea065403f87210d561ae4200845d244a02ec7608a37010209448f04401894610042328410a72f17ec2d7446589460f242b38ec1230a119400a80ca90cb1c141108573221200a410a845306f204a40ca88650d254d1e647850b19294b8668e850b1a4549b66048ffd183948be35c83f6a2131d5c0db50f98aae1e3c3c89099106e3b260cf80f50af91b0e26e86c3125301441f94865890a43e21dcc77909fd0886014892904420ddc34482e90ade48bc110892906ee1a2417483c9263d088635d8929005215bc3828ec507721d5c8ea925525ce15bc8ea84a30d2621947958221282a14445cc82bf177108868c192e104fa0882130c5af04c244221dcc56f23aa3b241dc861b094a114c23186bb24d946e67e48f4323723d4a97bc597082124a601489290d1215bc252846323aa1d2c35c865ca5c33e147dd80eb1e9949b635586b90b5e00541fb4b939726225a8f2cdb50af924a6494861d27fe09448f2856f00521a4c3028865245f12841e5931ea3cb167c98f8692a347464c41a51998572308a892c555235d429e15f8f3b858a2fd2797c2c5171536e61d2939692531d5c382860516f1238623284a08ff3167c98f4165a332084c1d281650ff1059e1bc819302ce4492432c7b702d20202335c0210026032a014c7570051078610d82311e5d00a6014868b03c23b143c18f2b0d120ddc174849b0cbe1d04228931f0b5324ac258892904f224f2174c1c1245d09ee1bb828324da0a1a0f0c0290cd619c433c868b0eae09ec5bc81e10d561d9213dc7570b5109e61c68ea080531aec01441a58a5614d424f41a1904212220cdc5671d1504d625784b1158104c61bc813481d303240f28db880b310cc82d4057858e2382014c05705d20ddc3ab8573026206dc09491e50d720fbc0bd802900b20bb4a01817506860d2c1a782d105a60a040b58193214e09e2014c7570ae604c40db812902f60ba40cd8025003e00a474580e90a56159c405886483370ba40ec81c106ee1d5c2b98131036e04a48f280570d720fbc06987050d26191422381950b9250940d081390d563cac8d89183081a066c57b8af315e22bd428791a2834304a40ba413185d204c43828f92826306840d2856f05d20ddc74587050d2606a40988f3b038a4d4c14041318ade3a2c07180dd02fa07040f2827b10564b8451b93be80b304c405f8058844308848c18f4d20b641fc2199414a4d71dc4904524986be06227e4cfc920ca106c83c522f838a0a0a8dcc4191e913f26213843320a51d861bc854b245d193e9f982c725ed16a6073902728264ffc116941d27c10ba63a5875705d2509c346864f0c8618cc2d48573036e04a41bc854b032a029422e8175280645947e493ff04a249243b0942505464d1c24f80290ace05aa7e4c12906f2152c0ca922523c24d041a1834b146e16848df45a988ba15bc0d48e8b093e15cc2d44d6b84a22de22d4cf3b038209346b542e980ae509c3a585a90c66000c200868d0eae15cc0db8379025249ac7e4825104a61ae415182e90db219727e4c0e502520de42d4863300061004069817502721aac35c865d0e2a169ca0391b905460b447e454079e56460c0cd92f727e549ae93581950b9201ec208817502ba501c5bc45a98b524b8481354278e0a1a4aa12c3c90bf61aac2d754238b920652a03c2510d2610048724ffb897e3fea9a8d35114ea0afc5375351858a0ae454453158bf64912970c56f1d1608b28c1c4b1230549562e683eea2b7170c8db43078726456c1834ff9957e02cc68b4f3b845a409a799d0cb0e39015e02b861f08a2015c30f825327fe1a4c20283c908a64404355924480af015c9594f31923a0b144934db98506013497045c98a3a501a24cc5551b7112060098f3080af126424a857309021d5c3a5861b08a61a4c2e486330006015c1fb8f9303de35ae1e481b701ce409c3d5822d26a2228449c8d6b12393cae92a8f33044e08f47954f33a4aa3ccc1118f3a8b4b1524243416785a63fe202bc4030026186c3a5845302ce17242a7805706820ddc2d2853880af1d2c30d801302ce015402b854f05da3fe61a782d526291206201812906f201ec30d86931ff2114c2e4848107ee12140ca4ff9835204a41bc801308a605d4798c0571f9605aa793cff91e62086c7934ff9846208947fc54218a96121aa0fc10509fd09360e081c30499507615f82c512814ffe0e093fea83702cc521419b8aae1dc40cd45a98b3a16a432e4ffb85a63fea200c59708015066008800f01d1505e2578d02a82b505416382bd18d550565ca82bf17694ffe0e18248a4a341bc83f84271e9947668ec849e84f70ddc13d81e524a143e62e490f88b4b19742d284c285770aec9ff541381ce2de21aec35f06ba0d84540541180ea503e0248098a1c343840ce521f8aae487c0ce540d816a02c4527503f80924a426ebc71105a2375a813c1a102e908b6096940c8443409c116822104723cc2116cf27045a3fe2813d0271ea6087c81f540d823e20aa9fbc09708992dfe9fb8b7ea81313d443a531182ae140203cc07700f24c4297bc2c515cd09e605c837902f642c4a04827925ed502e15c8c709a6312c4698540986f205ec8589251a4a2) (ReplayFast.packedGroup 6 0x17c121806b043201846c785d909ae362c3038849225e00c46bf93e70bf2366427183fa806301ac0308d8700be090c03580611b1e16d426b85d904323a1c2c3884b109235b4868912f1e5200c42e58d928063176438a870f00623ca40008d930a4a09f421344d780be090c03580611b1e108c6c5406180be090c03085be884f119c32e4061884e1764030821909ad183e38987110bf20c3437e46019b0e10d46c545bf81fa3b7a02fc06b04a2183c0e085c50e1216fc30087150e264f9c2d786131d3200d402f8727885a3afa02fc21900be1c0c76a405f9cae3b3c8d987b52316017a309c52b06921c441a785310c2600d420d870106221c9c3108a05136e1b4c27f89f88e4f39ac2f388331e260a643458f0e8c27184c75987031d71184e729821923661ed43fb8e371d4916fe2df860100d607046c785c50c264f9c6bf87090e4e36643818d9c8e4f360c6bc821905ee402c6c184151b0d1c2638a871307924e12300c6011cea4f9c2df860f1d091806035825100d635ec3008e790836393c10c87091f3a3a32384c68b1d25180638a871303820f242df8e850b8a4e122dfc06b24b1136e897803085fb16cc30042f185ee0bf470c41fb8da63a3c73582f51c4907e60fc8d8b1d86106c75241f983f235fc2128e9883f3105c2188d8280d701ac0fc81fb05e217dc9f384c7898e3a942158eda85e30bc476184351d7d0ed674084231cf107ee0b881f900d6090410c81fb21ee104c14782f11d86433c73c8e571c3a3b3c273866709b638020fdc24102e207e40358413048e012410c852b0a6201d428190110822174c2cb81fb0a0e0ed41f941fb83f6131e21784351d3907ee72f8e811df23bdc75282f7053216d48ca81fa876b3e4c35d81f285e3108c20f8eda851f0a3c20c84231d490a3e761842f1d3107e60b882470482398c7428e21043207e476385e702e63bcc2638e0a83f3091c1208e6300d608640b881f91cc63a147108413051e126c78185e102e63bcc705866709be139c18b8f04851f398c7428e2105ea0d3c1a4830f06a60aa40b383c90e2a1c4c29181c10be64f9c2d78edf1d52172c7928f0108da317a0fcc29905e101ae123824100d6086414787e31d0a398c0fc81711c4107e603487e505ea429476381f905e34d04781406b851e44bc3f1824104320d241a78171061e01ac2ed8de505e201a410b90a51bba3a34740830b093639e2178c7130a561c442988e191ba60bc471283b51c3a140403686fd214a17c471143b58e2a14d41aa852b0a4607041e493e085e3387c17b91d703f6387414c849b1c4501ae1208171051e44bc70a82f121ee395c035914c85e305c41208e151c9e0d3c1a4830f0a5614c417885f71cd6397c28184e705f2025c67142f187921c5438981c1277d0a5672d806d1d7d0a3e4248241048e08643038e851cc647a476391ab048e090410c88490c0e398c8f48ec70b7e091c78291e91d8e09047318d691d0a086438a871306820d240e08299052a0a3c78185f120160bc497f93e708924efc3848711139a28141da8726a7cf1c5438981c1078e17442d751e9848e1c5429a83550a56148c0e083c923d23c149f0c5cf110547a6123824107923a1438a871306920d3c0e086c7062247a49dfc5cf0b5d4d0614b849b1bd547a673182f706a60d242f982ab1e060a6404b8c5ca1ef17642ed8e569e6b1a2475c4f29882a11b42dc914d00020f62118c45d21ed022e13982310115019610e8064932f0bd44cb405580aa012c0ba42299e6a08a410e8f28a0b347a482c47e780da0a6485287e7059147a68f4906b082a421a8f4c3f9083a4d0282cd05920fa10a49a0514b9246249c18d892087bb179c8a5403b88e600ec1ee91e8a08b412420b9044a683418c20b9076a67b09cc3d4531f8a1636fa5c9c555172646ba98ac5570afa444471652bf8a4e16128f2c55523c94a0e04086ef103d49fe827902b046a3d528b4c37122d1491e1a283bca45f155490ec36123ef3ccc2be51e18e9e4742323c7390c8d477e1ba8753255947663088448a3470e5c24c45378a8e47da11cc2390a6d123e019848e8923089c248414d8242053233fc67f257d0d461a880030c660cfc1434d95a69e3652816c55d24393e7e09c8f9e9ff702449234f378726316a2d4c35f0b513cb62aa91a30af53c5e2b391d89e2b0e341c4838718d137461e481c3262935ae7a1842b1ea535661b5871c946f05748ef4865966e384c5a847f98ff234fc2858d388ff3143c2888d588ec319ac4fc850b13e919ae2878511143116a693f8188823f047c7fd423b847640b41128f36847708ec796459f8aaa155c2a98b70892f14ac25043f78b9a0fda240c0d927dd101e85b871e88030364941422181e203b407a8f16842b0ebc1ab41678a5614d4252407f8ace1402014c7570e0a059c11080290e8215cc0db81291d8a05d403f865f0d1219e433882150802007c2d482131e5510061bb82e9263d08561bb868905d21fe203fc3770946085434983c900fe065413e8dd0849b03f407d8f1482d7149c9f341678d76088401485730e0a100434486790ce21d5c0db812902ea059c3b0816b02b605748728d6a82d704a41bc8671080e21140ca866b267a05ac1689341269a09340658025263d101e03f841082cf04a40ba837902f611442cf84530806101c24b84930902)) (q (ReplayFast.packedGroup 6 0xd24291834f038203f46c18d7b00c2090c44185f31b1e35e41888d9905ee017a0d0c3f90e2a00ec1e387130ba221a401d93e7034203f41fc83d91b1d06860f181a101fa35e46cb82271f39068607e803b27ce17c40f18d791b3201b441d8d7a807f4f9c03083d8807700ec07e81ba807700fc01d8061034a1a2c76a403b807e0c9c6c181bb007e3a6476384971d9611b402481a103c600c41a78531038200ec6db81ef1cae089c248892d1bc601bc1ee41ef834a00c40f7403b8b6a00ec076844d1d9a1e0c6f14497807e3a642da81bb03c600c42238db70b12434442580ed1bc611343c18ecd0baa17fa226ce5721ee15d2193c1bb0062070422684d7064e364c6bf84470b96161c6b682430baa15d46bc4327879206ec0d08031069e14c40e0804900ea0c9c25385871e1613246e383dd1bde124424b8e6689930c9c25385871e1616d40dd858921a2212c0f185ff0bb613247334587879206ec01887150e26070422385cb048616bc2e985f31b9639a42bac2270b0d129e1e487150e2607047568eb10b9617cc2d74327837600c41938ead088e03ec6d943278baa06ec0f180310b6a17fc42590d10b12129c19391170e4d129e01885350a56148c29884a689af11340dd80311e02111c07d8dc2899300c424bc6790f55113631983c90e2a1c4c0e086930be64efa1eec0a522b200ac08e8171021d08fe319929283f305cc70041bb807e3afc0308edf07923a7401887150e2607042e79117048616bc70285d31cb639f4115828b1db500fe0dd81f91dbe00fc11e8e7c83f30fe40d281bb0d163bba0ddc03f00621dec0dd868b01ea37c43c18e6f04463a4a0ddc1bb006207e4236846f047e3c042238dc2847f1dec0dd81f908de08fa0fcc77b007e0fe401881f901ea37ac3c18e63044a363c224903e83f31dec0fc823f87f214d429584a1007e0fe4018878307ba013c24b823f089a35e224bc227007d11360378da487bb089c6d541f987ba06ec0d081e3015e0d4c1a0828707f207e47808275089230921eec1bb0ef6078c3448f0703f317642da8d9e83df14d429583dc83771dec0dd80310f06394c01f82231ce906ee1fc8535092d00fe01f81bb1d5a3cd43bd41bb807e06840f180310e2a1c4c3878711038218cc0f78ea90bb216cc3018849089a24ac34985cf03f2451c75981bb1ca511360f787b287bb1e0c25041bba25e1f8c1e081bb1c720f7436686d310822f8431a8bd483df00fc0f743d98bd206920f7c3f91d721a2c0d2403f8342078c01887150e260704309803f0b8a184401f85c50aea04440f193030e261c3c362870105ba3b6c77484c909ad00fe2e786130b7215d401f81e303de1764301901f109613248688f711db507be30985b90aea00fc0d083f903c600c438981c11dbe11b45e1892d07b211343f5804910ae07bc13491d31dca3c0a309c57503c6184c77187f71dbe176480f84c91db5184e2ba811107f2078c01887150e26070498185cf10e221ec2648bc5125e184a43dc7150e263bcc305861b125616ba438c0310a6a14ac29185310bb20a2c74b84a79dea111c2534869a28e06922bac031222e15d2308c46d178624b430848338c3611223fbc68d1ddd1ece1fc84488ef70fe40d246118c2216ba393ce0d088e368a2bace091bfa078c01881c10b9e0fe438a87130a5614c42ba84ff1c1e138c4988bc70c2747642d745758c2613942ba8df30bce1de46fc461387f21c54389852b0a62184c28087791bf21c041ee8e0b0fee213c73b461392622f1c2d785eb089115d6389871109be13946f987791bf201b48a6900b0fee0bbc42786fd1cee17ac70545258c36444a26bc4e3218a178a254c1731c15109e879866483f344bc38a8713125616bc2fc88691ca5078e209842703f21dec0f184a90842106c74e44a99b0e10546bf41e3884e104c0fc877b03c6360c3938e9883f3104c0fc90cf034300c40d084470a6a148c24341a1806214d429184a9034107e621381e300621aec7d481f889530d4c1a08d7c884f078c0188049084e4dc47d484a9051e3b1a254c031084e3ea4024937103c612a41478ea88953106426b4427884e01bc295801f03c61c5429a8713038214942548ec70b8a184c2d744a9884e01c40f18e1d00e6395c0378de3006214d42958349069e15d40d3822b05ea0c3c57680d9172219e42544525884e0b741a4806f00e201cc0188353069e14942118575061e397c1158e1f0fca0bd43d990fb05520c8c15f8b908aeb078c1da4525884e01bc295807100e6078c01885350a4a15d4309c5e9095115d61a48353055237ac73182971c42398c1a4834f0aea3a12292c427003e1c5438981c127ce16bc2e28ea909af105c7794427882600c4a0743cf879e109c76184151db5109e21484171d7d0f3e74c8e9d083a3a920f1c41303c60f3c018941083c7078c03085be83c710e40f143fb90f621c20f1c1e308263a740188fa90d76433a1e7c0610c02363a02fcd971af20d4c1a482ab044e017a0f1c1e3079e131a0f1c06100d73b7c2148ef280c307042e2870880bf0a645c840318062017c0358ebe80bf0fec035806100be070412185cb03ba078c29a852301ee03c42438dbb22c6379a1fdc06b0062017c0e085d104fb3afc121c7150e260f249cb406b81fa0186018805f00d61c5438981c11b060f242fd93be8063) (q (ReplayFast.packedGroup 6 0x99a226c03b13f211bc163893085430b740f182a0879f27e43b08dbe84cf113413385250646078c01d89fd0aaa1aec3b083ce84cf0b440f7803b0b4e16842cd801f002e009429288c5140a05ec1bc81290e22144c6eb82ed1f56076410082668a270e9c984444d80761132191c03b079228dc191844d936e11bc163892486470f2451b83230899141e9af84a18fba11ce84e92d0889b0d840f1803b13fa11bc927935f0fba42748d682a086470d840f7832325a10d36257857c86470f2451b834d00762204446876f089a11cc18f8323140a11bc49e4323911e15541914473911e42641e48a37069a22ec4e48555235e06a436388f70a0a04e4847444da6be0edc1c689c8864746bc3638472848f00ec29289cc844f0f2c1e391fe842f07bc46e41fd8a7e158c39e858483c70f241e585610942089c00f8025035e497a0dcc1ef11890646166917280db157c280403b837201b4123841d007606441e3868b20c2177c0368247083a00ec0c883c70792104c0f1904503fa007c00b80990a2608640b88173206a3fb47ea82170ccd091e1e3803b0792104c0f181b900da064482181fd003e005c34590570132144c10c817102e640cc7f58fd3042e4fb201dc06d03c6104c00f8017082e10a401d8098842f01b428784df078e0f3428386b309ba28d42a381ef089906e61e483c720b106461e483c70322415421a90508323108c20e905c80db078c1e483c70b8a08640c88589048a06e481b90590b121a2c346858700da419a0dcc191082a06e484083c70b120f242dd41b98322078c2e283c70b12091420a903d0372091c2d98219267a1e943f187e502e23fc20dcd047082a4132036c6230bbe01b20c8c3c9078e414c0f185c5032240ec12285bc83230f2482581910b8a078c1e4901303ea0f1c8298219049606e4162907d0f521a2c0b887a520f63fbc3f185e1042d06e60b881731fde3f6417a81b905c243f4191419187920f1c82985c503c6091c83c85db0b6a412c10c81711fde46540c845c583c6104c00f8017013116f683c842b20dd16ee34690588b670f241e38885005d16262c4905b083241fa2c4c41f082a41922c3d083082a41a22c0cfc9084a10ec218905488cb105c2118f4483c7078c23245078cd6289c2868a1c88e70f241e68fa0869b15b41a6446587920f1c2328f431e9210547a6446587920f1c28383c9078e416c20d906e889b0f1c1e6850f0a1a235469688ca884f0e6c1de90ef06de23648d688b6879f15ec14cd0cb25a10a562ab839108c9089e2b08e8a83df07bc0e981fd87920f2c1e383cd20b2160c2c083cf0fe614e2036c06d053207f20e9c3c70792089c14a81d303de00ec21484350c3a415201dc1e307920f1c82c9051085e41c41238245209200bc81c80410b7a113483a82990bc21a3483986230076109c3d2444d87920f1c828842f20e21a2c82c41d383de078c1e483c720b2086420e8417084641741238245005e40d403681d30d1641820e9c183078e074c346905e83a742943d887ad10aa005c1e380250b7609cc31181d30c7e3e0423380c883c7078c1e483c70b0d0a560f78589096211cc2c4844d052a4e64150458988e607bc1e4906f083241fc1e3870520b111ce1e3905b07920f1c829822703de107c210821907920f1c82c8f4320ca091481b806d0bce1a2c346906920ce0a6443f90a4844f07bc209801f002e02640f783c9078e089c23985878aea3cfc20e8f408aeb10a420b8f4688e73d341e48473082a3d22239c3c71e85089e0f783c9078e11cc113883703c615fc283c42d0842414a0f1c43103c5089e0f783c70f2242741138e5913ee02bc319848b011224b2239c1ef011224da113c1ef078e089c23981e320b5101e2038e6489af125c8e044c9837a06fc3b344a786de4c021a6c3c9079a0d32239c791213a396423989f6892f02cc3ca446f87920f1c31093f683df14940f74295943a0a5450643d9871a0eda150c047134d089e1b68791213a11c472c41ef87920f644fe82a1095e11bc4f98893106e0a5411389f50b924c7c32f86750cf227e4502897903de0e5c39542a187b227f41e484910afe15f415085510aae154c4fa890113f2055c8c344919c5220da237c36d078e1e4484e8e5913ee02bc2388633091627ca226c46f08da35ca1ecc3d913e614f411343dd822249f21ecc36d24ee2852193c675093d0a862628e290ec220dc2be85510aae490c0ab8900844f0f2c1e3822724710a561e583c70a864c94113c4890c6602bc6b941ef8aa2155c2aa92431202435450241e387920f1c21b842520a1022e02291a880c316ec045405fa7fe249a01fc041054100ee139822f225900c60e087130e2a00c40f1803b078e20842e88fa927ce0b7402f8edb1cfa01842629101007e3b7c0f791471f2507be1e387150a6a0d5429585231cb607bc28388831b0e1f2477441ef9cb608f475f829523ae1f3c77485f11dcd018602f8edb00764f9c0f181ef1dbe01842f585ef044d07be02f8edb00764f9c0f181ef1dce17cc2fa85f1044f3afc14a85e31dd107be01885fd00763ea4410865f0d763e4c880403f807e00ea0ddc6eb09fd06961858e1880bf017c01d80310d763ea202fc03b0ba2017c28381a5007617441e3871303823b920d0c227047a393a02fc1a100764f9c2e883c700621c5429a83550a56) (ReplayFast.packedGroup 6 0x13940b98e1105da0b8465b40f38002070c38a87130846105c7838eb90bde170c2d740659dfa00c47258e9302e2389c0798ed503c60192079ce2700d23a4c17a8349069e07d418781ef0bee1c040fa8efd0062392c749822f0e2a3c1c12580f3124620a475c41ef9c4e07d477e80311c963a4c117852b0a623c4c28184e7108e092c7cf41e3883a3bba0cdc03117221c04978409d87160d7c87c818880f300041d1825d05a2202c940818106a24d34015807926ed016e206875880af0d2c19e82ec807700042e58858803f000402d8038802f04a48d24001864e149400b88350076078c2f080010f2a007c46285bb03360a8200fc017106a00ec0f185e100021e540f7857b14021acc0cd8760802f005c0f185e100ae426404e838d00021e540cf80d3003d027601d80010a4a240202bc525088d00060d48001013a015c35988d8813b00ec0f787e3000205f438785452369000600b81af0bc20f34000876108de0b1c498850b125d000600b81a9035e0c9c1e68217071a17846f08499106a20fc363888f0ede00041e783a502aa409445b835b076e0c8415f88a523fa22c2000c1a9035e0c9c1e682170bc2005c6f088370f2220d4447842702fa07bc0009361013a268c515922d057e0b1c387895d130624c495a90a08003109c00b80010b6a48b415f82c712b625fc9cf892e813b06a40d78327079a085c2f08017071a12643648de1106a223c7098427107e1dbc07488370f220d7c0c490911e5a1c3425a9361022648f4312809d002e0d7c0bb922d057e0b1c19287cb0ebe0b3c3e842178bc228bc511850b0bc2085c8668dbe842f237400b835f042e062200bc017048d085e057818307960f1c19382171cf6089a0dcd099111e423c0dc91ae84bf43346f0419b8002066a074c35f07b102de1cd9024804b0e8439e401f80020f242514017802e02dc1b88269076200042d385a10b360f2400f85ab0eae3f440d881ad0f66439436687650bd603647e18fb91f5a0af43f34017816e0dc4000859b002e00940d8807d0caa477c3a9825f06e203a43e7425f8c3a07c412f47cf9f4e0ef23d9c0b70f630dc486147a58aaa0d32393c73f10b9086e40c822f0466086c817466b8eae186c38345b59446286470989ba884f15542a98a2e816f00041e380b7079206c49828890816f078c2f08525084e000405b80cf8eae1a5205bc5b50a4a1a340d8803b002e009406780b71f1119762aa922c8b6b00042d3859b0d2e1a4c3a9865c89b71da438d426786a61f3a0f0c1e1005d08967f982251e45089e50980b311b9000600081e30bc1000632f826709b609e432f800104ce136c11385b513a623042aa8ea10afa0cac3d845b5844e136c133865f035216d2113c4db04ce000432f82268b6b09e4750839911f9136e0008525084f12bc25889f284cf0c9c21389ef09b61d4c13344db864e000450984af064e109c4f78001002e009426d8f890362032226dc327084e27bc0008a13003e009407680b31f7e23740d5925e888f00ec50244278cf20c9c15f899484cf06c410b4227835a06c439341d384e63dd2000c1d308ce0f241e583c7044e19ac2a5942109121a24831907721121ecc2ec85b504ce00bc223821920364054424800109b5089e11381d3064e197c10b842703de3a843d28399035a17aa213c327042e15540e9865f1d4215f41c68393106e230445d909d0eae109a133c5b5008208cc80a41d387960f1c11381d328421f9425881ef04cd1f9625887e38a4a28020e9c1d30d0e195c3198227064e0f241e387e30962112450247e38fc6225c3d087e5122a442c33c898e8fcb1f8c44b87a11126427438d836b11ce442c33c89408fc7155432f91c90e560e5c33c88ec83a7089c319865703a61f8c0d587eb0fca259416289e88fcb1f9438d47eb844e18cc32b81d30fc606ac1938881111e1fac4b489ef056e4a244ca47eb8cbe1554395838d072e19e44bb47e586c20dac4a747e3864e197c46e88d9115615541b586790e3622c444083972325074e34382270ae6074c1e483c70962112450047cf80620a0a3d9c3c9078e418c83b841921111ec680c8836842f085c51f47a593d209e451f47958aaa155c48d477b80620d4c1a082828e7b0dd486d47278aaa3a842be832b073220dc44f9019120911ae2358fce89e3050427846cd916207bc4c7466b87960f1c34394208ccf15e431ac8051071019e0e580668c2744641db46118e764b722f5c5eb113d180e32992128bd707bc48a432787920f2c2b683268bd30e947c845bb825616ea2f3c6551c99161e3298e4c879b0f241e685868bc70dfc8be42278a92089a2f0c03b0a4a27f22efd3610bb7204426745d182564f322e2c19d0dba4d822dec5450ea619548e845bb878e0f349eb45b3870206522c4c2d1074e4cb22c3c56b2621144e855818689430e6c18740b7918a27cc05b8952837304e4363850480af00ec29281b90076015c29281b113990f3e45d88dd1c26233a191c36f07420ef202bc057064600ec292899e864714940f1803b078e0f344fe81ef0646231429b83cf089b20dc84e91ac8543161c2bd426787920f1c41988c480af128402b81ef0076231423788a506c2099c18f935e80af00ec0d482a1120211bc02b42a186460a8435d844d0a261d84285846f058e24ba2c3c5250ec1144e1c5921f0282)))) (q (q (ReplayFast.packedGroup 6 0xc92193c78f11020c9a1a7c3e301821222193ce5913ee02bc3198e54864b0e6484c888f24121cac187c0d30cbe3982186c55721c215e2130c05107ed00060008260845b0004116430b8002191a182c0012229057e000815e85fb00049e142f780024f12178c0010de50bbe0008658854b000491d42a180023bfa14bc00120510a3e000923082a700040a9428b8002461213fc0011dc909f60008d6e84e300047ca426780020a92123c00104fd0916000882a81b7000406d42438002495a068c00101a108e60008a30846b00046ca423380021fd2117c0011c0d089e0008858842f00048d841fb80023a9a0fcc0011f2d075e0008eec82c300040b0412f800204ba0eac0010fbd0696000923683430004922416f800248d20b3c00121b901be000915480cb000488d406180021d7202ec0010b5d00ae000802a808315a4373872e807b16dc87a803c807f155426d403580960fc2019c03300ca00040e187150a6a1c4c29585cd0486451c24f403380de01940e18061006200cc71d8e811d4a08dc01f8243105e00c471d8e81046e1eb401a87a8807f00c471d8e81046e16dc389870f1d863a6c8b582dd109643443d6803f0f52131436280358b8e09cc77a403380de0184019803502ce16dc0208e751d3208dc2ec916b1096212442787ad225e462c01e830b091e37fc70d816f1afd01060208e79046617642db830522d60a2c6bd88491bfa05bc89781a4808316dc11b805d03420c140eb80410b6e1c4c38790d10f5a00fc3d481d5098a0b7436285c704e63b2a0d0c5b70e2614ac38785311b063a6c8b582dd109643443d6803f1ca21ea426286c50b8e1bfc6c984ff1b3218ec2718d3e80bb08dc02e81a083af212c8f786ff1d9d06867f281f880bb08dc7f285b70e261c3c74d916b05ba212c868803f098a05cc37f86c50b8e01720b3c0310a6a14ac29185311c5e38c42ec80311c5608f4182828b1aea05cc6fa403580de01940e180610062090c04085b109be059c71790c71bea00c4715823d1c5e070c1218607109643440d0803502e635d20d0c0311c5e171c7218f71005d059e0378061006606840eb8e7503f63a340b38e731b5d07ee73a803106a614d41a085230d1239f47448283090e09cc2368c2482cf08cc74681670baa21ca0d0c00100ca020403781c300c217f401887150a560d2438787110a6208dc0d08253103e1eac5e58bcd24822bc47238eff110246b45d341a180ca020401986ff034101767068e0f0bae01720d0c5310a561fba037c06100ca070c0378e81076a10bc12185cd1ce901be0e1806f084610d421781a103f609f42e685c71d59068621181c30342000438a8713051e3b342e6914683f701bc21180310baa07ec1478e3310da08dc70082fd21e200f20fdc1c30343090c2e684c680df131c00080311c7608dc2db81c30e2a1c4c2e6886d0b5e38242e98e0300790196030806500de06820ebcd7b01fa39f20d0c061034217f40188065049e1c445e6870f179600cc1a4834f0dfe0c440eb8bad0eae2ed41b092d11102223c8758e1315e2055c5e341efa16638b2032c171006201842fe824b034200cc03286ff03ad078e3b793a480cb00cc3aa8349069e0c3c01880610bfa092c0d0803300ca1bfc2638031068214ac1a785310a0621b417681e305e22e8c5d88baf0a1e38ec74082e11c11078e77c84351dd1075e3888bcd06920d3c1878bad0a5614c428181fb178d018603087050065066e3878031069e0d0417687130d89043e6a38acb197a4e6469d40f396b229345958071a7322d52035c5ef048a492a030c03101e601849c8824b00e601ac000834f0a6205c4048810f005601c46e180fb1dbd01c60528deb01ea3b7a035c17301e5018607980311c7e3a14117806100d601c45d3406b80d603ca030c0f3006238fc742806b00c201c617084a880d700c41a0834f25f101860188e3f1d0a08bc030806b1d5101860188e3f00c22dec139827100e103ce2df8d8e80e3370c40e8f0080df180421c843b1db5019672d84351cbd0186018835306820a0440e826680bb16e4020827324a500ce0188e4b1d2601946ce823500663c1c2db806100de3b543ec8efd1c4e10ec02e802d1cde094c941406f806208e472540618e0e00ce00087011e2601946ce8e931dfa00c4725823500661c5438985c100c216bc38485ef1daa075c73740618e023c4c0328d9d1d263bf403080311c96070c73782f70f9226d417084311c2221b475c406180ca36740798f0700de070c0388ed5048600c472580330b9a3ae421985c71e1a02040ae8e2700ba0182079c06f038601c476a85c1048501c6000806f03861c5438980711e0e17bc99140718062392c03282391b3901be1778e930062392c0328d9d046a0d241a78e6f06220c3c3ec8ed51c721ed48c5848f1df9019674980311c960d4c2958349069e14c4117806500de01cc03a80711be20aa47378ed51c4e0c3c14b82f503363c4c28484eb18c501960328e6f038603cc12186150b8e1a62079c00103863bf40188e4b1d2608bc1a08349077a1c541a987130a5614c476a80f303c607bc27f85f90ef20c342d782450b8e17347838f0d05063ae41398e9b18160c6c60b41ef9dfa3b5407981e30062392c749822f0c1e3c4c2718e17178d078e76a8efd1d2600c472583410a560d3c2988e270a02) (ReplayFast.packedGroup 6 0x1cfc27187268553159c8f341c587021cec95641c387421d14158403984ba405a017c6130af5007600e83b3005e00e415f82c70bae247a0e0c70f276100e60178973057a1762017c01d005e17040e18015038a070429489e500720f1c174828506720df405782a922b222f472c878f0d0a039c22e849d093627ac81688f8807314a44f281c3038a18cc01c89eb0e32220484c888f026e438c47c45c1803a0ece0d885d4805f00741d981c3038200bc32b85818cf20f1a017c1c1038a4d4c1408339005d0ece16381c303820ecc1b0835b0aea24e494389a8876707041be82e90c660b1c2ba8039076600bc1d185810bae24e449185ada1d64f222c0c5d712750ece01c8633038a0ecc2c0838d076e1f7484e93c921c624422c0c1a9122d0ece01c8633051a0ecc2ed85e10b5a224c84e93c9127217042c045e18072176c2aa85e10366242a2f0c1c521c5176e49d8917075216022d6c1c3038a1cac32f82ab075216b22d9c2cd22b915d61bf92a68a5300741bf865505d1141e1b28a14803b175c00e8f31058e0b0c4a544a1880605aa1ddc50b243d0e7e8e7858486e70f741764341a6721e3a0e9c56303a50ad62b191fa84e71d546e742258636088e1b0850683a71d1c6e741c7a50a0eda09bd20913c24722063c5550e5500e61d5802f8386071475740238a9a16ca00ec1c70382007419c802305da00bc00e839d0aea247c15c891c805f05cc9ff402380461c2c00e839d07420e7c1c28039005e259c4a188e3127e0d9c16681790aba1c74440888f0fa20a4c395402f80460dac01c85d7003a0e74017896b123e0b340e5831d21763562017c2b50072175c00e839f11be00bc49040398bae00741ce839b128e25bc15a8922805f008c0bc870b06ce00741c282cd04ae1f5c4468d58804700741cf8023073a23a447188ef04ae0d8c1cd88f3070a0b341d089170e1a06c444d802782ee1e5c90c4023803a0e741d0802312ce0ae44c8402382f2008c00e839b036200bc01382b9128d00be15c8942804f1c340bc82cd007200741cd838504464ee4359802e804700741ce80230e1a0e6c1c28015004e070449f898b12d625bc1b182cd0d6606c44be8137115a031c90c80b1022a074a111c9c512c24f744d4421b8f2e22220e9c78f26f63d9201cc79d221500be00e839d07420e7c4b3894311c624fc4ac88a7258a4d8200ec01d06824bfa00ec1c5038e00741ba8038803b088c01781d30c3a186c00e41d38386070410d402f805e14a200ec015003a0262017c3bb06e600bc11281c104ea074a112c0150046031a111c02f0a524ffc11185751239088e1b7805f27fe0dcc00a8023094209d406381c3038209cc11282231ed912861b981c3038a228449992190f1e42640d688df0aae10042504529838a071c01cc03906ad00be00190b1005e4ffc2ba81c3038a247415c84a19d5e247a017c37306de175c00a8023018e05cc0b881b5035a12842ba8529114224e4491893311be00bc72c83910aae03d4913402f838607040178f771ef63dac7b382e1132d00e600a801d004605ec06380388bab0dc400a81c50382008c3b982e88b77157c9ef45a38a7609263aa91e280bf172c0e181c7038217540da817302da09242dd89e500be0af41618973129609dc3aa89c10b4516ee0da85cb0b76176a2eac1b50b9617544f285db858e175c49c45d58b7617542ecc5d7124d17562dd81af036617640e181c5057a25cc3aa85db0b460e8c75745bb836617540e181c1058a0afc16385d71142247c48e87550b7624ec97593a707461f748a580e88bab0b1c0d785ad8bae237a2d1c9eb035e23e40d988bd0eaa17644d882cd0b46249c2ea917313aa14ec2c2855f22ba27622d1c7550b96168c2ce85ad0c3a1c1c37e86c50bbf157c29d85848bb723e445e80150382008c2b191f91b9e25cc39b80c9139e03640598f591eae0b847ad45d9836a266c16385d7124112860e181c70941175e30e93908bab0c7419089b08b971d3429f91e28b8705743f445c192220ea44c545bf8ad24eaa2ddc56323f116060e181c527221a1c15545758586070c0e282c7057a252c49f839d1d5d14a648e80b111410c0618d830085cb190417287350a3a14a4869833d0c610b9619c834521a61484318424d8dea0fda110c31b05c900ee1d1825d055e05ec1be835705ae0b6401d80b9017e00aa0edc09103b6092207bc221049a3c7407b8f5e88cb16048dc857508ca3cfa2dcc36f25fd16de157934f01b5086e125821b1239006600c800f019116d62b3840322d916be4aa819c8483090492545ab816616a22d3c70b0f75168636e8198828f0d7c44988970f221e840a381888b37153408e81948a57143c292c4b10afd144e1e8843c89d7391c297902c89cb436425181390cbe4a92234c4690fa5138e030873289b71bd4378805c8953155c200448f8a9a196c06287888913196c807446f8aaa1da48d6446d880601fa223c6e70d4e0f3c1fb43ff8a1612d42bc83ff099d00ee12e82a9215e00ec140443384ba02e406f91c6884f0d7c28980e887ef15a439743e38bb6061a1ecc1150bbd0f3e340867b00b90f362b6911c811f024c047802a87970dfc35386b121a6192402e40618be2434c315806087931ba46fd43c784ba372485c43b58c5617cc02e400d9bb6003472c43518eaa187434b43258aba)) (q (ReplayFast.packedGroup 6 0x5e42ae87d30f761e743c787552412034c2ae92ab080222bc33c8dc4892f159444e849711fd1ea62b28a030366125c46d47838a6e205224bc4ad092d1da64b680d911e10fbe2ae87d2801f0fc41f7800f25ed1d860bc83c5078647c437c475d8e1a0f141e1855922be384a2c1c6ef11e915962b28583035e172c48945658e161d742c1876102ee1da4162861b0eaa15943c18795835e240a3c1c0b326d635ca2b2c7550c361d741c68583078a0f0c13985510aca1eec4728893237649ca3bcc79124b91da62c187690eba160c0d782b5057e23aa3b9c6330d1d1da60d789188ec306bc2c187608c930f7c3244761836622721f4c40300fe470c86c84bd097e1a2c9e9827f07d209123aec1b50b0606bc47d4497877e0f0c24b92aa8b07172c2c14759a17e11da3a1c179078a0f0c28d87a303391cde89d931c8df30d844ab45a1a5b206741c589ec8b071be439b85a10b061d1c2b1838b0e1605e41e283c30f761e740cf80d30cea00da2c1c5830df216840d98737082615cc3aa87430a2b0e2c3858179078a0f0c28a47438e1605e41e283c311b61f4c3c791c11cba284228ac7bb0a2a224c3ce93cb235d14561b0870b02f20f141e187bb0a2a1c9a2d0c7370aa215742ad8743145a0e2c0d988db0eaa100c8f18e5d0a3e2114508850101a6470409c85a08e87156c39b874723c6435c28f87430e9b0afc4c047438dce45da39bc70b02f20f141e181b50de61d0c4f685630e6e1d343e9878f2382373c4e8474d8ab6276c20191e30cea172239bc1b50de61cdc3a1c70b02f20f141e1855d0e7b1f4c99047378e8e27b2393c38b0b26163c449879d0fba38b40ce91dd12ad1be60d981b511ae279c1af838b0df228f4393856123c6397486b851f141e263450a80d90f1e426493d8199145204e493a47278df21d1c51e46f9871605e41e283c30e1a1574393819f0df2146a393c55d0e1a05e41e283c3221903be0bc83c50786146c3d18799033e03bc0c4458384920efc1e08583210e41ac83e844301fa3d52384c461025d139620184e48df31e6407692488deb0f141e0814109de206c3d18fa28de706cc0da88be8de306cc46346e3a29e1ff2366c1dd0c32094a340c2d12616075c81241a781b6069a155c25d06760b5c14190af009e00aa0c2c3a304020aac1a581848cff34c46a945eb8bd6291a33dc7a50cb74334283465984ba07ec94f93548c13059c2a3817b08061822325c1670a8e05ec25b91770c1300cc7f48463060914de1e183c50f7512e61d191f488970f7c2a1812b0a6e14b430484bb0972068405d808f089519262a1927d109a044444591410c11191e30d84528c8b01ec4234631843a454a309c6572191183e33a86550d29175e0238cb885670d0c159459d8ac2135228ac515104621da174c5c70c5a017200ec01d05d10f1e00e83c685ff007417f408f803a023a1dac01d07690f3e00e83ce80c3007403043cb803a0f2a223c01d088d00ee00e803a80f3007403c4001803a0002116c01d04590c2e00e830a860b0074182415f803a057a17ec01d05f90bde00e82f685e3007417842ef803a0bba150c01d05410a5e00e8296851f00741474153803a054a145c01d051509fe00e827e84fb007413e4271803a09c2133c01d04cd091e00e8246848b007412240db803a036a068c01d01a108e600e8238893b007424e4233803a08ca117c01d045d085e00e821683f700740fd41f9803a07e20ebc01d03ad058600e8160825f007409741d5803a07520d2c01d0349068600e81a082df00740b74065803a019202ec01d00b900ae00e802a8a5b439c29780e0888315041244229868e14b439a421f845240c4803821f1e790d4e33a92ae8217223c84c855d02160672132c65f2639068e09c81a28377426444792d902174684716405f83ba3af200ac10b0cf2059c2b3801500be12dc15681bb103e0ee48c341bb874609941574167896e159c20681ba80bf039406f80150b46042c94e86790ace1674377805f06a6059c0db87570881167607280df002a168c085929d0cf24d941a981670bae46fc132c26506090d4e1a48353237d059e25b856702f6151c0b38fe910ea137423184ff037620a202fc4b7103e06ec8bd4015a53a19e49a7834706920e740a4859d0d76017c00a459d896e45dc30d86ff0d2d00562ce801507e61dd40db45d7873a06da085c61d0cf2042c34b43839aae285457242a387320e44680410b8dfe187433c84b70ace467435985d70e2a19fc322846304ca18cc00185390a8e1c1c35d875724220e0c25282010546042c1ab45d78bae12dc2b384ff081a0c121dcc81f0771181e34b862b0d31180630e825184a2012412545fd85ae476a01ec237007902060a480808beb1b8c16c83128bdf12e411845eba35a295a2f0c38d0aaa4e722edc2851f52122a2ecc0d302724362213c115084d14a62b485288bab1bbc9b242ffa20e19a4337830480d30d6c17f402d80d200b2152c3a3054917063aa91cc869f152c1a7452982ba1be20b2c78302c9138e0188fde85cb1cec1724243868a090a1e4c7430791136e325909a893b1c3c95d42ff86360bfa016c22b00590a969a782a485430e8c150428b8ace0a2a0b2c5f502c9000613f800084cf0e9c133424386a6090a068c74101a10f1e2b484db0e650ba61ba83a105d10ece25b846c85d3) (q (ReplayFast.packedGroup 6 0x155438687271212098448940eb835607f40a180ea84c31d2c0ea86eb041d03ae0d8814713be1e0c1c68147144a03ac2ae81790e1a164c2c785910a6e1d0c449879d235e1cac90482f91f8a218c36d40eb8e1a051c0d4890d0aba06c44ef80eb0ec228ca075c6b3028e06a448681b113be09840758a3284c315740bc83c507861be42d387dc81d7051c0d889df008e26941ad81a9121a0e641df904704c20edc0118f7d0fb605cc84c8f3901d64822130c147008e26941ad83810aba098423f8df704ca2262204c14908ba1c4c01990e703420f7c20441d38aae1eb20d5c1fd0286051c23a849703a618fc0d58a250386277a0d5c70b240a276c26b81aa8c7f28a40e189e683a7074c301d2051451074e0a39205144a074c3a08909121e1d32276c2bf0dce15a48f687411b5a23aa24bc14303fa11d424b8a3c89af0f141e181790aae3f3a24bc1471472074c0d4891888eb1d2c23a9213092e194c508449788ea125c3018a08892f125c90944cd8e9e1ce44f644978b8e111a23ac467028e0efc1e283c31c9a1acc0ea874b0c66199c26684cb101e201423a8497144a0c3c51c44cd942e0c3c51044978956125c6c88a2c892f0c3c2048a02861f19bc02041fd861e22fc0a388d303fa155438683c507863f3c0bc8496861f051c46981fd0aaa0c3c44e82c5057e22a497388ae83fb236c0a192051199074e2ab87b28287074c0a188bf03fa125e0d6889c83fb074c0a388d30aa605e424b88db03fa3f6a24bc17903a6050c45f814711a6154c1e283c1078615ec7e788350e16204c46b93e50e7e1b1c0e981431cfe22fa0a1c1d3028e234c2a98143061e236c3d988d70e4e0cce39c8efa861f1c343934143828e074c469889d0286236c18787e1104e37820a1c1d3028e234c0a188d70aa60f141e0857b106a204c9f286c70e7236b2187c1d3113a051c46988db0e1a0e3419987590d8e22e40aa83a5204a22d41ad83b706420afc45191fd115d074e0e98497061e051c50584cd2132051c0d4890d02f2156c93d84d7130d13362a683bf0786200440484cd0f9211ec3198e4c899b051c1df83c5022204ac2668a1a89af051c1e283c1102607f4276883d14710c3e0e98497061e06a448181790aa60f141e0857b106a204c0fe93e514221b1c39d887c861f074c2a98497095e0c3c0958667077e0f141e185791d463a7c7e6430f877e0f0c1878022892f135c0d884970aa61c2c0a189d1095e0f141e181a90af223ec41a81790fa5050e2a98593001600241e2858f0b1616441e083610f660b142bd86f3106a20dc409909d27ca13bc38d82bf05f2050c3c287870f16215443088770c7e1b5c257866504f1125e0d8849709ae051c50589df028e06a43da890d0f9205e42ad85470dc51ed60a3870b077e0f141e181a9121a05e42ad86f50faa1b8c4df880505fe11dc3da8a388f93051c05780b5032a0df44af47b5828e12b44fd83610e160f141e185590c3606a44868179057e1f4c4c388810e361e5631986048eb315641e283c10da6205c709449789ae04a409581470eb2286c24b89a48eb304ac09487950222154c3d987590aa60efc1e284cd07b620dc25785768f2b281c24b89a089af283c0a38a330aa612bc1e283c10af220d440993e50d8e06a426b89128dc7051c37141d38b0e1e542a987b50f66074c2e8896303620b144f347b583a617440d881a90f6a23ea0e9c1d30eb2074c3d681b1035223ec24b88f122561ed616288e48f5b06a448941d38f2a154c3d686f5138e05e42a984d70d8e074c38686e91479135e0bc855309ae1c3451e857b106a4264254882513191eb60bc85530f591ece0bc87ad87860f143858fce8f2b051c5198795035224340bc87ad0dc71b8c50d47ad828e06c42e889df0f530b144af4795828e156c3c146e38e160efc1e283c30dc51e0e0d4890c8eb306a448344d78aa6135a393c3c5078605e47e743338aa60f141e093e503a61dac19988948de70f141e1857b0de620d4197832d0fa51bc637882308de70f141e1802f06660cd47e746f18976091200ec5450039199e13084450045159602389a489af0f141e18fce861f02bc333847683fb0f141e1870d0ab21f4a0e9c3c507821e0a0d5c1ab1211051e0da814703a627442b2830f13da1bcc26b81fd13cd074e0da8147061e074c4f64565836a051c18789ed0aca074c4e84565836a051c2b284ad13950c3e0da8147061e274438681470aca272c37981af11f612b42ae86f0861f051c0da870d078a0f0c37981af02ee23ec2ae87bf0a36225c3d191c9061e4822378c3bf078a0f0c0bb80b30eb1135e1df83c309ad0c9e0d68918830311747f484b7030205fc193815b081e461a193c12f00560fb426e4325864a0c9a1fdc6a703f5051e0a387551cba0fea286c7430883139c71643fb888215944f88a09049214fc2a0853b141e231c503850d0f2a05dc1b0870b077e0f141e083c30716156c07787d50fa61eec3fd878f0f3a10f472c80eb033d051e220855f07f61bc40a382730b96283a378c55f088209cc9028a1087f7157c13986f0828f11040d7855f09be09cc0bb83610e160f142c785910786240c15f855d028e1eec8e483fb0e4d11062209205088215942b1c7470ac619d443e80370b0a17242fb9200892f0efc1e29135235911060d787a908820f1438683c3092e) (ReplayFast.packedGroup 6 0x38f20c0c14705d2050e0a3818107860f140a3801d14721c34010817702861f4c3c78047134a0d940c480af0a0e282c90c895f0a361e8c8858613130d050e0a3801d147215740c0401d828e050c519873907be051c0a18a330442289414b890d003a286c01093870d6a269214bc1470286369c519426786be05042ad85ae83a71174891401d828e050c519856d003a277c35e86c1134a1ab41e7856d028e0884512814314661cec6d3872f04ce243436381d28443051c0a18a330e76051c1f28a1b00421b9c2b487330742277c3e689bf07ee050c5198221052e26921f2c1470dce15a4399834706720fdc0a18a330e2212dc2a290d30a721af435683b5227508a6388873504520ce424e85390c5a434a1c0c66905c9050e0a3814307ca282c2b88381130d0f960a18021028e0f944c38a3b080e257a1f2c14707034bb4174c2bf13bd050e0a3890d0286156c9028a24828700840a392ed13be0f0c1e2870b02ee050a0c0c1ad121904662a1818081d7100c22e931a8043051c08c88d301d628940d889df05d224340bc83c3078a0084519870b0ab6050e3e9888125a103ae0a381190286051c08c802114660ba448683e5110203ac96889de81d7051c08c81b111a5008608c814711a6161c3a580eb0232051c50582e9121a286c469838107ca008451c43e582f20f141e1870d07dd0e069098633077e0f141e18801101211ec26880af0222008a174c147023206a446940eb828e0464469878302320e0408c814711a606c44ef817905d21acc519870b0a8e03ac1df83c507860f9450587c90fa61eec400879d08ee10042568987215a145451c43e5828e046446981b113be0ba49e687a887bf4b744df4381828e156c2ae814314490ba60a381190256234a0e9c301137d050e9028a388233050c07581191186143c466920511b614444648015115e155438684b703a614dc0bc889d035a0afc45f41d3872e15540a188930f3a1ca425486c722ea227208cc14301d60efc1c088cd0a1623241ef811903a6025c22188a30d763ad445a8757117e0c8473841d3828605e444e80eb0a16232430d82e908a6231c1f284af01a23bac46d874b0eae235c91788be8233050c1c088cd01d6142c1ef811905d2231c2a988c903a60d3208cc61b08260efc00580050b1e162c221844720da17fc42581730efe04647eb444782861d043a5875711b6235c24b88be87bf050c0758381119a142c46485530c360f0422483df118e12bc75d81d30af90e060a183c10806481451b88db11721c342aa83930b22180c449889d0a6e055c1f48ed085d3050c075850b11920f7c32341d3906e0f141e187bb0e161acc46b414381d6050c0e98381088e1554386859b0e4a142c39381a905d211fa393c4af0b0e2822392ca170aaa1c3428681a908fd0ba60bc82e88dc7241c28888fe8ccf034c325d2231d81180e2aa870d02f20e643a185370272224c96585048b3703ac0e9838102860984223ca1f0a22142c4ff8a290aaa1c341e283c3080628dc4e383930b22224c22387ba8b23100c39587290cbe1b1c39b444782f21eb21c0c1d3028603ac2c88381144214442858a03145a100c1e5c5870c36199c224438181d6050c0e980210b210ba62be8537106d04261c080230b36049c01540c18176030401540218ada1534387817b0e720c2c9098d9107961a9c35882e9088e14e426180210026042406580228b2328f4294ca1f0a16180a1a7c54b08ba16d41a7931d00ee00ac1e780a51bbd074e0a185290d6628f40e9920505fe1d0451489c703520f141e089131f4605043cf876b256e13ca294c14301d61acc3d685550e1a13b42868a2889db12dc325860922f201fa0a1c1430e1603ac1e283c3036213b429481790aae1f4c41a86e30afa12c42c882648dc7155c38581790a6e1e741e183c50fa620d431f452989da06a40d8891911f614a4484850f11fe1b6e33a91368a5314a447a82230cdf0c6c35d88f089db06a40d8866f123223ec276847e8cdf155c38581790a6e1e741e183c50fa620d431f81fd0aae1c2c0bc85370f3a0f0c1e287d3106a12a431f89ed240625d231fc55707163b222d3ca2d0a1628822c8c44b139514361e283c302f2457c28641438352050a23ac4050341050e0a180eb0b22169c31f8179036211d447d463f8aaa1c2c1e283c30f76224c28681b1092e23ea286c3990a19169e0a189090b4e06c44ed45a782f2125a2c8c47f02f206c424b81fc88ff2424285890683fb276c28589d68287155438580eb078a0f0c0d881a908fe050c4eb88fb0a2205e41cc874313961f4c3dd81fd027220d43ce8129023e05d42be84a92412023c132897501a6098a0a1c3bf0782125c0bc89070a2223fc91784af1206159c201845d263a3a549e38142892f0d841c685550e160f142c7858b0b220f0c3e987bb106a220444982bf0f4a1c6c39582c50cca214c8e9447f896e11d447d856708fd11d62aa870b078a0f0c968888108ea0b143e985d102f2239223fc5550e4a1c2c1e283c302f20e643dd88930f3a1ca436385030272168223ac5550e160f141e1888111161f4c41381790f4a240a0fec5550e160f141e187d3110246b4968899c83574f1c224814387c209fa075c1ab01d607f40a14265895e27420fec5550e1a0f141e18fcf0af60cb4799414381d606ac0fe81430352)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xa5e10b82aa8027004c261426586ee07641688372847f00fc11f8f2c849b19542b7870f02fa15249c1845d0b4a44a42e69105018609fc00091b7080a136211ac1fb055d08a632a86bf0d5e09fc000860d0d1d089e43e86750dbe364410b80010c2a1a3a110c217215d07f61d593a8830342646e08352828b0e6438681792132223c17d87d0824b08140ea40ef86ea4932070c12501c102de1cc85a91bda4922030c37d03b23af412e926f215204a4176834305a60b542e392eb044e08d2010c345227900763ce88931c5a4b643638139016d002e3ab8fd08013085c3494005801203bc010801d02ee0f141e18005079a01840058fcf0e160a5c51e4061801200141e680ef004201844f6835f003a05dc1e283c3028a1f4c3c78147906a062407d857c828b0024077870b030100160778009000a01844f6929d057e264a08dc78f106a220472c84710af900261d68005800a008400e8177078a0f0c004811b121211fc2a981450fb61f4c38586b312250516002801d0012046c23f802100c223ec1af814511ea19bc9af4145800a0074004811b08fe03bc17f89188237001408d4009800a0024484811b81de481448c40098042001403088fb01de00742c98009078a163c1e085531b7e1bcc41a883710261e4427793e521220be40a2878b10ee1b5a030d2ed000a03bc19340058042007400284d7065e155c2bd88370f22062419a8264800b00742ab802102ee0f141e18061028e046c00285290039051e0fe870b028e001451492050235051e0fe870b0236001400e850f028d07f608d8005003a155c0108177078a0f0c28d87bf0f46222c42681fd1f460bfc4e341fd804205dc1e183c5003a155c3df888b109a146c3d1811b000a28a40fe908f027216fa0fec005004205dc1e183c5003a155c3df888b109a046c97689e6828f1b6c4ff411b800a00742ab80ef004205dc1e283c3147a0186385873c800b001408d84b70a8a1d2c0a3856903fa171c11086ad00c20fdc126822880c301841da84fe844315a419c833f0e6a48fc1e341fd8ad212dc2a2870f21a61af419c833f078e18bc39a414781de046c26287170441046e0fe81970042060c0a3811b01de1332132c0ed12f507f600e81fd1df6135a0fec005003a155c0108177078a0f0c0fe851b0f460994158832b0e8617640cf42b1803a155c01081770a6e20dc2be83c3078a146c3cc80fb031107f600283c11da603bc00e81fd07823b4c1df8eb709be03bc2c980090b1e0ac402086e70f9a0ce41d585f31e221edc17786d51cda440443c8e490fe218c47484265800a065c0108183028e06dc0e180ef003a07f651085110806280a002c01d000a1acc005826525da07f2132c1970042060c0a3811b876206da005c0ef0b4e0072002c6b30042007426b832f0aae15ec41b8791030e0f6c41a881301de164c1e2858f0782099437a93e50dae21bc3bf800526c2288430889b8800b0efc0058005078a132c08d426581de0ccc51640ef879e099400e855500420f141e1923d106e15f438681771f9e06b417483d90dc60e6407743d984ca06b41ec83cf078a0f0c00e8021247a224c38681770aaa3f3c3638e2d0e5211fc1c9858287b319ac13242e984ca0ba40d6874f004200741e283c3247a1e741b283690d6a23c44a292090f621da2174c02102ee0f0c1e2801d0aaa1c343df888b05d227dc1e7923d106e3f3c44983d9143e0cac98f8511145216444ff42e9879e099400e855500420f141e1923d0e1a05dc7e787bf1116224c42682e907b2287c19585110e5227fc363866a85d318cc1e78265003a00841e283c3247a20dc17487990e9e0dd435a87230f4a00844d09361140d0f3e00e855500420f141e1870d02ee1efc44586b3079e21341ecc3df12260e641ec43df835a09921ecc021003a15541e283c3247a20dc2be870d01dd0f3e359802106ca0db435d89aa84cb00742aa8021078a0f0c91e88370afa0ba43cc826507b200742aa8021078a0f0c91e870d02ee3f3c3ce889311f64724286920925b238b432f89db01a604e4363864a84cb0f3c00e855500420f141e1923d106e15f438681771f9e0ba43cc889307be0994258921913962534932845d0cae25d487383970b2207f21efc01d0aaa00841e283c3247a20dc2be82e90f320f621e7c01d0aaa00841e283c3247a20dc2be82e90f320f3c1ecc0fb24910f3e00e855500420f141e1923d106e15f40bb889313660e4c3ae84b113b616444e543cd803a154c2aa8a2c8743185c34c42e9804200740bb83c507861c342aa851a84fb0e841e686b704f90a5e00e8021078a2884516850b0d6a0f644d64221944206063598a3c82871bac370805c803b051c0a189df003a0afc4c3401d828e06041e183c5003a28e4386802102ee1f4c3ed814313be0d7c1c683b70aca051c110890d0286277c0c0801d147200840bb83c3078a1c343df8897235e1b1c18d8321137e4de449a4221828e050c4ef8181003a28e4010817707860f1438687bf112e46bc363851b0f461f4c3ed80e904421684904898702720be406989bf09a6401449a8321134906060a3801d147215742ac890d144a4a740c0898682a71c3c0be845d0d624e0c2a48653255a14e42438339097a12fc028827f02a5088601081470286277c00e8a39071a1c340bb83c507861efc28d88970f46) (ReplayFast.packedGroup 6 0x34c09282ac83b7036c0e681db05360afc10c8c850aca4aaa0edc5e70025073606d81cd00260ba495882c518810736009865506fe1d2c35a86b10d4e000432c8d910555036e00980db1572073468885490ca60c2c91981cf183a48ac2588f251a0e186c1f0874b0d1e1a9c13f41cf8e961f1a0e6c0db1572004c0e68d250cf61ad465641cd8026036c6d381b681b7004c2c380131a2212bc2f38c1d016a036c69287a5106e200c35981d51c9a3464319847d07a2341c20283ca81b71cec15c80da828f02fc01540e1839a073c26c40dba1ae31c2030c4bb01c1004e009806101b630fc0ed81b115be48649768d65035a2dbc1cc90f881b701840da801300c2036c2538cc904ba0e746b081fd1aca15540d881ad15be2dbc1b28de9073243e40a340db81b6076e0da8d6081b732540d68b6f072a0dc49678d650aba12a484c87a1106a225c29b40618026348c15f82c7192a2f641fb80131a460b1461f82bf192a09741638bd908fe35940308cfb26fa36c410093a103b6036c5b740618026348c23f8d65071a35842aa82c717b20afc64a82c5187e018456f81b706be0cbc2be8837107e1e443b78a15076e353c18d83b5199101860d4803916de353c03087a5199220fc1ad81e288ff004c69182bf215a325214dd2e7036d00de7208677075618743a090090e621b7c10b4013802600dc0da82e9092e11fc15a87550c3a0a6c80086b903f61a5a24bc2c70586307223fcb87058a2eea14dc61d20020a6c383433f8bf21bf2174c2e9092d00de00981b5006d080e101808d27590abe30e9394806f004c15787550ac219e412485c1006e1a5c169c6450b910abe00982af0eaa1874383900106a217c410b8442855f0abc5dd82bf17350abe16382bd18e10aae69282bf192d086655c82bf1521004e157801304320aac1ce8c3d03622b7498092ed035a0cf46b192191b422db2157c01304320aac3ab81b1035a13bc97682af25f614342588514855f29f458682c918810aae1558c3d0572324a155c1b105a606b415582c9055e06c416981ad09990b4e53e82b915210866009821905a62b7419f851b19250cfe1b881ad259e2db46b1910b008e1e7466387910a0e35343ab84d085a7004c1b893010432004c0d692ed067e0b4c26b82bd08fd135e53382c917b50b4e1698b1e867f4bb43ab83c10c3a0cfa23fca910592325a19fc70720024b1c34b42c98aae0e6487c8e5901f603b493542198362004e19f81b7067e11fc0098679215a08641b082c5058e2c346208b87030a304487593c90c66187430242199a4230745a592331a4a0dac161832b07322eec25880f51a0e067c30f879d252e1812009c47f04320b1c0098bd7008e331c33c939f044a33e2009c21908fe0cfc856803904ba0b1c164801306c22bdc5ed8bcf0f4a20d441f8de90ede0e8c1db928b175d0b2633c859f06c200e430e939f059215f4257860516be354467686330b590b2641b909d0f2a4f2210cc47f04ba00e419f8d21169634442ab84af0afa20d48569099111e349490491c91bd2034c32f83a30592086415342c984ba37a41d18cd7111e472471685dd21324824134828d17760b2403087bd195a43cc1b38fc50c4e051223fc2e9092e11fc15f82c719262e6c96d8c85095e135c9178c9689af18743a084d688ff0cfc6908c71169612a43ce9099213a20d423f44d79b2221f433a86df042e1a4223fcd211696155c23f93e90af90cfe0d4833f25ce135c1628a7d187a36f46208569251230ba26bcc1d1572101c26b433f85d20cfc24bcbef057e307219fc497057e0b1c5488c9317360eb464b8569190a324c64b833f0aaa18747c9865f2739125e6908c7115720af45dd83ad246634942b48d110cae1dec2b7817d0c3a4e5424b822d1b7232b437893991a3115a68e08565a19a1e9216ac3a3021617d416a8dd11edd06261b281888a6f1e943958d4f0cbe1d5c8bf45298952426441a85570699111622284528137055404d86e923f90cfe1c6833e8a3706b456e8b6d03fa4db46b141fd8e9207f228acac50cf24732286c32b14f913be2a8859f0e9247e21ecc7b907b113661e683d889af4a24688447fa25611fa269c57d21961c7a268c3710cae06c41de92cf15ba0d146b183c5850e0f1488544cd86da133493084a8899b4bec586449d896248aa116c37702fa0b440aa83a51b724a541168680892f195c63883970c3a1a4c32f86710e564cec44981d9213a11fe8d68cac88f7100436e921888ef4b148e0447188e202d40598a7c88e330bc0588ace888f155c3b884a888871d5498943f78cf20d421f7c71321fd0f960ec909480270e341c58b70801b004c8db4005800a00321efc0050ffd0f660028594879f001442143cd800a1d8a1e3c0050eb50f163bc879c878703ec97143c186e2002a1dfc6b904fd0ed61d4817d0cae0ddc12e81e71ffe449c3bd80c303f64a042db438f8d424f5426143738e8e4a32065cfc70976091a045c08b0196458c7b9433f8712325a19ac835106e223c84e872b0e36197c3b943339fc60e3a197c4af2512353a14dd2110bf2080437e40ff853603fa195c57d064f20dc17dd09d1ab1089e3a0822685df027407680fb27e90ba6162940a85ab223c71686c721324b6409c8315041644f416b80c085a70af457b42b18cae447a157d2ed192d0aae58682b9163d)) (q (ReplayFast.packedGroup 6 0x44ac04484b70a8e04cc09883b50d8502262aa803b22560a640448399047a10fc41a87a50afa31b4258840109d6340a266c8970b2110fe3559099111e482496c8e2d2392034c09c86c70cbe016c2b2423d80760a640448555023e44ac0bd847f047a20d43d2857d096210cc681840b8806023c959423d847204de84c888f25b238b409c86c7026e1412044c555035244ac5a387a5106a20e444787fb0d561ae40448b17072e1ca436380010c161034383850502e200a2044c1a922562d1c2578b490aaa047c0bd823908fe2cdc57783930e521b1c219840b168a495428883d10112411c11e843e8533155401d8129035244ac14c86ab0d721334271857d0ace0afc9f584e5080609fca0244eba12e1642271c8352132423c904813901a615c2266c6b90d56047c12e81fb051649bc1234137903e04da14cc03b035244ac35a84e305321e9415f8b1a85330a6426644e38d6a047c23f84e30f4a0b1c57944e3906e4274968940088ff097423f44cd857e2c8a23fd0a908fe49bc2c14497881e141223fc1d9011a483201dc03b035211fc90b8b511966133463b8401092e1e72266c0390352485c68b84af0afa20dc24bd09d235a179c695447f807611fc24b84cd09af0afc62c44cd857e179c2688c9c892f00e412e847f0aae00ec1be8497198612bc9fa857d01a620d441b9099213a423c09c85e7199e4f2431982c70cf242bc1418bab055a0634266449784ba179c24b84d1894246b2266cdb1040a09040ba44a19102222c84c88270c7d125e1ad85571aae12bc9fa857d058e034c41f8be10ede36c44ab831b1a0111fe01d81a908fe00e4247447f807606a459a847f03520df40bd825d0866125c1128b430dde28dc1d193db1e120fbc2068296892f06a426b43b58172051c23641b986b64e9201dc37d0076151c0958133032a02e40a384b70c1201fa0a3c15b076900ee01d814725b6128424b84cd086609742f381b919811336219852d096212bc65a840b0c3619e417b8692892f0d6c24b85e7086609742b986790372133433f8403081613fc27c91c2899b0e342aa93f50afa034c41a883f058e0ab484c888f0ede2f4c100908f1c5a0edc17c8cf0837319e42b38555095e1e949fa883501a606e47238de9055a103c25f84f70746207c7fd802a89430afc24b85e7191e0e342aa82bf191212bc3d293f5106a20e4078888f03721fec2c883f90a2631fa24bc5370a59051e96d803b0352051c24b8b2d095e48bc2f38b3288173a0c1be8403081645dc282802b0a3e05b49da4497892e133425784e2892f0e342aa91ad058e2204445822509a2223c413872b0f4a197c9cf8b3a828f06a423f411d8172051a062c655215d00ee06284ed023a03141cc921f0272126436385550af620d444790991e5a197c4bd80d901a6125c911850518963a0c9058403086600cc015813700763fec40f44978732487c09c84990d8e488c796865f12f6036406985550af620d41be846f0ace016c741920b1c8e179c25e8c75042e0f862198147215d047696d80c5023a32ac65485110f4a159c65384eb10690476062811d106a20dc84c909d241246b406985e7094104763d282610a2a3452062c1a9165203142e88b470d661e942268b4e818b06a45a480c5168a14442378496818b06a41f0854b018a4f34093816d023a159c07584030b6a1e2428293c7048e377c31586eb0ec90f861f084968b1f100c51b41099d0610cc0a381088b170b5c0e044ff8ace01fc8bc84fe8b0702e401545718d561594375867100b5159635c80008a271444289453781ea4824239879c8a5b155c90e451b998a14442018cba89430e6468a8d1d095e1e9428885671d4220d4685865f0942391a28ac51525b204e428d8d0f1952159c28891ad1a062204275c40309d5146e3d28835106e223c84e8e2d0d8e14148d68cab0a22100c65343cb98ea312c1e58c6c8a2b1e7484c909d106a1e94286cd15235a32a2277c1d90ae90a0612e828089c71e9441f876f09c6086459944e3871a3a8432f835b076e0b1c18d84e3273e179c5a044e384322bea268d3f1089a15f223fc47f092e0afc26844d78bce2dda268c5e7164513362f38b62892f179c5a7447f88fe2ca415f8b1488ff11fc5a8848f857e2c9223fc3e1057e11c658d8405895e48ba1f0cb47079746b486587a4876b0544015430b80de0d5a055c0ab02b6470a00bc37d002d01f61858013013a19541ba86b50d621a9c1de834526aa187413f807c865f06b404e430b80261d4c04e42e983620272172cbd7058630f2155cf8501da3eea14dc1fb0d290a3e9988f24813b004c2e5809c8467006c208409d846602740db42198e960dfc32a86b10d4e196204ec09d1a420afc64992e7043108ce04e8d210026179c10cc2c5187907f622e9129051d078e33a887d05ca1ac411941cd89c60ab2092c60b0d1d036e28883d10af218d423e409d81b606dc04e81cd0249076e93190e70a5a1c8438441cda5120ba206dc0130b0e049204ec013024a036c247809d039a06da04ec48f0ca615243c4824d015e0afc10c809d163d07362ba85cf06fe194c857804f04ba05f41da83a9201a07046ec869f03f6136c02e412581b607340ed812508e2078c3d28837058a1e449248a7c824b004c0d4812505d1078e1628c2e824b19e416282c7185e2c345c384af27ea) (ReplayFast.packedGroup 6 0x1154252421b86d205dc166821a83e7466463b40538d561ae402e402383e6014c0278022879b0d74247917085b738d4227401f84ba007a16cc2db267d01fe3db82d900fd0c2e9b492d685e71a8c18542d98f6e507a14bc7152695087e06b80d50799007e1058297003e0d5a07cc20d043d000e00182f30c6603e214bc2d9041a0a5a17cc70f0a8a3fa217ac2f50529087e37d83148233159c08c4163823a06340b185fc800f001c1b8851b2186146c00383711fa214d430e92d70c16185430d83bd068a13ac0d6856705f2000437084bd0a064d540b886570a5a03dc7a8821f230514d628d80070e0e400417b86eb22d2173c0004533a6ea0a1a296d2792832463228dc757000d135e29984d68a2b400436244fba2ca01de03b8496843f087c9b98f2a89d706c400344d78a621a941ab44958a6a4c7401940ad80560474056414382861a8c94a448f86ce0d9455e4487a1764eda23fc61d275d112621d842f1e810e06187838100b909ee0479026834f15ac0ab81a683cb11240258450839b09741bb8fff050609ec348801903ca07321f4c65709b61a44305805c87cf1a5c34a860b042d0e0e2c1824685f31ae435582f906671bac00042f98e0e1ae4305800080771aac2b24007800e15cc01d81b702ae1aac1da8564853f0afc545428987da030c2454239a6d218749c741f79a0a2acc9b08ca683d3000410b81ab8c321a4a034d1ad1591001e0038167096e00ec881917500131b8435b8000800f00ec2b981b7000e06ac03480eb00764b9c90281f70cbe07a4004849509623a8484383970a2231ba0f4c03b03d215541c68ea10e5612c4449909d057e4b4463f41f78cae159c8ea84db0d1e038c30a8143047107a6296810f02c312c40b041ab8caa049635886a70127000413f812480d300ec003920500d2002414f8157012604c40f481618a22421a034d2e7000e00ec03481570126055c1da855525ce4fec2be8835111e449436391750e0e12f430a800080d3481426b853706b6055c034883702c2024e201846d23964acc25f809304890586087843f051101a63c8909d235a0e0a003c03b2206001c0be8161006605240038161096e49040b38015240a159c01d815708fe45d48c386c70dc21edc00093af00d204c40d58555091d06ae68b8cb3157e337463b8bc10a0e0b3418e833280d301a42aa91af112e209c9fd857c80d33c540d584d700d216ac15f8321174101a66458cf300d22f520d5ca97154a29b4558806983ee01a20b0c4030c3605841f38448800f00ec2b98007036d03ae2b384030c3606ac075429f9a1e34742b48ab6800f001c0ab82f9081e08e437786c707d24b9c3a5803b053e155424384950962123e2be848f1b6908e632b81571d0613dc11c80c30f1112566828ab3194e124e9cc8d0a890f00ec003829f08fe121c2588492890f055c17c840f0cae117423f83b507d24b9c3a584870dde1b848b08001275e5052243c15722ea13dc25e93d1090d124e13c83cb8cbe3e4a14fc74b240a0a7c004cd1f1966002455f429fa40a055c1f4874b021e12c417c92e70a5a144414f42f98cae159c8b6807f01c6037425f859500550a7e826847f20fe055c7f883b525ce4814207829f0a3e13dc92086e122c2000481e93af0a2a13aa142c2bd177107a66818ab30ad2342a004d3991a55001e01d874b08fe055c1f483b525ce07a42aa800702620f2c2be8397106a3a84447865f0e521b1c8ba84bd0011001e2aa870d02ae0ed4973819704d2137c1c693fb0afa09e491788350cbe223c8e18729050a1b1c76b8ff1209a45d417c8007096612f436287851f9e085c2d888550c4a18f4840447f82ae0ed4381861522ea12f400042858aaa15f491788370a361e4415f8c890a0e2a520f4c03b0e9615cc2a7815707d200cc1da92e702fa48142b3810f087e14dc288829f278e141486c821700021c0c06e847f24a207a49c58284853f055c7f883e900664b9c0cb817d09be413424990850e060a7c83f449385f216343d78006853f413420782f70dde13ec8b090810926125481e851521063eec115829e8b2b030c9c685da82c3100c2b383e902c203744704593a132223c9048f992391019623180648473091411c433986723e9a2c1c17f265115c633d8b5283230c6c0c845379a3e14b615f8c90847308e405e802a8a2b40f417a904c824f0df4015811d024e065201dd2050075144e2ab8d348157100c05544ff871a20d494c883e847f0d8411f44f9a3361dd227bc51f200513b60478174847308e401544eb84562eca271c38d091f0e5c79b447f848a12fc43a807e887f12c42578d32876b10343758504834f0ea40d34299897a140a144c5110afd08f60188288847301bc84f41318962505a044c25d06fa4b9201dc1a9007644ac04481310aae047c0bd823d1a2e12bc2be8835213212a463b847f047233741c88299052908f60d4803b22560224098823d076a123c9fa80d9087d0ed635a84e3096212bc69980970769138e2ab93f50afa036441b84731939123e25782bf191510fe1638ba0847b06a401d912b011204c408f8433047a12c4257840b1a650ed620192b2847b047c23f855727ea15f406988352132423c09c823c8533067c09c80d3047b097433c926f055a0a9440f813382d601fa098cb51091e2d4408f847f058e2bf2044c03b0252))) (q (q (ReplayFast.packedGroup 6 0x142c337803f15d229143198d9b002d117e58b921708be31dc1cc817912e21c2c03e850b263e12d424c8f2d243e25ec41b8fcf0d921b3c312813f027a03541ed8e29151204a49e68c6d0bd30f542654579844e0c9e1168049064e12ac252871717ce31dc9f189710aae134c636832b096231ac075809d08be0f662ab84d3073205e4385850b096a00fc24c897b1f9e18e431b86c90d9e03541ec44ab80922dfa1d3c74105a21ba41d38310864f2dfc19384a589424b42193c32708bf1aec637432797ce1d040208c71061f0c9c98f4041861e0104334805281b712ac06d430d952e3ff4543422d8d760124881822d00fa154c003804902521ad49e68989164631d46479347191205e41c584b5095e15e41868835106e04e40a0813d027e426444783db094a067c64e80d50e1a38b479684cb0fa61774364862507a908b635a863518e908262ab922c82270124881400580c600140c3411182820a52024c0490222044c0d68c4a822706b40898c6d095e0eb463b8209000e08b404e8c5b09c6194a104c3ad18ee15540898c6d095e2f9c91590de822706b40d48a89075a31dc9668c7506da4bec5f3822d00fa316c043c6471c2501261d6845f000e012408881ad196632b491985e919620e5c38689990bce1acc0e78a9b195632a435881770d4e4c7c28584b5095e02cc796849907fe20d441b88390fa6198c33086c70d921b4c08983db0efa11640008c9f099603fc0aa831504120f540438ba48bd306a454d85690ce232a428586591955117e0d6804902220ae45fc4251849609449ec41658ade1eac0b284d4825b20dc98f4049875a06b402440578a1648b2024c1110d3e01240f986b51a5601f435d8d1f09224c7a024c1110d3e0124003809d0d761ad411680570ce2142c31e8cd480af336c68e86d30a16468a024c111009202741cb82b900ae1ad4610405780ae1aec60d40578a164c3424c8e130d8e17a4604404982ae0ed435a86ab023e1ae413f805d057230842b48c190d224c3c0d0845f025a409c02480568d3f06b40d48abf26a2001c55c822d154e384c44b88270d764c7c55b4691848a4c3a340c4b10af119ce257922a8ce31554337c4910af5199e22e83eb21ce475426a86450d25196632b856f02fa0fac324828923aa00cc3784651912620dc709931f18c10fae338845d0a3609fc0d083eb2649183e1628a7a88e701148b3425f906e14aa088c65100fa044415f86b508e61acc3a581cf18a2183c627850b18b2097c95546538da64792328c111057e1ad4325c2c517c518c65418e1314e508fe5729219188d044615f811118ae0b143188be308e60b1c5c7861d00fa48bc2b48c4f071a12c411f8c4d0a1619246284631875a3162239c1a915090446239822d0352001c03e86310222192c54b82c71c522e8441b8ee10a563202325c2c70c963b843288a8715161b4c2588b928ca338a444988371c2614ac62e464b9722297431ed30d1c2504461bb8a95193a0d7c1c682c7173e076477086bb191e1fe425a849902221b4c6334473875a18d431e80131e760d84162847317ca17a436391250c8f463c44944739c2611cc449463d83523cec1d882c526a215a45f5922f096203ac5f44635858a2fca318c6b901a118be2858d4a860f15740a086d3060d18b63a086770d2d18ae0a78fe0891b1234224c6270892162a313c429086a10dc7a245f19e9e49442118f46891b35ac7a642d78be20172092c6550249048616b8121232111862298e3504a505ae1cc9099111e482496c80d302724854961816a87c72ea41668bb082233f2c08883e287db050497a8fa28773122c24683ed08c200aa18cc55d1fb905ae1d183188047173c01141258e960492099c81f02d6159c1dc813280430d2c01041bfa6fe33320dec1bd037e1f4230fcd770e3d14ce30582170a65186633b882d0dca46fa178c6e905e10f9e3aa867907cd16be2ae81790e1a16bc72345fd8bfa3e8a30bc6150ca21a621eec1d921520f7402b46138da60c02308c3712499166e2cd879c8c13034c98c42678636099a2c5d05d20fe10c47a7410384ba0e8c2c5400582060012301d219186517fe1b892ce854b19e41524205840a3eba2fec7a1112e4d0a2cdc791213a166a01bc7410cee00dc88389c08be73e8c60445ef96260adc59245db8da612622ecce1314910c4638383130622187430592668b6f1e4427545b581ce0a9a2d7c4b30fa516b60b3830489a712bc26945a78ce64d122d2c3a32291168605a8a728a5f19cc297431984020c646d8401f8062007a153c679054d046e1b6811a8b370db472c80af23120a1a2cac17724320da43cb458d8dde19aa2c4c0b52835159664e871f17e914de20181a286630cc434945358eae421a297c60d0d2d068e44790990ace40b496c8e2d0a5e068a296c61d047d02b603780ac8a4f149c8ea42678722099a1ffc55307fd06ae32881aa87031cec1c042b18eae0ac228dc7130bdd03161bf80c484331ad410c41e38e76078a03ec00700f90c3e3a0830e838f0d7c0e34517871616ba03cc37700f10ca611b83288a1319c4375840d1e2d13ae449879d1c5a472496c92090d8e197c09c866689b30e6420185672132223c0cf819d01a604e49548ff70cbe4c1c28441438dde050a1eac3d507a61362252cc670b12315a23cc4d30e3e18ec28b8478891f) (ReplayFast.packedGroup 6 0x37e26f821d054206c40d180df07320e442f7408b8c3619e42b380eb0806022ca1140df823e08742b380df244a091c8f340df843a06c408f813301a6037c289840b026104ce33c82a102660ab20d1c61d03be047c12381a283bf077c9c941a38d561ae40fd828a82df34ac2698d16821b155c098832a8177087435a80bb05d20a840b790ad071604347fe81410c32487a0b7c0bb215a16d205dc6b5043a04a408f82a103620fd40d180bb021b129460a40bb843a04a435a811f054206c41fa81a306f205bc05d855703ca04342be84af18662e0c18f822283cb0b1c5c6416f843a1ad4355812907ea047c15081b1034605bc1c585570c3a1ae431b81fb03ca034c9fa819f0f3a1a4c84e863327924fe20f2c21d02521874150837903ca05d412981392202423c14a879d0c4e427422992d1185105be1c582a10aae04a41bc857b2442487c41a80d3027205d40f2816f04820b1c5be4241863e4a2c5c641e58d72169c12181fb046a0ab41a1824105d9068e60d8c091846068c2888c170c36100c0f2824709c9068e2b383911292155c2bd921f12f612647968835107204e4031813b01aa1b1c36886cb0b5e068c2c987fb02ea3aac31283f9183204c40428c1707aa10f2150c37902f60b441d182a08b6b087417481b11846180c1cc84991ffa487c36385b5181102ee912854b269206541a1834b017603040a3927102e918de08f812906f248942a58195017603040a3808d02e9188e2858ffd181d186661d850b1881180e60d850b183917ce9368c228b6b04e480245898be630722a7c4ff26de305228bc3ab0cee1d048de929f0c310fd61fa86830cfa014a253cd110a16343a241c2c51579118e0758d0c86f72d140758b46843b129c10e4277a15a2c4a12dc2c31481087e10f825a846f21346ac8a42843b00a48814205858e0b1452d419b8b125034584416f8aae15ec41f876f058e1be47974137a15a485a086c1371069039e0a08516805306a40b7886b02e200a4964929d01ce15cc94486bb0a9e1ae4355819b03f60434231805d0c161c1c2fb84a280d7413c8158237043a422c035904082df0dec10282d102aa09dc106816e88b7345c7098cd2840b16d41bd90e3040a0d2c0b743dfa63e12d424140a182f215ec41a9099106e0e64796849924124b6426486230bba1b2427483df1f9e028422d45ef99ba480c66b45b994b24864589459b828212c414a44f588ba439a1c1c56708ba0e0a1d4d19f106d0e86210907885431b64150433f867e1c1a14dc52f03420e8414d410d82fa04320b7c3a902fa1b640b744f19abe3ff467b44078e2215b48f540ab8c42094a020c07d015601040b08049002606c48ef8355a5da167c1aa84010a521e7461786f7159d0d565868a530ce62d7a055c041015601240b085290d6a001c97681b1080e0d542aa86730ad22c4223dd09d09d5101e15c8a42877f2b542ab847b186902ae0b08407008201241df86b50362001c35586b90156155c200879d0f2249a430140ab888e159c13f80ab0269133613f814a891711742b384d51062103422fc1a10f11101e02081610092070c00383bf16ca2c242aa83970d6a06c435d8b63149e2d74916930d0a2216445a943bf800e06c435c86bb0d56159c07583bf04fe506499384d5236e10340d0848a82971a5434b860b0341010604e814b02c20124020852908bd0d565bb8b13080e2962193cd2b157e101c6114041857e01045a392171a2e0e5420084470f421334098414b8296027215dc791213a396499a89f68297058415f816102960aec90280eb00fa0c9c2588446864f2acc6868327182d0aee0bd83790a96159c075845d006614e42c1812906aa065427a84f08297027435d804902c2052c90280eb00fa0aec15b852d9616144458342bba59a0e2415b85ef162214b415d44f18182500c8b6414ba59a1aac5a78b49240a159c0758b51242e2d141cb85110af63cb441b865f213a135420681a102962134525414b88ba159c2a5814a80831d04020445f800e2dfa1aac11f06f2152c9128129032a02ec0608147092d0cd60198118864710241aa811882c3012400b8b1502c20cd462583230bfe0f0462c8ffd18910cd60248017162a05841778a850bce129462b432380fa058600b832318ae2f8c0b092fb15090c8e00b833518a60c8c6258be300922c542ab86b318a2142c0d8922d15090cd600b832318962f8c0e18c5902c22a140248017162a0c9e2db921882c3005c0b08323802e192a0b0c1b11895005e024801706de0c8c0b086b5078216e4003807d03620d141c286bb064e0cd422f830d1489117e7148650866b2c946348a970b363e8a193cb23193a319c9a38c8f0da613c200ece290039058619381b108be0cd40b086bb25f62fb20b0c3270362117c19a85570eae18dc5fa8399261a1ca4363866b02c22fa231bc3270362117c97d83348c6b144434043358aae06c43ab8a6f152e0dac1cc832b09a612c45468a8b0c3603ac35d833515224c7c547445f95fe4bec5224327864e117c35a8bf30c6a1aec6474635993a131431a43bf8d560efc7d24635a4321e442ab922d09d64d1a2bcc50b0a2231ea22fc1b10d6a2a52193c6b516450c8e00b8745064508b654a86b3151d005e024822d064e15e422f84a50af20124116832708be2c9400b86bb1639005e2aa836100fa)) (q (ReplayFast.packedGroup 6 0x2aba0edc557095e076a12fc8930f3a20dc0f2857a84af0b3419b8fa2807f2204121803e849f0e646858d070576224c3ce88371c5a0674273857a82a734ac68681531a490076386850f003905660ac81748487426444781e588824b620ded36f17ed039e18d80e6826346b4540411394964d845a44027875a009a032c573095e19fa020ca9d24322fea013c1ad022601940208027013a15ac0ab919d253a0ecc0de84b1095e04c41628c24837b1b1c0f291e480cb06b4020809d253a019461182bf17e90196089817d004e010404e84b70ad6055c280919d0bee019494e81a9037a48643cc888d04860c9c15f856484870b1468b41bd85722a5a032c06505f1044e020802702fa1024197404183520102050c12b0a8e137435b89288083009c0028041014206f412084af096229e45fe8c25048606b40894243805204bc6064241895e30d20dec0a1008206f490c84af058a1e3c0d6888f08b6499415c8c6c837b06b402080a1037a009c00284af026a2a7c55a8029155604be0aa8db902420374071812f04f506f62578ad4814306b405081bd0082154c10e8027000a0904089867b0052303416382bf17064f045f5424197fa15a43598c04843b001461a8c0703b7196c2be40a1837a2a0c0d6800514e229d40148a7301424d420dec553245606b40208553004e1acc24184d3058a2ad2020c027037a010410e84b1035a090435981da8483192460b9289057e2fa20edc17d03b630a2111cc470c9230aa10ec1ad0aa615f441b909d037a009c00286b3079a1c742a9857d106a223c6238c211c262e4c15f8c15058e1b1c5f9815523fa2e2a020c1bd004e05f454180410962076c53b4041804e0104359922f150107ce2a9850f1e6615da0dec1ad037a07cc16284b1004e1acc97d817d03b6342a0f9c4b1004e0b140be8ab303b715bc22e851b07d6127c23a81da837b154c19580270d66154c915848282a70aec12f4113800a306433d8bf88147025c310824f0f6e113a02bcc19277231b2013c1a9075a009a020c1ad14e9009e0208057004e06b405181130aaa054c60d8c6f243248ac1cb878f0962223c2c88d048227044c68f40a3a53a009e02b8041014606f40d6804906ca347c6378c1b24661c341cb82572432009c3c782cb059a223c66a872902aa0e9489c41bd8146015c02081ad000a347c655867b2512343a051c041076202740518153858a0afc5f6411398760adc64840a38082001405182c517fe00a49328c0e81470b1461d40578082015c0d68ab680af183c020c0410146044c2aa805726c24e643c78791111e20dc98f857b0afa14440de832f035a055c0a984030b2214140f2c6ef09c5054e0d6856b0262054c68541bda53a0cba02bc11300ae4a7402440578aaa06b4002809d00ae2fe2089c113035a07ca089d29d000a06f43c88837263e0cba051c04102ee0ec41af811300924d8408a878f0f261e4444787c30fba20dc0dc931f013a055c853870d0aaa0e3489280c70d8e17748ba84b30fa618940f283a506260b2c3e880a30526199442f875f04d60b9a0f2c2c5057e2f92089c04124ca0ec40898005263e20d441b888f0f224d840de8e13058a2fda0ded3612432301a020c041035a4d420a9c74b02a5047e56580eb15a901060d6804102274a7404e4041835a4c7c41a888f24ca18c4162804081434f041024041957e384c55340299c26424c0dc40058052001408f40298d760b7401480410226142c35a80a1000a01245b481b125f62942089c1b105ba00a402085530af620dc84e86b5014200140248d59245a295a050c00505ba00a40248b7f000a0b74014804906de02849678b128143001416e80290082012435d81b11616290c28586710d6a2c4200bc2fb0f390016050800505ba1ad40148041002e06f435d811283bf34ac7fe8cda8227137c93d879d213a0adc6ac92e081430b740148041037a001426f80170d760afc30140058362001200ec03f0c720282002c00505ba00a415c8016800b00a400283a705ba00a4002801d022506f616e80290902005a00ec6b505ba00a402084df0d7606f46df931f0c3230e400e8a7a837b0e6c1688835106e44f46238e291505001635a82dd0052005c1ca80410aa6137c0de86bb25da077c2858603187229ec1ae800525a1077e1ca81790aa625ec90f80d302823054607870b096a15b433a848f1f9d06f616e8029002e010435d81bd090104ce0998cd4837b137c3118618834714a461641378f3649ea08fc2dd005212aa06fc2bb106d02ee52181b116090016440888b21321db40ce90990e1605e40cf81bd000900a635d802881172d045bb8e1316dd00a605d82c5017600a4045821d0d6a0a845888b0b1606037c174931f106a223c709827681bf0a8458183f51626088c18f8ae70c6e4ff491740bb8052022c10e86b5054206c45828b49166e2d3c05d80df16964c7c41a888f1c2642b45a840df811600a410e86b503622d3c582813701be134c5a340bb82520de410190ad242e134c5a3854b032a030408f830f1695022e10e81b105421ad404582e9017642b4162813319b633544d78cdd06d60f62099c3911ffa05041dd8d1e811708740d1808b01bf0a8408f812906f248942a59349032a0d0c1a580c102b6500c96981748117087405d80df034604a41bc81330116034c9fa82c12305) (q (ReplayFast.packedGroup 6 0x20d42948c75237a05ac0b7401d829e027c00b802f004e154c359874b003a02d401e84af0a5215f463788352562347c9b78132807b053c0ea860b0ba63934319874b0aa60014011931f0a1612d406d883707b6133c815908b007a413a00ecb49095e142c8434017805e01840138b47018e345402b8cd3002e05743778eab0219005e0178061004e2d1c063805719a6155c68a800519520d8c0a78d11056e343c09582ff02de00746818017027205d408b809703d6034c0338bb6822f0e644bd84e71c89005e1cc8557002e0672085c5570655015e2ab8d150e1600146548057013a48140b7810d09b222042864057859a0e440bc8fa31ffa1e7468b90ad00ad031e0178061029e031c66986b304c200bc0308d11004e2d1c68784a7263e120441a8c6d25624dbc68b40c7829e01840178027168e027c7d19099106a1acc98f8d0e805f042c2ab82c500c200bc063834d058a042c002802f22de01840638117037a0e2c2ab8835106e20fc84c909d0ede423c0cf89570272034c19081a3235a30520dec557055206e20d1d1ad171614a49c08bf2822f00148b78557095e14a42be93f502c20b1c069867916f642b490a8c0709fe2fda063c00517fa1344619402f829e00bc04fc261013900be35980c706b6042c2ab80e7037a0b14030814f013e00bc0d18c0f058e0bc45f6402f818e0d6c0858557037a00140a78023071605e4285931f096a00bc41a883707b61d2c8158efb05c211a41ff409f86b6155c07384af0afa4fd441a883f01a642643b7908f12ae04e4190809f0346303c5c2938117d9027e2ab84af0afa20d484c908f027a0d6c41f876f12ae4fd40028023071605e428584b50e960ffc1ef82e105be045c1e88e490fa225447e7809f0c520a4410f41bd837a09ec04e41bd858a01840858557018e0d6c15f8beb256230d40738c0d26de20d498f86b31859031e085838b0aae0b14030814f000a2ff4257852927ea15f40b080d3106a4ac484c888f180e423c06391250272197c36381bd013a016e02d81d4837b042c2ab800500c20b145fe84af0afa20d484c908f0a5205849588c07028206f2085c2c5004e0ab42aa855302162c4a156c2c500c2009c58484af000a2c042be883f0ede06e415f8b0315fe0ab48de8b12855b0e348f282ad04f10aa63f08827069909ee130814e84ef155413b4263a6de22020e2c74b03aa182c37687068103333c0738d0080c3020408581c500c209ec610800517f2009c5828081029e0adc60d844b05fe305c2cd8c08838b02040a7854b02f6009c131814f010207140308027013a0aa4225852b06124b52154c54b02f615b420383530cea1d04856838f0e5d0716040814f0a9605ec01381c504c7101c33a84bd215a122a0e2c8352132020404e8553038a0d4c069819f070a4b520e2c14f0102071441b909d00c2009c0028b29169e0d8c38e408180c200140408bf904c6220413d828ba35a3082131c061004e02045828c230732485c0a79099111e10040cf92d923922f9c06981390cbe164c15484a305aa17ca040c28b000a009c0a78061242e09ec04082630afa12c423180eb1a16329c23d91ac85170014013814f00c2485c13d808104c6027414582cb01390a2e22582ed0afa15ec25882430516342a176cd0d05a312c42be42cb829e0184002802704f6020498f921704c6347c68e857b04860a2e4408d5884c7119c5948b4f0afa12c45a2844b16920adc1bd809c8103485c2338835106e426444782630e1a0a2c0bc840124124b6471691c901a6035432f85dd05421eec27480808543189433287b910cd0a2e41b909d1ab22d3a131c837213a3564695418184024842040cfa501390186030814f05420b1400286b304c6060417f84a5010230141658c148303098c1c5855700c2060441a426385420b140a7817b004e098c2048b0d0aa615ec28782d084c70b1401382a100c20014580883f0ede06e417f8b0280c3098c0a782a1058a0014359916f05da0e2c15f844b094a301403087db076e0c8415086b3058a00146028bf318522e2c0dc84b1182a15fc100850f0b860272030c14f058a0a8413186b305da0afc0bd806105150bb60138b130aaa15f425882d188962c1a156c6c70cbe12e432742a1829e009c150854b02f60ab2150c027058a098c1508557000a09ec15f857d096218fc3ce909d058e0b449e48633235a0bb2178d0bd17090bb60b08bfb0c361812168cc2917160b0630d82c085432c2c589931f1bc20274075852c84c70b140a78027000a20d441b9099213a098c254827b22de1c7441a800522de311c2a78bf284c720dc84e8005160246b42c38b108103155c1c5819f01a6423c09c82bf0a9605ec04085bf013a3e8c2b684070a36098c63386b705e1098e34285268103155c15f8081013a480c1508c8f0c6a31fa040cfa3263e33dc8de8c8e80c342647d185570716067c069908f0272223c0a7817b00c215fc258844b1a8e020467340618256143c0f28d47193a018413184ec859742643ed81b88217481404e40818066155c84c888f0216067c06380810c110b0604b8460856f113498f42ad880e481485683530e824f548e2887c854305ec2a58407097a15b4388845d0b061b9c1a78eaa8517102404e427b8b0e053a13bc38d005d032e1f580cb1061053e01391028243053c090426ba35a) (ReplayFast.packedGroup 6 0x1c40124041800a005c00e81b10d661d5c03382c314d5009600b92ed004a00141608057004e005c0d8825b008208dc445876d2431015e00e8025002e00143a9854523a21ab40d2860d00ae4cdc04b85fb05b6094a02bc0170362009c8ef940d019a1d4c02b800503da3dd40e58a4115fa19ec5794025802e0184012801d000a1d5c033c61d0e0e400435b92110bf2181c02e4061a5da005a012c027003a1acc020802505862bc2012c0170362009c012888b046d01061618afa804b005c0d880270eda209c01282d0805b0c8c00940258aaa16e200ec017003a00949768c3b005a009400e8041004e2c2c1648c388083007401380251616155c0028bff002e477c61684af0afa20dc3c881b10a0e29ea016c1b114f5009600e8017005a01040d8801700ce0094288850b0026070c030807f150229dc03491ac80ff4d849cc878f0a6e30a2030ca832732311a012c0670aae005c030857b260220dc1ac909d004a04c2033c557002e00146028a7106da49a42548161073a4c0419e80670c6a4c7c7148bfb18024bb407584eb00c5019e41a88371bd24274603871b0c66145a020c017036200740168067008101ae257922880cf0074016801723be0dd42ab930100c21444285806700c601ac03f93610cf61e3c29b8c2480ff29e42948a6e80d729f433d8c2e80cf0074016801706ea4c04030850b23be009c0e1835517dd018e5418241043901862ab857b106e1e449b0848114dd010600b91df06ea00145fe9301013d00f61b28024805b007400b81b1004e005c3ab80051602290c9cc8b1123be03340cd80411611007600b81b1003a005c013802d00c2155c01e921924561e3c258888f25f64bb469c8d5f259619aa01ecad9007a4bb456d403d86d6042c258803d1585018652892fb16d100f633586c7007900b600e8017004e001438b837523be4c04016855700c24864915878f095e42642548c8280c32b34294822c805b2cbc5288b5d0cf64bb45b5401d802e06c400e801700ce1d5c002861b0a2a173c2e3866b0d8e104c1d88027005a0dac38e8881110e222c447880d0eda018400981c301d6033490c80630aae38b4269811e80c750348998a4e80c3142c25a904f211640ac19484ce805b007400b80670eae001430d85150b9e17342e385b10cd61b1c01380630026070c2c6807f018e03ac9dd80cd002e070c20980a300d60c2c05880611ef23e340168f7e818f295c5bb80eb0cf62d8a03fcb331546333c1a0921880c7019c2a9850b00c501a629b888080cf005c0d8801d00d2019c00b91df019a1d4c335861b0d8e01fc05881151ed205cc222407f802e0dd498091df25da01ae03f80d90a5201aa03fca8d152e12bc98a406b9c8a0efa034c01d004e005c8ef80cd0ea601a428580170ea6477c0668027281a37340338375000a19ac30d93011efe1a6c7c6806b0386163437581a523c23e3c28f851d00fe4cdc7bc81ed04563dd45208aed15fa2bcc1378393043501ae00b802706aa2c7a034d40d1f15019e00b91df0ea6009c02b801706ea019c285801723be0dd401380050cd64c04363869b0d6205841aa838101b214a47228cc280cf1204980816080af0334002940d165a01062578f88804b045402b401d802e06c4013801d0a22142c00b80050eae009400981c3021e03cc02080672132223c96c8e2d02721b1c38386150d8a1a7427e40678f1e22049b080688083001454e8041197615a43c785670b2632d2012c017000a009c00e851106ea477c9268067038601ac2ab80c701b600945458135088d036e565843f2455031e65a809f8a520582035ca4d165615c45ad4067804e142c00b83550af100962db9360803b005c0d88017004e00940338013038601ac1b4809f26c204543c88057106e149400e409f800a082432e8b3480d7005c3ab802500ce004c82781c30762009c002809f018e155c2bd8835106e1e4484e91ad047e120454a806b251605ac135406b94d607b403540c7a18211bc52b409f95462a7452380718962042a035c1cb2055019e012855300c748b498f8837213a1e4441a9099004e00142f58fa300c60adc1358481152a46f49b7823e80c74c7c41a90991f462a8c4598a9906d612041ec8161237a2a92012c0170eae0dd48ef924d019a00947c580670162018a033c7570c3a1c1c80082750dd606948464063819a3e2c8278027000a07b418593692082018c0338a4123060bd2012c01706ea49348ef802700d600949b08791106e15ec0f1859e804b005c1ba924d0eae0ec40138fd1004a167c2bd8835111e01c4240830d152101c686085d914a501ae00b8027000a058403583550aa648b2035ca470a522a7a033c5a11555018e035927e80c301849cc82a280c3155c2e2405b94a6142c52840578aae0ea42bd403d83de1c72017c0d30cbe451200eca4d00e22d6200bc02f00c2009c002801718322c145fc8557095e15f441b909d051600bc0138017160a155c0308c19095e15f441a90990a522f9c0a792b118460e6475091e525b248249b7865f0d8e04e4069805b0b11005e00b801d095e02d423c401d803a005c0178061004e00145a78cb113c6155c1b184af0a5215f463a8835106e42643e082c3177e00f466d83911f460a54289809d00c604ec06a920302de47940a2928b0da21b2c12c80e105c500f62ab84af0afa))))) (q (q (q (ReplayFast.packedGroup 6 0x1fc25782bf016615f45a888370b7a1d4c3c88b6b0316142c28c8b3507a208a45ad407196520adc5a44041808200f4002807d00e20afc002837d01d602bc09581b1026a0e5c5a384af0f4a3a848f288390da61df459b80ff024202140b94071811e001403e92db000a1554386809f057e06c498f8837213a142c25a8b470e3a1c64038832d08d5027e1cb8b5d095e47943698b3d057e0f045a4408f813e06c4359808e813f0014003807f0bce022e04f8835111e022c05dc3c1011f0afc5a74041830600f403f82bf218100f604780bb000a01f401e81610082031c1b3918f0145031e7fe8a9518ce0bbc1e08c74808300142ab807f152e3274067836d00d2322c1588067190100f6002800700fa023c05d803d0aae05e4254852901b21e7484c88350a5601043868ffd1c8a031c15f848109c21eec22a8e290296195c8738aa907822aca0a5c52909521e74002807d01b2391471482bf0d8e426441a852b158219ac55a40c7800a031c32b84f50aae2b2467382ef0782093a063ccf115a60f041778d14808312a484c88350a561e74294800500fe052c02086570576031a020c4a90f3a427403f884d0081052e03f8d571a8e195c27a40a38aae097a047c0bb007a028c0b085470aae001409a812b00fa0df40ca80b902963ff40d0844d0f4a15f462f8121023a056404793ea8343151c002837d0256065409a81b1191231d463387a5024220d408e82c70376081c5cf414b80fe06c464e84a518ed04c604681588147028c00281b1007a17442548529029642647fe88350a560afc1be80eb017204ac66981311a0505ce0ac811c82630484098414b8a5201fc15f8d16826304740478158819f01fc54b82ef18ed02ee359803c814704c4174403d8342052c06780a3007a2a3c64782ef0176001403e83711ffa002c630403d823e058401e816e814701fc0518a96819f06840a5848102e614a422384b109521e743c881a30f42225c2ab83950e560364722865f0d8e06f400286570386033c15f84a90f3a42744268ab683872b6469c82ef0cd634720d1c07f15b6352c69d82ef2432347c1588c3a82e7142c08f414b8342052c0988013034606f401281b1034605cc63784a5191d05ce0b083990e1a155c0bc8173096a142c15b8fcf12f6487c24c8f2d18ea189409e86cf0d92010a0dec13100263ff42ab84a90a52120484c80050a1620d467582bf078205120d1c07f0346058464e82b71921068e03f85290c5e12020d0c19f000a15cc35a874b022e06da0cfc5e70009066e15f8b5082e70e64386855702f2142c25a849912f63cb47e786cf01aa0a820b7c161152a0adc547404381aa035c3d2883707321c340bc835b04ee132407680f11f8a217c1e383cf0ebe0f5c0e8876705be010a0b5c37d07c1059634283ab2571053e5258529156900f6285803c82974b6c00241458262027498f857d095e343a096c791025904ee553850719a504d62e880048263001c002411f80fa001208dc61d0e0e400435b82fd03f104662a4856f266607f208bc6a70d6219549d48345003a09fc94f41058e0e484497892ef020a0bac0ba410da5e21c1a085c29d01b5040e0eb870681e7190c117820f060903ae2a3925a81c305e412b40db859a0e441f640c789ea2b2a05dc161273231ba051c16119224e6464e409f96d24c7c5b7407f844e0012038c50b07bd01962a183b8802f15bc00b4063a5120592030c5570631015e0bf8102807f058462a402584d20092016c34b05b100761bf93a2802f05f43784005804a005c01381b1005a007402b8061007e155c002811b2132223c426888b213a209c2bd92ed00c613ac0324069895e15f441b8791238100160128017004e06c40168057007e155c00e8061000a29c41b384af23ed00fe976803e80c300145408b1103b6301202bc057004a00b40138b090aae00746198017036229e430d866b0d8e21344409099111e10047168beb0c5a018a02bc025005a009c5848557003a30cc00b81b114f2015c248857c80af12bc2588c24803b1acc00e403f800a2c045218b090cf62c4a016c01d00c200b400b92ed00d2155c0308057007e0074012800500e2074c0578649044630140c4878f0f22090c89840718aae30ac61480df0af60aec449879d03c901a60308057007e00740138025162219245834057882600cc00b801d0d660464009850f096214d201fc017003a06c401280610762009c05d8057150600fc009921b066900fe0128017003a06c40308a8100ae2a0c0028a7106ce0ec401380bb00d229dc27a803f0e3901a6012801703620014538836700cf12c40f94061a3be005a020cad50a522a5a012c06125f6005c9768017008219ac363801d0d521d5c03086b3004a155c90c922b0f1e12bc84c888f095238b464e829b1aad018600b801d0d66010401281b10cd61adc35486c725da1d5c2ab806109a635644409099111e12a47168a9705362b52030c75715ca38b4722889701b2209c54a87a503f6052c56940578e8a09f201fc633007d010602b80250082005c00e86b325f60182032c1e5002501862ab9219245648b43c7806525da0c8c6a382430025015e0128557093a010602b8017003a06c402080250aae134c56080050eae018430e87072002484435b85f91ab2068444081f9213212a4545406183620b0c53040578082) (ReplayFast.packedGroup 6 0x9615f80078362001a00fc1070429001e00281b31a4e31cc2a6874b0bc64cba002c005000e0094002800725ce007a012c3712601007e00f9102802f05ec33c8016803f001c0028025007a00e400f80050352047c0cf80430062012425784b1165a2d4c77082c727e101261c68553000e09748f2857d0da620dc5938b41213a4f24163863307ca2bb2018c043003e0e340038005035209741be8031165a12bc1638ea127662baa018c17b0061010e00f811f000a06a40cf802900922d042028b3a803f00140d4811f003e010c0d88135225601c45a7403182523f2c01885a4808706a408f8057036201fc5a3886522221e9200fc005000e1224003800503520df40bd86110aea03145a385cf017212bc00f811f0aa606a403f857d106a223c0d88864807b009400380050352047c03f803d16ca04d4895848916d62cd415b8b76807b009408f8553035201fc257857d106e42740d88b51007a4b445bb403d80fe009400380050352047c2a984af0afa06c45a8883f0ede0df40bd8575018a173c05c82c7003e2bf45a184ef03722cd2012c007000a00e40bc811f0aa6001c012828d00fe00f438683991ffa028c1ed805700b6067c02e827917264fd42be80430bba1b2406a88352132090c96c813d09d21f4c31282a10cca217c167875f0fa20d8465189c30d760f3c27883d3099501760cf805b00ae047c01e80a3213a3ff425792d119e1010e08f8ffd0e1a05e42a98025000e0a3413c8b9327ea15f42ee86c9106a113484c824319e24b6409e84e9008618943e9405b80ae001408f803d01460f6c1cc8ffd0e1a05e42a9807f0bce06c44d78cd303be12bc3d2851323ca3a8441a844d01ae035436786c92132090c64f92d9027a13a435d87d3026618942f44057800a012602080068023049c00880ac807b001c002825d023e01fc01e819f0082012402b8141052a12bc21f82c719863b845ea405780fe3404652836109421c6c31982c707ca2eca024c007000a00f40cf8041023e154c03f82dd06b61294040404186fa05ec020401f84ba0e8c1f781fb003d00f6002837d02f6001c01e8041886619e400f403d823e06c403f8d1719ba12bc088401f84ba0e8c1f790b9041a007c10b8282804f10cc2a6825d06fa05ec1d1805707de070409381fb0416039415940178ace3e940728016800f047c033855300ba00f42b7817d00c601a4013805b000e00f402480410cf631b464480290922317c295812f18f10106020800715122a342028a9480d30174020803d0ade001c0be807f193a2a5c002806900b6322a031c6b300bb047c01e81ad008201f40028553007a15bc0038049024a05bc33d806b18de323c64180290bc24c34630865f235e0e940aa84d509b61b1c2fa83150bf601740d5806280fb001c01e804900fe32440358a96802f13542a5845d092a160c2068539018212f422f400780ce0afc0208005007a15bc0be808500b601040428007002e00f4024800500fa0adc1cb8555156e1134295857d1a0a186c04583c31125022e1e5872a810b001c00b803d0092001403e82b700fe0214045867b089a14ac681812f261a116a045c03d0092005c0038367156a3ccc3d240859a1e19ec55b4017857e021422e800500fa00f42b7804902fa093432b8abd00d634741f590e7002d021615f8007007a0124042808b0cf61acc68a408b8d662af2042c03d0092001c002807d072e15540a28835106e223c3c887291c261b1c09d83a51b7205542fa80e30c560c5412282af0426165c042867b26c2343a042cabd0caa1d2c049405b8cae0fac27a801785124c3c0198016800f00f40d682bf007a0124042800500fa0adc003805b0e2e010403f8abf1a3e195c03f84f502a5021602d82bf007a06b4002803d00fe0934695405b857e016a035c12d26c1016e020805a80cf06b401e405b800a01f42a9803d009206b403f8abf1ff2345c0358188808306a401ec041007a016c591807f164a0584002807d056e2c740338a450cf62c6c06f8005007a01040b0807f164a019c522867b1636195c02d8b2300fa0adc58e852b09ea2c62033c03d0082016c5918161000a01f415b8b1d00fe2c940d8813508e22c5a02dc005007a010403f8b2502c2179c0e78a450cf62c6a020c041007a001403e808500ce016c0458657011e195c7f387570d321aec8b4931326e5023e04f82bf057613d441b852b1689022e1cb800500fa022c1e0808f0ad22cec70986d311260f0c8f2408f949e292425786528117022c2b482bf168d022e15f814e80b70e5c002807d000e023c32b808b06e20ac41e08757077a0d1414380af00b639643c78791111e20dc709852b263e338202dc05b0bb62922045c2bf16924c7c0458836813f0afc525408f8aa6027c41a8837111e384c15f808b07822cec0348a48811738a45254067810a001403e8553008200f403f8a5906da01a45b282bf16a20ac40338b5a810b00140038041007a021404580050cae01f42b986b309ea2d64258850f2212421a045c07f039e022a042c005010a010401e808f0d66295c5b1867b0d762cca047c03d00820014042807d013e20d44478e13011e1ad405d8b40811f001404783c10eae045c5a0408f811e0afc594409f8f4a4c7c5ae408f906e1e4415f8112810b01f4020803d00fe29645bb808516ca477c0cd40858aa6)) (q (ReplayFast.packedGroup 6 0x44e0028b3e82230014598410b800a2d32084c0051a4d041e0028d128203001468440ff800a300a07cc005197d03ae0028cae81cf001466540e5800a3332070c0051825037e0028c4281b7001458740d7800a30c206ac005186d033e0028ba8818f00145ce40c5800a2e22060c00515f102fe0028bdc8177001453f40b9800a2aea056c00515c502ae0028ac68153001456840a3800a2a82050c00515ad027e0028bde812f00145344093800a2f42047c005179102360028c86811700145494089800a31ca043c00516e502160028d42810700146944081800a2dd203fc0051aa901f60028d6680ef001464d4071800a3112035c0051a8901a60028d2e80cf001465c4063800a31f202fc005184d0176052938a80b719e49cf4059871a16a202bd357238100de002803700210126369839501c2042c2fe4047800a304c3698c3c808318740824031800a2b1c9cc8d36802f06cc018800705d2004400b801a8063001c174817b0062151c14b85ac806300140208047036600440188c1f1a3634246938d13016a18ec38f8807254100c602381a90366001c1748011006200140244031a40a00c43ee909d000a0b1402b4031800a0b1415f8c0318862fc40dc80311825010602381a90366004400382e9000a010460f8b4d1a4e344c38f8881057231cc90185371a51010620180412565015e60191ad1885011e003826105d1010604b803d800a455a01cc48d089200e42c5842d20c900e621c8058803f00146d4401b800a465a008c1b1000e0ba41be817b0022006c00f82f7215e1dec0c980bf0172051c2b3824728124a3a00fc01b002206cc00382e906fa01dc00f8039007a054408e816b050218cc00281c9048e0abc9ad8041058e00145ee8ba907c60d842434041800a32bc6938cd906ce0b34243403d800e0ba403b84f7007900e61be815d02c60e8c07c85f50441007e00382e9002201dc084801b802206a41be800705d205eca0c93d500361b9c37783af05ee007c0ad92f322ca08f4179401f800a001c174801b0dde06cc008885b0dce05ec1be81a927aa0ebc0a1847f26b6185496d94190072007c1f8931702ea063c01684652812131c742402d800a342415f8c7c803f11b420192b30f4e135a00dc01103524f5400382e906fa05ec27d80770152011c00d815d02da0ebc0ca852322420d5a00dc56706fa05ec28284f7076a140c24d81950a6212f400f81e926d100461be800705d2004437786e105ee006c020825d215e05ac14180bf031a05448ed8343005a017c11a4041800a006c008800705d21bbc8b081b30dc21bac000847f21d9006e00382e900220bdc1be815b003642bc0c689dd02e9006e00382e9081e0014008817b06fa006c00382e9008e1bbc0d483af0286056c0d98041011a43b2020c0830d9a0842008c00705d20104008817102a2047407b40118ace0042020c00700820ba2023c007240a0ba2020c15b092d0046281922309ee12fc008403d88663a0c0934039876613e2003c005000e00de0d98046804f18749089001067d001e0d980068047158429c4007800a008c00381a91662009c6508ffd215a3332013c005035246f40d88b31199a32bc811800527424072011c1b1000a00f40138023000e00dc0d48039009200140038023004e00f401b8039008100de01b8057215a06a40028b3f161e2d8430f8b7480af0014020c3670ab6016a01bc005035200dc0208b7500522cfa020c00506ce156c07382c717620014044861d040600dc2ad836701ce33fc67789bd0352469c1be8679086600ac080804119ea03ac25d80a1012e0cc405540418ab605e438584b5235a22044439099111e090c3e9880d033a46bc265845908ae04fc36786c907a900f600280070352009c020803d00930b14587403da37a19e41628005188a0b1c0c28b8880630b140028c4504c646b2013c0050062001c01381a9169a001466c82cd0cf242b4694800522ba0c1c9ad81f50c3a09443494031800a009c60f8007000a0b0c01e8bbc804f00140118007006e34a40138cd906ce021a013c041000d008e0028007004e00c4011804919fa184c95e4049800a1fb401ed37d0402180415240238062009c00381c5009206a401181d50c1601743278005007a015a02ec60b1f35016e0738057858a304a024c219000d00c60d48030807b001436985b301b64d6c0fa824a806300140188cd9169a3ff40134031800a07146934027800a001c01880271ace4af4002835b0ab646f40738cfc804f06a4002800725620d6c5ba855b004e039c67f4027800a4ac495186b1004d00c60028d27256234a2003c1b3000a001c01881b1000a001c02380208063011c01f4025800a011a010c005057e32ba003c1a903660014003803d0049001e0d980050092001c012802119363ff46329181000a0ec401890ec804300141d882ff0e82319418086c7241e43b2003c1b3000a00941c5855b02f2001c3858049130a323425a8057193608948d682c518ca22044438bf12132223c3e98243101a0084810819d239238b4265901701ae035409e86250d9e1b241ea8c8680af001c0128049000a1d0411292dd18c9012615f80248087077428a403d857e2c82012c1b3036200140038025169900c61be80eb02560484098811c804b001463981372359001e0d98005004a001c64c85e72301) (q (ReplayFast.packedGroup 6 0x172c00e80470c3a43bc09240478e961a6438b85cb003a43bc32a8047003501260c38094808f1ac41fd40438366004e05581b51566004c5648751008d004e0098ab3036a02aa01fc30906e5004e14f801315960ad405540138156004c15f8a8b058e298401f82c500224e8453b403f8e2e428c94d4013835e2932008c01119a206d40a340118026004467380491672010c0a3803f064a33a2009c01319bd01260d781468087010c554403f807e051a009c1470366004a021c1b3028d00fe15a82bf18b9004e55481470022339c9ac82c70c66110c5d64011828e1d441628c0a80131d5c97680110086009400483711fa200740d69301275201dc0b08345070a00fc2ae810d0d8e1adc0099169067202bc0278e59034607c2009c7170cae0bdc04680570025010e1b88fd126020542008c00906e23f4400e81ad25da0044089813f221611dc9d4879d0092052a008d2ed004a00241b88fd1003a06b49d4801100860444072910b02521e74024c7791b01010e1a283711fa20a3400e800906da00940d6861d008602040828127270e3e8c098879d021a4274800871b258e18cc94f40438c3a0d141b88fd1003a00241b680250e2e1c2c0d6803f021a400435b83330026012408b4011835a0dc47e892ed003a00241b680250e2e1c2c15e80c1019e027c02493a9007e11dc0098347069205240494009804a002400892ed015900261b88fd1003a1c2c0d68025002204740a780a306ce4c049d4808b068a442c024879d025a1f0484e804301420024086404381460d9c38b84c5276e18cc8b481c905c60c7404b861d008500fe1b88fd1003a06b4012813b01ce044498093a9022a00fa09dc1ad06e23f4400e813b26024ea409a8115868a04f41e240e786e23f4400e836d035a4d8407381150f1e1e4c31990990f864c048b481c905ce0b34089910b02a104f61b88fd1003a06b43198657004a04a4073813b08ee04f2094c11108ee03e208bc01d0c3a4004963929f07d218cc9ac8116821b1c1c354861d0a6500260b38008820b1874800870702520432073d361216e4eda01ec33d06760e742ae83992132223c0ce92090272034c18992c322890076073803d004a04141bf81430ea6491c00e414381ce00f4092c105043205aa091c12301d60d7c051412386b60d9405c4105803e0dd49808156812306c400b403d81ce00f408281a902fa024201ec03d020b039c091875301de009430e8125020904ce06d82b902c1048e0918261036d048e04e8007036d00f607381ad000202740038123007a04ca023c2c5017500f601281ad00021acc06e8da7004a04940af803d06361e3c3e282c5003601c402383028247039c0d68001013a001c6d38145020e02e4041819b02461e3a099c2c5057e02ec10c808a81cf068407381ad0213042409982bf02b504ce08480e725ce0b1406f40e7804a021c0ca861d004a1d5c0d580e7021a1c1c80081050253077419940e78356009407387570362054c1b2861d028604a47d193870f3a04cc3c886b7142a1c1c800810502b217fc96383e883571d5c0a18391004a435c3d880270eae009486b807d0aba1ec406f81b102a6187438390010d8e00549e7921903474a7c3c7865f111e1cb20d0c0bf034606843ab839d27520b0c06f41a3817e0af40ad41a1858e04220afc0eb058a03fa01ec145058a038200fc03d003d02a60af80a901ad067e01281948337009428380ea826f009409b4195802e06da05ac195033e066c0d08f48804714f422e8022815302d405880a8830f09a40af80b1158105a629d8fe88043008401f40e381c6041a0afc0b3016a02ea0abc10b02c60b0c063410b8572042a08cc70d0e1601f2037c1d90506366c9a6806e81c70afc04640dd86be4aac0c380f9022a04f2048c24d0231015608380f90636052a000c1af004a06a40ab929d00020e940b486ef04724da42ea858f01ba038c3a5861d02be00c402a8091007100060d78157076a4a740d6856b0346467437086b7000104de07580b9026e4e6408441a383461d2c0d7802502ae0ed494e81ad0ad605f437f870509ee488c6b885cf267605aa0d1c1af253a06b40d1861d02d5068e0d78157076a4a740d6900103460694358827f0d1d068e38380250a2a173c978816a8003000400d41a1833e107c7a9419f832a066c21a841d1e95066e21c8437074106562f89251087610948384193871a071a0afc15f1fc200aa0c7c05107f902ee05d818f14ea08141fb9350831f06d405d418d8a7a0a3c72a418b8e4240443c04155a6ce38b2095c53d1e49042e15e80c481130f04359810905fe020c09085d50256001c044810b074a05549328271055e05aa085c0b906da042c904879d0f22285472c88d1020d02260698db902160364044825d0746481a0c4c2f70532085a018c0850062019a002c005037d05ee00283e282eb00141724173800a175a0b7c005277905b6002938882d700148764163800a2fc20b0c0051641056e0028c9882b300146a94153800a2b820a8c00518c9053e0028aac829700146774147800a33920a2c00519b1050e0028cfc827f001467f413d800a352209dc00516cd04de0028d1a826b00146464133800a356a098c0051ab904be0028d3c825b001456e412b800a3482094c0051ac1049e0028d62823f00145ab411d800a295208bc00516c1) (ReplayFast.packedGroup 6 0x16cc8b98175002a035201bc16f0e16009416180b102f60122017c0bb0586025a013c01f26020cf41ce800903620074082870b0eae05e4012861d215a1c1c013816f0d8e00dc05d80a3029e02b4166855d007e00bc84e871a805f1574449879d0e5a00bc904403f8c6609b401f87670cbe224c396403782de00743858025006e0394038813f01620b34024c1071ae500de012855d008600dc07680a9241201243ce80d50f224d8407f4037806e3962021c0b1243200de6b9878f0c66223c960803e805b009400f80090002036c0b081110586030407781b1010e047438580b1215a00a404081131ae60b341c981068023007c0048001051a04cc15c80370f3a00b40084037a216043a016c2b9003e002401280ff06ca042c3c89361142a035406b861d0eae400435b84cc8053187402d81808043037c15c82c302b603bc043807d23e602fa003c00705d1007e000819e8037158400d90110f19006e2b0916d0bca450a002c101057e0b1c5cc4001835e06b4002801b02d6000497480d10eee11fa000c0470232001400d8037003e0afc04180010cae011c01681368003001400d8037057e02e40bb80250042048c07180430f1e223c000809d0052051489f8293268500a601b8047011204da00fc005003600940108037008e022c0ad9399026a007c07192770085007e32b802c800b06bc0d6801f01d60b140d6802501224a2400292e70175001601293c1008e04240028055016649243cc888d25a100160128dbd27820014023810902da03a402c85ab0fba02a40a580f90f2242d4157802901ba0cec04e814d034d00160b680ad00fe00142d540278c3a009c6ec81fe81d706b40128091022a4a24075410784da1652075c02501d64f040a282cd1b7a020c1c98047017205dc08c8123020e095450a4115835a007e973801e821f4bb4038410d8e0e040c34b410586da0dac05d41038d360b5a080c28518dd000e218800281cf10bc00140cf895a000a05bc42d000502d62158002815710dc00140a1884a000a04dc42300050216210800280f3107c0014073883a000a037c41b000501ae20c800280d3105c0014067882a000a031c43b0005017e21c800280af10d400140498eae046a021d2ab033500fe3ab929e807710a4001403982fe008a018c03908a6000a016c17d000215bc333401788a202d4001401387a2000a008c1b10175000e01680030022343401d81008023000c01681010b4600b40018101002206bc5a24011805a000c0088d070026011c68540138026000c01682490201004e00b8013000600b4080855f0a3e14f4681935d2381004601680031a0a00c400880170026010c09c803f11261e748858c6b1c5a1b1c8028ca7008e124a01fc017000600b43c881f7007e004a021c02d0006005c00992d90f3a1e440fb803f8d6a38a46854031896a157400b8013005a000c0cb8101270e1b4c7d181410bfa329c3cf865f0ed61ad42798d0b07f2167402b402d836a005c009802d01620da4018879d0f22396450a808523be01a2018c1b5006206d43ab81ad023e442c031839d25f900ee001803e80634bb4035402d8012017a00bc1b301ce000e0018017240a158a001c003002e02ac2af8755005a32042ef85851a76150400982b91856142400180471a8e005c3aa80ab005a08e401d8011032232f2016c2c50006005c01682b5185500b600b82b5002e010c01887510026000c65e80ab1a8e043c71487dd0372175400840038092000c162802d160d01260338003002e01cc0188013064a0b1402480b700de0042039c2bf00060b145f4406f800619e416381851701019e0238003058a30a2001c04700060afc63f80a11976010e00b86ab07cd000e00b80430142005c001809b00ce18740c18377250e3b141ee8073015e4e6c6b9863300dd000e050810300f200440c1801707620ddc163941503ce42d43aa88931c2602742af86ab04e607ec5e1800326b218cc0e64079819e041401982c7057e01e45ca4105819e0284081c2c7174d019e0338cb4819f09940508017057e31340d793a11655028600b81b300260e34081810500224c3416e819306420afc0508067019d028600b82730aa20282082d2850371040e0238103005a2d62081c047002e06cc00982bf18fe040c00893a1058e2f2a081c047002e0ec418d82670372109c04e87db0b7634e204dc6570885023e0c6878903163982018c1b3002d00b60d780178762009400b802d008e0212016c02d070e0e341c4838b002201ac031809b023d00b638b802502060044016812f0dde4d94018402d82e6004c081801107624b7c0358559261a1ca439586c70cbe071c190802d0972023a081c22502e5039e0d8810080cf0d7c50a87910fba0b1c16282bf0f1e02cc1d880670022039c047802d00b6017a073c88f035e039ca0a8b190c3a1d540aa40e7a6de2bc402d8b0680cf02dc0dc8b2b035e019a067cbc300b631e2050c657014102ae03581af015634346a0800700262d6c1c5806b0eaa033c72e8d32819f011c6a3855b00d647043c790990ac2092481084010a42034c7fa8c80815706d403540a187921d54221869523762f3202bcd0300ae2d1204ac51f257d024e2af839e811b478c1698dc4808f1c5c02385cb0039011e02386410c9a1d2c08180470c161a9c0d24047808e1d2c34a40478e2e)))) (q (q (ReplayFast.packedGroup 5 0x22011c023001101262218008808f167400440438b460022020c249001100fe1a88008807b478c00440399cc2002201bce5d001100be72a8008805b158400440298a760022013c7550011009629e8008802700240ae801304910086055807300763cfa00ec01d00423b740318d84804302ac02b8d8c803b00746c4401f8c0e0432001c00320b63d0405090508007007c001806f20dd007e7a380691e99007676c805f1de1004e37784f6801b11cc0064005800a0024009861b0b821d5438386170c0e040a009c00516f21d5402385c10c3614bc88f866d2002014c18293ce801b12140104005801a001400480010eaa02540b8801300da375404680158cf24c5a009c75521d21c040494011a6563752002c00500121d5478c400d800a002400880f7001a005a008c0050012004c03a809900960044006801501f63ec415580e71f79003624d800c8027001400480010026007498b86790019004e07a80ed1f0a3e0c04d8f86802303d40768010801b1d5434b4005800a00240d98001001a49e4066915900a2013c00f803126c616040048001000a002c0d9800d0ac2007c066927922b2013c028804d00624d8c01285850a7e025469680d3015e18cc34390b90b9202341c285ed042e1aac0c4813900260784793803b0475004e0098a5f1ae62efa009c0130f3a06645208aed15f62bd40c88aea80271e44401924914c62994067801308f90096018868d0b010036002801f001214f400680511e4a3974010c68d00610036002801f00120004006807b1cba16743458016801b14f400f80a522ca00ac01983830072130425d80210c8a104401885970019008633c859c803f01149484005801206cc00280450132006403a8780803b007400f8fbd00e63eda00fc05701363eca00ecfbb1f6a01e47e040058012002c0d98001003a03d40788d851b0e007c0108f41054e2ba406c85a3000a004c63682c7172d008600c8051221e032400d80a702d1007e2b08272803b002400f80fd1f76000c0318fb1003a3ef200fc0091e3e3c7401d80571e363c8400ec0510b46456a00acf5d1ec2039c7b140119f023e1c0738f84801706d4004c011005a009400f80090002011c3ab81b1002a4b7c005802106760d6400e802922a200bc01380ff00e200f43c78a151cb24d8406b80af01aa03cc0908064804f0b0c90c809f007a1e3a00ed2df005a007c1cd800b06763c240308001008e002401081b10eae058c045807706220b0c1cc86c70086031a00ac01f0eae00940088009002a058c1618041018d005600e801f03620044016802500124c0419e802702ca00bc01b80ff01c201c406282cd063a) (ReplayFast.packedGroup 3 0x6a004c001000a009432b80bd018600b401e8033001205fc015807500f6007434591d48013002422e802d0042032c118402f804600940204023809600d435b83f2804300bc0118051236e16642cb82330985004e2e4803c801700ec027400380060084001800b1e86019c7a4400b8006021405b9052800b00fc009800b000900ee01d805700a500ee024807300764152024c05520b900fe01f804880ab01a48384053809e026c0739050807f002c0298687002600fc0024053804e171c00f404f809e416c829807920c9013e027906f00d641fa027c067016a41e2004c12b0011006e00d800880230044004404d811e)) (q (ReplayFast.packedGroup 2 0xc021800910a1003e32280f6801b009c0028017006200dc01e8029001d00260128789008e1a2401b4007801200140038027006e00640068023008a026430e800a801b000c0c78016801300140038009003600943909011009a00dc00680388013001400380090037006420888470b2e24a4018805d008a) (q (ReplayFast.packedGroup 1 0xc2e3911e80070004013861b003d00060028027000600bc000800b062e1c1a000c003004e0004002861d21d2004400a80128007001c002800d001e) (ReplayFast.packedGroup 0 0x1004e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32052 : (runProg 6 (evenMask 217) (s32052,get4 s32052 0) p32052).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H4_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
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
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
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
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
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
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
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
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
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
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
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
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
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
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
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
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1366 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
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
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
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
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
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
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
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
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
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
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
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
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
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
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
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
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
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
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4137 := (m.poolC true [13, 25] [16] 0 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4325 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [21, 35] [16] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4371 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4377 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4413 := (m.poolC true [22, 61] [16] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4425 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4469 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4505 := (m.poolC true [26, 61] [16] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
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
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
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
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5930 := (m.poolC false [51] [12, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6099 := (m.poolC false [5, 63] [60] 0 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6113 := (m.poolC false [6, 17] [12] 0 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [60] 0 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6399 := (m.poolC false [17, 63] [60] 0 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6447 := (m.poolC false [18, 63] [60] 0 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 33] [12] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6531 := (m.poolC false [27, 63] [60] 0 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6565 := (m.poolC false [33, 63] [12] 0 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 39] [12] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6597 := (m.poolC false [34, 63] [12] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 63] [60] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6601 := (m.poolC false [39, 43] [12] 0 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6625 := (m.poolC false [39, 63] [12] 0 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6711 := (m.poolC false [58, 63] [60] 0 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  intro h8 h24 h46 h60 h64 h76 h80 h92 h103 h104 h108 h120 h122 h124
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u12 := (R u76 Z565 76)
  have u16 := (R u80 Z777 80)
  have u88 := (R u24 Z1201 24)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u58 := (R u122 Z2946 122)
  have good : Claims4 f s32052 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3671,(R (R Z7514 u92 92) u104 104),(R u1 Z3 1)⟩,⟨Z967,Z4584,Z967,Z967⟩,⟨Z1789,Z5437,Z1789,Z1789⟩,⟨(R (R Z2650 u56 56) u60 60),Z6200,(R (R Z2650 u56 56) u60 60),(R (R Z2650 u56 56) u60 60)⟩⟩,⟨⟨(R u65 Z130 65),Z3873,(R (R Z7798 u104 104) u108 108),(R u65 Z130 65)⟩,⟨(R Z1142 u88 88),Z5100,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1967,Z5550,Z1967,Z1967⟩,⟨(R u103 Z2830 103),(R (R Z6508 u92 92) u108 108),(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨Z406,Z4216,Z406,Z406⟩,⟨Z1383,Z5209,Z1383,Z1383⟩,⟨(R Z2237 u108 108),Z5707,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u124 (R u122 Z3080 122) 124),Z6656,(R u124 (R u122 Z3080 122) 124),(R u124 (R u122 Z3080 122) 124)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4399,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1536 93),Z5317,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u80 Z2471 80),Z5994,(R u80 Z2471 80),(R u80 Z2471 80)⟩,⟨Z3417,(R Z6993 u104 104),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3729,(R Z7542 u104 104),(R u65 Z28 65)⟩,⟨Z993,Z4671,Z993,Z993⟩,⟨Z1825,Z5462,Z1825,Z1825⟩,⟨(R u124 Z2674 124),Z6272,(R u124 Z2674 124),(R u124 Z2674 124)⟩⟩,⟨⟨(R u1 Z207 1),Z4126,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1186,Z5122,Z1186,Z1186⟩,⟨(R (R u103 Z2025 103) u104 104),Z5593,(R (R u103 Z2025 103) u104 104),(R (R u103 Z2025 103) u104 104)⟩,⟨(R u113 Z2933 113),(R Z6542 u108 108),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u76 Z489 76),Z4262,(R u76 Z489 76),(R u76 Z489 76)⟩,⟨Z1424,Z5230,Z1424,Z1424⟩,⟨(R u109 Z2315 109),Z5738,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u122 Z3195 122),Z6742,(R u122 Z3195 122),(R u122 Z3195 122)⟩⟩,⟨⟨(R u80 Z755 80),Z4435,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u93 Z1583 93),Z5339,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2513 113),Z6034,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3465,Z7086,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3765,(R (R Z7617 u64 64) u108 108),(R u1 Z45 1)⟩,⟨Z1018,Z5057,Z1018,Z1018⟩,⟨Z1847,Z5498,Z1847,Z1847⟩,⟨(R u120 Z2762 120),Z6382,(R u120 Z2762 120),(R u120 Z2762 120)⟩⟩,⟨⟨Z291,Z4148,Z291,Z291⟩,⟨(R u24 Z1212 24),Z5148,(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨(R u109 Z2128 109),Z5623,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u122 Z2991 122),(R Z6574 u108 108),(R u122 Z2991 122),(R u122 Z2991 122)⟩⟩,⟨⟨Z531,Z4316,Z531,Z531⟩,⟨(R u93 Z1488 93),Z5256,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2359 109),Z5778,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨(R u124 (R u120 Z3295 120) 124),(R Z6840 u104 104),(R u124 (R u120 Z3295 120) 124),(R u124 (R u120 Z3295 120) 124)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4496,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5372,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u122 (R u113 Z2550 113) 122),Z6078,(R u122 (R u113 Z2550 113) 122),(R u122 (R u113 Z2550 113) 122)⟩,⟨Z3564,(R Z7152 u108 108),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3821,(R Z7744 u104 104),(R u1 Z92 1)⟩,⟨(R u93 Z1077 93),Z5078,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u109 Z1906 109),Z5525,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2802,Z6426,Z2802,Z2802⟩⟩,⟨⟨Z343,Z4192,Z343,Z343⟩,⟨Z1321,Z5185,Z1321,Z1321⟩,⟨Z2192,Z5665,Z2192,Z2192⟩,⟨(R u124 Z3028 124),(R Z6610 u104 104),(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨Z551,Z4362,Z551,Z551⟩,⟨(R u29 Z1504 29),Z5280,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z5855,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨Z3324,(R Z6894 u108 108),Z3324,Z3324⟩⟩,⟨⟨Z924,Z4536,Z924,Z924⟩,⟨Z1750,Z5417,Z1750,Z1750⟩,⟨(R u49 Z2588 49),Z6134,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3618,Z7311,Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3707,Z7522,(R u1 Z11 1)⟩,⟨Z971,Z4599,Z971,Z971⟩,⟨Z1799,Z5443,Z1799,Z1799⟩,⟨(R (R Z2654 u56 56) u60 60),(R Z6208 u108 108),(R (R Z2654 u56 56) u60 60),(R (R Z2654 u56 56) u60 60)⟩⟩,⟨⟨(R u8 Z160 8),Z3877,(R (R Z7807 u64 64) u104 104),(R u8 Z160 8)⟩,⟨Z1146,Z5104,Z1146,Z1146⟩,⟨(R Z1972 u104 104),Z5557,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u120 Z2868 120),(R Z6516 u92 92),(R u120 Z2868 120),(R u120 Z2868 120)⟩⟩,⟨⟨(R u65 Z441 65),Z4231,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1400,Z5213,Z1400,Z1400⟩,⟨Z2241,Z5712,Z2241,Z2241⟩,⟨Z3105,Z6674,Z3105,Z3105⟩⟩,⟨⟨(R (R Z695 u16 16) u46 46),Z4413,(R (R Z695 u16 16) u46 46),(R (R Z695 u16 16) u46 46)⟩,⟨(R u29 Z1555 29),Z5322,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2492 49),(R Z6002 u108 108),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3427,(R (R Z7015 u64 64) u104 104),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3735,(R Z7550 u108 108),(R u65 Z32 65)⟩,⟨Z997,Z4687,Z997,Z997⟩,⟨Z1829,Z5471,Z1829,Z1829⟩,⟨(R u49 Z2700 49),Z6350,(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨(R u65 Z232 65),Z4131,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1195 u88 88),Z5128,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u103 Z2029 103),Z5599,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R u124 (R u122 Z2975 122) 124),Z6548,(R u124 (R u122 Z2975 122) 124),(R u124 (R u122 Z2975 122) 124)⟩⟩,⟨⟨(R u76 Z497 76),Z4272,(R u76 Z497 76),(R u76 Z497 76)⟩,⟨(R (R Z1439 u12 12) u60 60),Z5236,(R (R Z1439 u12 12) u60 60),(R (R Z1439 u12 12) u60 60)⟩,⟨(R u109 Z2319 109),Z5746,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R Z3234 u64 64),(R Z6805 u64 64),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u80 (R u76 Z804 76) 80),Z4462,(R u80 (R u76 Z804 76) 80),(R u80 (R u76 Z804 76) 80)⟩,⟨(R u93 Z1593 93),Z5347,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2517 113),Z6050,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3491,Z7091,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3793,(R (R Z7697 u92 92) u104 104),(R u65 Z64 65)⟩,⟨(R (R Z1036 u88 88) u92 92),Z5061,(R (R Z1036 u88 88) u92 92),(R (R Z1036 u88 88) u92 92)⟩,⟨(R (R Z1865 u104 104) u108 108),Z5509,(R (R Z1865 u104 104) u108 108),(R (R Z1865 u104 104) u108 108)⟩,⟨Z2769,(R Z6399 u64 64),Z2769,Z2769⟩⟩,⟨⟨(R Z295 u72 72),Z4163,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨(R (R u24 Z1223 24) u56 56),Z5155,(R (R u24 Z1223 24) u56 56),(R (R u24 Z1223 24) u56 56)⟩,⟨Z2151,Z5641,Z2151,Z2151⟩,⟨Z3011,Z6582,Z3011,Z3011⟩⟩,⟨⟨(R Z536 u12 12),Z4325,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u93 Z1492 93),Z5261,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2363 109),Z5797,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R u120 Z3299 120),(R Z6849 u108 108),(R u120 Z3299 120),(R u120 Z3299 120)⟩⟩,⟨⟨Z883,Z4512,Z883,Z883⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5377,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2554 113),Z6086,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3581,(R Z7204 u92 92),Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3825,(R Z7750 u108 108),(R u1 Z102 1)⟩,⟨Z1095,Z5083,Z1095,Z1095⟩,⟨Z1925,Z5531,Z1925,Z1925⟩,⟨(R u120 Z2815 120),Z6436,(R u120 Z2815 120),(R u120 Z2815 120)⟩⟩,⟨⟨(R Z347 u72 72),Z4198,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨(R u122 Z1342 122),Z5194,(R u122 Z1342 122),(R u122 Z1342 122)⟩,⟨Z2205,Z5671,Z2205,Z2205⟩,⟨(R u124 Z3032 124),(R Z6624 u104 104),(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨Z557,Z4368,Z557,Z557⟩,⟨(R u29 Z1508 29),Z5296,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2420 109),Z5930,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3331,(R Z6916 u64 64),Z3331,Z3331⟩⟩,⟨⟨Z928,Z4548,Z928,Z928⟩,⟨Z1754,Z5421,Z1754,Z1754⟩,⟨(R u113 Z2602 113),(R Z6142 u108 108),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3633,Z7315,Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3715,(R Z7531 u104 104),(R u65 Z20 65)⟩,⟨Z984,Z4619,Z984,Z984⟩,⟨Z1815,Z5448,Z1815,Z1815⟩,⟨(R u124 Z2662 124),(R Z6232 u64 64),(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨(R u76 Z181 76),Z3881,(R u76 Z181 76),(R u76 Z181 76)⟩,⟨(R u24 Z1151 24),Z5109,(R u24 Z1151 24),(R u24 Z1151 24)⟩,⟨(R Z1976 u104 104),Z5571,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u120 (R Z2888 u88 88) 120),(R (R Z6531 u64 64) u92 92),(R u120 (R Z2888 u88 88) 120),(R u120 (R Z2888 u88 88) 120)⟩⟩,⟨⟨Z459,Z4246,Z459,Z459⟩,⟨(R Z1408 u92 92),Z5220,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨Z2253,Z5719,Z2253,Z2253⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z6711 u64 64),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u80 Z711 80),Z4418,(R u80 Z711 80),(R u80 Z711 80)⟩,⟨(R u29 Z1565 29),Z5328,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2500 49),Z6010,(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨Z3452,Z7039,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3741,(R (R Z7587 u64 64) u92 92),(R u1 Z37 1)⟩,⟨(R u24 Z1001 24),Z4702,(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨Z1833,Z5476,Z1833,Z1833⟩,⟨Z2731,Z6366,Z2731,Z2731⟩⟩,⟨⟨(R u8 Z261 8),Z4136,(R u8 Z261 8),(R u8 Z261 8)⟩,⟨(R Z1199 u88 88),Z5137,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u8 Z2048 8),Z5606,(R u8 Z2048 8),(R u8 Z2048 8)⟩,⟨(R u124 (R u122 Z2983 122) 124),Z6556,(R u124 (R u122 Z2983 122) 124),(R u124 (R u122 Z2983 122) 124)⟩⟩,⟨⟨Z502,Z4292,Z502,Z502⟩,⟨(R u29 Z1473 29),Z5242,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2323 109),Z5759,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3259,(R Z6811 u108 108),Z3259,Z3259⟩⟩,⟨⟨(R u80 (R u76 Z815 76) 80),Z4470,(R u80 (R u76 Z815 76) 80),(R u80 (R u76 Z815 76) 80)⟩,⟨Z1606,Z5358,Z1606,Z1606⟩,⟨Z2522,Z6062,Z2522,Z2522⟩,⟨Z3500,(R Z7129 u104 104),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3800,(R Z7733 u104 104),(R u65 Z68 65)⟩,⟨(R (R Z1040 u88 88) u92 92),Z5066,(R (R Z1040 u88 88) u92 92),(R (R Z1040 u88 88) u92 92)⟩,⟨(R (R Z1869 u104 104) u108 108),Z5514,(R (R Z1869 u104 104) u108 108),(R (R Z1869 u104 104) u108 108)⟩,⟨(R u120 Z2773 120),Z6410,(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨(R Z299 u72 72),Z4170,(R Z299 u72 72),(R Z299 u72 72)⟩,⟨(R u93 Z1281 93),Z5160,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R (R Z2161 u46 46) u58 58),Z5653,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3017,(R Z6597 u64 64),Z3017,Z3017⟩⟩,⟨⟨(R u76 Z542 76),Z4329,(R u76 Z542 76),(R u76 Z542 76)⟩,⟨(R u93 Z1496 93),Z5267,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨Z2382,Z5806,Z2382,Z2382⟩,⟨(R u120 Z3304 120),(R (R Z6862 u64 64) u104 104),(R u120 Z3304 120),(R u120 Z3304 120)⟩⟩,⟨⟨Z903,Z4519,Z903,Z903⟩,⟨Z1723,Z5385,Z1723,Z1723⟩,⟨(R u113 Z2558 113),Z6106,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3589,Z7209,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3853,(R Z7770 u104 104),(R u65 Z116 65)⟩,⟨(R u24 Z1107 24),Z5089,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z1940,Z5536,Z1940,Z1940⟩,⟨(R u120 (R u103 Z2819 103) 120),(R Z6493 u92 92),(R u120 (R u103 Z2819 103) 120),(R u120 (R u103 Z2819 103) 120)⟩⟩,⟨⟨(R u24 (R u8 Z359 8) 24),Z4203,(R u24 (R u8 Z359 8) 24),(R u24 (R u8 Z359 8) 24)⟩,⟨Z1362,Z5198,Z1362,Z1362⟩,⟨Z2212,Z5678,Z2212,Z2212⟩,⟨Z3037,(R Z6630 u108 108),Z3037,Z3037⟩⟩,⟨⟨(R u80 (R u76 Z596 76) 80),Z4377,(R u80 (R u76 Z596 76) 80),(R u80 (R u76 Z596 76) 80)⟩,⟨(R u93 Z1528 93),Z5302,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2424 109),Z5962,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3341,(R Z6952 u108 108),Z3341,Z3341⟩⟩,⟨⟨Z933,Z4555,Z933,Z933⟩,⟨Z1760,Z5426,Z1760,Z1760⟩,⟨(R u113 Z2612 113),(R Z6168 u64 64),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3642,(R (R Z7370 u104 104) u108 108),Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3722,Z7537,(R u65 Z24 65)⟩,⟨Z989,Z4652,Z989,Z989⟩,⟨Z1821,Z5455,Z1821,Z1821⟩,⟨(R u120 Z2667 120),(R Z6252 u92 92),(R u120 Z2667 120),(R u120 Z2667 120)⟩⟩,⟨⟨(R Z190 u72 72),Z3886,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R u24 Z1155 24),Z5115,(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨(R u103 Z2021 103),Z5579,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u120 (R (R Z2892 u88 88) u104 104) 120),Z6536,(R u120 (R (R Z2892 u88 88) u104 104) 120),(R u120 (R (R Z2892 u88 88) u104 104) 120)⟩⟩,⟨⟨(R Z481 u12 12),Z4251,(R Z481 u12 12),(R Z481 u12 12)⟩,⟨Z1412,Z5225,Z1412,Z1412⟩,⟨(R u45 Z2306 45),Z5732,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R (R (R Z3179 u46 46) u58 58) u64 64),(R Z6730 u64 64),(R (R (R Z3179 u46 46) u58 58) u64 64),(R (R (R Z3179 u46 46) u58 58) u64 64)⟩⟩,⟨⟨(R Z745 u16 16),Z4425,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u29 Z1569 29),Z5333,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2508 113),Z6024,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3458,Z7066,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3761,(R Z7597 u104 104),(R u1 Z41 1)⟩,⟨Z1005,Z4707,Z1005,Z1005⟩,⟨Z1837,Z5492,Z1837,Z1837⟩,⟨Z2752,(R Z6372 u104 104),Z2752,Z2752⟩⟩,⟨⟨Z281,Z4143,Z281,Z281⟩,⟨(R u24 (R u8 Z1204 8) 24),Z5142,(R u24 (R u8 Z1204 8) 24),(R u24 (R u8 Z1204 8) 24)⟩,⟨(R u109 Z2115 109),Z5612,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u124 (R u122 Z2987 122) 124),(R Z6568 u64 64),(R u124 (R u122 Z2987 122) 124),(R u124 (R u122 Z2987 122) 124)⟩⟩,⟨⟨Z512,Z4306,Z512,Z512⟩,⟨(R u93 Z1484 93),Z5248,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2328 109),Z5772,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u124 Z3291 124),(R (R Z6832 u92 92) u108 108),(R u124 Z3291 124),(R u124 Z3291 124)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4487,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u80 Z1642 80),Z5366,(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R u49 Z2528 49),(R Z6070 u104 104),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3519,(R Z7144 u64 64),Z3519,Z3519⟩⟩⟩,⟨⟨⟨Z87,Z3816,(R Z7740 u64 64),Z87⟩,⟨(R u29 Z1051 29),Z5072,(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨(R u45 Z1880 45),Z5520,(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨Z2777,(R Z6418 u104 104),Z2777,Z2777⟩⟩,⟨⟨(R u8 Z308 8),Z4184,(R u8 Z308 8),(R u8 Z308 8)⟩,⟨(R u93 Z1293 93),Z5176,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2180,Z5658,Z2180,Z2180⟩,⟨(R Z3022 u60 60),(R (R Z6602 u104 104) u108 108),(R Z3022 u60 60),(R Z3022 u60 60)⟩⟩,⟨⟨(R u76 Z546 76),Z4342,(R u76 Z546 76),(R u76 Z546 76)⟩,⟨Z1500,Z5275,Z1500,Z1500⟩,⟨(R u45 Z2394 45),Z5841,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3318,Z6887,Z3318,Z3318⟩⟩,⟨⟨Z920,Z4530,Z920,Z920⟩,⟨Z1735,Z5406,Z1735,Z1735⟩,⟨(R u49 Z2578 49),Z6118,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3613,(R Z7258 u108 108),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3857,(R Z7776 u108 108),(R u65 Z126 65)⟩,⟨Z1127,Z5093,Z1127,Z1127⟩,⟨(R Z1948 u46 46),Z5542,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u120 (R u103 Z2823 103) 120),(R Z6500 u92 92),(R u120 (R u103 Z2823 103) 120),(R u120 (R u103 Z2823 103) 120)⟩⟩,⟨⟨(R u8 Z366 8),Z4210,(R u8 Z366 8),(R u8 Z366 8)⟩,⟨Z1370,Z5203,Z1370,Z1370⟩,⟨Z2231,Z5693,Z2231,Z2231⟩,⟨Z3044,(R Z6648 u108 108),Z3044,Z3044⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4384,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1532 93),Z5313,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R (R Z2457 u16 16) u46 46),Z5980,(R (R Z2457 u16 16) u46 46),(R (R Z2457 u16 16) u46 46)⟩,⟨Z3357,(R Z6970 u64 64),Z3357,Z3357⟩⟩,⟨⟨Z957,Z4568,Z957,Z957⟩,⟨Z1765,Z5432,Z1765,Z1765⟩,⟨(R u113 Z2616 113),Z6184,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3651,(R Z7494 u108 108),Z3651,Z3651⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3672,(R (R Z7515 u92 92) u108 108),(R u1 Z5 1)⟩,⟨Z968,Z4587,Z968,Z968⟩,⟨(R u103 Z1796 103),Z5438,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R Z2651 u56 56),(R Z6202 u104 104),(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨Z139,Z3874,(R (R Z7799 u104 104) u108 108),Z139⟩,⟨(R Z1143 u88 88),Z5101,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1968,Z5552,Z1968,Z1968⟩,⟨Z2831,(R Z6510 u92 92),Z2831,Z2831⟩⟩,⟨⟨(R u1 Z408 1),Z4219,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1384,Z5210,Z1384,Z1384⟩,⟨(R Z2238 u108 108),Z5708,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u124 Z3083 124),Z6660,(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨Z671,Z4400,Z671,Z671⟩,⟨Z1552,Z5318,Z1552,Z1552⟩,⟨(R u80 Z2477 80),Z5996,(R u80 Z2477 80),(R u80 Z2477 80)⟩,⟨Z3422,(R Z7001 u104 104),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3730,(R Z7544 u104 104),(R u65 Z29 65)⟩,⟨(R u24 Z994 24),Z4672,(R u24 Z994 24),(R u24 Z994 24)⟩,⟨Z1826,Z5463,Z1826,Z1826⟩,⟨(R u49 Z2682 49),Z6280,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u1 Z213 1),Z4127,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1191,Z5125,Z1191,Z1191⟩,⟨(R (R u103 Z2026 103) u104 104),Z5596,(R (R u103 Z2026 103) u104 104),(R (R u103 Z2026 103) u104 104)⟩,⟨(R u113 Z2934 113),(R Z6543 u108 108),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z491,Z4266,Z491,Z491⟩,⟨(R Z1434 u12 12),Z5233,(R Z1434 u12 12),(R Z1434 u12 12)⟩,⟨(R u109 Z2316 109),Z5741,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3208,(R Z6795 u92 92),Z3208,Z3208⟩⟩,⟨⟨(R u80 Z757 80),Z4448,(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u93 Z1590 93),Z5340,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2514 113),Z6036,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3467,(R Z7087 u104 104),Z3467,Z3467⟩⟩⟩,⟨⟨⟨Z61,Z3767,(R Z7688 u92 92),Z61⟩,⟨Z1019,Z5058,Z1019,Z1019⟩,⟨Z1848,Z5501,Z1848,Z1848⟩,⟨(R u120 Z2763 120),Z6384,(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨Z292,Z4151,Z292,Z292⟩,⟨(R u24 (R u8 Z1213 8) 24),Z5150,(R u24 (R u8 Z1213 8) 24),(R u24 (R u8 Z1213 8) 24)⟩,⟨Z2133,Z5624,Z2133,Z2133⟩,⟨(R u122 Z2992 122),(R Z6576 u108 108),(R u122 Z2992 122),(R u122 Z2992 122)⟩⟩,⟨⟨(R Z533 u12 12),Z4318,(R Z533 u12 12),(R Z533 u12 12)⟩,⟨(R u93 Z1489 93),Z5257,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2360 109),Z5781,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R u124 Z3296 124),(R Z6841 u108 108),(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4505,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5373,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2551 113),Z6080,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3566,(R Z7169 u64 64),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3822,(R (R Z7747 u64 64) u104 104),(R u1 Z99 1)⟩,⟨(R u93 Z1082 93),Z5079,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u109 (R u103 Z1911 103) 109),Z5526,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2805,Z6428,Z2805,Z2805⟩⟩,⟨⟨(R u103 Z344 103),Z4194,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨(R Z1329 u58 58),Z5186,(R Z1329 u58 58),(R Z1329 u58 58)⟩,⟨Z2197,Z5666,Z2197,Z2197⟩,⟨(R u124 Z3029 124),(R Z6612 u104 104),(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨Z554,Z4363,Z554,Z554⟩,⟨(R u29 Z1505 29),Z5283,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2411 109),Z5856,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3325,Z6895,Z3325,Z3325⟩⟩,⟨⟨Z925,Z4545,Z925,Z925⟩,⟨Z1751,Z5418,Z1751,Z1751⟩,⟨(R u49 Z2589 49),Z6136,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3619,(R Z7312 u104 104),Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3708,(R Z7523 u104 104),(R u1 Z16 1)⟩,⟨Z979,Z4603,Z979,Z979⟩,⟨Z1800,Z5444,Z1800,Z1800⟩,⟨(R u124 (R u120 Z2659 120) 124),Z6212,(R u124 (R u120 Z2659 120) 124),(R u124 (R u120 Z2659 120) 124)⟩⟩,⟨⟨(R Z165 u12 12),Z3878,(R (R Z7822 u64 64) u108 108),(R Z165 u12 12)⟩,⟨(R Z1147 u88 88),Z5105,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R Z1973 u104 104),Z5558,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u120 Z2871 120),(R Z6518 u92 92),(R u120 Z2871 120),(R u120 Z2871 120)⟩⟩,⟨⟨(R u65 Z446 65),Z4234,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1403,Z5215,Z1403,Z1403⟩,⟨Z2243,Z5715,Z2243,Z2243⟩,⟨(R u45 (R u29 Z3115 29) 45),Z6676,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R Z696 u46 46),Z4414,(R Z696 u46 46),(R Z696 u46 46)⟩,⟨(R u29 Z1556 29),Z5325,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2493 49),(R Z6004 u108 108),(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3428,(R (R Z7021 u64 64) u108 108),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3737,(R (R Z7551 u64 64) u108 108),(R u65 Z34 65)⟩,⟨Z998,Z4688,Z998,Z998⟩,⟨Z1830,Z5472,Z1830,Z1830⟩,⟨(R u113 Z2708 113),(R Z6360 u92 92),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u65 Z233 65),Z4132,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1196 u88 88),Z5129,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2041,Z5601,Z2041,Z2041⟩,⟨(R u124 (R u122 Z2976 122) 124),Z6550,(R u124 (R u122 Z2976 122) 124),(R u124 (R u122 Z2976 122) 124)⟩⟩,⟨⟨(R u76 Z498 76),Z4276,(R u76 Z498 76),(R u76 Z498 76)⟩,⟨(R u29 Z1468 29),Z5237,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2320 109),Z5752,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R Z3235 u64 64),(R Z6807 u92 92),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u80 Z806 80),Z4463,(R u80 Z806 80),(R u80 Z806 80)⟩,⟨(R u93 Z1594 93),Z5351,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2518 113),Z6052,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3495,Z7093,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3794,(R (R Z7698 u92 92) u108 108),(R u65 Z65 65)⟩,⟨(R (R Z1037 u88 88) u92 92),Z5062,(R (R Z1037 u88 88) u92 92),(R (R Z1037 u88 88) u92 92)⟩,⟨(R (R Z1866 u104 104) u108 108),Z5510,(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,⟨Z2770,(R Z6400 u64 64),Z2770,Z2770⟩⟩,⟨⟨(R Z296 u72 72),Z4164,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1254,Z5156,Z1254,Z1254⟩,⟨(R (R Z2157 u46 46) u58 58),Z5645,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨Z3012,Z6584,Z3012,Z3012⟩⟩,⟨⟨(R Z537 u12 12),Z4326,(R Z537 u12 12),(R Z537 u12 12)⟩,⟨(R u93 Z1493 93),Z5262,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2364 109),Z5801,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨(R u124 (R u120 Z3301 120) 124),Z6850,(R u124 (R u120 Z3301 120) 124),(R u124 (R u120 Z3301 120) 124)⟩⟩,⟨⟨Z894,Z4515,Z894,Z894⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5380,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2555 113),Z6088,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3582,Z7206,Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3830,(R (R Z7753 u64 64) u108 108),(R u1 Z103 1)⟩,⟨(R u24 Z1096 24),Z5086,(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨Z1930,Z5532,Z1930,Z1930⟩,⟨(R u120 (R u103 Z2816 103) 120),Z6444,(R u120 (R u103 Z2816 103) 120),(R u120 (R u103 Z2816 103) 120)⟩⟩,⟨⟨(R u8 Z354 8),Z4199,(R u8 Z354 8),(R u8 Z354 8)⟩,⟨(R u122 Z1353 122),Z5195,(R u122 Z1353 122),(R u122 Z1353 122)⟩,⟨Z2209,Z5673,Z2209,Z2209⟩,⟨(R u124 Z3033 124),(R (R Z6625 u64 64) u104 104),(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨Z564,Z4370,Z564,Z564⟩,⟨(R u29 Z1509 29),Z5297,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2421 109),Z5954,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3333,(R Z6924 u104 104),Z3333,Z3333⟩⟩,⟨⟨Z930,Z4550,Z930,Z930⟩,⟨Z1755,Z5422,Z1755,Z1755⟩,⟨(R u113 Z2603 113),Z6148,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3635,Z7353,Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3716,(R Z7532 u108 108),(R u65 Z21 65)⟩,⟨Z985,Z4620,Z985,Z985⟩,⟨Z1818,Z5449,Z1818,Z1818⟩,⟨(R u124 Z2663 124),Z6242,(R u124 Z2663 124),(R u124 Z2663 124)⟩⟩,⟨⟨(R u76 Z182 76),Z3882,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨(R u24 Z1152 24),Z5110,(R u24 Z1152 24),(R u24 Z1152 24)⟩,⟨(R u103 Z2015 103),Z5572,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨(R u120 (R (R Z2889 u88 88) u104 104) 120),(R (R Z6532 u64 64) u92 92),(R u120 (R (R Z2889 u88 88) u104 104) 120),(R u120 (R (R Z2889 u88 88) u104 104) 120)⟩⟩,⟨⟨Z466,Z4247,Z466,Z466⟩,⟨(R Z1409 u92 92),Z5221,(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R (R Z2266 u12 12) u60 60),Z5720,(R (R Z2266 u12 12) u60 60),(R (R Z2266 u12 12) u60 60)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z6712 u64 64),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u80 Z712 80),Z4419,(R u80 Z712 80),(R u80 Z712 80)⟩,⟨(R u29 Z1566 29),Z5329,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u49 Z2502 49),Z6012,(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3454,Z7054,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3756,Z7588,(R u1 Z38 1)⟩,⟨(R u24 Z1002 24),Z4703,(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨Z1834,Z5479,Z1834,Z1834⟩,⟨Z2734,Z6368,Z2734,Z2734⟩⟩,⟨⟨(R u8 Z262 8),Z4137,(R u8 Z262 8),(R u8 Z262 8)⟩,⟨Z1200,Z5138,Z1200,Z1200⟩,⟨Z2083,Z5607,Z2083,Z2083⟩,⟨(R u124 (R u122 Z2984 122) 124),Z6564,(R u124 (R u122 Z2984 122) 124),(R u124 (R u122 Z2984 122) 124)⟩⟩,⟨⟨Z503,Z4294,Z503,Z503⟩,⟨(R u29 Z1475 29),Z5245,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u109 Z2324 109),Z5760,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3260,Z6812,Z3260,Z3260⟩⟩,⟨⟨(R u80 (R u76 Z816 76) 80),Z4471,(R u80 (R u76 Z816 76) 80),(R u80 (R u76 Z816 76) 80)⟩,⟨(R u24 Z1611 24),Z5362,(R u24 Z1611 24),(R u24 Z1611 24)⟩,⟨(R u49 Z2523 49),Z6064,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3503,(R Z7137 u104 104),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3810,(R Z7734 u108 108),(R u65 Z69 65)⟩,⟨(R (R Z1041 u88 88) u92 92),Z5067,(R (R Z1041 u88 88) u92 92),(R (R Z1041 u88 88) u92 92)⟩,⟨(R (R Z1870 u104 104) u108 108),Z5515,(R (R Z1870 u104 104) u108 108),(R (R Z1870 u104 104) u108 108)⟩,⟨(R u120 Z2774 120),Z6412,(R u120 Z2774 120),(R u120 Z2774 120)⟩⟩,⟨⟨Z300,Z4171,Z300,Z300⟩,⟨(R u93 Z1286 93),Z5163,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u122 Z2170 122),Z5654,(R u122 Z2170 122),(R u122 Z2170 122)⟩,⟨Z3018,(R Z6599 u64 64),Z3018,Z3018⟩⟩,⟨⟨(R u76 Z543 76),Z4332,(R u76 Z543 76),(R u76 Z543 76)⟩,⟨(R u93 Z1497 93),Z5268,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2383 45),Z5809,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨(R u120 Z3305 120),(R Z6863 u108 108),(R u120 Z3305 120),(R u120 Z3305 120)⟩⟩,⟨⟨Z906,Z4520,Z906,Z906⟩,⟨Z1729,Z5388,Z1729,Z1729⟩,⟨Z2575,Z6108,Z2575,Z2575⟩,⟨Z3591,Z7248,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3854,(R Z7771 u104 104),(R u65 Z117 65)⟩,⟨(R u24 Z1108 24),Z5090,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨Z1943,Z5537,Z1943,Z1943⟩,⟨(R u120 Z2820 120),(R Z6494 u92 92),(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨(R u8 Z360 8),Z4206,(R u8 Z360 8),(R u8 Z360 8)⟩,⟨Z1366,Z5199,Z1366,Z1366⟩,⟨Z2215,Z5679,Z2215,Z2215⟩,⟨Z3038,(R Z6632 u108 108),Z3038,Z3038⟩⟩,⟨⟨(R u80 (R u76 Z602 76) 80),Z4378,(R u80 (R u76 Z602 76) 80),(R u80 (R u76 Z602 76) 80)⟩,⟨(R u93 Z1529 93),Z5305,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨Z2435,Z5974,Z2435,Z2435⟩,⟨Z3351,Z6953,Z3351,Z3351⟩⟩,⟨⟨Z934,Z4556,Z934,Z934⟩,⟨Z1761,Z5429,Z1761,Z1761⟩,⟨(R u113 Z2613 113),Z6172,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3644,(R Z7490 u92 92),Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3724,(R (R Z7539 u104 104) u108 108),(R u65 Z25 65)⟩,⟨(R u24 Z990 24),Z4655,(R u24 Z990 24),(R u24 Z990 24)⟩,⟨Z1822,Z5457,Z1822,Z1822⟩,⟨(R u124 (R u120 Z2671 120) 124),Z6256,(R u124 (R u120 Z2671 120) 124),(R u124 (R u120 Z2671 120) 124)⟩⟩,⟨⟨(R u1 Z195 1),Z4122,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u24 Z1158 24),Z5116,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R u103 Z2022 103),Z5580,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u122 (R u113 Z2921 113) 122),(R Z6538 u104 104),(R u122 (R u113 Z2921 113) 122),(R u122 (R u113 Z2921 113) 122)⟩⟩,⟨⟨(R Z483 u12 12),Z4252,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1414,Z5226,Z1414,Z1414⟩,⟨(R (R u45 Z2312 45) u46 46),Z5733,(R (R u45 Z2312 45) u46 46),(R (R u45 Z2312 45) u46 46)⟩,⟨(R (R Z3180 u58 58) u64 64),Z6738,(R (R Z3180 u58 58) u64 64),(R (R Z3180 u58 58) u64 64)⟩⟩,⟨⟨(R Z746 u16 16),Z4426,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u93 Z1580 93),Z5334,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2509 113),(R Z6026 u64 64),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3460,Z7082,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3762,(R Z7598 u108 108),(R u1 Z42 1)⟩,⟨(R u24 Z1006 24),Z4708,(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨Z1838,Z5493,Z1838,Z1838⟩,⟨Z2754,(R Z6376 u108 108),Z2754,Z2754⟩⟩,⟨⟨Z282,Z4144,Z282,Z282⟩,⟨(R u24 Z1206 24),Z5143,(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨(R u109 Z2116 109),Z5615,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u124 (R u122 Z2988 122) 124),(R Z6569 u104 104),(R u124 (R u122 Z2988 122) 124),(R u124 (R u122 Z2988 122) 124)⟩⟩,⟨⟨Z524,Z4310,Z524,Z524⟩,⟨(R u93 Z1485 93),Z5249,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2356 109),Z5773,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R u120 Z3292 120),(R Z6833 u92 92),(R u120 Z3292 120),(R u120 Z3292 120)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4488,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u80 Z1648 80),Z5367,(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨(R u49 Z2529 49),(R Z6072 u104 104),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3524,(R (R Z7145 u104 104) u108 108),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3817,(R (R Z7741 u104 104) u108 108),(R u1 Z89 1)⟩,⟨Z1065,Z5073,Z1065,Z1065⟩,⟨(R Z1894 u39 39),Z5521,(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨Z2780,(R Z6420 u104 104),Z2780,Z2780⟩⟩,⟨⟨Z340,Z4187,Z340,Z340⟩,⟨Z1304,Z5177,Z1304,Z1304⟩,⟨(R u122 Z2182 122),Z5661,(R u122 Z2182 122),(R u122 Z2182 122)⟩,⟨(R Z3023 u60 60),(R (R Z6604 u104 104) u108 108),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R u76 Z547 76),Z4344,(R u76 Z547 76),(R u76 Z547 76)⟩,⟨(R u29 Z1501 29),Z5276,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2395 45),Z5845,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3319,(R Z6890 u92 92),Z3319,Z3319⟩⟩,⟨⟨Z921,Z4531,Z921,Z921⟩,⟨Z1736,Z5407,Z1736,Z1736⟩,⟨(R u49 Z2579 49),(R Z6126 u92 92),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3614,Z7307,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3861,(R Z7778 u108 108),(R u65 Z127 65)⟩,⟨Z1128,Z5095,Z1128,Z1128⟩,⟨(R Z1949 u46 46),Z5545,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u103 Z2827 103),(R (R Z6502 u92 92) u104 104),(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨(R u24 (R u8 Z369 8) 24),Z4211,(R u24 (R u8 Z369 8) 24),(R u24 (R u8 Z369 8) 24)⟩,⟨Z1376,Z5206,Z1376,Z1376⟩,⟨Z2232,Z5696,Z2232,Z2232⟩,⟨Z3045,(R (R Z6651 u64 64) u108 108),Z3045,Z3045⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4388,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1533 93),Z5314,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R (R (R Z2458 u16 16) u46 46) u64 64),(R Z5988 u92 92),(R (R (R Z2458 u16 16) u46 46) u64 64),(R (R (R Z2458 u16 16) u46 46) u64 64)⟩,⟨Z3359,(R (R Z6984 u92 92) u104 104),Z3359,Z3359⟩⟩,⟨⟨Z958,Z4571,Z958,Z958⟩,⟨(R Z1786 u39 39),Z5433,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u113 Z2617 113),(R Z6190 u92 92),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3656,Z7495,Z3656,Z3656⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3675,(R Z7516 u92 92),(R u1 Z7 1)⟩,⟨Z969,Z4588,Z969,Z969⟩,⟨(R u103 Z1797 103),Z5441,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R Z2652 u60 60),(R Z6204 u104 104),(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨Z141,Z3875,(R (R Z7801 u104 104) u108 108),Z141⟩,⟨(R Z1144 u88 88),Z5102,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1969,Z5553,Z1969,Z1969⟩,⟨(R u103 Z2833 103),(R Z6512 u92 92),(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨(R u65 Z434 65),Z4220,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1385,Z5211,Z1385,Z1385⟩,⟨(R Z2239 u108 108),Z5710,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨(R u124 (R u122 Z3089 122) 124),Z6668,(R u124 (R u122 Z3089 122) 124),(R u124 (R u122 Z3089 122) 124)⟩⟩,⟨⟨(R (R Z693 u16 16) u46 46),Z4401,(R (R Z693 u16 16) u46 46),(R (R Z693 u16 16) u46 46)⟩,⟨Z1553,Z5320,Z1553,Z1553⟩,⟨(R (R Z2482 u104 104) u108 108),(R Z5998 u104 104),(R (R Z2482 u104 104) u108 108),(R (R Z2482 u104 104) u108 108)⟩,⟨Z3424,(R (R Z7009 u104 104) u108 108),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3732,(R (R Z7545 u64 64) u104 104),(R u65 Z30 65)⟩,⟨(R u24 Z995 24),Z4675,(R u24 Z995 24),(R u24 Z995 24)⟩,⟨Z1827,Z5464,Z1827,Z1827⟩,⟨(R u49 Z2693 49),Z6288,(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨(R u65 Z221 65),Z4128,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1192,Z5126,Z1192,Z1192⟩,⟨(R (R u103 Z2027 103) u104 104),Z5597,(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,⟨(R u113 Z2939 113),(R Z6544 u108 108),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z492,Z4268,Z492,Z492⟩,⟨(R (R Z1437 u12 12) u60 60),Z5234,(R (R Z1437 u12 12) u60 60),(R (R Z1437 u12 12) u60 60)⟩,⟨(R u109 Z2317 109),Z5742,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3211,(R Z6798 u104 104),Z3211,Z3211⟩⟩,⟨⟨(R u80 Z758 80),Z4451,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u93 Z1591 93),Z5341,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2515 113),Z6038,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3488,(R Z7088 u108 108),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3769,(R (R Z7689 u92 92) u104 104),(R u65 Z62 65)⟩,⟨Z1025,Z5059,Z1025,Z1025⟩,⟨Z1854,Z5502,Z1854,Z1854⟩,⟨(R u120 Z2764 120),Z6386,(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨Z293,Z4152,Z293,Z293⟩,⟨(R u24 (R u8 Z1215 8) 24),Z5151,(R u24 (R u8 Z1215 8) 24),(R u24 (R u8 Z1215 8) 24)⟩,⟨Z2136,Z5636,Z2136,Z2136⟩,⟨(R u122 Z2997 122),Z6578,(R u122 Z2997 122),(R u122 Z2997 122)⟩⟩,⟨⟨(R Z534 u12 12),Z4319,(R Z534 u12 12),(R Z534 u12 12)⟩,⟨(R u93 Z1490 93),Z5258,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2361 109),Z5782,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R u124 Z3297 124),Z6842,(R u124 Z3297 124),(R u124 Z3297 124)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4506,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5375,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2552 113),Z6082,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3572,Z7174,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3823,(R Z7748 u108 108),(R u1 Z100 1)⟩,⟨(R u93 Z1083 93),Z5081,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u109 (R u103 Z1912 103) 109),Z5527,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R (R Z2810 u39 39) u56 56),Z6430,(R (R Z2810 u39 39) u56 56),(R (R Z2810 u39 39) u56 56)⟩⟩,⟨⟨(R u103 Z345 103),Z4195,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨(R Z1330 u58 58),Z5192,(R Z1330 u58 58),(R Z1330 u58 58)⟩,⟨Z2198,Z5667,Z2198,Z2198⟩,⟨(R u124 Z3030 124),(R Z6614 u104 104),(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨Z555,Z4364,Z555,Z555⟩,⟨(R u29 Z1506 29),Z5284,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2412 109),Z5862,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3328,Z6903,Z3328,Z3328⟩⟩,⟨⟨Z926,Z4546,Z926,Z926⟩,⟨Z1752,Z5419,Z1752,Z1752⟩,⟨(R u49 Z2590 49),(R Z6138 u104 104),(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3620,(R Z7313 u108 108),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3710,(R Z7524 u108 108),(R u1 Z18 1)⟩,⟨Z980,Z4604,Z980,Z980⟩,⟨(R u103 Z1808 103),Z5445,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u120 Z2660 120),Z6216,(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩,⟨⟨(R u76 Z175 76),Z3879,(R (R Z7826 u64 64) u108 108),(R u76 Z175 76)⟩,⟨Z1148,Z5106,Z1148,Z1148⟩,⟨(R Z1974 u104 104),Z5567,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u120 Z2877 120),(R Z6520 u92 92),(R u120 Z2877 120),(R u120 Z2877 120)⟩⟩,⟨⟨(R u65 Z447 65),Z4235,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1406,Z5216,Z1406,Z1406⟩,⟨Z2244,Z5716,Z2244,Z2244⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z6688 u64 64),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R u80 Z708 80),Z4415,(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u29 Z1557 29),Z5326,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u49 Z2496 49),Z6006,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3430,(R Z7026 u64 64),Z3430,Z3430⟩⟩⟩,⟨⟨⟨Z35,Z3738,(R Z7578 u92 92),Z35⟩,⟨Z999,Z4691,Z999,Z999⟩,⟨Z1831,Z5474,Z1831,Z1831⟩,⟨(R u113 Z2713 113),Z6362,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z244,Z4134,Z244,Z244⟩,⟨(R Z1197 u88 88),Z5133,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u8 Z2043 8),Z5602,(R u8 Z2043 8),(R u8 Z2043 8)⟩,⟨(R u122 Z2978 122),Z6552,(R u122 Z2978 122),(R u122 Z2978 122)⟩⟩,⟨⟨(R u76 Z499 76),Z4280,(R u76 Z499 76),(R u76 Z499 76)⟩,⟨(R u29 Z1471 29),Z5238,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u109 Z2321 109),Z5755,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3237,Z6808,Z3237,Z3237⟩⟩,⟨⟨(R u80 (R u76 Z809 76) 80),Z4467,(R u80 (R u76 Z809 76) 80),(R u80 (R u76 Z809 76) 80)⟩,⟨(R u93 Z1595 93),Z5353,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u113 Z2519 113),(R Z6058 u92 92),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3496,(R Z7106 u64 64),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3797,(R (R (R Z7705 u92 92) u104 104) u108 108),(R u65 Z66 65)⟩,⟨(R Z1038 u88 88),Z5063,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R Z1867 u104 104),Z5511,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R u120 Z2771 120),(R Z6406 u92 92),(R u120 Z2771 120),(R u120 Z2771 120)⟩⟩,⟨⟨(R Z297 u72 72),Z4167,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨(R u29 Z1255 29),Z5158,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R Z2158 u46 46),Z5646,(R Z2158 u46 46),(R Z2158 u46 46)⟩,⟨Z3015,Z6588,Z3015,Z3015⟩⟩,⟨⟨(R u76 Z539 76),Z4327,(R u76 Z539 76),(R u76 Z539 76)⟩,⟨(R u93 Z1494 93),Z5263,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2365 109),Z5802,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨(R u124 Z3302 124),(R (R Z6856 u104 104) u108 108),(R u124 Z3302 124),(R u124 Z3302 124)⟩⟩,⟨⟨Z900,Z4516,Z900,Z900⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5381,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u122 (R u113 Z2556 113) 122),(R Z6099 u64 64),(R u122 (R u113 Z2556 113) 122),(R u122 (R u113 Z2556 113) 122)⟩,⟨Z3585,(R Z7207 u104 104),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3850,(R Z7758 u64 64),(R u1 Z104 1)⟩,⟨(R u24 Z1099 24),Z5087,(R u24 Z1099 24),(R u24 Z1099 24)⟩,⟨Z1936,Z5533,Z1936,Z1936⟩,⟨(R u120 Z2817 120),(R Z6447 u64 64),(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨(R u24 (R u8 Z356 8) 24),Z4200,(R u24 (R u8 Z356 8) 24),(R u24 (R u8 Z356 8) 24)⟩,⟨(R Z1354 u92 92),Z5196,(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨Z2210,Z5674,Z2210,Z2210⟩,⟨(R u124 Z3034 124),(R (R Z6626 u64 64) u104 104),(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨(R u80 (R u76 Z592 76) 80),Z4371,(R u80 (R u76 Z592 76) 80),(R u80 (R u76 Z592 76) 80)⟩,⟨(R u29 Z1510 29),Z5298,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u109 (R u103 Z2422 103) 109),Z5956,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨Z3337,Z6946,Z3337,Z3337⟩⟩,⟨⟨Z931,Z4551,Z931,Z931⟩,⟨Z1756,Z5424,Z1756,Z1756⟩,⟨(R u113 Z2604 113),Z6150,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3639,(R Z7354 u104 104),Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3718,Z7533,(R u65 Z22 65)⟩,⟨Z986,Z4650,Z986,Z986⟩,⟨Z1819,Z5452,Z1819,Z1819⟩,⟨(R u124 (R u120 Z2665 120) 124),Z6244,(R u124 (R u120 Z2665 120) 124),(R u124 (R u120 Z2665 120) 124)⟩⟩,⟨⟨Z183,Z3883,Z183,Z183⟩,⟨(R u24 Z1153 24),Z5113,(R u24 Z1153 24),(R u24 Z1153 24)⟩,⟨(R u103 Z2016 103),Z5575,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u120 (R (R Z2890 u88 88) u104 104) 120),Z6533,(R u120 (R (R Z2890 u88 88) u104 104) 120),(R u120 (R (R Z2890 u88 88) u104 104) 120)⟩⟩,⟨⟨Z478,Z4248,Z478,Z478⟩,⟨(R Z1410 u92 92),Z5222,(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R (R Z2267 u12 12) u60 60),Z5723,(R (R Z2267 u12 12) u60 60),(R (R Z2267 u12 12) u60 60)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6713,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z722,Z4420,Z722,Z722⟩,⟨(R u29 Z1567 29),Z5330,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2505 49),Z6014,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3455,Z7059,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3758,(R Z7589 u104 104),(R u1 Z39 1)⟩,⟨Z1003,Z4704,Z1003,Z1003⟩,⟨Z1835,Z5480,Z1835,Z1835⟩,⟨Z2742,(R Z6370 u104 104),Z2742,Z2742⟩⟩,⟨⟨(R u8 Z263 8),Z4139,(R u8 Z263 8),(R u8 Z263 8)⟩,⟨(R u24 Z1202 24),Z5139,(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨(R u45 Z2084 45),Z5608,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u124 (R u122 Z2985 122) 124),(R Z6565 u64 64),(R u124 (R u122 Z2985 122) 124),(R u124 (R u122 Z2985 122) 124)⟩⟩,⟨⟨Z504,Z4295,Z504,Z504⟩,⟨(R u29 Z1476 29),Z5246,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u109 Z2325 109),Z5768,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3261,(R Z6817 u64 64),Z3261,Z3261⟩⟩,⟨⟨(R u80 (R u76 Z822 76) 80),Z4474,(R u80 (R u76 Z822 76) 80),(R u80 (R u76 Z822 76) 80)⟩,⟨(R u24 Z1617 24),Z5363,(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨(R u49 Z2525 49),Z6066,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3505,(R Z7138 u108 108),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3811,Z7735,(R u65 Z70 65)⟩,⟨Z1042,Z5068,Z1042,Z1042⟩,⟨Z1871,Z5516,Z1871,Z1871⟩,⟨(R u120 Z2775 120),Z6414,(R u120 Z2775 120),(R u120 Z2775 120)⟩⟩,⟨⟨(R u8 Z302 8),Z4172,(R u8 Z302 8),(R u8 Z302 8)⟩,⟨(R u93 Z1287 93),Z5164,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2171,Z5656,Z2171,Z2171⟩,⟨(R Z3020 u60 60),(R Z6600 u64 64),(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨(R u76 Z544 76),Z4334,(R u76 Z544 76),(R u76 Z544 76)⟩,⟨(R u93 Z1498 93),Z5270,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 Z2385 45),Z5810,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨(R u124 (R u120 Z3307 120) 124),(R (R Z6868 u64 64) u108 108),(R u124 (R u120 Z3307 120) 124),(R u124 (R u120 Z3307 120) 124)⟩⟩,⟨⟨Z907,Z4526,Z907,Z907⟩,⟨Z1730,Z5389,Z1730,Z1730⟩,⟨(R u49 Z2576 49),Z6113,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3595,(R Z7249 u104 104),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3855,(R Z7772 u104 104),(R u65 Z118 65)⟩,⟨(R u24 Z1111 24),Z5091,(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨(R Z1945 u46 46),Z5540,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u120 (R u103 Z2821 103) 120),(R Z6496 u92 92),(R u120 (R u103 Z2821 103) 120),(R u120 (R u103 Z2821 103) 120)⟩⟩,⟨⟨(R u24 (R u8 Z363 8) 24),Z4207,(R u24 (R u8 Z363 8) 24),(R u24 (R u8 Z363 8) 24)⟩,⟨Z1368,Z5201,Z1368,Z1368⟩,⟨Z2229,Z5688,Z2229,Z2229⟩,⟨Z3042,(R Z6636 u108 108),Z3042,Z3042⟩⟩,⟨⟨(R (R (R u76 Z615 76) u92 92) u108 108),Z4379,(R (R (R u76 Z615 76) u92 92) u108 108),(R (R (R u76 Z615 76) u92 92) u108 108)⟩,⟨(R u93 Z1530 93),Z5306,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨Z2440,Z5976,Z2440,Z2440⟩,⟨Z3352,(R Z6958 u64 64),Z3352,Z3352⟩⟩,⟨⟨Z936,Z4564,Z936,Z936⟩,⟨Z1762,Z5430,Z1762,Z1762⟩,⟨(R u113 Z2614 113),Z6180,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3647,Z7492,Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3725,(R Z7540 u104 104),(R u65 Z26 65)⟩,⟨Z991,Z4656,Z991,Z991⟩,⟨Z1823,Z5458,Z1823,Z1823⟩,⟨(R u124 (R u120 Z2672 120) 124),Z6260,(R u124 (R u120 Z2672 120) 124),(R u124 (R u120 Z2672 120) 124)⟩⟩,⟨⟨(R u1 Z201 1),Z4123,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1161,Z5117,Z1161,Z1161⟩,⟨(R u103 Z2023 103),Z5586,(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨(R u122 (R u113 Z2927 113) 122),(R Z6540 u104 104),(R u122 (R u113 Z2927 113) 122),(R u122 (R u113 Z2927 113) 122)⟩⟩,⟨⟨(R u76 Z486 76),Z4254,(R u76 Z486 76),(R u76 Z486 76)⟩,⟨Z1415,Z5228,Z1415,Z1415⟩,⟨(R u109 Z2313 109),Z5736,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R (R (R Z3181 u46 46) u58 58) u64 64),(R Z6740 u104 104),(R (R (R Z3181 u46 46) u58 58) u64 64),(R (R (R Z3181 u46 46) u58 58) u64 64)⟩⟩,⟨⟨(R Z747 u16 16),Z4427,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u93 Z1581 93),Z5335,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2510 113),(R Z6028 u64 64),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3462,(R Z7084 u92 92),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3763,(R (R Z7605 u104 104) u108 108),(R u1 Z43 1)⟩,⟨(R u24 Z1007 24),Z4731,(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨Z1840,Z5494,Z1840,Z1840⟩,⟨(R Z2756 u56 56),Z6378,(R Z2756 u56 56),(R Z2756 u56 56)⟩⟩,⟨⟨Z283,Z4146,Z283,Z283⟩,⟨(R u24 (R u8 Z1207 8) 24),Z5146,(R u24 (R u8 Z1207 8) 24),(R u24 (R u8 Z1207 8) 24)⟩,⟨(R u109 Z2121 109),Z5616,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u122 Z2989 122),(R Z6570 u104 104),(R u122 Z2989 122),(R u122 Z2989 122)⟩⟩,⟨⟨Z525,Z4312,Z525,Z525⟩,⟨(R u93 Z1486 93),Z5251,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2357 109),Z5774,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3293,(R (R Z6838 u64 64) u92 92),Z3293,Z3293⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4493,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R (R Z1654 u88 88) u92 92),Z5368,(R (R Z1654 u88 88) u92 92),(R (R Z1654 u88 88) u92 92)⟩,⟨(R u49 Z2532 49),(R Z6074 u108 108),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3545,(R Z7146 u104 104),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3818,(R Z7742 u104 104),(R u1 Z90 1)⟩,⟨(R u93 Z1070 93),Z5074,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u109 (R u103 Z1899 103) 109),Z5522,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨Z2785,(R Z6422 u108 108),Z2785,Z2785⟩⟩,⟨⟨(R u103 Z341 103),Z4188,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1307,Z5178,Z1307,Z1307⟩,⟨(R Z2184 u108 108),Z5662,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R Z3024 u60 60),(R Z6606 u104 104),(R Z3024 u60 60),(R Z3024 u60 60)⟩⟩,⟨⟨(R u76 Z548 76),Z4348,(R u76 Z548 76),(R u76 Z548 76)⟩,⟨(R u29 Z1502 29),Z5278,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2398 45),Z5846,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3320,Z6891,Z3320,Z3320⟩⟩,⟨⟨Z922,Z4534,Z922,Z922⟩,⟨Z1737,Z5410,Z1737,Z1737⟩,⟨(R u49 Z2586 49),(R Z6128 u92 92),(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3615,(R Z7309 u92 92),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3866,(R (R Z7781 u64 64) u108 108),(R u65 Z128 65)⟩,⟨Z1140,Z5096,Z1140,Z1140⟩,⟨(R Z1950 u46 46),Z5546,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨Z2828,(R (R Z6504 u92 92) u104 104),Z2828,Z2828⟩⟩,⟨⟨(R u24 (R u8 Z372 8) 24),Z4212,(R u24 (R u8 Z372 8) 24),(R u24 (R u8 Z372 8) 24)⟩,⟨Z1380,Z5207,Z1380,Z1380⟩,⟨Z2235,Z5700,Z2235,Z2235⟩,⟨Z3051,(R (R Z6652 u64 64) u108 108),Z3051,Z3051⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4394,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1534 93),Z5315,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R (R (R Z2459 u16 16) u46 46) u64 64),Z5990,(R (R (R Z2459 u16 16) u46 46) u64 64),(R (R (R Z2459 u16 16) u46 46) u64 64)⟩,⟨Z3395,(R (R Z6985 u92 92) u108 108),Z3395,Z3395⟩⟩,⟨⟨Z959,Z4572,Z959,Z959⟩,⟨(R Z1787 u39 39),Z5434,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨Z2628,(R Z6192 u92 92),Z2628,Z2628⟩,⟨Z3665,(R Z7500 u64 64),Z3665,Z3665⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3677,(R (R Z7521 u64 64) u92 92),(R u1 Z9 1)⟩,⟨Z970,Z4595,Z970,Z970⟩,⟨(R u103 Z1798 103),Z5442,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R (R Z2653 u56 56) u60 60),(R Z6206 u108 108),(R (R Z2653 u56 56) u60 60),(R (R Z2653 u56 56) u60 60)⟩⟩,⟨⟨(R u8 Z147 8),Z3876,(R (R (R Z7802 u64 64) u104 104) u108 108),(R u8 Z147 8)⟩,⟨(R Z1145 u88 88),Z5103,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R Z1971 u104 104),Z5554,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u120 Z2867 120),(R Z6514 u92 92),(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨(R u65 Z440 65),Z4227,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1386,Z5212,Z1386,Z1386⟩,⟨(R Z2240 u108 108),Z5711,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u124 (R (R Z3103 u92 92) u108 108) 124),(R Z6672 u64 64),(R u124 (R (R Z3103 u92 92) u108 108) 124),(R u124 (R (R Z3103 u92 92) u108 108) 124)⟩⟩,⟨⟨(R (R Z694 u16 16) u46 46),Z4403,(R (R Z694 u16 16) u46 46),(R (R Z694 u16 16) u46 46)⟩,⟨(R u29 Z1554 29),Z5321,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2490 49),(R Z6000 u104 104),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3425,(R Z7010 u104 104),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3733,(R Z7546 u108 108),(R u65 Z31 65)⟩,⟨(R u24 Z996 24),Z4676,(R u24 Z996 24),(R u24 Z996 24)⟩,⟨Z1828,Z5468,Z1828,Z1828⟩,⟨(R u49 Z2694 49),(R Z6292 u64 64),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u65 Z227 65),Z4130,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1193,Z5127,Z1193,Z1193⟩,⟨(R (R u103 Z2028 103) u104 104),Z5598,(R (R u103 Z2028 103) u104 104),(R (R u103 Z2028 103) u104 104)⟩,⟨(R u124 (R u122 Z2973 122) 124),Z6546,(R u124 (R u122 Z2973 122) 124),(R u124 (R u122 Z2973 122) 124)⟩⟩,⟨⟨(R u76 Z496 76),Z4270,(R u76 Z496 76),(R u76 Z496 76)⟩,⟨(R (R Z1438 u12 12) u60 60),Z5235,(R (R Z1438 u12 12) u60 60),(R (R Z1438 u12 12) u60 60)⟩,⟨(R u109 Z2318 109),Z5745,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R Z3233 u64 64),(R Z6799 u108 108),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z776,Z4452,Z776,Z776⟩,⟨(R u93 Z1592 93),Z5342,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2516 113),Z6046,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3489,Z7089,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3773,(R (R Z7690 u92 92) u108 108),(R u65 Z63 65)⟩,⟨Z1031,Z5060,Z1031,Z1031⟩,⟨Z1860,Z5508,Z1860,Z1860⟩,⟨Z2768,(R Z6398 u64 64),Z2768,Z2768⟩⟩,⟨⟨(R Z294 u72 72),Z4155,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R u24 (R u8 Z1218 8) 24),Z5152,(R u24 (R u8 Z1218 8) 24),(R u24 (R u8 Z1218 8) 24)⟩,⟨Z2140,Z5638,Z2140,Z2140⟩,⟨Z2999,Z6580,Z2999,Z2999⟩⟩,⟨⟨(R Z535 u12 12),Z4322,(R Z535 u12 12),(R Z535 u12 12)⟩,⟨(R u93 Z1491 93),Z5259,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2362 109),Z5788,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨(R u120 Z3298 120),(R Z6848 u104 104),(R u120 Z3298 120),(R u120 Z3298 120)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4507,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5376,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u122 (R u113 Z2553 113) 122),Z6084,(R u122 (R u113 Z2553 113) 122),(R u122 (R u113 Z2553 113) 122)⟩,⟨Z3575,Z7202,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3824,(R Z7749 u108 108),(R u1 Z101 1)⟩,⟨Z1091,Z5082,Z1091,Z1091⟩,⟨Z1924,Z5530,Z1924,Z1924⟩,⟨(R Z2813 u39 39),Z6432,(R Z2813 u39 39),(R Z2813 u39 39)⟩⟩,⟨⟨(R u103 Z346 103),Z4196,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨(R Z1332 u58 58),Z5193,(R Z1332 u58 58),(R Z1332 u58 58)⟩,⟨Z2199,Z5670,Z2199,Z2199⟩,⟨(R u124 Z3031 124),(R Z6616 u104 104),(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨Z556,Z4366,Z556,Z556⟩,⟨(R u29 Z1507 29),Z5293,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z5868,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3330,(R Z6909 u104 104),Z3330,Z3330⟩⟩,⟨⟨Z927,Z4547,Z927,Z927⟩,⟨Z1753,Z5420,Z1753,Z1753⟩,⟨(R u49 Z2591 49),(R Z6140 u104 104),(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3632,Z7314,Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3712,Z7525,(R u65 Z19 65)⟩,⟨Z983,Z4615,Z983,Z983⟩,⟨(R u103 Z1809 103),Z5447,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u120 Z2661 120),Z6228,(R u120 Z2661 120),(R u120 Z2661 120)⟩⟩,⟨⟨(R u76 Z176 76),Z3880,(R u76 Z176 76),(R u76 Z176 76)⟩,⟨(R u24 Z1149 24),Z5108,(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨Z1975,Z5570,Z1975,Z1975⟩,⟨(R u120 (R Z2887 u104 104) 120),(R Z6528 u92 92),(R u120 (R Z2887 u104 104) 120),(R u120 (R Z2887 u104 104) 120)⟩⟩,⟨⟨Z455,Z4236,Z455,Z455⟩,⟨(R Z1407 u92 92),Z5217,(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨Z2247,Z5718,Z2247,Z2247⟩,⟨(R u109 (R u93 Z3141 93) 109),Z6696,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u80 Z710 80),Z4416,(R u80 Z710 80),(R u80 Z710 80)⟩,⟨(R u29 Z1564 29),Z5327,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2497 49),Z6008,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3451,(R Z7030 u64 64),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3739,(R Z7582 u92 92),(R u1 Z36 1)⟩,⟨(R u24 Z1000 24),Z4692,(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨Z1832,Z5475,Z1832,Z1832⟩,⟨(R u113 Z2719 113),Z6364,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z247,Z4135,Z247,Z247⟩,⟨(R Z1198 u88 88),Z5136,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u8 Z2045 8),Z5603,(R u8 Z2045 8),(R u8 Z2045 8)⟩,⟨(R u122 Z2979 122),Z6554,(R u122 Z2979 122),(R u122 Z2979 122)⟩⟩,⟨⟨(R u76 Z500 76),Z4288,(R u76 Z500 76),(R u76 Z500 76)⟩,⟨(R u29 Z1472 29),Z5240,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u109 Z2322 109),Z5756,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3258,(R Z6810 u104 104),Z3258,Z3258⟩⟩,⟨⟨(R u80 (R u76 Z810 76) 80),Z4469,(R u80 (R u76 Z810 76) 80),(R u80 (R u76 Z810 76) 80)⟩,⟨Z1604,Z5357,Z1604,Z1604⟩,⟨(R u113 Z2521 113),(R Z6060 u92 92),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3498,(R (R Z7127 u64 64) u92 92),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3799,(R (R (R Z7717 u64 64) u92 92) u108 108),(R u65 Z67 65)⟩,⟨(R Z1039 u92 92),Z5064,(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨(R Z1868 u108 108),Z5512,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u120 Z2772 120),(R Z6408 u92 92),(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨Z298,Z4168,Z298,Z298⟩,⟨Z1278,Z5159,Z1278,Z1278⟩,⟨(R (R Z2159 u46 46) u58 58),Z5652,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨Z3016,Z6596,Z3016,Z3016⟩⟩,⟨⟨(R u76 Z541 76),Z4328,(R u76 Z541 76),(R u76 Z541 76)⟩,⟨(R u93 Z1495 93),Z5266,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨Z2381,Z5805,Z2381,Z2381⟩,⟨(R u124 Z3303 124),(R Z6857 u104 104),(R u124 Z3303 124),(R u124 Z3303 124)⟩⟩,⟨⟨Z901,Z4518,Z901,Z901⟩,⟨Z1712,Z5384,Z1712,Z1712⟩,⟨(R u122 (R u113 Z2557 113) 122),Z6102,(R u122 (R u113 Z2557 113) 122),(R u122 (R u113 Z2557 113) 122)⟩,⟨Z3586,(R Z7208 u108 108),Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3852,(R (R Z7769 u104 104) u108 108),(R u65 Z115 65)⟩,⟨Z1102,Z5088,Z1102,Z1102⟩,⟨Z1937,Z5535,Z1937,Z1937⟩,⟨(R u120 Z2818 120),(R Z6448 u64 64),(R u120 Z2818 120),(R u120 Z2818 120)⟩⟩,⟨⟨(R u8 Z357 8),Z4202,(R u8 Z357 8),(R u8 Z357 8)⟩,⟨Z1360,Z5197,Z1360,Z1360⟩,⟨Z2211,Z5675,Z2211,Z2211⟩,⟨(R u124 Z3035 124),(R (R Z6628 u64 64) u104 104),(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨(R u76 Z593 76),Z4374,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u93 Z1527 93),Z5301,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 (R u103 Z2423 103) 109),Z5958,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨Z3339,(R Z6951 u104 104),Z3339,Z3339⟩⟩,⟨⟨Z932,Z4552,Z932,Z932⟩,⟨Z1759,Z5425,Z1759,Z1759⟩,⟨(R u113 Z2605 113),Z6152,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3641,(R Z7363 u108 108),Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3719,Z7534,(R u65 Z23 65)⟩,⟨Z988,Z4651,Z988,Z988⟩,⟨Z1820,Z5454,Z1820,Z1820⟩,⟨(R u120 Z2666 120),(R Z6250 u92 92),(R u120 Z2666 120),(R u120 Z2666 120)⟩⟩,⟨⟨(R u76 Z187 76),Z3885,(R u76 Z187 76),(R u76 Z187 76)⟩,⟨(R u24 Z1154 24),Z5114,(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨(R u103 Z2020 103),Z5576,(R u103 Z2020 103),(R u103 Z2020 103)⟩,⟨(R u120 (R (R Z2891 u88 88) u104 104) 120),Z6534,(R u120 (R (R Z2891 u88 88) u104 104) 120),(R u120 (R (R Z2891 u88 88) u104 104) 120)⟩⟩,⟨⟨Z479,Z4250,Z479,Z479⟩,⟨(R Z1411 u92 92),Z5224,(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u45 Z2303 45),Z5724,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3158,(R Z6723 u104 104),Z3158,Z3158⟩⟩,⟨⟨Z724,Z4422,Z724,Z724⟩,⟨(R u29 Z1568 29),Z5331,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2506 113),Z6016,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3456,(R Z7061 u108 108),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3759,(R Z7590 u108 108),(R u1 Z40 1)⟩,⟨Z1004,Z4706,Z1004,Z1004⟩,⟨Z1836,Z5489,Z1836,Z1836⟩,⟨Z2743,(R Z6371 u104 104),Z2743,Z2743⟩⟩,⟨⟨Z267,Z4140,Z267,Z267⟩,⟨(R u24 Z1203 24),Z5141,(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨(R u109 Z2110 109),Z5611,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u124 (R u122 Z2986 122) 124),(R Z6567 u64 64),(R u124 (R u122 Z2986 122) 124),(R u124 (R u122 Z2986 122) 124)⟩⟩,⟨⟨Z510,Z4296,Z510,Z510⟩,⟨(R u29 Z1483 29),Z5247,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2326 109),Z5769,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3263,(R Z6829 u92 92),Z3263,Z3263⟩⟩,⟨⟨(R u80 (R Z827 u72 72) 80),Z4476,(R u80 (R Z827 u72 72) 80),(R u80 (R Z827 u72 72) 80)⟩,⟨(R (R Z1629 u16 16) u64 64),Z5364,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u49 Z2526 49),Z6068,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3506,Z7139,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3813,Z7737,(R u65 Z71 65)⟩,⟨(R u29 Z1044 29),Z5071,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u45 Z1879 45),Z5519,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R u120 Z2776 120),Z6416,(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨(R u8 Z305 8),Z4183,(R u8 Z305 8),(R u8 Z305 8)⟩,⟨(R u93 Z1292 93),Z5173,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u122 Z2179 122),Z5657,(R u122 Z2179 122),(R u122 Z2179 122)⟩,⟨(R Z3021 u60 60),(R (R Z6601 u104 104) u108 108),(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩,⟨⟨(R u76 Z545 76),Z4336,(R u76 Z545 76),(R u76 Z545 76)⟩,⟨(R u93 Z1499 93),Z5272,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2386 45),Z5816,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨(R u124 (R u120 Z3308 120) 124),Z6884,(R u124 (R u120 Z3308 120) 124),(R u124 (R u120 Z3308 120) 124)⟩⟩,⟨⟨Z908,Z4527,Z908,Z908⟩,⟨Z1731,Z5403,Z1731,Z1731⟩,⟨(R u49 Z2577 49),Z6115,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3596,(R Z7256 u64 64),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3856,(R (R Z7775 u64 64) u104 104),(R u65 Z125 65)⟩,⟨Z1114,Z5092,Z1114,Z1114⟩,⟨(R Z1946 u46 46),Z5541,(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u120 Z2822 120),(R Z6498 u92 92),(R u120 Z2822 120),(R u120 Z2822 120)⟩⟩,⟨⟨(R u24 (R u8 Z365 8) 24),Z4208,(R u24 (R u8 Z365 8) 24),(R u24 (R u8 Z365 8) 24)⟩,⟨Z1369,Z5202,Z1369,Z1369⟩,⟨Z2230,Z5691,Z2230,Z2230⟩,⟨Z3043,(R Z6640 u108 108),Z3043,Z3043⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4380,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1531 93),Z5312,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R (R Z2456 u46 46) u64 64),Z5978,(R (R Z2456 u46 46) u64 64),(R (R Z2456 u46 46) u64 64)⟩,⟨Z3355,(R Z6963 u104 104),Z3355,Z3355⟩⟩,⟨⟨Z941,Z4565,Z941,Z941⟩,⟨Z1763,Z5431,Z1763,Z1763⟩,⟨(R u113 Z2615 113),Z6182,(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3649,(R Z7493 u104 104),Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3726,(R Z7541 u104 104),(R u65 Z27 65)⟩,⟨Z992,Z4667,Z992,Z992⟩,⟨Z1824,Z5459,Z1824,Z1824⟩,⟨(R u120 Z2673 120),(R Z6268 u108 108),(R u120 Z2673 120),(R u120 Z2673 120)⟩⟩,⟨⟨(R u1 Z206 1),Z4124,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1167,Z5118,Z1167,Z1167⟩,⟨(R (R u103 Z2024 103) u104 104),Z5587,(R (R u103 Z2024 103) u104 104),(R (R u103 Z2024 103) u104 104)⟩,⟨(R u122 (R u113 Z2928 113) 122),(R Z6541 u108 108),(R u122 (R u113 Z2928 113) 122),(R u122 (R u113 Z2928 113) 122)⟩⟩,⟨⟨(R u76 Z488 76),Z4258,(R u76 Z488 76),(R u76 Z488 76)⟩,⟨Z1418,Z5229,Z1418,Z1418⟩,⟨(R u109 Z2314 109),Z5737,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R (R Z3182 u46 46) u64 64),(R Z6741 u108 108),(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩,⟨⟨(R Z748 u16 16),Z4432,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u93 Z1582 93),Z5338,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2511 113),Z6030,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3463,Z7085,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3764,(R Z7612 u108 108),(R u1 Z44 1)⟩,⟨(R u24 Z1008 24),Z4732,(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨Z1844,Z5497,Z1844,Z1844⟩,⟨(R Z2757 u56 56),Z6380,(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z290,Z4147,Z290,Z290⟩,⟨(R u24 (R u8 Z1209 8) 24),Z5147,(R u24 (R u8 Z1209 8) 24),(R u24 (R u8 Z1209 8) 24)⟩,⟨(R u109 Z2122 109),Z5620,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u122 Z2990 122),(R Z6572 u104 104),(R u122 Z2990 122),(R u122 Z2990 122)⟩⟩,⟨⟨Z530,Z4314,Z530,Z530⟩,⟨(R u93 Z1487 93),Z5253,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2358 109),Z5777,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3294,Z6839,Z3294,Z3294⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4495,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5371,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2549 113),(R Z6076 u108 108),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3555,(R (R Z7151 u64 64) u104 104),Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3820,(R Z7743 u104 104),(R u1 Z91 1)⟩,⟨(R u93 Z1076 93),Z5077,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u109 Z1905 109),Z5523,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2787,(R Z6424 u108 108),Z2787,Z2787⟩⟩,⟨⟨(R u103 Z342 103),Z4190,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1310,Z5181,Z1310,Z1310⟩,⟨Z2189,Z5663,Z2189,Z2189⟩,⟨(R u124 Z3026 124),(R Z6608 u104 104),(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨Z550,Z4351,Z550,Z550⟩,⟨(R u29 Z1503 29),Z5279,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2409 109),Z5852,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3323,(R Z6893 u104 104),Z3323,Z3323⟩⟩,⟨⟨Z923,Z4535,Z923,Z923⟩,⟨Z1749,Z5411,Z1749,Z1749⟩,⟨(R u49 Z2587 49),Z6130,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3616,Z7310,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3868,(R (R Z7797 u104 104) u108 108),(R u65 Z129 65)⟩,⟨Z1141,Z5097,Z1141,Z1141⟩,⟨Z1957,Z5549,Z1957,Z1957⟩,⟨(R u103 Z2829 103),(R (R Z6506 u92 92) u108 108),(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R (R u8 Z375 8) u16 16),Z4215,(R (R u8 Z375 8) u16 16),(R (R u8 Z375 8) u16 16)⟩,⟨Z1382,Z5208,Z1382,Z1382⟩,⟨(R Z2236 u108 108),Z5701,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u124 (R u122 Z3079 122) 124),Z6654,(R u124 (R u122 Z3079 122) 124),(R u124 (R u122 Z3079 122) 124)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4396,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1535 93),Z5316,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R (R (R Z2461 u16 16) u46 46) u64 64),Z5992,(R (R (R Z2461 u16 16) u46 46) u64 64),(R (R (R Z2461 u16 16) u46 46) u64 64)⟩,⟨Z3413,(R (R Z6991 u64 64) u92 92),Z3413,Z3413⟩⟩,⟨⟨Z960,Z4583,Z960,Z960⟩,⟨(R Z1788 u39 39),Z5436,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R (R Z2649 u56 56) u60 60),Z6196,(R (R Z2649 u56 56) u60 60),(R (R Z2649 u56 56) u60 60)⟩,⟨Z3668,(R Z7513 u92 92),Z3668,Z3668⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32052 ok32052)
