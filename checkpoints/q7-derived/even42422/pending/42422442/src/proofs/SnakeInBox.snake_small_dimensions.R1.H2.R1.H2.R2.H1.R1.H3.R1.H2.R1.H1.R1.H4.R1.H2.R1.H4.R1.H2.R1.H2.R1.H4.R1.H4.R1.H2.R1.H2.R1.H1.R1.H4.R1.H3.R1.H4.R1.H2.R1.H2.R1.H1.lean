import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H2_R1_H2_R1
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
private def s41855 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 2056427) (lf 8707691942095406694412) (lf 57349)) (node (lf 1368227) (lf 819740898585133084) (lf 1107993269063565380) (lf 1368227)) (node (lf 8523341879) (lf 8264961085922410414108) (lf 8523341879) (lf 8523341879)) (node (lf 6510321741) (lf 738668412469018638) (lf 6510321741) (lf 6510321741))) (node (node (lf 11208417415) (lf 3375389) (lf 882786895388868628) (lf 11208417415)) (node (lf 11745468587) (lf 878307492533633076) (lf 11745468587) (lf 11745468587)) (node (lf 57729259986953) (lf 1135012670488936512) (lf 57729259986953) (lf 57729259986953)) (node (lf 1990851) (lf 138001997414448) (lf 1990851) (lf 1990851))) (node (node (lf 96216999387275) (lf 3162439) (lf 8707800033984021921814) (lf 96216999387275)) (node (lf 1369129474381414416) (lf 1144031966183538774) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 8707854109071898132620) (lf 7379517383576880857140) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1908905) (lf 6124949611188743929864) (lf 1908905) (lf 1908905))) (node (node (lf 954862087049461892) (lf 3195253) (lf 891813885987192880) (lf 954862087049461892)) (node (lf 9076653869361651826838) (lf 7896071233846752313360) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14295916741) (lf 8265105225299742343240) (lf 14295916741) (lf 14295916741)) (node (lf 64329148440629) (lf 7674737322161552801800) (lf 64329148440629) (lf 64329148440629)))) (node (node (node (lf 1335431) (lf 70927023726655) (lf 9076842996352382992396) (lf 1335431)) (node (lf 125906229502117) (lf 963877533110681628) (lf 9076843033735778336848) (lf 125906229502117)) (node (lf 8657575985) (lf 7822338307344378200092) (lf 8657575985) (lf 8657575985)) (node (lf 16980353229) (lf 137998641790996) (lf 16980353229) (lf 16980353229))) (node (node (lf 900812293645844612) (lf 3260711) (lf 8560172037099036901396) (lf 900812293645844612)) (node (lf 90673421184014633310388236) (lf 1008913531129298998) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 128107132035269) (lf 1135030262674980960) (lf 128107132035269) (lf 128107132035269)) (node (lf 15638241477) (lf 1130534360702631992) (lf 15638241477) (lf 15638241477))) (node (node (lf 44533509398543) (lf 3539279) (lf 1044925280483147812) (lf 44533509398543)) (node (lf 64324987297813) (lf 7526974222785304559632) (lf 64324987297813) (lf 64324987297813)) (node (lf 12322848423588385046542) (lf 7896161325630509187124) (lf 12322848423588385046542) (lf 12322848423588385046542)) (node (lf 13429788191944845590604) (lf 666607514862911496) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 466967) (lf 3506557) (lf 1071965570347876400) (lf 466967)) (node (lf 12416622761) (lf 8265096187314162008080) (lf 12416622761) (lf 12416622761)) (node (lf 12618104422856248672326) (lf 9371954912317672259668) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 16443547829) (lf 9076861008551869251592) (lf 16443547829) (lf 16443547829)))) (node (node (node (lf 2483200005) (lf 70926889394241) (lf 9076536752677232869390) (lf 2483200005)) (node (lf 96218610196615) (lf 109962438402120) (lf 96218610196615) (lf 96218610196615)) (node (lf 1613893) (lf 900814494748966956) (lf 1613893) (lf 1613893)) (node (lf 2089183) (lf 1130504671606538262) (lf 2089183) (lf 2089183))) (node (node (lf 42333143965709) (lf 3244337) (lf 8707908119275567382548) (lf 42333143965709)) (node (lf 1062952877763625100) (lf 1135012670153392192) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1053954476615417994) (lf 8265006130714777223212) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 7449927719) (lf 1130533262130511942) (lf 7449927719) (lf 7449927719))) (node (node (lf 936828446616682632) (lf 3440987) (lf 8560181053094384680996) (lf 936828446616682632)) (node (lf 6936804533563976614036) (lf 1134999474738790416) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 114912724066449) (lf 7896125297933001785398) (lf 114912724066449) (lf 114912724066449)) (node (lf 8523735147) (lf 8559964864919107715080) (lf 8523735147) (lf 8523735147))) (node (node (lf 121506572181645) (lf 92369916657680) (lf 7674737348549831868472) (lf 121506572181645)) (node (lf 1564843) (lf 1134999475544096796) (lf 1564843) (lf 1564843)) (node (lf 15101255893) (lf 1130494775062216712) (lf 15101255893) (lf 15101255893)) (node (lf 13798700558169410289718) (lf 7674512144379207122956) (lf 13798700558169410289718) (lf 13798700558169410289718)))) (node (node (node (lf 1543577607) (lf 3211529) (lf 6789077440436839301140) (lf 1543577607)) (node (lf 128104447402121) (lf 900827139401121836) (lf 128104447402121) (lf 128104447402121)) (node (lf 6912925767) (lf 918833291304992820) (lf 6912925767) (lf 6912925767)) (node (lf 843811) (lf 137999716188196) (lf 843811) (lf 843811))) (node (node (lf 95118293082253) (lf 3391803) (lf 8560117995003019984918) (lf 95118293082253)) (node (lf 131403384971407) (lf 963882476215304259) (lf 131403384971407) (lf 131403384971407)) (node (lf 114912724082885) (lf 7896026214343152943150) (lf 114912724082885) (lf 114912724082885)) (node (lf 1621353597059760200) (lf 138004279591016) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 3557007381) (lf 3211625) (lf 9076861023945032040484) (lf 3557007381)) (node (lf 93696104730989123407757334) (lf 7379508356586416799760) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 16309215443) (lf 8265060184905422045248) (lf 16309215443) (lf 16309215443)) (node (lf 130857723298000) (lf 74775381016584) (lf 130857723298000) (lf 130857723298000))) (node (node (lf 532509) (lf 963849490866397200) (lf 8707755023276515573828) (lf 532509)) (node (lf 12953559221) (lf 7379481341585722294300) (lf 12953559221) (lf 12953559221)) (node (lf 679963) (lf 1130485979237498892) (lf 679963) (lf 679963)) (node (lf 2023657) (lf 7231871351402665394188) (lf 2023657) (lf 2023657))))) (node (node (node (node (lf 548869) (lf 114852675792889672658419804) (lf 8707745985290935238668) (lf 548869)) (node (lf 29140078338053) (lf 878307490923020316) (lf 9002947965552190685254) (lf 29140078338053)) (node (lf 1581247) (lf 7527136358968959959068) (lf 1581247) (lf 1581247)) (node (lf 8389369941) (lf 1130511268139532302) (lf 8389369941) (lf 8389369941))) (node (node (lf 4899086345) (lf 3490077) (lf 1062930883168043028) (lf 4899086345)) (node (lf 15772016811) (lf 954870335466537012) (lf 15772016811) (lf 15772016811)) (node (lf 57729796874249) (lf 963880282695057480) (lf 57729796874249) (lf 57729796874249)) (node (lf 7315726437) (lf 138004547862576) (lf 7315726437) (lf 7315726437))) (node (node (lf 11745222795) (lf 3457353) (lf 8707908120375079010326) (lf 11745222795)) (node (lf 12282405043) (lf 1144037461594194016) (lf 12282405043) (lf 12282405043)) (node (lf 5436432399) (lf 7527136372163099492404) (lf 5436432399) (lf 5436432399)) (node (lf 7449976939) (lf 7305541231908302716936) (lf 7449976939) (lf 7449976939))) (node (node (lf 47832446984211) (lf 3252619) (lf 1071957873766367280) (lf 47832446984211)) (node (lf 3825655861) (lf 7527172381168909221904) (lf 3825655861) (lf 3825655861)) (node (lf 14832803989) (lf 9372081006510169096264) (lf 14832803989) (lf 14832803989)) (node (lf 13724936101522781798484) (lf 9076689871766028861448) (lf 13724936101522781798484) (lf 13724936101522781798484)))) (node (node (node (lf 1597579) (lf 115457138711704186634616894) (lf 5534689832924518449166) (lf 1597579)) (node (lf 8412490009117514285188) (lf 1134996726765027356) (lf 9076861061328427384936) (lf 8412490009117514285188)) (node (lf 106115624304824) (lf 9371864809538799108124) (lf 106115624304824) (lf 106115624304824)) (node (lf 1826911) (lf 1130517865612050452) (lf 1826911) (lf 1826911))) (node (node (lf 1006739467) (lf 3391789) (lf 9076680871163843870740) (lf 1006739467)) (node (lf 95119232770189) (lf 918839882200670272) (lf 95119232770189) (lf 95119232770189)) (node (lf 128106595131529) (lf 7379481350381815316524) (lf 128106595131529) (lf 128106595131529)) (node (lf 15906676901) (lf 891820483057057819) (lf 15906676901) (lf 15906676901))) (node (node (lf 3288473613) (lf 3424597) (lf 1107975676205858852) (lf 3288473613)) (node (lf 93091568007182266614972436) (lf 9297861653864642740240) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 12322920488879004368910) (lf 9371954894725486215220) (lf 12322920488879004368910) (lf 12322920488879004368910)) (node (lf 15906726093) (lf 7674512142180183867400) (lf 15906726093) (lf 15906726093))) (node (node (lf 3825377289) (lf 3408255) (lf 1107999865461932080) (lf 3825377289)) (node (lf 499739) (lf 9298167898639304491024) (lf 499739) (lf 499739)) (node (lf 12618104422856248573974) (lf 9372081019704308629600) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 139104664330421) (lf 6124958620587021942796) (lf 139104664330421) (lf 139104664330421)))) (node (node (node (lf 10000343173) (lf 3187075) (lf 78073915899918) (lf 10000343173)) (node (lf 100617059360903) (lf 116559508168788) (lf 100617059360903) (lf 100617059360903)) (node (lf 97926681079912863791333380) (lf 819750800967778350) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 8657838161) (lf 1130531059885998102) (lf 8657838161) (lf 8657838161))) (node (node (lf 42334217805837) (lf 3424565) (lf 1062930884510711828) (lf 42334217805837)) (node (lf 26941189316623) (lf 1144019869408149568) (lf 26941189316623) (lf 26941189316623)) (node (lf 51132727140421) (lf 8265042159511796252716) (lf 51132727140421) (lf 51132727140421)) (node (lf 16040927463) (lf 108860241657883) (lf 16040927463) (lf 16040927463))) (node (node (lf 114358941221000) (lf 3318163) (lf 9076689887159191650340) (lf 114358941221000)) (node (lf 9002857884217955877012) (lf 7527046280379342618640) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 15101206729) (lf 8265096208204882935862) (lf 15101206729) (lf 15101206729)) (node (lf 17114718443) (lf 738665108900970504) (lf 17114718443) (lf 17114718443))) (node (node (lf 120956816359564) (lf 810737552788455440) (lf 891813889879621688) (lf 120956816359564)) (node (lf 2056363) (lf 6715389547731715719196) (lf 2056363) (lf 2056363)) (node (lf 1761481) (lf 1130511267736879112) (lf 1761481) (lf 1761481)) (node (lf 17114783975) (lf 7305586270103599759372) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 2617368583) (lf 3457291) (lf 8559964871516177481748) (lf 2617368583)) (node (lf 128105521160329) (lf 1008913530458210348) (lf 128105521160329) (lf 128105521160329)) (node (lf 127008023044231) (lf 1144013272673927220) (lf 127008023044231) (lf 127008023044231)) (node (lf 1892581) (lf 1130511269750145062) (lf 1892581) (lf 1892581))) (node (node (lf 112710479093893) (lf 3522875) (lf 8560172038198548529174) (lf 112710479093893)) (node (lf 1071961176664260774) (lf 1135019264605519939) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 112713566560397) (lf 7527136368864564609070) (lf 112713566560397) (lf 112713566560397)) (node (lf 197919140266056) (lf 1108015258960576620) (lf 197919140266056) (lf 197919140266056))) (node (node (lf 46732801187861) (lf 3342697) (lf 7305793449980110340134) (lf 46732801187861)) (node (lf 105015777091751) (lf 8264952072126085890064) (lf 105015777091751) (lf 105015777091751)) (node (lf 1744981) (lf 8265096213702441074752) (lf 1744981) (lf 1744981)) (node (lf 7986913395) (lf 8560117987306438590472) (lf 7986913395) (lf 7986913395))) (node (node (lf 6510092317) (lf 1134986279256612880) (lf 8560226106682844512324) (lf 6510092317)) (node (lf 12685058221) (lf 9297942725255005323292) (lf 12685058221) (lf 12685058221)) (node (lf 1810643) (lf 1130511268005314572) (lf 1810643) (lf 1810643)) (node (lf 16443580601) (lf 747674512547692556) (lf 16443580601) (lf 16443580601))))) (node (node (node (node (lf 77978150488493595035746308) (lf 139104664527037) (lf 8560181039900245147660) (lf 77978150488493595035746308)) (node (lf 10773348927598900822020) (lf 918823944650850332) (lf 9076843028238220197958) (lf 10773348927598900822020)) (node (lf 17114325175) (lf 9298023790048298139676) (lf 17114325175) (lf 17114325175)) (node (lf 8389369885) (lf 1130533258372415502) (lf 8389369885) (lf 8389369885))) (node (node (lf 110512261111943) (lf 3195173) (lf 7231952420594004721684) (lf 110512261111943)) (node (lf 59926403964941) (lf 1008913530995081268) (lf 59926403964941) (lf 59926403964941)) (node (lf 110514274869385) (lf 954875282463555660) (lf 110514274869385) (lf 110514274869385)) (node (lf 7852630117) (lf 138005219033136) (lf 7852630117) (lf 7852630117))) (node (node (lf 9346855575561) (lf 3457357) (lf 7305658340891777351716) (lf 9346855575561)) (node (lf 16308953267) (lf 1144052852273938499) (lf 16308953267) (lf 16308953267)) (node (lf 6376005647) (lf 9298023803242437673012) (lf 6376005647) (lf 6376005647)) (node (lf 15906726059) (lf 9002641686692668473352) (lf 15906726059) (lf 15906726059))) (node (node (lf 12282159239) (lf 3449251) (lf 1044942872669356080) (lf 12282159239)) (node (lf 106115288719541) (lf 9298059812248247402512) (lf 106115288719541) (lf 106115288719541)) (node (lf 121510330671253) (lf 9371900864724097204300) (lf 121510330671253) (lf 121510330671253)) (node (lf 16443662549) (lf 8781587002582412951560) (lf 16443662549) (lf 16443662549)))) (node (node (node (lf 1089541) (lf 1148555360443678942) (lf 738668407435853838) (lf 1089541)) (node (lf 30239724199943) (lf 1144000075715338268) (lf 9076897092324469669996) (lf 30239724199943)) (node (lf 565315) (lf 8265105201110486532124) (lf 565315) (lf 565315)) (node (lf 778327) (lf 1071938082556829716) (lf 778327) (lf 778327))) (node (node (lf 13624254603) (lf 3522861) (lf 8707754996888236507156) (lf 13624254603)) (node (lf 130304812884133) (lf 954870336271843392) (lf 130304812884133) (lf 130304812884133)) (node (lf 8560226109437932765320) (lf 9297969755648862617644) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 9003074085041038983332) (lf 1130531062973005892) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 5435957257) (lf 3359063) (lf 8560118002699601379364) (lf 5435957257)) (node (lf 134702322573477) (lf 810740301567524880) (lf 134702322573477) (lf 134702322573477)) (node (lf 5436448785) (lf 7896071254737473241142) (lf 5436448785) (lf 5436448785)) (node (lf 15906676909) (lf 9002677715489687502856) (lf 15906676909) (lf 15906676909))) (node (node (lf 221203) (lf 3539327) (lf 130850474541104) (lf 221203)) (node (lf 417819) (lf 810740302372831260) (lf 417819) (lf 417819)) (node (lf 14967038151) (lf 137999849668635) (lf 14967038151) (lf 14967038151)) (node (lf 69826975260759) (lf 8559928838321111941132) (lf 69826975260759) (lf 69826975260759)))) (node (node (node (lf 11074117765) (lf 3318163) (lf 9076689875064563744782) (lf 11074117765)) (node (lf 8486285992611741450374) (lf 123158389915744) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 8412670172896167502018) (lf 954858789789138990) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 123709958095056) (lf 137998776664086) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 86321394720907) (lf 3359031) (lf 7674584207470803320854) (lf 86321394720907)) (node (lf 34637770711055) (lf 963880277192015939) (lf 34637770711055) (lf 34637770711055)) (node (lf 59929625468997) (lf 8265105209906579554348) (lf 59929625468997) (lf 59929625468997)) (node (lf 16577847527) (lf 1130534362313244752) (lf 16577847527) (lf 16577847527))) (node (node (lf 5570207763) (lf 3473761) (lf 8781587017975575740452) (lf 5570207763)) (node (lf 65424767508519) (lf 9371720687753653223440) (lf 65424767508519) (lf 65424767508519)) (node (lf 1728595) (lf 7527172407557188288576) (lf 1728595) (lf 1728595)) (node (lf 17114718383) (lf 7674593206973476683784) (lf 17114718383) (lf 17114718383))) (node (node (lf 12819030159) (lf 864770297789153296) (lf 936849886153408568) (lf 12819030159)) (node (lf 4362575917) (lf 7822194192156302082076) (lf 4362575917) (lf 4362575917)) (node (lf 123159665344712) (lf 1130531058946473992) (lf 123159665344712) (lf 123159665344712)) (node (lf 16577781943) (lf 6789140486433576091660) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 4765048839) (lf 3244301) (lf 675621316556144660) (lf 4765048839)) (node (lf 8560118005452542083208) (lf 954858784151855150) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 8486466154191170060422) (lf 963870387090407478) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1876131) (lf 1130533259983028262) (lf 1876131) (lf 1876131))) (node (node (lf 7527046280383705464964) (lf 3522881) (lf 7674737329858134196246) (lf 7527046280383705464964)) (node (lf 8781505959233624260750) (lf 1008922871206674499) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 114912724033677) (lf 9298023799943902789678) (lf 114912724033677) (lf 114912724033677)) (node (lf 15638257833) (lf 1130538762373087342) (lf 15638257833) (lf 15638257833))) (node (node (lf 117110136283283) (lf 3195245) (lf 9076689888258703278118) (lf 117110136283283)) (node (lf 100617327796375) (lf 7822239221555506102288) (lf 100617327796375) (lf 100617327796375)) (node (lf 64327672045637) (lf 9298122889031309770816) (lf 64327672045637) (lf 64327672045637)) (node (lf 16443662547) (lf 828737106817253384) (lf 16443662547) (lf 16443662547))) (node (node (lf 6510092305) (lf 92369916755996) (lf 9076734940747651481668) (lf 6510092305)) (node (lf 16980091053) (lf 7527082315773431414812) (lf 16980091053) (lf 16980091053)) (node (lf 1827019) (lf 1062926485121359884) (lf 1827019) (lf 1827019)) (node (lf 2056315) (lf 936825693676109836) (lf 2056315) (lf 2056315))))) (node (node (node (node (lf 1335429) (lf 1139548160517701820) (lf 891789700623810572) (lf 1335429)) (node (lf 99517145063557) (lf 954848888547205148) (lf 9076897071433748742214) (lf 99517145063557)) (node (lf 1581121) (lf 7896107269240841109532) (lf 1581121) (lf 1581121)) (node (lf 15101304989) (lf 137998239793166) (lf 15101304989) (lf 15101304989))) (node (node (lf 110512261177481) (lf 3326245) (lf 8707691946493453205524) (lf 110512261177481)) (node (lf 33538393350157) (lf 918834384642531382) (lf 33538393350157) (lf 33538393350157)) (node (lf 15638012103) (lf 1008922876038611028) (lf 15638012103) (lf 15638012103)) (node (lf 7852564517) (lf 1130512370469748792) (lf 7852564517) (lf 7852564517))) (node (node (lf 26939175854089) (lf 3408207) (lf 828752495148138532) (lf 26939175854089)) (node (lf 64324987412517) (lf 6641530507245635469328) (lf 64324987412517) (lf 64324987412517)) (node (lf 7449862215) (lf 9371846808334429126708) (lf 7449862215) (lf 7449862215)) (node (lf 1941613) (lf 6789041405042750504968) (lf 1941613) (lf 1941613))) (node (node (lf 188437) (lf 3391869) (lf 107760730013744) (lf 188437)) (node (lf 12953526455) (lf 8265060158517142978576) (lf 12953526455) (lf 12953526455)) (node (lf 65426781003847) (lf 9371954907919625748556) (lf 65426781003847) (lf 65426781003847)) (node (lf 16980549861) (lf 8707908112678497615880) (lf 16980549861) (lf 16980549861)))) (node (node (node (lf 4630585349) (lf 9408965512754617893054) (lf 7674584203072756809742) (lf 4630585349)) (node (lf 10847144907794593103878) (lf 98967322124340) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1614019) (lf 9371954881531346681884) (lf 1614019) (lf 1614019)) (node (lf 17114603743) (lf 137998642446356) (lf 17114603743) (lf 17114603743))) (node (node (lf 1155085) (lf 3506479) (lf 8707800032884510294036) (lf 1155085)) (node (lf 1062952877763674276) (lf 1008911876090232867) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 876619) (lf 8264961094718503436332) (lf 876619) (lf 876619)) (node (lf 7047274567) (lf 1130538759554515012) (lf 7047274567) (lf 7047274567))) (node (node (lf 114908697059469) (lf 3490135) (lf 7674728330355460833316) (lf 114908697059469)) (node (lf 134702591025317) (lf 918826692624613392) (lf 134702591025317) (lf 134702591025317)) (node (lf 53331750395977) (lf 7822320307239519846454) (lf 53331750395977) (lf 53331750395977)) (node (lf 139104127590605) (lf 6789077433839769534472) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 33537050976269) (lf 123156241842243) (lf 8707746009480191049784) (lf 33537050976269)) (node (lf 1548467) (lf 918826693429919772) (lf 1548467) (lf 1548467)) (node (lf 16577650839) (lf 1130480481410842632) (lf 16577650839) (lf 16577650839)) (node (lf 69826975031351) (lf 6051198665889813790732) (lf 69826975031351) (lf 69826975031351)))) (node (node (node (lf 13221798021) (lf 3482023) (lf 9076861011850404134926) (lf 13221798021)) (node (lf 92919941079177) (lf 139651064332414) (lf 92919941079177) (lf 92919941079177)) (node (lf 8412670172895966150788) (lf 1144009974139043886) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 827427) (lf 1130512369127571492) (lf 827427) (lf 827427))) (node (node (lf 112710479093899) (lf 3522871) (lf 891795194289455126) (lf 112710479093899)) (node (lf 91277957943850287122137102) (lf 1135017070347386952) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 100344827885064449117683724) (lf 7084360467899201519662) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 16577781927) (lf 1130533264412213352) (lf 16577781927) (lf 16577781927))) (node (node (lf 12013723795) (lf 3195235) (lf 8707908128071660404772) (lf 12013723795)) (node (lf 93694038668630720082395158) (lf 7527055287578597376016) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 5839151123) (lf 9298059838636526469184) (lf 5839151123) (lf 5839151123)) (node (lf 16040927441) (lf 936823494652854280) (lf 16040927441) (lf 16040927441))) (node (node (lf 14899724438) (lf 918813493921603600) (lf 1044936277210497080) (lf 14899724438)) (node (lf 8389107765) (lf 9371720694350722990108) (lf 8389107765) (lf 8389107765)) (node (lf 778323) (lf 1130538755527983112) (lf 778323) (lf 778323)) (node (lf 9372058511608756486326) (lf 8560027917512914272268) (lf 9372058511608756486326) (lf 9372058511608756486326)))) (node (node (node (lf 13355786375) (lf 3277077) (lf 7674584206371291693076) (lf 13355786375)) (node (lf 3154485291) (lf 1008913530592428078) (lf 3154485291) (lf 3154485291)) (node (lf 57729259987013) (lf 918839888374759488) (lf 57729259987013) (lf 57729259987013)) (node (lf 1892515) (lf 137999850405926) (lf 1892515) (lf 1892515))) (node (node (lf 1171471) (lf 3227973) (lf 9002902903167637831702) (lf 1171471)) (node (lf 35737416605713) (lf 1008923970718318659) (lf 35737416605713) (lf 35737416605713)) (node (lf 130305886822541) (lf 8265096203806836424750) (lf 130305886822541) (lf 130305886822541)) (node (lf 15638241481) (lf 138005219115126) (lf 15638241481) (lf 15638241481))) (node (node (lf 117110136283269) (lf 3285391) (lf 9076843010646034153510) (lf 117110136283269)) (node (lf 7010591510958326464662) (lf 9371765723749927010320) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 12544200348022960848916) (lf 9372081002112122585152) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 9224480056519836713138) (lf 8707745983091911983112) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 319523) (lf 878297595318222876) (lf 1044942874280263748) (lf 319523)) (node (lf 4362592311) (lf 7084369465202851627036) (lf 4362592311) (lf 4362592311)) (node (lf 2056395) (lf 1130538755796418572) (lf 2056395) (lf 2056395)) (node (lf 1007723) (lf 7231952416195958210572) (lf 1007723) (lf 1007723)))))) (node (node (node (node (node (lf 90117) (lf 2072701) (lf 828739305840508940) (lf 90117)) (node (lf 1400995) (lf 878301993364799516) (lf 8560226107782356140102) (lf 1400995)) (node (lf 8523341871) (lf 9297978754052024352796) (lf 8523341871) (lf 8523341871)) (node (lf 8389402717) (lf 1130494775464869902) (lf 8389402717) (lf 8389402717))) (node (node (lf 13355901063) (lf 3391773) (lf 891794094777827348) (lf 13355901063)) (node (lf 11611234443) (lf 900818892459933748) (lf 11611234443) (lf 11611234443)) (node (lf 57729796874309) (lf 1144019869743693888) (lf 57729796874309) (lf 57729796874309)) (node (lf 1990819) (lf 138002668585008) (lf 1990819) (lf 1990819))) (node (node (lf 9731956871) (lf 3293511) (lf 8781587010278994346006) (lf 9731956871)) (node (lf 1466419) (lf 1135030262339436640) (lf 1466419) (lf 1466419)) (node (lf 8707854107422429315212) (lf 7527091336166825705524) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 15638012073) (lf 630578717843881992) (lf 15638012073) (lf 15638012073))) (node (node (lf 954862087519248516) (lf 3277173) (lf 936849882931986480) (lf 954862087519248516)) (node (lf 9076653868811560468630) (lf 8265006115321614434320) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14295916693) (lf 9371909869724328706120) (lf 14295916693) (lf 14295916693)) (node (lf 68727329300533) (lf 8560181037701221892104) (lf 68727329300533) (lf 68727329300533)))) (node (node (node (lf 1597575) (lf 69826975227999) (lf 1044912087954685964) (lf 1597575)) (node (lf 125905692565637) (lf 1008895937198424092) (lf 1044949471350030416) (lf 125905692565637)) (node (lf 96718788228421268288241712) (lf 7896125283639350624284) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 14832738461) (lf 1130511268542185492) (lf 14832738461) (lf 14832738461))) (node (node (lf 900812294115631238) (lf 3309863) (lf 8707745989688981749780) (lf 900812294115631238)) (node (lf 90673421238059478307651596) (lf 900825489529700416) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 114912455598217) (lf 1144037461929738336) (lf 114912455598217) (lf 114912455598217)) (node (lf 15638241445) (lf 1130537659237564472) (lf 15638241445) (lf 15638241445))) (node (node (lf 1140957193) (lf 3244369) (lf 1062939679261065252) (lf 1140957193)) (node (lf 93089501971846011145191444) (lf 7822122127965194256400) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 12322920481182422974478) (lf 8265096207105371308084) (lf 12322920481182422974478) (lf 12322920481182422974478)) (node (lf 13429788191944845590572) (lf 6789068426640514777096) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 3825393673) (lf 3539325) (lf 1098987168514752560) (lf 3825393673)) (node (lf 12953526441) (lf 8265105194513416765456) (lf 12953526441) (lf 12953526441)) (node (lf 12617996332616565440534) (lf 9298167937122211463254) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 16443416757) (lf 1062924287440945160) (lf 16443416757) (lf 16443416757)))) (node (node (node (lf 4630683653) (lf 1729453183866765376) (lf 738668412804562958) (lf 4630683653)) (node (lf 127005338443943) (lf 109964250382408) (lf 127005338443943) (lf 127005338443943)) (node (lf 46734412161093) (lf 918828893258481708) (lf 46734412161093) (lf 46734412161093)) (node (lf 1843297) (lf 1130511268676403222) (lf 1843297) (lf 1843297))) (node (node (lf 42334217707533) (lf 3309873) (lf 9076843000750429503508) (lf 42334217707533)) (node (lf 1433647) (lf 1135012667535679552) (lf 1433647) (lf 1433647)) (node (lf 1679437) (lf 9298023798844391161900) (lf 1679437) (lf 1679437)) (node (lf 7986798663) (lf 1130534361642156102) (lf 7986798663) (lf 7986798663))) (node (node (lf 936828446616682632) (lf 3473755) (lf 8707755005684329529380) (lf 936828446616682632)) (node (lf 9002857885867424759972) (lf 1144006673993547792) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 15101206733) (lf 8265060179407863906358) (lf 15101206733) (lf 15101206733)) (node (lf 7449960495) (lf 8707538817509052563464) (lf 7449960495) (lf 7449960495))) (node (node (lf 121508719730837) (lf 107213659176976) (lf 8560181064089500958776) (lf 121508719730837)) (node (lf 2056383) (lf 1144006674798854172) (lf 2056383) (lf 2056383)) (node (lf 14430150857) (lf 137997836484616) (lf 14430150857) (lf 14430150857)) (node (lf 17114783987) (lf 8559955859918876213260) (lf 17114783987) (lf 17114783987)))) (node (node (node (lf 2617319431) (lf 3227913) (lf 7231799298206673846292) (lf 2617319431)) (node (lf 101716168319113) (lf 963864884029186092) (lf 101716168319113) (lf 101716168319113)) (node (lf 5839052807) (lf 954862088324022324) (lf 5839052807) (lf 5839052807)) (node (lf 942187) (lf 91262686642203) (lf 942187) (lf 942187))) (node (node (lf 112710479126669) (lf 3440955) (lf 8781478923887937257494) (lf 112710479126669)) (node (lf 131404458746023) (lf 1008918477656555596) (lf 131404458746023) (lf 131404458746023)) (node (lf 130306155323595) (lf 8264961095818015064110) (lf 130306155323595) (lf 130306155323595)) (node (lf 197919140266084) (lf 1130534364192292972) (lf 197919140266084) (lf 197919140266084))) (node (node (lf 5704491029) (lf 3228009) (lf 882796790993518630) (lf 5704491029)) (node (lf 93696104730988573316399126) (lf 7527082309176361648144) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 14430134419) (lf 9298077853035035983936) (lf 14430134419) (lf 14430134419)) (node (lf 15973843152) (lf 7231952413996934955016) (lf 15973843152) (lf 15973843152))) (node (node (lf 794653) (lf 1008895936393117712) (lf 9002902928456405270596) (lf 794653)) (node (lf 12953559213) (lf 7527055294175667142684) (lf 12953559213) (lf 12953559213)) (node (lf 614427) (lf 1130494775330652172) (lf 614427) (lf 614427)) (node (lf 16577798329) (lf 7305658327697637818380) (lf 16577798329) (lf 16577798329))))) (node (node (node (node (lf 90119) (lf 114852675792889672658288700) (lf 9076680866765797359628) (lf 90119)) (node (lf 10773132750418740527108) (lf 900809546141335580) (lf 9076734941847163109446) (lf 10773132750418740527108)) (node (lf 17114341567) (lf 7822284264148849655836) (lf 17114341567) (lf 17114341567)) (node (lf 6241820701) (lf 1130512367651176462) (lf 6241820701) (lf 6241820701))) (node (node (lf 9740205138888510980100) (lf 3522845) (lf 1071938082557001748) (lf 9740205138888510980100)) (node (lf 8633859947400709554314) (lf 963869282075697204) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 12101424440460528091144) (lf 1008916278968844360) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 7852597349) (lf 138004682096688) (lf 7852597349) (lf 7852597349))) (node (node (lf 11745222791) (lf 3375437) (lf 9076843001849941131286) (lf 11745222791)) (node (lf 12148170899) (lf 1144037459110920259) (lf 12148170899) (lf 12148170899)) (node (lf 6376005703) (lf 7822284277342989189172) (lf 6376005703) (lf 6376005703)) (node (lf 109412288176133265261412394) (lf 7674476113383164837896) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 10256777044238822162438) (lf 3277175) (lf 101163660148784) (lf 10256777044238822162438)) (node (lf 4362543159) (lf 7822320286348798918672) (lf 4362543159) (lf 4362543159)) (node (lf 16443416773) (lf 7896161338824648720460) (lf 16443416773) (lf 16443416773)) (node (lf 13724936101522781798452) (lf 891787501600555016) (lf 13724936101522781798452) (lf 13724936101522781798452)))) (node (node (node (lf 1335443) (lf 115457138711704186097745982) (lf 6051198666989325418510) (lf 1335443)) (node (lf 8412526037914533249156) (lf 1134992876326379548) (lf 9076897090125446414440) (lf 8412526037914533249156)) (node (lf 12953567420) (lf 7896161312436369653788) (lf 12953567420) (lf 12953567420)) (node (lf 6510338135) (lf 1130531059751780372) (lf 6510338135) (lf 6510338135))) (node (node (lf 80396297311661228071944203) (lf 3440941) (lf 882786899415564308) (lf 80396297311661228071944203)) (node (lf 130303739125925) (lf 918841539252813888) (lf 130303739125925) (lf 130303739125925)) (node (lf 15638077641) (lf 8264925065921484406828) (lf 15638077641) (lf 15638077641)) (node (lf 16443547845) (lf 1130512371275055172) (lf 16443547845) (lf 16443547845))) (node (node (lf 5435957261) (lf 3473749) (lf 90168543805476) (lf 5435957261)) (node (lf 93091568025198314593222676) (lf 9371648630159615164432) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 1712209) (lf 7379562420672666271798) (lf 1712209) (lf 1712209)) (node (lf 15906726061) (lf 8559955857719852957704) (lf 15906726061) (lf 15906726061))) (node (node (lf 466953) (lf 3441023) (lf 114357799878704) (lf 466953)) (node (lf 516147) (lf 9371954874934276915216) (lf 516147) (lf 516147)) (node (lf 103367511432038389123694614) (lf 137997836312584) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 134705544077493) (lf 639588116121894924) (lf 134705544077493) (lf 134705544077493)))) (node (node (node (lf 11074084997) (lf 3195139) (lf 8707691943194918322190) (lf 11074084997)) (node (lf 127005875364007) (lf 116561320149076) (lf 127005875364007) (lf 127005875364007)) (node (lf 97926681115941660810297348) (lf 864786797241565230) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 12987084341976450695248) (lf 1130533258909286422) (lf 12987084341976450695248) (lf 12987084341976450695248))) (node (node (lf 80999653353768227677749252) (lf 3473717) (lf 1098959681529741332) (lf 80999653353768227677749252)) (node (lf 61026184060967) (lf 1144019866924638272) (lf 61026184060967) (lf 61026184060967)) (node (lf 59928820162629) (lf 9371846803936382615596) (lf 59928820162629) (lf 59928820162629)) (node (lf 16577798375) (lf 138001997889606) (lf 16577798375) (lf 16577798375))) (node (node (lf 1204243) (lf 3375457) (lf 891802894763343908) (lf 1204243)) (node (lf 9002857885867424645268) (lf 7895981161854204739600) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 14027399313) (lf 8265105215404137693238) (lf 14027399313) (lf 14027399313)) (node (lf 16040943791) (lf 7674584199774221926408) (lf 16040943791) (lf 16040943791))) (node (node (lf 120958896808084) (lf 810727102260609040) (lf 8560226100085774745656) (lf 120958896808084)) (node (lf 1126004373065187498) (lf 7084324429206577840156) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 1843413) (lf 891787497707888648) (lf 1843413) (lf 1843413)) (node (lf 17114783959) (lf 8559964867118130970636) (lf 17114783959) (lf 17114783959)))) (node (node (node (lf 4764852231) (lf 3490059) (lf 8707538824106122330132) (lf 4764852231)) (node (lf 828755251310133384) (lf 810743594935025710) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 1035945575462789314) (lf 864791195288076342) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 1925349) (lf 1130512369261789222) (lf 1925349) (lf 1925349))) (node (node (lf 112711552966797) (lf 3350935) (lf 8707745990788493377558) (lf 112711552966797)) (node (lf 1071952929991475342) (lf 1135019269370642508) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 130305886871693) (lf 7822284274044454305838) (lf 130305886871693) (lf 130305886871693)) (node (lf 197919140249672) (lf 1130538762238869612) (lf 197919140249672) (lf 197919140249672))) (node (node (lf 83418980840616371454885892) (lf 3391851) (lf 7674728331454972461094) (lf 83418980840616371454885892)) (node (lf 101717107859607) (lf 7084369458605781860368) (lf 101717107859607) (lf 101717107859607)) (node (lf 64327135158341) (lf 9298113881832055013440) (lf 64327135158341) (lf 64327135158341)) (node (lf 7852679251) (lf 8707691939896383438856) (lf 7852679251) (lf 7852679251))) (node (node (lf 532497) (lf 1135014318145765392) (lf 8707800059272789360708) (lf 532497)) (node (lf 12685058205) (lf 9371729701549977747484) (lf 12685058205) (lf 12685058205)) (node (lf 1810635) (lf 1130512367516958732) (lf 1810635) (lf 1810635)) (node (lf 2007225) (lf 828739301008605196) (lf 2007225) (lf 2007225))))) (node (node (node (node (lf 1106053) (lf 1139548161054703836) (lf 8707754992490189996044) (lf 1106053)) (node (lf 99517413531813) (lf 918820090991370268) (lf 1044943973791891526) (lf 99517413531813)) (node (lf 1564847) (lf 9371810766343270563868) (lf 1564847) (lf 1564847)) (node (lf 15101305045) (lf 1130534357884059662) (lf 15101305045) (lf 15101305045))) (node (node (lf 92918464454789) (lf 3227941) (lf 7305739396888977145876) (lf 92918464454789)) (node (lf 33538393350181) (lf 864791194952532022) (lf 33538393350181) (lf 33538393350181)) (node (lf 14027399367) (lf 1008918477992099916) (lf 14027399367) (lf 14027399367)) (node (lf 7315693637) (lf 16845373488) (lf 7315693637) (lf 7315693637))) (node (node (lf 26939175854093) (lf 3490125) (lf 7674593222366639472676) (lf 26939175854093)) (node (lf 16308920467) (lf 1144052856904466556) (lf 16308920467) (lf 16308920467)) (node (lf 7449747471) (lf 9371810779537410097204) (lf 7449747471) (lf 7449747471)) (node (lf 16040943819) (lf 9076428662987640897544) (lf 16040943819) (lf 16040943819))) (node (node (lf 14429642887) (lf 3187075) (lf 1062957271447273520) (lf 14429642887)) (node (lf 101717107974313) (lf 9371846788543219826704) (lf 101717107974313) (lf 101717107974313)) (node (lf 134704470204565) (lf 8265105227498765598796) (lf 134704470204565) (lf 134704470204565)) (node (lf 16443662517) (lf 9002947931467330224136) (lf 16443662517) (lf 16443662517)))) (node (node (node (lf 872488965) (lf 1148555360443678910) (lf 6789140487533087719438) (lf 872488965)) (node (lf 56628540203047) (lf 1144021518205829148) (lf 1108015259296120940) (lf 56628540203047)) (node (lf 581699) (lf 9298122869240100470812) (lf 581699) (lf 581699)) (node (lf 8523604055) (lf 1130534358286712852) (lf 8523604055) (lf 8523604055))) (node (node (lf 11476787339) (lf 3359023) (lf 9002902902068126203924) (lf 11476787339)) (node (lf 130303739076749) (lf 963875884313002048) (lf 130303739076749) (lf 130303739076749)) (node (lf 1663051) (lf 7084369473998944649260) (lf 1663051) (lf 1663051)) (node (lf 1892455) (lf 1130533261996294212) (lf 1892455) (lf 1892455))) (node (node (lf 44533509398537) (lf 3408215) (lf 8707691955289546227748) (lf 44533509398537)) (node (lf 134702322573461) (lf 819747500822282256) (lf 134702322573461) (lf 134702322573461)) (node (lf 6510223433) (lf 8265006136212335362102) (lf 6510223433) (lf 6510223433)) (node (lf 16980484301) (lf 9076464691784659927048) (lf 16980484301) (lf 16980484301))) (node (node (lf 221195) (lf 3178881) (lf 7305793459875714990136) (lf 221195)) (node (lf 352283) (lf 819747501627588636) (lf 352283) (lf 352283)) (node (lf 14967038103) (lf 138002668584987) (lf 14967038103) (lf 14967038103)) (node (lf 69826975260727) (lf 8707502790911056789516) (lf 69826975260727) (lf 69826975260727)))) (node (node (node (lf 13221601413) (lf 3326211) (lf 9076734911060837531662) (lf 13221601413)) (node (lf 8486322021408760414342) (lf 138549740724348) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 7822338331541218279556) (lf 963865989043896366) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 843877) (lf 90163174998043) (lf 843877) (lf 843877))) (node (node (lf 95117487743115) (lf 3408183) (lf 8560027923010472411158) (lf 95117487743115)) (node (lf 61026049777679) (lf 1008916274136809539) (lf 61026049777679) (lf 61026049777679)) (node (lf 59928551661581) (lf 9298167914032467279916) (lf 59928551661581) (lf 59928551661581)) (node (lf 16040911047) (lf 1130537660848177232) (lf 16040911047) (lf 16040911047))) (node (node (lf 10134659219) (lf 3490145) (lf 9002947946860493013028) (lf 10134659219)) (node (lf 65424767508503) (lf 6641611572038928285712) (lf 65424767508503) (lf 65424767508503)) (node (lf 5839167571) (lf 7822320312737077985344) (lf 5839167571) (lf 5839167571)) (node (lf 1144045712696983726) (lf 828737101985349640) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 14966513807) (lf 878307490117713936) (lf 8707908139066776682552) (lf 14966513807)) (node (lf 8389140541) (lf 7895981168451274506268) (lf 8389140541) (lf 8389140541)) (node (lf 761939) (lf 1130533257969762312) (lf 761939) (lf 761939)) (node (lf 16577650871) (lf 7231862344203410636812) (lf 16577650871) (lf 16577650871)))) (node (node (node (lf 9597689991) (lf 3293453) (lf 738671705970737172) (lf 9597689991)) (node (lf 1044936279962468488) (lf 963865983540813870) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 1035945575395639430) (lf 1008906383364194358) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1925351) (lf 1130534359494672422) (lf 1925351) (lf 1925351))) (node (node (lf 7527046286980976582794) (lf 3547567) (lf 8560181045397803286550) (lf 7527046286980976582794)) (node (lf 35737416622125) (lf 1008922877850550356) (lf 35737416622125) (lf 35737416622125)) (node (lf 130306155323533) (lf 9371810776238875213870) (lf 130306155323533) (lf 130306155323533)) (node (lf 15638257865) (lf 138004682244206) (lf 15638257865) (lf 15638257865))) (node (node (lf 99516339626117) (lf 3244397) (lf 9076734924254977064998) (lf 99516339626117)) (node (lf 135801968418967) (lf 7896026197850478526480) (lf 135801968418967) (lf 135801968418967)) (node (lf 51132995510293) (lf 9371909865326282195008) (lf 51132995510293) (lf 51132995510293)) (node (lf 16443662515) (lf 7305793433487435923464) (lf 16443662515) (lf 16443662515))) (node (node (lf 1297089473536032784) (lf 774704902311346204) (lf 936856483223175236) (lf 1297089473536032784)) (node (lf 16980091037) (lf 7896017197248293535772) (lf 16980091037) (lf 16980091037)) (node (lf 2056415) (lf 1130533258238197772) (lf 2056415) (lf 2056415)) (node (lf 1024123) (lf 1044912086343614476) (lf 1024123) (lf 1024123))))) (node (node (node (node (lf 1597573) (lf 9335178535360133824700) (lf 9076734909961325903884) (lf 1597573)) (node (lf 125906229469349) (lf 954870333855924252) (lf 1098987169320435782) (lf 125906229469349)) (node (lf 4362543153) (lf 8265042150715703230492) (lf 4362543153) (lf 4362543153)) (node (lf 14832804045) (lf 1130494775867523092) (lf 14832804045) (lf 14832804045))) (node (node (lf 756683911430455428) (lf 3162407) (lf 828743703887020052) (lf 756683911430455428)) (node (lf 59926672416781) (lf 954863182198366262) (lf 59926672416781) (lf 59926672416781)) (node (lf 13490512009) (lf 1135023665605214292) (lf 13490512009) (lf 13490512009)) (node (lf 6778560549) (lf 1130517868027969592) (lf 6778560549) (lf 6778560549))) (node (node (lf 44531361898505) (lf 3440975) (lf 882795691481890852) (lf 44531361898505)) (node (lf 31339638464533) (lf 6715317483540607893520) (lf 31339638464533) (lf 31339638464533)) (node (lf 6375923727) (lf 7822338320538517733428) (lf 6375923727) (lf 6375923727)) (node (lf 68726792478797) (lf 5534689829625983565832) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 1543675913) (lf 3416479) (lf 936857579513495600) (lf 1543675913)) (node (lf 12416639145) (lf 9298077826646756917264) (lf 12416639145) (lf 12416639145)) (node (lf 65426781003799) (lf 9372081008709192351820) (lf 65426781003799) (lf 65426781003799)) (node (lf 16980549845) (lf 9076842994153359736840) (lf 16980549845) (lf 16980549845)))) (node (node (node (lf 1409392645) (lf 70927023841377) (lf 8560027918612425900046) (lf 1409392645)) (node (lf 10847144912192639614982) (lf 105564391891008) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1630403) (lf 9372080982320913285148) (lf 1630403) (lf 1630403)) (node (lf 1843423) (lf 1130493676490096662) (lf 1843423) (lf 1843423))) (node (node (lf 42333143932939) (lf 3522863) (lf 8781587009179482718228) (lf 42333143932939)) (node (lf 1062944631225090188) (lf 1008911880586788928) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 614411) (lf 7379562415175108132908) (lf 614411) (lf 614411)) (node (lf 7047274535) (lf 138001863671876) (lf 7047274535) (lf 7047274535))) (node (node (lf 114908697059465) (lf 3539287) (lf 8560172045895129923620) (lf 114908697059465)) (node (lf 134702591025301) (lf 954855489643642896) (lf 134702591025301) (lf 134702591025301)) (node (lf 44535388905489) (lf 7896107283534492270646) (lf 44535388905489) (lf 44535388905489)) (node (lf 139104127393965) (lf 7231799291609604079624) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 51129237020685) (lf 734172510832263184) (lf 9002893914660080746552) (lf 51129237020685)) (node (lf 1548459) (lf 954855490448949276) (lf 1548459) (lf 1548459)) (node (lf 135804116164759) (lf 1130481580922486792) (lf 135804116164759) (lf 135804116164759)) (node (lf 65427854778423) (lf 666609713886167052) (lf 65427854778423) (lf 65427854778423)))) (node (node (node (lf 7231862348606289805445) (lf 3514795) (lf 1071934785230585870) (lf 7231862348606289805445)) (node (lf 128104447402149) (lf 810742501865848876) (lf 128104447402149) (lf 128104447402149)) (node (lf 1630279) (lf 819754099502661684) (lf 1630279) (lf 1630279)) (node (lf 876647) (lf 936838887815544859) (lf 876647) (lf 876647))) (node (node (lf 86321394720901) (lf 3178809) (lf 7231952421693516349462) (lf 86321394720901)) (node (lf 91277957943849737030778894) (lf 1144024264971190339) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 100344827939109294114947084) (lf 8264952088618760306734) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 15503777959) (lf 1130534363923857512) (lf 15503777959) (lf 15503777959))) (node (node (lf 14161207443) (lf 3309923) (lf 8781695104366632828964) (lf 14161207443)) (node (lf 93696104730989123407855654) (lf 8264925050528321617936) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 14430150867) (lf 9371846814931498893376) (lf 14430150867) (lf 14430150867)) (node (lf 15906709713) (lf 1044909887320358920) (lf 15906709713) (lf 15906709713))) (node (node (lf 14899724430) (lf 918841536031588368) (lf 9076861034940148318264) (lf 14899724430)) (node (lf 4094009373) (lf 6641611578635998052380) (lf 4094009373) (lf 4094009373)) (node (lf 778315) (lf 137997837139976) (lf 778315) (lf 778315)) (node (lf 16577896681) (lf 8707601870102859120652) (lf 16577896681) (lf 16577896681)))) (node (node (node (lf 10134610055) (lf 3162391) (lf 7231871355800711905300) (lf 10134610055)) (node (lf 7181017131) (lf 819754099167117364) (lf 7181017131) (lf 7181017131)) (node (lf 40136939708425) (lf 954868685393788992) (lf 40136939708425) (lf 40136939708425)) (node (lf 1990891) (lf 138001057775664) (lf 1990891) (lf 1990891))) (node (node (lf 3154255887) (lf 3260741) (lf 9076689879462610255894) (lf 3154255887)) (node (lf 1369129474381430828) (lf 1008923977362178134) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 8707854109071898132676) (lf 8265105211006091182126) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 15638241449) (lf 5239505895649074839560) (lf 15638241449) (lf 15638241449))) (node (node (lf 810733704834072708) (lf 3482023) (lf 9076861025044543668262) (lf 810733704834072708)) (node (lf 9076653869361651925158) (lf 7379562399781945344016) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 12544308438262509879316) (lf 9371864833728054919240) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 2007157) (lf 9002893888271801679880) (lf 2007157) (lf 2007157))) (node (node (lf 352291) (lf 810737553593761820) (lf 9076861041537218084932) (lf 352291)) (node (lf 4362592303) (lf 7379517370382741323804) (lf 4362592303) (lf 4362592303)) (node (lf 1126021967398977738) (lf 137998105575436) (lf 1126021967398977738) (lf 1126021967398977738)) (node (lf 2072827) (lf 7305739392490930634764) (lf 2072827) (lf 2072827)))))) (node (node (node (node (node (lf 155653) (lf 70926889558125) (lf 7305793435686459179020) (lf 155653)) (node (lf 1466531) (lf 864780749122306076) (lf 8707800060372300988486) (lf 1466531)) (node (lf 12953575607) (lf 9371765730346996776988) (lf 12953575607) (lf 12953575607)) (node (lf 6510321693) (lf 137998239137806) (lf 6510321693) (lf 6510321693))) (node (node (lf 13356032135) (lf 3440925) (lf 936830091722620948) (lf 13356032135)) (node (lf 15772000427) (lf 900818886352986164) (lf 15772000427) (lf 15772000427)) (node (lf 44535120437257) (lf 918844286421270600) (lf 44535120437257) (lf 44535120437257)) (node (lf 8929278100447367282850) (lf 138004279394352) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 96216999387271) (lf 3342663) (lf 9076734915458884042774) (lf 96216999387271)) (node (lf 3691421747) (lf 1135030259721961539) (lf 3691421747) (lf 3691421747)) (node (lf 8707854109071898083468) (lf 8264961099116549947444) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 15638012073) (lf 6789032397843495747592) (lf 15638012073) (lf 15638012073))) (node (node (lf 1237015) (lf 3309941) (lf 1044936275599491120) (lf 1237015)) (node (lf 1515577) (lf 9298023783451228373008) (lf 1515577) (lf 1515577)) (node (lf 117112149942421) (lf 9298167929425630068808) (lf 117112149942421) (lf 117112149942421)) (node (lf 68727329169461) (lf 8707754990291166740488) (lf 68727329169461) (lf 68727329169461)))) (node (node (node (lf 1204363) (lf 69826975227967) (lf 9076861010750892507148) (lf 1204363)) (node (lf 6641602578041397330052) (lf 1008892084880957468) (lf 9076861048134287851600) (lf 6641602578041397330052)) (node (lf 106115624304824) (lf 8265060165114212745244) (lf 106115624304824) (lf 106115624304824)) (node (lf 16980353181) (lf 1130512368053829652) (lf 16980353181) (lf 16980353181))) (node (node (lf 900812294115631236) (lf 3326247) (lf 8781532965983954173972) (lf 900812294115631236)) (node (lf 90673421238057828838834188) (lf 900825483422752832) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 15638012101) (lf 1144052855092527228) (lf 15638012101) (lf 15638012101)) (node (lf 16443613413) (lf 1130538758749208632) (lf 16443613413) (lf 16443613413))) (node (node (lf 26939175837705) (lf 3375445) (lf 1071946878650023972) (lf 26939175837705)) (node (lf 93091568025198314593337380) (lf 7895909104260166680592) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 12322920488879407054862) (lf 8265105214304626065460) (lf 12322920488879407054862) (lf 12322920488879407054862)) (node (lf 13429720636300764741676) (lf 7231790284410349322248) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 172041) (lf 3359103) (lf 1107994367903711280) (lf 172041)) (node (lf 864792845495992488) (lf 9298122862643030704144) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 12618104422856248672278) (lf 9371954913417183887446) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 139104664461525) (lf 1098953084459974664) (lf 139104664461525) (lf 139104664461525)))) (node (node (node (lf 4630814725) (lf 1729453183732547648) (lf 747675612059320334) (lf 4630814725)) (node (lf 100616656707719) (lf 112161461657676) (lf 100616656707719) (lf 100616656707719)) (node (lf 46734412128261) (lf 1008900885806055468) (lf 46734412128261) (lf 46734412128261)) (node (lf 8657838175) (lf 1130512368188047382) (lf 8657838175) (lf 8657838175))) (node (node (lf 42333143932933) (lf 3375413) (lf 9003074038853966594068) (lf 42333143932933)) (node (lf 26941189349415) (lf 1135014321366990912) (lf 26941189349415) (lf 26941189349415)) (node (lf 59928551710789) (lf 9371810775139363586092) (lf 59928551710789) (lf 59928551710789)) (node (lf 7986798631) (lf 1130537660177088582) (lf 7986798631) (lf 7986798631))) (node (node (lf 114358941237388) (lf 3490139) (lf 8781541981979301953572) (lf 114358941237388)) (node (lf 9002857885867424759956) (lf 7084324422609508073488) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 123709085556881) (lf 9298077847537477845046) (lf 123709085556881) (lf 123709085556881)) (node (lf 8523735087) (lf 8781325793804024987656) (lf 8523735087) (lf 8523735087))) (node (node (lf 121508719730829) (lf 774698305241579536) (lf 8707755016679445807160) (lf 121508719730829)) (node (lf 1466539) (lf 6420241642551826022428) (lf 1466539) (lf 1466539)) (node (lf 1761493) (lf 1130504670667014152) (lf 1761493) (lf 1761493)) (node (lf 16577880279) (lf 666609719254876172) (lf 16577880279) (lf 16577880279)))) (node (node (node (lf 4764803079) (lf 3293449) (lf 7305586274501646270484) (lf 4764803079)) (node (lf 128105521160357) (lf 1008900885470511148) (lf 128105521160357) (lf 128105521160357)) (node (lf 98531217821732469624815622) (lf 963869287578779700) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 942147) (lf 137999849750566) (lf 942147) (lf 942147))) (node (node (lf 112711552868493) (lf 3473723) (lf 7305793441184017317910) (lf 112711552868493)) (node (lf 131403384938639) (lf 1008918473160097859) (lf 131403384938639) (lf 131403384938639)) (node (lf 114912724082829) (lf 9371765740242601426990) (lf 114912724082829) (lf 114912724082829)) (node (lf 1621353597059760200) (lf 1130537662727225452) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 3556941829) (lf 3260777) (lf 891803990382477350) (lf 3556941829)) (node (lf 101717107957927) (lf 7822230214356251344912) (lf 101717107957927) (lf 101717107957927)) (node (lf 16309182611) (lf 9371864829330008408128) (lf 16309182611) (lf 16309182611)) (node (lf 15973810384) (lf 7305739390291907379208) (lf 15973810384) (lf 15973810384))) (node (node (lf 4362313745) (lf 1008885487811190800) (lf 9076689904751377694788) (lf 4362313745)) (node (lf 12953559197) (lf 7895990175650529263644) (lf 12953559197) (lf 12953559197)) (node (lf 104576584825608356753915930) (lf 137998104920076) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 2023609) (lf 8560036924712169029644) (lf 2023609) (lf 2023609))))) (node (node (node (node (lf 548871) (lf 114852675792889672121417788) (lf 882782501369053196) (lf 548871)) (node (lf 10773348927599370608674) (lf 900805692213452828) (lf 936857582734803014) (lf 10773348927599370608674)) (node (lf 12819292335) (lf 7896071240443822080028) (lf 12819292335) (lf 12819292335)) (node (lf 8389369933) (lf 1130517865209397262) (lf 8389369933) (lf 8389369933))) (node (node (lf 92918464454791) (lf 3178785) (lf 1107966880112836628) (lf 92918464454791)) (node (lf 1417261) (lf 1008905283517022260) (lf 1417261) (lf 1417261)) (node (lf 114912455614661) (lf 1135017068535447624) (lf 114912455614661) (lf 114912455614661)) (node (lf 7047258181) (lf 134148203610139) (lf 7047258181) (lf 7047258181))) (node (node (lf 783705509597364358) (lf 3391821) (lf 9076861016248450646038) (lf 783705509597364358)) (node (lf 16308936883) (lf 1144037463741677664) (lf 16308936883) (lf 16308936883)) (node (lf 7449747527) (lf 7896071253637961613364) (lf 7449747527) (lf 7449747527)) (node (lf 16040960235) (lf 8559919828922833928200) (lf 16040960235) (lf 16040960235))) (node (node (lf 12282159251) (lf 3309943) (lf 891820483057057840) (lf 12282159251)) (node (lf 4362543157) (lf 7896107262643771342864) (lf 4362543157) (lf 4362543157)) (node (lf 14295802005) (lf 8265096220299510841420) (lf 14295802005) (lf 14295802005)) (node (lf 13724904574675183108148) (lf 8560226073697495678984) (lf 13724904574675183108148) (lf 13724904574675183108148)))) (node (node (node (lf 1597587) (lf 115457101795695841518534718) (lf 6051207674188580175886) (lf 1597587)) (node (lf 8412526040113556504708) (lf 1135014318951071772) (lf 1108013060272865384) (lf 8412526040113556504708)) (node (lf 12953567416) (lf 8265096193911231774748) (lf 12953567416) (lf 12953567416)) (node (lf 794719) (lf 1062930883167870996) (lf 794719) (lf 794719))) (node (node (lf 9597722763) (lf 3457325) (lf 7674737328758622568468) (lf 9597722763)) (node (lf 130303739125901) (lf 954868685058244672) (lf 130303739125901) (lf 130303739125901)) (node (lf 14027399305) (lf 7527082324569524437036) (lf 14027399305) (lf 14027399305)) (node (lf 16443547813) (lf 936856480001851419) (lf 16443547813) (lf 16443547813))) (node (node (lf 44533509398541) (lf 3490133) (lf 7305739405685070168100) (lf 44533509398541)) (node (lf 101716973740197) (lf 774711504548495376) (lf 101716973740197) (lf 101716973740197)) (node (lf 5436448841) (lf 7527136373262611120182) (lf 5436448841) (lf 5436448841)) (node (lf 16980484325) (lf 8707529810309797806088) (lf 16980484325) (lf 16980484325))) (node (node (lf 1261038683465875464) (lf 3473791) (lf 1108013059601662000) (lf 1261038683465875464)) (node (lf 516123) (lf 9372080975723843518480) (lf 516123) (lf 516123)) (node (lf 14430134471) (lf 137998641618964) (lf 14430134471) (lf 14430134471)) (node (lf 9298262528114529304756) (lf 7231763265011608305676) (lf 9298262528114529304756) (lf 9298262528114529304756)))) (node (node (node (lf 13221568645) (lf 3219847) (lf 9076680867865308987406) (lf 13221568645)) (node (lf 6715398561535624495238) (lf 123156577935456) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 117111747322053) (lf 900815594260594734) (lf 117111747322053) (lf 117111747322053)) (node (lf 15101321425) (lf 1130534358420930582) (lf 15101321425) (lf 15101321425))) (node (node (lf 81000833945388945089052676) (lf 3506485) (lf 738672805482364950) (lf 81000833945388945089052676)) (node (lf 61026184060943) (lf 1144021520621748288) (lf 61026184060943) (lf 61026184060943)) (node (lf 44535388872717) (lf 8265060173910305767468) (lf 44535388872717) (lf 44535388872717)) (node (lf 15638257863) (lf 1130531063778312272) (lf 15638257863) (lf 15638257863))) (node (node (lf 1543675923) (lf 3408225) (lf 8560226089090658467876) (lf 1543675923)) (node (lf 1499191) (lf 8264916043329066860560) (lf 1499191) (lf 1499191)) (node (lf 15101206673) (lf 9298167919530025418806) (lf 15101206673) (lf 15101206673)) (node (lf 17114718439) (lf 9076536749378697986056) (lf 17114718439) (lf 17114718439))) (node (node (lf 120958896808076) (lf 819734301515366416) (lf 8707800052675719594040) (lf 120958896808076)) (node (lf 1548349) (lf 7379472334386467536924) (lf 1548349) (lf 1548349)) (node (lf 1745097) (lf 1130512367248523272) (lf 1745097) (lf 1745097)) (node (lf 17114783927) (lf 6125057699778824273932) (lf 17114783927) (lf 17114783927)))) (node (node (node (lf 2617434119) (lf 3178765) (lf 8781325800401094754324) (lf 2617434119)) (node (lf 1044936279962468516) (lf 878307492130979886) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 963880284776317062) (lf 900819992307105846) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 1990885) (lf 1130517866820010022) (lf 1990885) (lf 1990885))) (node (node (lf 6346382602072256233604) (lf 3375425) (lf 9076680872263355498518) (lf 6346382602072256233604)) (node (lf 1071961176664260750) (lf 1144026463994478659) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 121510062301381) (lf 7896071250339426730030) (lf 121510062301381) (lf 121510062301381)) (node (lf 1908967) (lf 138004548026476) (lf 1908967) (lf 1908967))) (node (node (lf 99516339626131) (lf 3457387) (lf 9076680881059448520742) (lf 99516339626131)) (node (lf 135802102669479) (lf 7379517363785671557136) (lf 135802102669479) (lf 135802102669479)) (node (lf 46734814781461) (lf 9371900858127027437632) (lf 46734814781461) (lf 46734814781461)) (node (lf 111830139851395719213236274) (lf 8781478916191355863048) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 794641) (lf 1143993478645571600) (lf 8781587035567761784900) (lf 794641)) (node (lf 16980091061) (lf 7084360458003596869660) (lf 16980091061) (lf 16980091061)) (node (lf 2056413) (lf 1130517865075179532) (lf 2056413) (lf 2056413)) (node (lf 1908921) (lf 882782497342357516) (lf 1908921) (lf 1908921))))) (node (node (node (node (lf 1138821) (lf 1139548161054703804) (lf 9002902897670079692812) (lf 1138821)) (node (lf 95119098552453) (lf 918841536836894748) (lf 9076861042636729712710) (lf 95119098552453)) (node (lf 17114325167) (lf 7527172387765978988572) (lf 17114325167) (lf 17114325167)) (node (lf 15101305037) (lf 1130538755930636302) (lf 15101305037) (lf 15101305037))) (node (node (lf 110510650499205) (lf 3260709) (lf 7674674278363839266836) (lf 110510650499205)) (node (lf 26941055082509) (lf 864791188510081078) (lf 26941055082509) (lf 26941055082509)) (node (lf 128107132035271) (lf 1135019267558703180) (lf 128107132035271) (lf 128107132035271)) (node (lf 7315693605) (lf 1130511270958104632) (lf 7315693605) (lf 7315693605))) (node (node (lf 44531361898509) (lf 3539277) (lf 8560036937906308562980) (lf 44531361898509)) (node (lf 8929043885775664726162) (lf 756690508969115664) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 7449698375) (lf 7822320306140008218676) (lf 7449698375) (lf 7449698375)) (node (lf 16040943787) (lf 630578723212591112) (lf 16040943787) (lf 16040943787))) (node (node (lf 14429905047) (lf 3219847) (lf 1071964470836232240) (lf 14429905047)) (node (lf 12416639157) (lf 7822338300747308433424) (lf 12416639157) (lf 12416639157)) (node (lf 9003002017000365523092) (lf 9298122895628379537484) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 139104664576213) (lf 9076734907762302648328) (lf 139104664576213) (lf 139104664576213)))) (node (node (node (lf 1409359877) (lf 1148555360443547838) (lf 7231862345302922264590) (lf 1409359877)) (node (lf 10846928735012479320070) (lf 94569275613228) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 614467) (lf 9371909845535072895004) (lf 614467) (lf 614467)) (node (lf 1040479) (lf 1130537656821645332) (lf 1040479) (lf 1040479))) (node (node (lf 13624270987) (lf 3408175) (lf 9076689878363098628116) (lf 13624270987)) (node (lf 130304812884109) (lf 963875879145463872) (lf 130304812884109) (lf 130304812884109)) (node (lf 630859) (lf 7527091331768779194412) (lf 630859) (lf 630859)) (node (lf 7449944167) (lf 1130534361507938372) (lf 7449944167) (lf 7449944167))) (node (node (lf 5436219409) (lf 3424599) (lf 8781478931584518651940) (lf 5436219409)) (node (lf 103916265447589) (lf 864783497096069136) (lf 103916265447589) (lf 103916265447589)) (node (lf 5436416017) (lf 9298023804341949300790) (lf 5436416017) (lf 5436416017)) (node (lf 16980484269) (lf 666607520231620616) (lf 16980484269) (lf 16980484269))) (node (node (lf 1286173) (lf 3211649) (lf 7674728341350577111096) (lf 1286173)) (node (lf 94905178124558540946620442) (lf 864783497901375516) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 16577650887) (lf 138005084799003) (lf 16577650887) (lf 16577650887)) (node (lf 65428660084791) (lf 639588121490604044) (lf 65428660084791) (lf 65428660084791)))) (node (node (node (lf 11074183301) (lf 3350935) (lf 936826796409225230) (lf 11074183301)) (node (lf 8486322024707295297670) (lf 138551552704636) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8412634141899923931268) (lf 1008901985317683246) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 942181) (lf 891802890870751259) (lf 942181) (lf 942181))) (node (node (lf 112709673787531) (lf 3424567) (lf 828744798566744086) (lf 112709673787531)) (node (lf 91277957943850287122169894) (lf 1008916280780783688) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 100344827939109294114947140) (lf 9371954890327439704108) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16040911015) (lf 1130538760359821392) (lf 16040911015) (lf 16040911015))) (node (node (lf 12013707411) (lf 3514795) (lf 9076734923155465437220) (lf 12013707411)) (node (lf 65424633258023) (lf 7084333429808762830864) (lf 65424633258023) (lf 65424633258023)) (node (lf 5704933395) (lf 7896107289032050409536) (lf 5704933395) (lf 5704933395)) (node (lf 16040960233) (lf 882780298319101960) (lf 16040960233) (lf 16040960233))) (node (node (lf 12751913102) (lf 900809545336029200) (lf 8781695115361749106744) (lf 12751913102)) (node (lf 4094074925) (lf 8264916049926136627228) (lf 4094074925) (lf 4094074925)) (node (lf 761931) (lf 1130534357481406472) (lf 761931) (lf 761931)) (node (lf 140204310421687) (lf 7305649320498383061004) (lf 140204310421687) (lf 140204310421687)))) (node (node (node (lf 10134560903) (lf 3162383) (lf 7231862348601457147924) (lf 10134560903)) (node (lf 1044936279962452104) (lf 1008901984982138926) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 1646665) (lf 1135007172930797622) (lf 1646665) (lf 1646665)) (node (lf 1990887) (lf 1130537658029604902) (lf 1990887) (lf 1990887))) (node (node (lf 7527046286980775231620) (lf 3178821) (lf 8707754997987748134934) (lf 7527046286980775231620)) (node (lf 26941189365777) (lf 1135023662652096579) (lf 26941189365777) (lf 26941189365777)) (node (lf 130306960629957) (lf 8265042160611307880494) (lf 130306960629957) (lf 130306960629957)) (node (lf 15638257833) (lf 1130538762775740532) (lf 15638257833) (lf 15638257833))) (node (node (lf 117108525670533) (lf 3309933) (lf 936839990548758566) (lf 117108525670533)) (node (lf 105015642742935) (lf 8264961079325340647440) (lf 105015642742935) (lf 105015642742935)) (node (lf 64327135043605) (lf 9298167925027583557696) (lf 64327135043605) (lf 64327135043605)) (node (lf 16577880275) (lf 7674728314962298044424) (lf 16577880275) (lf 16577880275))) (node (node (lf 1335331) (lf 878296495806578716) (lf 8707908145663846449220) (lf 1335331)) (node (lf 9298023808193998979228) (lf 8264952078723155656732) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 1728715) (lf 1130534357749841932) (lf 1728715) (lf 1728715)) (node (lf 1040507) (lf 1062926485121531916) (lf 1040507) (lf 1040507))))) (node (node (node (node (lf 1138823) (lf 2089087) (lf 8707908114877520871436) (lf 1138823)) (node (lf 125905424130181) (lf 963859940924637212) (lf 1107994368575193158) (lf 125905424130181)) (node (lf 70922862534705) (lf 9298059818845317169180) (lf 70922862534705) (lf 70922862534705)) (node (lf 16980353237) (lf 81367081902100) (lf 16980353237) (lf 16980353237))) (node (node (lf 900799099506311300) (lf 3211559) (lf 7305793440084505690132) (lf 900799099506311300)) (node (lf 59926403915789) (lf 1008906383028650038) (lf 59926403915789) (lf 59926403915789)) (node (lf 128106595147913) (lf 1008923975550238806) (lf 128106595147913) (lf 128106595147913)) (node (lf 15906709733) (lf 1130531062167699512) (lf 15906709733) (lf 15906709733))) (node (node (lf 3288473615) (lf 3457359) (lf 891802890870849572) (lf 3288473615)) (node (lf 64325255864357) (lf 7084252365015470014480) (lf 64325255864357) (lf 64325255864357)) (node (lf 7449665551) (lf 8265060178308352278580) (lf 7449665551) (lf 7449665551)) (node (lf 68726792478765) (lf 6051198663690790535176) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 3825393685) (lf 3441021) (lf 1044943972181000240) (lf 3825393685)) (node (lf 106115288703145) (lf 9371864802941729341456) (lf 106115288703145) (lf 106115288703145)) (node (lf 65427317907527) (lf 8265105231896812109908) (lf 65427317907527) (lf 65427317907527)) (node (lf 16980549813) (lf 1044909888931430408) (lf 16980549813) (lf 16980549813)))) (node (node (node (lf 2483134469) (lf 70927023841345) (lf 8781388847497343172622) (lf 2483134469)) (node (lf 88859811120685952352403462) (lf 107215269986368) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1663171) (lf 783720904437121068) (lf 1663171) (lf 1663171)) (node (lf 17114587351) (lf 1130494776001740822) (lf 17114587351) (lf 17114587351))) (node (node (lf 42334217674763) (lf 3178801) (lf 9002947938064399990804) (lf 42334217674763)) (node (lf 1062952877763674252) (lf 1008911876090257472) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 15772262603) (lf 7527136367765052981292) (lf 15772262603) (lf 15772262603)) (node (lf 7986864231) (lf 1130517868967493702) (lf 7986864231) (lf 7986864231))) (node (node (lf 114908697043081) (lf 3359067) (lf 9076680879959936892964) (lf 114908697043081)) (node (lf 103915996881045) (lf 963862688898400272) (lf 103915996881045) (lf 103915996881045)) (node (lf 12396644407632368042000) (lf 8265042165009354391606) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 9298226494919463764140) (lf 7305586267904576503816) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 85837127663780156267462668) (lf 702640711203520528) (lf 9076680890955053170744) (lf 85837127663780156267462668)) (node (lf 2056381) (lf 963862689703706652) (lf 2056381) (lf 2056381)) (node (lf 135804116066455) (lf 1130484879457419272) (lf 135804116066455) (lf 135804116066455)) (node (lf 13798732086116386390102) (lf 6789068428839538032652) (lf 13798732086116386390102) (lf 13798732086116386390102)))) (node (node (node (lf 1105927) (lf 3547567) (lf 6124994653782087483412) (lf 1105927)) (node (lf 101716168335497) (lf 864785690951942188) (lf 101716168335497) (lf 101716168335497)) (node (lf 5839069255) (lf 864790095776448564) (lf 5839069255) (lf 5839069255)) (node (lf 942183) (lf 936838890701586468) (lf 942183) (lf 942183))) (node (node (lf 95117487743109) (lf 3277113) (lf 7305739397988488773654) (lf 95117487743109)) (node (lf 96218744414351) (lf 1144024269602144328) (lf 96218744414351) (lf 96218744414351)) (node (lf 100344827939107644646129676) (lf 7084369475098456277038) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 9076870068535266164902) (lf 1130537662458789992) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 945853788350218387) (lf 3342691) (lf 9003056033251550101540) (lf 945853788350218387)) (node (lf 93696104730989123407855638) (lf 6715425569931664982032) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 16309199059) (lf 7822338327135587500096) (lf 16309199059) (lf 16309199059)) (node (lf 130857723298000) (lf 1062924286098276360) (lf 130857723298000) (lf 130857723298000))) (node (node (lf 122058542596238) (lf 954852740864573456) (lf 7674737355146901635140) (lf 122058542596238)) (node (lf 8389107757) (lf 6715398554930970476572) (lf 8389107757) (lf 8389107757)) (node (lf 778267) (lf 1130481581190922252) (lf 778267) (lf 778267)) (node (lf 2023669) (lf 738667313292935180) (lf 2023669) (lf 2023669)))) (node (node (node (lf 11208351879) (lf 3424537) (lf 7674593213570546450452) (lf 11208351879)) (node (lf 3154468875) (lf 864790095440904244) (lf 3154468875) (lf 3154468875)) (node (lf 57729796874311) (lf 963875884648546368) (lf 57729796874311) (lf 57729796874311)) (node (lf 1925315) (lf 138001863180336) (lf 1925315) (lf 1925315))) (node (node (lf 9961448974183116652550) (lf 3293509) (lf 891795198181949462) (lf 9961448974183116652550)) (node (lf 1369121227842879504) (lf 1135024762163740739) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 8117504253868195217548) (lf 9298167915131978907694) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 15638241449) (lf 5460866824533992112136) (lf 15638241449) (lf 15638241449))) (node (node (lf 954848892909928580) (lf 3473779) (lf 1071947979370119206) (lf 954848892909928580)) (node (lf 9076653869361651925142) (lf 7527136352371890192400) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 12544308434414017740820) (lf 8265096218100487585864) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 68727329415253) (lf 9076680864566774104072) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 417827) (lf 810733699330375708) (lf 1062957272789778500) (lf 417827)) (node (lf 8523358271) (lf 7527091322972686172188) (lf 8523358271) (lf 8523358271)) (node (lf 1810525) (lf 1130485979371716622) (lf 1810525) (lf 1810525)) (node (lf 2089211) (lf 7674674273965792755724) (lf 2089211) (lf 2089211)))))) (node (node (node (node (node (lf 286725) (lf 68727329366077) (lf 8560172032700990390284) (lf 286725)) (node (lf 1351717) (lf 864776894858919964) (lf 8781587036667273412678) (lf 1351717)) (node (lf 12953575599) (lf 7379562406379015110684) (lf 12953575599) (lf 12953575599)) (node (lf 6241820749) (lf 1130504671069667342) (lf 6241820749) (lf 6241820749))) (node (node (lf 1122313) (lf 3473693) (lf 1044916484390125588) (lf 1122313)) (node (lf 11745452171) (lf 900827139937992756) (lf 11745452171) (lf 11745452171)) (node (lf 57729259970569) (lf 954873083440300104) (lf 57729259970569) (lf 57729259970569)) (node (lf 1876069) (lf 129749620228123) (lf 1876069) (lf 1876069))) (node (node (lf 11745239183) (lf 3424585) (lf 936831194455736342) (lf 11745239183)) (node (lf 7717969971) (lf 1135030264486920288) (lf 7717969971) (lf 7717969971)) (node (lf 5436432455) (lf 7379562419573154644020) (lf 5436432455) (lf 5436432455)) (node (lf 1925227) (lf 7231754255613330292744) (lf 1925227) (lf 1925227))) (node (node (lf 5838921751) (lf 3162487) (lf 1062950674377408560) (lf 5838921751)) (node (lf 35737953558581) (lf 9371810759746200797200) (lf 35737953558581) (lf 35737953558581)) (node (lf 14832804037) (lf 9371954905720602493000) (lf 14832804037) (lf 14832804037)) (node (lf 64328208916533) (lf 9002902895471056437256) (lf 64328208916533) (lf 64328208916533)))) (node (node (node (lf 1335435) (lf 115457138711704186634747998) (lf 1062926486464200716) (lf 1335435)) (node (lf 8412526040113757855906) (lf 1008913529384468508) (lf 9076897076931306881104) (lf 8412526040113757855906)) (node (lf 106115624304824) (lf 9298077833243826683932) (lf 106115624304824) (lf 106115624304824)) (node (lf 9298167940976408625308) (lf 936830091722448916) (lf 9298167940976408625308) (lf 9298167940976408625308))) (node (node (lf 1138699) (lf 3375405) (lf 9002893894868871446548) (lf 1138699)) (node (lf 90673421238059478307602444) (lf 900827140743299136) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 13490495625) (lf 7084333445201925619756) (lf 13490495625) (lf 13490495625)) (node (lf 15906676933) (lf 138001058365496) (lf 15906676933) (lf 15906676933))) (node (node (lf 44531361882121) (lf 3391829) (lf 1098968476816900132) (lf 44531361882121)) (node (lf 93091568025198314593337364) (lf 8264843985735028801552) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 12322920488879407022094) (lf 9298167918430513791028) (lf 12322920488879407022094) (lf 12322920488879407022094)) (node (lf 16980484331) (lf 7305577260705321746440) (lf 16980484331) (lf 16980484331))) (node (node (lf 466965) (lf 3383707) (lf 108860241657904) (lf 466965)) (node (lf 499755) (lf 9371909838938003128336) (lf 499755) (lf 499755)) (node (lf 12618104419007622332438) (lf 9372081014206750490710) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 139104664461493) (lf 6051171644292049518604) (lf 139104664461493) (lf 139104664461493)))) (node (node (node (lf 9463472261) (lf 3162371) (lf 828740400520232974) (lf 9463472261)) (node (lf 127005875314855) (lf 112163273637964) (lf 127005875314855) (lf 127005875314855)) (node (lf 97926681115943860034904130) (lf 1135001675372658732) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 8657838173) (lf 1130517865746268182) (lf 8657838173) (lf 8657838173))) (node (node (lf 42334217674757) (lf 3391797) (lf 9076861015148939018260) (lf 42334217674757)) (node (lf 34637904994343) (lf 1144019866924613667) (lf 34637904994343) (lf 34637904994343)) (node (lf 42336231399437) (lf 7527172396562072010796) (lf 42336231399437) (lf 42336231399437)) (node (lf 6912794663) (lf 1130538759688732742) (lf 6912794663) (lf 6912794663))) (node (node (lf 114358941237384) (lf 3539291) (lf 9002902910864219226148) (lf 114358941237384)) (node (lf 9002839869819446395028) (lf 7379472327789397770256) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14027432081) (lf 7896161326730020814902) (lf 14027432081) (lf 14027432081)) (node (lf 13503584176538450182190) (lf 675614719486377992) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 103364630315148) (lf 783705504496336912) (lf 9076689898154307928120) (lf 103364630315148)) (node (lf 2056371) (lf 6641602571436743295004) (lf 2056371) (lf 2056371)) (node (lf 1843415) (lf 882780298318929928) (lf 1843415) (lf 1843415)) (node (lf 16577880247) (lf 675616913140924428) (lf 16577880247) (lf 16577880247)))) (node (node (node (lf 1543626759) (lf 3326217) (lf 7674521155976508391444) (lf 1543626759)) (node (lf 128104447385737) (lf 1008900880973979692) (lf 128104447385737) (lf 128104447385737)) (node (lf 127008023060679) (lf 1008905283852566580) (lf 127008023060679) (lf 127008023060679)) (node (lf 106994141370981130044981282) (lf 1130504672680280102) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 95118293049477) (lf 3506491) (lf 7674728322658879438870) (lf 95118293049477)) (node (lf 855780147877691534) (lf 1008918479804039244) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 130305886871749) (lf 7379562416274619760686) (lf 130305886871749) (lf 130305886871749)) (node (lf 1621353597059760200) (lf 1108015258624950299) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 5704687637) (lf 3309929) (lf 91268055433254) (lf 5704687637)) (node (lf 101717107957911) (lf 7896017190651223769104) (lf 101717107957911) (lf 101717107957911)) (node (lf 8929188018558074372242) (lf 7896161332227578953792) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 15839592656) (lf 7674674271766769500168) (lf 15839592656) (lf 15839592656))) (node (node (lf 6509797393) (lf 1008913528579162128) (lf 891820486949388356) (lf 6509797393)) (node (lf 16980123837) (lf 8264925057125391384604) (lf 16980123837) (lf 16980123837)) (node (lf 1827037) (lf 1130504670935449612) (lf 1827037) (lf 1827037)) (node (lf 2007273) (lf 8707610877302113878028) (lf 2007273) (lf 2007273))))) (node (node (node (node (lf 155659) (lf 114852565098911132447113276) (lf 7674737324360576057356) (lf 155659)) (node (lf 10773348923200854310916) (lf 900827138327379996) (lf 8707908146763358076998) (lf 10773348923200854310916)) (node (lf 1564855) (lf 8265006121918684200988) (lf 1564855) (lf 1564855)) (node (lf 6241755165) (lf 1130531059349127182) (lf 6241755165) (lf 6241755165))) (node (node (lf 110510650499207) (lf 3178789) (lf 81372450783252) (lf 110510650499207)) (node (lf 26941055131661) (lf 1008905279020490804) (lf 26941055131661) (lf 26941055131661)) (node (lf 13490512069) (lf 1144024267790205000) (lf 13490512069) (lf 13490512069)) (node (lf 7047258149) (lf 138005084799024) (lf 7047258149) (lf 7047258149))) (node (node (lf 1187857) (lf 3440973) (lf 747687701318516772) (lf 1187857)) (node (lf 12282388627) (lf 1144052854756982908) (lf 12282388627) (lf 12282388627)) (node (lf 5436399631) (lf 8265006135112823734324) (lf 5436399631) (lf 5436399631)) (node (lf 15906726091) (lf 8707493781512778776584) (lf 15906726091) (lf 15906726091))) (node (node (lf 14429642899) (lf 3342711) (lf 936856480001851440) (lf 14429642899)) (node (lf 1405158271937331252) (lf 8265042144118633463824) (lf 1405158271937331252) (lf 1405158271937331252)) (node (lf 16443416725) (lf 9298113888429124780108) (lf 16443416725) (lf 16443416725)) (node (lf 16980549875) (lf 8707800026287440527368) (lf 16980549875) (lf 16980549875)))) (node (node (node (lf 7158066364012550996100) (lf 140204310388959) (lf 6125057700878335901710) (lf 7158066364012550996100)) (node (lf 1368103) (lf 1144003926019784732) (lf 9076870070726705397868) (lf 1368103)) (node (lf 12953551032) (lf 9371900838335818137628) (lf 12953551032) (lf 12953551032)) (node (lf 8523620447) (lf 1130533258775068692) (lf 8523620447) (lf 8523620447))) (node (node (lf 11476770955) (lf 3506477) (lf 8560181044298291658772) (lf 11476770955)) (node (lf 103915460010125) (lf 954868679756505152) (lf 103915460010125) (lf 103915460010125)) (node (lf 15638012041) (lf 8264952087519248678956) (lf 15638012041) (lf 15638012041)) (node (lf 15369543845) (lf 1130517868833275972) (lf 15369543845) (lf 15369543845))) (node (node (lf 3288473609) (lf 3539285) (lf 7674674287159932289060) (lf 3288473609)) (node (lf 99517816152213) (lf 783718703803252752) (lf 99517816152213) (lf 99517816152213)) (node (lf 6510223437) (lf 7822284278442500816950) (lf 6510223437) (lf 6510223437)) (node (lf 15906676941) (lf 8781316786604770230280) (lf 15906676941) (lf 15906676941))) (node (node (lf 237595) (lf 3506559) (lf 1108015258624950320) (lf 237595)) (node (lf 417835) (lf 774711505353801756) (lf 417835) (lf 417835)) (node (lf 14430134423) (lf 137998775836694) (lf 14430134423) (lf 14430134423)) (node (lf 2023543) (lf 7305550241306580729868) (lf 2023543) (lf 2023543)))) (node (node (node (lf 10000375941) (lf 3293443) (lf 8707754993589701623822) (lf 10000375941)) (node (lf 8486322024707362447522) (lf 123156577386563) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 117111747289221) (lf 918829992770109486) (lf 117111747289221) (lf 117111747289221)) (node (lf 15101305041) (lf 1130538756467507222) (lf 15101305041) (lf 15101305041))) (node (node (lf 81000834017446539126980612) (lf 3522869) (lf 7305649325995941199894) (lf 81000834017446539126980612)) (node (lf 25841409253391) (lf 918844288233209928) (lf 25841409253391) (lf 25841409253391)) (node (lf 59928820162573) (lf 8265096202707324796972) (lf 59928820162573) (lf 59928820162573)) (node (lf 15638257831) (lf 1130533262801600592) (lf 15638257831) (lf 15638257831))) (node (node (lf 3422724115) (lf 3440993) (lf 8707800041680603316260) (lf 3422724115)) (node (lf 31339772698647) (lf 9297933711458680799248) (lf 31339772698647) (lf 31339772698647)) (node (lf 1008921229187940496) (lf 9371954895824997842998) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 16040911023) (lf 6789149491433807593480) (lf 16040911023) (lf 16040911023))) (node (node (lf 990895282651824268) (lf 864780748316999696) (lf 9076734934150581715000) (lf 990895282651824268)) (node (lf 4362575925) (lf 7527046286976412385308) (lf 4362575925) (lf 4362575925)) (node (lf 1843401) (lf 1130517864806744072) (lf 1843401) (lf 1843401)) (node (lf 16577781975) (lf 738667307924226060) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 4764917767) (lf 3195149) (lf 9076473705580984451092) (lf 4764917767)) (node (lf 1044928033423917192) (lf 900827139535339566) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 1035937878814244998) (lf 918834390816620598) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1876163) (lf 1130531060959739942) (lf 1876163) (lf 1876163))) (node (node (lf 7526974222789667537028) (lf 3408193) (lf 882787998927192086) (lf 7526974222789667537028)) (node (lf 1071961176664227982) (lf 963886874261880899) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 130306155323589) (lf 8265006131814288850990) (lf 130306155323589) (lf 130306155323589)) (node (lf 15638257865) (lf 1130537662861443182) (lf 15638257865) (lf 15638257865))) (node (node (lf 117108525670547) (lf 3539307) (lf 7674737338654227218470) (lf 117108525670547)) (node (lf 135802102669463) (lf 7527091316375616405520) (lf 135802102669463) (lf 135802102669463)) (node (lf 64327135158293) (lf 8265105220901695832128) (lf 64327135158293) (lf 64327135158293)) (node (lf 16577896691) (lf 9002839845076273135624) (lf 16577896691) (lf 16577896691))) (node (node (lf 794689) (lf 1144021517400522768) (lf 9002947964452679057476) (lf 794689)) (node (lf 12684992669) (lf 7379508363183486566428) (lf 12684992669) (lf 12684992669)) (node (lf 1827027) (lf 1130531059214909452) (lf 1827027) (lf 1827027)) (node (lf 135256306679992) (lf 891789696731316236) (lf 135256306679992) (lf 135256306679992))))) (node (node (node (node (lf 1204357) (lf 1139548161054572732) (lf 9076689873965052117004) (lf 1204357)) (node (lf 125905692598437) (lf 954852741669879836) (lf 1062958372301406278) (lf 125905692598437)) (node (lf 2089151) (lf 7822320292945868685340) (lf 2089151) (lf 2089151)) (node (lf 16980386013) (lf 78073915727886) (lf 16980386013) (lf 16980386013))) (node (node (lf 110512261111941) (lf 3309861) (lf 8560117993903508357140) (lf 110512261111941)) (node (lf 59926672416805) (lf 878307492667850806) (lf 59926672416805) (lf 59926672416805)) (node (lf 114912455614601) (lf 1144026466813460556) (lf 114912455614601) (lf 114912455614601)) (node (lf 7852564549) (lf 891813885987192859) (lf 7852564549) (lf 7852564549))) (node (node (lf 1140973577) (lf 3359055) (lf 8781397866791225835556) (lf 1140973577)) (node (lf 1482805) (lf 6346382602065745772560) (lf 1482805) (lf 1482805)) (node (lf 5033746447) (lf 8265042163909842763828) (lf 5033746447) (lf 5033746447)) (node (lf 9224444023324234301610) (lf 639585917098639368) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 963870385950048390) (lf 3375485) (lf 1107993268392067120) (lf 963870385950048390)) (node (lf 106115288719529) (lf 7896125277042280857616) (lf 106115288719529) (lf 106115288719529)) (node (lf 1761367) (lf 9298167931624653324364) (lf 1761367) (lf 1761367)) (node (lf 139104664576181) (lf 936823497874341896) (lf 139104664576181) (lf 139104664576181)))) (node (node (node (lf 2483101701) (lf 1148555359906676926) (lf 7305649321597894688782) (lf 2483101701)) (node (lf 10847144912193109418018) (lf 95668787241006) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 680003) (lf 9298167905236374257692) (lf 680003) (lf 680003)) (node (lf 15101321431) (lf 1130538756333289492) (lf 15101321431) (lf 15101321431))) (node (node (lf 909820592747806859) (lf 3457327) (lf 8560226080294565445652) (lf 909820592747806859)) (node (lf 846771849111306380) (lf 963877535526600768) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 5167996939) (lf 7896026213243641315372) (lf 5167996939) (lf 5167996939)) (node (lf 7986815079) (lf 1130537660042870852) (lf 7986815079) (lf 7986815079))) (node (node (lf 79724190736521) (lf 3473751) (lf 7305793448880598712356) (lf 79724190736521)) (node (lf 101716973625493) (lf 900812294115098640) (lf 101716973625493) (lf 101716973625493)) (node (lf 6510223377) (lf 9371810780636921724982) (lf 6510223377) (lf 6510223377)) (node (lf 15906480301) (lf 675614714117668872) (lf 15906480301) (lf 15906480301))) (node (node (lf 1946329101) (lf 3244417) (lf 8560172056890246201400) (lf 1946329101)) (node (lf 1564861) (lf 900812294920405020) (lf 1564861) (lf 1564861)) (node (lf 14430036119) (lf 16845373467) (lf 14430036119) (lf 14430036119)) (node (lf 69826975162423) (lf 5534689831825006821388) (lf 69826975162423) (lf 69826975162423)))) (node (node (node (lf 13221666949) (lf 3449251) (lf 9076842997451894620174) (lf 13221666949)) (node (lf 101716168335525) (lf 139649252352126) (lf 101716168335525) (lf 101716168335525)) (node (lf 8412670170696942895236) (lf 1135002774884286510) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 827459) (lf 891802894427799588) (lf 827459) (lf 827459))) (node (node (lf 95118293049483) (lf 3506487) (lf 882787994900496406) (lf 95118293049483)) (node (lf 91277957943850287122169870) (lf 1135017065582231619) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 100344237589254090412032012) (lf 9372080991117006307372) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16577781959) (lf 138002668978256) (lf 16577781959) (lf 16577781959))) (node (node (lf 14161191059) (lf 3162467) (lf 936838891037130788) (lf 14161191059)) (node (lf 65424633159703) (lf 7379481334988652527632) (lf 65424633159703) (lf 65424633159703)) (node (lf 7718232147) (lf 8265042170506912530496) (lf 7718232147) (lf 7718232147)) (node (lf 16040960209) (lf 891787497708060680) (lf 16040960209) (lf 16040960209))) (node (node (lf 14899396750) (lf 900827137522073616) (lf 9076843020541638803512) (lf 14899396750)) (node (lf 4094074909) (lf 9297933718055750565916) (lf 4094074909) (lf 4094074909)) (node (lf 761883) (lf 1130537656016338952) (lf 761883) (lf 761883)) (node (lf 140204310323383) (lf 7674584201973245181964) (lf 140204310323383) (lf 140204310323383)))) (node (node (node (lf 11208302727) (lf 3244303) (lf 7305649324896429572116) (lf 11208302727)) (node (lf 1400875) (lf 1008901980485607470) (lf 1400875) (lf 1400875)) (node (lf 44535120453701) (lf 900825489865244736) (lf 44535120453701) (lf 44535120453701)) (node (lf 1892547) (lf 1130538757541249062) (lf 1892547) (lf 1892547))) (node (node (lf 7527046286980976582788) (lf 3195205) (lf 8781541974282720559126) (lf 7527046286980976582788)) (node (lf 35737416622097) (lf 1144030862041055299) (lf 35737416622097) (lf 35737416622097)) (node (lf 121509793800333) (lf 8265060175009817395246) (lf 121509793800333) (lf 121509793800333)) (node (lf 1908965) (lf 138005084897396) (lf 1908965) (lf 1908965))) (node (node (lf 117110136348821) (lf 3162479) (lf 8707908129171172032550) (lf 117110136348821)) (node (lf 135801968320663) (lf 9297978747454954586128) (lf 135801968320663) (lf 135801968320663)) (node (lf 12544308438262509879364) (lf 9371954901322555981888) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 16577880243) (lf 8560172030501967134728) (lf 16577880243) (lf 16577880243))) (node (node (lf 303139) (lf 783712101566103580) (lf 9076843027138708570180) (lf 303139)) (node (lf 1564735) (lf 9297969746852769595420) (lf 1564735) (lf 1564735)) (node (lf 2056403) (lf 1130537656284774412) (lf 2056403) (lf 2056403)) (node (lf 1007731) (lf 76974404272140) (lf 1007731) (lf 1007731))))) (node (node (node (node (lf 1204359) (lf 70927023792239) (lf 9003056020057410568204) (lf 1204359)) (node (lf 99517413499013) (lf 963856087936163868) (lf 8707908152260916215888) (lf 99517413499013)) (node (lf 8657575993) (lf 9371846795140289593372) (lf 8657575993) (lf 8657575993)) (node (lf 14832803997) (lf 81372115238932) (lf 14832803997) (lf 14832803997))) (node (node (lf 7379454313395251101828) (lf 3227943) (lf 7674728321559367811092) (lf 7379454313395251101828)) (node (lf 90673421238059478307651620) (lf 1008906378532118582) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 14027399365) (lf 1135024765116842070) (lf 14027399365) (lf 14027399365)) (node (lf 16443580645) (lf 1130533261190987832) (lf 16443580645) (lf 16443580645))) (node (node (lf 5435957263) (lf 3490127) (lf 936838887815643172) (lf 5435957263)) (node (lf 64325255864341) (lf 7379400270195359711248) (lf 64325255864341) (lf 64325255864341)) (node (lf 12322920488879407054918) (lf 9298077846437966217268) (lf 12322920488879407054918) (lf 12322920488879407054918)) (node (lf 68726792233005) (lf 6124985639985762959368) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 188425) (lf 3473789) (lf 1062958370958917680) (lf 188425)) (node (lf 12953526453) (lf 7896161305839299887120) (lf 12953526453) (lf 12953526453)) (node (lf 65426780905495) (lf 9298167936022699835476) (lf 65426780905495) (lf 65426780905495)) (node (lf 16443547861) (lf 9003074032256896827400) (lf 16443547861) (lf 16443547861)))) (node (node (node (lf 4630618117) (lf 70927023611969) (lf 9002749776382260445198) (lf 4630618117)) (node (lf 100617059377319) (lf 109962437656611) (lf 100617059377319) (lf 100617059377319)) (node (lf 1728707) (lf 864785697729937452) (lf 1728707) (lf 1728707)) (node (lf 1827031) (lf 137998776008726) (lf 1827031) (lf 1827031))) (node (node (lf 24740957921293) (lf 3211569) (lf 9076734914359372414996) (lf 24740957921293)) (node (lf 8707709974640019669132) (lf 1008913531800387648) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 13758980235) (lf 7896071249239915102252) (lf 13758980235) (lf 13758980235)) (node (lf 7449927751) (lf 1130531063107223622) (lf 7449927751) (lf 7449927751))) (node (node (lf 79724123619464) (lf 3391835) (lf 7674737337554715590692) (lf 79724123619464)) (node (lf 134702322458773) (lf 1008898685172187152) (lf 134702322458773) (lf 134702322458773)) (node (lf 14027432137) (lf 9298059833138968330294) (lf 14027432137) (lf 14027432137)) (node (lf 1957999) (lf 7674521149379438624776) (lf 1957999) (lf 1957999))) (node (node (lf 103914386137229) (lf 878287698908119056) (lf 882806690624864312) (lf 103914386137229)) (node (lf 1564851) (lf 1008898685977493532) (lf 1564851) (lf 1564851)) (node (lf 9076798001593970114710) (lf 1130485978969063432) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 13798732086116386390070) (lf 7305577262904345001996) (lf 13798732086116386390070) (lf 13798732086116386390070)))) (node (node (node (lf 1006706695) (lf 3178761) (lf 675621311187435540) (lf 1006706695)) (node (lf 128105521160359) (lf 878307491996762156) (lf 128105521160359) (lf 128105521160359)) (node (lf 4899528711) (lf 900818892795478068) (lf 4899528711) (lf 4899528711)) (node (lf 843843) (lf 1130517866685792292) (lf 843843) (lf 843843))) (node (node (lf 112709673787525) (lf 3359035) (lf 7674674279463350894614) (lf 112709673787525)) (node (lf 131403384971431) (lf 954875276826345539) (lf 131403384971431) (lf 131403384971431)) (node (lf 100344827939109294114897932) (lf 7379517380278345973806) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1908841) (lf 1130538761970434152) (lf 1908841) (lf 1908841))) (node (node (lf 1220629) (lf 3178857) (lf 9076843009546522525732) (lf 1220629)) (node (lf 93696104703966975552176150) (lf 7084360451406527102992) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 14295916691) (lf 7896125303430559924288) (lf 14295916691) (lf 14295916691)) (node (lf 15973843176) (lf 1098953083654111240) (lf 15973843176) (lf 15973843176))) (node (node (lf 237585) (lf 954842291477438480) (lf 8560181070686570725444) (lf 237585)) (node (lf 8389107741) (lf 7084333436405832597532) (lf 8389107741) (lf 8389107741)) (node (lf 680011) (lf 1130484879725854732) (lf 680011) (lf 680011)) (node (lf 16577896633) (lf 747674507178983436) (lf 16577896633) (lf 16577896633)))) (node (node (node (lf 13355835527) (lf 3522841) (lf 828743699055116308) (lf 13355835527)) (node (lf 7181033515) (lf 864790088998453300) (lf 7181033515) (lf 7181033515)) (node (lf 44535120453641) (lf 1008911880922333248) (lf 44535120453641) (lf 44535120453641)) (node (lf 1925283) (lf 108856349163547) (lf 1925283) (lf 1925283))) (node (node (lf 9731956875) (lf 3342661) (lf 8560226081394077073430) (lf 9731956875)) (node (lf 1369129474381430800) (lf 1144031961552699459) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 8707800064226900869260) (lf 9371954891426951331886) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1908937) (lf 6051162634893771505672) (lf 1908937) (lf 1908937))) (node (node (lf 954862087519248530) (lf 3178869) (lf 882806686598234160) (lf 954862087519248530)) (node (lf 9076626847213796245654) (lf 7822284257551779889168) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 12544308438262509764628) (lf 9371900862525073948744) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 68727329415221) (lf 882780302345797640) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 1351843) (lf 878300893853155356) (lf 1098986069808808004) (lf 1351843)) (node (lf 4228309039) (lf 7822239228152575868956) (lf 4228309039) (lf 4228309039)) (node (lf 6510321749) (lf 738668406630473742) (lf 6510321749) (lf 6510321749)) (node (lf 2056435) (lf 8560117989505461846028) (lf 2056435) (lf 2056435)))))))
set_option maxRecDepth 524288 in
private def p41855 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x8ec11c87b50586199c383870922a21b243a984170c8220d29ded0792272163421c86a12777129422b53b9859208e29dbc29b1fad4ed63808252a767105c9d8c64103b14ebe2cf87690f8125a64b488a4a75b163c19d8180a757252445153a98d121b9a9d3c6d10fb216ce33d87528b5f16cc2d785faa74b1b9c97e895ea7470b2c11c53a1a6320bfa9cfc08525554e76355858b2609493e21c924ea7370d5c9c6496991d625a437153998d86167c2325397929221929cac07501410e0636b807908e10dfe1bf83bf07014e4e023813726a54bd60fb92f4a71b07e49c6539183f20d4411d93110dd121de0fc82c9047203f444f898910ed4e3e2db8470a71b1aec036823a88d710ec235538b84d212bc051538980fe11ba1a5c21902f20d1e1a583b9068d4a3e042928ea70f16d42355385a70a210441f8ca4a70b328441e8ca2a70717b42f3841110694e063e692dea6ff1adc34587690dc2257c4c989870f7d4df60ff805104494dee0a9817aa6f3009406c9254a6ef0a8c9bac99f115b25ec45653738392054c92a48b191e622c29b8c6b90dcd4dbe13c82d6a6db1abc116536b86ee0dbc13653698b0a17ea9b3c3b726cb18ec0ed5363881e104c12a5361881a0de29afc90d13362462922c2d70fea49129aec8eb12d1083e0fb803d053a083a9adc1d926b3054c0c0535787420d0a9aac0ad02194d4e05680f0a6a30f8c204933ca4cb49942fd533f82de4cfa9a7c201269b1b6412a534b821a0a0c05682bea69310242125347874602929a2c9b111d30ed447988e8a6870d744d588d5932223529a0c4390d56116430f859303954cfe30f81caa67b0e8c212442d83da10b299dc0ad01dd15762ae8778a67326544c0533784060a0c017533586a208ea999c40708494c7601b931ca66310cc0388464a65f22544c1c97913054cb618483caa657015c0be532984021b543425327a496217a992c15b0b5e159a991c14501454c8612e86d500ee094298fc58126094c760fb847f00c6083c448c08b11224c6e4ca8860a633258c98bc98911814c56372931384724c46925895ea61f264c45e530d891211f46e6530b85020b9a984c577260f2674494c99112514c1621c84a7009a115a981c6850ffe1dd42fd530187f6108a404c60310114bfe2188448a5fb264c48052fb83ee083a97cc07501393fc60918131025e3fc2830c1a5033e06ac83048098fe620223b8c7ff0ee14bde218868d090611223b8c7710bf54bd618d868f008208423d4c7a9102d4bce0a9817c81ef190420b883681e703cc00a80f690331bfc29f87668f4b102c3fe87c310691e563d287950d0917561ee871f1019137e31c842e89b313642ea84de8edf1fec30e879b103510be3fe840b106d10b60ef81eb181d060e310881882ff1fec40b88190ede1a94342400f82fe005c0c14005801e001426680cc814b10bc1db842c8147029400980a2a5e301d405152ef80ae114a426c011109a212a976c71309814bae05884e501e111ce0418472a5d31ff43e188350bde1de2973c9a5129521f64c8887c88e710ec2de86d708e54b963508450a5c708041b5825f04a54b86347820ea57710ec95d52df882220ca96ec6b50dd14ade0068001256d4b6e18883caa5b3186c28052d786120dea96ac05703014b4e4c9895ea5a3054c0cb52cf92f22372960c43b25814b3621c81ff00b200ba27ac6a709ea1142965d2c90dcd261614082b692ef264c4bb485190a22612964d2c312c14b1e357805908a94b164a488fca587265444852c18b6e124c23652bf892a4af636692b2a57716dc2498470a57305541e5489982a6015419f818090ab215444c52b78d1a1b9c93f844aa56b10ec23652b3887611ba955c43b25550cc619886ad0ee61eb2958c215005d4abe1dd82eca55b1cfc1765249a492247241cc7fd04aa1b5436c8838a5571b6c23752a98db2094a953c20104a94a9630c9234a54712fc05b52a182ea05bc017529f85020bb294ec43b08e54a6e21d86db08e54a6610086db04a94a5e1f2842aa52b156c2ca4871931221c24b9c3e70855245e4d3891690f325e443c48cf931225ca42ec85d119d26de4c489b6a5271fec40c5291932a23da947c6db04a524c64d3893090b3216448e48a9933622a2946c999129924e64aa893890af215c49a528b9272255446b52898c464a1e1f281cca50b23f44a48896a46f188c91b48859192264444252398cce48e447a527d8c4a49f2419c7fd10654a0e00680010d1a1124940c6e724ff23dc4ca8960a4fb0fcc0e6527b919226444ce527985020ba293bc9a5132d49d61f18424a4e704240a9810b005d49c61c183c505e149be07481cca4db080c10283caa4d70a0415e52518fe64942441c99b110549a610983e9056d499e08581daa4cb056c0ec48c79336231a931c43d087e17ea930c5530af5497e2a985a4a4bb0c2492dc28107d20f2a92cc99911dd495e0f081eb163d49560e681c907d60602929c2d7075e0d72928c6111015493e3558456a49b223c925c9931135255e4d8842311e3217447848bb90ba22ea424c84912ae199a922d245105549264bd89aca48f0b5c922c9ad116f25ec45b48b3934e22ca921c153005d26664cd8998934b269c4d25241873a48fe1f08424a47b0fa415c523b8cce257c91cc99312ad48de075923587de073242dc85b1111) (q (ReplayFast.packedGroup 6 0x509e100936303a94fa683c8fd7036e04a49f453798c464de29e8c20127a150963b487c1131625e44b286e2a70f1b5c9c349279336249a9c8c6bb27215086041929aa8371dc42fd815b0acd4da6042929a8b2316449b453e38862112a9a6c7e522a94a3e0fc823a9e9707e435d93e2930f04440454981810208041bb934c8cab195488f486584024a3a32acf4b03e6260432a843b28361f943f5942122aa454c35b868b0ed21b8c4af89931136261ca12942710ca11c42cb85b70f8243441a6835727e6444a432c475091e219489c54278db61b4c8899151274707e49d1542583e6021403f9113283e40e2a10c0632842080488954238bca24d649a899112815086031806122264344947c36b251d507e35d93b8a83b02c42fd54178d1a504635a86e48cab3d2c89f941b2822019421987e522aa07cc24087eb22a64f544af899312024e6486886b908ca165c44d81530caa219489c805703020e54a0b8197222601ec9dc9038a8373d2c0d5912e8cab01940f984810b1a195489c886526e15066092808aa7ab1a2c9b853d18db24f424c0cf4b03e61b7c13782750fca1fac1cd915522a61adc34586e312be264c4809417227e10ec04286db1302021436d81f322aa1adc34586e3283216dc9ea5419887625844ca88f703e61a2c238848f227210c401c844b0aea41e4432806125a24342a0bc1f30d6e10cc240806508ca4e642cb90d10102065c0a99411834a41e2432c03912ce2524432940f825e022aa06d27f26e14d76433935d0dc945369ae886683e707cc3f6914ca80b219417e894911855006452866711d625729e6c47525654e3e041938e8b07160c2fd49718876020c2de847088df1b3414cc43b08dd07ce0f9914d0d9a0a6423a843b12e211be03c846e92e344bc0f98f4b12e2020ca02498188ea11ba4b8c1f3053211d495e914c83e745349e681f312e23d2c03b911300ea43441a7913f0d8e01748a687e10fce45548a9859f0ed21f044c5897911424fda4b8d13f0532453423d91390fda2634a06912e911b26544b841f3a29a1fb4897913f281e3d2c88f914d0fce454c8ab87e122aa0a6423a81f322261b3ca0841f3883a1da4361807106a24cd444e88a51136265447589931302263c44688db0f7e1f041c7859f062e0c7c868907902a601249f8940126f6060408781b50ad21e2441d81f2a82345343f091550fce454c3b4829908ea08041308253280e0d3483c831f2822504c89c9415809a0282a09c6970aea1e32a08d14d0fce454c14c87e122aa1da4361897f1326261c22e87c0a81f44bc14c914d08f644e44c6940d835241e243ac99310e9502e14d869309a64f72a04c1d30bf54c3e98782fca7cb07e49f25407809202824c6c6a1131924160388904a77718e4328498d8b1a4eea46fc9a711be0ed214cd14d053226343f6808300f23d2c897940583464342a01c40b08555006343869727ff19549829138931b453414c87ed13194ee60fc93b8931b263403a912f276b0684868498da27e3d2c4c6808100f6444c9da9038931b44bc219805d21a21f843f3915522a61b0c2cf835327321da44c653fd8caa4f0a9dac11727694fee20481d4a7f315d463153f7869e4eda9f8c04901390a6614c8f4b229a4fc49fac43b0d9a127423753f384024a3a9edc7c127b622929f8c2991e9645343f686ff227e44bc21987e10fce45548a9876927e21c0405053f180620134024913920f21a5c18f8575089621443c653ef8872115a9f6c1a720f124169db9335069a24148aa53eb8c3e07229f4cb1f16f64f9e1f281c690f731b443d8c76a7cb08e417f930fa61e226a43dc40506f20ee42124659932621ea14cc65905314f8e1a7823aa77b10e402993bc931b240c4c687c08cab16342c7865522714cd60fc9334a7c30b2c62c53dd8e121c9291cc70924714e3e366843b09324e3a9e2c2c302194eae219835727324edc9d58902a77b13e422a44f789ee13a42fd49058b72065a32cc12f223d0a668a689050cb2194c3f091550532444c9e6806306a208ec44d899310be4ef404542998d9e0a649e2913e8cab1a5c8a9429980ca1b3c10087e122aa4f748a786550ca64ef404591570532219a9efc7c30d094f7634887e722a54f6e475898ea7b326544ac8666931b25244c648fd8402094a428c85111f94f5e4c98986a7ab067c8684905a29a4f1c48253d383f2018c99ac6c526694f461b68252a79f10c401c844a920b453489f890522264ed603293bd0fc21fb40459155225e21941a8894911464eda482c905276a45329e6c7ed225d4ed63678201227e01949de87e10fce022c8ab915522a6219c3618769053323ac4c782990f7e0d349da4299903e1d548a8428f85320a3c1da53bb88724eea482d14d278e24129e5c28907954c6e98d88f6a79307e4362835704754f1e36693c5887612642374905a29e4534482913ea77f147481c53bb80ae4eea9dbc1f90d8e08ea971c6cf25c5241603293bd011621944a488c310ce23ac4828861132a260421993bf22261b3c3f0915527324344971912f0fce455c8a98769100a1e243c58569062e0c7c83c8153223e060420e804f276e0c029e1c5690b1a112c89c53c1883a0bfa9dfc065277a022c3f093bea77b00c401c803527794efe8aa86c703f210cc72f886110ce21944ca88eb1292256448288a308ca) (ReplayFast.packedGroup 6 0xed2434c8e1076902ae43580aa908f21a40554011908e0042427c84f0021214e4298010a25f1b4c235511f80e24eda1c0c43b0701444e21d9388a1a308049b1507983fe4db281cc201264115763ff855c841f1a541074fd7887e4c9272fc43d25d9060e3fd81829cbb10e49774e5b880e49d24b8c083258113d621c84f4923b10e4972490181064aea3bcc7ff0ef10a2e101828a90631ff441848358ffa20d241bc7fd106d09461008250849f080412744c1887a1302116c1ff045908ae0ff822a844f07fc113422983fe08a2126c2010499114e21c845288b310e422c471790021c5a40bc7fb102d20563fd881490271fec4094471887611c218ac2050629159e21f8566844b07fc112481b8ff6206a47bc3df24a1115621c845488a310e422848dd81024aa2460c6d712e1195604092e281ef1ff407b446d810a4a6222fc439258d09560358071205d094e278845483e70f141e0837a812b11b489f825300d640e432a845f03e6025412a807122260804480807511820dac89781a720f2054c07f8107005e19dc12848c18402041c126445f83e609542e48e5a83e70954236913f04a601ac81c8655120201d40f992f1014204dc02680491fae44e483c81b708f22edc9f581c7190e0fac0b38c5e84ab117c2e4865508da44fc1298071222608040359039120201d4460809311ba23dc0a980ff020e00bc33b825491ef1954236913f04a601c4889825d1239237622f81951201230632a846d227e094c038911304ba44bc88f890100ea07cc04e804d0092011c89c847908364fa222fc65508da44fc129807122260974897890100ea117c0cb815327d9117e236913f04a61954460809300e2444c88f825d225e240420d8001086607cc1a6944308be4dc40d3896112ca41e44ca897902a623dc46e93c32891117e236913f08be094a460c46d227e094c03891130caa447c12e912f120201ac81c841b03e61ae403a8e5d013a11d4a2184a726e244e44b18965256e4a0c4c489790ad2130c46088dd1cbe065c012810d05860bfc17d8129051a4e4c7eb4e5f88da44fc12980712226195488f825d225e106c480806b207201d41a6823f071e043418b81a7004a060483c4e5d802a005c086823f032d396e236913f04a601c48898655120201d404d80170092065c83c836b28892476a22907888db247421d8655120201d42db846c92b303fc017491d89361952160c61f030108ee35d81f9262208ea15dc2bb07760b02480c9590caa240403b90d100de247489f49598caa240403b8253123b1b6c24d92b2920343444809112920b1aec372456d8bca0ed42b6894492031954036825303e61aec25d915506ae510c44dc9692719212e03c85878da64aca273c079255512ee24d8457887616d41c0428f8d725104969937084a7447c48287e522aa455c32a81f3227e0a3c23c9139009a10e423a944304a607e435c8e5f0dc6257c4b189931312226c460939b0472434416480752072027409b810f1fae1084180829b229e1a9c98f845708aa161c273940886ab1a9c9de428fa23e195492e90d100ea256483c89052886094c0fc81f3227e1ae42198e5d1cb64c4c9b8896112be258c4ca89931312212c44d89012882230411d823908ca00940a583ff05860b243189039021a043c09b8fd70076004425d8525123a25ec47287e522ae45542108355051e0c024acc959223d49764828253269a44fa8a9c40d24b92566a21825303f207cc89f86b9086619549b8895f1326226c48093b7047211941a682c90b2e061c81c90d100e64b42482d13f03e644bc482847508f244e49f68655009a10e4897858d08ae114c33886a728764ed2482c253225e44fc48293ec84a707cc89f86552226080403b825308ea11e489c804d0142097489793ed0caa013404e84390b1a115c22986a728724ed2444c889076a15b64aa88e684a7444c2b6907912b2094c481894912ce07cc89f86b927fe1b828a8c25d00ee080499086d505be0b8ca1a4959a25e447c83c93ff0caa01dc0f9913f0d7210cc9b8895f13262404232859712b2512c8aa495983e644fc35c843327fe4dc44af8993120211942cb896512f223744b0899511ee256432a804900ee397c9cc90d102a6065c207834d06e2455c20e838f062e4dec0c0858d0b1e4ff489c9153000e00fc3b4937f0cce3f5c40e881f0e0e06fc8a883cb0daa0b7c3a9544ba76a50f60a9943ca8930e3ca23c317030115b688981f3227e1ae4a228253120625244b381f328861b82129c65527a2455412e8077040207cc89f86b9086611949cc859721a20dac129824d0daa15b48a85445834e44baa21c65503e61a2c3469153273a44e29e8c07704ba4f42452c8eb114951060fc84331136240411d8465069a165c0cb543f8826076aa1ec377032d50ee0248075013a50e60a992f3005e038c3119437897e1402a1ac25328670d941e54905a7fe19540f986b90dce257c4c9889b1e96434403a815312094ffe32a81f30d0e1a349ff531383f24b741659312a62b07e41659314a86301342539394a69b4eac9a6542f832e009408653bf8d161b822b6c655032e005c04d8107277d112e05a810c8893010c219896112be26544c988f71202112422584650ae615b4a16c631096a24d62f289350b4950ae99a9311a6221b9aa14c01502194aa610083772551))) (q (ReplayFast.packedGroup 6 0x47e81d850f228240ec048811ea277105c88bc64103b5434e289929d0da6445a43dc9670ca51ba692586e8823f144c94e86d322b504561a68196800b001408a8077023e40b489d825d263d047e08a80772646045403b899b012a047c0508031009a011c024850f0146043c8a091371faa06e426680a911f221c486980cc823f02540028115023e01dc4cd825d25ca21ea8abc17102b921ee0d0912c837300fc93a411f80ee266c8ab4115822a001408f81b9264a1fb443d532584d240b498fc1a1206506e60dc92e58a1e025294cc69727c506e604a8005022a047c94c85090372433a94cc50f04d2142489681a1219d047e08a8005023e40b40dc811f205e4a6413652bba4fe111a94cc005022a144481b902d226325743f29040a07f1b84820895f25fa256a44dc58d27dd0e063f2912883734c7c0dc411f8a22045404a811f0a1e450488892e5223a1aec7ea80a910ed06e6644818718d9045604a81b9070240bc03b899b022a4aec026826101410e0600281b9205a02541c087ed03720254002902d0702142408a898d205606748194381a57640ec94c83810d764e74820903f06ae1a2c44d41b9837244c403b932384c244ee0508047264544c60dc80771336001404a913b009a028412e8095133644c49928094a4e30edc1c141b983721fb493852a9809a1a8422a52718a2202549548511000a068493851158a1e44420dcc511012a44540029325037244c28a3c5f10ca106e68ae809522764e748a380050372143c8a0868b0dc6257c925939b0fca4522992c1a10371457635d86c722814456888847d2229451e8ae847d228d21ee8199031083640b4817834f10f54c861f281caa63f103c0ea531586160572989c30f02b94b8e31181c8a4e302548abc50f219d1bae49188f88dd3257c329c6eb0ca61ba28a5c63b03ad434e7ea81b720ed410e4af86e09caf144c28791449cab164c927451180f24ad2284c079132506ee32081dc8373434c23e90ce829f1034938400580ea00148218049009a005c0cb840f03b617bc2f3863b0ba21f9c2ca4115a06e11dc81a4005a086011c0268031002e01d404a811522964b8c0cb80a3081e001446e91570a1e45047ea9137229249d435b929112c21ba2002c10f0092011c0268031012a00147d39035205613340ed85e70be206dc0e484fd1829001628785090a22450472a8e571faa44dc83b9111015210c493a81f900d223d447c801110ea21c40a8814f000a03f40dd81b9059e0b442b6514b80ea452a08ad043008e01340188075012a452c971811522af40ec81b8fa7206a1ae48ab9274822b4b8c04a8075208601340238017032e452c04980490a1e00c48a08fd5226e41dc08a80a9099a49d447c8871019a05840b18b6117160e4c3d1834aa5c701d495a5157a4fe4b1a8a5d2b5227744ec8a08483226d410e03a809522ae4ad482180a104d24b8a821c075014201d404a9157256a452c04e8145208609749715043a56a025413692e50a1e0954818903b205e1ae49769042a5e302c42748e5ea5df4b1c346804312c24a449f150438fca1fac1d186e9208240fc82189630d1610844db823b1aaa1ee442152ed8c92410a972d141206e444488e86bb25c2492c4af86e5258e1a2489b835522854b8e81992a98a1e44b28a5c075256a455c04a809d226209740878095256a4aa495d850f2282444435d806905924f94210914aa5c301a4a0f52d38d7608e2963c68d0dc94b063698470a26344c423e912ca57740ec23e9036a553447423e9120a53340ec2419034a4eb133497b513b88fa11dc89d526f8d161baa92ec6a708a91bf637e87e10fce1de43425251829621328abd39500ea0254928826124ba455c1c285d10a1e069c937902aa4bb4ad492e92b5070a17440d3907724df25bc2c787eea4cf03440175157a2ae069c287902aa4bb455c0d39076a4a30e14380826ca2af054c0cb9155881e4d928a7c619039140f6287850d207944fe36a8250a2731a349b849a78d121b8a4cdc6db08e1265608f81352061264e36684709323498ca0d487780d221da4c5c6bb2629262635d931292fb1aec374497b8d7650aa4bcc4a5282920e6100883884a710e4129496f810250f24b6c05f283d25ae03193b892bb01c49d5495b88664e624aac07127ed254e0fb92e08bab1fcc2ea47a98ff61ea24a4c62324dd203e3f9880e841b07dc106420b83ee082a108c1f7042106f60d781bc888f10c4223423d83f208f211ac1f9046911962198464847307e411c423783f208da479c41324cd20b63fa882c90531fd441448278fea209a405c7f3101520363f9880c90571fd441548d991e62362445c8f3111521fe479887e91cb255447240ab92aa02aa496c95512a5247e4aa892c9227255448f48eb92aa244a429c8eb10a5219e4758866909f252442749039292240a439c94910e525164bd8944908f25ec423491192f62442484c97b1211241e4c889069193264446449439336250a471c99b11c521a64cd8868921b266c48648e7934e239a468c9a711a1251e4bc898a92472624491486f932a21ba008c99300211db64be876c8e1725bc385494592da1c2a4a1c96b0e15199e4ae86669283256c33345e5928e179249fc9410bc924f64a185e491cf24f42f248e5928a1792471c93f0bc90ed647383b491c3238c1da486b91ca) (q (ReplayFast.packedGroup 6 0x11dc3808c849e9701b41a7928e89db46bc25b917b0d7613b490a807909364aac371895f24963d2c036910d271316dc28852ab8d1a1a2c83bd1fb273a48c27a5c6bb04720b2c83b44ed896e45ec35d807109da47ec9ce84a724621a2c955847d244a4e244b48f4aa71346bc0879398a55713b48fd939d24621a2c25b917b00e208ec1a7910d00ea0a3c0a9903b834e431a276c4b722f601c435d8ee71dd21a3423c937104760d3c886844900ea0a3c0a990c6896f4e2491484b708ea126c25684a7242a48948fd892309cf409435c80770a1a143c9179059205a162412c9160896f4e2491492ab1dce3ba481d825922c207dc34784ed063a0c6c91890c7273a01242c791fb030201140a58153221a139c21886b908f201bc9b8896112be4a4442692fd25fe4f8c25b84650c0e4f162a986310af6456e494893e89db4e24914903b04b24584347807722b613b4863515ba07609648b0938924521a3c03b92f5258625849e286e30d72456a9e2c6b30dc540ee9c49229255601dca0390c7278a40ec05053c5863e0c6c918916100964f0e356822aa077013402591fb207645829c4c077235e3bac257826127121b3ca03897922c21f9c47e90c723f61a6c0229231069a0c841088895277b48cc96793b7883a0e3a955d3bd25561f9c91452aba77a4e748fd831700ee0e1481d9161009609649db503b8d1a01dc44b903b25554ef618b8077070a48c49e19161068e1a649de8261245240ec276c4ed25574aac90a44ed80ee45849de8261245240ec9f880491dd6225c8fd858d260a114c33493c508fa489409d854509c213b42e885af284d4f169b889612586084401e938d2049225e0228479112e084281dc4750936129c90a91fb26e2011481d8960a77b0124a03809b093612bc90a93bd24514f0e03b83851dd6012c12c938924524ede9db9215013602849dec475095a129c91291fb1246409409b903ea76f0964025807709361b6c9f9939504a20c24206837ca76b0bf498cd3190ca54eae33492b2a7430fa493553998276416420d92eca71b04dc09e903d20b14e26133804b00ee45029b6c6a30451225e961896126e121ce28990768caf02a414a803d00ce07dc0a681b7019621b44398011112e195c97d5363814a31da9a6c56903014bb603482c90d764f92972c2af0449139e2739214a53713c49125251a44a47ec3508252a2b74acc90a514580960aea8a0c6cf0d4623f4128822b22a608a2898c6af045544b61e082bca2231abc11450d380ea026a867d03d24293d2e8178f4b00ea443283bc587245d410628e921488df11bc90a503f8a1e416281ec50f244940ee9618210a07301e49fa50378a1e485281ad2c320672584371502f809a0272816c0450d1e1b944b0929125864bfc97d84c3051a4e4a815c68f0dcd396602293e3042215a4a23450591a60d7227fc4ff0bd6141208ad24b1cae447c0128114814f1b1c03881f90866492c97e8e57223e119405381890021395e3638071132b492c9e2823892b31cdc3b049238d1a50340dc48dd85ca21d636a92a68dd3054c4ac458985ca44fa2c1c40f06f90dd64b092910a624bda08fc5890b05000e001899501290016346915a8007001408f80030dd240dc1ba902d00de11d425784a7207640d435c868d10ea40cc9e8903e90eb000c1ba81a120590dd600186e9206e047c03b800508ea0dd446e90410d8612bc253903b206a1a3443a86d504a223f481882c306d640cc20d93a10dc121d600180950dd240f481b437580061ba481b811f00ee001423a826104ba025c81d90332062106c329896312ca4c5c96782ff05860dd436a92a7069a0e3c0d383172056054c423c5cd03010dd681e809486e30f2c156c2ad0e22248a15ac15325a9095636c825082430a243424003a5ca000a07ec59308b1000e0029131108e09543748e59012a1a34090811f00ee11d41b8825d27a2452435b86e112c2257c948887503723f5402383750daa40e48a888fd05860dac867806701fa029c00192f70986132c0cc914320ee0ad40df80f486eb395c04a43719cb2048403b8475225a194c20d896112c625949489317259e06e417f83011faa0b0c166828d008e451436a92a7069a0e3c0d081a7062e433c83b937b06ea0dc40df83cb1c031c54491c0af0515211e24d84af2281095608f807704a91ba608f80772535095694d911c823f02544ca86e9205e0254002811f093640dc12a849b206e11d481884af2076129c81a86c7258e257c97e850b0a0e492c11c82c5251e11944b092910372258c49192ed0a7a13244234dff881210aa423c4af2076129c81a868d086607e46ff8e0108ea173c2e68b3f1932023c0c384450aa640b449e828f108e4942374d2e5012a1ba4888807921a51ba600284af000a11d424d911d0dd24502992c4cb25ed44c624d9130a64710441e5531f8c2e204a93ac3bb0399456e94081b886cf0d9c0cb513780da3d2a88ac9610dc115ce369929c823f00143828005012a047c1368005012a44542b95131894e44da88ac475093644548179131206d15ce0028095012211d424d91151c0237fc816902f206240dc0fc86bb08660954329896112be4a4492592fd223e08e4232834d058a141c28592d1032e40ac0a584a7206a06e402192ef109a15cc2a988471279445688a86e90a1e4472374c6e925c1) (ReplayFast.packedGroup 6 0x8b2224c0a71f420194917820b24521ad47738ee90a2a014c02791fb218e1a34372819b08911afe969917a8a2b029c7d0938b244a1afc0538fa10a2a14660d290c68a2b48bc10592290d6a029c7d0806524a2119428c85152716489405c8ee71dd24eb4a1d91fb0d1a4a04a13543b893e3952a13c68d284d4eb691780a71f42019410592290d6a494428c851508ca4e2c105922924621a2c91280b91dce3ba49d689612522509c8fd84f1093e50d62c68e5ca75b082c91492310d1650449175251814e3e84917820b24521ad448189670356067c0d291db221a431c0a993ad277e48c235fc037007245848fd86558d5e127c129420b814e3e848d7812f014e3e849289215041611ec8fd898d0943431c24ac0a7034a3e82105d22f24a2485435f80a71f4201948d7865523f61a84105917b0596143411c9225114612849cb8253011600cc812420b8caa47ec9179251242a029c7d08065092a3bac03e825f04161434912425f80b221ca105c6a10942094c81291af014e3e848b080370116218496182bb052a4e641058c410d32097c91891db0636431ca15c0571ca9094e02982528cab48bc92892150d7e029c7d08065092a46bc7738ee90072022c28a85190a1a218442f92912586492c97e86c108ca45ec32a91610d364e64a13d3e325fe4ff630385532747136c488893c8cab01f40538fa11dd621cc02a90c70caa4b960cd910c8cab01f4775887300aa431c0538fa10caa4afe0d491daa4a348bc24a92ab244a01fc972514182a64432820d16110e7096c8a0486d8b2e4a72360c6c1274512568d7922f014e3e8482c849524964ff48bd85130a3a489490a8085257d125624a91db2836029c7d091af0232017c917885f10da022c43990250152509c86392512081509e439902508ea029c7d0942723f611eca0f9214a84f506c3508057282a11548b084c3052a033a439c873242a029c7d0941fa71e41daa0dc0a71f4200c401b803522c2431ca0ac2650d46503619b822aa81300e401a91fb131a431a24ac495245d4ff6360896aa7d30c749f444958a2614749fe849524494ffe0538fa10116068c0d4910d218e4e3c4c6921508f647ea9fec0a71f4248bc9fe81a322194ff628e921527ef020c95e53f58d364bfa955c6cd25554fa634c8210a7a312f438b53c786120df224ac495242921ce0538fa110e611ec02991faa77b029c0d58fa0a76f029c7d08475090a11fc8fd921500a61a849f780850b8a264a9c6d32704714e2e286922ea5cb14349e39214a55712548895251814e3e840cd938f221941de0cf910ca0771b6c1284873814e3e8423a847f08f6494225bc0a7033e3e82237c33525c9029e053804708de485403c849b013a04f409b922510e64162237c0a7008e11bc8ed84b70d721b1c914917b095e09a432bc077014112de053846f23b612dc914938d271512de053804708de476c8d792ab096e007403b807322f64164970889d24964b0c4af8923244a12b409e80a304c6458432b847923f613c422980f10b1a0a34863804112a5195e8d792ab096e01dc8bd807320b24c4497044b7814e011c25b938d013912de95580a7095a129c91291fb124612dc4af917b249601c4287823920b20b0c09b9354814f11bc8ed91af204a40ec886865704c609a412e9161245245ec14a803d0d7601b44a9888f24964ee482c807320ee11d424d8099014e485283bc65708de476c12e917b235e40ec886806d04d248a435d826322c2409401e829512a6223c92593b920b201cc11c82cb245e0b0c96189612556161c90a8923244a04ec81fd4290139248e23e86e48caf40948d78923244a12b4051810f02764164054865700f201dc90a917b0d8e21da32bc923244a12b4051813b20b2043c81d910d204a46bca0380a1218e012c32b91609247409481f9077014211d424d84a7095e485449191faa0ef40948d7804d009647ec8b082bb052a41da81fc07900e640fc90a503ba04a40eca1891fb276e11d424d84ad095e48549128923924648a29dbd025207650c48fd803f00ea46bca0380a3272a431c087804b22c20aec14a869b2732224c4389077244a04ec82c80a9036e032a83bc52b099a13fc621503b88de476c8d7826304d209748b0922922f61a3c14a86bb2732223c44992c324964c5c4b092e120b240ec912812d0dca0bf423a847d0596485491785b7225d40ee256813b27a213b64b8921489cf4a0497f44b789060014273446f896e45ec2769229095e40ec363846ea07741dc81d5399807a0a5497d50778d0e4e648b086990d3641da9ccc4ed245246bc25b917b0096099c9f6822b221a0c5c1a78f4b277a228281dc4ed245246bc25b917b207644341a78f4b113a228496192cf2732458402582670d4608ac18b93b724654e66276922927d247ec9ce898d2462431c18f9398a7d313b4914804504220c743f39230a07713b491491af096e45ec9c7921500e240ec82c93b9113a4b0c9f491fb27da45849fa8045218e08440248153062e0c740c0858f24614fd6021831b04214fb6257804b04ce4e529f4c4ed24524e744c694312462431c133831f22c24e660208210a07713b4914938f242a12bc25b917b27a24e644c6903aa7a301c403a91af013a0054018804b008e4584812829525f626564ca888ea73347ec25781370276409427f9225099a)))) (q (q (ReplayFast.packedGroup 6 0x458401b818b019a05348bd8063166e022c09c8861235e4094961939885a303340c580a71f4211d44b5921509020b44914496b80fe161a168c18b014e3e8423f93fe859f062c0538fa1059e0b4423a8587242a120423f93ff24510b46167818b05a248543698587096f172494e42d185a212dc4b542d1814e3e8416892bf218d16262ba929885a312dc9148055282a0b4225bc0a71f4212dc28cc1ab23b512de0538fa1096e0cdc28c44b7896e443425082cf014e3e840c580cd029a45ec031805502a608ac343828e859f029c7d080cd00f641da0a6c07d0b11033616780a71f42416402f80cd23f600e4a10808b272e259c0a6896d258e48a24b6c7ed05a10536168814d22f61aec4b5c7ed24510b469de91da859f03348fd80a71f4211ec90a8487283e48a2066d405029a45ec0538fa120b2017c7738ee9019a40944c6858d245225ac8b08037059e4edc045847509124a6c72e42cf8d1e00dc35d805f10c2217c961924b12a608444b692d3251e0c141ea82cf05a2229e46f88a7054525aea0280570b1a033481290590d5e21cc12f84f1219d0336a209229280a015ca218e5524621a2c0a6917b0d76029c7d09059022202a42c693ef08a61abc2619161019a22744b540cd814e3e84019886f2586033410881b5062e003aa21c475029a45ec0538fa120b2510491486bb0a2a217c925896b92d646baa20c98d280950ee2448652a80b431c0538fa1257e431c3f69229280a46baa10d3b720b119663578658a83716dc94e5405829a45ec0538fa1006a416402f818b02324b8445193970116066c2448481221a489490a86d312014ffe3ac9224a76f029c08b8fa0a45f4e5c045514180aa505272cc69b1cb1410631f81da8ee71dcc18a503d81020dac47e489b80aa1ab419f822a909b24cc2d0436580a6114a12fc48f113505360538fa120b246bc08c805f029a097c4268365242a4b948b0825723b6029c7d0805f25ca458402c86af208240f49f75041814e3e842c6846ea07b127c81e4365909a123c1b2503780664e2a461c68f273121ce357805908b121360538fa123f6121c01c938a8cc302c472f4365810a062c36a92b285bf124c959425f8e0248a20a6c0a71f4241648d7811903161b540a692290eb24894919866123b62134128875104be458416f90250576050c14a8b2c85bf062c33091db0daa213412882c32836029c7d0811900be4edc0458863262e108417f425f9dd6062c36a88fd06ca094417182df079648940538fa120b246bc08c86a310e6097c19a805123f613fc113902502860f8c1f884cd173a2e6c41e8b7c8cc3029c7d0811900be1074330884d810a40da330c0a71f42062c36a8eeb04a20b0c17f88c3272e4ffc0188037208105369de814c88df06a4863414d814e3e8408c818b0daa017c77591db029a093c9f988fd05c60b7c90a801f00264b948b0922f07960cb418a866d045505368ed80a71f4204640c586d500be3bac1b5836906ca44348a082c305be09241e5846f006250148b0805100b2015481291fb218e02a421884870d1a05340458861272e21344b386610dc9501601880a71f424b9490a92b308ea4e2a237d1db014e3e8408c805f245e4854959847508de458401b938b90ca022a237c0a71f4204642378335204a089428a828d28094d7698b82fca45f029c7d0805f25ca45842378335204a0894146922ea5cb1ae424092e4a2830d941b4818b0daa029c7d0805f04a200740098085242a120435c914122c24b9601b868f0b6145067759141051a48bc812846f271548be35c80a71f42120401980a90a2a21849cb850f10de259c91280cf258e1b9426191fb0d0e127c22a5141844a08a419a866b130f0a2c1e547158e2a0a2a432d39710f51afe34786b525964e6228ac03300be261a276c153066e06020c5c5150315082e12b8864831712dc88684ed03164094917820b24521ad40538fa10d7e0174031806522f648548a09225000a47ec2db848f1335450636d89008d7f13b40538fa103164094019812301151456276922f04161454914465980b24fba2d8d35d011513b627684b7221913b61059229014e3e842449225090213b2224c5b10b5a17ea0c5c20b2452029c7d0818b08ea12242408487244a48548fd805309e2494422986690b1a240497290c68317082c914818b22c21a3c91786b508924d7432c4449889248540538fa100c2018c886917b0b6e508232cd141014e3e8404580a71f42196409892248cb3112490a80a71f42067c4b8910c8317062c2504515a72e259c96e418b80a207fc8a08449242a10ec917820b24521ad40538fa128764164056807f005e054c88680612882022c9cb896703164b1c37291fb0d161454918418b814e3e840288449242a10ec0ff943b20b201fc056802f02a6443403091412882022c42f86592496052c1059229021a1afc161859725a6062c0d1917b069a476c12b93f28d7f01fc086929d05861b6c35f5441814e3e84a1ec12f235d50ee0289141235e029c7d0805f245e082c91486b5059a04640458863272e4c5c4b382fd258e1b9414691fb0d1641e419f9230a84f0b4c96953ad814e04c47d0538b85520f2a8a0d22f089248540538fa1007247ec01b91610d5e49449128035218e144c82c80ad00fe4b340cf9140a4a3123412945158d5e164c19f845901ca) (q (ReplayFast.packedGroup 6 0x4892a46c71f0c1a203aa45c3f32525522630685d4a90f1e14a2754858e0209d2a41c15f0af1520625a84daa8ff1864a3ec63928f715343285479925215eaa3bc24926c151d64278940a8e71cc43958684a8e30ff4414546f8a8a2552a36c9af125a14bc325546b87b21e1440554699dce1692a33c0dd28cd51361f8944ca8cf034c017546586120d12a31c5f10a0151862a68148a8bf13f4a2ec6a727dd516e42e892e848b09141bc5459884649644065457a5160d72a2ac4b5101a514e72c84d4a8a312d426a544f87b249ec405544d8c2e4ffaa25c9170a49512630c81caa8870fbca2154458abe0572a21c6190a11510615b86a9045550f6205863908521f7c41a542184260d0aa0fc3e323f55056070927ca81303840e3485b8c22216aa02c4b50a494ffe39a929293432684496864aa79b098c77453bd8e6e039415e5375a6ea0a7a90ac7f50f720c1490a53b7880a0e6421450c78826431a9d6c6d708d54d1694585a8a63b18d425a929a90b70c141ec878502d20c9c46688c910b626740de880f01724bc638c82bca57f1d14415523fa47e147a93dd27b064d4a6e41592490a494a661e282b8a487110422f84d701720aea91fd249105948ce0bb81caa4630e7c05252298f3a205a775c0c91dd548963cd8816a42b4d1441651fb880e10aa8edc45d0b5146be30c9320a2f71ee44145161860a237a775c443221a3bac26c510d87aa181c06490cf82d206f2863c10726c941de77581bca04b041c176424f8d9e093a7d0c8bb12413bae48888869dd3012c0504ee7927226ba72cc8eb1341255626085fa8b231c7c2ea80c90a33267c48884da8a1303840e644c986d6076224ec405072248fa24ac055044911be11f82e685a31a8c11342cf8c324a1a0e9c6190399062e04192b483131a6c9cc40eb8d46033602582288157127428440a7814e3e8483b91af0316033428c846f10c24b0c9488495218e054c26482d101563b9c0c480eb014e3e8477582cf204a013c0e985911cb247ea2c8c04f0d424bc42c844c9892a431c05585190d361a648fd942b246111be16891af1dce0624053940f1f4102ae07580ab014e3e848b0826523b611bc0c580cd0a3225ac90a80eb0156096c8bd86c704ca476c7738189014e3e8477491fb08f6132442f924b25fa447c4aa8465069a44342cb905980f64b42774c98d01d53b9e07580a728123e82448c07b248516462c893ee90f7054c96645938d8e08e228cc0eb0e0a02aa1dac5530ad90b3e9cc8125112106260c580eb0d9203340538fa100ba01840318065221a45ec0c4921481d703340c580a71f4203ac02e806100c60194886917b242a1b540c4c2e508da065494e40eb81d64854914818b0da6033403f93cd014e3e840c490c7006a21941da418981d648540c586d3019a01fc9e680a71f4206248128033059e4e5c1da42cfa45203ac90a818b0da6033403f93cd10f506260c580cd12d6062424791fa83130b3c8b0805503fe10ec066807f015a00bc0a9910d031648a436993cd014e3e8401c8865031112860aa831481d748a40538fa10d72120428c8031007200d401991fb218e409407592290d72029c7d084810a3200c401c91fb006a431c01990250b2611944af924b0941164e0538fa12452120435c890312ce03ae16791610d5e48a49df9231067e164c439822d01d6003a4b6c7150795237603e88dc8a3348a40538fa1090213249cb8967014e3e8424086528943165c16791610156029c7d0896d1dce443425082570a3112868bd911f069a4b442504ee78156029c7d081a3030e476c88f825722f525b6066807d00f645ec8868187223d13260538fa1287a022a167c0ab019a029c10382cf00fa09ba167d229059e48542649025014e3e840328481235e239601b81251122230a264c0a71f420b3c90a8065040e48a405580cd031602b413782e5021a043c97242cf840e02ac066818b014e1b4c03f929d04ea09bc46e82cf06d218fc0ec43b5819a01fc0c586d3253a06242db910c859f065446e4189831603344b580a71f4201840c4808a858f0b5c45b886a81570b440538fa1031603340a6917b00c60b3c8b08037058e022c9cb8967015625ac1da86bb20550ed624c9228858f062c06680ab12d606269d68493244902ae0c492150156062c066814d22f61b1c16392250956416491442c7814e3e840988189a42a0624055818b019a05348bd86c705a2029c7d082cf22c200dc0318ee71dd2022c430885f25224b0c92592fd25f6084488f823908ca0f5418283ff04f218c41da92e5245212ac252922523f6141c97f93e30992154c472429381164e5c4b39370831302ac16791610d1e48a434d84a523f502ae16882cf22c225b491491af246602ac34c92310fd2476c20e93628157062c4b69229235e03340a6917b0d8e029c7d0806305a20b3c8b08037219e4894099808b10be492c11c82c5058e4bf4232911f10c24b0c283843303f203e47738ee9263a08449cc829305e60c1447083b518ee235405580a500220e140c4835ca19f1d640c54e558c7220d24b6c18b019a05348bd86c7059e45843478e55244a25b482cc2cf22c21a3c16880a71f4200dc0c580cd029a45ec03186e5235e25844af92c324964bec17a92d29cab03341679161031605348bd80a71f42018c09892e492db0b440538fa1059e) (ReplayFast.packedGroup 6 0xbaac3d5911ad11be637c87668faf0bd413c83dd0c1a1c7c0619587115e23aca4047d58fae1f52ae1c24102160baa919c62307d648cc4a481cb11e64de4ae0c16d005d56fe17c8c44ab770ba4add82ecab73072cadc81cc824349b409083caab7b0bdc17c8caaab7701f447e55b9809e03c2adbc1cd0396013c9a955b5842609baad9c30d0795562eac58348ab630f2c93682850d0956be0ec81db00f60432ad6c05308b150be32084172ace07640ed87cb00f650baad5c025032d56a64b092c30419569e17b8c54ab4b1dd434255a380ee0932ad0c0b30515567e19683caab3b190441847d58faa1a12abbc61f2aed566e06194818a625202ac3c71f2b0d566639f80f6ab2f103c1e55595848e09b2ac9c8ad299d56461f59232ab1f0fa4109942106915636342958904960deaac5c3c5057d56263e387d10d09561e06182a2ab0b23ac45745838612160aac1c3eb039556061f482212aff0a0415c557d8e961d3c34255658d764ea244bc69b112d248e35c8922a6f300549bc41778f4605daaa5c62b24bd547e35a93a8a9e71a2ca8f54e58d32552aa6fc3d929bd509e29794f2a77318d4a7252038c42480a4a2c063284d0d9e0ac83668fef01a49dc476d8fee1db23fcc7f912891c2e3fc870a92871fe44a1517b880245eaaa9c3ed2ac9554603c9550a7eb01149fa459380e2164a113c6ad044d51ae304946aa9570f9ca55458980861622a46c3dd291914261f78508a467187c919425f80ae097a9c3c43b270d256e037895aa97710249b243ab8d520eaa199c3332aa503f635580fca223016488852a987ce52ea075c26701d512a625492a8933702144cd507980b241e2abdc45f06aa0adaabcc1cd29f603c2abbc1cb039a02b4950552982ea073a0bbc30902ee54a29b0c23f26c145ee319917aaaeb1f1c3e88728aae718e42088834aae3090c3a79278aab71c04aad556f8ea203daab6c3c1076e0ae2ab5c41703b555a631d865088df103423755678c82105c41a45e5896a181c2f255658f3a2052a10c3c50772084c15c529987d20e8410992992841558e03e934eaac3188c0e6473b8e76060a20ac4150ea220caaafc59911c54f7e3e493deaabb105c32080f7106a1d349ef555b81c20fbc10983a124d209d41e2808d01260d040b69336aab3084c13a41bb882e06ea1d5c051056608b21b0c6a52a410d7e1b083ab06bd1d1e3848746aaaf43440ec55558fee1fe442454e98c62154ca7485a2aaa705543b952d380c64b4aaa8c4972a6903f602b80fcaa9f01dc1308978aa9b01d4968554b86420842aa4c5750642318a988d3110471551e1a7823aa6bb04749ae5545808a1a6c97d4b1982ce058c58c55438232022aaa0c063131554fe261953d8d1a4bfa246c48d2a754a36946880caa7713bc22f553980a254e2a09c7eb102d21464289412aa731aa41598228aa6f1fb41a255278d56549aa9ac13d008e027a375c6eb25fd54ce30883df101940ee042903aaa63230ca97d51105f94c3e165930f0d814a1655382f914c10626022869b250a0622a8dc6a7009a128ca8d513988f244e2942d28525fd537e0b394deaa5b2e2458f80c9168d001635c847d000954ae3c78778aa4f127ca935529872a0d12a7bc05529ed549e2c58450aa0b00e4a8252e580ca4b92a92c0711315548e0328464aa431c34994551f8d6e1b9aa8ec6a7093e546e2778454aa33120c0024a7b86a229eaa8bc81f1af55456339873caa272d1c5e680c1198d044e2498586819f02a408980ceaa071b54a81825085270194344848105254b1698d808a92eb25d496292feaa234b0c45f550fa62e106c180550d859a044c17e550b8b6a0df2a84c0990e0612c2993d3270115541e3ac826eaa0b1a342d847a98c3a0fb43d442278672089aa81c74f25651ca6394872f0d0953661f9862529b24a4c3c787a6aa031bfc3e784670e9e53fe12186dca9fb187c05a80ad0bf60ef40e654fba4fa013ca6154f9831e064c01754f7867e5352a7ac439087a13eaa79c60129011e9e39687270d091e5e3cb87a70d09539613c80fb29c953c6207863f032a0762a77c62b0c5e35caa76d27d0c4a0fcc0e5804f08b24d04396881aa9d71b3494e54e98a42539e42c8936a9cb0bd4922c4030e8a4912a71c40f03220752901c7330a050a9e07481ce85430a9c1d382a0a3d328140f389ce9f1b47a47c6847b2405538623b84851ec9537e3048785101e4c1c93054dd8e1e130228cc60d0a325232a61c6252985533e1e882f3299d536e31294d987e6205aa6bc9290afd522e312948aa9ab1ab411654d3882a0bbe3e5863d10690bae17783c105d553463c28d528bab18044d085d4a99f09e415154cd8e6613eaa65c55311cd53263a88415106d20a64d58828a98f038c93e54c58c2e4eeaa61c3f3039553063a282d6a97f038c0e454bd907a5162a5dc6172525491e3a29247105952e605c81c6a96f1e1419354b58ac60572a1ec3e70c2e50f440b54b387ce4a4aa58c07d049952be06482a2a95b23044cd837aa8f351e44ce54ab881610a2a54c6a90451529e16b8fa10a4952961ed910d0f0a222c4d1948ca9471aa411354a18f9a20d2a4fc385014952762a186152775526e1f2815f038d52661f28428a92f1ab4354881aa92b038c94454938e66060aa48c327118a233446f891f0bc215eaa47c61d07ce))) (q (ReplayFast.packedGroup 6 0x5cc61f193b6adcb0584b72572f817249f2b96c3e7276d459e1699166ae570f3c193572980aa0adab85c30f2e155c9e0fc9401046d5c961e9880cae47014c9a9527ba4f65c3ab8fc7c52e3d5c86b519632ae3f1f3c394571d8b721f62b8dc5c50f594c0e36b9302ae33059c930571784f20bd4b35571584f20f544344dff87ca37fab89c4ad27e15c463a296e0ae1f0f64407570d8cd21aa4b3745b38cea16cab85c39b26c15c264638326ae0f0e241935705802a00940c04319a98653ec0c0429f915221a418c829e8baf175c406473b87e21ceab81c3f107955c0610b82baadff085c13656378df658dab7ec70104e55bee012801f02195be61c4835cadef0b5ca5388b50bba21a2274c61b0bf613a42ca516187fe4582b7ac31106f55bce11f840d24f115962b28778a6871004b4687b9030e4d0ab78c7ad0fdd5bbe3ff831307955bb601280eea89f1e143048167289d5bae1c48322ad1b18ccb4656e9888615fab73c7030ebd5b960b38c2cac9b593439256e383fe08041364b0996122c0a912c61d24495b8625a85310a495b7e02380eeadbb061cb6156db861e0df2b6cc4092daf0f8c21556d58e66204ab69c3f907fa353a901c439087a396490147398c421ce2a6ac26d29aa09ca39cc7392da31e6440956cf872e109ab66c6cd0d095b2e3cd88129c3f387470f8868ad930edc0ed565d881e5972b63c8c911c11c1638282728e2b11bc1e2936085c30b8438a56c585d20eec21254d580965352b61c4010f724d0c8bd56bb856e1aa4b5d56c185720144b5fc6a304555af6188855d8f221572b5dc04b04555ae613b8868889b14fc22654b782d252da898c05922615ade00f817aad6b005c00f809a8f3f1e7c34253c380a24f0ab59c05525e55ac62038972ad5f0fb41cf8428ad5b0f4414f41119fd604448235627ad46589c07856ab8e0609d2b54c3d105455a9e009817cad234bccb4856a5868a01541a156a3803a004c0784e598052006c07644d989b23964a445619ac3231fab50c5ef03b95a7e6eb88051ba54a8e14380d925455a7641e8cd4ad370644a3b55efabde3582b28c6ed2ca15a6604082eaad2f2afc41e8b0c96132aec41e8b08ad2b080c10082e8ad27461c88c829d1fd55a461a0967704515a3e12182eaad1b1ee4416558d86121e843c9958ca79720049e5568b8a561d82b44c191031a00bab43c8fd01020b9a1b1c22f06c556ce3ff95b2ad0b013c028834691fb0bb417386d511f95a0e1f69228ad03004c086471581661c520bfc625291605fc38680f6854f188c1f582a6acff158c2fd560387d605ccb0155c1ab220fac311894926f25704ac14ae395c62b9c017567d8c6659ee3dc917b0aa6061ca345679a4c6188c57354a188225282b3bc3410d5a0d12b3ac3eb02e60d1c02881c6ace7020c0cb566b880603ec3a286350a6212d4a534245881e0912acbc3092b2d56f6ade966b19dd572e1a186a92b95491e31a9246ace3177c26a566f84da09d403b92a6acdb01240be48a78546229c45785e311d6136ab35c2f705ea3302b34c1952c89599e119823128e95996039809aacc718c448b89310a4a177c2d2566184f2530620180fb2981597e30d84faacbb18fc0ca81dcacb70ffc2018d4eacb31c043b3469f8d4a1a7c3ae56578e9a20cab2ac735103557b606b95ed005d594e3209262aca31b643f7564f8dde1d8294dc63525355936467896282ff1fecab380f70c821b440bf411182223d4aad3d5a718fd592e1f4821f2c3959261f4821f2c510c362b087c50f260c32b23c4791f0159161848378ac873d7c7b088051eb959060ec807b03b558fe1f4817301ce071ab1ec09b2c7201240e3563b932e26948bd5355a6aa0752b1cc047013558de3788684ac6b0f1415b5633808e0272b18c32f079558be4688880ac5b0fa410f8173068158ae03a8196ac53011c15b5627802e065ab12c24b05d1588e03b88fca4831024920562188ea1b9a9a7c27504da01dc9a7487580ee21d2122c1910489587e19b82b6a4b7104c92d55818e625602b0ec0e7056d0b663a282d8ac3706140ec44cf8c1a133c40650438f661edc424904285b303ec16c435f830e1ee41af41938326075ab0cc38b18e54cbe997878c9073190420b8838ac2f0c2c0a98340a4a7190407b956703b2076c39f87af030a03e4929561587a6202ab09c6f104dd58463ce94daac1f08bc175560d87da524ab05c2130575582639a9552ac0f1e8410d8346ac0b1cdc15d555d81ee1d24aae417fa4c605fab01c219068158061e082bea57f18d495f55ff8e021d92afec7010ebd081610295c4a8c7179ca3155fb90020a141e555f987d208843d08342abef01cc04f5117882e03e488b55f58a6a117429055f38e02084c13655f18616496aae7c10b2b9d57bea448e592b350a9e0b982a6abdb09b403b8274abd701f408655e98a7e2562af3c21f267557963bd880aabc7076c05695ae84a3020412855e18c4e17eaaefc0b32b5d57760b68173005d576e3e69566889b113427f559b8c1a1c7cacd55d98aa61792aebd4f903b1575638682b8aba70fa41e2832f056d20e641c807d222d50beab387cd285d04861e283bb024157461e283bb0685573e084802eab9b07649328196861b0c343bc485190a21622ae5c343068a015411455c994ca29a434255c78c1a184461255c58616) (q (ReplayFast.packedGroup 6 0x5a43ca8fab025e1ae4032808701e62d1c5c48b1f166e12d41ed826f08be541430784d720122454149888b006a06f27d5c5490a8615343ab875901e605a43ca901d204604bc21097ec8f2b1204bf441698a9a150c07987590eae15240b487950da6161c235801d0026397c7d58def202b193c2244fab890e193c2e084531bd211223cad015202105a665480870a9a150c07987590eae152409789d513ae2d1c5c48b1f1f561c7c5c8861725264aa440983b707760fb45bd8b6105e62cdc5ab826f0e961d3c17394f70f2a25ac7df816917153eae813901d20263f9c4b58fb308424bb2654c54d0a8603cc3ac87570a924e7c6548fab1fde405680990190a9a150c2a4864f025e1084bf68487200a117ca938fd5202a204c14b8ff9900a2d3a7d5c5490a8615343ab875901e632a42408ff928563eac9728b3704ae3f3a7d5c6d50c9a045cbf18faaa85706ac7f54ff98a92150c2a687570eb203cc654812f09024b9459b8b4717123fe412b8fdb05261c7c01c803517223f4c7dc86172856204a7fcc481010e09d422f80a516f65f9c1498039201a10747fc57e7a04e10748004ca9a73e408c80e8ff320225f9cbf48ca904ae3ffc20e812f2fdb2d1c5c497eb96f61c7c9548b9099533fcc04382751fb20a5c5a381191f622374172839719520bdc65d57e9a03a408c23d90072a4e117c327901f1fb2204c4028297025e2d3abf3c14d1f6204645968b37052e11ec7ec845f200d5f9632681d6af2f1aec371895f24961fdc2c98efb12d63c225d7c10f0a8603cc78187590a9218ec08e8efb175e5e5cbef827504de5f8e46e807d06d6555abcbc10f01e63c34781811d1df625ac78486b91e2a108422f8f0708f24b1c4af924b25fa5f8c78082e504ae02940ef9796afc7043c31d8593223e4cc416182f5069a165c65d84092fb65f86ad595ae975f043c2a180f30a923c0c08e8efb12d63c243ab8f0f0eb23c34344814d1e0201c45d7829705ea3bfc988845f08f23c1a5d7c1df175d5f7e36486d504dd4c4635d9310a4e7104c0ec927303b548a61f6861724515f762058834afb718ec20481d8afb300e434993e2aa6b12b4a9a53c386724f0abebc075280d5f5607184feafa701cc04e57d180665062be7c0630115502ea1185aaa6631b1c998497589a600fc4ba940aaf9b0c8484a51bba37646fc40291b8ad4f007cb5357cb87c25ebc21457c987ce2052aebc4092bad5b7618296dcaf8f1cccb6555f387ce524aae3c6cd08d551e6a35878528f146468c8848709024632a72c3a12be54afe30195c6a42b100c95f417787d605da2b2c04129c90c4e1898564851f01c4147411580f6045237ec40124291ba603d86e88deb1bd437e54ad810652b2be2c3eb2bba08141a457c38802337229ccaab158a14e452f57c18b6e5ed2bdfc3fd07f60fe467257bd868650ac1a057bb876e0df2bdcc58d2cbd5ede2c58344aba303f4ae857b5810611c2ad6c6db0d0913e627c95aca33b3d8c23c8f64a323464423d919caf6746dc23d91c2ab17562c22957b19eb63d5423c8f56af5f0efc1db8342af5b030c28c57ab80c64e42bd4c025002e03c2bd3c15702f95e6e0ff979aaf4b07b40f789d2abcf0fa415c95e705795e8e312881aaf2b01f4bca57a181660f2a185c55f06155e7e0f189beaf3b57740e5579b84060ae2bccc6a90e795a16b429352af2f5e5c5e582f717895e5e17c82f517bd5e56a588255278d5e4e22f84511cba1aac1a357918c4a49f40569578af1f18bc2ea578d9fe2114abc5c6a127dd5e2630185ff1ad55e1e6098d6501822e1aac5c0592b155e167828f53025a3d9ab9fca3505f228ea7f8c3eb02e6014c0e3412bae7e3fc409581351e055e0e1f58205068a0d0c0ff95dcaf03188c27d577f8db22604aab577383fe5dca8abc45500321a1206fc0df005d0c2e1859156819b1aa406655158cd254523d5c7ab06855df6301860117355deebbd8b3503ce2ed2bbdc1f103d22c52bbcc8c103b156c61f495b0aeef03d40a257758132051abb9c20104d55dc607a8148aedf1a9c22855ad8d4e56b2bb6c4d3198d57de03c804b013d567e02595f6866b0cd4acf53238ffa0c24991576b8c8607bc21681e31639562e1f4805300ae562abb4c3c507760d22bb3c6750acd5d5e03d807d2c8914e629c85d4987b30f4bab57658c0618046b1575d87d6571693695c507955d5e625975d187d30f661e9756aec7038cab0576193325222bafc033024a0a4a1adc3f906b55d7617a8b349b1f180c30085ff1b1d5d6e1c58b32aeaf5d5c5974c3d85f20bdc61e57598c561682ad5c01d2b55146638f83dd0a315d5e1798b2caeab187c284479f8f221e7ab65c61d2d955d4e88894a326fa13faba8c61d0f2a205aba7c3052e295d369be8495038d5d2e34e86a50fdd5b3e1f296ceae93091c1395747873608fc0f9846eae8b1aa41165743862a0f2a4b6c025061e25b2b03c3a12c0d587610a961c82ff105c3fe83f324da05faba0c4172bb60bbc0cb431586e60c52b9fcff11e1604a47ac573d9446079455d5681802a5a02b9dc40b2dad5ce6025809aab4b498cad285fa8eef1e6440a431582b21ddc18a57118c6a03ecb885737a44a0c62867c3d70c16433a4abc95722f5496692c9300abaf18fcaeb57358e8a4d0ab99c77b102554a630f83ef01ce54a2b46c4012d19) (ReplayFast.packedGroup 6 0x1b1c0388b470472228c48193310b2e3b7c74e88bd00961ffc1e187fd078e19a4356821b0fb23b741bc858900ea38ac0a981810b9a3b8404e810f27812d1e1338edf04b239bc40087fd05860b2c76d89958da21d4a436c8010ffe07fc21c86af0d091246133849109763b7a248c26704b2098c2488eb1086210ec7378e9d10021ffc1e187fd078e07fc3d786c506a20dec4ca86850d0e1aa43568ed91dba1da45a38edb10da2d5e161875290db39bc1a886c500f208dc450894710da1f025a3c2cb0e125c9a4cace6f06a20f241e186d305d23b6c165849b19bd124621d8e6f1d3a20041e485f90ffe17cc1e185ed078e07fc357849126061a1476f837b0da60d441748edb0596337a3cac43b10021ffc0ff87950d0a1acc36992c725ba3ad244fcee3282e3aca3cac6a90d5a1db435d926f1ce91db69d493bf1dc91bae35c86bb1cd514f628b8e0b1c0654947094517a4964b84739851d1cd50c1e75f8eb108f6374216bc68d0d163ada149c4cb0d261bac29e41698d8e1fdc9269544813f0f9c40b40698a92150c2a687570eb203cc0b4806920463c34425901105263ec416b80f3203a3fcc7ec82970d2a408c04f8fff083a145c183900708aa114c3558613203e204c402831d19865f2c6584307860e551228bc0310ed90c1e4499317023a0c0204fcff32046027c0188794813f0c1c7f2807704ba027a183cff30d8e1fdc44e92c3041a4becaa283170082401c7e196b7205d0b5e7f9854d0a923f1c7f2804b1f620b5c7ff826321a6452a16bc2c90d8e01ac20e811d27c90a4e3ac80690a9a150c079854902d23c3442590110eae0b5c2a4854d00e640bc803901d1fe601cc9f88fc305260a5c1838fd8852701cc9f88fc31fca01c43638293060f012cacf826325f23ffc0ce8fca85273f940398fd9013a00544ca954480d305a42a6854301e61d643ab854905260c1c78a8f0f00d2145c77d896b1e1211e4783845f0c9e549c77f8f1110260a5c2108805188e330c1d182748a2f3c3c3448f150a2e3c2423c8f0708be193ca938eff1e22204c14b811d1ff1145e9cf8f0105925e5a034c1690a9a150c0798757060e3c3c34482930a92145c784896b273e3bec0348f008a2f145c18381690a9a150c07982930eae3c3c3448efb00d23c0478a854929762ebc5bd8b47083a0a5c59b8f0504ae3bfa28bc1690a9a150c0798757060e3c3c34485490a2e146c78082e5175e2d5a28dc0712621145e0b4854d0a8603cc3ab83071e1e0a4c2a48baf168e2e2417997ea860f15342a180f302d20a4c3ac87570a92212c183851700e640bc44f851b20263f9c804868d198d146e079889f0d12146c80c8cc71fd1146e34480f3113e01cc817852b27e2146c66390051f7e10847d581a71ff5331e03986b90dca257c6638e568a3701cc079851b1f9a37c6025809c913f01cc817889f1f5237c47f184791fc13ea680c8479201937c66f8900508423ea47d58ffb226e3f2497c804b04da028a7d5c0730146027413180151faa043414b82c32a8a544417d4fa98d761a244b44df18d761a244b48df09f4f0a5c97d4df180e6164c161903e998f005404e489fa02611e481790088a2f0c1c2a4884b0a9a150c079816905261d643ab8517198e3e9c0268455113e1a1c8098fe70d7237c244fc84b1f4e117c344889f1f9a45746f84fa79f5211e47f08fa720193ea680c8fe31f4f1084654c11d25d9227e344884b052e227c7f186bb1be1227e23c8ca91fc24b84164935d113d37c64b492e0998f3ebc23c8fad195301342e584528a2f15342a180f30a9214ac28b868f0a361aec03486e51f66258414b92c3198d146e3478fe71fc60a5c35c92cb198d145e2a185490a2e3f9c7d98fdb00d2117c34690088a2f1a2428d8fe31f5e01a603485168a371a242a685430a92146c7d48fb500e24c4421097ed29760bd465d451b8d1215342a1854900d6145c28d8fe88a2f0b2498843078a92212c2a6854301e605a4149875705ae3f1c1838fab0a2e3e9c7ed8fdd0a37108408e97ec8a2f1ae421980f30a5607dc34786e512c2257c94892c325fa555466382971be23ecc03584650a2e146c654804527c64ff49fa4cc7998e2f3410692fb2a8a12d430783d7008241dc26b4fab9f8e40648098faf1faa0a5c3298b471882258c07d825d262e3fec20e82fa860f0c1c23c8ca8860f3f1c80c90131f5e3f543448307084204747d54fc780ee012c12c809e9f570a5c25c9544995301dc81790090d120c1e1838031009601347e9900d1f5a0a5c3cac4210edb047497d84b9aa220c02183c07701390a4e78185490a9a150c3ab8ff50d120a4c7ef82d70daa01dc32690d103b50b5e03b82e5207d0a4e4258fef05260b5c9f88fbb060e06647e34307a5f2005c14742d780ea01ccbf2429390963fbc6f284791fda0134326864f013a114c00e85811cbe17ea0b4c54d0a8603cc3ac87570a9232a40b48ff31fbe3fd41498481090e3fbc7f686d30b0e11ac2e0801308a50a4e6f2873f05263fbc369858708d6007472f901485271aec031956512be492c9478967272e4bf44b08689262207e47fb852b08664cc414992e501163f3c01c845f1fd90a4e31883ff111a1a2407d829304f20b5ca5388b70bbe12d425c872127b2201418387b50ed90a4e0ef8bcc82d332a42a6854301e61d643ab85490a56))))) (q (q (q (ReplayFast.packedGroup 6 0x374475880391cde3a1475f83070d8e3ea470787f70232228c9cb97ce9f5300e403d812f2f9e218442f929125fa4cc42cb92d11c5616243f58edc90c7218c83c4f4b9db604bc98748639cde3c5475f828d00b2018c74283c9077a3d2c6f782bd024a54747708ecd08fe5f44431931708420c027a5c2b30caa1d9a78ac28d10da1abc0318e850da63b6c78a8def24a23b34099930e9e2b21b43698edb051a018c7428125261d3c4640087ff08765b326d8c1b1036636c40fc884e9e1f20042fc85f30bda3ae4755843b26053c3601980351bbd3c1e4b493d29e03010cb7e4eff89a64bfa77dce6d1cd239ac2468e70998f018c4bd4c4780c610ec40087ff0ffa07fc43686850d0e311c6638b572a8e393a663c7ff0ffa331a623c7ff0ffa311c663cb571dbd311e3ff87fd090e3ae45abc5b50fb1236e24084871d5516f675d847b1bb514766ec8ec708f63ae2248cdc11cd611ec734431f8d5e097a11ac68b0dc5010e28b804308ea337c1318043046a11d402584910cb24be42c6831e892311d428e849125f1147628e847d09063aaa28ecebd08f23aba248c5f30786147218fc47500960f241de83c70d5e11549ce8345277a08b217fc2fd117a4c5c92589630b261b8c3458e74846b010c131825904ce0f241de83c3078e3a747378e85046a0bfc248834d06a23b7c2de86d105d23b6c16585b92a9a38ac3ee84271dc23b741a2841d063e33622dec7ff0ffa5c72248cebf1d3a11d402585f307860f1c248837b0fa221b475884771d9a4be428ec13b03b512467378ebf223e22849678e8508360e3c0d383171c5655340a985c503010bfe13382631c92068474e423584ce3a1412c8e6f008611d413188db046a0b2c1648edb12d6383a11ace6f1d3a39241a783c707860de423a83c905fe25ac174823485ff39bc74e8e49069e0f1c1e1837907920b9c11ace851d3a0ef41e1842508363372021c267008608d428e8ebe846b010c13384912496098c74e82591cde3a1411a8e4925fa1ff403886c70b26447c99886c10fee0b0c1a682ff0b2e4e9c76d451d84ce096413180431d0a12449258e9d1cde08d446d8e48846b20043fe806d1e960d3c36086b3046a2d5c76d40438086145e2f983c303b1010e12c865312c24a4402186b30d76331c375404384b2098c248851d24961ffc3fe8c4700864b84947834d05fe145c36b85bd0fb1145e97e924b0d824a3c1a6851704720b0c3ff87fd1df655343ec86d1034e38ca77dc8010ffa165c2328efe8a2f1ffc3fe8ea10da21f642cb85bd08ca3a6217fc34d09224bf413183bd078617b43fe82ff1d4a381c46d84251d324cc42cb87b92a9a072c08a80991ab6078460f42ff8922492c97e933511b63b1c99885972a9a069c71b4043988e096413184910a3a194c4b1931725fa012c1e183c71cce236c73584650b2e145c17f837b00850bfe03a88010ffa1b443a982c308360bfc0878135013a12b473645179cd6399c03a83c9077a17cc1e185ed05d2145c7398e030a1a39b4212813b0836578c0e68de32ed6027409485491705010e12c954d1c36098c733865312c24ce4948804b1cee56ac77d8099094e12b47348e6d008606e4992953d1bc639c426182b301e13bee02585f30bda4be477d8e690d1a010c9f1856928f6174277dc659273a15a473a868b0ed20c7c3c64cdf8b6e062a663c3c70786096413184bb06f610ec40087ff03fe21b43428e690d5a39d42c48e1b0b6e5532623ccc708e6331c12c82630922147492588010ffa337c0388efb188e0b2c77fc9951d85311e0388c47046e0d340d38e250b72553277dc3c90ffe0f0c3fe82c305d208dc368834d2e39337e12c8263188e331c00084910a3a194c4b1931712c24a4402583c9078607fc735806b1c06337c16182e90da221b4734953d0986106c17f82fb02520a349c98de299bf337c735806b1c06311c03a83bd0786109420d8efb154e027407f96889df7026420d94f10be60f0caf18de30252118c5c04cdf9cd601ac7018c47077a0f0c212841b19bd331e12c826309221474925804b03fe236c6638efb1cd601ac7014efba5c201c47054cc7988e331c1618efb00e208dc1a88ec69df7331c62383c707860dec0d38e1b2a9a041c2e492f8998f311c1e383c306f60ef4212841b198e337e03a81a71c36553466f8aa7013a03fca7c4cdf8be60f0c2f680990b86578c9b992f2998f01c476383511a56069c71285c92a99311e74c80711ccd2ebe73680711d792e2636987528a3b492c7328e7b226e38fc28e8e9106a2447c74088db89364e2228ed24b1cf644dc71f924b0ffa12ec2dc8e810b26447c161834d274e3a2c28e850d1c0a3a0c09d81148923099c4af84910ca63a12248c95f04c6096413383c3078e194c74e8e6f09223afc03888db0f5e257499a837b1c92228c48193310b2e553471581a71d392d1e40087ff03fe21b43428eb10d5a162476e48db84ce0964131895f0ca639bc2488ebf0d8e01c402581ff1dbe2d1c11c88a312064cc42cb8baf0da221b47588b8911b52ebe1e483c305d23b6c28e850d1c1e3b34039813b021a02b46f78e9d077a0f0c212812908362d5246dc8010ffe1ff43ec8685069a00b474e88f511b60ef41e187dd084e3b8476e841d0b122a9c1c78e2b0b9a511a5c4c26704b2098c4af86531d6239bc47a84911d7e) (q (ReplayFast.packedGroup 6 0x22621bbc7ff0ffa1b641bb87d88d8f1f7475c42658012095c13281ab1d29099600482570902019401c93d512ce4e5c04581ab025e39ea004c0431e021b1c0048dc104ca1b0473444ed80aa13b2360c4870fd639d43f28e7729e62584948897d0ad217cc1e185891c36015419b935a84cb010c0048dc11e02399436383c9077a1abc1328e6b0b2639b424692511c1d164e2f9843903fe1abc2f688010bf24c0c73b848902661fac247831f1cea386ca79803512ce4e5c0cd808b1c7a01747044265808600246e08f011cca1b1c35782651cda127c129953b1bc65d7c73842658fd639d4345848100ca21b402c850d124604cc739895f12ce1b4497e93971cee256c0458e3d006a386c19b858d26b100263638f01008600241d088a31c423724132930d128a373a132c009008638846e486c710c2257c9258f011b86228c6e680710d8237542c982c31c2a1b446ec939b1b7e0e849708dbb25fa09949988597022a25143b383ab0291388600480431e02370c363886112be492c9708dbb1146373403886c11baa164c1618e150da237649cd8dbf00f62584948868d08f20a3c0a987eb1b7a38146eb4e1590021ff43a948a39c2a00240218f011b861b1c430895f24964b846dd807f07421aec451834d12c24a4413287eb0fca375c6ec939b1b7e16dc9688dbd0b123724436848f08be41e44a286d312b1385600480431b861b1c430895f24964b846dd807f08ea25ac6ea86c100da36fc704c5b72569381623c8588914708dc88f82c3059637345c48dd490c300240218f010d8e1aec371868b0fd6375a004c6c70012492c4af88a3090221825a3c6e3287614524bec68d090e4f3a451c0092496257c45193970d8e1aec78087eb12fa1b8c03186890d1614547478ec51dca1224be8848f06aa37da4becf010fd60024925895f0d8e1aec16b86e28013018c3638f01001211d4244848709020e844be487b9d064b84360887a92fb25f473e89451d0525f697086c110f62514755885f1d692516431907890f73b4475e896b1c19218e02c83c9077a218a28ac6890d163b94769848d1d8900263638f01001214545a3897c8a2b00e428a40099e021b1c00486dd10f6259c9cb8945168f018c78086c700121b744b393972fa2257c97e86c125c21aec947834d25a60b0c75a8e091bd202b45a3939b1c8601ec5c48eab2662395c2cb810f25a2022c01a8e22971320043fe8b88968f3ad440087fd132a3ae24a2c0391f5921ee16b89048dbb1aec73e80390d1a145474786e70d1a258494893cf0b1215a47108055066e06040a9819f1c7d145634687ff0ff60ce435687ad0ad24f8c93f890480131b1c780886d0dba002407e86d325ba3a2a07ec0091d024f5474786af0ffe1fec19c858b0f59002643686bb00c64a3c1a6895f12ce4e5c0048e8b0da61b447408e91273638fc43d8e050a1e145407e8e8290f74bf4998859700f64b440d28e2080134b4c16189451c0a21ec0048e8290f7259c9cb806310f619540918de490f7022c01980fd8caa3792004c967272e258444686af0872018c35d81f9100217e42f985ed03fe21ec83c828d168e022c0048033006a379471083ab1d121a24384850d0e4a4f6474084c3260603f474887691d1d2d1e08781271bca02b42868e8100fe043243dc3371c4200d4098808a8dbb018c36386bb1e0209943608b4710f63b4409986dd06720cdc7778e330d1600d4709c6e5229a5f3a36ec0630d824b8470986af08721aec94788010bf217cc2f681ff0dba3bc49818ec310ca5f446fa83ab1dc655944af92fd2662061c726807b1c291b7603186c125c2384c43687af27361b74726807f1c2a37d443297d09c2b018c1d580ad1dc64b34ab2815312ce38cc9cb8035011521ee36386530d8e3c0435d8063251e4b845a3886d0da221ec96982c310ca38549cd97d1069a257c97e93310b2e0e8478082651f5e3eac7a58ddc9f5f3d2c6f04fab84ca010c2f983c300f64b447d5810f2bc604aa7d5c08b1e1a3d2e1d587669c2b018cbe8834d1c2a3b546fc8133011600d471b83370756029cab2895f25fa4cc42cb818720b2393a43dc86d0da21b4c9708e0b1d8e3af49cd81331c8a219403d80632fa2022c6f58035015a21ec7124b4780c61b044308967272e5f445a38f0107920ef43ab86551c1f0af41d09078968f19546fa48618ca61b1a42fc80107920f0c3fe86d312d60b9c3a946c79e02099473780431ba20f241de83a10d8e392442f88611d62016483c8f151d7e11fc76688638caa547415e486188ea37440318441060e1f943f58ee11dbe3b741ab86c50ed24a3c45089470f821efc2cb881f225e3b6a42fc3a104ca010c6e880631d0a20043ff81ff025e218c75880390116218442f929124961b0476d8e0f1d7e10ec36986850d0e1aa49e792ff1db215a42658ecd02262d1c10e801f030238aa707c95d0fca3b7a431c0631d0a21b483c8f15051a3afc4ae8edf0da24c3c76d46c79e020e6c1d082651cde010c6e88e8510c63ac401c86c71c1e3d2c7d58fad825e5f3a7d5c43b0086374403188010ffe07fc430885f2522492c3608edb0da61a145a38687043a38ac9e78fa982a64d327a5c4851d9a16dc48096730cd2005c1164e0f80863c04132839b1ba20e8443186c7087639bc0318e8510021ffc0ff828d042e1a143698f4a8d8f) (ReplayFast.packedGroup 6 0x10ac43d49658ffa11ec75a8e7d1d2a207c20e8c82929337a40928e7c928b00242fc85ed09fa54e427d4923877a0f1c3d195368f6b1ed411e805d08ea0c1c6e886590b1a069471548db91b6373423c8dc890f700241de85f3078617b40ff8861039648dc0e6894901b25d34114816d0cde59040174861885a5dac5c181e1164d1ed602e823d261a1ed424084791b920cfc6e747b580ba08f49868dcd1d7a121c19f8eaa8a2b1bb4342448d80ea077219fc00910c6444211ec23d00ea01cc1e185f303b908f623a8860823300241e483bd044a08ac35482bc80bb11d402e811900120cfa02ec05d04b608f4758846984b607fc357821d1cde002478a9110847b017423a8489047a10ec22d8009100217e42f985ed03fe11a488886af226221b422f8659051a087498183170d661b4c26185690a2a12347688ef10b163bbc3b4878d12fe492c3a0d39b12e23932246c86d0d661b8c031845f09860024888828d12c2257c446924b27ba116c43d85f3087607fc2f688010bf21abc981848d014e4e6c4b88e4a8a2b3bec73987092c9a269a234c0091d5e11a475b85151cd24fcc042899b069a161c2cb85b51d6a3ae435a94248a2b1aec03186e312be492c947834d12e2044c72183571d7111a621d845b10021ffc0ff86ad0fd608743428f0f1d2a39a43598f06847b017421d845b08ea002440085f9077a17cc1e185ed078e07fc3438689043a4c0c77d823d05ae3c3c3f5837b1d2a3aec2138e7d06a21074635423d801244c432c87a30a29046602e825b08ea00246e88dc92262196408c868b0f46375a08cc1ff00ba372435785f3087617b440085f92606376412d8dd108ea19642b4886d0d66002489883170b16375c3b4878d267240ca02ec43b10020f242fc87ff0be60f0c2f687fd078e07fc21881190d1a121c3da821d26061a1435986d312460174041807f00f211a46df838305e236ec6e08dd91baa0d5c16981f919c2339411e87410f625002491c119090e07fc3da821d08ea120c4308dc10ffe200421d86850da617cc2f685f9260637646e7800907860f1c4b88dbf07060d5c132cdd51b820f241e182e904ca370a430c0091dd11ed608c848708ea1d0e35686a90cd21a3421883c3078e444c9d5805d0106021403c8dbf1b82374c6eb8dbb0d76217c6ea870905a61d0c6ec87e506f2044a3a1c1f90ed20d5c33388a50479198e00480a08233002412d81191ba211d419fc0791dd105761e485f9078e17dc09d813d016e00bca03939502b9096e0ff86a31e210466242847500120f241e18ecd02321f9476f89711c92096c9f98e6f06ae217c76d8e8505d209961658c4884b71f941e183c7273e0e0a08cc971067e3a72089c7ff0ffa1b5c5ab4043a7e6542c4cd40098012044c23a939f02260464004825b0086373475f8489090e3af41328eaa8227046400482570226198c0d58e988e43543c4b1466380121b6c042941b0a2d0e3e93f858885bf00e4992421d90021ffc21d95ac82270464004825704b6010c40085f90ffe17b40ff8dd11b8a373421d86db010a21b43428dc90d0e1aa435682170436374c6eb865312c222349489339043a37540898dcf09f6132c22382df0e425a7c6ed42df877a0f0c3fd866305be1e2c99e838d1ac50b7e3c2871d1959087639f82df0ec10466430800904b6010c08c8dd10d72248c6e4868d274a002412b83bd078610940ff87ff10020874021800904ae046412d8dd110c2248c6e489451b7e0ddc6ec8e090e861a1489c8965259e370c6e287fb0ffa106c5628ab7154e2b342e785cd0b321ee455f8ab1071e180c41d87b48e87372489c895f0d1a1ae46e18dc508660ef41e187fd0486091c36a8dd5084a106c3a147b5834e51e23a1ce0f1c2a2b1c69b8cf30f6a1d0c4244e158f721d1466e4e0f9ae61d146764e099b86371440087ff077a0f0c3fe8e090d0a090c212841b265237542e48ce70e8a356a704cdc31b8a0ef41e184250836172455343778b720dda4a2c21d10c2002412d80430232374435c8dc304ae371440087ff077a0f0c3fe81ff00de256c2328dd90b2e1b643ec8685084e376c11f841d1c2a2b3453687451ba90876004825b008604646e889231b921a3443086b908661ffc3fe86690d521ab410e821b1ba6375c3b68961252216246de894508ca165c7048dbf12b637643ec823f1c2a1d7a704d2910b1236f499c837702a637640c087690ad21e2422393e31c0f1c6c00393d8928b1ae403792b71f5236fa491c0090086046440087ff08721abc9948dd504ca14346e742658012095c1de83c7093e099232ac6550cb12186004825b008604646e8845b04ae0ef41e3847508f24c346e48dcf04cb099432c46558b1a5eda132c58b0b1a0d144a241198012096c08c825704c90cfe0d18e4884cb06ac74e41198356002408c88010ffe1abc21c932900b2095c73d8ea10a1a3a6c32a951d1bce5d7c74f411989020194004825704ca0cfc73d8e951d46248c10c8213227200e44b0896725224e5ca9e808b0986043c09281191bce4d4c703433f84ca120435c87f110c200e419f8db50352382219fc923067e00e424086b90fe206a46d68e09a27225844af929125fa25f4a9e95230c0e154c2bd84b50c62456a491c6ad0ffe1fec3d68569114744e444cd27f12f921861328eb70352068c7118e430b1e))) (q (ReplayFast.packedGroup 6 0x1b0c1158c9100121fec64a805d190a1ff43f58e350f0a31842e7839f10ce38e2361c06b1c5217b42fb85690b2a1f9c3618e2a8d8f002426584cd1c5e54e46ef46c38d721b0ca8c8dde8d871a3402e80092a7238bc26592bb275108ae03589451c521b0c004822b0fce38ac0028ddf2a721d9a115c06b1c52116c02e800910021ffc1de87fb078e07fc71a83450ae208ac00d804b0d0a12c428686c91c651b0e00483bd0bda1fec1e385f70d521ab4b3b8e2f1c6a16542658c91192a1e146304517827a0732035c5170b9e145436186c70ef61fbc47d868b00d600241de83c30ff61ff449a86e712463a9a49ac5170b9e12b43618009077a0f0c3fd87fd1246376a433d38512fd1b9e35c805d0dce257c97e89612522259c00483bd07861fec3fe88671d76248e9c2842712fd219e03284330fe2068c43380391b5e0ddc6d8451787860ef436184290d8e23ec345806b00ba00242f989351292145c5938dc48a2f01740048517124625946e14949801217cc1e18b271bb524d635c87f10ff61ff43738c8d191e31dc4b0895f107a4a4497e8ebb1b6e219c75348fb8d8614543c4c05d00121fec3fe8ee10f123234647883d26c51e262e787888f6b245cb884789801232b2363c06b0a2a1b1c76e87dd1dbd1b1e03587890d1a1b1c16b47898d8601ac02e80090fe217cc1e1878912c2257c94892fd0f6a3a8c6da8eb710ce2c9c6eb48678d7200e49e781a32a464bfc2a98631096a181c49a47b58d8601ac004889b0be60f0c3ee8ea51c6e06a45938dd88f131ae43da46c380d61fac36187e51de91b0e3f5806b0a2a01743f28edf1d721ae416b8b571bb21b844b092911c0a4f3c71b856909da2d5c6ec819f1c9d15c66468c870f0a317a223c04b066e5ad40c0406b8ae201ac36185150866017400487eb095a25243c48dd11bae1a34370896112be4a4497e8e0512b636f46df86f309da15a4223478980d615c43c485f30786269c0ec478980d615c44a487eb0a921b0c28a805d001236b476e8e2b0d2e1da42c4857511ea23ec97e898312b6548c724859710a21e247708317100a3b643548867045639bc00b801306d6065a6d6c03900ca1b0c02e8009077a17b434687b512ce4e5c04581ed03be072c5df4949895a1fac361851500ba3ac475b8dc905ae1b843b4896112be259c99c92fd272e256c7218dad0ad213b47118ebb006a019402e80090116059c3c588051d6654e44a44dad80ba1fac28a8eb105ae1b0c37084ad1b92258499c8eb70ed2152c00487fd0f123aec4028eb32a721d5c6f48e7d1d6a0494672c81f1685269e2e684ec8ae301ac361851500ba00242f685f70fd615c47588eb705ae1b843b4896112be4ce497e895b1c86269c2b485950f121bcc3548eb3100a3aea4d3c0091246372427681a51c4515c63f5805d0012145c49189a719ca15a427685711bae069471a47b580ba1b822b8c5690d1a1b0c29583bd0fe217cc1e185ed0ae215ac2ba86e112c2257c4b1929125fa26dc6de8dad0072548ca9e85970b3a12d42e888e30c86153448c87b50396076c92b80f91086207c2924ce5934e145c00489230fd61b0c219805d0bda17dc22386f30b2a321a4bed2810b11111e346805d001219a4354903d088e375c7728e75279e49fcab244478d1a1da4370896125224ce44be93e3088e1e247038dd2934f145428b800912461fac02e85ed0bee3b746e886970ed2269c47d898319ca321c2ca86f30d523b6477088050f1133962b4857509da38aa4d3c69700ba16249e78e2b0ad213b2035c515001201ac4d38549195b3a1474e83bd07861fec3fe8ee1084e10744bfc97f1905269e28a806b1d0a3a7402e8009077a0f0c770842712cb107463b406b92ca1b0c02e80090ffa4b1c4af896725fa4e5c4ad806b1c82248c6e280650072022c0f68cad134e3a9a656cc8f0a92328a035c05d00121ff40358c8f0a9615245a181ed194501ae02e86c3258e257c97e895b0d1a23fc5ab8967272e01ac40f81ab1bb52d5e00485f307862c9e49181d880d7269c02e80091de6394473c8923029a3a4c6ed8e1900d62b1e01c9542934f017400483bd07861fec4d38c8d107a10a463b49a780120ef41e187fb0ffa15249c2842712ff31fc41d8c8092cb1ebc28a805d00120ef41e187fb1d2a3aec4b284271cfa107463b8c810a9220ec63f49659d2a017400489650fde226c71149658ffa323c25681a91b9123fe038897a90cf01c474280092a7237bc02e88f511fe4bf4433895b2fa239244918dd080d70024032806f00d636ec6fe8923809612b49ca47b59dee3aec7028e388de70154a0645158dfe0024351805d10021ffc0ff84919486145211ec6f30d09017611e84751246117c24887b50a3a1bb402e451d8a3a11fc23d8eae8a3b373c23b8dc880bb08f423a892308be124402e87b500121a8c2de87ed0fce07fc3ff88010d0a1f8428e83bd07861fec3ac875b084e25946e18dc52d3e10745624491847a11d4491845f00ba1ed435187e10a3a20043ff87fb0ffa07fc6e68eab090a3af43ac8ec31d96207c24886cf0d0a1f9c3ad8b131d8a20147604491847a11d4491845f00ba1ed400487e10a3a373475584851d7a1d647618ecb103e124476183c907861ff417493e11d01248e3da897f001244c423a8659131a248a4bfc9450a8625142a383c3077a) (q (ReplayFast.packedGroup 6 0xb5e12d8ecd0d7607e434684310876017400488010bf21ffc2f985ed03fe4c0c37986851daa38a436987690b1248e4768423d80023af412d8ecd08763abc02e8009100217e43ff85f30bda07fc356821d26061a1435987eb1daa39b434683c3078e3a6c1bd83511e0e31b424d8dce82333abc0008ebd04b63b34346894500ba00240ff81191bda08ac76789232522258411e8ed30d5a0874ab28e6c847b3abc269877d0ff63252115c8010ff65e6208cc0011d7a096c7668eaf00ba0024028937d04520c5c3568ed304560cdc08c8e288457000475e800900a208a43568ed32a723b3c7578db3128a01743f887fb0ffa3a6c3be8c8d194a325424d85cf0b9a131426885c91b9e328464d8c9f0c5e068c2b594230b45044e74183bd0ff61ff408993b7071d0466346858910a24a4432e9114811f1bfc567406b80e6002409b9738800301ac4a2805d001220043fe80011d5e023c711889b0a2a3ac435c82d7023237a4a9c8eb30dca258c98b8e7d026a08ac37983370cd2125414682fd058614343a98eb4845739f41de83c30ff624d474a4119800239f405c8515001200040478e23113601540358eaf00ba04b408c833704560a3414d94a91d6508ae74a8eb71d621ae439093be811f01ac0008eaf128a01740048801077a17b43fd81ff02be023c75995390d521cf46f481cf051a39f41158eb1025a1fec75d8447047a06dc5e044478ffa06dc5e1423d907a4c64180408f80d6145438c8766800301ac4a2805d001220043ff81ff011e111c3518001099625946424001888e1a8c047800100d6017400481ff0fce057c40087ff0bda17dc2ca8ed3129215d4525823c891b109c4338ed6888f023c38c806b0ecd023e000806b00ba00241de83c30ff61ff40ff808f1d9e1aa4741822b1d9a1ae497785751da61fac361438f888a3b5a115c8010ffe1bb437f8a430d09023e000806b128a0174004808f04560e3c22388990d2e15d46438a4b08ca3b6436388fa88cb002440087ff03fe54e4354823d1bdd111e0af8009077a17b405c84cd039e32440b18bb8871f0004115805d000a44e41c788988457017400483bd07861fec3fe87eb0fce1e24002822b1d3e3bb42488e888457017400483bd07861fec3fe95391bce37ec2488de4811f01ac4a2805d00121db4004805d0a5e17342e58c8a800301ac4a2805d00120004047822b099a1db2115c08f001208ac000806b128a0174246800911362264223856908ca1734285446588ca374c4518ed888cb017400495391b7211946f7489980123b94a9c8df6888f15a4004889b113225fc22388fb2a721a5c772497f801217cc1e184af27da501c03981dc91f7017400484472a72374c744806500724f3c09992c491330174004848d89961db2047c22b00d612340478ecc891b08ac035848d00011db62e68c84891b15a447d8ecf0d72002444d8ed30d2e015402e85f307861b944b09291279e248c6e78ded091a04dc0ed446591324f52000c22b00d6017400084651b9e019401c876d1bda023c766913912ce4e5ca0c8e82811f4504351805d001207fc0474965948e08f23b6c009113601ac7698697128a017440083c90ffe0f0c3fd81ff2a723b3c741876d0d461df452a86850d9e1b2473682e91da20b2c62b49498ff632343bec8051dad1db622d84330ff63b3425886b9190e28fc6468c850dca1df438d923a88cb0004115806b1d060154004876d066e11923b6c06b128a23ec004889b00aa01742f983c30eda3b349f681d88edb3a6c76783bd07861fec35c876d12c64c5c246810f126b109420d8c8118f21c7c180448d8be60f0c2464923807e3bfa47dc00900ba0ef41e187fb0ffa1aa43798e830d873a6c76b8491884e111620e88670b9e31da047c8010ffe0ef41e187fb0ffa3b5c21388670b9e1242000c0090456000426584cd011e1b0c363953908891b1e351805d001220043ff81ff0d8e1a1436486e78a1a3b8a363c4af14851b0e02a800926da1a8c40087ff03fe111ca9c8dd31d1204cc2868ee30d921a1401689c301c205f2223cdf3088b1d541bac50d1be9023e26684cb00120174223808f190e111428586c31bde36e4032913912ce0dd491746c3801254e474f81ab1ba5142e00485f307865f5c0ec408f89961334223800911360154035845b00ba12c4285808f25e605f4b5a86c71bce37dc6f78de10d2e01bcaa3850d0d86378c0a68df48d8f0024a9c81370a1e3842047c00900aa17cc1e1808f091b026c039848c8d87143c6ee408f8012226c02a85ed011e19bc28482288a17015400484658bda125400781810a125ad2223c009113601ac22d805d0ff61bcc19b86a9092a3b946f985710962111c070800e800308ac035894508b6017400485ed190a32440009141066e12c424a800f0a12111a000c22b00d625140048a470ff6325402e8c851136015422d88010ffe07fc000878518c2173c64981e31772119436184b088cb173c6498a47011e14dc59c408f877a17b4047978301a20732000c22b001201ac4a287fb192a182402e889b0fe236d43638edd0d72000477295392a3237da000c68d0d721b944b0895f25224bf499280010a16141c232855322b64982363cea30012291c40087ff07860f1c0ff86a30d0a1b3c365837b1cea3bd41a88c6e8d871a8c11e422b80d625140048e290d8e) (ReplayFast.packedGroup 6 0x39bc3698edb05d205761658c4e8233012c004807909360282089c719000e019e295876680171cfcb4580078016000400385151d7d010e35986c90d961b3c7618ec71cd61c243b481f91091001e003800b04b63a140218edb00ba00241e483c3023239bc17482cb09263132021c1fb000d002e003800b0002017440087fd0d12019c0218eab1d6a05743698dc90ea60b0c06681fc8087019c00380430002044c5ab8dcc822705740fd8dd48087001c005800100ba002402181130fd63b143fd87fd1d9620146468ca50b9e1f942e488671d8e327c1cc87b918e9044e0008e9900ba00241de83c30ff61ff47408427088a3b2a021c067000e002c344805d0012010c3f581131dde00e421886890ff61ff41138e7303f21aec031956512c2257c948924b09261f94a9e928f191a323c778871b2085089e9f9834d06da3bc435b87690dc2257c9eb84930f82165c4cd411390021ff436987530586046402e86c1019b018c988404380ce001c00586890926044c24986df00ba00241e183c71d420334480804306f239347398c6d06a6311a066c6db0dae39cc6638ef080cf001c005868900ba002438486b500ce0334113823d1cfa370c73d843105ae068c71f87fd092616dc6478a3f118232249ec87b11d210b5e35a868900ba445211ec227019a01746e181190dba3992113c0011d010336000815d1d01019e0038067019a05760258079092e198a066c00700ce1ad4005868900ba03346e486e512be492c0ae81fd823239a20aec2cb25a5033600380670d6a002c344805d001225d40ae80cd1b724f0c6eb928100ba00242c48dbd0de6124c3a140cd80ba1a244ba873f0e3200243fd87fd0072505c4b0896312ce4a4498b93972a7a03340fe42258926153a0fec05d00120f241de82bd044e37dc2c48ddf066e12520aec00700160174344897500ce05746dc8de7034625c46f0415d80ba505c4af8977000e019c35a800b00120f241e1815d04461d1c24981fc84470b0c165903b1b8105763fe87fb00120174003800b282e258c98b8961252200e4a9e873f00ce259c9cb80cd819a04bc0ae41fd8e7e1d149cf82e9189905765a08b430e3e1d1417e40cd87920f0c08781392f9e022c176805f2076380a033c00b0e7e1a24000805d1d5625d46f5941712c2257c4b39291272e019c6e680392fb20574066810f0272022c02f8e0a82bb15a402e800927863b142c48e2509da067c72240cd80120ef41e18e99084a106c0978b3480cf002c344805d001254d403980770a79002e00080671d563b0400495391bd61d6c75f8e810eae3b0c0058dcd019a0a34025805d282e258c98b950d1c1601cc09d809a80170024a9c8deb0eb63afc740805d024a002ca0b87571d85032e98d97ce80171a3400495391bd600fc02e896112ce4a44437939703fa4f8c045828d0ad2002c03080cb1c8a06d40b196b31c49019e02e800910021ffc0ff843b04b6019c7588ed92a721aa46f7821d0d0a3a1401f8e6f0d661b4c76d82cb041637440258079092e0574afb420b824a018c9c697ce80cf019c0fdc49302274e7c42f406783f6019c1058e89022649fc0fe420b80ba00241058ee32a7203341158df51baa14fc2a38125166d082e02e8009282e258494881fd041600e401f8dd32aa237ca105c1fd0d1a017400493e3041608a411286690d5a3b942c48e2f066e124c4808e9f0e8608860d18e4a8417017400483bd0bda01540288e2f039e124c0b18bb683fb017400494a9045600c4a9f41fb80ba00241e483c303fe3acc75a8e7d0d52087473482e9059626246268063092e3722033c05d03fe019c44f86a9043a1e52089c68d00ba504474540678876017400488010bf217cc2f687fd03fe019c7458e890d524c0c74881131d25019e4af924b087620042fc85f30bda07fc0338ee30d5208749818e730e823bc2033c96125221a3421d805d001220041e485f90ffe0ef42f985ed0ff607fc03386d7260651cc3568221057a3b94aa88dd3279e15a4249857080cf258c98b895f24960a3400483c907861fec3fe811905d2019c73b82cb18b2315c17d883d1df10466249939e80cf0f241e182e900ba00243fe80671cf2044e40f8493191d019e3fe82cb25a63164626881f092e376a003c00100ba002440083c90bf21ffc2f983c30bda1ff40ff8ebd1d5e10ec12d8ecd0232001c76786a928e608749818e830d661b4c73682e91daa3b44165941718b231344af84672496314c3dc8236800f000475e825b0e321d8408c80011d7a1b4c12d8ecd000e08f4146805d0012194c4af8e8300ce1aec736903b029a0b0c706811d2769019e74d81131d363b347698eaf0d1a10c43fd8ed50ed2019c9f98e6d03f225ec1a8884925061c6c63a406787860f1c1bd837d010a506a003c0011d7a096c766823d1da604641468eaf0d1a36cc02e80090fe2088c73693f3010a082c1a6836d1c8e3b543b486b7000e3b440a68e831c1a019c370895f12ce4f5c9cb87c10b2e4b0424d8ac71b9d001e35b87690d1a10c4384951f26fe25844af88251046223494893d927ae4f7439181fb000e07f43e084c509a2201c1da93e28447000475e825b1d9a08f47698119051a3abc346805d05ae088c1c784471da21c24a8f8961111a1df43914447887617cc0ff927317110e3e12d8ecd0d761a3402e897d1c51)))) (q (q (ReplayFast.packedGroup 6 0x391c32c9305091e373c75e8baf006a548c0458597021e0452003c0070002129c000845f000e002488883c9077a4ef40514007800e00043578009001600fc379804300b211a4000886d0d6601740048ec11d7e3894a9c86c90d9e00d46f58e811d86023c73540598086002400086af007e1bcc89883390016001c43686b322220a3421c805d10021ffc02c8ec11d8a3894a9c868b006a37ac07e8e8100be1b8c735896326524c5c76182fd2a1a066c1618e0b1c8a0daca58405983fe0004357821d008600fc02c85931cc90166000886d001244c402181ff0d5e087407e85f3087217b440085f9260600fc19c800b000e1acc02e80630232022c9cb8967168d010e00480010016001c888828d10da01746e98dcd2a72096c3698db91b8637446ea812d04464ed201fc00b000221b43578439001220042fc85f3078617b41e381ff007e37346e2821d26061b4c6e0837b1bb20d44132403f801600240009111051a21b4357843900ba20043ff80fd007e1b3c36d93291d7e3a0474c8ec30e424b7201fc0fd001600240009111051a21b401f84691d7e3a0473586c900c64c3c761403f81fa002c003800110da1acc02e8009007e54e40218deb1d023a6473580330416018c9c882cb1d8e1b4476140438dbe03f4000886d0d660024888828d0d5e016421c805d100217e42f983c30bda0f1c0ff93030da60dec02180cd00ce39ec750808f1ccd019e21c80671cca39cc32993b512c60b3498b8e030602068c0d4975b1c7a1ba470d406780c64e44748930f1de100fe004800122220a344368ec11d1239c43698063261e3b8a005c06701fa0194000886d007e200421c87ff0d5e4ca4367800700ba0024005850d1dc654e481b8df480cf200400084390ffe1abc035803f800221b403380070012444406586c91db21cdc01f845e8197001c0008009222214347718edb0dfe1cdc22f40678196019c003800900ba019443280fd011600cc1ba95390dcd03f600380090266049c74495391bc9032e36f8007000221b4004805d0da2032c03280fd1ce23994a9c8133019a4e2a07ec0090002019443686d108b6001c02e811902263a2474895392722379473d8127264e03f2089c05d0266044cbe741198dbe0004357805d001200d40669539014e38bc9c886f31d3d044e02e8864819b0004357805d001200cc78686f30085032e000886d0da21cfc21980070d660024898831722220a34357805d0fe2374c6d58dc31b823764a9c81f900e236e49c8812d1b8a0ce43798dd71b7a1da4a79868b05fe25844af82c526724f6497e878b0f1a4cc4304856f0b3a141c3fc893c80d74ca4033c50d1ba9010e6f78de31bf25eac6f340078002001c38c85cd103221ca01fc5cd10e5002e2868eda800f000432c85cb00020ef432c858b001244c41e385f90e3214ac22f97b9068a44442f6850101ca0e7c43d40018002001c36d8085096e4e7a003c00b0002096c01f800700ba010c34480671cfa39a403180cd13160b0c5c48eb480cf001c005805d007e000412d804305be4a444b0879480873ac47428e6f00721a4c265813301964bfa005c00104b600fc003805d00863acc76c80390d1a002c7388e8900bf1aec0998e128017010c0ff87ff1002000421d800b1dc61b4c34286ad1dca00fc759803904b63b64003805d001205347448e110266017c045939712ce019a005c0430002096c00540438086000412d843b007e001c295894500ba00243ff81ff2a721aa41159473043a1b4c03584cd1bde37d46f28de30d1a5502035c1ff00021aa410e825b007e017475881fd1cfa39a4031898880870004003852b128a00241e483c303fe010c75981fd0d521cfc10e8e7d05d2057473440438086000412d843b007e001c295894500ba1ffc0ff803900d63b64354822b28e6119410e8e850d661b4c7378edb011f0b2c105406b807e00e4000800700ba1a3497b929112c201aca08822680d71a3402e806b120a39c2035c001007e01740ff821d0d5a3b94033d4f3014e1f941bb82211d3d010e003852b128a01740048c84800300fc04380070a562514000805d00123aac02184b100ce3b04a9c8deb099a3212033c0011d56010c003852b007e021c258894500ba00242658c84808700fc0008eab0072001c295894500ba07fc35181131d821a4c26592ff11f2233c021828d27ba023c761404380023aac00381131d82132c01f803900ba1a4c97f88f524961a8c218800910021ffc0ff82d126da006c34286cb0d9e010c7638e6b1d8a4f4c19c8e98807f001c2958945000201741e483bd03fe00fc351825b1d56373407581131d820af4265808f1d8601ac033408f90021ffc364808f0d09044e000825b1d561a8c003852b128a017400488010ffe1ff40ff95390eaa37ac76184cd1d96023c34286cb0dde545c763403f822600fa033c5131c1500fe00080071d7e019c0008eab0d1a001c295894500ba0024a9c822b1bd63a04146803f099a06e447c929110e225840678e0b02320534a088ec282331baca8c4113800e002408981fb0232374c6e49539044e36e435a9518844f10ec003800910021ffc0ff95390d521a1435986d32a3237d20fec43b10021ffc0ff8eb31d6a1aa4369868483f7044c21d80070a562514004880107921ffc1e181ff1db23ac4a9c86a91bde08743428e85099a) (q (ReplayFast.packedGroup 6 0x5b74550840f0a2607341dd86c1242a20ac53c810725591b063518697160e26a44cc94890b262b9a289ca69160e19f4337843b005a008c00d80290172038c571873d0c1a12d42659489132e267c4d28911242a20ac26d8a790a1a144c083904e8d5f187c3568b0d2eaa29a433e867724c60f0c0ed810714f21d4c3a282f31d151ab63fe96528d4707ac4f346978cc60c5c1f9802d2e6d1a4e39a948a8d131ccca45466383c2289a2dec62507e6522ca4985bc8cbb1ea40bd85948cb70fc439a88148cab5ba456a465387e24ffa2fac547076b18841da45e5a91616f639a95788b3b105c17744d189a25ecc7b44571805a006c1f785708b2710f421c86230a8e162607184fc8ae30384baa8181038d14f6016801b02f5145e39a94b28a175b1c191420b814a0e8c528409b94a2026c51381610a7a2a4204dc15f0cfa19bc21c81a52986026c579816715220facac181c70bce17b431196790a2e0384105850b0e7a132c7bc85751f3d145e04d8af302ce2a441f589e703d62afc1cf93488a17057c04d8af302ce2a44ac185ed0bce59e431183eb038e530c0d381a50cfa19bc070873d0996082c3f58f6a8417057ca61809b15e6059c54895830bda179cb3c83eb038e038426586230cde19f439e81a7087604f452881370742412c8e6850f2389026e0af94c3160e069c04d86df087610e421f861f27d6173428b81cb0b2a2b543f589e707ca1344105813722765a5a04dc09b02ce1624579409b8ae2008c285801b0136279c548924103d62afa2c4c5710036008c28585cd013915c6528815f0ae22a440b08167144e2bcc30f9321157e0e3421f84390c3e165433e866f2986141cbaa8ae70e7a132c3f587e723a515c628580990b122afc1ce853d15aa057cac8949527ce2bcc57384430ae11626285809915aa057c0f08a2707d61624573959115e6110c1d081c70ae32b9c0af867d0cde10e407094c30e7a132c0d391b88a17142c51381611522294429eca2703c2490455f450b82be19f4337857113ce069429e8af302ce2a441f5858915ce142c31281a7038e0384265873d1f321fb47b5450b82be14f457981670a15162631180e3039d14f60d2815f087e10e430f8595034e14f22b8ca51087215c4579816715220e840d281a70a7a3d8c2ba8f6e8ae3057c21d8439087e187c2e685c50b2a2b5457d87e7011211747c1453d8fce1fac7b4451782be07ac0e583e5157d14561f981ce8a17560c54845078c4652fa268d19d0902121c8d941898a96062225bc4172b5d12363fd862524c511a61848391080a0de2232c67d0cde006c01484b708d211940db848d01ea1cf481381e309972c1c38f8a6888cb289c516846513ea1316316852f0ba911a625b867d0cde11a451684650e7a27d438f90c888d312340f18468896f2b9c0f18a1488cb1234b6c8465144d12360f181e12db22afa234ca69003600a457380f501923f12233c6ff0ecd11960f78a088013498c21c8ebb00020ef41e3802d003600242b4857508ca38e40c083430002398421d8ecb087211a475d400988723aec34b80011cc210ec765802d003610fc23385950b9a12340bd849100122a1c948831d12c23a9c3f693711dc1124621d8ecb08723aec1de8023003611dc2de8ed70a2e0272246c0011cc20ef41e38317068611a63f688971dc1119e00083bd078e119454483430742292a232c0011cc200b400d83170642060471c4447887a10fc77b85fa888b245c4404425a5ce192a1dac43d087253321c7c1e114410dde4f781e51465089e30b87fb044d0dd651681e515890da630c80fc867f20f456c43398a922a9c2a689d70a862b3c00d802901e2298494280c31fd6107c7fb431f896a5eb217dc40920810b7e8cf911d053a3fba16bc29509710b461e082b6858b101c9854265883e10848bf425b8d2a3e9a0b4c29702d108f634489630dc508de5558443156108ae41d8a58844f10f421f863b0bf5082e21d84390415088e30a94f48443121cb23421d8cfa19dc33786812b92582c548420ba39246fc23c91d883fb1844a29953283f7104c0ec4189887610e4a84415d896a514a0a6c417025b0f842154119810e12c2089c88b0bc903f63fe863924c503362fa965e81971d6c15d409f86d250ca047c70d0e220bb2035c7f70cb61c92033c351059608da031c16702c22eea02ecc6302c62ec202cc077280d010e1f291fa807f4644bd8403587ca55da005c4cd0311002602293e2800f185c04f40018012000489883bd078e002c003849f0ca9001e28a80071d9a001c01f8ed30d1600d201fc00b000e000400483bd07861fec3fe858b0cb2173c24640358016001c74d800110da0024898911100ba0ef41e3877b068a0c7c2c68ebd0cb221cc01a8ed10daa1b4473688ff1da900d636f873f2bd1002e003800110da1acc004913100ba0ce401f80431da61a2c3708043000e0024000913106723b4c01f886d00161b6476a868b0ed21b6c75e86af0de638a418b805d12c2259c99c93970f1a15a49828dcf1d0600d4032940e80870cfc000403f800221b400586cf000e002488888631d99002e003800100124444431800b0fda3b32005c7e5000e0024000911110c63b5489883391da61da473686af0de638a4741886d0d660c5c02e868b120a25844af89672672492c97e93970f1a4b849cd85691c1a) (ReplayFast.packedGroup 6 0x1a8c33e8677005220fc16284090ea6041c36342c58d4600b430286df03130fcc365402983ce062435780290bea104c29e851280531a8c33e86770ea6010c0f3822b0d4619f433b801b005207bc36f84090ea6144c08385f3028a051c07a83e3058906260c4848d0e8f07bc36f448d881225ca0c4c1e7091a37fc0f781890a7b1c2421f862f03ce192c31f853c8d87584418c4189831237fc3614237846e2a9a384c1e704561c2433b867d0d461d4c083841303de1b1c0e046818a5e1a02384c1e70a6e14bc4ed46818a662b3a21fc1ef0d46078c21f43b5a39646d423c91c084571a8c11583b503de2b32115c62f076a079c3ab8681045614ac39f870929e21db41fe8401152d1c2631783b503ce1d5c340822b0a56192c29ec7f50e7e252c4a689a5122e20ac41383ad07fa2aac55b84b52abe147a1dac3b507c214f2340c6af2916062229ec6a30cfa19dc8fd875289cf2684a3544658c5e209a1dac1ef076910fe5668dff14650ed60f183b513fe119454043b583ce0ed4115852b0d46190c016801b0a7a10fc0bd8465158a2aac566862f0baa297cbaa85cd0a9d119635184e6887f1abc32184650a5610e421f861f0b2a17143bd9321158a53bc1ec89a1101514f61da822b0cde00b400d86810f5a060429e8a1b1bfe2ac229ec16721961e145628dff14590ed6115875729165b2c29e81e3143627fc50481672e5a5f2450187eb0712426a115c7570d4608ac302948b0dbe20fc1da46df83c628222fac6a30cfa19dc3a9451b93a620fc4f7422b8d4619f433b87532d621a8c33e86770ea6101c94b851b0dbd079e35181e704561d5c38485f50c0a4d1c52a45f5a91617d2384c6a3100620ec302934714b1146e41d83b583c628ca115c51b076a08ac36fc1e3145908ae35186df0456079a36fc6a3076a079c9a386048a371a8c1da81e70c0a139e33e86770417010c3a941e783ce130c351867d0cee10ec21e843904161b7c31187892f0213f48f9920d24461c2435c868d0e8e0254a9c84e700723e5c12c875322ea0b0c28d47898416164c0f386a30e7e19f433b87570ea6522c02181ed13d6274c4f786030c5a1df61fe876d884a20aa105c5f504151c8e7bf87231f15082e0f1820a8e8f1a3402284e6841728b430186a3146618bc0f3874704161c6439b89f507ba268440647478a8e1baa105c43d087213ec27f820b01ca1baa105c5e70d4619f433b87471cb1079e351867d0cee10f421c852b041613ecbc085e703ce1d1e3a98743820e50fa289c10703b5079ebcf81e70a25082e0f187550e6e1c6429583b50d461cfc33e8677087600b421c820b0b1228cc51689f50ea618bc41d860307ba041c2098533101a283c4cb84b1134a20ac1fe8a0903aa0bec3a1420b83c614ac1da86a30a2637fc10586058c0a2c4c4208acc8c0b20fc41d8ac4841714ac1da87190e6e078c2898dff0416181430187471019082e0f185131bfe1a8c4cb89a5041614dc4f7420b8e7e18bc41583fd04151d1e1e983dd14bd1d0e05291fb2c560eec1b582e68e83041c47e4725817205122c4c43d08721622391c4791f391c86a6d858f29851c460ef89d28e1310ec21c91f3241a11e491142c5858a454472d430791b60c1a379c00107920ef415c45898c461622375c1ed2f3d1b9e083913a8dcb2adc22e8aa68dc312047ba46df887a10e43ac87552f011976016801b087210fc30e879b0cb91b7622e844323cd1b3e48889508d975844b9b46c988ba147a2fac5f50e76480a363d297003600a4b6b97768d87180c3008ac50bea2aaa360d56726d606ea357c6030c022baa356c7e52acd198e1f294028cab1e1485e46058a6e27aa289c537137d082e29b89d2838314bc55541898c0a180450a409b8136082c55f409b8a262a4404d81e12c22289a04dc663003600b401480230a262a441f581eb13ce5d8c5718b072b222bcc30483d30382026c356880b133a24a40c486548d5b106435641c183822c1c3bd81e129b6289a0e0c41903821ab6b4b86a3805a008c34bc6410997105cba081d88383200c2898a910cfa19bc0168023003610e401481c1083607ac0f089e7144e0facac8976315e62b8c0c48ad508861744a7886970e7a132c8dc83a114a11a5e2898a9107d619dc011850901c217b40e395d324b64a9ca728a50843b110c84041c18d2e0f4c4018513152210ec011801b087207ac0f089e7144e0facac88af30c125d8c35181c10d5a0a343578ad50ba253c455083f90716108c4778999101a1c6410e80a1007d1abe0f589e70313062452846ad803600b4014802303d6279c0f08a270a262a441f5976315c6564457986090d2e200c3f9809b0cfa19bc21c8a690e7a132ca448997133a267c49489110d5a2b547439193096a15ac47386310b922bea356c43b0872110c8fa857923c211f4b3841c1803600b4014802315c6026c33e866f0382038439e84cb21111a8e00d802d0052008c0f589e703c2289c2898a9107d65d8c57183d31006142435681cd14d2132c58680b929120ff44cf89a3115a23c4b5494cf084609dc53c838b14a2041c2378aa08d2f1c0452845138cc61a5c5838317013619f4337802d0046006c34080290d46144c57987ad0f0a06042b885070e7a2b8c26590c48a271a8cbaa8a690c3e1a5c5838419071a1ab4586969707fa1abc314863f15f6))) (q (ReplayFast.packedGroup 6 0x5c7c92e44278002398418e87dd1ded0dde0048ee106a612ec76586b9000239847538e93077a0f1c3ee8375112e0d0c76b8ebb08fa013454187672aea49721a9cee10002398475383bd0786109c1e38ef90fde4e7475d837706a60df421c88971d961b6cbe044398002398418b831b1c7201242c7935886a74e7475d80011cc23a4c1e487ff077a1fec21d8e390092163c21c83170f5a060435281531dda0ae4728829706a60e346594439800210e4730443b8002398418d8439912e4e7c76543779df200047308ea7077a0f0c1e38e7904da0dec1a894071c720d0418d8c5a86eb0004730868f206a000473088c325ea37ec71c813d27e10cfe0008c490fc24d3a183c04925f108ee0008e610d1e1ffc3fe84bb1d9601c42868ef30da208ecaa3834d2e3a394215fcebb1dda000473083c90bf20ef42f68dfb057e140c14e976c844f055c93281e7876e072a0f2c009057a0ae405692b081fb0f141dd834081bf0a54a9840d58012035406f409b8012036c9334063a0c23c8c0cc8f3880bb018c02e402d80121aa4a90402983ee1a6c02294748047520ca61401b9252243a004c0090ae2026a004c1e5001200a421d802d003610e4113843f0c9e193401180fd24c60f1c1de80010b9e172c19f83070fce1fb41a18181039612441bb81e7107a0dd2248c009005210fc327864d24c60ef400d802d044e079407e85cb0876008c21c85cf067e0c1c3f383c700021fb41a1818103961c44504443f8f160024014863b24c610fc0f08710867f00a456e833f154d07962b8809b03ca186400485890c76498c2e7849113ad16262b8809b03ca18640f5863b24c6173c2b8809b03ca18640148491154d0796014858903ca07ac50441e5801200a40f287108b13002401481e713a515c600480292f4914e61f887350edd0e3e4d29214846f041c209929e84471c64a45420b882640920e0c63f0e8500261c780090136088c1058589038211d43518029005a164c36186811b1e18145588acd155608dc317864b0a7225341f780e10ae2243449381c702be15e42bf85df0ef6135438c92991479181600481ef013516263518029005a18143618a09107e28ca105c00901361a8c01485890c0a1c8410545898012026c35181c10b8a19dc1c797550e42164c0f78539805214e21c7c0090e8e026a111c009013606d43a3420b8d4600a432e86048013162400481e1087d0026337820b0b12070400480f70c76431c2e3843b24c60e3c1e1936508ba389476182231bd606dc519874513f119be31d81c10b9600b400d861924aa498c1e19365044704e409b82228b13089c31d81c10b9611d4014867d0cde00b400d8439158a162430c944324aa498c52f80e3155608dc39e871f1d6516262e58029156218ec2e384750876082c50481630b1208dc30a92630dca38922c4c475005210ec21c86e5213913f631c8830838300a427e809b0d461d1c3ca862d0b1207043d885e70bfa18943028743084a00a40f78acd242a29b23d8c747005a006c28487b12986584442347b180521d1c2c481c10d4618b430281ef1556297c2ea8ac48b1315042c44795805207bc55344fd805219f4337802d0036173c2e58aa703c2431c31d8227141e10fc537944324aa498c53080e305e613f439e8e88844710ec21c8222838300a40f781c08f1717b42f986508e8f00a43a3478981721df61ef81bc8e13190421746eba092459c8d84029adb200a236fc0e1056d0da62a5851c805300a46ff83690dd6026a365c83b291100a601485470cfa19bc20489730e7a002405287ed0ebd1b1e1d194848d5f0d9c1e540238046006c256809c8cef18bc3158b008a3b1bfc3b2451b88061d1407d929a89fb2b3c530871f15b10da61b4864f005110fe32786190c2a1abc50a443d88fa12247b943698d8e00a2111c51d1d7a37342428eaa841700b400d85cb02f900a6004853d0ec9002633e86770052026c1118369041600a404d82230c3213f40048650867349dca444009801200a404d82230c3213f49318549087a2a9a004c0290136088c30c84fd24c600041e483bd087e146c41e80090ca21fac2a48757087a0ae419c451b844600a404d83690a3607ac4f744fd805218ec04d44478c12154c0b39478887f088c014809b005a172c36180290136173c31d8ad90052026c111861924c6194421ec029013610ec011801b08721d642a6809d060d08ae20781d8801300242234223845600a404d854304461cdc21c843d0c2a13f472c80fd0a3508ae115843f0052026c32786c78c9a498c1e183bd085510fe115867d0cee10fca0f973b0ea510fe21f822b0cfa19bc39e853d0ecd1abe21d84390b9e171c2e58a0f1442286c22185f588ba14b48ee453d8fda029221fc22b0cfa19dc1f391fb28061d4a115c029013608ac21f8a150c22089c575443f845600a404d860d0c1e089c516422b84562824388822b155600a404d854d0a3612d4014809b0c7228240d794c527762b1430987f31562105cab381d90f5e06142dc8ab70c62154ca11925e845708ac21f851b8052026c33e8677218e1d4a289c001056d10fe014809b0c7200b401184ca858b0b1420f841b23550b168e88421230508ae0f581e783c226fa014c1e7005208ac39f86a3087e1c240f6862f13b6146c4e986010ef908ae0148dff0dd500a621f822b03ce) (q (ReplayFast.packedGroup 6 0x19c49f7818103fe24040b38903011226ec4e089050356078484983a3139d2416240847b214206ac3f6909092073c9c7928f1d08f23cac3f687e71e460c7479849019392077c4fd48ff91fe240485684852139240623d847f213d23fe7938f2508ee3ca247ec5cb0d0600ac2e385670c2e1fec31d848d0bf62ab447e81eb13b923f633f802710f6130247dc7012dc523e61ab882c91eb1fec1f9926c91cb0c14b7c48378f921f0c21d96ca8e2f1c9c47288370bce17c494983bb0e2d23961db83c1252617ac38b48db8cde4b7a467c67d2275230e06180c117b106a64618f3f21be06a483348c391863ca40d19094918706740cd8f6691830bb4b4a867c9147007400980ee913f1f4cba3489b861251da44cc2592c45225e3f9860911c5224626b85df0af121ee31d879690e3104c9b2486f8c6214d422e852690db104c08381d4896f190425b486588260022431c2f32601217e303844309b9045608a946a90a3076cb20865c9093009400f8728908f58ac00b92f8853f0a7cb87402d85020b9c935802d056d20d622e85a2906718e4bee48278c7623ca412c38f11d918f631e8830801318ec9b2800903b1208e38c94b290370aac15883ca9033205c2f3883524da1812405c0ad009e0022403c1db0ff30edc0e647f78c2e18ec1f981cb03a653ec9b281d9015a00223f8c7cd2ae51f5603f92b48f831c34369828e8f634894b6583b9076e4ba4419874d08751e9e3fe841724c91e7e2a9862b0b451e5e30a85450ca1019e35e80668f2b04e49a9445980a613e422c86ab10351c3e38780b1098100260048890806b002401a476f8012575a3a3c00922ad1d06004979c8e530024bc1471d80125f12388c0092b61081600482048deb0024ae246e980125d72372c0092ea11b8e00495dc8db700243cf46bf80125a22351c0092b191a6e00495c08d0b0024af64681801248ca33ec0092b9d048600481208cef0024aae466f80121f5232ec0092aed181600493de8bf30024aba45d7801254821b0c00906c1164e004955a8b130024a394571801255f2279c0092b11124600494f8887f0024a6c443b80121e9a21cc0090e51109e004879686ef002495043758012519a1a7c0090dd10cfe00486f485ff0024a1c42bf80124cda15ac00926510a3e0048684805f0024017427b8c7a1f2c4184269872a4b5a11ac6b7046909562c682b48477495c5bd81df180d083e0268452839f09541be824c822b0e3c4cb40df80125dccb1b40cf809201d40a981970b820602030c07704c2501a01ec27b0e3a175c46f403782664b92005c061039e1f9401e8ecb0d7200047308ef90016376c24080371ca2256c4818967205500de01e8ecb0016376c24080011cc21a3c0678e7926e2120403280011cc200dc35c895f12ce492c97e939725a6548c045859701f6043c08a8e18819f00f476581cf06d63a4c24080011cc21a3c9b884810002398403288e51bf600dc35c896112be259c96192fd272e254ca91808b051a0a5c2cb810f02663bb4ad5962709e63b5a005cef9039e0f241e180cf00ea002c12e836b01461d04ad1400b807a3b2c73c807100ea073c35c80011cc21a3c74980df13163bcc1078ebb00163b5c1a98757057d083e03a80011cc21a3c9ce8ef729e60a3c4b08153258609a471c40df9cf201d401e8ecb0d720004730847908fa3aec76b804d273a546c1a992f91dda37ec087813b053a386416482fe819f3be401e8ecb000239841e483bd0be60f0c1e385f71ca216fc2cf80cf1cf20e0c4ae835708f211f475d8ed72a363a4c15c8eed052e32da067c03d1d96073c12e80771912028423c804d1d7500f60e7803d0fda3b8201ec1cf007a38e413492c312c20cfc77c86b700023984022c68f0dc500f60008e61008a097c2c686690d4e397477684c301be37ec01e829d041e444c4498e1910e2033c74940df808a163472e825f0cd2037c2788ed7091208ea06fc5f30786037c0ec4269800239842b287eb1ded037e022833f1df2073c0008e612f8219a43f5825f1dee38e4a7992c90ac9011602280df12e2394206fc5f30786586a022c04500c30d3c770404584d2376c76b8e930266037c0008e611d761a6c022833f1df21adc02f92c71cf2259c4cd93970b6e022c0308e5084d3037c75d833f1df209a477086b706ea3b5c749800b800239842f983c3001637ec81681da86eb01e40008e6110960d4c7798dfb0d7e3a4a06fcebb000239841a78ee1090e120c6ed8ed700f2212c77983531bf60a6436d8e791d260b2c09480de86a704f4b19434f8fda073a134cebb039e000473083bd0bda0f1c2fb807904d2501c3f38e3906923bdc2ca9548867f17cc1e1977884770a646ed41cf839e376c0d58ea6839f3a9c1e485f307860f1c2fb8e93039e01cc03b807900ea38641738e791d9639441bc82c9069e0cfc77c85bf0b3e33820e7c0011d4e0ef41e185ed078e17dc11d837506a61f843f3837b06fa0d0caa78261272a501c0238e390b2a073c02e43758002398418e87e71ded0d4e11d80011d4e0ef42f683c70bee1f9c77b834306a6501c4bc8e391d7616549fc435380121f8477c8801078e17dc13086f514f639e211dc009000239847538e930ffe0ef43fe83c71dc20d4c25d8ecb0d72109c1bb87dd06ea225c1a18ed71d7611f411d804d150639e4b2887670fb2) (ReplayFast.packedGroup 6 0x1f02372c01910c9002600c80088dc7006446746db803221420f2c01903c9026e00c809a81ab006406a4035803200d235fc0190edd1a8e00c8f108d3700643a0469780321c72342c0192b491a0600c86e48cfb0064371467780321b6a337c0190d7d197600c86a28cab006434d460580321a122fcc0190d01179600c867c8b13006433b4571803219ba279c0190cb9124600c8604887f00642fc443b8032162221cc0190ae1109e00c84f286ef00642484375803210fa1a7c01908750cfe00c843885ff0064213428f80320dda114c01906e9080e00c834e8403006419f41ff80320bfa0fac019051d00be00c802e82f7206c114406d80da4f2201ec5e703b100ae31096d4804315340a34019840605ec0ff802b0dbe008432a801912a600f450b93b2807b190c4ad820115822b2447d838507420e6c53e8a93060a23d4a278ab30b8a2ab2015c0190042254c32181f48043195400c817b0bca254c010802b157600f434b895a807b254c10181ff007a1b7c0fa465582f600ac0c4417b920605ec00c45e58bca23ea013c63b09950066511863b0032009c4e084cb8c2e51ea00cca1112f225cc51d8a3507a2288c529865500320fac26581d303d6295c05c89c1107a28724b9ca3514765cfc17989c112e628da50ec9732ec628dc5228279143925e65088a3b144625e432a944303d62702508ca111447240c51d81ef149928861f5976285830b040e34a1d8e3e4ddca444a1b87ba522438f937492b7256c5844a17804200acba044e78c06139a50ac63b0ce256ba508d2310031283e31d85430ca11d1e209874692b7256c564883b1581282e10b957e941320fc5d6421f8eca1c343b34205843e0812502c10b021200bc35f970a94071c044ffc273009609b24fdd7a9063127d603d89f48caf0134253865693f319a422a49f5821a0744bd0425b84b60a5ca9749f18f8e0c441be49ef80264ad226cc71f09b127ae1f997a28ff3075c0ea85e70ff1279e12e80a093c7005c009819693bb012c32b49db9786078c6514837a26213fa3d8c8370f361ec24ebc5472fa91a8e1ca86a29037000440d47a78c821e9a110c483044123d61c496dc9097012486947f791ea1fda424c01710910186257806080b3097402c412187820482387c4eb0e1d125e24b884a93ab000471d49d387fe494a4e7c1f92ccd1a16073868493935904ae649c3ab56589a351c40d0d451bf631986fc937f5dbcac5474187d61d0234ec69d2e1926ee1ef94b6937318c4afa42d988060b624d3c403248d2686ac8978c866b000419a4405880a5b3a090c3c90241262e18887789313102c1774983a7620d3c89d41f583ea273c0f68aba92f30fc44bc497f81ca5812166c2cd20b60b248be47478ff65c0a36fc3ef0dbd17961d08018804f1d1c344874707e6189408780270bc925f61c383052e5525e639a979a8e8f240c3a3973d021e07c48f449658ace25523c1c5811fad1dfe3ab82ea8e8f48a400c46dd8f061dfc3334683881e59a233fc3490fd60d0232ac1e10ca919e631d81d88ce318e4a644655945210644b2865510f6284433f86790ce2008434184cb0b9e172c5178a0b0e8e171c50b883d143a11c436e497788ba479a4b2c1eb137508264cc95e4840300f4481817b840205ec32a403d807a08061d088fa807b25e4481817b12ca536c100803d03de2a32100c1ef160500f60fa803d11f507d60f581ef13c500f63f9820103ea07fc1c2839b03de29944dc8a9d07f20c144b9897714ea108c13c88ed11de237c4cc81b103663a347318e53007a1e0c3bf82092ccd25ee182944e92f31fac47d497794ca0bcc53a4975830a168a4b9c2010406104c4914965879e0f4452d495b908220fc58745158c4a14524a9c3a311f5240e2048902859b1cfc37582cd05964112444c8892219240e21583e10032240a491c10705cd240e05283a307ca29340f189f091fb44cc8c3829520011b1e2a381488cab19540f781e31409195651181e115750066338801900561a0c0ff88fd02f6172c3d681811246173c36393ef1206195451c490382f6172c49181ff0d8e292232ac16712a629044818089090a2704529854d0ca9240e33c802103fe171c238890292a7429c3c28a529247006401093470b9e0282480c1a71e3505ee491817b003200ac2e581810b9e171c4a989011391254e30c81cb07de008433c84710ce200649f7802b24aa009c4a989dd013a275407881670a8623fa4a9c61903960ef4341802b0ace19fc01385070c7625524a8c71f29bd240631d890092930bcc412417b924623f433c867100320084015868302f625244a889530b9e15342e585c70f5a4fbc238896502c20784551895b15592596338801927de282c50b816712b71e1485990a708ee42f24a9cac103c228a24a8c9cf03c226ea4a4ca7d03c227ea480c6190b8e006401586830b9619440c08567120224d61de81ca9247043c31d8935124525160ec8413021924d630c85c7003200ac34185cb0ca2060492a856703960ef41f792eb0bf5248e0f581df1409132e010802b0c76132a412c825260114762a4851c920b1ee447248fd8b96171c47e86830056159c30b87fb1209240633f80271201241633f80272ad22406326946e91fb172c2e7802b063223f44ea81df141523f601585cb0632173c00c8021013a23f433c85c708e2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x281629f8a04947b0b3c38c873329be2c12502c2cf149e10c40f5813103562af41d191b48f3f20cc2b48597059e10c42198a05147a3aa42e8849b0f3e371a51ec5690b2e0b3c2e88833140a10cc509879f8bfe10c421b8433033e069451c879e9427123c2538dca940b17fc4f9c6330fea10c421b854594ca28ec492854493731c644e880e12916297438f8ac292b7102401e9320927f249ca414833859e122c5188b0b03de37fc565460ba27603e421984350c5614a22a2c1990af1137e29b852f13a2141c554448b81ee1cfcab387af086e10cc21a86310b4224dc42c91170a510b3e24585c7059e137c2a28aff143e20cc20587e52931137e49f8a3d0c1610c421b8a3709bd24fe0b18a3c89bf15142e3848b059e2bfc26f873f127e24642198435222e148a2a2c93f091628f4219843529761514bed42cf947a256c16781af0c16122cbed818514c10b3e4ad8633059e28142e78a0d091610d44f994bb10f624dc07c89bd10b226e2167ca69091629bc5398a1314d2256c31982cf121624c44f9c48b086e10cc52f42cf927e122c218843509aa135c38c871f01720b3c4f983e3225a5b5a539c48b1bfe28aa537c95b0916001c3bd8633147a10c421b84330aee24944988a5f94be168a534ca3d0c0e122c5348a139bfe284a534c5fd141d256e2e3895b143e28166ff848a92b71fd449f848b147a171c2198435035e182c31a8a111232148428f80f90e7e1d145398407255e47ea49fc52b127e17f4ab4493f8a56173c4ad8a0515b655a42e385cf15a218cc30c893f141928162e385cf12b62b44295848b287a20cc9dd8ad70f5e18643f98a0d035e18c4426495b8a56256cab4493f947a1fd42188437086a06bc49f89291459256e50286190c2a256c30b848b14d218c42968aed15d220cc3f987af109929a62e3852d15c1281630c861512b618d43fa848b147a10c421b8435127e24a42bc8a0514bf0614bed4a05947a171c5308163143d256e0d7852d1425241e2e98ac28a8b061407c94e88917241c2e38ab514be281c0d78a3d0c16058c21884370af2249421a848b15861fcc31888e68917241c2e38ab514be281c0d78a3d0c16058c21885cf154a10dc2bc892514ca2b2c49589090ad25314295848b13a21fc49148a050a8a2a5453f800f12b60e248484a65886e10d43fa863311cd297e51e89070b9e2a942188437036a29a45328933126e249c48485790c0e182456185d314be122a532c5c7120e2ad45378acb0c6610dc21985a3030a061c31d8a6494df29a451e85c7120e2ad421884370866105c9d987f7030a2b0c3048579124a24c4536c6310b4529a630c8a3d120e057c0b3958314fd28f64838a690b9628f2426c4370866213251ec5c714da2bdca1e8af50fe629bc50c8a3d035e2bbc3f88a9b030e18c451d4a6f94da0f942e58af71066102c3f2842894db241c5348a6d1bfe172c50c4a6d94da06bc3fa85c70b962bbc31997db091a061451e8a3a94db241c534c5cb155d29961158a9494c31fd43198a3a93d32ba4a4a89e894bf241c2e785351549296e4928578945f28bc49e4a598172135a51dc437086628ea529c0ff051e141a483ca53146a290c48381e11425295e3c7843894ab5d8c52083eb1515294e4838a3503d62762528c46b256a19a40098454948b14ec24546e587de4a9406b81cb01ce1b92520c431086e51ac3c29308920f290448381e11462186431d865103d615344f64a418c72292c52081eb09962912520ca4b0b8e29043f9860d14a2078450f4a518c72528452585c70b9e559c3f293ad14a12136508884c94a3559c3d78437086610d40f08a010716061c3188e97281529369d989c92b56397a525c6390b8e528450ad47f082e4eccad58a14891710c421980890915291e48b8924920f171c2e5890703c207ac50c8a4313bd241e2e58a471466172c5238a490c32181c31d87f50986173c2188437086610d42958907121e135c05c914f03a6057c72e83b70af207644928cdf23ce3aa441e88e70c662bf2483c431086e10cc48389290af2057c0b381a52b06122c5424a498c3218ec2e587fb24fa530ca7d92290302522c3878226948f173c0f081eb137a009c8638a4113ee20f41c781e1143e111c4fe8607098610c421b8925132e15dc2bc94892e4a1dec0af8199034e06944f98719137e46fc7bf958f21de0e544814a4583c226f2521c54d14651b0e93e97a90d8527be4f78452948307845154a3f8c320fbc952876f039528f6308860b15e928ee50889330b4528e64998a37924e15e251ac615141d28ce31d86190ca128be42c851e8b5710dc21987b90b5528b60b185788ba72aa44e894c7140d15fea4789de8afb15f42e9857e9453085c37d8274944f0c241c99603048a00ba511c28107720c3c15c926b00a200ba50eca1d23f211ec9094a1d890e12048f34a178c3e0a3c2ca4a11886a10dc4714a058c2e1fac3f28817076e39524eec07f1325270604d9275016d05f602796ed02f9260e31d89798cde07624b9c2e5015a57aa4adc61709de5b4422844ef89de5dba113c2270bf5254e1f997909207278c9ca48fb860a521a46dc10705d5233e467816102ce305a467cbef02c63452432c321265e0842428c1372c71202e12c89dc8033006450247b180321ec23e0c01913051dbe00c880a8e83006446d471d8032) (q (ReplayFast.packedGroup 6 0x2c2c6ff81f084f70b3c585860304f62b2c1678b0b086210dc31f840905f6060c0ec964101f22bdc0c7809b0a5e253c9f3893f12311996a4482f324b1197e1678b0b1212197c4f6949503de2b2a0f8c1f11595197e16781ed16150d462b1818f02da4c5213dc2cf03de2c2a006c79f291600343998aec801b1e7c006868915c100361f9922529b6522c312800d292653b2011c601086210d4011972f09ad008e2188437121e24a4011400d8f1e1a943328431001a197c21987cb04f61c741b091e522d21ef4a09898f236622941a8928e8f3f130c1678431086e10d4a45872129b60dd438c879f0ef625d42bb892b122213542978af912b62c2a4bacaef15ee256e3a6827a9213006c1678a25143e24244ad8a07107e1674518495b8036287c4ad89891461256e1678a25121220ec2468a2a9213242400d8a1f12b626e44de8a07059e28943178433086a18fc20481db038203e44ba89f693730b3c0f68a2493471bfc3f749758e8a48549248528921328c44848a0712b70b3c0f78a24929f10cc21a862d0a41242600d8989143d21362978431086a192c2ea894d138a24341f794b909ad1e7e167879f15e2181c57248298c161fe2411c577260e5232365c431086a1c7c26e8911133e5224365884115951e7e2ff860115bd182e08180ff005d174e20985e503a915fe3048a4089bf03e42944469844a103c30f81d503b606342f8809b13821512112c10329c500d61f293b68037006c112857f030e00d450c8a0108d2281ca478a2b0fe6180caed8a311076174c3d784de8ba718ac21b84332eb2213442b83ad1051137e5038399081e06141be83b9276d11a60f7822487530ea44734035844a18ac2bf801b030e00d40f78185155e2a549d9840f1596075423485d3158607b44e89755020603fc3638a5d051e2aa426f85d48ba70fcca6184f300fe01cc2e944698e4220ec5614035830a256c0c2860b07ca061c9fd8469006a4edc54d460b87ca013c0e68409007911a60c2801f00fe01f403985d3030211a454d45d3833e10c4219858d1ee515fe112801b0f3e37fc2bf801b044a1e7c21984370c56168c49b8859126624340f681ef0c8e19242e98ac310762b2cacc860a8ba710c421a927d14b2174a2bfc01b044a1e7c21984370c56168c42b894f135624cc4cc890d086210d40f681ef121249f405c857f0ba618044dc84dc8aff208ca4a857e904710cc21b862b0b46215c4d5882315be276493e94c301a20a3c0bf810329c625d2411d27d0172189421984370c56168c499890d086210d4300882309b924263158909155e2b0c4e895910c065d5453f864b14ba0f642959489101a2aa438c976301c61b1c1db946303b5242631589a30c9624244ef94950a5e2b7a4d1c6010c0627a2484c1830c82187c943932107ca102499f85970a56242404d810303aa538caa6814692eb2bb48bd8a98921327b48bd93b7139920ce363913a8f3f28643cf81ef140d1e7e3cf88331462190421984370c56168c49d88d9291e576cbee8a2b14021ebc3f9884d075a239491889fc906710cc21b862b0b46215c4a789ab14c20eb4a478a2b1076192c41581ed0e7e26f4299836914191e7e301948f1455089600d82cf144a2bc4112848b161516ae07f8545851e4faa112c2cf044a1c8458244598c6610043dc81870b560e241829456844b0b3cac88a8f0c3e089422c8abd107a23d454f840f0a8a2794283817502de1b1c0ea81db29c619bc2f889c08d8f040c5294545859e1b1c22cc40907ca0b3c99e8a4e844b0b3c30f8431086610d4572860d0a8a279422c853103d62af494380b909ae242c5328ea9044a3ab22a2c60d059e564454783d90c6610c421b8433086a5d54533871f0a8a2af41fe883d071a52244cb899d133e268c4988a651192244447885a3076213742118199052a0c8a2a2c61f086210dc2198435250e4c8420480b901a21374147890b020624c44ba81d488b30b3c30f81eb157a1634990418387ca102436d401b859e10dc21988330fea18cc3cf8a250a8a060c582860913e62b9400d89e508b2179c50281eb157a10240ec81850b4628ec49b8a1312122914569401b859e27cc5728183160a182400d85e70bda28e454794df14821c7c41e8a67147b5b6455e4a398ad221cc218843707d63fc44d09341147224942bc815f0692071c1df83c501a259043744a398c6610dc219893114ca168c0cf8a12803718241678431086e10d42848a670e3e537c54783eb2b0607340af80b90af2006c26e49f3859e060c582862308b22794a4a9763157a0fac41e8447151d11661678183160a182431985690b2e10c421b8433140a07ac55e932102be15e44928a65142617420c1c3f30c4a15a493e84f903061162363c1eb15791516167879f144a20cc36385970ad228e431987f5059e10c421b89f3147a2c143048544947b165c2b4843108663dcc1678a390c4a0fcca6194fb28263d8c0d08a3b1e76181c041815315ca19540c049f38b2e0b3c2b48a3913e6181c3048ae5160a165c16784310ba212b4219849b23ba531c4f28135231928e6167843108663aa46e3849b0ba11b1e4198a390c0e1b1a51cc633140b10c421b8433033e069451c85a28d8f1e7c1678087144a2b94502808913ca038c3634a058f3e0b3c5728a2515a614fc50289e52ec65f541f58a3d151d) (ReplayFast.packedGroup 6 0x25024f6c5e3058d27a69af948093c3278436589e903d635c24f4c9e10d96077c6ff8c3293cb1c043f749e189ae07ac36549df832e270c0a9914e93b31ffc96d46e58c321b924e8d21518691b762b89566801b003436e4029801a00a24e7c00d139d214e0068852802300340084941801a2502333c00d0ccd213e006884e938b0a0c337471d87de206226bc4d7138a1b2c0ef871c939705840b18d208e3b1c7451a89ca939b18243c2970e93971b2c61184b50a621024b6b8bd30fae030c5f2851923f60f845f987850b9630aa4e3c27905ea0a8a4e2c4d70d9626f60ef8c0c9373099c3b3498f86ca39748a744d78e3a1864365863b1bfe135c209882710e207640848a3f0d3632fc6868a330a56150c2e58d5f1ace030c4c5c4b50f0a146226bc71d1bfe18643658ced146614ac2a485431aaa357c25a860d0fae32fc1f79235103202e450a8d732e22246448685cb09ae110c6b3484d87d6206238ec6cb109a1c744bac1eb1add113639b844c929f0c3c2f24949871a319249fc3ff11c9242614083ef08265604ad9964b08720bb4460810b021257c42f6869a920f03a42a248a5abe2454c0cb484d8e3a21346ff8c30909b077c3654833ae22492490a471d83da1b2a38bc83b108235ca126d4b1049a02049fd46cb8d962e0438b871d03c229245924717974a1b2c5c0871d03c22c9438b8a150e3a1fc438b48198c32074c0e5804f0f991c5e3658b81174e20f438e81e1164a186438b8b67071a20645a583ef254a072c02787cd16e60c14a2785cb173d20663658b81107a0784592871d0c32173c5078b8d172e172ca44860d173e26743c281670886535a38bc6cb170220f438e81e1164a18641f5958303a605cc3e68b730716206491b8b972b222e7c38e85cf171a26842218717237d206630c8a0f07d6074c30c958302e61f34adb89c322951f362078983015a4d92365cdff091a2e94b6c9231164a2d9c5a5871d0b962e7ca5286ca8f97530c3b7927c8f9314bc27347c18876288a38ecba30e3a07bc5c047bd8e8a14bc98e479fa8da485238ecba303c637fc59244fd8f9213f238bc3a116791b5e19f87668d9f1c641a1820705491b2e51a8b968d7f056404081968cbf10e417644738dae11ca167c3f10e761144bb786ab1029003600681e3059d11ce94e847300fe06ea294c7ef0dee262c0fa448b8f9a52842f7848b27064e043a68749069e5b440fa448b862254aa22cc7fb2d06554c1f6879d0bd2179c3968727103212441df877910621d341a744358f9e1f140fa4433850e19ba167c2cf08662af40f0800c886714a4167800d08662b943078459086910ce167843315f2116620482cf09162c2c0968a8f08b22a7c2bfc399014910ce1678529001a10cc30895f3160914a616789e503be003221acaf908670b3c2458b0b0fea00340d78433086a0bec0e080f914ee18d43a2865e89170b3c2ce848b15f110de30581da88631d2438b427b8c7e0ddc0ee418381b203a40174023882e1f0200dc63f0ab6187c0eb81db100e0ddc1e1941c801b006c484800d04f6060c011438f87de50220f8c63f0c16075c0f88806830710c4294883b0c5e07b435f863f08120bec0c181d913be063c2bf89cb0d96057c0b984370bca24941c789c68d9718fc20496410306277c2bf89cb0caa2764301884c8d7f1b2c9f380db0d7d1b2e365804f0d7f034435f46cb82be525441d92870bce187c3678adf08120bec0e086cb2c8203fc33e46cfa50e187c2f3815f107610d4a78840905f60704b2080f901fe19f43658a9b14e210043a2852f25351b2e2bf843714d60e3c4924529907610c440e85290afe07bc0f68a7f13a218fc1f583512ec62aa436581cd038e17ac0b987ca8d97180c05c80e10d962972294c52903de2aba294c5c5086320ec31786cf15c210c4545857f15de187c0f689e10a5e14242ea8a62886318bc41d86cf15c256445778603086210d4294852f0c962534486892709ae1c7421b46cf8d9e07b44f046cfa92a14a60f78ab487cb1b3c3254023804637fc484402384f6008c0f78ac2804709ec0f7827b12120f94554852f00461c8455743e5898609ec0f6890684f70034484801b059e2be41678431086a09ec582879f157a0f943de8a670c7e0bec204818301f20764578818f0c1214a44f2883303964f9c31180b915ca1c7c26e890f125210dc0b39231151d20ce30482cf086210d40af876f086e4a244958ae512221c7c06184dc8a530b3c0c18af10812590421984350e86026c53b93e70c6a1d140af8529148e10da3dec2cf147a1e7e167827b160a20f40f5879f13ca18fc3a18a770f7a299c1f7975501c2142457881c70bd615fc547816d2c7e1f2e305882903b60ddc1e080b68f7b0f4c41e894884f70b3c21887fb0c4a530c93e94fb04f62af40f589e5298e5054068863f0e860ddc0eb8a6714ee182c179874502de089ca76866123291e7e167838b29e22a7a21bc431086e18242bc471d8172526a13dc63f05f6102493e94c30ede07620f8c0d106ed0036484801b001a07c413d859d0cc62ad213dc27b0b3a2bf213dc2cf03d609ec2ce8af88cbf284448c852884f71fcc21b8433086a180c420827b2766559c07b84730e7e18b42978ec9145d09ee42086030b3a2b844f0883314aa2bba0f8c01b121200345888aff0cbe2bb413d89ed059e))) (q (ReplayFast.packedGroup 6 0x119e2a58466884b0ddc0ec402983de00a2194c3d110c506c631f855b003653f408181390a89031e1e98664817b34dc53d8d788037187c31f801b01b6201a014c0bd2eca16740148ce91aca294c90a862d084900a605e80c70b3a07b4bb2802914ee16742b585c5050a53c450e862f036233c467584e719b106c625a863f0e8a4a6c0d880f901b603442aa41b18c7e12d43a2929b01f21c2a014c0bd2eca031c2b581ed0b8a53c441d8d35140a0a146888305071233c43a28a1d0c5e18fc6b581670052036c06880e106ee330c0eb80f90ad900a641d8a05050a34446b5816729e234d4182838919e21d1425a8a1d0c5e1fd4bb286430eda03e4538856d1232246c49088591986231c43e88bb135a0fbc41681c70f6e1ecc01483a7294e0b6c117835710ce0c040d68701262e021c1398963029209bc2a5820710e613b46ac8329088608d48744029921a231c1828323040e1b7c15d82770e3221a416d894309aa06c40d9823100511db631f870b83b6075c28a83b706ee071c024813e8adb0f5413c84b5294e29c448c88c7121a0c8c14a8297284d15ae0f694f1170e34dc6798d79050a15ac689897b0b8a35b22b5c1ed170e0a14a788d3707fe35e431f8a4f07b215ac06d80d101c20ddc66281d703b209e408183b7057a13cc6b6456b8ad635b430f93eb100e05d40b7860a8ad70f64182838907fe1e140b382bd064e09dc13c88c9198a26741f792f1101d0a1631f8351050a036c068860b0aab0ddc0eb42bd8fe61e141c4830502ce5242142c63f06a229e441483770c161452063c59d017a5d940f18c1317be304431684030e8a20ec3b640bd817a49f41f9862503e25a0c912832f13f502f62ce976b03c630242e28bdf18261d14a788a1d0fea18b425a8bf90c7e302c5408bed001e0e241828167017a2f2c39a83f10cb61dec06380dd01a60ddc0eb81392cb20a12063c2bb057a081c1e0832903b629fc46240bd860a180431684b50c7e09e41ea94910ef61e1c3c08a830e321cb40638757017a389c05c88e9122a509a063ce31217617242b684ef0ad6429205ec71904f216cc3ab85d71c4e3f0483e88e90ada031c05e870b0aaa273a541ca83102a03e4b644a8387aa09e429294a71232231cb8a8323052e38b2540d553061a1e743968727069e10d437687ef07422ed253fc0f9289522261ed81af060a222253ec425242929ee6b6897b1a2529e61f58173038d07c631f87fb2916189493e94fb0e1e089c0f84a77865e29d60f78b7d170a2e1cbc78b44943314bc5be451583b60f0450c8806845b08b402a80510a29284e0238a1294e709b46f8827284930a0412442858ece1d8c37696bf050a1d4a341c683032a5e54b2e498588be55ec15c46ebaae20a0412b8241130a55fc2b396ef08750b3616686ea8c3b18742fd4a718c5a5012142c2852ba929be41c8a6286230c74be6424984920c441e547c18502090450585672dde0ad2188c31104961f02313c6270b5d265643995d08ec30af43b08285132929ae99f856694d30854b144a6791ba09ca05bc283016d079615f81e494cb09bcbef92a694c7085c1374a61ad820af252fc07d00e609ca451c8a32c6529763b2821f0ea5281e2ad8a0694b300bc2b380b68df71becb7f4a55860a0584b834a539ac620ec6b24a4f9a2620ec6884a4792b610c40fa49bf9a5e34b42218d2a83e70ad40f946ab88a21aac4df4a458cb20aea3a3c2810e8d290658c8b2302c22d924dec9bd166128fe15e82bb00aa0afa51ec3ef039528ee38980b5098128e61f783cb2bf60a043a94a31886a16fa517c3490fbe0d0202dc0a300b528aeafc8710944b0004b1846e19f1a088437091dc943f0ff450ec4032f851c8e50e8722943317ac05b4a1585021ef24aac63f021225542f24a1380921452508c98728520602135c39b04d5283e01289558ac62552506c01503021452504c0e7042a0aea3dec3ef2c39159e06b85668bff17fc3de4a0787de17a42b192350396039c0c049f5941610e242ac09d25f201cc0eb48098782590415f47c98c7e104c0ed81d9031e17923dec6011b2115c631687c8865f18fc2b883ef065e104c14081db03b204241bb80e72e52071a1d4c4030f790cbe1978dff0ae10cbe2b881ed065e07bc1d4859d170d0ea640e869314090cbe0f6857103de48dc1f794f10c7e2dac5be8601140e21545c387fd082e05fc9d996410db62e145bf87f312f62d7caf189f5038e0cbc316852f096a4d2c325871912962534486899909aa2024406856b0751215650380f916aa53c45b583ff246e207442a4a07a9e22dac31f81db03ae281c1e08b7f14120ddca7d963f170a25ec5af4a0981ae02dc2f5923492f70e244bd4a07aa52006a502ca0510822822502cb8710762e124dec387166521565aa8b870f7a2df21f2c52f07ca509a2b8c57126a25daa333c8550ccd15c6b6c977a8a2f278431282452be6145c361409f813e276421c82e8882b15c420a4987803e004c0c04155804a05544c342458d9609140f589bc848b27845248244940310e43b149fd8a763baa4fbc4130fed1afe35f82e6848b09143654975869e5b42361c7210d851dd611194268acf039c017430f861e00ba0adc77502b6159a122c1ed12e903f61c9821306124c8c07e82452c5a0a0c0b6802e93e710ec3af49418c1218346c5484f909e) (q (ReplayFast.packedGroup 6 0x105caef913a89db55bca1741bb87de29d205ec1ed017a1804014864303c613b445286df02fe2184606862b0376192a452c0bd227600a445284ed150e18ac07c8601151d13b627680bd0c564ecc0c2913b01f21904300852f0c96252cbee80f70f5e1cfcb314709aace1f9405244ed805202f40f18663268e2ef20ddc94b122e18acab78bdf2ace03dc39f84b50a5e21cc28f80f908ba06ec60389810a9613b2357c641082e59049d9913b0ffa0f9c38494ab05c21aba461c9cb17e6059c61548a5817a1ff40148a1911862a4420b86412766590445293b30c82105c01495db2fc12a4601480bd152258fc1f480e10046071a461ca19017a00a454883ef118609145af84170c8205fc36d8b85088e2dfa461c3ef017a00a40709755038e261c9d988c3004628fe0a98049147e0524398872b0eae1d02548c1e30c02303489d862b01f22a3e297864b1296245cacc887295174ecc89d89e30406071a544c6732b7529d620b86410db5230e07083ef27665d544f188c29447078c47283ff17bd2866b9d80bc938b19bc9d940bd83de02f24e0c28714312536b1f8509038e1e7e2f3877582da182c5464723820e1d0c112886d0bce17c40c689c10d3515c607083ef2c7e48d40e382250bda05b415f95968a270fa4140851324b514de1e283bb068910ce219959687cb27142c1433986d2174205ec0bd06720f94262c1ed170d0f960f683e480330e6c11f8a03003211bc219871487cb02f419c84c507ca1b0c29b8a74898b00a405e833929de13141f24555a6b25b6c0c044c5805209140f684c484930a0412489d90e6210ec21c9624898b1a4c5c284c516be24243cf8b54898b180447a83d916d614dc3cf8b550492192c38c928c84930a0420783ef24d61bcc06b824907960b9c0858a2287cb02f4bb583399bfe0ce21d6c7b928d10ce624680bd2db2078c0f68b17098a2ca2156c107150902f60148339075a0f94a7786010a5e192c4a6890d055a02f493e80b90ee902f66bc84c5198a0fbc07097550a12071c05e85e7151a58fc0b6860a855b103c2aa8d790ff60fcca45818924fa530c95c81050559155611284c5198a0fbc0709755150a071c6b680ff0cfa15c468943e580520ce41d68a8929de18041f281070e8621b454285e713c61424473852f0c96252c4a689a5133245ec2aa43e580520ce41d68a8929de18043918a8b291649f438c80b907c92a2e54583ef01c214240e385e7151a040c07f867d0f3e337447a8cd8951b075c53fd54d027d1c8e1d6840f0e461fec1f98375282a29fa391c3ad00520ce4a778a8b150a03fc112840f07de0384baa8509038e179c33e81d926b206340248057147e05243ad854b256a1e7c3918ce695171e7c67884c5194d2a1620781db03aa179c5424a89a9de35cc3cf8ced020e1d0c43685e7150a278c28488e7150f32fc2628d708e4b152c39243ad80520ce4a7781e30c02304c606852f0f3e192c1d68bde8f3f18043cf43399bfe078c01480a5268e0e6419c840713a347ec1dd8963820e5a1c43643398c020ce4315848d2db2258ca36917b242a2f7219ccbe5091a5b644e88c3306722f4a473c3f311cd2a161128469031a026c92a813f00920722540c3f32c224894232d4fb08c929fe0c494c314b319cc0aa48e7ac224894232d35929850eb64a5894d121a26642328bcb2912304448b89a50fea180425a852f11ce1cfc1d648e78a5e082c1b483bb180e489452c84431815119648b89a5020e104c3fa8601253e1cfc25a852f075b20ac232851f075a16644734a6bab6610e2197c38d18c100a60f7832f14d600a40f681c116f929ae014832f008607040f181ed16410cbe535832f14fe00a4a698a8103da5dac3618a0495072a0c662884119ad2a0e41f883b19852a065358a7f0052534c6ff81e303da5ac44e94a7f8b3a14bc01487c903da29ac1978a7f29f637fc53a4a7f83da078c3218a7b90c229de05283a3162929c610c827494d718fc3a1802894b31804a2887190ebe1f9c40a4a558a9602640a445618ac254aa512c5d5108230ea50ec74f2d1d09c611f82709433103499649fb9636030c5e446ef8e9e1bba082c3f30c4a0dd43a786ed04960bac3b28139039904060808105005d1c161cd823f01321c12187c101020a0c3a4c4c00104911756608883b18250ea60a28147008e03d2014c0291312078c01483a91bfe4d1c5dc43a9805212341d480291bfe078c5f58be90c5e20ec29796d90baa2f121d4c029091a0ea24e9cb2b10762ca21d4c029268e5b6417d8dff01f2078c1d489cf978620ec5e043a98752258a4c1c911284d258e61d84c517b1250e2a8857a91d323a43b349058a962412490c4030fea5d3a2ffc5ff0e42366a482c6ff08ce23a6a8a8a5c91874d640e348c1877e572a377c6ef0ec922ee4618b2b01922d4229bc53714311aa615f8a5881fb0fa407e417b8d5205ea439c52f14e121a61f78a6a90c70f5c52a433d867a2892428c40f13051e1e20087868f6f01cc42847b3850211ba32bc25d0cad181620b89d285670acc3024787830e24123c0c4131181017e244805e87e30fc4b2a402983de00a42e4876d8a5e14cc6a8470b83c6301a17fc3ed05fe205a36fc17f03c614bc604466587421fba2b6cd6d107635aa2b5c2590575155669a9489196513b682a9175059246aa26ac1631a15) (ReplayFast.packedGroup 6 0xeb601a8603057a02340148d951b1e07b432395912efa347c23488f51a8908268bd8187075900d604682090c8a082401a82bd011a366c4208dff1ac9082601a82bd011a00a441f86650c4a0fcc40b82090ca61decb418721091a1b0c6848d5d13965c6430e8d2c8ccb37fc529461d8f0e23644974035811a00d430e864583de12346b2461d806a0af4300d611005202340f782090d261b0c4e5848d1a5a23d46844209891a357a01ac1ef011a00d46b28dff057900d615e808d005218bc01a81ed2b2218049188d6316fa35742b88cbd07ba0824b3d8d2c8a5f26ac42b925e84130c241ca852f044a26a410487228a5f0ab42974601a462357a01ac08d005207b430080351bfe342201ac8f5006a37fc6964035806a358c5be844708d23572300cdff1abd14be90a8ce8857b07bc046852f03c63024614848d057914be297808d03c63024614857f24622ff447a8bf08adb2dbc05f8cb48a5f00a404681e318450fdeaa9879d07da58241cf96af268e230215ec83b184d02360f7808c85175b6435740bd92661692046c0bd005202343fe864101ee559c39f87af0e120a2c0bf81e30c8a44ec9d98c0d01f228ec0c288731236215caa585a51816154430e428b811a1c24ab387af01ee1d2439f956f0c82105c3fe86010052078c89d93b32c8203e451d81852bb612442769741139256ac4f1815302b20af4452861f05c21ba41e583cd051621cc48d88d510ae552c6758d2f127e342a15ecbf910e6246c46a8a2317da581c5da428b99da32fc6b88d0d1a62359c1ff8279057904163a0874d12da1a041a789d91c022834145408d817a1e6c6ff81052c2213cc014879b020a190cac883f7011a041c3a1886d0bce560c1f2d54d028e0d8e2a585d0811b00a405e879b1bfe0414b0883f706c633cc01480bd14b61e6c6ff81052c2226041fb83631a6e061c5418d790e3e56442b694ef096a14bc04685e70cca02e428c877b07c919961f58a790eea071a1f2c1870c86509c485893124be219c3d787010cc9023629784b51af21c7c1ee87f32b2215b42a983eb0c02560c0e6817302da02e404d860b27460ec40464363930256442b6855329de18043fa883b1a6a061c20087b92a9624cc49b893b10ae216446c89ab2d1a1cfc25a83e50e8a238c67883b106c60baa1fbca5b0f360414014864307ed1c8e1f596a510921ca404d860b039a179c28a43f78e465644b0889050ba1041652d879b1bfe02f408286c309e505560c387b924bd04160828a5b0f3637fc05e8601005220a43fd83f306ea522ca6d8721298649f4a7d81890ce61c643bd815f0172239c436815507ee23843d48d73130635b2470c6011a1a342c49592608f531fd430087a9284e242c48788d112521e1c4a547a9997e34c46b38ced07aa0e243d44829a9de2a0c4c08a4f11c235e438f882929be35b2414c52f29de2a0c4c088e11a6e0c140c38d790e3e0f5454783b7077612d4502810705da20a439f80b9284e242c2e68a58940b53bc541898111c234dc18281871af21c7c3f983d519e60ffc13c89051ab6117441480b9140a509a414d3eb02ea05bc3058a7f10512a3e30f8d790e3e34dc4c094ef267e07340e5809b0172040c0468cf310da553404084b5284e051c46d890b0a961cfc52cc9170d92356a046cd790e3e1fcc32183ff04f2219c04681470a96356ca13845d140b242c49885e191be17842d148e187aa1fd441d8d35030e0e243c3830508021ee446988d711aa4d0c49c873f0b4a178449088e119e209dc105410594b61e6c08286c313970dd433983f30ff6103c15694c302aa0622082c0bd0f3637fc527810509e707b45024105817a296c3cd8dff150600a408284690ada13cc4a88d7889e71e6c6ff80bd1076320405e8a5b0f3637fc234856d02ce00a40828019120a272a234c22508d203fc2798545051e0ee406d809b0cde51121f2c0f9020e0f944394105881e145c4c087fb07e60dd4a618189020a2962545d28b24bd260eb8c892b930624aa4a5d7191a5d1ea6182827929211e6e52d80bd0052190c54594ef151e2a443cd96830f52279443085e703c61d0c6098c0b17f22f7c3dc818724be215c4d5894a8f372a2c3218861152200a405e8a5b15162a3ca7781e318262f2c5f6879b17f21ee40c3878707120c1446988d7268624e439f925f0b4a302c2f0922512420eec1058bde8f37078c609864929de190c25a8a930e020e6c00c836117be152c20187450e16117428f8859135a20b43d787ef0f361742549c1e317690d86380839b0eca1d9c10f872d084e1fbc3c7836129a92a460148a8b03c63032547c1e30ba92a2e2468409017a00a40f181ed2462274c2bf9347014a10ac1c283bb12c62f0c41d8c3317ee300c5f48a87860a5cd24f2c3ed0f3a554c1ca83090e5a1c9cae5842713c929d621387ee94b700a432181e303da5b6452d87350d2614e458e84670ba1296e05e96d903da078c01486430baa2814baa8a750ba1272e2a98601107633c46ac89cb0886296a53ac0e114332954433494d8f0a5c622b8c3ef01c215c44a64249881e0fbc12449cb9076245c46887871a6a2a1407c874510e50f963a28cf0867b0fa4207839506125194b5283432bf657e419e842707c9260638b8d7092971d14b464415886210543969292914b0fbc0708a8a817b07bc05e46df8c82)))) (q (q (ReplayFast.packedGroup 6 0x5c5428245a58a8e038c0a2450b860a0ffc2854539881215fc4e844918a8e5d4a14fc3d90fe6266414f401b8d8e006a22cc40f12f110c67b38f6909063d8a1fbc3b924e10f56b4e8cd286f33dac0d29098847b0b84ba141f183e21cec11e430d82a64caa167c1551dce5a320e7c1cf06f108f60f8960903e25b640f888030e6a14e434984670cb6003c167830d1a1e35846b48d572dca110c85590a30fce1f7442290a1215226dc35b823c861b07c4349891b03e214e439a8467059e1a4c007865b071a5b940f08c25185a306c22187eb2121037e0fa80df2e9107c60f8960d03e248c418681f119825844470430d83e20fdc0f89611061a35840f08c24861b0f540f883ed244a0c3421881e11ad110c606483db035e10c420087f503e25a0c2fe85e70f3a058c0de8881110e22b40f0874319de09e446f86cf18fd05563198154861b0f5421881f12d06179caa9872d0e4e1c641f692252c221e746078c2d0e861164618830d086a0d3c37687ef07422efa22ccbe705e609e41c584010c661ee40c3925f126624ec45488d92d5a0d741038bbf06064d5a218c1f12c2227943848d3287ab07c422c9611187212340f08d7686c3152c0a3435b8cfa530a16ac3d504f20d6a10ec6210e66204c3c79493076e1ce421884912cae07d20f8c48d03e208744708cc0843b07c410e891b1a1d08760f8836107aa08746998c0f02c20b546b485c50f625f1c6b78d771ac21e1cb17890485ab06bc182838907aa0b546bb87f5080220a46b781c119de09e446f8889118a358444f886285ab55bc2ce9567276633bc6b787af030a0ffc318945724bd08760f883610e120c141c381e1043a17143d89225186230e41dd93430e7e1d14300421d985a08745f38841038220a4618421d985a5b940078387060a0fe41ea827905e6169461c87f520fe0e943808e1f1c3a423c16a88df045e2314191820704de02640498705183630b46128453043920a631987870f72061c54545a58b3a03dcab3913b276630c439f87af01f2061431885a48e130784600460184162f9a111c7270e5a0d3c21a856083e30d8434494db0e421dec1118cc1195e32e46668ccf079e0e3418281670c0e0c9c466891f2e3207c466842238446041c20986008447536c3bd948b0e321a24390862506c21fec0bf81f1298649f40c4870f02be02e411386290446343c66d8d1d1a463494a6786070e124982111c3f3044634cc6bb8d6f030e2302111c3d5105224ac4be88c5044623443c38cfa9257338c6a48d431a96533c30387092e3120a61ea8cff1052353a1b0d72d06c1243e612852d1835239e2a386c2913f1884399973286c30d8444f8c7e91c307845ea489f93960d840f08bbe8e0b188439985472f8e204c3b3800f2dca1fa483f444585e631521b0c361088911be11f810711b60894436846f031a0a1c0178093027e051c028950686c308fc1cd87010e0a280c1b0827304da5d1409d96cb113e1742222c8e111ce243c1b085470a96069ca78892b1982343c6778d611aae35bc1ea844492570e3448dc1e117e9243e47388e107360d842a3854b044a53c495a890f1982343c6778c0f1ac2355c6b783d502c211163a280c5088a2412487c1e117ce2f546188c1b05e611748c044bf81aa12fa361c40f044a07543618144920b303c3ba860f0379239e116839b0e0256541ba48e1891635dc4e581e118712356633830518e5232e46581ab03423d12465cf6d033e438a2a0c5412ee923063dc878711ae24e4912925f1ad1219629585248d87063406a45018d8607d225fc4ff0a02113c25f802e909f1e3c97446cf87421b3a116c3f30c4a525c1164815ad1a492406246cf86060ebc1f686cf10292106ab78c3886b71d1437e42d584f20bcc1fd88b511a60b5440f835a905325f4111c27905e6232c45682230545133629284cd0af11ea61fe89568f37108420f91868eeb33040648c0e8e831f948c0472384f20bcc92246058e3e1814a444709923e22ba364d63b29111816ac9899e899f181498043ad8c62532a16cc7f107590af6b888fa105b1031631884b50a5a1b2205dc1bd018a02ec26782bd0a3d1ba62ce88a4884b18fc2124113835e44342a981128c0b23b445988d10c091b0e206823f0736109cb7a46af8dee1cc43b340bd912e02f2340c3bb050e56e2175c2eb08d5194ebb7891d0ecd191e1f5958302da026c0e644fd8e9a13f22d2c55326de169449c88b88c032a040ea4571850a15c2175c7d505d51186260899085d71b4c9cf82ea882b45fc8c184cd1fd510468df9003099a47421d6c0f70b3a18641d64105a9161cb4349862508620fcc3fe841108c2105408243ad8c82105c3fe8a4c8517023414586530c010a2e14583ad006a00a432386658ffa105c32088a52766590489d95ab13c61ba417080f68c8f194c04686468ca70a2c0a680348c0307bc0f68b7c851700d404680290c0205fc145864783de078c6044601875a00d43fe808d0052105c3208645227607bc33186010c3e272451d80f68c8b00d404681ef03c61c24604461d8d322192300cd5f1ac634242238d5c8bff4ecc112913b031a026c53c860a88c310c417f866908c1118e2318bf102ce3082231c16102c6346a230c74d0e810eb6aed8034857b1184231884e806b02341d682bd006a180c2ff43ad806a0af41d686470c01) (q (ReplayFast.packedGroup 6 0x5bc315c5970c8617422efc1c5006912463c28822838b1b1c248856d0cc6165c0f9865f01ee190420b93b32ace44ec375873f2c820614ba087af01f228ec11e87a7038a07bc2ef8a550c923204b3189250baa31ea2efc76d0c56177c49b885910e6149c22e8d508bbf18ac2d4954b08ba354a29cc5df0a3d124637387c1006900b6145802d0199050e145849103e6050c06687c103de078c11b8bec8923124414586c7092214e414586d710060c5c37ac6f50e11124629c84470b2e07bc248828b292a038c30185470f8205bc6b68ceb0f62354c52a8c7a82df5d8c1db850701c605ba248c1e30c8612442bf9347176623d44ed449183c607bc29c84470c0612446098c0b17be1ec43d04539851614e436388408a730a2c0f7884101c6525434485391af233c447a8d3508d25e243d88d5914aa3202420c1e303de0a2c3f495f310774d1c5e047e98a8e30443999659176914e614587c10923078c0f7828b1826041c47a88e717f108de9a385388287041c2098547046e0a04072897f09221ecc3a7814305cd1f1637a86c70e111f0608385a48f43173438546f58a8e039439b897f0c0226e40a446af8d5e1622375d13b02064ecc1c780e107de229451f935886c701241b181488cbf187c3fe93b308d244ec32084172b56040c4e485450cc203da30ec4c11391186e50f8cf307fe34da268c4d1083600fa248c73712fe124407293a0866f043c19b44bf8c3612fa104c633041117e630488fa8923180424845d58c1225322b0c7c50ac116560f98cda8adb0c5c0f9408d89860232171c2e30f81027e206809e8abb0fbc37545378082187227dc9fb17f90f8648689271121086e18283872d85082e45d8b9c82e307a461a410ba9e20912066c3e1019a0a2cbb59591062e07cc2fc821b107618a4320810b29c609140f781ed170e2dacb3d8b7e819b0a2c18b81f3038221b40838547028e01d40a280470416173406681710141082e510831703e607043a185f110da151c08388e7028e55340a284130d7e179c105809912c621041dd87e9069254e427d420b862e07cc4368107028e01d40a28047082602841d08a1d0416096629b825889d71304af043e187c20c5c1cf933303e5113ea8a875e869701ecb4c4259ac0e0b9c32f82590f260d1a19bc0c10ad90cb617086f48437188c9bc869a82f7289441f85d482f31394275875c819b104c3d183a1072a041c2e281790a8e0334ac896872b565da4aa680f482e3041c50e870100321e8c20995ab0d7e05ec1738081032e05c4ac8834b068e096407a417b8f460eec10d83450aba55344b78272819b186c196833702f64444066859482f3186c227817913c65a842ca44fba22213ea0a1c8990285082e3d08793024210e410547e98f421e4c3f484390ec919769e5865c91131f9c1a3488788265a1c0ea4841ad0e0eec4204845812629c2377d36d068d150620982812b020fa45358236878b14fc377833f0a822802144c28905d9086e1e2821b024121064f196910d7f0f1435f402d820e104c14083e9046e0394ad9802c9077104c1a882a70bca4a8c13d48378cfa071a3ecc66d0cd21f62226c0e50899204e619883b18691f8e17a936e8f8f4f440fa47b18c5e14cc53e47638ec61d943d2c6ed067d199653387648c9758244f2442fadf6192a0f9c7b10c821e940f98663014a1914217956683e71e943d881f303de199466c47b183e61e943d89231006a52540f18bda8f631e940f981ef19b200d451081e317bd1e960f987a5246207b45a947a583e607bc19ac1ed16a9080e123826883e7080c19a81f30cc61ce632286d78c82559c052842f8a8e10bc3a687a50fc61b5a0f9c1ef03e61ce410186cf06691ce60468d088d8f151c39c4203840610240f99347252e078c5d8420383e607bc01a82030f62293a101c33503e607bc01a82031a2505be23486c702de0754b1581408407151c90a89a91332078c5f69763298e141c0718623076e0f346888603101a1c64a3189d7100e076402b82028f631a240f18bec8f5709cc4ff92f88ec35a04be946f984da27fcba2433583de07cc19a876107461be23b0c1f303de029419a46f983da2cc219ac1ed16bd0b6ead0833483e707cc33282da8437086c3d5464b816600ba2a0c53f0df10b6e27681f383de078c3d89231006a28840f9960d0ba907ce01a960d006a28846088603006a2884609862f0f8e07cc6059215135e24b432585330b9a301a0f9ca21181a151c609862f0aa608245fc840f06120e5490a89af125a192c2998c070dfe0b6c5e583e9277a039439b833d2bf657e43b089590f2607ca16dc533180e48544d688b70e8a100c13c8bb50132150416d82728f8f00d45108c131442180c3179215135e24b432585330b92301a3d8d231006a58340f781e309e60a2cb0692310f6218bc3e388130b8a5e240f69215135e24b432585330b922dea409c62f051627840f695910caa2dfc2a9820916d6103c1ca879c8f8f07b458e47b1a46213123ced75729c50b6e07c822f05b51cee3d1833c8e73038c28380230e5f01240a4470987ea08f2382c0930291199636780292bb61994322430b831a0c2a367c5470b121bdc39787668cb70e8410d966e8c431f1cb5e46018a8e039439b883712fd08f63fe841701ee559c89d823d276503d60a3813f0a8e03d2282c30507fe) (ReplayFast.packedGroup 6 0x34a249fc01b169924de00d8cb8925b006c669492b8036333248dc01b1981241e00d8cce920b006c64e48fd8036315247dc01b1889238600d8bd49183006c60748bb803630e245bc01b1835227e00d8c249133006c5fa4891803630b2439c01b1945210600d8c92907f006c5d4483b803633da41ac01b17cd208e00d8cfa9027006c67747ff803636123f4c01b1aed1f5e00d8d988f8b006c6d447c180362eaa3d9c01b19fd1ec600d8cd48f43006c6c3477780362e3a3b6c01b1a2d1d1e00d8cf48e73006c66447178e32537a322c3a12ab10b06009801f058248d22d0c1090cdd1406083823a857342dc23c90ac82030404b79840d2ae21d2c1358500855f0abc58f852d16410abe2988535182909ae398970082031ecc056810107de1684505864482031ecc11f8101055e09ac05681372dbd04063d980ad2de60a0420685a10572282c028843901de5bbc08045a18e621912062c01b1aea1ce400d87471ac635d438b8d590a9a172c6b585a1124a24c433180c5030a4ecc6bc4747803628d46ba45a18e2e35646b587470aa6110c3038a2d182114e6318882d135626b442b88590a721682090c43902420bb23a3c01b146635d239cc5c71ae11cbe31d936529fa002238bc01b0b9e35d2062c01b1aea15348638cf10e8a006c3038d750b9e28cc6ac8c1102c60312385c45306ca013478547098ffe20040fa41e9821e07a237ac3b722591b5e4f497108cc718c42a988348cbf23f414b829b1fa1017e01c868d00bd18be30c95828c5b006c64c460380362efa2dec01b18cd15b603f857287ab006c1ea4561803633046ba8d610fae33ba299c01b198257bc6ba451380362da45d48ba10bf22dd2136d39f04d9141e278836489f7006cadf44f39ea6460c0938fea87e30fc4273c01b2b79131600d8c8a87e3006c5c18b4d05e62d6a1c1c3ef057e159c15b422380362da45c18b75070e088a19ac01b19410c7e00d8c7e8517006c59f422380362da45c18ba917562dd45d0883d0bf1087641e87a883e70c7c6a841ef8e7e0d2a0f6c01b18e6328c3648c9283c7006c5c18bab17322d3441e86048287006cac34115a29607641db95b6806b006c01a8d76819b06142824035806a4ee46604035803648dc4198d60805b31cc00dc1ef003500a619994c28037078c111801b005a00d411b81f3006a4d1c2bf8bb3005225ec2b09347177a17145dd403583da29da016c01b00525dac0168bdf0382050c606402d8446006cbb5802d17da00a410e8c130c06050c60694f117f225ec60585c30f621c2a00dc01b0086006c111821d005200d40f692370dae03343e08b5f022a145ca78863f0f9213cc4798906822b00a410e8035246e03340f6801b0f822d7c1f8865f1669006e6ff8223005207cc19a828b0036050c2a3816f070613144bd811519ba53c467644c58052050c6b385330b92354a1c1c0290516151c0b781430c5a088c27385472ec60edc07193791ace31ec3828424803700a419a828b021e07cc111821d0b7a35cc00d94f11ada25ec1c1433583e6088c014833503da13ec28b94f116d625ec26244fb83da088c0148447098b14cc331433587e218bc19a82230c0600a453e43f1843a1312111c1ed04450cce31283f104920ccc3a34223844613ec41d8c1089f700a427d95f3051513ee1118029163a1fa41454495876e0762111cdff09f600a45c2828b0286151cbb180e30a0e35c41db801b26f2088a016c029005a15b21c1c21d1a6e2de424a8c04840b0a041f48513040a0ada125c73f2c1d053e209866f0496053c4a783828daf0424951466396fe17345bd465f805223d400c8b6a8c8b0a0420689d908720a0420689d924f2092c4c4843b057105be00d816e8b7b0874014814303de2e1a27dc21d09f51586014814289f71a2401a421daade08740f9433787de159c935421d866e00a418b84fb0516087437a976a89cf00a427344fb805213b4363828a89e72dfc4bd8b6a892b00a4a4a828a866f00a427686d7051507161cd8a74805307140148337092a062401484f2892b37fc19b4189831216f219bc1c5006a0cdcaf980292ed50cde0e2802903c607b44e942ef8e2a297c5394189804a06220f4c33709f5071601484ec82f727b4b7b4171a6fa12540e4408d947617ea014c08d02e200a4af994950cbd05c6046848d011a05c40e28035292a078c4094171811a1b5c04686630c8902361778561107e05c40148547011a05ec399965903d11586177808d02e200a42a3876d0e110bbe0b8802901c6151c00d92e326f25d8c1db82238e5e10920f4c1e9178505ee0f4817a82e307141778547011a088c39996590d12158441f81708ac3071463e42ef811a00d2111c717130220fc6d3408daade0714177821d044607bc0468d5e85df16740e281ef011a15b43e28d5e8447256c17783bf076e15841118777148d18ae1dc97ba818b154c0628443146e24620e2c62b091a18ac0e2865f83c64d1c39c89ce8c5707bc32f81c50c565f1c32244d58dd61352315c65f0c56152c0e286450edb1cccb2c8a9283174ad40c5807f03a9197e32f81c50e13078c0bd46eb82c2059c605465f838a1914ab7821d0ada1bd2324c3bb2b7511ce23995668c87144495a807f027d177e18b8708838b0714344803502fe07160e285df0c9252540718643143119262ef85470b2e))) (q (ReplayFast.packedGroup 6 0x4c05986db0ab6170c2a28175077a17ec02980e9252a1984387854f01871f9c3ae40b3882618fc0ed80f903b206143e48013002e253c5018389060a25fc1ec8051145a276c56b86090f0a059c54d83270e32532454488c50fd2245c468840111ca207cb70897d03064b8c96a850309fe12cc432405192fe179c2fe8aed0c3e188c4ed897d09da1fa4028894f07b2059c059841311e607640618a0310522a6c4d787190e3e063c19b891a818753c412489af12a2246a059c9db129e1e141ec8a2d102602cc50194f1081e26bc0ec81db2c82537c0c680c30e3e246a061c3ef0ace28440e340b382ce0c141c483270f6a2312028c97f01662bb451684ed0fd22a24311861f13b617b42f383eb00a2204c2b0963f0186280c1a485eb06a229d44d745eb8bce17b41f5963f018613b430f86230bd619f40eb86a901022026a72831e8cfb2b5440987e9145a25f42f385e903a214c43a29711157221644d789ad105a1ebc2df85c912d61d842a78a9286930facb1f81db2c825bec40485670796574c0e340c3881e565c0ec818d101101461f58a8912fa28b4209890911e607640ed891b030a03e408484b50a62566c061867d106e146448593530ef6245c46880512d0a5b841a48385072a208440f830306ba280a576c42d14592a263188635135e16743f440b3945a10b4311861f145a13b43f480b312fa14cca788ad7121220cc40940b38c3e276c31185ed0bce25fc4d7967d088e280c4a783eb0a66103cacb963f03b60764059866e876b2a2426042b985720ed2575c19f034a419255fcabf090611f48724ae9833e3cb2573c11f001d2b964b7948912c529ee2de81670c59197e32f9692817f02fc51280c914f502fe06180bf113d2b7e1468adf2a5a02fc60a470d8e1a54543a94ae396fe078459146eb89aa1bac5f64ae1a306069c8424adf818254b21b6c26f04ea0db4ab14addac66451256dcadb15ba488423b91f695bb11f423c91f095b7482c8f2848324212a768da91c108f63d9a15cca9d0572427c0ce90e6857311e424182b9033a43c256cc38b071a283256bc94f12fe276c4bd8a0295ab2b5440984030fd12b561fe83fb0f652b4e38080a28e131bb437b870895332a644eb405ba946016a4acc16312b1030606080c304112b4617a88fa959f1fd43f987c4959b077c41a4a9f83be2a7a565d59110c12b265ae853b1a052b1e535828a958b25f44b1838714152b0e1ea891a93d727ac51f4ac18d921fa2558c22f12451b8624d85108ccf1da4333430d8b1a0c3221ec3b72c01088655886e1044210f255fd0ff21e611dc8744abd9e4a3ca42418f2a957731e41c58c6e9573280c3f482cf13b52ade6148c2318420b3c5fe4ab5863e2ace0f0860295631b84558848508ee3e0a558cf7708fe477a557c60b22952ab62f591468be318543cb94630be2517a555c7b9030e14ba554c1e110692a9e09d913a954b1ee429c4aa392de1ec44e788f5126d1c464bf81e1147d080e1c98309081e0fa419e95fb2bf21e4c21382030e212a861c58a4583c22fea3a1c7430bce14224bbd76f148925d631d86170ca1238649681f1127d1f0ea5d97db0b9e171c31d8797268e153407f857f13c64e54bb846d18a9a2d12271c63b0c2e19443fd85c70fd60e6ca09931f076e4d9c4e480b509c65372331c1e1123515de9a388fa8413238431d8577162e153426586510c26171c104457783d62f2c47086630b8e15da331c5cb11c114be319852f28e117d6ab387c301ee1b444ba858884132f5c470863b17a62f442bb8bcb0aa6173c51a8bcd179e110c33185f517b220f41048bc9072a103c184979303b252b44bb45f597a2238451a8bcf0b9e2f342218bd32bb611cc27693b313c6153422985f48cc72f5c5e58bc707ea111c11e883d17b115de5e88bd30aa62384bed8a35091a48c40c28bcf0b9e2f5c5e38607179a1e142218577124a24c43314a9f9bfe180a54ed0ff2396067485b490180c641844804341878e00041a04a9b87120c143c2927a9533293450f897b0b292a5e024804727cd2a5652c895b11ea1f02549cf91033e440a1bcc3790356069c7964a91a46e2182547c30502c25baa1b0c09906c12a2e35086a70ecd0b6eada82db04dd2a0e1dc963495030f4ca2c4a239396110c5114a7f8ffe110c4e949eb918220f445d4293890a0a4a31ec63d08d5011634782f32b5201121b8c9eb07e60dc493e4a7d81f229de31a872294eb1d14167401b80365b92487c01b121d235600d88d4888b006c22241f1803607c23bac01b0ee90a4e00d829294e7006cb694a7180365862535c01b2b4d299e00d965a94b7006c6a54a5980362dd2529c01b16b5293e00d8caa949b006c67e4a478036365a51fc01b186d28b600d8b82944b006c5cc48438036210a511c01b1b39287e00d8ce29433006c6004a0d80363412505c01b1a85281600d8d3c9407006c6994a01803635324ffc01b1a9d27ee00d8d7c93db006c5d049e9803636324f2c01b1a91276e00d8d6893af006c67c49d38036367a4e8c01b1b41273e00d8cd09397006c6c049b9803630c24dbc01b1b2526be00d8d6e9313006c6d14983803636924c0c01b157125fe00d8d7492fb006c6b049798036355a4b7c01b195d258e00d8d1c92b7006c5b449598036348a4abc01b1a49253e00d8d0e929b006c693494b8036) (q (ReplayFast.packedGroup 6 0x1fec26e861725260ee41db85c709cd13a656f951289cf19343ee87eb06f60df415a8713132113760f8875729165cb443044d78eae131ea4597c9263e11060f8886087631e6452b4229845230741d8848d04750ec61148c1d004e22da114c229180e4d1c5db4229883208ec45b83b10852110460f883d098e306431982250c76103c863936503b215345f080f901fe19bc0c68723179a08a43828bb6898f0ec4a788428888322dc1d887f108510ec63f988b7069a0fe4220949d28fa4ecc2ce9567182a17f4309818518321ebc5508c170c6212d42a9925f126624ec47188d907620d72220cc1f107a22dc2e585c7182e59f460c4429885228142a684411a5628cc52244b78852009c5024441940a171c69d8a050852153405292310b961fac3f68d011a72001c3b387171a7d10a62148d2b16da37fc0ef8bfa885307ac5b6428989821c4c14443e78b82114a1bac969226d0cb6a2086f486070f9c21442a7882e19043a895ae8547087443042a180320a2a10ed347051505063ba897c8233448c4029126810f0fac0a18571050a021c3fe93b32276105c17f80f713c656ac1964087828615c4068959114420a140438a03141624dc4f289ff14b629cc306871f0aa620f44069459133a0e1453881a712521c042bd8579108a1dec2218849140a182c1b04087828615c4068959114420a14153808707162ae439f833881a30f4c1ee891a810f050c1428a210ae25644153808712fa08743eb408782860a1451085712b220a9c1f583750546021c0e38a790f3e0732043c57110060f5438f883d0172034406d808711a622a44cc82a12d52533ca46820704ee1ecc3bd8697082621b40408922810f02e40c3860d14e620f42b8880307aa1c7cac889d10aa605041f587f3096e22ac45788ad10fa24a4475899f291a1dec1f981190606021c0af834507424e12043d59113a2154c0c381ad0af2021c22084430f42152c37f84b108b629b208cc55310d6229c2f185dd0a56137442f85a3088215d43d0845b035a1bfc08c43f384ee0ebc13c83f2828324cc49d88a911b2050405c84b7ad52533c13b83af07e71ecc1ac84131561050649d887f1266249cac889d107d6071c53c815f02da06b42bc860b010e110c0a0854b0f410a8e306818713b6246c3f48a890aa61c7c20081550f7224cc49d88a9124e23641ae83af07620a8c44b80b9098e520c0e3437586be2b0448d435f8c1a29cca2c87a90e3e1ec2153c9af136e273c4a0898307a60e2c539871f2979050e0a18a59054e0d2627687c0854f28b41fc838b07a6200c41e87a90846278447688ef0c7e26944cc921514a6104c3e488f303b60a9c512860d2912516449f87192c7e0a04af342a78caa21820a1c86115960a9c48481eb08260fac4018a0300a2050c48d81cd2b0618241ee80b902be05cc0b686e30f92174c2f287e909ae065c0408ab902aa59f439f893305e222a449382770546201493042ffa76601ec89d42a790c20fac40182a703d601440e6958302e605b42b080d70ace204c56582ff0c7e0ddc0eb807d10110bfe401805109ae0bfc3fe80f72ace20bc20b866113910bfe3f4874515710a9e43083eb1596200c3118a910caa0a9c9bc81cd2b0612dc05c815f03d6050c48d88130fd213ec30483dd04f24ee43a289a729822ae43d788b513c222a4493863f06ee271c0eb880500fe250c2df42bd857a1fa205fc10f017d0b7637a82e682f70d240bd822d83e21454430417f83e21a4c273847309d21a2416e85c3045a0be40bf87b106ea1c84380874f120e1d94414854f2a020912116c4e708e60b7434494db045a522a16ed48b0e4e1a2431281f105fe254c50e422d89ce104c39384e903e211cc1f986250ff608b42e185eb048a18fc1af8a0f021225543b984c114260f2c3b882dd2c260d3a2f5c17f0fd220a439089da8b87253c17c896e8ab703ec3d9451583e2062227dc0fb102513a650182f9126d11ce27d831e817f030405f892a86bf18fca1f417b869225fc07181eb107d038e1a480e302f61c4216dc15525160d7a0bdca011312061c4bf838b066a05ec4a684e9125a0b6c28187ff0c62117423987c50f724d143c34473aace11cc3a045038a96026452a8703028e1d943b3810702060eac53242db92fe0bcc16d8a4c89d3262450088a52eaa1f1441489d285b726244bf86e70f8a108447a417bab2228842b885d10a96026438181470eca1d9c10f8665020e2374386841705b5038e1a484e9066a25fc27f81c10b3a1c040bd80e101c604e4474417b838229343e287450c6a0a1427f80ff01f228044a68305079e064c1fc854514aa274c3ff817b005e0ddc2128563097a0edcbb18a4708a612d4296844325361494210885921ae458c4d688f882f71f143a28acf012605242958547148e12d494d842102f609dc13c87bd125913fe0c9863f03ae063c04d8515027e024c1bb44e986921c4225ec63f2efe11b42df41938c7e040c0c94349891a02941d18334866f37fc104411f816a047a0bcc8f5140502ce516842d0166006418f40b3929e280c05989af02f2276c414956f0fd105e650189af030e05e432087e90f0e1ee446b89390b9a089e4d7863123b625e20bcc41300a2076447986db2b56065c1de83ef0a8a0a3c113855f2f5213a425e86770fce1d3c0bc40b3882601443e4863f002a) (ReplayFast.packedGroup 6 0x53c06680c3031200fc11481df0eee1024096876d2db21ce44e581af05aa08dc3a340cd831200fc11481df0eee1024096876d014a0e14b6c873903e21ffc3f981af2ace576c37393b30f5e10a406687468313062401f96d90f8506262e59231029e12344f0803f0452077c5c58b9116c21e142ea892f11162174867886308524edc1f18a3509d1053e2e39347098900fe6ff809f12f228d40a78a43013e37fc5bd8189007e339a0c4cdff029e027c3728189197500fe6ff809f16f6053c5258d5b0c6a354420187452e225c5c42c8cbb135a171c38e882d007e145a0c4c09f1aa214c40a7861913ee209c4388d59021207cc34d8d070b9653420a7c09f1bfe25e204fc14f0b9628d4015841903d6078411482d91466171c04f854d048a2e445c5883d088e59f45b0884d0851053e0a781890f4207d4ab7874683eb06243d095db0586162437b84c503d31ab441c869d04e62a9c3b3418983e21ffc41e818903d210a41c581e10452070414287470eda48544bd89b113f623c4baa83290e7107a6a788189939607841148189085211a42e8418983e21ffc41e87b9030e23d4297876d2b2227ea0a7c1eb0eed03ce6a895d91aa9030e3d0863b1b06027c6ad8dff091a172c91882291b1235fc68c81df0baa2e4c49787972db2222c6bd910d1995027e3d081e103d608a45218b92807f1ee4214403788d619d4339803680571234401803f02f648a401584e30749017e55e805f213e1224850405f890e121485b4037a56a007400f89648057009c0c4802b0186200c01f817b0a861524013944d2452185c3fd800f00be03cc2e3864d006e1cb4393814f013e028c37c824300ee0d3c04e878f002a1fbc2608684829f56ac209861c806f00ac061805f01e600dc3af40f3900600fc0bd8617006e1d6c376870125260edc32440c3900600fc2e5817a80bf200c01f817b2452003c401803f02f618ec01585430a92009c30b87fb0b8e017c04f95ab2b5e0edc94988170e4e118204fc0630342240202fc8470ec2075a015c0372bfe00aa02dc803007e25d40bd402b8056009c401803f02f6513491485cf0b96028c2468a4900be027c38c805b018607a44de8b348187003c1208a41119e0224218405b804e200c01f817b1492513401580f300be173c91485cb001e027c02d87190c2e17d424680a3006e1bb43f387e1069e205c18983bb0f0230f40a781e909e5027e401803f02f600dc061931e805700dc399802b0eb9017e401803f02f6172c2e7803708a25dbc34f931e804f200c01f802702f500fe02f85cb0c2e00fc3968727084e1cd4399864b006e009c524840f001e03cc04f86ff0dda1c0448e834f00b61f9c3f683132dea27c440b825107761e0204fc03f0e66017c524864b0b96003c013848d0e6a00dc0fa839b013e30f43b2851d09de028c02e80f3210e3eec840822d1e41053e0078a410415027e0fa839b00be009c01f87330e6a2924079864b0b96003c207863b0c2e1cb43938427006e1d9428e84ef00b6027c40b84c90511027e01f872d0e4e109c01b87fb0f1e20441a7809f050e053a144c3bb081e0fdc2d082f0841703cc61e908f211642347dd881f041507d602f8027007e1ccc39a8a490c96172c246872d0e4e109c24580370fde173c3c7834f03ea091c37c41f5aede003c38c80a303ea290412081ab1e6a3cbc6728f32848303cc7de8f23212e4244116c48709d107d605180f3001e07a402e8fbd1e46022427441e983d2077c5d841e9871a31dc5da8c3f18f227f463d41dd98d20e34641403fa9165cb401f844080571bb437b80370056524c3c783bb0f8d00fe01b803f0ebd044e18f838d0b7900de401803702f6017eb96822c8037006c4ac8898806f00dc3aa803f8fce4c7a01bc5cb0b9e00fc2e3944d2452044c01594db263e003c02f94a3225e0774467802709d203cc0518efd1f763f0c7dc8fbf006e3f020eec05f0b96173c089802b263e5dbc01f837880bf044c2e585cf00564c7cbb787270e5a48a4a6d800f000e00fc2e3944d038a017c17581dd04420a2412090c7048a03cc0c381f505721f9456d859f215a403c0f48a4083eb2b24157816103ea42bc23b90a083eb11f40fa4289804e211a120cabf056907762e78113263e00fc2e3805f05d61cb421c874f0e4e071430b881707760edc2e5802b2452536c00780070ff6233c25b81dd0a020b9a0eec8dd04820774ad581970c760a24342831283bb419c832850f2051017e089931f0e5a1c9c0e28617102e0edc1dc85cb0b9e00acbb7922929b6003c003803f0b8e51340ee82cf0442233c25b805f0daa175c427875280bf088413786f92e8a1f944f183b120be419c831906900be417225bc4b7030e009c12243b19e4e3c6c78f895d1e650b3e4cd92c104de004cba241dd82264c7c3968727038a173c01387610b8e185c0898817076e211c31d81dc856b43fc873847921e107d6241909c822700fc2e385cf0f1e1e6489787eb0fba172ca2692290e7e087c3b381f5056a1cccbb786f909fa0de46448c87191e321462f8c41059e1fd431a842902260dfc232822886f3088401380a2807f200c3ab87592aa65b2ca4584d70f320ec426e817b0a861534a268549255201a422884e90b8e1fac897800f09ce00fc268837902520a6c36844e790ea535405144dd89ae1e3c3cc87572d96))))) (q (q (q (ReplayFast.packedGroup 6 0x5e1210cc10b12d61d920facc4305f231e20f9c1a7034241a20f7d1552c5502d638784c1016a04fa0f1c017003e0282083c107007d017e01f805f132623fa057c1f1015d07061db82d0837700e434684870b6106ce35393048323117401f4189881a5b120a7c14f256905de0ed81d9139203b43b78934829f15ccb27929c81db56ac4f180ec82671d3c37894fe824b0b7c0928fd5052e404a092c2950536450a090c133024a3ff2083ca9d29c23d8c23f91b281eb0e54bde408f95164fba041c237011e15040e0810710da05dcad589e301ea04840bb8413020e21b40e0808f0312053c0ed85f30bce28841f595832b22191c1e5954d132a020c1a581470eb2152c268803e824305dc0478413020e076c2f381c1227621b486389af0242564432381ef157104860838177038221b44f195ab011e150407ac0f52a9a04820bbd0c708de0642047d0c7011e11bc18f90c7011e11bc1568ab2811f431c43681850382041c89d808f129e26bc3f48a03060a1e1c3dc83892686235c39f893906d2089a047c1c1218e05ec0a78107227607c42098177107a07844f585a50e861f5c1ea828d0e3e1e6c047873d0fb25d2a0bbd0c715b205ec1e9810710da06140e0913b03c616943a18aa30366041c89d90c703821d0c55185a515b205ec539841303b618a44368185043228345058a5b088e52244f28997134a086c016414f8826041c0ed862910da06140e0913b218e0e140a7846f02f606ec0f985a50e8603440fa8a7302ee2a8c0d98219141a282c52d8447291227944cb89a5043720ac39f95c305da065c1dd933e8433082c4db895729120c144cb89a511a220ac1258358841723d436489628367041c89d90c714e605ec0f88acf10da06140e0810f1296260c4ff87d7060a0d7ca44899711a223941f983590f76237c0d988771c2d05de083913b218e053c23781c110da06140dd81f30b4a07d4539817b0e8603441c281f1159e104c0ed862902ee20f41ea8503028e04fc4a5898313fe1f5c01f852b01720c1438f860d096a117426d890b11a224c41f985e083eb253c4d787e914061e1c3dc88d70a0624e411341f38376070443690c7029e11bc4f195ab0826041c0c2913b03e2078c0bb89eb0a06051c07a803f0a8e4a7c39f81e1135e1fa4501881512f9078e0f181e102f3253c4d781790fd1078e44c88c11176286410d89b883770e840a7d0c7029e06461568ab4829f431c209810703b6179c0e0886d074a053cac1959107c905de86381f10826041c0ed85e710da070489d846f074209740bd954d11b6248c39f827707760a040e580d113d606bc0f0894f135e1fa437e8a028243041c209817707422874b0381210f2609620bbc86d00ea070486380a10a9605dc1f58ab483130c2435f4177820e104c0ed8147028a179c2f9804700ea191c219814f820e104cb4383bb13c61afcad5854103b603d42f7954d272a152c0a283a908ce0f14a9c8793145e1de2085c4b1044200fa079c1eb102502be401817b06120fb43fd80af13820e54b4d835b093a2182057c40f061202f43fd80af072210b4a61833b06e102be20780af29f6042a057c7fb07da565c20780f303b607542f3866f015e0734085c30310c103cebab842e8187110c01f40bd8186576c3e080bd0546030c0bb89ed043a28b418483eb005620fc304883d01e61decb0a8997134a4854529840d0cb903ce3e0821d145a00ac41f883d01e624fc05e80c3072a0c2415183eb2cea0d0c103810b14a60fc413c814f143602e4ab08a24829f087406180bd0546078c32a840f0f39042e05e80c3072a0a8c1f58309068600044e087290322226a079c0c3081e02f40618309072a57e4151963f07d657ec21392d7278e0204079800107960a0c154883681e70facb0b8382818713b406140cd8b5217642d340c3818620fc3e080cd107a087451640cd843a03343e082a3017a56444f680c3107e28b452c814307e20a2c38083a101e61f2455586ca81e729e410c804704e903363e080c3107e28b452c80bd0546050c1c58909158e084c565963f13da0e8438094e52ab208bc03b82db07060d4412240c3900605ea05ec0bd043a28b4015883f107a0d2205ec95b043a28b406189ed02ce0e3405e883f0a26111c08540bd818602f4151880308ca0c64a61927d02f60ccc00f840f26a9030e15180bd018617143658a950c3e0a2c380839b246a21a452f94e281870a8c0dd80bd818602f406686cb05422a52066c02b018608744ad85c513da059ca788222818755bc05ec93f14a60874516895b071a0ca447689a5242a0d2204fc419106a22ec10489eb14ed00fe04f80c3019a356c4bc8639007e02f46a88797047502f6061809f019a356cab393b30b7235543d7818512f218e40158d59007e08a40d780f30ca2184c6a98553096a18c405e40f3813e030c4bc80cd1ab618e4ab580f7098628ecab393b30b7235543d78185007e08a40158d590c221fcc3fe81af0c9e17ec2a8942c819b030c01f823b0186027c4bc80cd0b96354a066c0c3013e25e48638ce701e635540668a75085103ce04f80c30b8e25e2066c7f5013e030c4bc803f045206bc31d90c7081e53c40ed8ce70996355407c87450c6235641ef8611146a172c6a88d53096a058c0798553075a24f4445892510b213340de40c3814a030c1cc84288187) (q (ReplayFast.packedGroup 6 0x434239810f158e0484b32812a82430a04538810f002a004c0909739056e049e1f78860822f0c6c85e410d8b9e00ee0868127022e00ec0dd8089025204d40f581df0e163dd45198c0b01863022086c10f158e11cc08683a512122182093c10f0b96043456583a4821b00ec0938117037100ee0fc85cb007501a63af80c100d100ee0f5803a80cb313c64a8671107a325a01dc1f90b8e06ec087803b00ca14ac077824481f706447b940ef98f231ac62584b50322061c07d94e8807700ec03283a50376022408b810f01de0914175810d0a0e1aac22f976f002104360c88f73018631e2077c5c703f101960f58c7a8077049c0dd8089022e047478c813103f2043c31d803b187a1e5420981d90b8e278a01dc1f90c76045c09381bb011204c408e8f19015a043c03294b12b5e5a040868f4f076e0f0499d807f130a3d947b182c11ed21d643ad8a611eda564401d40658c7602b404481df03d6043c20986e503b203bc0328c0913c63d8c06185c1181507e60dd810f0a9d06ee0878a35152211ca0dcc12f026a3d9a098c12f02523c12090c121040a0e92093ca71146a2aec17c80890836046c5388385022e043c2e585c72f2609146358c7b018637247ba864f0c9a02346418129034e055411189328237092c08ccc6b0712317208bc10f014500ee165803a81531dfc14082dc807700ec0618c4e812f2b4447e408b86aa0862042cf7d05723e22038d1f124160b3c7ca406f9f0e0ae47c9406580a613c499d403b98f60bdc62840398fd21ee45014011987e06440924005a19e22144dd4003810a44840088003095a3d2424f911b0926447403286b90376004400184ad1e92048c08b81a5033e3f3c1ad9030800700442e780110006447424d8f490116001401d911b0022000c88e849b1e9200e404291210d1a02540378961252206e417e8fcf0022126c7a4819f219a1dbc83987eb0aea449a037c0050006447404291210076446c346801100de44a42da856d224a1ad4b10406f810a448401d911b0d1a004435b9620800b0044001911d09363d2404a90310236086a001c03b22360254042845b021602a4001806f000a1edc7e74005810a0014890406f80e6021489086b90022026404b812712c2257c948924b03723f3c056802f00de143489296fb12e60b0c11c910e80df06e47e7806f00e24334887876f04ba04648394127810a44e489040a98b92004201dc011094e3d2401d808b8356446201dc011094e3d24247911d00ca021489086b9012a17343f591270d1658843b3896709f24e5c7e781270066022a008c085224200447a482df223a0d7c008819f1e910046042912102624464008910f0cae09b488d40118022165c04291210d7604c488c87e50fd644a48938769051217141ba8085224216dc88e82c122360de4107401183f20dd40989119010a4484370911d058201c488d939d009a449c1ab90cd272a01d497c835302763f3c81880a90fca44a41cd954d2c5641cc0a5803b0022257c11a4357810a4484370911d0582446c9ce91270d7604c488c8357223e22844a393af07010d5e098911906ae0e021bac13122320214890809505c60b4488d911d273a195c25d9127221e44a43b486e1010a448435d85970b6e0a26866806d06ae4f6a098c08522420e14144813101290a2604291210512446c160837522390a261448379034243321bcc04d0a8e4be2144c08522420dd488e82c1223650d4144437583420d7e66f90cc84db0b049cf911c82630b8c168911b223a013403c826d014104660d39118810b04c47a484af010a44743f687e722321c0401580a30232025415c911b131a50c4839819d2199046688c912b0eb6029408c841f01890a260d390728263021488e8131012a12ac167911b131a06948394131810a447416d84a5223604c414491230eaa143489240858932021481c8f4906be0254176911b0d42171c2e594eb06e3004c9f7435f810a4e3c955914a810b4e3c36684990fda1f843f3912b22521c041af91250eaa04640bd837f010a540a1afc73f103e18f4439435ba0e61dbc86643598a221f540a3435183222a921a7c191201d0d0e38f860d0686561418c423b84f2088411d434b82c2180a11dc19129821d1445c891304750d260c890f086870f6ca5741ed83da24121a0c6d32f690cce4d28332867703444d489b1133223c4a44842312350cce90a88ba865b48544eb432993a220f44ed431981921c7c26d408da76603dcab3913b02b60232189c3c12d761bd2181c3c1076e0cb2045c47501150bf623a93e2807f121c01f42f98a7600fa178c52d007d0bb6242803e85c7120c01f42df890200fa16dc47f007d0b4623e803e859f11ec01f42c188f200fa15cc477007d0ad6244803e855f181c24840f5861203d2156c6bb06e90aa6368891a854705d439742a187de0b0214dc2810d0106d60da84d481c707c4071429386ca25da145c3d7151d0a2601c8292850f5efc30d415b8b76056a141c3bd068109de91480ae84b30fbc171424b871a0e2c62d42438c32453c024925484830914a1e89e08477149c2ed8522846f18243088890845b111447d4229848a52cc4f0406b852e1a5416482fd117e22f4446924b00d5089e14083e3080e0f2a044c089007d088e30383e0844314d401f421d922621bc01f421b828e02f2090c4f30242) (ReplayFast.packedGroup 6 0x243c28f404583ca22ec0dc8083106a1d140dd88c103e228fc50c92150c06080c0fc89a91332027c1048045113251ac44888f50b8a26e2022c701062e084c1d094e52cde09d443a86b323aa011489a420383760e2c46041f98372020c41a81e5117648544d888f1037623041fd81f1147e0f4c1c5842283cb06e4041809f0412576c357858910722a9c37b8a630c05027e0dd8861037607e444c80af040627ac45d8a3f03ca286414688c10106027c41a80f9242a239c4d49761113d080e0f295db143107e60f28a192bb606ec0dc81f113d628fc46088bb07fa079450c828d010620d404f82f301f248541c688e70676227a0f2c34d02f606ec460838b037623040f280bd010620d417983f907a207e40638423113e23b4367833283f306ec0f280bd0106200c1a6828d13d603dc2c4874d0dee07e444c865b0c0507e60dd85de83cb043c0dcc1bb10c1062611b961482ff472c8da82c1238105960068a5c82a318344608135896a0c62090c67b094257ea088d199234e0b3c7b041059f2e0b3c90640fda9ce033205fd1a3233e20148d340ad9e060a747ae40978a9e00360fc800d0a96152405e809183d60c7a017c40f0bca174c0ed85f3086500a64be891b0ac2204c08297170fd1003629f85490a9602f40069347012200ac017802903d600642b0402f8056152429f854b017a00349a380ad01661582014c14302f500369a380910a96152405e853f001a00a405781eb10c225fc04380fd121200bc0794029801a152c2a480bd0a7e14ac04b810101ce035c0f5897d005203cc349802f138a086a014c0290165025e2a4854b017a07ac430923524fa0142017c21912f900362a587030a9202fc088800d005e2854430402f8502104c2f295712dde27cc21d89f4801b12b4088854b2d025bec2a48091017e025c0bd88030fe61c0c05e853f024202b40178a0312fa260440987e915120624ada826f024e183425a97112cd608c4119894f040e246442c83a7075e0ecc13e827f118e24f4192832302a200340b288528243025c0bf80f6815b15242a5807d83d602f2017c70311ba01f4ab1875f254e00bc15f87310cea02b493482b704ae04aa088c549012e1c0c048854b017a14fc08084ad0222048409a826f045e20e40f5818992fa0af440941358a9615240488101095a1c0c04b853f017a04440bd81430242049c29582170b120a1c0f580f3140625f427d87e9129e0c1478b8745034a048c0dc41218502048420982e68243104c2ae4111817a05ec0a1812704e609d4090811107561d7c3a58258824f2b645018389129d048605e88390242280c27d894f0712411a090cad9107a156c82341018a92081205fc54b0a92049a04bc54b0a92049c01581210e0614fc08080bf026a0e6c04b41358cd219ac10b86c10ea5025e0908757017e14fc0808703012e1bcc20785b3040604ac21395fb06e60752095c7ef0b9a1eb2090c40f0e061d7c39587310e6a0e6c0e284ad0b9a5aac198881a817f14fc080840f0a961c0cb7d9681017e1d7c39587310736297c15f84ad13b2037a05fd6812df61d5c09581e4812f1d2436e40918122048404b87030ebe02fc3958731073612b4b5580df05560ac420789d8817f024404b87030ebe1c64090854b0a9202f429f8189125603dc3d88223080a04d419b80bf149e183c36b4189812e0484048854b0a9202f40c4822380320fc20c4c2f5080a04d456640978a9615240c482230a92152c05e84730086025a111c1210a9615241119731158d088e12480bd283e10b210cc8330fd1062605e81df0c0504d61cb823f0311048611192310432088c1f5853f0a96152405e81eb025205ec4018091024225f4028812f0e0618340e680f702e605b43af87e9026a1c6436b8812844714fc2a58549017a07ac094821902f6200c04882231bfe04844be88130c1a03dcb7387e9046b1c6436b42239bfe02ca10dc0bd03d6014456b8533102612d491a851b10d20bfc3f442198a9207e4102c54b10c107e62a4854b017a07d66ff81df03774d1c301409181224d1c2a58549017a2a7c048c54b0a9202f404881bb003204320ddc54b0a921d5c3ac809107e22b1c05e81eb10c2103c3498051141248d406b866f26aa0754095c39b14bd02462a58549017a0244095417f8eb21d5cab388390b12085c37d87df04de128c35840918a96152429f809102fe14ac0dd817a837318341ec84fb10261fa425a81b883770c1405e838907b2200c39f811d025207ac43080b312fa01442b088130c1a12d41f7923501ae0ffc0e582a702be1fa40dcd29b2e221b5c48c88052e1105fe09880bc812315240bd88030a9602f409087570a7e04bc0f5886102e605b402883eb039a04d42b08213247a1bcca10856707821b7c04897df147104d648485d30f92270a098c1eb129d04be05e81eb10c20144ac1412b83d6280a086c03b021e04345358c3d0e3a07ac0ef8bb4821b00ec087810d08e60924430410d83d6077c5da81eb007618ec09a81290492213430c89f70ca2150c0fa85cb1902317461f898b18f500ee01d810d0a9204860878ac708e6043c430817f03d62424059410d821e043456384730502221c087810d158e11cc1408121074a04acb258860824304843db810d14e206e2095c1210f6e0434239810f158e0e940978135082617946e795f08243))) (q (ReplayFast.packedGroup 6 0x182c55781ef004100261e783d912fd000e046863b0c32000c06781d3229e201c1db80ff00120124a3040cf8006023430c80db0f9a038c3db93672296033c0e540e3811a000c01081391465000e04682d9000502b6143828c800702346ff803b000630f430c829b082604544fb88710b9e56dc1de8109021a02b436594f10b5e397c1da40ad8b9604340718185015a00440b38b3081c7106c59a40ad82e2048a048c1911ec9000e04685cf0076023408a80ad00061864adb81bf022602443f680e2815b00ec04681150c3218ec9b388071032072cadc96a32f52065c2e09704812300ec0468115030a044c30c8dff0f9601ecadb8003037e5c8c056809102ee0e94a7885171eaa06942e5812282ef3d8c0d29090815b00ec046811500064d4c30c95b7077207440bb8dff034e172c05641778076023408a81131bfe000c0bb81ab0b8e172c4cd898f0459045630c863b02290246001808d012200ec51980e9035905de0bb94f1074a4fcc03241779386266c1b5806481d3186431d80e9030613943e68153031e079c0bb41ad811a02446ff85cb02e1000e00181c282e300440618170824700442a9812302e32ce40f58c788247181c2bc892f10fe06b40448b2d16820abc598411f9ec646cc16f91b6815b06141c285c703ba145c4f1863306f61ebc008855324be02b449980c30c0e28da056c32f18f1004663d81eb1675000e046914f02a6186431d81d3076e07b4403927d0122044c01d81710b9e004495587ed0fce1d6c08f81ab1eaa590c00180ad1961047e7a9917f0cbe048a008cdff011a49f430c863b0b9e00ec0b8914f02a6047c0ba81d3076e07b41dd88070122044cb4089710b8e145c4f1822d035601941b787eb002108b67aa8f5705823d6a032d1811ea60b7c8c2401192e20b0c08887ef06d60ba43ab80110a8601940f58b2d16822cc44a88b3a823f074c1de83b70c761864403914f0012047c92a41eda5aa161415141c394660232089c11300ea212cb1c914e822718ec8a581d900e60edcb1e4091811a1864048881903a6072c08987b7019e452a089cdff011a024440c83a50c32072c0e98113028e1dbc0e18f53033e43520e1c1ab03423cda089c54d011902460468dff076e4d9c33c809126ce03fc1db867908d221440c680db04865182048c3a50a9a02440a481bf01c7038c0d581a71e41038e7a981a520fd02463db80cf229d023601d80e3012207b41e683eb011a020c0f88dff15aa21cc31a8867045a044c1c2842311da2694415874511f9044e089918a811b19040f683eb1bfe0234a5083a4811b07b41f58dff01221b1c089913b01fe0bfc071803b010608b4046828f0a8a41fc3db81a51ea502361f58dff022619041de808d038629ec83f41ed81c600ec0488083045a37fc0f6823d0bfe021c0bd41ed90e6024401d80e3010637fc47d81ed14e2107c5428a7d11f907b6bb18dff03e2020c0f682eb11f6191c2fe85ed15aa08b417a817b149a2a14acb82e10e8a0e548c442f5810637fc41e808715022a1438f80f914ee20ea175c113108223ec19a88fd10ce031a0f6d763010608b417f8225032605ec6ff808710e620f40f68aa281c737fc18f403b8076038c048c0bd1bfe0242071cdff2eaa0e3c0f8850901c2057c2f3857102265c1417380e30b7a00b431685f90dd2219a173d4f106c61162077c00d0ba1039e501883d13fd00ee01d80e703d60fbc6ff92370dca2064a218a330a56173c2e385cb0a2e03bc63d40e79bfe510c1f7881916662cd41c592a501ae039c30c81cb0012105c5a186e5165e08cca268b4080774a9406b80e707de18640e58009082e37fc40c944300762ccc59a8b4308420b7447a967d1662564459d42dd8b8e1b2a165c1df03d6302215fc09d0b82278a15ec615286d0ac67919093059e4242092c1251f2109261248f50854f0a9c8c74105820a47ca001c00305620c747a982cf23010ac68d182cf1ebd0aae7d291ff059e486a146c28d23d509268b582cf22dd049612491ec82470b3c05f8b4f02463fba056c003024a0b3c05642a79eb20b3c8cd428da40a0b3c7c74289a202067c7c74287850e0ae416d8f78850f47841768f84850347cc210918e84ff1d942b6810a84fb0e2c638426d9e560b44793425984da096417682e31ed109b68da8f67007e472a12ccf63056a46da125d0ff05da43a2124c2cf05da481a11cc6190c8d08ce1e9883d104908c63f68888845f0b3c8784223a1d243cc1678f408437086c15c82db1efd086e7c582ed23cd01be03792091f260b3c8f74219a43e0bb47cc420585c600fc7c742039f1200fc8f241f99f46485c16791fc80df01bc8f182db1ef501be176806e83cb06ac7c841b9837206940cc8f4283732ba48354189891e0f9c23840698ca6006c2a68a410036118cbb7891d052601a2080c365041e052207ec2cf1ee103964ed80c312f9027e0f880bc808b06e40f8809f041206ec02289eb01ee559c2ce86cf2bb61abc39f87af137228640808631030e064407e81f8808b06e4041883503e228fc04f8209037623040f288bb242a26a44cc804501ca226419e877b0f460622072c0450372020c41a81e5117648544d68859135226643a2863503e228fc04f820928d622442e289b90406039422687370a8e4b6436181910966137a101c9b90b9a07e644f84b50322) (q (ReplayFast.packedGroup 6 0x5ec06b80e6825f216c19440d7812e4afc02281f1025605842e280d7065104ae02281e1010604aa065c54d008a1c0404d875f021219149a380550a8e0034149845f01960d541cd8a8302f6039c2c0858b0b8a1f943bc843b02660784095c7e9129e204c54389ae81371c04322809a82470a4c070952904d6115204dc5470a9a003402a934703e2026c00b810d95ae17140bc409b8e0207c40f0804501c20fbcbaa8509038e0a8414985d10bd2179c2fe810d07361f943f5817b0ebe16fc15583d30e324d644068a15132e2a644d280510f0a026a086c27304ea085400b808326b212f2084c701268e15341c29559002e049a065ca29001a117c12980cb04e903f602281e1010603be3f48745102502d68e480fd237d0156006939f00aa5bf402a800d273e0e141d1870129ca0e6c3af826f042a0eac05a859d0c8502d63af80830e320eac00082070e5615340bd8547001a07c409f87d5016a182c07f863f031e1094b3f85c5077e17f4a5a815f017702ec0738329012e035e0048a9a81772a6456b83d32e4a265c4ce89a51192014404d87850655026e90a894a812f252c41e894e80fb0b34554881280ab00342a6813b027a09ac14c86750a22115c81c939f03e2539401e82630c7e07040ed403dae361fba01aca7f148d00a64e880c30fad009e09e81c6803720ec06189d680331a3c1064017abb615fc00c804510c2009c388801703c2020c11280270036188420780290a8e1d8c01a84bf0ece596418587090c020fd44b640358ec610fc39b833f0f4a1b54134831f07361be2014c7e90106204c3a28a89003617144d78027008a25f425a8029006a2b0c386836903220bc428f935f02a100d638c87e90106204c3a28a89003617144d7861107be2b540138acf035e1884395873b08761cc437687d1006a26a448c882d007a0bc4095839b10cd00f625a851f0a4a16640c880f90e4a4e8a01ac999101e1dec0e28866805325f425a87e90106204c3a28a89003617144d780450c222b540138acf035e103c233818b03220bc429c851f1232220c48688e302a2166c56192430e76253c0b0877d01720aec01490f5216201549bd4029900a18443be84d323c6163c84e40178032011443080270e2218441ef8acf010606bc00d85c501b21fa44c08813135e18cc3a29215135226b4441899910b254cc47b87190ef61a4400b897d0e3e12d438d891b11c60cf42ab8559129e058405d40178c22089400d854711ce12fc07f8017061611644a7946302c21e2200cc01b08d2000c6ff80bd005600640798003003611a405e8dff00321c041cd85c50a2e187c0f587e9006a00f40e6933f09f601f401480970566596203ec0bd246e173456183f1047500f600d8469017a07ac01a8dff0fd2000c00c85c50a2e0fbc56183f104f213ec3a294c10b9a087445c4035803611a405e8dff0069006e2bf803d00fa006c06b809b13b6253c3c2802f008a06bc11b87f329e226bc9e294df096a1c644be85472cb20c7a04dc03d01b101f606b803d008a08dc207849d005e01f404194f1044a0e5404d818503c20e5406d8ad5005e276c3f48813135e18d40b1874501de20b43d792d7227e0ce2077c553135226ac49388570af6168c92f877b03221ebc4d1409b893a01f4017808301de0c2401e840f2c8a4f1c0e789f10db2004cb5382831456026c3ed86ee81df103c341407da9e20e4c207807d2c8a091c01780830e02026e06d81650ba101f6017819500fa03fc1b085d080fb0e4c3378701108900f620780031bfe00bc542822501fe01f43238a27031a00f203ec003073637fc017822529e2000c03e818d013629542e8407d9bfe00bc112840f03b217bc2f3807d03924c4c04d407d9bfe00bc00194f100fa02642e8407d800637fc380802f00fa53c45428083081e0424139801726d215541b6907901de042a084cdff005e103c0ec85e7044a2a1404180030136182c0e680550c561c041b640d983c2011206bc0d7017a009c057807d008a15fc0f0897e81af043c2bf802e815f02f4470857f015e009c38840af804e020c526840f000637fca78897f13120bcc086839b0316042203eca8501fe0384284838f0bce0b9a028c32d13a100be05e802f026201f44ed805129e20914015897f0baa249445994df0e322184001801901b61fa40578a91012e5962057c813017a246c1f8966080a301f40bd83d9005e049c05e80db13b61fa4501878508020c140b38327118a22cc48b8051102613ec3a297110fc625f4548891a80a305ec40180b2805f218405780bd01b6000c1f5807d13b61fa44bf8051025e18240e6817302da02e401792370426242406b897d1026289c06c8245084a08d4ab640d981b62ae439f870107420acc3af402f815e000c03e812f02da05cc4bf80db005e050c1f885d30f92065c12295c30e7e2ae2017c0af017a000c097816d02e60fac02881cd144e00bc06c8560822b11ac89795c7089d044620d841f0221044e8e4842101c504363808467001a295404c814709f209fa084c19101c7460420f91a681b713b401dd13b01fe559c9d9815b01ee1d240f886410ffa00ec046c003010619042c494a10e0207a201dc6cf09d500862ca82f312dd000e0468a35011a000c317816d02e6008401d40cfaeb62cd201dc003109a0fac0e9803b022a171c4e14021850a) (ReplayFast.packedGroup 6 0x4e8c485933922c21a1c3b5878c8047153406c800d8042006c005854d0a8e0024006852b0046246c4be860d0e3e014401489db01ca514448589111262267c4e680970fd2005c14280e702aa26ba014c05100421534011854712fa12d4006852b0106005c0d88ad501de00f44d740238a9a008c014801b001620f42a680830f6500a600d800b107a00842a68547001a108402a95911342036c0148265072a021a02ac00b083e006c41e854d0042014404b805500360084004854d03e2002c56185470fae1c7c06880170362039c4e8830501ad015600d8021001215340f8800b00a22b0c2a3883d0fae1c7c25a860d04f2025c21083fb058600342958983022a18c40c88e7f01c6467c14f87572a2a24648d0852105a6459400b8003254e09740408f57033e4362028c54d0047036c89d82ff027216aa010c0210a9a15fc9a3802c8043008c010801b0a9a151c29580511bfe0112028c3ff069a01449a3884080a312d430881af04f20f743f98319121648c49a388d511bd008e2a68083268e23f2010c54d001215da00dc54d0035002e2a6800b0037005c0bd400b8042006c2a680090046005c028800b1546198c0d880448017008c2a68009001a006c0108083002e24dc028896f060a043c1548387149e0fec06887f3001607c489d93b305fe105cab3813901fe061418a87af0a8a0d7402283f511a606bcb5c83ca80a3008c2a680090036008408782a92b220362011c54d0042020c00d85470a5601444be8813096a183438f9489132e267c4d28911242a054426d87e901724fac0ba802280a3020c010801b0a9a151c004805101b2005c02a8a0b05e60344ac88ac5099e02ea02ac017018e181406480452b22049a028c0170a5620ec50f84b50c1a1c7ca44899f1222136c18c80b9008a4facac881b102ea208c011820b0f6500862a680090aee153402880210a560d340bd9489133e24443068dff026a06ea028c0210a9a00242958dff037615fc307817b126e12d42c840219bfe020c2a681bb035e151c0f88a470fe60024495883b00421f5c20595db141619040a6956703b2258c3d780a5030a0e142824021835e008400b8a0a804348544d4899903e2291c495892115ca4904420401b8a9a151c004800d0a56036c010805502f6014400d87d7125637fc0dd81af010620ec90a89a9133224849188ae48037020c295800d0012151c2a6805502f6014401080db1bfe06ec25a80af080202a4527801b00f902be01487b10e3e07f2054c4b50c1a48543a289a92536243407c831905f602da03ec0c909b101562bf802080a3014449b402181060082028c9e51416182406180548043153400b854d0012043c06d80a90a8e003429580af0176014415487b1126e241c52781e1071625ec1048233050a0082028c07d2912030c02840bb8fae20ec495897d14160bcc1c58232815f043c004854d01b602a456a8547001a14ac05780b700fa1f5c4db89e92cfa282a03ec60d0e3e01f205bc7b1126e293c05b89ce815f043c004854d01b602a456a8547001a14ac014801b002e02bc4db8a0b016f1d141a840af9446030c48386c913c9014693b8050815302bc0bd407d81a2515202ad4890e3e0572013cf651ed20b0408f4009804e00242a6803580062ad2013c0270012153400b80830499009e01a9231006a0f8c013813d00120c4c2154035806a002402a8027027a04ec041854d03e20034553807d00964e5418181d480fb0aec3ab886700f900d6013813b001200342a6801703c600d4b2483c103b6075431f962a806b153400b8027154e002400680a1032600d202ac009000500f63f48635032200e491f40278a8e15340048841096a020c47e852b004e036cb9d97551569009eb6c88730e8a100c0f88867063e4a6c07c813f01c22aca004d34700121d6401387512bb616245538a6e804f00243ac8757001a153401e80550c8a02a4013804503c2005c5018127025502a600487590eae00f402a86450daa15340f880a9042a085c12b85c5016e04fc46e82e50fa616ccb7840b781a6064c31f83772aad02a60048757057655b409c80dd01a609ea02ac13d0ad500f600487570eb215340f894e500aa02ec09d813d012602a413582bb0dea16cc131803d0e2602dc13d403d886a00f205dc05529ca00243ac8757001a09cc1378a63070a0e6c1038215017603841f797550a12071c1508a070dea04842f393590b0e28c205dc5470a9a05ec95f804503e200340f08083129e280c0b0828b119a1714086891f01ca276c05d88050af90156a7280090eb200342a68027008a01541398385073607840958a0280ab153400b8034804f5d542e84009801204ec09e809300aa0fbc2c99755004e4d643fc40558a9a4d1c004813d01ee04ec0f8801700aa00d204dc41b02250156022817b03c218fc50181db076e0f049348127129e04342e2812e806b00342a6852b01062b5401a804501fa07843f489af032200e429c4035827a04ec1f78509004e179c546400981ee1c04322934700aa15340f88547001a042404d875f0e321cc439580cb024600d40bd80e7012e002418280d72eaa0ca206bc785139a26744648167064d00d6380803481971c0404d875f0e561cc4084934700aa15340f88547001a032c06b80358736071406f811f0f220394014883d0069035e38087190c8a)))) (q (q (ReplayFast.packedGroup 6 0xe609580d1025a30a40278c2f0012014404f810106b20bc401c412d81ae02dc01d8139016500e661a80c3007104ae3d79566824f066485f90b5057242a2091d0ef0572441a07bc9f901ed04860d38f2881c7182c0714117aa9a012408ac40f031a10da081c103216d043616890e882133cfc79d82e31e8104169059221058247c203fc0b903b201fc3ea841308961122002c2cb0009040e85682c1213d00b6362802c81ff0884178800481fb02ac4ee814681f30c4408b4017857a005a07bc189002d03a6074801681e7277c00b400b8016005a077ca43002d039e11c801681cb090c00b40e383de005a070c3e7002d037e2f8801681bb2ab400b40db8cf2005a06cc7cd002d035e519801681ab214400b40d3946a005a068c87b002d03364388016819746bc00b40c7afb6005a003c007002d0306a5d8016817b4d9400b40bba886005a05cd14b002d02de8a7801681674d9c00b40b18c6e005a057c64d002d02a62e08016813f171c00b40998c26005a04bc63b002d024e2a180168117194400b40878c9e005a03ec619002d015630a8016809f172c00b403d85a20b7c7ca4001809e00f402a8001002e172c00785c700a2150c384854d041e1b845208e2b1c460b047124001802e015401e804f0b96003c028800107920f0c08780a3267a150c45182b700fa377c06082ca80ab005c02a803d009e172c0078051078610ac0448dbd00fb07ac3754055802e00f402785cb001e171c02883c30e1215345208dbd1c560b7c0c58e2480a3173c00b403d802e013c00083c70cfe153400b85cb2d4e005cb8985cf0b8e150c3849435256a01440d5807d007a0e54968404f802e17b40e5804f02da171c00b85f3078620640ec9641032d013e00b85cb002e173c00b85ed0396261c2e392b50bda073428383c30396013c0049359130e5c4c215805500fb01440cf808913aa3914972822280ab20041e183c70bee1f843f6820106fa046c01e40519b9a37441608dc8808b1e2c00b403d9d3237141678e948077512400b40398322477201ad0e721e20b0487f402d83ee1a6433393e880474d841878714802f00b401180bd007600f404c85d100aa00ec0169347006a005c01c8385074201f402280510e7e078450189af129e1fa4182934280fb00b401180bd0e0200d40048083013e05bcbaa87650e1a596202ac023017a00f400b808310ea01460168023017a1c040048764807300b401180bd0e02015403e8045004602f4016803d013200ec9a38035002e03f40f08a03135e1fa40c8818700720144b46407dab225d5437c4055805a008c05e80092cb101464d58857019900f601d802d004602f43808009002e020c0a4814702060144085803d0b9a0d54b2c40518e0211b40a7827304de0e841d5403d804602f40048149005a1c0408584f92cb100ee0168023017a172401e85c90b8a008c05e81930c7e00b438080350012020c049803b01fe182c1bb856300a2161c3b240518b7e1f3c52e403b804602f40c9863f005a002404f814503ae076c27f818f06ee0f0c06a80b10c4d00d62ce8035004602f489d80ff27660bfc20b803b0ffa00b40048017013e065c0ac855f02a61abc2c480f705c2596454586a52c0e0f2c50b83f4806b4d1c016c07d0b3a008c05e808311fa005c533803500fa0bec07c805500a205ec00180450c220f7c0d787f3005a16f446a88fb10e60d2c13c874507124584163850b11020a543be407d80a200d400b808700fa1ebcab380a5070a00b446a89052e6a21ca043c023017a020c47e407d806a527c03e805500a2008c05e8003008a06bc00b8083030a4ecc01688fd0b7a241447d82d510e501f602a8051000601140d78023017a005c0bd87f3010600b447e85bd0a0a23ea02ad6d9006901469188034807b1c0400481470292022cb2c402f85723cf2011c1f5021e005c01781eb1406253c2768022805f043c565802e805308fc3d582ee80470d340ef80451bfe049c087802f00560c140f580b30fd203ccb9a85c513c100863f68f4703423dc200dc21b0209001600d8b7d000a15fc5b7400580462e74200802116c60e24182801b16fa37fc5908161017a12345cd87f30c220f7c0d785cb172a26ec0028a9b118a237cb6c82911691008e0108b6307120c1400d8b7d1bfe2c8405e848d1736172c2ce8b9504821754a2d89ba8043006c9188b7c803700a45b1801b081e008c5b7401b80362e6c05e87f70041006e20c803d048a00a45b1801b173a02f441e84470b962e5201ec5c7017900a600d8b9d017a0784590884d2b222dbc5ca8277173620f4b3e82dc8047008c0158b9a8047006c5ce80bd107a25ec47a8b950b821b2a00dc0bd0ce22d6420b956714961ebc59081af00362dbc0118b7d091a5b64bed8b9b014a04b45a481850fe60e142828b62804702f4525802183c22c8200dc7f101790036b5393f0801701d415f40098a9a003402280210036002c0f88547001214ac0118ac3005220f421087d7010612d43d98279068500a60f88ac3008a06bc95f80d10fe625f40a087e9096a1c7c0a88635010614649d1891510261dac44588b104f206f4152856f0a6d008e2a6800d008a06bc2a3801b257e002401080d10fe6002c295881d01b6020caed859d0ad2008c48d897d0282280c4218813135e12d438f8151136a09e431885890a32) (q (ReplayFast.packedGroup 6 0x38604f80c9009e278c06fc0d308a5023e0649431009e0524029808e81930324beb8cdf0082069c04c8003009e01741ca809f1205010602081028193337c08540b181122cd40f08b14815b0424125803f056a439a017c02f1e7502a616d82df21fd029e04b808a813302640bf409d801201ae03582a68133026415c82e32385026e1a2834707d203aa04cd1b705a246ca03fc09b18f1015602a808a80d701ac15c82ed1ead01ae7aa82db2319015e0908f66809706940d590948067015c019804b015a013c48e80552f16014ca31808a80af012c01980571f0a3e3c1688f9880af015c15a82db241d015e90f82df2409012e019805700fe01ac04380af034a0264a1a858d09e21384025812c8133430416f90b080ff01e401981f900ae0224004853d0fda1c043cd8b3480f31a84027809308a1015e043800900663e1404f805680db021c057845308a20054336866b0f0613040964057832208a2025c05702ae4954bd340338066032402580af010e01b46e9809300eb027c027803680db337c01f8ed9010e02bc004807e809703240198205043100ce0258075013a01e406f8099273e45dc66f93872212029c036889d2586038405885ad0152066c27b8659218240748ac825f00661a1c334821125660c5c4c340e199be4424042858d0336430204cc09901bf01d48fa80c9813e571a025c075019247d49fb804a819329440708013256619a40548450813b3b6475986a10d45026635095c7257a004c05493ee80eb01d403ccf79013e026203ac2b500ea02745288079010a163485c819b19be440204ec2b50b6e027403c8288813b50d40dc4099809e021695a846b0cd20dc203cc087015e138404c812d0b5a4ad4235801f2ecd01d666f82b523d6021c05780091d6601fa035c06b23ea3de416f91e080d704cc01f82c11f09012e875819f1ef1001602881ab03423c6c025906500d6419c0048087000a228c51e9720800b06840d58f1b00964194035906720e2107c00480af070a3edc05b80a320be02940948005163a02e40ec80c92fa60edc1e08a691689012e0d581a11e360e1403c84bb20de012c8338009092e0d4c057906d016e3edc8388831103e107c0529786809706840d58f1b00ea012c171903903e501d603c804d01ed01ae16882b903e612a4831404b8342418a020c04105a20b8c84e4041a15e0ae4850403da1020ae4841401984da3ca2005c00b003200f408282e305a2479201ec019007a002c00480a300960b04346921d00d6471c12e8263234a45c48a4842119524144be980470082405a035c1a1034e04ea025c0092402012c8de81a1034e0212025c00901460974131919722da44f4210868f19524134be980472016010609482d72731006601e804d00164e7402580410cb24c14a2e8687014e01d490c914900d6471c18e809d021e469414b841b0972006204ed2f9013a43ec03b82ad22e101ae026945d041e196432b914922e2469405384c300d6037c8284075807a0134020945d014e083c26186590096002c168809500ea473c071905301bf037cbe94075809a069c0d090bf220a0c3412a807501ce4be2071c65722e646a4035c11d00d50106005804b0b1a04d40548569007a4e740268199034e04f4168921921f6471ca1892f90cae098c0719171229246940a58321008215944478895249621e4970816b20a206dc09b9016827b4e7402691cf244e44149ca865704c64be48b9809501c646a419080410aca052c4478895249621e4970816b20a606dc09b901a826b42d416890be809704f401ec00b007a012c10182c105be3df201ec03d1f120ad4905404b809e012c7c481a5216a01660499434809713bc05386590a0e0b7c7898f4d053a012c02b8f33016e06dc10480930d5601a2025c09308a5002e908800b1f360b3c16d91f72442021c0cf81a52216430c186858d00ae054c283925480174844025800b0012488415c91f7009a013ca2e400b80964844051805923ee0ae4082922d026a442c03a83072c66430c05b9021034e06dc8eb91ad084204a458e839d072e002c5204135830a0664861971300e602e202cc04d28ba4be42c6910b0332430a025d2110096488415c91f7009a0164be9850f20ad016690880592216012c91082b923ee0134053810f235a04fc861858d286a1964261915f0342475c09a917900d6415c06fc13701bd04fe02c8199221501660259221057247dc9ce922b009a50c403a92f9027e0164861413f8b1a07fca1a4059a35a043c053815f034e475c12e93cd22f2457c14b80410aca096c44982c9262e415c180813703c202dc15d82088097029c004813d23ee0164885830700ea4be486196330096408405b915f036e0a7456e820880b3002405181990342430c8eb971300b2098c0399179235a457c0b49056827b002402692f92fa602e209dd0fb060e42d2042d0ed060e42a2038c071010a0bb416d91e482730b7c1688f28826b01dc4f34099813202bc2c0812c8267483c1678f9882630e6c4f1412b8256484c8f3803f1f1504ae09582c105be3dfa096c5fb00030ef4000412b9f3a0b3c8fc4039801200e4027808301a2014404f810106b204bc09680c300a20bc4095412f98561ee45ff412d903a2adc3a28be28257027c028909f050247740cc81a5034e06448738f75236a30344f183a32729) (ReplayFast.packedGroup 6 0x144ae38004801b001400b8051013e013c00680ad015e021c0008036801b001404f86e0800b014400d801700260074002819121c900160288005001a004c00b801d0162008c20f801b0fc21f9c052804f003e008415c90f921f600ac062880521ea1d54ace90f7103e35b40618d64804301441a4401f80a2005c009800d000a0074569802e8037014400b8013001a00740118005016200bc3f080a5013e013c00f8021004a006c1c5841d06fe351c6a080c321ad009600f8d5f1ace3034061816320c5008e86f90dd0572436a010c09f014a007c028804f2d4e1c04a03401b80a2005c052809f048a006c027880b04c2018411888c3129200c200dc1070036107404e401d804a008c00e80050fc2004c00b804f005200840138583001d00a600b809f01b60994207870104fa46fa012c01d000a00340098051013e009406d840f0e0209f408982b9058900960128027800a01440528017001a1f8400e8027020e006c03881a3083a167c04e80571f01009e0028023003a1f843f3800d0026005c0528051009e1c040f180db2cda049c1df859f0136046c08940258026025c1154023801a035a010c0210b3e46cc0ce909c804346f40ce90a8803b003406b801c803f03bc122401d800a1f9c0068013002e014400e87e7002e0294028804f02be0674375810701360efc06d401d812e068402280dd03ae0764083803115ce01ccbd78267280d005601a808f002900160068051002e026400981a1006a001407f401580ba4392002c051002e003404c80130056042c0028049009e1d943b3821f002a5a9c007966d0142009404193b301aa1c3443a94e4802b00ac0248051013e013c05d808d0e7a1c34ba587d90046501c44d8986800b069c002400d802a004c00b8051003e007400690db05824382006c01d003e005402880170332067c010800d004d008684b82c12121003600480510146013c006401d803e005400480510026005c02791c321ba46cc01f81991eca0074849401f80a2004c00480a5013e091402781ab0342069c00281911e7a0076051800dae260034024801d003e01dc4c3804701c9005600480510056029404f82450026005c02787e70fc21d643ad87012b3a028c4658015016a06ac01040158322005440f817123c9005600a80bf0842320a00acd7903d62eb2009c02d001200cc04380150e02004c01e4015805a0024028802b00520054052809f048a005c02187e70eb603ec04481ab23762d02021c11f035603ea014c0a5005a0024019808700a2013c021803d02e2004e0a98051013e004c0cb840f0052112c05e4013809e007400980812d4e261c9b98047a9ca03c2021c02d00120294028804f0e0205c2019c02d002a029404f8009048a014401981a700cd00ce016801500a2005c00480a50562027c12281a501210056004805125f2028c00a8033007a397ca6e95fc807b000404380af013e013c075812c806701440048ad2805b005c0288033005a028c183803d0e02069c020403d80a2028c00b8701013100b6019809f005a025c08b402d8066005c0528051009e00b404c93ed008608c405b80310dd6118c2088421082900c684a90910572424a016c033002e0294028802d15c2069c20d80410fce4fb4118809501f21c0462e402d8066005c0528051009e069c020803d0fce1f849f6841b04621c043769395023231ec04b80830062022c12885e90a521c1c0239075215241ec01690a6808f0ae4061807e808701440238701272900ce00b8051013e041c0198149028e1dbc03d81a700bd00ce02180328097013c13b94db001d010e052809f048a014400b810b0fc201c43f3806f0ed2006c083804f0e021d54ace806b022203fc021804b03ca05f440f9787069d00ce00b810b0e02014400b810b00361f9c0378033100a131c08380a5083e320202bc70115760be4067405580ae3cf2026c0a921e60ad48784017802e000404380af00a2027c027804d081e076402a806d09c203da02ac05100f1013600b80af0012014404f804f009a0364bc5404d80a2005c00480af009a01640278507016e13bc0428659014a027c02a80650166005400989e3128902ce00b808700a2027c02793ef249e114c3f784e10fb21e9c9d982ff2e8101960ed80b9016603341df843d13c65a4461e811b00c90136026885480ab0144027865904e9005e04f8017012e038402a80d993c6075c0ec84132d010156027805101bd005e04b805501c20144027801680ab014402780551239005e00b804d012e103c0ec80bd0cb2014c1389680802f517422980d501b2005a070c051009e034c0804085813e013c0288084805f00bc873822f1e7d00be01782db05da4392058c12321f9023e17182b921e501a659d8b410f0a2cc2033c1ab03223c9a021c0710036567409286bd103e210c4d9924b27ae019c3df8249069a093c0218c8280bb043401a40579e820b4479f4053813e014a00cc01901ce42bc16d90b680a7013c06480e101ea014c05b808f00ae0e64a18810306820e5402e80b10031014e064805301c1015e06480e100ae014e02980d880af013c08183410192038407a9431016e034cbc980690032039c0d590968097012c02b4103809e03243ae84f5014d03d632c830d04aa0fac07a40f78bf603ae4c8815b0fdd039e00c8139056a42b2071c12f185d))) (q (q (ReplayFast.packedGroup 4 0x7ac5204017848a005c00d801f02c600840f58c130f722fe2010cb2b0f722c6a00fc021059e0b7c850401b803642bc793803f2139006e0d28f870aea3dca00bcae303be038a003c0050fca1fb4028800b0012007400087eb013e013c1cf83a30732559c00389e1003e005c575801b03323c9a00fc009000e2784060807b032e0d9cb7d822701da064400f40219e560b04792401f803e069404480692165007e7c38f271ee63c242ba81b701c5007600287e50fda014404f87eb00960164005800913c200740108017003e006a010c005013e013c010839525a2000cb53401f803a00140288059009e067c7b9801f072a0086001800e803f007400280510012013c00f839f012605c200fc005030a031c1d2401d800a1fb402880590256002404f87eb009627843f2804f07420e6c1d1898725a2002c00b801b033e061c7c38f73012626fc0f58b7716e22d7440294de803743cc79e803f21c9005e2cf822305be0b0479d400d800a014402780a307420032009c00500a2027c051839b108d00364c393f0800b034c00b8051013e001400d800d003a021c00986e10342096200ec0a7015e0074002805100e9007600080448037014466f80048027014404f800513361f841bf899301560294027807d010e5a9c07e806300ae06a2006c09f001a) (ReplayFast.packedGroup 3 0x75c00a83b7078204dcb0f800e8037004400080050fda014404f804f073e0e8c0f1801b152e0604065401b8192003c00bc6e1002b00540cc80408023000400287ed0216014404f912f0ec900260d98766800f000400287ed00a2027c09880528007013402a400180a2027c02780af010e00040018093006d000e00480510006004c05781fb0ec202e2001c003009e01440578007012601b2003c00903f602e4049968108a5000e00e8087000e28f405b803b076e02bc0048005013e000c24a9641073603a40794007803a002400287eb0fca1fb4028809f009e002c00386ad002e0e541cd8021003e006c00840218dd6)) (q (ReplayFast.packedGroup 2 0x14404f804f0012034c4f784531cba001c00c8199000500260058001000a1fb402780088017000400287ed00a2027c008800b001a004c00b400b800a014400880010fca1fb404f804f0036025c356808300b6035c06886e114ba002c3b39515001e014c0038115022e0e8401c804103c206d2007c09701b6) (ReplayFast.packedGroup 0 0x2c00080050fda)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41855 : (runProg 6 (evenMask 217) (s41855,get4 s41855 0) p41855).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H2_R1_H2_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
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
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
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
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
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
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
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
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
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
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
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
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1478 := (m.upC 28 0 [24, 12] (by decide))
  have Z1480 := (m.upC 28 0 [20, 12] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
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
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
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
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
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
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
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
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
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
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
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
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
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
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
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
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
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
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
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
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3368 := (m.bitC 4 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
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
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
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
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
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
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3955 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4273 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4371 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4549 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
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
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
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
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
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
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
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
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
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
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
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
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [12, 60] 0 1 (by decide))
  have Z5886 := (m.poolC false [9] [12, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [10] [12, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [12, 60] 0 1 (by decide))
  have Z5922 := (m.poolC false [39] [12, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [12, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [63] [12, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5989 := (m.poolC false [3, 33] [12] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [12] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 53] [12] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6113 := (m.poolC false [6, 17] [12] 0 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [60] 0 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6165 := (m.poolC false [6, 63] [12] 0 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6185 := (m.poolC false [9, 23] [12] 0 0 (by decide))
  have Z6187 := (m.poolC false [9, 23] [60] 0 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6201 := (m.poolC false [9, 39] [12] 0 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6213 := (m.poolC false [9, 53] [12] 0 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6217 := (m.poolC false [9, 54] [12] 0 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6353 := (m.poolC false [17, 23] [12] 0 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [12] 0 0 (by decide))
  have Z6367 := (m.poolC false [17, 34] [60] 0 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [12] 0 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6401 := (m.poolC false [18, 23] [12] 0 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 34] [12] 0 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6473 := (m.poolC false [23, 53] [12] 0 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6481 := (m.poolC false [23, 57] [12] 0 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6497 := (m.poolC false [27, 34] [12] 0 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 39] [12] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6597 := (m.poolC false [34, 63] [12] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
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
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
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
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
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
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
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
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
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
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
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
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h12 h16 h20 h39 h76 h79 h80 h88 h103 h108 h120 h124 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u29 := Z1466
  have u93 := Z1467
  have u44 := (R u108 Z2242 108)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u60 := (R u124 Z3052 124)
  have u77 := (R u109 (R u93 (R u79 Z660 79) 93) 109)
  have good : Claims4 f s41855 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u109 (R u93 Z3151 93) 109),Z6987,(R u1 Z3 1)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4143,(R Z7768 u128 128),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1566 29),Z5133,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u45 Z2331 45),Z6115,(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨(R u65 Z128 65),Z3451,(R Z7228 u88 88),(R u65 Z128 65)⟩,⟨(R u93 Z1070 93),Z4428,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1828,(R Z5371 u20 20),Z1828,Z1828⟩,⟨(R u113 Z2518 113),(R Z6460 u88 88),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z329,Z3642,Z7372,Z329⟩,⟨(R (R Z1227 u20 20) u56 56),Z4692,(R (R Z1227 u20 20) u56 56),(R (R Z1227 u20 20) u56 56)⟩,⟨Z1974,Z5588,Z1974,Z1974⟩,⟨(R u124 (R u120 Z2672 120) 124),Z6718,(R u124 (R u120 Z2672 120) 124),(R u124 (R u120 Z2672 120) 124)⟩⟩,⟨⟨(R Z509 u76 76),Z3843,(R Z7634 u88 88),(R Z509 u76 76)⟩,⟨Z1411,Z4853,Z1411,Z1411⟩,⟨(R u108 Z2164 108),Z5774,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨Z2956,Z6848,Z2956,Z2956⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3220,Z7025,(R u65 Z26 65)⟩,⟨Z927,Z4168,Z7806,Z927⟩,⟨(R u16 Z1626 16),Z5158,(R u16 Z1626 16),(R u16 Z1626 16)⟩,⟨(R u109 Z2363 109),(R Z6188 u88 88),(R u109 Z2363 109),(R u109 Z2363 109)⟩⟩,⟨⟨(R Z191 u76 76),Z3503,Z7251,(R Z191 u76 76)⟩,⟨Z1118,Z4496,Z1118,Z1118⟩,⟨Z1856,(R Z5410 u20 20),Z1856,Z1856⟩,⟨(R u113 Z2551 113),Z6520,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z363,Z3688,(R Z7506 u88 88),Z363⟩,⟨Z1327,Z4759,Z1327,Z1327⟩,⟨(R u39 Z1999 39),Z5632,(R u39 Z1999 39),(R u39 Z1999 39)⟩,⟨(R Z2755 u56 56),(R Z6752 u88 88),(R Z2755 u56 56),(R Z2755 u56 56)⟩⟩,⟨⟨(R u16 (R u12 Z571 12) 16),Z3878,(R Z7656 u88 88),(R u16 (R u12 Z571 12) 16)⟩,⟨(R u124 Z1454 124),Z4884,(R u124 Z1454 124),(R u124 Z1454 124)⟩,⟨(R Z2210 u44 44),Z5846,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u124 Z2987 124),Z6876,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3280,Z7093,(R u1 Z43 1)⟩,⟨Z968,(R Z4274 u20 20),Z968,Z968⟩,⟨Z1712,(R Z5317 u20 20),Z1712,Z1712⟩,⟨(R u109 (R u79 Z2424 79) 109),Z6252,(R u109 (R u79 Z2424 79) 109),(R u109 (R u79 Z2424 79) 109)⟩⟩,⟨⟨Z262,Z3547,Z7278,Z262⟩,⟨(R Z1147 u88 88),Z4546,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R Z1920 u103 103),Z5459,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u49 Z2588 49),Z6584,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R Z401 u80 80),Z3737,Z7533,(R Z401 u80 80)⟩,⟨Z1354,(R Z4797 u20 20),Z1354,Z1354⟩,⟨Z2069,Z5674,Z2069,Z2069⟩,⟨(R u39 Z2801 39),Z6773,(R u39 Z2801 39),(R u39 Z2801 39)⟩⟩,⟨⟨Z715,(R Z3986 u20 20),Z7697,Z715⟩,⟨(R u93 Z1490 93),(R Z5086 u20 20),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u108 Z2269 108),Z5980,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R Z3023 u60 60),Z6909,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3352,Z7177,(R u1 Z90 1)⟩,⟨Z1025,Z4332,Z1025,Z1025⟩,⟨(R u39 Z1782 39),(R Z5343 u20 20),(R u39 Z1782 39),(R u39 Z1782 39)⟩,⟨(R u49 Z2498 49),(R Z6400 u128 128),(R u49 Z2498 49),(R u49 Z2498 49)⟩⟩,⟨⟨Z287,Z3591,Z7347,Z287⟩,⟨Z1190,Z4599,Z1190,Z1190⟩,⟨Z1951,Z5526,Z1951,Z1951⟩,⟨(R (R Z2649 u56 56) u60 60),(R Z6672 u128 128),(R (R Z2649 u56 56) u60 60),(R (R Z2649 u56 56) u60 60)⟩⟩,⟨⟨(R u12 Z471 12),Z3794,Z7559,(R u12 Z471 12)⟩,⟨Z1385,Z4828,Z1385,Z1385⟩,⟨(R u109 Z2121 109),Z5720,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u120 (R Z2889 u88 88) 120),(R (R Z6828 u88 88) u128 128),(R u120 (R Z2889 u88 88) 120),(R u120 (R Z2889 u88 88) 120)⟩⟩,⟨⟨(R u16 (R u12 Z789 12) 16),Z4027,Z7736,(R u16 (R u12 Z789 12) 16)⟩,⟨(R u93 Z1527 93),Z5105,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2308 45),Z6040,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R u124 (R u108 Z3086 108) 124),Z6961,(R u124 (R u108 Z3086 108) 124),(R u124 (R u108 Z3086 108) 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3179,Z6996,(R u1 Z7 1)⟩,⟨Z900,Z4148,Z7773,Z900⟩,⟨(R u93 (R u79 Z1582 79) 93),Z5139,(R u93 (R u79 Z1582 79) 93),(R u93 (R u79 Z1582 79) 93)⟩,⟨(R u45 Z2335 45),Z6132,(R u45 Z2335 45),(R u45 Z2335 45)⟩⟩,⟨⟨(R u12 Z159 12),Z3456,(R Z7233 u88 88),(R u12 Z159 12)⟩,⟨(R u93 Z1083 93),Z4444,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1837,(R Z5376 u20 20),Z1837,Z1837⟩,⟨(R u49 Z2523 49),(R Z6476 u88 88),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u79 Z340 79),Z3656,Z7383,(R u79 Z340 79)⟩,⟨(R u93 Z1281 93),Z4706,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u39 Z1981 39),Z5599,(R u39 Z1981 39),(R u39 Z1981 39)⟩,⟨(R u49 Z2682 49),Z6722,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z528,Z3854,(R Z7639 u88 88),Z528⟩,⟨(R u12 Z1416 12),Z4859,(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨(R u108 Z2175 108),Z5788,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R Z2967 u60 60),Z6854,(R Z2967 u60 60),(R Z2967 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3234,Z7037,(R u65 Z30 65)⟩,⟨Z932,Z4182,Z7835,Z932⟩,⟨(R (R Z1655 u80 80) u128 128),Z5164,(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨Z2382,Z6204,Z2382,Z2382⟩⟩,⟨⟨(R u1 Z195 1),Z3528,Z7255,(R u1 Z195 1)⟩,⟨Z1127,Z4519,Z1127,Z1127⟩,⟨Z1860,Z5421,Z1860,Z1860⟩,⟨(R u113 Z2555 113),Z6533,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u16 Z367 16),Z3710,(R Z7510 u88 88),(R u16 Z367 16)⟩,⟨Z1331,Z4766,Z1331,Z1331⟩,⟨(R u39 Z2003 39),Z5646,(R u39 Z2003 39),(R u39 Z2003 39)⟩,⟨(R u120 Z2763 120),Z6756,(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨(R u12 Z579 12),Z3882,(R Z7665 u88 88),(R u12 Z579 12)⟩,⟨(R u29 Z1471 29),Z4896,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R Z2214 u44 44),Z5868,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z2991,Z6888,Z2991,Z2991⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3318,(R (R Z7117 u88 88) u128 128),(R u65 Z63 65)⟩,⟨Z979,(R Z4286 u20 20),Z979,Z979⟩,⟨Z1735,(R Z5328 u20 20),Z1735,Z1735⟩,⟨(R u16 Z2455 16),Z6272,(R u16 Z2455 16),(R u16 Z2455 16)⟩⟩,⟨⟨Z267,Z3566,(R Z7286 u128 128),Z267⟩,⟨Z1154,Z4550,Z1154,Z1154⟩,⟨Z1935,Z5468,Z1935,Z1935⟩,⟨(R u113 Z2602 113),(R Z6597 u128 128),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R (R Z405 u80 80) u88 88),Z3756,Z7537,(R (R Z405 u80 80) u88 88)⟩,⟨Z1358,Z4804,Z1358,Z1358⟩,⟨(R u120 Z2073 120),Z5688,(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R u120 Z2815 120),(R Z6794 u88 88),(R u120 Z2815 120),(R u120 Z2815 120)⟩⟩,⟨⟨(R (R Z719 u77 77) u80 80),Z3998,(R Z7704 u128 128),(R (R Z719 u77 77) u80 80)⟩,⟨(R u93 Z1497 93),Z5090,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u124 (R u108 Z2276 108) 124),Z5992,(R u124 (R u108 Z2276 108) 124),(R u124 (R u108 Z2276 108) 124)⟩,⟨(R u124 Z3030 124),Z6923,(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3366,Z7182,(R u1 Z100 1)⟩,⟨Z1035,Z4352,Z1035,Z1035⟩,⟨Z1811,(R Z5351 u20 20),Z1811,Z1811⟩,⟨(R u113 Z2506 113),Z6412,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z291,Z3596,Z7356,Z291⟩,⟨(R Z1196 u88 88),Z4615,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z1957,Z5533,Z1957,Z1957⟩,⟨(R (R (R Z2653 u20 20) u56 56) u60 60),Z6683,(R (R (R Z2653 u20 20) u56 56) u60 60),(R (R (R Z2653 u20 20) u56 56) u60 60)⟩⟩,⟨⟨Z478,Z3800,Z7588,Z478⟩,⟨Z1391,Z4833,Z1391,Z1391⟩,⟨Z2136,Z5733,Z2136,Z2136⟩,⟨(R u49 Z2895 49),Z6833,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u16 Z793 16),Z4043,Z7742,(R u16 Z793 16)⟩,⟨(R u93 Z1531 93),Z5113,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2314 109),Z6064,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u124 Z3093 124),(R Z6970 u128 128),(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3202,Z7003,(R u1 Z18 1)⟩,⟨(R Z907 u20 20),Z4154,Z7785,(R Z907 u20 20)⟩,⟨(R u93 Z1592 93),Z5146,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u45 Z2339 45),Z6152,(R u45 Z2339 45),(R u45 Z2339 45)⟩⟩,⟨⟨Z177,Z3489,Z7238,Z177⟩,⟨Z1105,Z4452,Z1105,Z1105⟩,⟨Z1848,(R Z5383 u20 20),Z1848,Z1848⟩,⟨(R u49 Z2527 49),(R Z6488 u88 88),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z354,Z3675,Z7492,Z354⟩,⟨(R u93 Z1293 93),Z4731,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u39 Z1986 39),Z5606,(R u39 Z1986 39),(R u39 Z1986 39)⟩,⟨(R u113 Z2714 113),Z6728,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u79 Z555 79),Z3861,(R Z7646 u88 88),(R u79 Z555 79)⟩,⟨Z1440,Z4866,Z1440,Z1440⟩,⟨Z2180,Z5801,Z2180,Z2180⟩,⟨(R u124 Z2975 124),Z6859,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩⟩,⟨⟨⟨Z35,(R Z3258 u128 128),(R Z7083 u88 88),Z35⟩,⟨Z953,Z4187,Z7846,Z953⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5178,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u45 (R u39 Z2393 39) 45),Z6217,(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩⟩,⟨⟨(R u65 Z227 65),Z3534,Z7260,(R u65 Z227 65)⟩,⟨Z1139,Z4528,Z1139,Z1139⟩,⟨Z1867,Z5441,Z1867,Z1867⟩,⟨Z2574,Z6548,Z2574,Z2574⟩⟩,⟨⟨(R u16 Z371 16),Z3716,Z7516,(R u16 Z371 16)⟩,⟨Z1342,(R Z4786 u20 20),Z1342,Z1342⟩,⟨(R u39 Z2034 39),Z5657,(R u39 Z2034 39),(R u39 Z2034 39)⟩,⟨(R u120 Z2773 120),Z6761,(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z3886,(R (R Z7684 u88 88) u128 128),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u29 Z1478 29),(R Z5075 u20 20),(R u29 Z1478 29),(R u29 Z1478 29)⟩,⟨(R u108 Z2220 108),Z5902,(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨Z3011,Z6895,Z3011,Z3011⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3326,Z7143,(R u65 Z67 65)⟩,⟨Z985,(R Z4296 u20 20),Z985,Z985⟩,⟨Z1759,(R Z5333 u20 20),Z1759,Z1759⟩,⟨(R (R Z2485 u80 80) u128 128),(R Z6292 u128 128),(R (R Z2485 u80 80) u128 128),(R (R Z2485 u80 80) u128 128)⟩⟩,⟨⟨Z275,Z3572,Z7312,Z275⟩,⟨Z1165,Z4567,Z1165,Z1165⟩,⟨Z1941,Z5494,Z1941,Z1941⟩,⟨(R u113 Z2612 113),Z6616,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u1 Z415 1),Z3761,Z7542,(R u1 Z415 1)⟩,⟨Z1369,Z4812,Z1369,Z1369⟩,⟨Z2083,Z5708,Z2083,Z2083⟩,⟨(R u120 Z2822 120),Z6810,(R u120 Z2822 120),(R u120 Z2822 120)⟩⟩,⟨⟨(R u79 Z767 79),Z4007,(R Z7711 u128 128),(R u79 Z767 79)⟩,⟨(R u29 Z1502 29),Z5095,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u108 (R Z2290 u76 76) 108),Z6008,(R u108 (R Z2290 u76 76) 108),(R u108 (R Z2290 u76 76) 108)⟩,⟨(R u124 Z3034 124),Z6948,(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3375,(R Z7187 u128 128),(R u1 Z104 1)⟩,⟨Z1039,Z4395,Z1039,Z1039⟩,⟨Z1815,(R Z5357 u20 20),Z1815,Z1815⟩,⟨(R u113 Z2510 113),Z6432,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z296,Z3619,Z7362,Z296⟩,⟨Z1200,Z4655,Z1200,Z1200⟩,⟨Z1963,Z5540,Z1963,Z1963⟩,⟨(R u120 Z2661 120),Z6696,(R u120 Z2661 120),(R u120 Z2661 120)⟩⟩,⟨⟨Z495,Z3811,Z7603,Z495⟩,⟨Z1400,Z4842,Z1400,Z1400⟩,⟨Z2153,Z5741,Z2153,Z2153⟩,⟨(R u113 Z2927 113),(R Z6838 u128 128),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u16 Z797 16),(R Z4126 u20 20),Z7746,(R u16 Z797 16)⟩,⟨(R u93 Z1535 93),Z5118,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 Z2319 109),Z6081,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3105,(R Z6974 u88 88),Z3105,Z3105⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z3208 u128 128),(R Z7008 u128 128),(R u65 Z22 65)⟩,⟨Z923,Z4163,Z7794,Z923⟩,⟨Z1606,Z5151,Z1606,Z1606⟩,⟨(R u109 Z2359 109),(R Z6168 u128 128),(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨Z186,Z3496,Z7243,Z186⟩,⟨Z1109,Z4479,Z1109,Z1109⟩,⟨(R u108 Z1852 108),(R Z5398 u20 20),(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨(R u49 Z2531 49),Z6500,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z359,Z3682,(R Z7501 u88 88),Z359⟩,⟨Z1316,Z4755,Z1316,Z1316⟩,⟨(R u39 Z1994 39),Z5616,(R u39 Z1994 39),(R u39 Z1994 39)⟩,⟨Z2734,Z6737,Z2734,Z2734⟩⟩,⟨⟨(R u16 (R u12 Z566 12) 16),Z3874,(R (R Z7651 u88 88) u128 128),(R u16 (R u12 Z566 12) 16)⟩,⟨(R u124 Z1446 124),Z4871,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨Z2203,Z5810,Z2203,Z2203⟩,⟨(R u124 Z2983 124),Z6869,(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3263,Z7087,(R u1 Z39 1)⟩,⟨(R Z959 u20 20),(R Z4262 u20 20),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5186,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u109 Z2411 109),(R Z6232 u128 128),(R u109 Z2411 109),(R u109 Z2411 109)⟩⟩,⟨⟨Z247,Z3542,Z7267,Z247⟩,⟨(R Z1143 u88 88),Z4533,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u45 (R u39 Z1885 39) 45),Z5449,(R u45 (R u39 Z1885 39) 45),(R u45 (R u39 Z1885 39) 45)⟩,⟨(R u49 Z2578 49),Z6564,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z383,Z3722,Z7523,Z383⟩,⟨Z1348,(R Z4790 u20 20),Z1348,Z1348⟩,⟨Z2041,Z5665,Z2041,Z2041⟩,⟨Z2777,Z6768,Z2777,Z2777⟩⟩,⟨⟨Z688,Z3955,Z7692,Z688⟩,⟨(R u93 Z1485 93),(R Z5079 u20 20),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u108 Z2225 108),Z5956,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨Z3018,Z6903,Z3018,Z3018⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3335,Z7165,(R u65 Z71 65)⟩,⟨Z1018,(R Z4312 u20 20),Z1018,Z1018⟩,⟨Z1763,(R Z5339 u20 20),Z1763,Z1763⟩,⟨(R u49 Z2494 49),Z6368,(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨Z282,Z3579,(R Z7334 u88 88),Z282⟩,⟨Z1173,Z4584,Z1173,Z1173⟩,⟨Z1947,Z5510,Z1947,Z1947⟩,⟨(R u113 Z2616 113),Z6656,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u65 Z446 65),Z3767,Z7552,(R u65 Z446 65)⟩,⟨Z1381,Z4817,Z1381,Z1381⟩,⟨(R u45 Z2096 45),Z5715,(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨(R u120 Z2872 120),(R Z6821 u88 88),(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩,⟨⟨(R (R u79 (R Z773 u77 77) 79) u80 80),Z4015,(R Z7722 u128 128),(R (R u79 (R Z773 u77 77) 79) u80 80)⟩,⟨(R u29 Z1507 29),Z5101,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 Z2302 45),Z6024,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3051,Z6953,Z3051,Z3051⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3417,Z7207,(R u65 Z118 65)⟩,⟨(R u29 Z1044 29),Z4404,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1821,(R Z5364 u20 20),Z1821,Z1821⟩,⟨(R u113 Z2514 113),(R Z6448 u128 128),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z300,Z3635,Z7367,Z300⟩,⟨Z1215,Z4675,Z1215,Z1215⟩,⟨Z1969,Z5567,Z1969,Z1969⟩,⟨(R u120 Z2666 120),(R Z6712 u128 128),(R u120 Z2666 120),(R u120 Z2666 120)⟩⟩,⟨⟨Z505,Z3823,Z7621,Z505⟩,⟨Z1407,Z4848,Z1407,Z1407⟩,⟨(R Z2158 u44 44),Z5752,(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨Z2942,Z6843,Z2942,Z2942⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4136,(R Z7758 u128 128),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1554 29),Z5127,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2325 109),Z6096,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u45 (R u29 Z3125 29) 45),Z6982,(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3158,(R Z6991 u128 128),(R u1 Z4 1)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4144,Z7770,(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1568 29),Z5136,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u45 Z2332 45),Z6120,(R u45 Z2332 45),(R u45 Z2332 45)⟩⟩,⟨⟨(R u65 Z129 65),Z3452,(R Z7229 u88 88),(R u65 Z129 65)⟩,⟨(R u93 Z1076 93),Z4430,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1830,(R Z5372 u20 20),Z1830,Z1830⟩,⟨(R u113 Z2519 113),(R Z6464 u88 88),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u79 Z331 79),Z3649,Z7373,(R u79 Z331 79)⟩,⟨Z1254,Z4702,Z1254,Z1254⟩,⟨Z1975,Z5589,Z1975,Z1975⟩,⟨(R u120 Z2673 120),(R Z6719 u88 88),(R u120 Z2673 120),(R u120 Z2673 120)⟩⟩,⟨⟨(R Z511 u76 76),Z3847,(R Z7635 u88 88),(R Z511 u76 76)⟩,⟨Z1412,Z4854,Z1412,Z1412⟩,⟨(R u108 Z2166 108),Z5778,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨Z2964,Z6850,Z2964,Z2964⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3228,(R Z7026 u128 128),(R u65 Z27 65)⟩,⟨Z928,Z4170,(R Z7807 u128 128),Z928⟩,⟨Z1628,Z5159,Z1628,Z1628⟩,⟨(R u109 Z2364 109),Z6196,(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨(R Z192 u76 76),Z3505,Z7252,(R Z192 u76 76)⟩,⟨Z1119,Z4514,Z1119,Z1119⟩,⟨Z1857,(R Z5411 u20 20),Z1857,Z1857⟩,⟨(R u113 Z2552 113),Z6524,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u16 Z364 16),Z3691,(R Z7507 u88 88),(R u16 Z364 16)⟩,⟨Z1328,Z4761,Z1328,Z1328⟩,⟨(R u39 Z2000 39),Z5633,(R u39 Z2000 39),(R u39 Z2000 39)⟩,⟨(R Z2756 u56 56),Z6753,(R Z2756 u56 56),(R Z2756 u56 56)⟩⟩,⟨⟨(R u12 Z573 12),Z3879,(R Z7657 u88 88),(R u12 Z573 12)⟩,⟨(R u124 Z1457 124),Z4889,(R u124 Z1457 124),(R u124 Z1457 124)⟩,⟨(R Z2211 u44 44),Z5855,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R u124 Z2988 124),(R Z6877 u128 128),(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z3289 u56 56) u60 60),(R Z7094 u128 128),(R u1 Z44 1)⟩,⟨Z969,(R Z4276 u20 20),Z969,Z969⟩,⟨Z1723,(R Z5318 u20 20),Z1723,Z1723⟩,⟨Z2435,Z6256,Z2435,Z2435⟩⟩,⟨⟨Z263,Z3550,Z7281,Z263⟩,⟨Z1148,Z4547,Z1148,Z1148⟩,⟨Z1924,Z5462,Z1924,Z1924⟩,⟨(R u49 Z2589 49),Z6588,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R Z402 u88 88),Z3738,Z7534,(R Z402 u88 88)⟩,⟨Z1355,(R Z4798 u20 20),Z1355,Z1355⟩,⟨(R u120 Z2070 120),Z5675,(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨(R u39 Z2803 39),Z6774,(R u39 Z2803 39),(R u39 Z2803 39)⟩⟩,⟨⟨Z716,(R Z3988 u20 20),Z7699,Z716⟩,⟨(R u93 Z1492 93),(R Z5087 u20 20),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u108 Z2270 108),(R Z5984 u88 88),(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨(R u124 Z3026 124),Z6911,(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3353,Z7178,(R u1 Z91 1)⟩,⟨Z1029,Z4347,Z1029,Z1029⟩,⟨(R u39 Z1783 39),(R Z5345 u20 20),(R u39 Z1783 39),(R u39 Z1783 39)⟩,⟨(R u49 Z2499 49),(R Z6401 u88 88),(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨Z288,Z3593,Z7349,Z288⟩,⟨Z1192,Z4602,Z1192,Z1192⟩,⟨Z1953,Z5527,Z1953,Z1953⟩,⟨(R (R (R Z2650 u20 20) u56 56) u60 60),Z6676,(R (R (R Z2650 u20 20) u56 56) u60 60),(R (R (R Z2650 u20 20) u56 56) u60 60)⟩⟩,⟨⟨(R u12 Z472 12),Z3795,(R Z7568 u88 88),(R u12 Z472 12)⟩,⟨Z1386,Z4829,Z1386,Z1386⟩,⟨(R u109 Z2122 109),Z5723,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R (R u120 (R Z2890 u88 88) 120) u128 128),Z6829,(R (R u120 (R Z2890 u88 88) 120) u128 128),(R (R u120 (R Z2890 u88 88) 120) u128 128)⟩⟩,⟨⟨(R u16 (R u12 Z790 12) 16),Z4030,Z7738,(R u16 (R u12 Z790 12) 16)⟩,⟨(R u93 Z1528 93),Z5106,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2310 45),Z6052,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R u124 Z3087 124),Z6962,(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3181,Z6999,(R u1 Z8 1)⟩,⟨(R Z904 u20 20),Z4150,Z7774,(R Z904 u20 20)⟩,⟨(R u93 Z1583 93),Z5141,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u45 Z2336 45),Z6136,(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨(R Z164 u20 20),Z3458,(R Z7234 u88 88),(R Z164 u20 20)⟩,⟨Z1091,Z4447,Z1091,Z1091⟩,⟨(R Z1840 u44 44),(R Z5377 u20 20),(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨(R u49 Z2524 49),(R Z6480 u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u79 Z343 79),Z3671,Z7386,(R u79 Z343 79)⟩,⟨(R u93 Z1286 93),Z4707,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u39 Z1982 39),Z5601,(R u39 Z1982 39),(R u39 Z1982 39)⟩,⟨Z2705,Z6723,Z2705,Z2705⟩⟩,⟨⟨(R Z538 u15 15),Z3855,(R (R Z7642 u88 88) u128 128),(R Z538 u15 15)⟩,⟨(R u12 Z1419 12),Z4861,(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨(R u108 Z2176 108),Z5796,(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨(R Z2968 u60 60),(R Z6855 u128 128),(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3235,Z7039,(R u65 Z31 65)⟩,⟨Z933,Z4183,Z7840,Z933⟩,⟨(R (R (R Z1656 u80 80) u88 88) u128 128),Z5172,(R (R (R Z1656 u80 80) u88 88) u128 128),(R (R (R Z1656 u80 80) u88 88) u128 128)⟩,⟨(R u45 Z2383 45),Z6212,(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨Z218,Z3530,(R Z7256 u128 128),Z218⟩,⟨Z1128,Z4520,Z1128,Z1128⟩,⟨(R u108 Z1861 108),Z5426,(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨(R u113 Z2556 113),Z6536,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u16 Z368 16),Z3712,(R (R Z7511 u88 88) u128 128),(R u16 Z368 16)⟩,⟨Z1333,Z4767,Z1333,Z1333⟩,⟨Z2030,Z5653,Z2030,Z2030⟩,⟨(R u120 Z2764 120),Z6758,(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨(R u16 (R u12 Z582 12) 16),Z3883,(R (R Z7666 u88 88) u128 128),(R u16 (R u12 Z582 12) 16)⟩,⟨(R u29 Z1473 29),Z4897,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2215,Z5874,Z2215,Z2215⟩,⟨Z2992,(R Z6889 u88 88),Z2992,Z2992⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3319,Z7123,(R u65 Z64 65)⟩,⟨Z980,(R Z4288 u20 20),Z980,Z980⟩,⟨Z1736,(R Z5329 u20 20),Z1736,Z1736⟩,⟨(R Z2456 u44 44),Z6276,(R Z2456 u44 44),(R Z2456 u44 44)⟩⟩,⟨⟨Z268,Z3568,(R Z7291 u128 128),Z268⟩,⟨Z1155,Z4551,Z1155,Z1155⟩,⟨Z1936,Z5472,Z1936,Z1936⟩,⟨(R u113 Z2603 113),(R Z6600 u128 128),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z406,Z3758,(R Z7538 u128 128),Z406⟩,⟨Z1359,Z4807,Z1359,Z1359⟩,⟨(R u120 Z2075 120),Z5693,(R u120 Z2075 120),(R u120 Z2075 120)⟩,⟨(R u120 Z2817 120),Z6798,(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨(R (R Z720 u77 77) u80 80),Z3999,Z7706,(R (R Z720 u77 77) u80 80)⟩,⟨(R u93 (R Z1499 u77 77) 93),Z5091,(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,⟨(R u124 (R u108 Z2280 108) 124),Z5993,(R u124 (R u108 Z2280 108) 124),(R u124 (R u108 Z2280 108) 124)⟩,⟨(R u124 Z3031 124),Z6926,(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3368,Z7183,(R u1 Z101 1)⟩,⟨(R Z1036 u88 88),Z4371,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R Z1812 u103 103),(R Z5352 u20 20),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2507 113),Z6416,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z293,Z3613,Z7357,Z293⟩,⟨(R Z1197 u88 88),Z4616,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z1960,Z5535,Z1960,Z1960⟩,⟨(R (R (R Z2654 u20 20) u56 56) u60 60),Z6684,(R (R (R Z2654 u20 20) u56 56) u60 60),(R (R (R Z2654 u20 20) u56 56) u60 60)⟩⟩,⟨⟨Z484,Z3803,Z7589,Z484⟩,⟨Z1394,Z4838,Z1394,Z1394⟩,⟨Z2144,Z5736,Z2144,Z2144⟩,⟨(R u49 Z2901 49),Z6834,(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩,⟨⟨(R u16 (R u12 Z794 12) 16),Z4044,Z7743,(R u16 (R u12 Z794 12) 16)⟩,⟨(R u93 Z1532 93),Z5114,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2315 109),Z6068,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u124 (R u108 Z3094 108) 124),(R Z6971 u88 88),(R u124 (R u108 Z3094 108) 124),(R u124 (R u108 Z3094 108) 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z3205 u128 128),Z7004,(R u65 Z19 65)⟩,⟨Z920,Z4155,(R Z7786 u128 128),Z920⟩,⟨(R u93 (R u79 Z1593 79) 93),Z5147,(R u93 (R u79 Z1593 79) 93),(R u93 (R u79 Z1593 79) 93)⟩,⟨(R u109 Z2356 109),Z6156,(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨Z179,Z3491,Z7239,Z179⟩,⟨Z1106,Z4470,Z1106,Z1106⟩,⟨(R u108 Z1849 108),(R Z5385 u20 20),(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R u49 Z2528 49),(R (R Z6492 u88 88) u128 128),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z356,Z3677,Z7493,Z356⟩,⟨(R u93 Z1299 93),Z4732,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u39 Z1987 39),Z5607,(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨(R u113 Z2719 113),Z6729,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u79 Z556 79),Z3866,(R Z7647 u88 88),(R u79 Z556 79)⟩,⟨Z1441,Z4867,Z1441,Z1441⟩,⟨Z2182,Z5802,Z2182,Z2182⟩,⟨(R u124 Z2976 124),Z6860,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z3259 u128 128),Z7084,(R u1 Z36 1)⟩,⟨Z954,Z4188,(R Z7848 u128 128),Z954⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5181,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u45 Z2394 45),Z6220,(R u45 Z2394 45),(R u45 Z2394 45)⟩⟩,⟨⟨(R u65 Z232 65),Z3536,Z7262,(R u65 Z232 65)⟩,⟨Z1140,Z4530,Z1140,Z1140⟩,⟨Z1871,Z5443,Z1871,Z1871⟩,⟨Z2575,Z6552,Z2575,Z2575⟩⟩,⟨⟨Z372,Z3718,Z7517,Z372⟩,⟨Z1343,(R Z4787 u20 20),Z1343,Z1343⟩,⟨(R u39 Z2035 39),Z5658,(R u39 Z2035 39),(R u39 Z2035 39)⟩,⟨(R u120 Z2774 120),Z6762,(R u120 Z2774 120),(R u120 Z2774 120)⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),Z3887,Z7688,(R u45 (R u29 Z638 29) 45)⟩,⟨(R u29 Z1480 29),(R Z5076 u20 20),(R u29 Z1480 29),(R u29 Z1480 29)⟩,⟨(R u108 Z2222 108),Z5922,(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨Z3012,Z6896,Z3012,Z3012⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3327,Z7150,(R u65 Z68 65)⟩,⟨Z986,(R Z4306 u20 20),Z986,Z986⟩,⟨Z1760,(R Z5334 u20 20),Z1760,Z1760⟩,⟨(R u49 Z2490 49),(R Z6353 u88 88),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z276,Z3574,Z7314,Z276⟩,⟨Z1167,Z4571,Z1167,Z1167⟩,⟨Z1943,Z5501,Z1943,Z1943⟩,⟨(R u113 Z2613 113),Z6620,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3762,Z7543,(R u65 Z434 65)⟩,⟨Z1370,Z4813,Z1370,Z1370⟩,⟨(R u45 Z2084 45),Z5710,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R Z2839 u103 103),(R Z6818 u88 88),(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨(R u79 Z768 79),Z4008,Z7718,(R u79 Z768 79)⟩,⟨(R u29 Z1504 29),Z5096,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u45 Z2298 45),Z6012,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u124 Z3035 124),Z6949,(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3378,(R Z7203 u88 88),(R u65 Z115 65)⟩,⟨(R Z1040 u88 88),Z4399,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R Z1817 u103 103),(R Z5358 u20 20),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2511 113),Z6436,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z297,Z3620,Z7364,Z297⟩,⟨Z1203,Z4656,Z1203,Z1203⟩,⟨Z1966,Z5541,Z1966,Z1966⟩,⟨(R u124 Z2662 124),(R Z6700 u128 128),(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨Z502,Z3813,Z7610,Z502⟩,⟨Z1402,Z4843,Z1402,Z1402⟩,⟨Z2154,Z5742,Z2154,Z2154⟩,⟨(R u113 Z2928 113),Z6839,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u16 (R Z801 u15 15) 16),Z4131,(R Z7747 u128 128),(R u16 (R Z801 u15 15) 16)⟩,⟨(R u93 Z1536 93),Z5121,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u109 Z2320 109),Z6084,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z6976 u88 88),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3209,Z7014,(R u65 Z23 65)⟩,⟨Z924,Z4164,(R Z7795 u128 128),Z924⟩,⟨(R u16 Z1623 16),Z5152,(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R u109 Z2360 109),Z6184,(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨(R Z188 u76 76),Z3498,(R Z7247 u128 128),(R Z188 u76 76)⟩,⟨Z1111,Z4487,Z1111,Z1111⟩,⟨(R u108 Z1853 108),(R Z5401 u20 20),(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R u49 Z2532 49),Z6504,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z360,Z3683,(R Z7502 u88 88),Z360⟩,⟨Z1321,Z4756,Z1321,Z1321⟩,⟨(R u39 Z1995 39),Z5618,(R u39 Z1995 39),(R u39 Z1995 39)⟩,⟨Z2742,Z6748,Z2742,Z2742⟩⟩,⟨⟨(R u12 Z567 12),Z3875,(R Z7652 u88 88),(R u12 Z567 12)⟩,⟨(R u124 Z1448 124),Z4874,(R u124 Z1448 124),(R u124 Z1448 124)⟩,⟨Z2205,Z5816,Z2205,Z2205⟩,⟨(R u124 Z2984 124),Z6872,(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3267,Z7089,(R u1 Z40 1)⟩,⟨(R Z960 u20 20),(R Z4270 u20 20),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5192,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u109 (R u79 Z2412 79) 109),Z6240,(R u109 (R u79 Z2412 79) 109),(R u109 (R u79 Z2412 79) 109)⟩⟩,⟨⟨Z256,Z3543,Z7268,Z256⟩,⟨(R Z1144 u88 88),Z4534,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u45 (R u39 Z1886 39) 45),Z5454,(R u45 (R u39 Z1886 39) 45),(R u45 (R u39 Z1886 39) 45)⟩,⟨(R u49 Z2579 49),(R Z6568 u128 128),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z386,Z3724,Z7525,Z386⟩,⟨Z1349,(R Z4792 u20 20),Z1349,Z1349⟩,⟨Z2043,Z5666,Z2043,Z2043⟩,⟨Z2780,Z6769,Z2780,Z2780⟩⟩,⟨⟨Z689,Z3978,Z7694,Z689⟩,⟨(R u93 Z1486 93),(R Z5081 u20 20),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2231,Z5960,Z2231,Z2231⟩,⟨Z3019,(R Z6905 u88 88),Z3019,Z3019⟩⟩⟩,⟨⟨⟨Z87,Z3337,(R Z7169 u128 128),Z87⟩,⟨Z1019,Z4318,Z1019,Z1019⟩,⟨Z1765,(R Z5340 u20 20),Z1765,Z1765⟩,⟨(R u49 Z2495 49),Z6369,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z284,Z3581,Z7343,Z284⟩,⟨Z1174,Z4587,Z1174,Z1174⟩,⟨Z1948,Z5516,Z1948,Z1948⟩,⟨(R u113 Z2617 113),Z6660,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u65 Z447 65),Z3773,Z7553,(R u65 Z447 65)⟩,⟨Z1382,Z4821,Z1382,Z1382⟩,⟨(R u109 Z2110 109),Z5716,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u120 Z2878 120),(R Z6823 u88 88),(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩,⟨⟨(R (R u79 (R Z774 u77 77) 79) u80 80),Z4016,Z7725,(R (R u79 (R Z774 u77 77) 79) u80 80)⟩,⟨(R u29 Z1508 29),Z5102,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 Z2303 45),(R Z6028 u128 128),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R u124 Z3080 124),Z6954,(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3422,Z7217,(R u65 Z125 65)⟩,⟨(R u29 Z1051 29),Z4422,(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z1822,(R Z5366 u20 20),Z1822,Z1822⟩,⟨(R u113 Z2515 113),(R Z6452 u88 88),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u39 Z310 39),Z3637,Z7368,(R u39 Z310 39)⟩,⟨(R (R Z1223 u20 20) u56 56),Z4676,(R (R Z1223 u20 20) u56 56),(R (R Z1223 u20 20) u56 56)⟩,⟨Z1971,Z5572,Z1971,Z1971⟩,⟨(R u120 Z2667 120),Z6713,(R u120 Z2667 120),(R u120 Z2667 120)⟩⟩,⟨⟨(R Z506 u76 76),Z3830,Z7625,(R Z506 u76 76)⟩,⟨Z1408,Z4849,Z1408,Z1408⟩,⟨(R Z2159 u44 44),Z5760,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨Z2946,Z6845,Z2946,Z2946⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4138,Z7761,(R u49 (R u1 Z849 1) 49)⟩,⟨(R u29 Z1555 29),Z5128,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 (R Z2328 u77 77) 109),(R Z6100 u128 128),(R u109 (R Z2328 u77 77) 109),(R u109 (R Z2328 u77 77) 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z6983,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3169,Z6992,(R u1 Z5 1)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4146,Z7771,(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1580 93),Z5137,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u45 Z2333 45),(R Z6124 u88 88),(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨(R u65 Z130 65),Z3454,(R Z7230 u88 88),(R u65 Z130 65)⟩,⟨(R u93 Z1077 93),Z4431,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1831,(R Z5373 u20 20),Z1831,Z1831⟩,⟨(R u113 Z2521 113),(R Z6472 u88 88),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z332,Z3651,Z7375,Z332⟩,⟨(R u29 Z1255 29),Z4703,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1976,Z5593,Z1976,Z1976⟩,⟨(R u124 Z2674 124),Z6720,(R u124 Z2674 124),(R u124 Z2674 124)⟩⟩,⟨⟨Z512,Z3848,(R Z7637 u88 88),Z512⟩,⟨Z1413,Z4857,Z1413,Z1413⟩,⟨Z2171,Z5781,Z2171,Z2171⟩,⟨Z2965,Z6851,Z2965,Z2965⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3229,Z7029,(R u65 Z28 65)⟩,⟨Z930,Z4171,Z7810,Z930⟩,⟨(R (R Z1653 u80 80) u88 88),Z5160,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u109 Z2365 109),Z6200,(R u109 Z2365 109),(R u109 Z2365 109)⟩⟩,⟨⟨(R Z193 u76 76),Z3506,Z7253,(R Z193 u76 76)⟩,⟨Z1120,Z4515,Z1120,Z1120⟩,⟨(R u108 Z1858 108),(R Z5417 u20 20),(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨(R u113 Z2553 113),Z6528,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z365,Z3707,(R Z7508 u88 88),Z365⟩,⟨Z1329,Z4762,Z1329,Z1329⟩,⟨(R u39 Z2001 39),Z5638,(R u39 Z2001 39),(R u39 Z2001 39)⟩,⟨(R Z2757 u56 56),Z6754,(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨(R u16 (R u12 Z576 12) 16),Z3880,(R Z7658 u88 88),(R u16 (R u12 Z576 12) 16)⟩,⟨(R Z1460 u76 76),Z4892,(R Z1460 u76 76),(R Z1460 u76 76)⟩,⟨(R Z2212 u44 44),Z5856,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z2989,(R Z6882 u128 128),Z2989,Z2989⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z3290 u56 56) u60 60),(R Z7106 u128 128),(R u1 Z45 1)⟩,⟨Z970,(R Z4278 u20 20),Z970,Z970⟩,⟨Z1730,(R Z5322 u20 20),Z1730,Z1730⟩,⟨(R u16 Z2445 16),Z6260,(R u16 Z2445 16),(R u16 Z2445 16)⟩⟩,⟨⟨Z265,Z3563,Z7284,Z265⟩,⟨Z1149,Z4548,Z1149,Z1149⟩,⟨Z1930,Z5463,Z1930,Z1930⟩,⟨(R u49 Z2590 49),Z6592,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R (R Z403 u80 80) u88 88),Z3739,Z7535,(R (R Z403 u80 80) u88 88)⟩,⟨Z1356,Z4802,Z1356,Z1356⟩,⟨Z2071,Z5678,Z2071,Z2071⟩,⟨(R u39 Z2807 39),Z6775,(R u39 Z2807 39),(R u39 Z2807 39)⟩⟩,⟨⟨Z717,Z3991,Z7700,Z717⟩,⟨(R u93 Z1493 93),Z5088,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u124 (R u108 Z2271 108) 124),Z5988,(R u124 (R u108 Z2271 108) 124),(R u124 (R u108 Z2271 108) 124)⟩,⟨(R u124 Z3028 124),(R Z6916 u128 128),(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3357,Z7179,(R u1 Z92 1)⟩,⟨Z1030,Z4350,Z1030,Z1030⟩,⟨Z1789,(R Z5346 u20 20),Z1789,Z1789⟩,⟨(R u49 Z2502 49),(R Z6404 u88 88),(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨Z289,Z3594,Z7353,Z289⟩,⟨Z1193,Z4603,Z1193,Z1193⟩,⟨Z1954,Z5531,Z1954,Z1954⟩,⟨(R (R Z2651 u20 20) u56 56),Z6680,(R (R Z2651 u20 20) u56 56),(R (R Z2651 u20 20) u56 56)⟩⟩,⟨⟨(R u12 Z473 12),Z3797,(R Z7569 u88 88),(R u12 Z473 12)⟩,⟨Z1388,Z4831,Z1388,Z1388⟩,⟨(R u109 Z2128 109),Z5724,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R (R u120 (R Z2891 u88 88) 120) u128 128),Z6830,(R (R u120 (R Z2891 u88 88) 120) u128 128),(R (R u120 (R Z2891 u88 88) 120) u128 128)⟩⟩,⟨⟨(R u16 Z791 16),Z4031,Z7739,(R u16 Z791 16)⟩,⟨(R u93 Z1529 93),Z5109,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u45 Z2312 45),(R Z6056 u88 88),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u124 (R u108 Z3088 108) 124),Z6965,(R u124 (R u108 Z3088 108) 124),(R u124 (R u108 Z3088 108) 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3182,(R Z7000 u128 128),(R u1 Z11 1)⟩,⟨(R Z905 u20 20),Z4151,(R Z7775 u128 128),(R Z905 u20 20)⟩,⟨(R u93 Z1590 93),Z5142,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u45 Z2337 45),Z6140,(R u45 Z2337 45),(R u45 Z2337 45)⟩⟩,⟨⟨Z173,Z3469,(R Z7236 u88 88),Z173⟩,⟨Z1095,Z4450,Z1095,Z1095⟩,⟨Z1845,(R Z5380 u20 20),Z1845,Z1845⟩,⟨(R u49 Z2525 49),(R Z6481 u88 88),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R Z349 u103 103),Z3672,Z7390,(R Z349 u103 103)⟩,⟨(R u93 Z1287 93),Z4708,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u39 Z1983 39),Z5602,(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨(R u113 Z2708 113),Z6725,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u79 Z550 79),Z3856,(R Z7643 u88 88),(R u79 Z550 79)⟩,⟨(R u12 Z1425 12),Z4862,(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨(R u108 Z2177 108),Z5797,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R Z2970 u60 60),Z6857,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3237,Z7054,(R u65 Z32 65)⟩,⟨Z934,Z4184,(R Z7842 u128 128),Z934⟩,⟨(R (R (R Z1657 u80 80) u88 88) u128 128),Z5173,(R (R (R Z1657 u80 80) u88 88) u128 128),(R (R (R Z1657 u80 80) u88 88) u128 128)⟩,⟨(R u45 (R u39 Z2384 39) 45),Z6213,(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩⟩,⟨⟨(R u65 Z221 65),Z3531,Z7257,(R u65 Z221 65)⟩,⟨Z1131,Z4526,Z1131,Z1131⟩,⟨(R u108 Z1862 108),Z5434,(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨(R u113 Z2557 113),Z6537,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z369,Z3713,Z7513,Z369⟩,⟨Z1335,(R Z4784 u20 20),Z1335,Z1335⟩,⟨(R u39 Z2031 39),Z5654,(R u39 Z2031 39),(R u39 Z2031 39)⟩,⟨(R u120 Z2771 120),Z6759,(R u120 Z2771 120),(R u120 Z2771 120)⟩⟩,⟨⟨(R (R u12 Z589 12) u44 44),Z3884,(R Z7676 u88 88),(R (R u12 Z589 12) u44 44)⟩,⟨(R u29 Z1475 29),Z4903,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u108 Z2217 108),Z5886,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z2997,Z6891,Z2997,Z2997⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3320,Z7135,(R u65 Z65 65)⟩,⟨Z983,(R Z4294 u20 20),Z983,Z983⟩,⟨Z1749,(R Z5330 u20 20),Z1749,Z1749⟩,⟨(R u108 Z2466 108),Z6280,(R u108 Z2466 108),(R u108 Z2466 108)⟩⟩,⟨⟨Z269,Z3569,(R Z7308 u88 88),Z269⟩,⟨Z1158,Z4552,Z1158,Z1158⟩,⟨Z1937,Z5476,Z1937,Z1937⟩,⟨(R u113 Z2604 113),Z6608,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u1 Z408 1),Z3759,Z7540,(R u1 Z408 1)⟩,⟨Z1360,Z4808,Z1360,Z1360⟩,⟨(R u120 Z2076 120),Z5700,(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨(R u120 Z2818 120),Z6804,(R u120 Z2818 120),(R u120 Z2818 120)⟩⟩,⟨⟨(R (R Z721 u77 77) u80 80),Z4003,Z7707,(R (R Z721 u77 77) u80 80)⟩,⟨Z1500,Z5092,Z1500,Z1500⟩,⟨(R u124 (R u108 Z2282 108) 124),Z5996,(R u124 (R u108 Z2282 108) 124),(R u124 (R u108 Z2282 108) 124)⟩,⟨(R u124 Z3032 124),Z6946,(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3372,Z7184,(R u1 Z102 1)⟩,⟨(R Z1037 u88 88),Z4380,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R Z1813 u103 103),(R Z5353 u20 20),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2508 113),Z6420,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z294,Z3614,Z7360,Z294⟩,⟨(R Z1198 u88 88),Z4619,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z1961,Z5536,Z1961,Z1961⟩,⟨(R u124 (R u120 Z2659 120) 124),(R Z6688 u128 128),(R u124 (R u120 Z2659 120) 124),(R u124 (R u120 Z2659 120) 124)⟩⟩,⟨⟨Z491,Z3806,Z7595,Z491⟩,⟨Z1395,Z4839,Z1395,Z1395⟩,⟨Z2145,Z5737,Z2145,Z2145⟩,⟨Z2916,Z6835,Z2916,Z2916⟩⟩,⟨⟨(R u16 (R u12 Z795 12) 16),Z4047,Z7744,(R u16 (R u12 Z795 12) 16)⟩,⟨(R u93 Z1533 93),Z5116,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 Z2316 109),Z6072,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u124 (R u108 Z3098 108) 124),(R Z6972 u88 88),(R u124 (R u108 Z3098 108) 124),(R u124 (R u108 Z3098 108) 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z3206 u128 128),Z7006,(R u65 Z20 65)⟩,⟨Z921,Z4156,Z7789,Z921⟩,⟨(R u93 Z1594 93),Z5148,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u109 Z2357 109),Z6164,(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨Z180,Z3493,Z7240,Z180⟩,⟨Z1107,Z4471,Z1107,Z1107⟩,⟨Z1850,(R Z5388 u20 20),Z1850,Z1850⟩,⟨(R u49 Z2529 49),Z6496,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z357,Z3679,Z7495,Z357⟩,⟨Z1304,(R Z4752 u20 20),Z1304,Z1304⟩,⟨(R u39 Z1989 39),Z5610,(R u39 Z1989 39),(R u39 Z1989 39)⟩,⟨(R u113 Z2720 113),(R Z6730 u128 128),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u79 Z557 79),Z3868,(R Z7648 u88 88),(R u79 Z557 79)⟩,⟨(R u124 Z1443 124),Z4869,(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨Z2187,Z5805,Z2187,Z2187⟩,⟨Z2978,Z6861,Z2978,Z2978⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z3260 u128 128),Z7085,(R u1 Z37 1)⟩,⟨(R Z957 u20 20),(R Z4254 u20 20),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5182,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u45 (R u39 Z2396 39) 45),Z6224,(R u45 (R u39 Z2396 39) 45),(R u45 (R u39 Z2396 39) 45)⟩⟩,⟨⟨(R u65 Z233 65),Z3538,Z7263,(R u65 Z233 65)⟩,⟨Z1141,Z4531,Z1141,Z1141⟩,⟨(R u45 (R u39 Z1873 39) 45),Z5445,(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨(R u49 Z2576 49),Z6556,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u16 Z373 16),Z3719,Z7518,(R u16 Z373 16)⟩,⟨Z1344,(R Z4788 u20 20),Z1344,Z1344⟩,⟨(R u39 Z2037 39),Z5661,(R u39 Z2037 39),(R u39 Z2037 39)⟩,⟨(R u120 Z2775 120),(R Z6763 u128 128),(R u120 Z2775 120),(R u120 Z2775 120)⟩⟩,⟨⟨Z671,Z3888,Z7689,Z671⟩,⟨(R u29 Z1483 29),(R Z5077 u20 20),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u108 Z2223 108),Z5942,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z3015,(R Z6900 u128 128),Z3015,Z3015⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3328,(R Z7151 u128 128),(R u65 Z69 65)⟩,⟨Z988,(R Z4308 u20 20),Z988,Z988⟩,⟨Z1761,(R Z5335 u20 20),Z1761,Z1761⟩,⟨(R u49 Z2492 49),Z6365,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z277,Z3575,(R Z7332 u88 88),Z277⟩,⟨Z1170,Z4572,Z1170,Z1170⟩,⟨Z1945,Z5502,Z1945,Z1945⟩,⟨(R u113 Z2614 113),Z6624,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3763,Z7544,(R u65 Z440 65)⟩,⟨Z1375,Z4815,Z1375,Z1375⟩,⟨(R u45 Z2090 45),Z5711,(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨(R u120 Z2867 120),(R Z6819 u88 88),(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨(R (R u79 (R Z771 u77 77) 79) u80 80),Z4010,Z7719,(R (R u79 (R Z771 u77 77) 79) u80 80)⟩,⟨(R u29 Z1505 29),Z5097,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2299 45),Z6016,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3038,Z6950,Z3038,Z3038⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3382,Z7205,(R u65 Z116 65)⟩,⟨(R Z1041 u88 88),Z4402,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1818,(R Z5361 u20 20),Z1818,Z1818⟩,⟨(R u113 Z2512 113),Z6440,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z298,Z3632,Z7365,Z298⟩,⟨Z1204,Z4667,Z1204,Z1204⟩,⟨Z1967,Z5546,Z1967,Z1967⟩,⟨(R u124 Z2663 124),Z6704,(R u124 Z2663 124),(R u124 Z2663 124)⟩⟩,⟨⟨Z503,Z3816,(R Z7611 u128 128),Z503⟩,⟨Z1403,Z4844,Z1403,Z1403⟩,⟨Z2156,Z5745,Z2156,Z2156⟩,⟨(R u113 Z2933 113),Z6840,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z830,Z4132,Z7754,Z830⟩,⟨Z1552,Z5122,Z1552,Z1552⟩,⟨(R u109 Z2322 109),Z6088,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z6977 u88 88),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3211,Z7022,(R u65 Z24 65)⟩,⟨Z925,Z4166,(R Z7796 u128 128),Z925⟩,⟨Z1624,Z5155,Z1624,Z1624⟩,⟨(R u109 Z2361 109),(R Z6185 u88 88),(R u109 Z2361 109),(R u109 Z2361 109)⟩⟩,⟨⟨(R Z189 u76 76),Z3500,Z7248,(R Z189 u76 76)⟩,⟨Z1114,Z4494,Z1114,Z1114⟩,⟨Z1854,(R Z5403 u20 20),Z1854,Z1854⟩,⟨(R u113 Z2549 113),Z6512,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u16 Z361 16),Z3684,(R Z7503 u88 88),(R u16 Z361 16)⟩,⟨Z1322,Z4757,Z1322,Z1322⟩,⟨(R u39 Z1996 39),Z5620,(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨Z2743,Z6750,Z2743,Z2743⟩⟩,⟨⟨(R u12 Z568 12),Z3876,(R Z7654 u88 88),(R u12 Z568 12)⟩,⟨Z1450,Z4875,Z1450,Z1450⟩,⟨Z2206,Z5838,Z2206,Z2206⟩,⟨(R u124 Z2985 124),(R Z6873 u128 128),(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3268,Z7091,(R u1 Z41 1)⟩,⟨Z962,(R Z4272 u20 20),Z962,Z962⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5313 u20 20),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u109 Z2420 109),Z6244,(R u109 Z2420 109),(R u109 Z2420 109)⟩⟩,⟨⟨Z257,Z3545,Z7269,Z257⟩,⟨(R Z1145 u88 88),Z4535,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u109 Z1905 109),Z5455,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u49 Z2586 49),Z6572,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z392,Z3733,Z7529,Z392⟩,⟨Z1350,(R Z4793 u20 20),Z1350,Z1350⟩,⟨(R Z2056 u56 56),Z5667,(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨Z2785,Z6770,Z2785,Z2785⟩⟩,⟨⟨Z696,Z3979,Z7695,Z696⟩,⟨(R u93 Z1488 93),(R Z5082 u20 20),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨Z2235,Z5964,Z2235,Z2235⟩,⟨(R Z3020 u60 60),Z6906,(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩⟩,⟨⟨⟨Z88,Z3339,Z7175,Z88⟩,⟨Z1023,Z4327,Z1023,Z1023⟩,⟨(R u39 Z1770 39),(R Z5341 u20 20),(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u49 Z2496 49),Z6371,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z285,Z3585,Z7344,Z285⟩,⟨Z1186,Z4588,Z1186,Z1186⟩,⟨Z1949,Z5521,Z1949,Z1949⟩,⟨Z2626,Z6664,Z2626,Z2626⟩⟩,⟨⟨(R Z455 u77 77),Z3774,Z7554,(R Z455 u77 77)⟩,⟨Z1383,Z4826,Z1383,Z1383⟩,⟨(R u109 Z2115 109),Z5718,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R (R u120 Z2887 120) u128 128),(R Z6824 u88 88),(R (R u120 Z2887 120) u128 128),(R (R u120 Z2887 120) u128 128)⟩⟩,⟨⟨(R u79 (R Z776 u77 77) 79),Z4022,Z7733,(R u79 (R Z776 u77 77) 79)⟩,⟨(R u29 Z1509 29),Z5103,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 Z2305 45),Z6032,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨(R u124 (R u108 Z3081 108) 124),(R Z6958 u128 128),(R u124 (R u108 Z3081 108) 124),(R u124 (R u108 Z3081 108) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3434,Z7219,(R u65 Z126 65)⟩,⟨(R u29 Z1056 29),Z4426,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1824,(R Z5367 u20 20),Z1824,Z1824⟩,⟨(R u113 Z2516 113),(R Z6456 u88 88),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R Z321 u15 15),Z3639,(R Z7369 u128 128),(R Z321 u15 15)⟩,⟨(R (R Z1224 u20 20) u56 56),Z4687,(R (R Z1224 u20 20) u56 56),(R (R Z1224 u20 20) u56 56)⟩,⟨Z1972,Z5579,Z1972,Z1972⟩,⟨(R u124 Z2669 124),Z6714,(R u124 Z2669 124),(R u124 Z2669 124)⟩⟩,⟨⟨(R Z507 u76 76),Z3839,(R Z7629 u128 128),(R Z507 u76 76)⟩,⟨Z1409,Z4850,Z1409,Z1409⟩,⟨(R Z2160 u44 44),Z5769,(R Z2160 u44 44),(R Z2160 u44 44)⟩,⟨Z2952,Z6846,Z2952,Z2952⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4139,(R Z7762 u128 128),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u29 Z1557 29),Z5129,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨Z2329,Z6108,Z2329,Z2329⟩,⟨(R u109 (R u93 Z3147 93) 109),Z6984,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3176,Z6995,(R u1 Z6 1)⟩,⟨Z883,Z4147,Z7772,Z883⟩,⟨(R u93 Z1581 93),Z5138,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u45 Z2334 45),Z6128,(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨Z141,Z3455,(R Z7232 u88 88),Z141⟩,⟨(R u93 Z1082 93),Z4432,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1834,(R Z5375 u20 20),Z1834,Z1834⟩,⟨Z2522,(R Z6473 u88 88),Z2522,Z2522⟩⟩,⟨⟨(R u79 Z334 79),Z3654,(R Z7376 u128 128),(R u79 Z334 79)⟩,⟨(R u29 Z1267 29),Z4704,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R u39 Z1978 39),Z5598,(R u39 Z1978 39),(R u39 Z1978 39)⟩,⟨Z2681,Z6721,Z2681,Z2681⟩⟩,⟨⟨(R u12 Z522 12),Z3850,(R Z7638 u88 88),(R u12 Z522 12)⟩,⟨Z1414,Z4858,Z1414,Z1414⟩,⟨(R u108 Z2173 108),Z5782,(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨Z2966,Z6853,Z2966,Z2966⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3232,(R Z7030 u128 128),(R u65 Z29 65)⟩,⟨Z931,Z4172,Z7815,Z931⟩,⟨(R (R Z1654 u88 88) u128 128),Z5163,(R (R Z1654 u88 88) u128 128),(R (R Z1654 u88 88) u128 128)⟩,⟨Z2381,Z6201,Z2381,Z2381⟩⟩,⟨⟨Z194,Z3527,Z7254,Z194⟩,⟨Z1121,Z4516,Z1121,Z1121⟩,⟨(R u108 Z1859 108),Z5420,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u113 Z2554 113),(R Z6532 u128 128),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z366,Z3708,(R Z7509 u88 88),Z366⟩,⟨Z1330,Z4763,Z1330,Z1330⟩,⟨(R u39 Z2002 39),Z5645,(R u39 Z2002 39),(R u39 Z2002 39)⟩,⟨(R u120 Z2762 120),Z6755,(R u120 Z2762 120),(R u120 Z2762 120)⟩⟩,⟨⟨(R u16 (R u12 Z577 12) 16),Z3881,(R (R Z7659 u88 88) u128 128),(R u16 (R u12 Z577 12) 16)⟩,⟨(R u29 Z1470 29),Z4893,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R Z2213 u44 44),Z5862,(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z2990,Z6887,Z2990,Z2990⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3317,(R Z7107 u88 88),(R u65 Z62 65)⟩,⟨Z971,(R Z4280 u20 20),Z971,Z971⟩,⟨Z1733,(R Z5325 u20 20),Z1733,Z1733⟩,⟨(R u16 Z2451 16),Z6264,(R u16 Z2451 16),(R u16 Z2451 16)⟩⟩,⟨⟨Z266,Z3564,Z7285,Z266⟩,⟨Z1153,Z4549,Z1153,Z1153⟩,⟨Z1931,Z5464,Z1931,Z1931⟩,⟨(R u49 Z2591 49),Z6596,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R (R Z404 u80 80) u88 88),Z3741,Z7536,(R (R Z404 u80 80) u88 88)⟩,⟨Z1357,Z4803,Z1357,Z1357⟩,⟨(R u120 Z2072 120),Z5687,(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R Z2809 u56 56),(R Z6778 u128 128),(R Z2809 u56 56),(R Z2809 u56 56)⟩⟩,⟨⟨(R (R Z718 u77 77) u80 80),Z3995,Z7703,(R (R Z718 u77 77) u80 80)⟩,⟨(R u93 Z1495 93),Z5089,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u124 (R u108 Z2274 108) 124),Z5989,(R u124 (R u108 Z2274 108) 124),(R u124 (R u108 Z2274 108) 124)⟩,⟨(R u124 Z3029 124),(R Z6920 u88 88),(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3359,Z7180,(R u1 Z99 1)⟩,⟨Z1031,Z4351,Z1031,Z1031⟩,⟨Z1799,(R Z5347 u20 20),Z1799,Z1799⟩,⟨(R u49 Z2505 49),Z6408,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z290,Z3595,Z7354,Z290⟩,⟨(R Z1195 u88 88),Z4604,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z1956,Z5532,Z1956,Z1956⟩,⟨(R (R Z2652 u20 20) u60 60),Z6681,(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩⟩,⟨⟨(R u12 Z475 12),Z3799,(R (R Z7577 u88 88) u128 128),(R u12 Z475 12)⟩,⟨Z1389,Z4832,Z1389,Z1389⟩,⟨Z2133,Z5732,Z2133,Z2133⟩,⟨(R (R u120 (R Z2892 u88 88) 120) u128 128),Z6831,(R (R u120 (R Z2892 u88 88) 120) u128 128),(R (R u120 (R Z2892 u88 88) 120) u128 128)⟩⟩,⟨⟨(R u16 Z792 16),Z4032,(R Z7740 u128 128),(R u16 Z792 16)⟩,⟨(R u93 Z1530 93),Z5110,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u109 Z2313 109),Z6060,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u124 (R u108 Z3092 108) 124),Z6966,(R u124 (R u108 Z3092 108) 124),(R u124 (R u108 Z3092 108) 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3183,Z7001,(R u1 Z12 1)⟩,⟨(R Z906 u20 20),Z4152,Z7782,(R Z906 u20 20)⟩,⟨(R u93 (R u79 Z1591 79) 93),Z5143,(R u93 (R u79 Z1591 79) 93),(R u93 (R u79 Z1591 79) 93)⟩,⟨(R u45 Z2338 45),Z6148,(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨Z174,Z3488,(R (R Z7237 u88 88) u128 128),Z174⟩,⟨Z1098,Z4451,Z1098,Z1098⟩,⟨(R u108 Z1846 108),(R Z5381 u20 20),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u49 Z2526 49),(R Z6484 u88 88),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z353,Z3674,(R Z7489 u88 88),Z353⟩,⟨(R u93 Z1292 93),Z4730,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u39 Z1984 39),Z5603,(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨(R u113 Z2713 113),Z6726,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u79 Z551 79),Z3857,(R Z7644 u88 88),(R u79 Z551 79)⟩,⟨(R (R Z1435 u20 20) u60 60),Z4863,(R (R Z1435 u20 20) u60 60),(R (R Z1435 u20 20) u60 60)⟩,⟨(R u108 Z2178 108),Z5800,(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨(R u124 Z2973 124),Z6858,(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3254,Z7082,(R u65 Z34 65)⟩,⟨Z936,Z4186,Z7844,Z936⟩,⟨(R (R (R Z1658 u80 80) u88 88) u128 128),Z5177,(R (R (R Z1658 u80 80) u88 88) u128 128),(R (R (R Z1658 u80 80) u88 88) u128 128)⟩,⟨(R u45 Z2385 45),Z6216,(R u45 Z2385 45),(R u45 Z2385 45)⟩⟩,⟨⟨(R u65 Z226 65),Z3533,Z7259,(R u65 Z226 65)⟩,⟨Z1138,Z4527,Z1138,Z1138⟩,⟨(R u108 Z1864 108),Z5438,(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨(R u113 Z2558 113),Z6540,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u16 Z370 16),Z3715,Z7514,(R u16 Z370 16)⟩,⟨Z1341,(R Z4785 u20 20),Z1341,Z1341⟩,⟨(R u39 Z2032 39),Z5656,(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨(R u120 Z2772 120),Z6760,(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z3885,(R Z7680 u88 88),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1477 29),(R Z5073 u20 20),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u108 Z2219 108),Z5890,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z2999,Z6892,Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3325,Z7140,(R u65 Z66 65)⟩,⟨Z984,(R Z4295 u20 20),Z984,Z984⟩,⟨Z1756,(R Z5331 u20 20),Z1756,Z1756⟩,⟨(R u108 Z2472 108),Z6288,(R u108 Z2472 108),(R u108 Z2472 108)⟩⟩,⟨⟨Z270,Z3570,Z7311,Z270⟩,⟨Z1160,Z4556,Z1160,Z1160⟩,⟨Z1940,Z5489,Z1940,Z1940⟩,⟨(R u113 Z2605 113),Z6612,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u1 Z414 1),Z3760,Z7541,(R u1 Z414 1)⟩,⟨Z1368,Z4811,Z1368,Z1368⟩,⟨(R Z2078 u103 103),Z5701,(R Z2078 u103 103),(R Z2078 u103 103)⟩,⟨(R u120 Z2820 120),Z6807,(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨(R Z722 u77 77),Z4006,Z7710,(R Z722 u77 77)⟩,⟨(R u29 Z1501 29),Z5093,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u124 (R u108 Z2285 108) 124),Z6000,(R u124 (R u108 Z2285 108) 124),(R u124 (R u108 Z2285 108) 124)⟩,⟨(R u124 Z3033 124),(R Z6947 u88 88),(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3373,Z7186,(R u1 Z103 1)⟩,⟨(R Z1038 u88 88),Z4384,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R Z1814 u103 103),(R Z5354 u20 20),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2509 113),Z6428,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z295,Z3615,(R Z7361 u128 128),Z295⟩,⟨(R Z1199 u88 88),Z4651,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z1962,Z5537,Z1962,Z1962⟩,⟨(R u120 Z2660 120),Z6692,(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩,⟨⟨Z492,Z3809,Z7597,Z492⟩,⟨Z1396,Z4840,Z1396,Z1396⟩,⟨Z2146,Z5738,Z2146,Z2146⟩,⟨(R u113 Z2921 113),Z6836,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u16 (R u12 Z796 12) 16),Z4048,Z7745,(R u16 (R u12 Z796 12) 16)⟩,⟨(R u93 Z1534 93),Z5117,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 Z2318 109),Z6080,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R (R u124 Z3100 124) u128 128),(R Z6973 u88 88),(R (R u124 Z3100 124) u128 128),(R (R u124 Z3100 124) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z3207 u128 128),Z7007,(R u65 Z21 65)⟩,⟨Z922,Z4162,(R Z7790 u128 128),Z922⟩,⟨(R u93 (R u79 Z1595 79) 93),Z5150,(R u93 (R u79 Z1595 79) 93),(R u93 (R u79 Z1595 79) 93)⟩,⟨(R u109 Z2358 109),(R Z6165 u128 128),(R u109 Z2358 109),(R u109 Z2358 109)⟩⟩,⟨⟨Z183,Z3495,Z7242,Z183⟩,⟨Z1108,Z4472,Z1108,Z1108⟩,⟨Z1851,(R Z5389 u20 20),Z1851,Z1851⟩,⟨(R u49 Z2530 49),Z6497,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u16 Z358 16),Z3680,Z7497,(R u16 Z358 16)⟩,⟨Z1307,Z4753,Z1307,Z1307⟩,⟨(R u39 Z1990 39),Z5612,(R u39 Z1990 39),(R u39 Z1990 39)⟩,⟨Z2731,(R Z6736 u88 88),Z2731,Z2731⟩⟩,⟨⟨(R Z562 u76 76),Z3873,(R Z7650 u88 88),(R Z562 u76 76)⟩,⟨Z1444,Z4870,Z1444,Z1444⟩,⟨Z2189,Z5809,Z2189,Z2189⟩,⟨Z2979,(R Z6862 u128 128),Z2979,Z2979⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z3261 u128 128),Z7086,(R u1 Z38 1)⟩,⟨(R Z958 u20 20),(R Z4258 u20 20),(R Z958 u20 20),(R Z958 u20 20)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5185,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u109 Z2409 109),Z6228,(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨(R Z244 u77 77),Z3540,Z7266,(R Z244 u77 77)⟩,⟨(R Z1142 u88 88),Z4532,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u45 Z1880 45),Z5448,(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨(R u49 Z2577 49),Z6560,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z380,Z3721,Z7522,Z380⟩,⟨Z1347,(R Z4789 u20 20),Z1347,Z1347⟩,⟨(R u39 Z2039 39),Z5662,(R u39 Z2039 39),(R u39 Z2039 39)⟩,⟨(R u120 Z2776 120),(R Z6767 u88 88),(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨(R u16 Z682 16),Z3889,Z7691,(R u16 Z682 16)⟩,⟨(R u93 Z1484 93),(R Z5078 u20 20),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u108 Z2224 108),(R Z5950 u128 128),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z3017,Z6901,Z3017,Z3017⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3333,Z7161,(R u65 Z70 65)⟩,⟨Z1017,(R Z4310 u20 20),Z1017,Z1017⟩,⟨Z1762,(R Z5338 u20 20),Z1762,Z1762⟩,⟨(R u49 Z2493 49),Z6367,(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨Z281,Z3578,(R Z7333 u88 88),Z281⟩,⟨Z1172,Z4583,Z1172,Z1172⟩,⟨Z1946,Z5508,Z1946,Z1946⟩,⟨(R u113 Z2615 113),(R Z6628 u128 128),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u65 Z441 65),Z3765,(R Z7545 u128 128),(R u65 Z441 65)⟩,⟨Z1380,Z4816,Z1380,Z1380⟩,⟨(R u45 Z2095 45),Z5712,(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨(R u120 Z2869 120),(R Z6820 u88 88),(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩,⟨⟨(R (R u79 (R Z772 u77 77) 79) u80 80),Z4012,Z7721,(R (R u79 (R Z772 u77 77) 79) u80 80)⟩,⟨(R u29 Z1506 29),Z5100,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 Z2301 45),Z6020,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3043,Z6951,Z3043,Z3043⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3385,Z7206,(R u65 Z117 65)⟩,⟨Z1042,Z4403,Z1042,Z1042⟩,⟨Z1819,(R Z5363 u20 20),Z1819,Z1819⟩,⟨(R u113 Z2513 113),Z6444,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z299,Z3633,Z7366,Z299⟩,⟨Z1209,Z4671,Z1209,Z1209⟩,⟨Z1968,Z5554,Z1968,Z1968⟩,⟨(R u124 (R u120 Z2665 120) 124),(R Z6708 u128 128),(R u124 (R u120 Z2665 120) 124),(R u124 (R u120 Z2665 120) 124)⟩⟩,⟨⟨Z504,Z3818,Z7618,Z504⟩,⟨Z1406,Z4847,Z1406,Z1406⟩,⟨(R Z2157 u44 44),Z5746,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R u113 Z2934 113),Z6842,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4135,Z7757,(R u49 (R u1 Z840 1) 49)⟩,⟨Z1553,Z5125,Z1553,Z1553⟩,⟨(R u109 Z2323 109),Z6092,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u45 (R u29 Z3124 29) 45),(R (R Z6981 u88 88) u128 128),(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3216,Z7024,(R u65 Z25 65)⟩,⟨Z926,Z4167,Z7803,Z926⟩,⟨(R u16 Z1625 16),Z5156,(R u16 Z1625 16),(R u16 Z1625 16)⟩,⟨(R u109 Z2362 109),(R Z6187 u88 88),(R u109 Z2362 109),(R u109 Z2362 109)⟩⟩,⟨⟨Z190,Z3501,Z7249,Z190⟩,⟨Z1117,Z4495,Z1117,Z1117⟩,⟨(R u108 Z1855 108),(R Z5406 u20 20),(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R u113 Z2550 113),Z6516,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u16 Z362 16),Z3686,(R Z7504 u88 88),(R u16 Z362 16)⟩,⟨Z1323,Z4758,Z1323,Z1323⟩,⟨(R u39 Z1998 39),Z5623,(R u39 Z1998 39),(R u39 Z1998 39)⟩,⟨Z2754,Z6751,Z2754,Z2754⟩⟩,⟨⟨(R u16 (R u12 Z570 12) 16),Z3877,(R Z7655 u88 88),(R u16 (R u12 Z570 12) 16)⟩,⟨(R u124 Z1452 124),Z4883,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨Z2209,Z5845,Z2209,Z2209⟩,⟨(R u124 Z2986 124),Z6875,(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3274,Z7092,(R u1 Z42 1)⟩,⟨Z967,(R Z4273 u20 20),Z967,Z967⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5316 u20 20),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u109 (R u79 Z2421 79) 109),(R Z6248 u88 88),(R u109 (R u79 Z2421 79) 109),(R u109 (R u79 Z2421 79) 109)⟩⟩,⟨⟨Z261,Z3546,Z7270,Z261⟩,⟨Z1146,Z4536,Z1146,Z1146⟩,⟨(R u109 Z1906 109),Z5458,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u49 Z2587 49),Z6580,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z3735,Z7531,(R (R Z400 u80 80) u88 88)⟩,⟨Z1353,(R Z4794 u20 20),Z1353,Z1353⟩,⟨(R u120 Z2068 120),Z5670,(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨Z2787,Z6771,Z2787,Z2787⟩⟩,⟨⟨Z714,Z3980,(R Z7696 u128 128),Z714⟩,⟨(R u93 Z1489 93),(R Z5083 u20 20),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2241,Z5968,Z2241,Z2241⟩,⟨(R Z3021 u60 60),Z6908,(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3351,(R Z7176 u88 88),(R u1 Z89 1)⟩,⟨Z1024,Z4328,Z1024,Z1024⟩,⟨(R u39 Z1772 39),(R Z5342 u20 20),(R u39 Z1772 39),(R u39 Z1772 39)⟩,⟨(R u49 Z2497 49),Z6372,(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨Z286,Z3589,Z7345,Z286⟩,⟨Z1187,Z4595,Z1187,Z1187⟩,⟨Z1950,Z5522,Z1950,Z1950⟩,⟨Z2628,Z6668,Z2628,Z2628⟩⟩,⟨⟨Z459,Z3793,Z7555,Z459⟩,⟨Z1384,Z4827,Z1384,Z1384⟩,⟨(R u109 Z2116 109),Z5719,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R (R u120 (R Z2888 u88 88) 120) u128 128),(R Z6826 u88 88),(R (R u120 (R Z2888 u88 88) 120) u128 128),(R (R u120 (R Z2888 u88 88) 120) u128 128)⟩⟩,⟨⟨(R u16 (R u12 Z788 12) 16),Z4023,Z7735,(R u16 (R u12 Z788 12) 16)⟩,⟨(R u29 Z1510 29),Z5104,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u45 Z2306 45),Z6036,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u124 Z3082 124),(R Z6959 u88 88),(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3439,(R Z7227 u88 88),(R u65 Z127 65)⟩,⟨(R u29 Z1057 29),Z4427,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1825,(R Z5368 u20 20),Z1825,Z1825⟩,⟨(R u113 Z2517 113),(R Z6457 u88 88),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u79 Z328 79),Z3641,Z7371,(R u79 Z328 79)⟩,⟨(R (R Z1226 u20 20) u56 56),Z4691,(R (R Z1226 u20 20) u56 56),(R (R Z1226 u20 20) u56 56)⟩,⟨Z1973,Z5580,Z1973,Z1973⟩,⟨(R u124 (R u120 Z2671 120) 124),Z6717,(R u124 (R u120 Z2671 120) 124),(R u124 (R u120 Z2671 120) 124)⟩⟩,⟨⟨(R Z508 u76 76),Z3842,(R Z7633 u88 88),(R Z508 u76 76)⟩,⟨Z1410,Z4852,Z1410,Z1410⟩,⟨(R Z2162 u44 44),Z5773,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨Z2953,(R Z6847 u128 128),Z2953,Z2953⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4140,(R Z7767 u128 128),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1564 29),Z5131,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u45 Z2330 45),Z6113,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6986,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41855 ok41855)
