import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1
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
private def s26618 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3342697) (lf 57349) (lf 57349)) (node (lf 15771984011) (lf 6715425583125804515368) (lf 15771984011) (lf 15771984011)) (node (lf 936859236700815496) (lf 1153011673955860492) (lf 936859236700815496) (lf 936859236700815496)) (lf 16980484301)) (node (node (lf 9740205152082650513412) (lf 15033172035) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 99517816152213) (lf 747682759421771784) (lf 99517816152213) (lf 99517816152213)) (node (lf 64327135043605) (lf 107762206408726) (lf 64327135043605) (lf 64327135043605)) (lf 1135041812513849524)) (node (node (lf 954862087049461892) (lf 95668115193886) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 417835) (lf 1130537657895387172) (lf 417835) (lf 417835)) (node (lf 15101305037) (lf 127555697705016) (lf 15101305037) (lf 15101305037)) (lf 141304359002337)) (node (node (lf 88255274414891845003001860) (lf 123158187999296) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1581241) (lf 16846340214) (lf 1581241) (lf 1581241)) (lf 16443580645) (lf 3506479))) (node (node (node (lf 1335443) (lf 3416479) (lf 1335443) (lf 1335443)) (node (lf 1433647) (lf 7822320299542938452008) (lf 1433647) (lf 1433647)) (node (lf 59928551661581) (lf 114358605185036) (lf 59928551661581) (lf 59928551661581)) (lf 140203773485231)) (node (node (lf 7453250302387237781643) (lf 954870333990141982) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 31339772796967) (lf 140747891343368) (lf 31339772796967) (lf 31339772796967)) (node (lf 65426781003799) (lf 9002758795676143108132) (lf 65426781003799) (lf 65426781003799)) (lf 140204310323383)) (node (node (lf 14429642887) (lf 109962437656616) (lf 14429642887) (lf 14429642887)) (node (lf 2056347) (lf 1130512370469748792) (lf 2056347) (lf 2056347)) (node (lf 8523603999) (lf 129755526299716) (lf 8523603999) (lf 8523603999)) (lf 3318163)) (node (node (lf 88859811084653856798556166) (lf 138552693194836) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 97926681115941660810297348) (lf 76974940848136) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 7449927751) (lf 3506497))) (node (node (node (lf 13221568645) (lf 11544059948) (lf 13221568645) (lf 13221568645)) (node (lf 11745468585) (lf 8264952088618760306734) (lf 11745468585) (lf 11745468585)) (node (lf 8707854109071898083468) (lf 91268994875406) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 1941713)) (node (node (lf 2080497675) (lf 819750793317302307) (lf 2080497675) (lf 2080497675)) (node (lf 135801968418967) (lf 1130511268139532302) (lf 135801968418967) (lf 135801968418967)) (node (lf 778333) (lf 8781695104366632828964) (lf 778333) (lf 778333)) (lf 2056315)) (node (node (lf 1515669) (lf 139649520484396) (lf 1515669) (lf 1515669)) (node (lf 16980091061) (lf 16845930564) (lf 16980091061) (lf 16980091061)) (node (lf 15101305041) (lf 134153707094086) (lf 15101305041) (lf 15101305041)) (lf 3277077)) (node (node (lf 57727112241189) (lf 7527046288075924013086) (lf 57727112241189) (lf 57727112241189)) (node (lf 5839069255) (lf 101164197019656) (lf 5839069255) (lf 5839069255)) (lf 7047028777) (lf 3359055))) (node (node (node (lf 4765048839) (lf 13423108168) (lf 4765048839) (lf 4765048839)) (node (lf 12282388627) (lf 7527172407557188288576) (lf 12282388627) (lf 12282388627)) (node (lf 123709085556937) (lf 101165002326036) (lf 123709085556937) (lf 123709085556937)) (lf 68727329415221)) (node (node (lf 12013723795) (lf 1135017070347386952) (lf 12013723795) (lf 12013723795)) (node (lf 4362543157) (lf 1130512368188047382) (lf 4362543157) (lf 4362543157)) (node (lf 1728667) (lf 127554489745446) (lf 1728667) (lf 1728667)) (lf 9445872513900345000124)) (node (node (lf 1581215) (lf 117659824472116) (lf 1581215) (lf 1581215)) (node (lf 12819292335) (lf 140754334302278) (lf 12819292335) (lf 12819292335)) (node (lf 1925315) (lf 129757942218856) (lf 1925315) (lf 1925315)) (lf 3473695)) (node (node (lf 15637749925) (lf 7527136360068471586846) (lf 15637749925) (lf 15637749925)) (node (lf 57729259986953) (lf 8707908112678497615880) (lf 57729259986953) (lf 57729259986953)) (lf 1941613) (lf 3539291)))) (node (node (node (node (lf 1106053) (lf 3162479) (lf 1106053) (lf 1106053)) (node (lf 59926403964941) (lf 8264952085320225423400) (lf 59926403964941) (lf 59926403964941)) (node (lf 1044949476249731208) (lf 9076545758776975998988) (lf 1044949476249731208) (lf 1044949476249731208)) (lf 139104127590573)) (node (node (lf 13490004101) (lf 16913031292) (lf 13490004101) (lf 13490004101)) (node (lf 134702859493557) (lf 1130512367248523272) (lf 134702859493557) (lf 134702859493557)) (node (lf 117112149942421) (lf 127553416003606) (lf 117112149942421) (lf 117112149942421)) (lf 2023543)) (node (node (lf 10256632915856606773254) (lf 109961766567966) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 1548459) (lf 1130504672680280102) (lf 1548459) (lf 1548459)) (node (lf 16980353229) (lf 17181376568) (lf 16980353229) (lf 16980353229)) (lf 141304358772929)) (node (node (lf 125906229502117) (lf 116561655005256) (lf 125906229502117) (lf 125906229502117)) (node (lf 565315) (lf 1130533264412213352) (lf 565315) (lf 565315)) (lf 15906676933) (lf 3359031))) (node (node (node (lf 872488965) (lf 3539325) (lf 872488965) (lf 872488965)) (node (lf 11142112669538808283150) (lf 7896125290236420390952) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 130305886871749) (lf 129751768203276) (lf 130305886871749) (lf 130305886871749)) (lf 17248936173)) (node (node (lf 5167489029) (lf 1144021518340046878) (lf 5167489029) (lf 5167489029)) (node (lf 65424633258023) (lf 1130511268005314572) (lf 65424633258023) (lf 65424633258023)) (node (lf 12618104422856248573974) (lf 8707691955289546227748) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 1144050111280365750)) (node (node (lf 118209782145171) (lf 138549740404776) (lf 118209782145171) (lf 118209782145171)) (node (lf 4362575917) (lf 1044936279022436408) (lf 4362575917) (lf 4362575917)) (node (lf 17114587351) (lf 17181474884) (lf 17114587351) (lf 17114587351)) (lf 3449251)) (node (node (lf 100616656707719) (lf 139652339056726) (lf 100616656707719) (lf 100616656707719)) (node (lf 112713432342661) (lf 6789140484234552836104) (lf 112713432342661) (lf 112713432342661)) (lf 16040927463) (lf 3195205))) (node (node (node (lf 11074183301) (lf 11677491246) (lf 11074183301) (lf 11074183301)) (node (lf 12953428137) (lf 7896071250339426730030) (lf 12953428137) (lf 12953428137)) (node (lf 5033746447) (lf 114358739402766) (lf 5033746447) (lf 5033746447)) (lf 2105553)) (node (node (lf 96217938911367) (lf 963869287243235380) (lf 96217938911367) (lf 96217938911367)) (node (lf 9076653869361651925158) (lf 1044920335231418382) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 12765696389844770111562) (lf 1153055656032239652) (lf 12765696389844770111562) (lf 12765696389844770111562)) (lf 2089211)) (node (node (lf 1302683) (lf 109962840309806) (lf 1302683) (lf 1302683)) (node (lf 4362592311) (lf 1130537660042870852) (lf 4362592311) (lf 4362592311)) (node (lf 876645) (lf 129756331606096) (lf 876645) (lf 876645)) (lf 3211543)) (node (node (lf 31338833158153) (lf 9371720695450234617886) (lf 31338833158153) (lf 31338833158153)) (node (lf 127008023044231) (lf 7674728314962298044424) (lf 127008023044231) (lf 127008023044231)) (lf 15638241481) (lf 3244369))) (node (node (node (lf 13355786375) (lf 13691543628) (lf 13355786375) (lf 13355786375)) (node (lf 1482805) (lf 9298077853035035983936) (lf 1482805) (lf 1482805)) (node (lf 123159329734856) (lf 9002947938064399990804) (lf 123159329734856) (lf 123159329734856)) (lf 7852433461)) (node (node (lf 5704425491) (lf 954875284275494988) (lf 5704425491) (lf 5704425491)) (node (lf 106115288719541) (lf 1130494776941264932) (lf 106115288719541) (lf 106115288719541)) (node (lf 1810525) (lf 8707908129171172032550) (lf 1810525) (lf 1810525)) (lf 69826975227967)) (node (node (lf 303139) (lf 105565330604086) (lf 303139) (lf 303139)) (node (lf 17114325167) (lf 1044949473161969744) (lf 17114325167) (lf 17114325167)) (node (lf 8929278100447367282850) (lf 17181769832) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3195173)) (node (node (lf 12416524425) (lf 9298059819944828796958) (lf 12416524425) (lf 12416524425)) (node (lf 57729796874249) (lf 9003074032256896827400) (lf 57729796874249) (lf 57729796874249)) (lf 13429720636300764741676) (lf 3440993)))) (node (node (node (node (lf 1597573) (lf 3424633) (lf 1597573) (lf 1597573)) (node (lf 11611234469) (lf 9297978760649094119464) (lf 11611234469) (lf 11611234469)) (node (lf 13758980235) (lf 8560117989505461846028) (lf 13758980235) (lf 13758980235)) (lf 69826438324271)) (node (node (lf 1006739467) (lf 878296495940796446) (lf 1006739467) (lf 1006739467)) (node (lf 134702322458773) (lf 9127813128) (lf 134702322458773) (lf 134702322458773)) (node (lf 1098999269653364932) (lf 135249997512726) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 7986798647)) (node (node (lf 10256777044239291965446) (lf 123155906297886) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 1564843) (lf 16845684774) (lf 1564843) (lf 1564843)) (node (lf 794719) (lf 1153055657374416952) (lf 794719) (lf 794719)) (lf 17248821441)) (node (node (lf 8412490009117514285188) (lf 139651399532616) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1614019) (lf 1130538761970434152) (lf 1614019) (lf 1614019)) (lf 15369543845) (lf 3391803))) (node (node (node (lf 1409392645) (lf 3441023) (lf 1409392645) (lf 1409392645)) (node (lf 11745452175) (lf 6715398563727063498796) (lf 11745452175) (lf 11745452175)) (node (lf 130306960629957) (lf 17181016076) (lf 130306960629957) (lf 130306960629957)) (lf 17248936145)) (node (node (lf 112711552835717) (lf 918841537642201128) (lf 112711552835717) (lf 112711552835717)) (node (lf 93696104730989123407855654) (lf 1130531059214909452) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 135804653068487) (lf 108862657576996) (lf 135804653068487) (lf 135804653068487)) (lf 9372058511608756486326)) (node (node (lf 118209782145159) (lf 100067101294636) (lf 118209782145159) (lf 118209782145159)) (node (lf 499765) (lf 1130534360702631992) (lf 499765) (lf 499765)) (node (lf 1585320401457348688) (lf 1153055658179723332) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3383707)) (node (node (lf 6715398561535624495238) (lf 6346436652957855711262) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 117111747289221) (lf 9002749773083725561864) (lf 117111747289221) (lf 117111747289221)) (lf 16577847527) (lf 3162439))) (node (node (node (lf 1006706695) (lf 13087703092) (lf 1006706695) (lf 1006706695)) (node (lf 105564794618024) (lf 7527091336166825705524) (lf 105564794618024) (lf 105564794618024)) (node (lf 12322848423588385046542) (lf 130851414065166) (lf 12322848423588385046542) (lf 12322848423588385046542)) (lf 7986896947)) (node (node (lf 95668115988618) (lf 963870386754863158) (lf 95668115988618) (lf 95668115988618)) (node (lf 9076653868811560468630) (lf 140747891392526) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 2056413) (lf 9002839861568947552294) (lf 2056413) (lf 2056413)) (lf 14020088513050675347548)) (node (node (lf 156136825651212) (lf 123156980039726) (lf 156136825651212) (lf 156136825651212)) (node (lf 4228309039) (lf 1130517868967493702) (lf 4228309039) (lf 4228309039)) (node (lf 1990885) (lf 17181573200) (lf 1990885) (lf 1990885)) (lf 3391773)) (node (node (lf 10920940896786378440712) (lf 7822203200455068467230) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 8486466154191170060422) (lf 108860778528776) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 7449976939) (lf 3424597))) (node (node (node (lf 11208417415) (lf 14228414548) (lf 11208417415) (lf 11208417415)) (node (lf 64325255864357) (lf 9372081006510169096264) (lf 64325255864357) (lf 64325255864357)) (node (lf 14430150867) (lf 130851816718356) (lf 14430150867) (lf 14430150867)) (lf 139104664576181)) (node (node (lf 10182981059645083369476) (lf 1135023667417153620) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 12416639145) (lf 891802896575283236) (lf 12416639145) (lf 12416639145)) (node (lf 794717) (lf 107764488110136) (lf 794717) (lf 794717)) (lf 115457101795695841518534718)) (node (node (lf 1351843) (lf 117659958689846) (lf 1351843) (lf 1351843)) (node (lf 1441187619047702584) (lf 15570526312) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 7047258149) (lf 134156391448686) (lf 7047258149) (lf 7047258149)) (lf 3211559)) (node (node (lf 3154485291) (lf 6641602578033813061672) (lf 3154485291) (lf 3154485291)) (node (lf 110514274869385) (lf 78074720927756) (lf 110514274869385) (lf 110514274869385)) (lf 15906726093) (lf 3539297)))) (node (node (node (node (lf 1597575) (lf 3187075) (lf 1597575) (lf 1597575)) (node (lf 15906218149) (lf 7822284270745919422504) (lf 15906218149) (lf 15906218149)) (node (lf 42336231399437) (lf 8781532961585907662860) (lf 42336231399437) (lf 42336231399437)) (lf 16040943791)) (node (node (lf 13624254603) (lf 819744752982736926) (lf 13624254603) (lf 13624254603)) (node (lf 9002839869819446395028) (lf 1130533257969762312) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 9003002017000365523092) (lf 6789149506826970382372) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 140204310421719)) (node (node (lf 10671546503) (lf 95668786282536) (lf 10671546503) (lf 10671546503)) (node (lf 1466523) (lf 1130534359494672422) (lf 1466523) (lf 1466523)) (node (lf 8523604055) (lf 8560226106682844512324) (lf 8523604055) (lf 8523604055)) (lf 3195139)) (node (node (lf 30239724216359) (lf 138552156323916) (lf 30239724216359) (lf 30239724216359)) (node (lf 1613893) (lf 1130537662861443182) (lf 1613893) (lf 1613893)) (lf 7986815079) (lf 3375425))) (node (node (node (lf 4630683653) (lf 10603749406) (lf 4630683653) (lf 4630683653)) (node (lf 16040452239) (lf 9371765739143089799212) (lf 16040452239) (lf 16040452239)) (node (lf 8117504253868195217548) (lf 1153055654421626892) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 15906709713)) (node (node (lf 112161729912970) (lf 878300894926897196) (lf 112161729912970) (lf 112161729912970)) (node (lf 135802102669491) (lf 140747891376140) (lf 135802102669491) (lf 135802102669491)) (node (lf 1108007568553951382) (lf 130852890460196) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 7852597305)) (node (node (lf 1237129) (lf 116559775957036) (lf 1237129) (lf 1237129)) (node (lf 1024061) (lf 1130512371275055172) (lf 1024061) (lf 1024061)) (node (lf 193520556818512) (lf 1153035867104346182) (lf 193520556818512) (lf 193520556818512)) (lf 3293449)) (node (node (lf 8486322024707295297670) (lf 9297915704756752678942) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8412634141899923931268) (lf 91268592222216) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 16577781927) (lf 3342663))) (node (node (node (lf 1543626759) (lf 12886237248) (lf 1543626759) (lf 1543626759)) (node (lf 92487031301390908245950482) (lf 9371954894725486215220) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 6510223437) (lf 1153055654555844622) (lf 6510223437) (lf 6510223437)) (lf 16577880243)) (node (node (lf 3422724115) (lf 1144021519950659638) (lf 3422724115) (lf 3422724115)) (node (lf 35737953558569) (lf 10403086356) (lf 35737953558569) (lf 35737953558569)) (node (lf 2056415) (lf 108862791794726) (lf 2056415) (lf 2056415)) (lf 141304224719085)) (node (node (lf 1288081174635470862) (lf 105565196386356) (lf 1288081174635470862) (lf 1288081174635470862)) (node (lf 8523341871) (lf 1130533262130511942) (lf 8523341871) (lf 8523341871)) (node (lf 1990887) (lf 1153051260938453072) (lf 1990887) (lf 1990887)) (lf 3522845)) (node (node (lf 11342766217) (lf 7084369466302363254814) (lf 11342766217) (lf 11342766217)) (node (lf 57729259987013) (lf 1153035862943596552) (lf 57729259987013) (lf 57729259987013)) (lf 15906726059) (lf 3490135))) (node (node (node (lf 1122313) (lf 14362632278) (lf 1122313) (lf 1122313)) (node (lf 93091568025198314593337364) (lf 1130481580922486792) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14430134419) (lf 1153055654958497812) (lf 14430134419) (lf 14430134419)) (lf 139104664330421)) (node (node (lf 12147925125) (lf 1144052854756982908) (lf 12147925125) (lf 12147925125)) (node (lf 516157) (lf 1044925283906158628) (lf 516157) (lf 516157)) (node (lf 8389369933) (lf 8560226100085774745656) (lf 8389369933) (lf 8389369933)) (lf 9445881521099733975230)) (node (node (lf 1351717) (lf 109964048269376) (lf 1351717) (lf 1351717)) (node (lf 175926223028280) (lf 16846274670) (lf 175926223028280) (lf 175926223028280)) (node (lf 7852564549) (lf 17181884534) (lf 7852564549) (lf 7852564549)) (lf 3457321)) (node (node (lf 11611234443) (lf 7084333443002902364200) (lf 11611234443) (lf 11611234443)) (node (lf 114912455598217) (lf 7305649320498383061004) (lf 114912455598217) (lf 114912455598217)) (lf 130307900154029) (lf 3342691))))) (node (node (node (node (node (lf 155655) (lf 3195245) (lf 155655) (lf 155655)) (node (lf 8633859947400709554314) (lf 7084360464600666636328) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 8560226109437932765320) (lf 7305658327697637818380) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 16980484269)) (node (node (lf 11342520455) (lf 15033983072) (lf 11342520455) (lf 11342520455)) (node (lf 134702322573477) (lf 1130494775062216712) (lf 134702322573477) (lf 134702322573477)) (node (lf 12544308438262509879364) (lf 108861718052886) (lf 12544308438262509879364) (lf 12544308438262509879364)) (lf 1103514964915290292)) (node (node (lf 1237015) (lf 98966650126366) (lf 1237015) (lf 1237015)) (node (lf 11585104751533025017898) (lf 1130538757407031332) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 16980386013) (lf 130854232637496) (lf 16980386013) (lf 16980386013)) (lf 141304359002305)) (node (node (lf 99517413531813) (lf 138551351017536) (lf 99517413531813) (lf 99517413531813)) (node (lf 17248559289) (lf 2097307) (lf 17248559289) (lf 17248559289)) (lf 15638241477) (lf 3309875))) (node (node (node (lf 1597587) (lf 3441021) (lf 1597587) (lf 1597587)) (node (lf 25841409253391) (lf 9298059825442386935848) (lf 25841409253391) (lf 25841409253391)) (node (lf 100344827939109294114947140) (lf 8560226075896518934540) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 140203773452463)) (node (node (lf 1155085) (lf 1134996726899245086) (lf 1155085) (lf 1155085)) (node (lf 31339772698647) (lf 140754333794312) (lf 31339772698647) (lf 31339772698647)) (node (lf 65426780905495) (lf 1153012775078117412) (lf 65426780905495) (lf 65426780905495)) (lf 140204310192311)) (node (node (lf 14429905047) (lf 112161460944936) (lf 14429905047) (lf 14429905047)) (node (lf 9224227824150015983770) (lf 936849887965347896) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 15101321431) (lf 130855037943876) (lf 15101321431) (lf 15101321431)) (lf 3326211)) (node (node (lf 88859811120682653817520134) (lf 139652204838996) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 97926681115943859833552900) (lf 9076428662987640897544) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 7449927719) (lf 3522881))) (node (node (node (lf 10000375941) (lf 11543273516) (lf 10000375941) (lf 10000375941)) (node (lf 1433773) (lf 7084369475098456277038) (lf 1433773) (lf 1433773)) (node (lf 7449747527) (lf 101164599672846) (lf 7449747527) (lf 7449747527)) (lf 17248886993)) (node (node (lf 25840603750407) (lf 918841538044854318) (lf 25840603750407) (lf 25840603750407)) (node (lf 135802505322663) (lf 1130512367651176462) (lf 135802505322663) (lf 135802505322663)) (node (lf 761939) (lf 9003056033251550101540) (lf 761939) (lf 761939)) (lf 1024123)) (node (node (lf 12416360585) (lf 98967723868206) (lf 12416360585) (lf 12416360585)) (node (lf 16980091053) (lf 1130531062973005892) (lf 16980091053) (lf 16980091053)) (node (lf 17248821469) (lf 135253218738246) (lf 17248821469) (lf 17248821469)) (lf 3293461)) (node (node (lf 31338833174537) (lf 7822194193255813709854) (lf 31338833174537) (lf 31338833174537)) (node (lf 98531217821732469624815622) (lf 8560117987306438590472) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 13282128667113555558440) (lf 3408207))) (node (node (node (lf 9597689991) (lf 13422362691) (lf 9597689991) (lf 9597689991)) (node (lf 16308953267) (lf 8265042170506912530496) (lf 16308953267) (lf 16308953267)) (node (lf 14027432137) (lf 107762072190996) (lf 14027432137) (lf 14027432137)) (lf 8389566565)) (node (node (lf 7748434236364146507923) (lf 1144024267454660680) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3825639465) (lf 10403102742) (lf 3825639465) (lf 3825639465)) (node (lf 2056395) (lf 129753513033766) (lf 2056395) (lf 2056395)) (lf 9445872513899808129212)) (node (node (lf 1843359) (lf 123157382692916) (lf 1843359) (lf 1843359)) (node (lf 12819292319) (lf 13959913552) (lf 12819292319) (lf 12819292319)) (node (lf 1925283) (lf 130857453863016) (lf 1925283) (lf 1925283)) (lf 3490079)) (node (node (lf 101716168319113) (lf 7822284265248361283614) (lf 101716168319113) (lf 101716168319113)) (node (lf 57729796874309) (lf 9003056017858387312648) (lf 57729796874309) (lf 57729796874309)) (lf 68726792478765) (lf 3318163)))) (node (node (node (node (lf 1138821) (lf 3285391) (lf 1138821) (lf 1138821)) (node (lf 59926403915789) (lf 9297969753449839362088) (lf 59926403915789) (lf 59926403915789)) (node (lf 1663051) (lf 7231952416195958210572) (lf 1663051) (lf 1663051)) (lf 139104127393965)) (node (node (lf 13490266249) (lf 17046986878) (lf 13490266249) (lf 13490266249)) (node (lf 101716973625493) (lf 936833943771676680) (lf 101716973625493) (lf 101716973625493)) (node (lf 134705007206597) (lf 129752439291926) (lf 134705007206597) (lf 134705007206597)) (lf 7986896951)) (node (node (lf 10256777031044682629126) (lf 112160789856286) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 1548443) (lf 1130511269750145062) (lf 1548443) (lf 1548443)) (node (lf 1135030266232471756) (lf 8707908139066776682552) (lf 1135030266232471756) (lf 1135030266232471756)) (lf 17249050849)) (node (node (lf 125906229436549) (lf 117661166649416) (lf 125906229436549) (lf 125906229436549)) (node (lf 581699) (lf 1071984265065775208) (lf 581699) (lf 581699)) (lf 15906676901) (lf 3424567))) (node (node (node (lf 1409359877) (lf 3359103) (lf 1409359877) (lf 1409359877)) (node (lf 11142328850567594852390) (lf 9298077839840896450600) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 112713566560397) (lf 130851279847436) (lf 112713566560397) (lf 112713566560397)) (lf 1958125)) (node (node (lf 5167751181) (lf 878296496611885096) (lf 5167751181) (lf 5167751181)) (node (lf 65424633258007) (lf 1130512367516958732) (lf 65424633258007) (lf 65424633258007)) (node (lf 135804116164807) (lf 9002839860469435924516) (lf 135804116164807) (lf 135804116164807)) (lf 1144050111280234678)) (node (node (lf 100615985488007) (lf 139649252048936) (lf 100615985488007) (lf 100615985488007)) (node (lf 532541) (lf 1130531062167699512) (lf 532541) (lf 532541)) (node (lf 14967038111) (lf 8707908145663846449220) (lf 14967038111) (lf 14967038111)) (lf 3482023)) (node (node (lf 127005875314855) (lf 138553498501216) (lf 127005875314855) (lf 127005875314855)) (node (lf 125908377215173) (lf 90169080578056) (lf 125908377215173) (lf 125908377215173)) (lf 16577798375) (lf 3227973))) (node (node (node (lf 13221666949) (lf 13087653934) (lf 13221666949) (lf 13221666949)) (node (lf 1417385) (lf 9371810776238875213870) (lf 1417385) (lf 1417385)) (node (lf 7449698319) (lf 1153035863346249742) (lf 7449698319) (lf 7449698319)) (lf 1153052362330144976)) (node (node (lf 783713206178758790) (lf 1135006073083625524) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 9076653869361651925142) (lf 1130531059349127182) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1827037) (lf 7674674288259443916838) (lf 1827037) (lf 1827037)) (lf 2056435)) (node (node (lf 1269907) (lf 112161863598126) (lf 1269907) (lf 1269907)) (node (lf 4362592303) (lf 1130538759554515012) (lf 4362592303) (lf 4362592303)) (node (lf 106994141370981130044981282) (lf 130855843250256) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3277079)) (node (node (lf 57728185999397) (lf 6715398556030482104350) (lf 57728185999397) (lf 57728185999397)) (node (lf 1035945575462789314) (lf 107761266884616) (lf 1035945575462789314) (lf 1035945575462789314)) (lf 15638241449) (lf 3342675))) (node (node (node (lf 10134610055) (lf 13690830915) (lf 10134610055) (lf 10134610055)) (node (lf 31339638579237) (lf 9298113881832055013440) (lf 31339638579237) (lf 31339638579237)) (node (lf 1728595) (lf 1153035863748902932) (lf 1728595) (lf 1728595)) (lf 68727329300533)) (node (node (lf 3556941829) (lf 1135019267223158860) (lf 3556941829) (lf 3556941829)) (node (lf 101717107974313) (lf 828752501791981604) (lf 101717107974313) (lf 101717107974313)) (node (lf 6510321749) (lf 9003056034351061729318) (lf 6510321749) (lf 6510321749)) (lf 14093884496544902529086)) (node (node (lf 319523) (lf 109963377180726) (lf 319523) (lf 319523)) (node (lf 17114325151) (lf 1130531063778312272) (lf 17114325151) (lf 17114325151)) (node (lf 1876069) (lf 130857722298476) (lf 1876069) (lf 1876069)) (lf 3227941)) (node (node (lf 15637881001) (lf 7822338308443889827870) (lf 15637881001) (lf 15637881001)) (node (lf 12101532530700077023300) (lf 1153055654153191432) (lf 12101532530700077023300) (lf 12101532530700077023300)) (lf 13429788191944845393964) (lf 3473761)))) (node (node (node (node (lf 1138823) (lf 3449251) (lf 1138823) (lf 1138823)) (node (lf 11611234445) (lf 9371765736944066543656) (lf 11611234445) (lf 11611234445)) (node (lf 15772246155) (lf 8707691942095406694412) (lf 15772246155) (lf 15772246155)) (lf 8523735087)) (node (node (lf 5033287691) (lf 783715955963707422) (lf 5033287691) (lf 5033287691)) (node (lf 6936804533563976614036) (lf 16845438984) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 990909030104334484) (lf 17181098006) (lf 990909030104334484) (lf 990909030104334484)) (lf 7986667575)) (node (node (lf 10671546515) (lf 138549069316126) (lf 10671546515) (lf 10671546515)) (node (lf 1564827) (lf 1044926383417786406) (lf 1564827) (lf 1564827)) (node (lf 8523620447) (lf 7674737355146901635140) (lf 8523620447) (lf 8523620447)) (lf 1157564759124213952)) (node (node (lf 8412526037914533249156) (lf 116561923440716) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1630403) (lf 140754334580840) (lf 1630403) (lf 1630403)) (lf 9003074085041038983332) (lf 3506491))) (node (node (node (lf 2483134469) (lf 3506559) (lf 2483134469) (lf 2483134469)) (node (lf 12819226791) (lf 7895990184446622285868) (lf 12819226791) (lf 12819226791)) (node (lf 121509793800333) (lf 8781695091172493295628) (lf 121509793800333) (lf 121509793800333)) (lf 2105583)) (node (node (lf 94567463469188) (lf 954870334661230632) (lf 94567463469188) (lf 94567463469188)) (node (lf 93696104730989123407855638) (lf 1130533258238197772) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 135804116066455) (lf 114360215797796) (lf 135804116066455) (lf 135804116066455)) (lf 7986913385)) (node (node (lf 7896026205551422750854) (lf 105564659515436) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 8389107765) (lf 1130537659237564472) (lf 8389107765) (lf 8389107765)) (node (lf 1585320401457348688) (lf 114362497499206) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3178761)) (node (node (lf 8486322024707362447522) (lf 6420223629252828135454) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 125908377182341) (lf 1153011673687425032) (lf 125908377182341) (lf 125908377182341)) (lf 16040911047) (lf 3211591))) (node (node (node (lf 1543577607) (lf 12215148598) (lf 1543577607) (lf 1543577607)) (node (lf 1466419) (lf 7527136372163099492404) (lf 1466419) (lf 1466419)) (node (lf 12322920488879407054862) (lf 134149948997646) (lf 12322920488879407054862) (lf 12322920488879407054862)) (lf 16577896691)) (node (node (lf 95668115988614) (lf 963877534855512118) (lf 95668115988614) (lf 95668115988614)) (node (lf 1515577) (lf 140754333843470) (lf 1515577) (lf 1515577)) (node (lf 1810587) (lf 9076626837863919976486) (lf 1810587) (lf 1810587)) (lf 14020088513050675347516)) (node (node (lf 1279072875734794252) (lf 138550143057966) (lf 1279072875734794252) (lf 1279072875734794252)) (node (lf 4228309023) (lf 13288824902) (lf 4228309023) (lf 4228309023)) (node (lf 1876163) (lf 8707908152260916215888) (lf 1876163) (lf 1876163)) (lf 3440925)) (node (node (lf 11342766245) (lf 7895990176750040891422) (lf 11342766245) (lf 11342766245)) (node (lf 1035945575395639430) (lf 114358336749576) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 7449960491) (lf 3539285))) (node (node (node (lf 13355901063) (lf 14227767363) (lf 13355901063) (lf 13355901063)) (node (lf 64325255864341) (lf 9298113888429124780108) (lf 64325255864341) (lf 64325255864341)) (node (lf 16309199059) (lf 134150351650836) (lf 16309199059) (lf 16309199059)) (lf 134706483601589)) (node (node (lf 12147925139) (lf 1135024764781297750) (lf 12147925139) (lf 12147925139)) (node (lf 12953526453) (lf 1130512369127571492) (lf 12953526453) (lf 12953526453)) (node (lf 6241820749) (lf 8707746009480191049784) (lf 6241820749) (lf 6241820749)) (lf 141304358953199)) (node (node (lf 1368227) (lf 123157516910646) (lf 1368227) (lf 1368227)) (node (lf 1441187619047702584) (lf 16846225512) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 7852630117) (lf 135255903092846) (lf 7852630117) (lf 7852630117)) (lf 3260711)) (node (node (lf 7181017131) (lf 6715389554328785485864) (lf 7181017131) (lf 7181017131)) (node (lf 128107132035271) (lf 81373255860236) (lf 128107132035271) (lf 128107132035271)) (lf 15906726061) (lf 3162467)))) (node (node (node (node (lf 1204363) (lf 3219847) (lf 1204363) (lf 1204363)) (node (lf 12684992653) (lf 9298023796645367906344) (lf 12684992653) (lf 12684992653)) (node (lf 59928820162629) (lf 108861046964236) (lf 59928820162629) (lf 59928820162629)) (lf 17114718439)) (node (node (lf 11476787339) (lf 918821190502735902) (lf 11476787339) (lf 11476787339)) (node (lf 9002857884217955877012) (lf 1071941932593037320) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1098999269653250196) (lf 91270471270436) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 140204310421687)) (node (node (lf 12282224791) (lf 98967321215016) (lf 12282224791) (lf 12282224791)) (node (lf 2056371) (lf 1130538757541249062) (lf 2056371) (lf 2056371)) (node (lf 6376054815) (lf 8707800059272789360708) (lf 6376054815) (lf 6376054815)) (lf 3219847)) (node (node (lf 30239724199943) (lf 139651667968076) (lf 30239724199943) (lf 30239724199943)) (node (lf 46734412161093) (lf 1130538762373087342) (lf 46734412161093) (lf 46734412161093)) (lf 7047274567) (lf 3408193))) (node (node (node (lf 4630814725) (lf 13087522846) (lf 4630814725) (lf 4630814725)) (node (lf 96218744414351) (lf 7379562415175108132908) (lf 96218744414351) (lf 96218744414351)) (node (lf 8707800064226900869260) (lf 81373390077966) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 1941737)) (node (node (lf 918828891447050372) (lf 900827139401121836) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 135802505339063) (lf 1130494775464869902) (lf 135802505339063) (lf 135802505339063)) (node (lf 1108003719927611542) (lf 134151425392676) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 206716105818168)) (node (node (lf 1515671) (lf 117659287601196) (lf 1515671) (lf 1515671)) (node (lf 12953559221) (lf 936856485035114564) (lf 12953559221) (lf 12953559221)) (node (lf 193520556802128) (lf 127556637229126) (lf 193520556802128) (lf 193520556802128)) (lf 3326217)) (node (node (lf 1384489) (lf 9371702681051725103134) (lf 1384489) (lf 1384489)) (node (lf 8412670170696942895236) (lf 8560036922513145774088) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 15503777959) (lf 3457353))) (node (node (node (lf 2617368583) (lf 12885450816) (lf 2617368583) (lf 2617368583)) (node (lf 12282405043) (lf 7379562420672666271798) (lf 12282405043) (lf 12282405043)) (node (lf 6510223433) (lf 82473304375316) (lf 6510223433) (lf 6510223433)) (lf 9224480056519836713138)) (node (node (lf 5570207763) (lf 1135014321366990912) (lf 5570207763) (lf 5570207763)) (node (lf 4362543159) (lf 16845537300) (lf 4362543159) (lf 4362543159)) (node (lf 1826971) (lf 114360350015526) (lf 1826971) (lf 1826971)) (lf 139104664527037)) (node (node (lf 10671546511) (lf 109963242962996) (lf 10671546511) (lf 10671546511)) (node (lf 8523341855) (lf 1130534361642156102) (lf 8523341855) (lf 8523341855)) (node (lf 1892547) (lf 1153052360450097232) (lf 1892547) (lf 1892547)) (lf 3359007)) (node (node (lf 15637749927) (lf 7527091324072197799966) (lf 15637749927) (lf 15637749927)) (node (lf 40136939708425) (lf 127552476479496) (lf 40136939708425) (lf 40136939708425)) (lf 16040943819) (lf 3359067))) (node (node (node (lf 1188972292462395396) (lf 14362001475) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 93091568025198314593222676) (lf 1130485978969063432) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 16309182611) (lf 90170020102166) (lf 16309182611) (lf 16309182611)) (lf 134705544077493)) (node (node (lf 14295408773) (lf 1144052856904466556) (lf 14295408773) (lf 14295408773)) (node (lf 516147) (lf 1130531060825522212) (lf 516147) (lf 516147)) (node (lf 761933) (lf 8707800052675719594040) (lf 761933) (lf 761933)) (lf 9445881521099197104318)) (node (node (lf 29140078370853) (lf 112163071557696) (lf 29140078370853) (lf 29140078370853)) (node (lf 175926223011896) (lf 16375832692) (lf 175926223011896) (lf 175926223011896)) (node (lf 7852564517) (lf 9003074085033454960744) (lf 7852564517) (lf 7852564517)) (lf 3375405)) (node (node (lf 15772000427) (lf 7379481348182792060968) (lf 15772000427) (lf 15772000427)) (node (lf 128106595131529) (lf 90169349013516) (lf 128106595131529) (lf 128106595131529)) (lf 16980484325) (lf 3178857))))) (node (node (node (node (node (lf 548871) (lf 3244397) (lf 548871) (lf 548871)) (node (lf 1417261) (lf 7379508369780556333096) (lf 1417261) (lf 1417261)) (node (lf 1044945627757707400) (lf 7674593209172499939340) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 15906480301)) (node (node (lf 13490004103) (lf 16912769148) (lf 13490004103) (lf 13490004103)) (node (lf 134702322573461) (lf 828747552714588168) (lf 134702322573461) (lf 134702322573461)) (node (lf 12544308438262509879316) (lf 114359276273686) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 9298262528114529304756)) (node (node (lf 47832447049751) (lf 100066161770526) (lf 47832447049751) (lf 47832447049751)) (node (lf 1564861) (lf 140748495478820) (lf 1564861) (lf 1564861)) (node (lf 14832804045) (lf 134152767569976) (lf 14832804045) (lf 14832804045)) (lf 17249067233)) (node (node (lf 99517145063557) (lf 139650862661696) (lf 99517145063557) (lf 99517145063557)) (node (lf 17248559289) (lf 2097275) (lf 17248559289) (lf 17248559289)) (lf 15638241445) (lf 3326259))) (node (node (node (lf 7158066364012550996100) (lf 3473789) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 61026049810471) (lf 9371846801737359360040) (lf 61026049810471) (lf 61026049810471)) (node (lf 100344827939109294114947084) (lf 1153035863212032012) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 1144045712696983726)) (node (node (lf 3020005387) (lf 1135014319085289502) (lf 3020005387) (lf 3020005387)) (node (lf 65424767508519) (lf 1130494775330652172) (lf 65424767508519) (lf 65424767508519)) (node (lf 12618104422856248672326) (lf 101166076067876) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 135805189939383)) (node (node (lf 100615985488019) (lf 116559507521576) (lf 100615985488019) (lf 100615985488019)) (node (lf 1548349) (lf 12349300792) (lf 1548349) (lf 1548349)) (node (lf 17114603743) (lf 134153572876356) (lf 17114603743) (lf 17114603743)) (lf 3350935)) (node (node (lf 88859811120685952352403462) (lf 123159664394326) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 117111747322053) (lf 8707502788712033533960) (lf 117111747322053) (lf 117111747322053)) (lf 7986798631) (lf 3547567))) (node (node (node (lf 11074117765) (lf 13087637548) (lf 11074117765) (lf 11074117765)) (node (lf 1433769) (lf 7822239238048180518958) (lf 1433769) (lf 1433769)) (node (lf 5436399631) (lf 107761669537806) (lf 5436399631) (lf 5436399631)) (lf 2105577)) (node (node (lf 3154370575) (lf 954862087988478004) (lf 3154370575) (lf 3154370575)) (node (lf 135801968320663) (lf 1130517865209397262) (lf 135801968320663) (lf 135801968320663)) (node (lf 778323) (lf 1153049058962374692) (lf 778323) (lf 778323)) (lf 1040507)) (node (node (lf 1515657) (lf 100067235512366) (lf 1515657) (lf 1515657)) (node (lf 1135012671898681516) (lf 1130533261996294212) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 17248821457) (lf 17181491270) (lf 17248821457) (lf 17248821457)) (lf 3326229)) (node (node (lf 57728185999399) (lf 7895981169550786134046) (lf 57728185999399) (lf 57728185999399)) (node (lf 127008023060679) (lf 8707691939896383438856) (lf 127008023060679) (lf 127008023060679)) (lf 15638257865) (lf 3457359))) (node (node (node (lf 10134560903) (lf 13423370312) (lf 10134560903) (lf 10134560903)) (node (lf 16308920467) (lf 9371846814931498893376) (lf 16308920467) (lf 16308920467)) (node (lf 15101206733) (lf 108861583835156) (lf 15101206733) (lf 15101206733)) (lf 8389566549)) (node (node (lf 1220629) (lf 1144024264971190339) (lf 1220629) (lf 1220629)) (node (lf 4362543145) (lf 16845553686) (lf 4362543145) (lf 4362543145)) (node (lf 1663131) (lf 135251071254566) (lf 1663131) (lf 1663131)) (lf 9335178535360133824700)) (node (node (lf 1843393) (lf 138550545711156) (lf 1843393) (lf 1843393)) (node (lf 17114325175) (lf 13959651408) (lf 17114325175) (lf 17114325175)) (node (lf 1990851) (lf 134155988795496) (lf 1990851) (lf 1990851)) (lf 3522847)) (node (node (lf 128105521160357) (lf 9298023791147809767454) (lf 128105521160357) (lf 128105521160357)) (node (lf 44535120437257) (lf 1153049057083326472) (lf 44535120437257) (lf 44535120437257)) (lf 68726792429613) (lf 3375457)))) (node (node (node (node (lf 1204357) (lf 3482023) (lf 1204357) (lf 1204357)) (node (lf 11068532865973856059428) (lf 7379517376979811090472) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 630859) (lf 7674674273965792755724) (lf 630859) (lf 630859)) (lf 9298226494919463764140)) (node (node (lf 900812293645844612) (lf 17046683715) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 134702591025317) (lf 1130517864806744072) (lf 134702591025317) (lf 134702591025317)) (node (lf 121510330671253) (lf 130851950936086) (lf 121510330671253) (lf 121510330671253)) (lf 8523800663)) (node (node (lf 10256777044239291965458) (lf 116558836432926) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 2056381) (lf 1130512369261789222) (lf 2056381) (lf 2056381)) (node (lf 1826911) (lf 9003056044246666379320) (lf 1826911) (lf 1826911)) (lf 17249050817)) (node (node (lf 6641602578041397330052) (lf 123158724870216) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 614467) (lf 1130534363923857512) (lf 614467) (lf 614467)) (lf 16443547845) (lf 3277113))) (node (node (node (lf 2483101701) (lf 3383707) (lf 2483101701) (lf 2483101701)) (node (lf 11142328850567594852366) (lf 9371864816135868874792) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 130306155323589) (lf 134149814779916) (lf 130306155323589) (lf 130306155323589)) (lf 17248936169)) (node (node (lf 9887797121270128132100) (lf 900812295390167080) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 65425170161703) (lf 10403020812) (lf 65425170161703) (lf 65425170161703)) (node (lf 118211661586583) (lf 1153022670682914852) (lf 118211661586583) (lf 118211661586583)) (lf 1112522164304265398)) (node (node (lf 118208171532423) (lf 95669054717996) (lf 118208171532423) (lf 118208171532423)) (node (lf 8389140541) (lf 1130533261190987832) (lf 8389140541) (lf 8389140541)) (node (lf 17114587295) (lf 1153051260133146692) (lf 17114587295) (lf 17114587295)) (lf 3514795)) (node (node (lf 100617059360903) (lf 139653010145376) (lf 100617059360903) (lf 100617059360903)) (node (lf 117111478853765) (lf 8560027915313891016712) (lf 117111478853765) (lf 117111478853765)) (lf 15638257863) (lf 3293509))) (node (node (node (lf 13221798021) (lf 12080930868) (lf 13221798021) (lf 13221798021)) (node (lf 1581229) (lf 9371846805035894243374) (lf 1581229) (lf 1581229)) (node (lf 7449665551) (lf 127552879132686) (lf 7449665551) (lf 7449665551)) (lf 7986913395)) (node (node (lf 86871016292486) (lf 1135014320561684532) (lf 86871016292486) (lf 86871016292486)) (node (lf 9076626847213796245654) (lf 1071941932995690510) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1810643) (lf 101166210285606) (lf 1810643) (lf 1810643)) (lf 2056427)) (node (node (lf 1269899) (lf 116559910174766) (lf 1269899) (lf 1269899)) (node (lf 4362592287) (lf 140750642962500) (lf 4362592287) (lf 4362592287)) (node (lf 1892581) (lf 134154378182736) (lf 1892581) (lf 1892581)) (lf 3293463)) (node (node (lf 57727112224777) (lf 7084333437505344225310) (lf 57727112224777) (lf 57727112224777)) (node (lf 963880284776317062) (lf 8707745983091911983112) (lf 963880284776317062) (lf 963880284776317062)) (lf 15638012073) (lf 3375445))) (node (node (node (lf 11208351879) (lf 13691805772) (lf 11208351879) (lf 11208351879)) (node (lf 64324987412501) (lf 9298077857433082495048) (lf 64324987412501) (lf 64324987412501)) (node (lf 5839167571) (lf 127553281785876) (lf 5839167571) (lf 5839167571)) (lf 68727329169461)) (node (node (lf 5704425477) (lf 1144026468625399884) (lf 5704425477) (lf 5704425477)) (node (lf 12416639157) (lf 828752499644497956) (lf 12416639157) (lf 12416639157)) (node (lf 6510321741) (lf 1153049059096592422) (lf 6510321741) (lf 6510321741)) (lf 14093884496544902398014)) (node (node (lf 352291) (lf 112162400469046) (lf 352291) (lf 352291)) (node (lf 9371810785588483047582) (lf 1130534362313244752) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 7315726437) (lf 135255768875116) (lf 7315726437) (lf 7315726437)) (lf 3309861)) (node (node (lf 15637749897) (lf 9298077834343338311710) (lf 15637749897) (lf 15637749897)) (node (lf 114912455614661) (lf 6051171644292049518604) (lf 114912455614661) (lf 114912455614661)) (lf 13429788191944442740780) (lf 3490145)))) (node (node (node (node (lf 1204359) (lf 3506553) (lf 1204359) (lf 1204359)) (node (lf 12684992677) (lf 7379562412976084877352) (lf 12684992677) (lf 12684992677)) (node (lf 1053954476615417994) (lf 1153022669072302092) (lf 1053954476615417994) (lf 1053954476615417994)) (lf 13503584176538450182190)) (node (node (lf 9597722763) (lf 783713201077731358) (lf 9597722763) (lf 9597722763)) (node (lf 9002857885867424759972) (lf 1044920334828765192) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1098999269653364884) (lf 9003074039953478221846) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 69826975260727)) (node (node (lf 12282159251) (lf 139648580960286) (lf 12282159251) (lf 12282159251)) (node (lf 2056383) (lf 1130531060959739942) (lf 2056383) (lf 2056383)) (node (lf 6510338079) (lf 108864805060676) (lf 6510338079) (lf 6510338079)) (lf 3162371)) (node (node (lf 8412526040113556504708) (lf 117661435084876) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1663171) (lf 1130534364192292972) (lf 1663171) (lf 1663171)) (lf 1892455) (lf 3522875))) (node (node (node (lf 4630618117) (lf 3539327) (lf 4630618117) (lf 4630618117)) (node (lf 11745419407) (lf 7084360466799689891884) (lf 11745419407) (lf 11745419407)) (node (lf 130305886822541) (lf 9003056020057410568204) (lf 130305886822541) (lf 130305886822541)) (lf 1958097)) (node (node (lf 112159649513604) (lf 1135014319756378152) (lf 112159649513604) (lf 112159649513604)) (node (lf 93696104703966975552176150) (lf 1130537656284774412) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1108007568553951430) (lf 127554355527716) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 7986913337)) (node (node (lf 1237141) (lf 109962706092076) (lf 1237141) (lf 1237141)) (node (lf 499757) (lf 140749837656120) (lf 499757) (lf 499757)) (node (lf 193520556818524) (lf 8560226107782356140102) (lf 193520556818524) (lf 193520556818524)) (lf 3211529)) (node (node (lf 8486285992611741450374) (lf 6715371534432717832222) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 8412670172896167502018) (lf 6789149491433807593480) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 16040911015) (lf 3260743))) (node (node (node (lf 2617319431) (lf 13087719478) (lf 2617319431) (lf 2617319431)) (node (lf 3691421747) (lf 7822284277342989189172) (lf 3691421747) (lf 3691421747)) (node (lf 1712209) (lf 135249460641806) (lf 1712209) (lf 1712209)) (lf 16443662547)) (node (node (lf 783713206178758790) (lf 1135007172595253302) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 35737953558581) (lf 1130493676355878932) (lf 35737953558581) (lf 35737953558581)) (node (lf 1827027) (lf 1153022670817132582) (lf 1827027) (lf 1827027)) (lf 14020088513050675216444)) (node (node (lf 1302559) (lf 139649654702126) (lf 1302559) (lf 1302559)) (node (lf 8523341879) (lf 16845946950) (lf 8523341879) (lf 8523341879)) (node (lf 1876131) (lf 9003056057440805912656) (lf 1876131) (lf 1876131)) (lf 3473693)) (node (node (lf 92919941079177) (lf 9297942726354516951070) (lf 92919941079177) (lf 92919941079177)) (node (lf 1646665) (lf 8560226073697495678984) (lf 1646665) (lf 1646665)) (lf 16040960235) (lf 3359063))) (node (node (node (lf 13356032135) (lf 14228676692) (lf 13356032135) (lf 13356032135)) (node (lf 64324987297813) (lf 1130480481410842632) (lf 64324987297813) (lf 64324987297813)) (node (lf 14295916691) (lf 135249863294996) (lf 14295916691) (lf 14295916691)) (lf 139104664461525)) (node (node (lf 14295408787) (lf 1135024766928781398) (lf 14295408787) (lf 14295408787)) (node (lf 12416622761) (lf 11007123492) (lf 12416622761) (lf 12416622761)) (node (lf 8389369941) (lf 108863999754296) (lf 8389369941) (lf 8389369941)) (lf 9445881521099734106334)) (node (node (lf 1400995) (lf 138550679928886) (lf 1400995) (lf 1400995)) (node (lf 1441187619047702584) (lf 15838961772) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 7315693637) (lf 135256305746036) (lf 7315693637) (lf 7315693637)) (lf 3309863)) (node (node (lf 7181033515) (lf 7084324435803647606824) (lf 7181033515) (lf 7181033515)) (node (lf 114912455614601) (lf 82472767504396) (lf 114912455614601) (lf 114912455614601)) (lf 139104127639757) (lf 3195235)))) (node (node (node (node (lf 1335435) (lf 3375485) (lf 1335435) (lf 1335435)) (node (lf 130303739076749) (lf 9371810772940340330536) (lf 130303739076749) (lf 130303739076749)) (node (lf 44535388872717) (lf 8560181039900245147660) (lf 44535388872717) (lf 44535388872717)) (lf 16040911023)) (node (node (lf 13624270987) (lf 918841536971112478) (lf 13624270987) (lf 13624270987)) (node (lf 9002857885867424645268) (lf 1130534357481406472) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1761367) (lf 8560036937906308562980) (lf 1761367) (lf 1761367)) (lf 135805995245751)) (node (node (lf 14429708439) (lf 100066832859176) (lf 14429708439) (lf 14429708439)) (node (lf 1400987) (lf 140754334040102) (lf 1400987) (lf 1400987)) (node (lf 1040479) (lf 1153035866970128452) (lf 1040479) (lf 1040479)) (lf 3260675)) (node (node (lf 56628540203047) (lf 117661971955796) (lf 56628540203047) (lf 56628540203047)) (node (lf 97926681115943860034904130) (lf 140754334629998) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (lf 7047274535) (lf 3440961))) (node (node (node (lf 9463472261) (lf 11275624488) (lf 9463472261) (lf 9463472261)) (node (lf 131403384938639) (lf 9298023798844391161900) (lf 131403384938639) (lf 131403384938639)) (node (lf 8707854109071898132620) (lf 82472901722126) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 17248919761)) (node (node (lf 112161729912964) (lf 1135001675037114412) (lf 112161729912964) (lf 112161729912964)) (node (lf 135802102669479) (lf 828747553117241358) (lf 135802102669479) (lf 135802102669479)) (node (lf 1108007568553853078) (lf 17181212708) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 206716105719864)) (node (node (lf 12416376969) (lf 123156845821996) (lf 12416376969) (lf 12416376969)) (node (lf 16980123837) (lf 1130517868833275972) (lf 16980123837) (lf 16980123837)) (node (lf 15101321425) (lf 129755660517446) (lf 15101321425) (lf 15101321425)) (lf 3178765)) (node (node (lf 31338833174565) (lf 6715389548831227346974) (lf 31338833174565) (lf 31338833174565)) (node (lf 8412670172895966150788) (lf 9002758780282980319240) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 9076870068535266164902) (lf 3391821))) (node (node (node (lf 2617434119) (lf 13087801408) (lf 2617434119) (lf 2617434119)) (node (lf 12148170899) (lf 9371846809433940754486) (lf 12148170899) (lf 12148170899)) (node (lf 53331750395977) (lf 91269397528596) (lf 53331750395977) (lf 53331750395977)) (lf 2007157)) (node (node (lf 3422740499) (lf 918844280247222307) (lf 3422740499) (lf 3422740499)) (node (lf 3825655849) (lf 1130537656821645332) (lf 3825655849) (lf 3825655849)) (node (lf 1728715) (lf 8560226090190170095654) (lf 1728715) (lf 1728715)) (lf 9445872513900345131228)) (node (node (lf 12819095695) (lf 112162266251316) (lf 12819095695) (lf 12819095695)) (node (lf 12953575607) (lf 1130537660177088582) (lf 12953575607) (lf 12953575607)) (node (lf 1892515) (lf 9076897076931306881104) (lf 1892515) (lf 1892515)) (lf 3408159)) (node (node (lf 12416524453) (lf 9371765731446508404766) (lf 12416524453) (lf 12416524453)) (node (lf 57729796874311) (lf 129751499767816) (lf 57729796874311) (lf 57729796874311)) (lf 15772246187) (lf 3391835))) (node (node (node (lf 1188989884648439812) (lf 15033172003) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 101716973740197) (lf 738675560167014408) (lf 101716973740197) (lf 101716973740197)) (node (lf 8929188018558074372242) (lf 91269531746326) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 1135041812513980628)) (node (node (lf 14295670933) (lf 92369580261406) (lf 14295670933) (lf 14295670933)) (node (lf 516139) (lf 1130533259848810532) (lf 516139) (lf 516139)) (node (lf 1024093) (lf 9002947957855609290808) (lf 1024093) (lf 1024093)) (lf 9408965512754617893054)) (node (node (lf 88255274414894044227608610) (lf 116561118134336) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 1581247) (lf 16846323828) (lf 1581247) (lf 1581247)) (node (lf 6778560549) (lf 9003083092232709718120) (lf 6778560549) (lf 6778560549)) (lf 3457325)) (node (node (lf 11745452171) (lf 7822203205952626606120) (lf 11745452171) (lf 11745452171)) (node (lf 128107132035209) (lf 8781388846397831544844) (lf 128107132035209) (lf 128107132035209)) (lf 15906676941) (lf 3211625))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3309933) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 24741897609229) (lf 7822230227550390878248) (lf 24741897609229) (lf 24741897609229)) (node (lf 1044949476249747592) (lf 8781397853597086302220) (lf 1044949476249747592) (lf 1044949476249747592)) (lf 139104127590605)) (node (node (lf 11342520453) (lf 16912449603) (lf 11342520453) (lf 11342520453)) (node (lf 103916265447589) (lf 1130511267736879112) (lf 103916265447589) (lf 103916265447589)) (node (lf 134704470319301) (lf 1153035863883120662) (lf 134704470319301) (lf 134704470319301)) (lf 1135041811574325428)) (node (node (lf 47832446984199) (lf 105563719991326) (lf 47832446984199) (lf 47832446984199)) (node (lf 1548467) (lf 828753601303609382) (lf 1548467) (lf 1548467)) (node (lf 16980353237) (lf 135252279214136) (lf 16980353237) (lf 16980353237)) (lf 17249067201)) (node (node (lf 99517413499013) (lf 112163608428616) (lf 99517413499013) (lf 99517413499013)) (node (lf 2105537) (lf 2097403) (lf 2105537) (lf 2105537)) (lf 16443613413) (lf 3424565))) (node (node (node (lf 1089541) (lf 3506557) (lf 1089541) (lf 1089541)) (node (lf 61026049777679) (lf 7822338313941447966760) (lf 61026049777679) (lf 61026049777679)) (node (lf 114912724082885) (lf 127552744914956) (lf 114912724082885) (lf 114912724082885)) (lf 16040960233)) (node (node (lf 3020005381) (lf 1144003926154002462) (lf 3020005381) (lf 3020005381)) (node (lf 65424767508503) (lf 1130504670935449612) (lf 65424767508503) (lf 65424767508503)) (node (lf 12618104422856248672278) (lf 8560118002699601379364) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 1144050111280365782)) (node (node (lf 118208171532435) (lf 123156577386536) (lf 118208171532435) (lf 118208171532435)) (node (lf 4362575925) (lf 16845832248) (lf 4362575925) (lf 4362575925)) (node (lf 15101321375) (lf 135253084520516) (lf 15101321375) (lf 15101321375)) (lf 3416479)) (node (node (lf 100617059377319) (lf 138552827412566) (lf 100617059377319) (lf 100617059377319)) (node (lf 125907840344261) (lf 6125057697579801018376) (lf 125907840344261) (lf 125907840344261)) (lf 6912794663) (lf 3178821))) (node (node (node (lf 13221601413) (lf 11678277678) (lf 13221601413) (lf 13221601413)) (node (lf 1581231) (lf 9371765740242601426990) (lf 1581231) (lf 1581231)) (node (lf 7449747471) (lf 108861181181966) (lf 7449747471) (lf 7449747471)) (lf 1908945)) (node (node (lf 96217938911371) (lf 954870335466537012) (lf 96217938911371) (lf 96217938911371)) (node (lf 7010591510958326464662) (lf 10403037198) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 680011) (lf 9003083054849314373668) (lf 680011) (lf 680011)) (lf 2072827)) (node (node (lf 101165137297544) (lf 105564793733166) (lf 101165137297544) (lf 101165137297544)) (node (lf 1564735) (lf 1130534361507938372) (lf 1564735) (lf 1564735)) (node (lf 1153045214564942032) (lf 127557308317776) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3162391)) (node (node (lf 57727112241161) (lf 9297933719155262193694) (lf 57727112241161) (lf 57727112241161)) (node (lf 118210990497927) (lf 1153022668803866632) (lf 118210990497927) (lf 118210990497927)) (lf 15638257833) (lf 3539279))) (node (node (node (lf 11208302727) (lf 13690830883) (lf 11208302727) (lf 11208302727)) (node (lf 8929043885775664726162) (lf 7822338327135587500096) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 15101206729) (lf 114359142055956) (lf 15101206729) (lf 15101206729)) (lf 8389566517)) (node (node (lf 3556941843) (lf 954875276826345507) (lf 3556941843) (lf 3556941843)) (node (lf 11511056563710617616424) (lf 747687708499165220) (lf 11511056563710617616424) (lf 11511056563710617616424)) (node (lf 9224371956932425629850) (lf 17181229094) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 2089087)) (node (node (lf 15033958558) (lf 139650057355316) (lf 15033958558) (lf 15033958558)) (node (lf 12819226783) (lf 16846028880) (lf 12819226783) (lf 12819226783)) (node (lf 1990819) (lf 135255500439656) (lf 1990819) (lf 1990819)) (lf 3178789)) (node (node (lf 128104447385737) (lf 9371810767442782191646) (lf 128104447385737) (lf 128104447385737)) (node (lf 57729259970569) (lf 8781713103371979554824) (lf 57729259970569) (lf 57729259970569)) (lf 68726792233005) (lf 3408225)))) (node (node (node (node (lf 1335429) (lf 3252619) (lf 1335429) (lf 1335429)) (node (lf 11068532865973856059404) (lf 7527091329569755938856) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 15772262603) (lf 101164465455116) (lf 15772262603) (lf 15772262603)) (lf 1957999)) (node (node (lf 1138699) (lf 17047249022) (lf 1138699) (lf 1138699)) (node (lf 134702859460757) (lf 10402988040) (lf 134702859460757) (lf 134702859460757)) (node (lf 134704470204565) (lf 134150485868566) (lf 134704470204565) (lf 134704470204565)) (lf 8523800631)) (node (node (lf 10256777044238822162438) (lf 117658348077086) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 1564851) (lf 11141341222) (lf 1564851) (lf 1564851)) (node (lf 6510338135) (lf 1153049060304551992) (lf 6510338135) (lf 6510338135)) (lf 141304224555201)) (node (node (lf 8412526040113757855906) (lf 138551887888456) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 680003) (lf 1130537662458789992) (lf 680003) (lf 680003)) (lf 16443547813) (lf 3359035))) (node (node (node (lf 4630585349) (lf 3408255) (lf 4630585349) (lf 4630585349)) (node (lf 11745452199) (lf 9298113868637915480104) (lf 11745452199) (lf 11745452199)) (node (lf 114912724033677) (lf 135249326424076) (lf 114912724033677) (lf 114912724033677)) (lf 1958121)) (node (node (lf 112711552835723) (lf 900827139132686376) (lf 112711552835723) (lf 112711552835723)) (node (lf 65424633159703) (lf 16845471756) (lf 65424633159703) (lf 65424633159703)) (node (lf 135804116164759) (lf 107763145932836) (lf 135804116164759) (lf 135804116164759)) (lf 1144050110474928310)) (node (node (lf 118209782210711) (lf 98967589650476) (lf 118209782210711) (lf 118209782210711)) (node (lf 4094074925) (lf 1071957876786708536) (lf 4094074925) (lf 4094074925)) (node (lf 1843297) (lf 9003083072441500418116) (lf 1843297) (lf 1843297)) (lf 3547567)) (node (node (lf 127005875364007) (lf 139654889193596) (lf 127005875364007) (lf 127005875364007)) (node (lf 125908377247941) (lf 8707601867903835865096) (lf 125908377247941) (lf 125908377247941)) (lf 15638257831) (lf 3342661))) (node (node (node (lf 7231862348606289805445) (lf 12080144436) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1581225) (lf 7896125293534955274286) (lf 1581225) (lf 1581225)) (node (lf 12322920488879407054918) (lf 129751902421006) (lf 12322920488879407054918) (lf 12322920488879407054918)) (lf 7852679219)) (node (node (lf 95667109314694) (lf 900819991971561526) (lf 95667109314694) (lf 95667109314694)) (node (lf 9076653869361651826838) (lf 1130534357884059662) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1810635) (lf 8560118003799113007142) (lf 1810635) (lf 1810635)) (lf 2072701)) (node (node (lf 156136825651220) (lf 117659421818926) (lf 156136825651220) (lf 156136825651220)) (node (lf 8523358271) (lf 140754334285892) (lf 8523358271) (lf 8523358271)) (node (lf 1925349) (lf 135253889826896) (lf 1925349) (lf 1925349)) (lf 3375389)) (node (node (lf 57728185999369) (lf 7527055295275178770462) (lf 57728185999369) (lf 57728185999369)) (node (lf 1035937878814244998) (lf 7674737322161552801800) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 1049465172316979368) (lf 3391829))) (node (node (node (lf 13355835527) (lf 14227767331) (lf 13355835527) (lf 13355835527)) (node (lf 31339638464533) (lf 9371864833728054919240) (lf 31339638464533) (lf 31339638464533)) (node (lf 102158438002440724053245970) (lf 129752305074196) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (lf 139104664576213)) (node (node (lf 5704687637) (lf 1135023665269669972) (lf 5704687637) (lf 5704687637)) (node (lf 12953526455) (lf 1130504672546062372) (lf 12953526455) (lf 12953526455)) (node (lf 8389402717) (lf 7674728341350577111096) (lf 8389402717) (lf 8389402717)) (lf 14093884496544365527102)) (node (node (lf 417827) (lf 116560447045686) (lf 417827) (lf 417827)) (node (lf 1581121) (lf 1130537660848177232) (lf 1581121) (lf 1581121)) (node (lf 7047258181) (lf 17181802604) (lf 7047258181) (lf 7047258181)) (lf 3162407)) (node (node (lf 8560118005452542083208) (lf 9371864810638310735902) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 128106595147973) (lf 6124958620587021942796) (lf 128106595147973) (lf 128106595147973)) (lf 16980484331) (lf 3514795)))) (node (node (node (node (lf 1335431) (lf 3539321) (lf 1335431) (lf 1335431)) (node (lf 11611185293) (lf 7527136365566029725736) (lf 11611185293) (lf 11611185293)) (node (lf 1679437) (lf 107761535320076) (lf 1679437) (lf 1679437)) (lf 17114718443)) (node (node (lf 11476770955) (lf 810737553727979550) (lf 11476770955) (lf 11476770955)) (node (lf 9002857885867424759956) (lf 1130531058946473992) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1098995421161226388) (lf 1153055655092715542) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 69826975031351)) (node (node (lf 14429642899) (lf 94569274638376) (lf 14429642899) (lf 14429642899)) (node (lf 1466539) (lf 1130533259983028262) (lf 1466539) (lf 1466539)) (node (lf 778327) (lf 114362363281476) (lf 778327) (lf 778327)) (lf 3187075)) (node (node (lf 1368103) (lf 123158993305676) (lf 1368103) (lf 1368103)) (node (lf 1728707) (lf 1130537662727225452) (lf 1728707) (lf 1728707)) (lf 7449944167) (lf 3350935))) (node (node (node (lf 2483200005) (lf 10940039198) (lf 2483200005) (lf 2483200005)) (node (lf 16040452263) (lf 9297969755648862617644) (lf 16040452263) (lf 16040452263)) (node (lf 8707854109071898132676) (lf 9003074034455920082956) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 17248919785)) (node (node (lf 918828891447050372) (lf 878297596391964716) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 93696104730989123407757334) (lf 1130538755796418572) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 999917328870719638) (lf 129753378816036) (lf 999917328870719638) (lf 999917328870719638)) (lf 7986815033)) (node (node (lf 10134659209) (lf 112161729380396) (lf 10134659209) (lf 10134659209)) (node (lf 8389107757) (lf 140754334187576) (lf 8389107757) (lf 8389107757)) (node (lf 1585320401457348688) (lf 8707800060372300988486) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3260681)) (node (node (lf 8486322021408760414342) (lf 7084306415907579953182) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 7822338331541218279556) (lf 7674593206973476683784) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 16577781959) (lf 3293511))) (node (node (node (lf 4764803079) (lf 12885426211) (lf 4764803079) (lf 4764803079)) (node (lf 3691405331) (lf 9298023803242437673012) (lf 3691405331) (lf 3691405331)) (node (lf 5436448841) (lf 17181032462) (lf 5436448841) (lf 5436448841)) (lf 16577880275)) (node (node (lf 1543675923) (lf 1135014320695902262) (lf 1543675923) (lf 1543675923)) (node (lf 3825655861) (lf 1130504671472320532) (lf 3825655861) (lf 3825655861)) (node (lf 1827019) (lf 107763280150566) (lf 1827019) (lf 1827019)) (lf 14020088513050138345532)) (node (node (lf 1288081174635470870) (lf 100067638165556) (lf 1288081174635470870) (lf 1288081174635470870)) (node (lf 4228243487) (lf 1130531063107223622) (lf 4228243487) (lf 4228243487)) (node (lf 1925351) (lf 9003074071839315427408) (lf 1925351) (lf 1925351)) (lf 3490077)) (node (node (lf 12416524455) (lf 9371729702649489375262) (lf 12416524455) (lf 12416524455)) (node (lf 44535120453701) (lf 8707800026287440527368) (lf 44535120453701) (lf 44535120453701)) (lf 15906726091) (lf 3424599))) (node (node (node (lf 7305658333200028598407) (lf 14362001443) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 93091568025198314593337380) (lf 698136016694919176) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 16309215443) (lf 17181081620) (lf 16309215443) (lf 16309215443)) (lf 139104664461493)) (node (node (lf 117110136283283) (lf 1144031966183538774) (lf 117110136283283) (lf 117110136283283)) (node (lf 864792845495992488) (lf 16845668388) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 761941) (lf 114361557975096) (lf 761941) (lf 761941)) (lf 9445881521099734106302)) (node (node (lf 1466531) (lf 139650191573046) (lf 1466531) (lf 1466531)) (node (lf 175926223028284) (lf 16846258284) (lf 175926223028284) (lf 175926223028284)) (node (lf 7315693605) (lf 17181868148) (lf 7315693605) (lf 7315693605)) (lf 3326247)) (node (node (lf 11745468587) (lf 6641611585233067819048) (lf 11745468587) (lf 11745468587)) (node (lf 128106595147913) (lf 6789140486433576091660) (lf 128106595147913) (lf 128106595147913)) (lf 139104127639725) (lf 3309923)))) (node (node (node (node (lf 1597579) (lf 3391869) (lf 1597579) (lf 1597579)) (node (lf 8707709974640019669132) (lf 7527172394363048755240) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 59928820162573) (lf 1153030365653811212) (lf 59928820162573) (lf 59928820162573)) (lf 17114718383)) (node (node (lf 13624500363) (lf 954852741804097566) (lf 13624500363) (lf 13624500363)) (node (lf 1499191) (lf 1130538755527983112) (lf 1499191) (lf 1499191)) (node (lf 65426781003847) (lf 8707610890496253411364) (lf 65426781003847) (lf 65426781003847)) (lf 140204310323415)) (node (node (lf 12282159239) (lf 105564391079976) (lf 12282159239) (lf 12282159239)) (node (lf 2056363) (lf 1130511270958104632) (lf 2056363) (lf 2056363)) (node (lf 778271) (lf 127556503011396) (lf 778271) (lf 778271)) (lf 3293443)) (node (node (lf 88859811120685952419553314) (lf 123159530176596) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 97926681079912863791333380) (lf 140754334695542) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 7986864231) (lf 3473729))) (node (node (node (lf 11074084997) (lf 13087604776) (lf 11074084997) (lf 11074084997)) (node (lf 8781505959233624260750) (lf 9371846803936382615596) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 8707854107422429315212) (lf 90169483231246) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 2105581)) (node (node (lf 1171471) (lf 1144021519279570988) (lf 1171471) (lf 1171471)) (node (lf 135801968418983) (lf 1130504671069667342) (lf 135801968418983) (lf 135801968418983)) (node (lf 9076798001593970114710) (lf 8707908128071660404772) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 206715971502136)) (node (node (lf 1220745) (lf 138550008840236) (lf 1220745) (lf 1220745)) (node (lf 12685058221) (lf 13154607172) (lf 12685058221) (lf 12685058221)) (node (lf 17248821471) (lf 130855172161606) (lf 17248821471) (lf 17248821471)) (lf 3178773)) (node (node (lf 22542605918217) (lf 7084324430306089467934) (lf 22542605918217) (lf 22542605918217)) (node (lf 1630279) (lf 1153012773199069192) (lf 1630279) (lf 1630279)) (lf 1908841) (lf 3457357))) (node (node (node (lf 4764917767) (lf 13422362659) (lf 4764917767) (lf 4764917767)) (node (lf 16308936883) (lf 9371900852629469298742) (lf 16308936883) (lf 16308936883)) (node (lf 1513262256791060552) (lf 7674674278363839266836) (lf 1513262256791060552) (lf 1513262256791060552)) (lf 8389566579)) (node (node (lf 14161191059) (lf 918844288233209928) (lf 14161191059) (lf 14161191059)) (node (lf 35737953542185) (lf 1130494776001740822) (lf 35737953542185) (lf 35737953542185)) (node (lf 2056403) (lf 1153035864956862502) (lf 2056403) (lf 2056403)) (lf 9445872513900345131196)) (node (node (lf 8191210140077751713934) (lf 116560312827956) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 17114341567) (lf 1130538759688732742) (lf 17114341567) (lf 17114341567)) (node (lf 1990891) (lf 1153055658985029712) (lf 1990891) (lf 1990891)) (lf 3440927)) (node (node (lf 11342749833) (lf 7379562407478526738462) (lf 11342749833) (lf 11342749833)) (node (lf 44535120453641) (lf 17180983304) (lf 44535120453641) (lf 44535120453641)) (lf 9224444023324234301610) (lf 3490139))) (node (node (node (lf 9740205152082650513412) (lf 15033720928) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 134702591025331) (lf 1130493675550572552) (lf 134702591025331) (lf 134702591025331)) (node (lf 1744981) (lf 101165136543766) (lf 1744981) (lf 1744981)) (lf 1135041812513980596)) (node (node (lf 117110136283269) (lf 94568603549726) (lf 117110136283269) (lf 117110136283269)) (node (lf 1007679) (lf 1130534359360454692) (lf 1007679) (lf 1007679)) (node (lf 15101305045) (lf 1153035866164822072) (lf 15101305045) (lf 15101305045)) (lf 17249067261)) (node (node (lf 88255274378863047984037892) (lf 117660629778496) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1581245) (lf 16510050422) (lf 1581245) (lf 1581245)) (node (lf 15906709733) (lf 9003083094431732973676) (lf 15906709733) (lf 15906709733)) (lf 3359023)) (node (node (lf 15772016811) (lf 9297942731852075089960) (lf 15772016811) (lf 15772016811)) (node (lf 1044949476249747652) (lf 9076536751577721241612) (lf 1044949476249747652) (lf 1044949476249747652)) (lf 15906676909) (lf 3309929))))))
set_option maxRecDepth 524288 in
private def p26618 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xa6a767c6530d4d376602e85a51d290f3e1c985ad07ee0f3a24dc1731bb1125e24b84cd09350eee1c883ba9d9b137426b84b49d9715443534747821e1e9c40c87469d930a8c0d14ec38722011c7614ec78ba217a2762c49d0d553a8e06b810e8f533a8c3db47358f52206c39a80809d8710d41dc4ec180a60202219c4330856139a75fc4ab09cd3af602180b49d770afc16183228feb206c3fa854a836f05cc0db4eb98b5a0fbc75bc5830b9d01f6725807c9d6b02540674e5f82d601542d28e5e9d670af40db4eb1871200bc1d04eaf8ca61b6433e4ead9b661d72755c1ff0645392e72587a89d5305ac2d282af03453a9e0b585a703453a96025814690031cec3cb88010b85084e10d821306453a8e3f187749d43135c21b46b18b621ac425ec55f0c4912ee25d84d5097937be03a8dee9d3f11c425c4e9d8ca616342b447398e72043a6ccc3911b313a5e1578e968e733a443da42cf8fc61ce2166c2cd061e0b3a74dc5810b9d38fe0b48e3e9d3319f412f86809d2f05ac2ce805d03450f2e1c983ca9d2b05ac06b82a30346043c749c7731d23202c3a5429d80de0f3a14cc29d060e0a62747cd8502ad376603a8dd89d1b047429584b8946f28dc52b8337146928de1968327065228da745c4d109960d9437c4687869a145471646818d0e15443404e89904a1df6406877c94d7199c3348a6a9d0f16440ca44898912139a742c09501653a0e329867e9d03194c2c6867e85770aec15c83229cff0d841634e7d8ace009273cce79188539d673a8d469cf739dc6074e79989a1ae46294e77985a1ae4613417f82d200cc105817e9ceb353435c8cf69ce702540654e71812a02da357c6c90d8e1c4a355c6ab0ab21aba0dcc5b9037139be06781f9012a087a736c39109fe14041de4e6b906a1e5618187a50f291e2e409878a9cd31aa435382c5096d399e04a80b49ccb11cc32d4e63812a0332730c17503f2009272fc2a50345397600b85689cb700a40198bb09cb335d435c8d069caf0e2c03083c29cab096c1914e538d6a3402728c0d30e65393e18584e69c9b39344b2866512bd3936333866913411da63b48e4b90361cd2415c0d30ff51f36415882d0f992cce1f483dd15112b76599826f15b939262418e4790461f4640987d09c8b15a4365865709cd207e1818799105a1e3a393c81f0e4e390e3f385349023208c35dc6bb0e531ca440846d189de1b421cfc389073d1ec640c87b08da71b0c36946558d961952720c3890ade0f8c1cf46558caa139a71fc26f0ae200dc0c04e3d8cf21b8271dc11d0a56057a05ec52d06d61bea05cc0b9001602f2716ce2d0a6938e628283a5087138de36485290d461be271ac357018a0562708c34b1c2138ce33a866f0ad138c619b85e70dad38be29b8e2d86ee1c263f687ef0f411b8e364835f0a4a1c2437c85b1067a140c37185d51c4538ae29286c90e1238a61af86fa9c4f129c3eb875e9c4b14243714e238d8e1b8437186530b0e15a20f1c171007e163c14681e303251c6e02583b68e33001c38d871887a701cc1e94e218a6e1bbc70fc7570fc90f4e1c984b30b6e0f4a70ec5830769386e2b8817e8e870d9437b47218e421d0a70cc2cb0972096c23881008917121c24584e69c2f14bc0b341db82e616bc0ed81b49c2b141421e4e1384b60b22708c32d06ed383e67b8d470d6e353a37ec6c90df91e36405878c9c1b0e440b8804d0049382e12381669c1311c42734e078b1210c41de480990322022566cacf159a139a702c591009a0ee23d6c7e30f59380e40d87689c03194c3564dff87e61d162d68df48e4b1c943a240a1829a0282119c233045e0c8a6fec09d01990f361c983cc9beb0e4c1e74def872637d23adcdef0eb537ee2288df98e561d82368c6c30da137de36481b90b6a16e437e4df58b760f3a6f9c5b9036d37c60b981b89bdf20b43f24ded81ea03ec01247c18a0a124a398c51109e2114439887c09bd70e4c1e94de9872616ec1e94de782e616ec0dc4de58c0237526f1c82d0f811d064058740900b203c4024de18ca619f26efc5030682377636386e29bb7206c3d44dd98b7606da3eac82d0fa91f166d987e68e571cac3e247318e621f9429b4dd79b261f9a3ecc7ef0fb11f5e39487d69bab142421f47538f0e204c3a94dd38fce1d463938751029d1bde36486f69ba31ea440d87fc9b9f199c19986d49b9b1e1c40988229b9715343544dc986f6209a6e3c0ff0762126a6e2c757103936de1988db69b870b446e0c317047d36fe0ba817706451dbe3b788190f4d36f620884e69b771b1c1a1860b0dc9366e3618d9a9b73018c046800b019936de36184fd0cce1b526cec3491b3936d63cd8db390421d426d8cd9f06e536be1ca839709cd36b623684849b5711b42534da98162061c10f4da781ca197424a4da584b6368e0fb833f0645368627e814e9b3f364c3cd4d9d84aa0aca6cdc4fd0da936662c683ba9b2f1d9c069c8190edd0346068801301a51fce41a87a386e61cbe39787a28e2f1c5c3f9854a8eff20b43bf4d9588e212526c9c821103d364603180cc9b1f0d341bb8d8d82b2362e3cc8d89905a1d6a6c3c1591b0b20cc3b1c7ef0ec51d5e416882a8e5b20ac416879886f71cb43ab43798a2214da17cc37b05f20de26c1c4f10656053a6c0c515069a055a29dc40f086d14e629d84c10a71) (q (ReplayFast.packedGroup 6 0x1f4e3ac87d2902f1cbc40b4fc18e163ec27dfcd930da93ef634686ec9f77162c0c94fb983060a527dbc471096d3ed632e82969f6706641584fb18c0637727d7c8271f5b1e5c29844539bf2114a744ce890419361e1ad8d870dd93eae2db83ca9f5337742f084249f4f184c3774dcd9b9a09e27d2c82f1b261e927d1c4c509053e8623884909f3f1a3c332851d06aa1bb46e28d9a9f3b13d433286d49f3714747c94f998cca366a7cbcdc50da93e563c8883289530f0425446978d2e1bb27c9c3551f231a3c3764f8f81de054a7c6cdc50dd93e2e3df87548fb31f644194f898b6e3b727c3c58f031d3e1620a84e6904b179c3f080ab104a1efc2124f838b0a063a7c0c07307993dfe2c28f7d807e06427bdc5a703413b4e341867d04b63b4a6f8c06d1be13de60378eda874312041d0482180da20823bdc74b0ef6083a7bbc04503213dd63cc83769ec316447b041e580920792799c591009a3cca7b9c0490b1e0a440c94f71808e0eda7b7c591009a0ef27b6c79b06e93dae2cd83e1005a3da62b888009ecf00b40404f658abe153c3414f6383ba0a340c94f61809a0eea7afc0290b2e2006400807e9d6b08d475a4441844e110277ac04b1de91fe602387f89e93160c7a441e583ca16147aec28b03253d561388f549eb70b3c03d4f5980e61d127abc57d073d3d562bd81809c5715f47154f5381fa0a5a7a8c40f0bbd3d3e12d82ca9e9b16b41f78e9a9e97168c02a822700fe39440d04f4987de0ee27a3c5bb03693d1639e80ac9e870e7c6e885c29e83163c0c94f3f84b60d841654f3d899612e279dc54d1be93ce607e8d949e6f045c0714f358b0a0642799c1b7036a064c6d281909cd716440c946eb9cd61baa798c04107f20232797c59103213cb610b8190879f01a41e74f2b8ffa170a794c03f03193c9e03483f7011911062ce81c7034110ee21d84cf088137c611e85b51be1208611e88209e4b009409280ca9e470d8c165447b88f619640714f21870e059a78fc5350f0a1f9a78ec25b05253c6e2dc81b49e33098c7324f1783fe15a278ac48f0779025e04b82029c83106c7204f1386ca0c8a788c5030db93c3e2c483bc9e1b16cc6f54ec980ba3b22785c7930e9d3c2627f84929e0f140421b40f781ee038a6e7c0351b9d0e862bc83a09e0b0c141684f038b060ee2780c5ab0b9d3bfe13080e29dfb141477dc49309ba10e277cc1d900ce20b277bc0910e313bd62478d989de701a41e64eef88b6249a74ec45b10fd39a635686a706c6394e296815e9c7b10440504af195e22bcc2734dc386c2370a718c71f0ee938ae20e839e9c3737dc2b780390ffa376c1d04df78ade170a6e7c41d1c81371e2c483b89b3b135424a482d846e20862da81b48e831d0400348198b760f42409c4f10a69203e2dc8e68901b05cc6fb47f987223bba3fbc06d1dc91fbe1c88e9c8fdb1acc72947e382d2386a3f0c6c31c611f7e3638e3c8dc71b8c71547dd8a0a371a0bec16902f906060b48180873b0e241ce43a387120e8a3edc2d51b3906960b581a487870e2c1e141a182d606820cfc16b033d1bae36286ea8de31b1437846ed8d8a1bb23d2c6c31b9d1b5636186d48daf1b0c36b46ef8d8a1bba3b2c7a50ec91d663d287588f231fbc3c847978fde1fb238ec7970e391c8e3cb87228e771e5c39d471f8fc61c7a3dbc7e30f6d1d363f1874c8f7f20343df47bb901a1eea3bcc80d0ef11e1e40987868f0b20843c2478390421e0a3dec8210f791e4e41687928f1320b43c447c9901e1f2238ac8190e29152e3fc854a8f971fdc2a544c98fc213223c9c7db09911e463ef84c88f0b1f74264446f8f9611ba181c79306051e0e3c8830284b31e0c12c471d8f0a0962003c71d000d1c5638a80068e3f1c7c00347238e46001a778c5b307953a9e0308ea6853b0e4c14e4e8782e23a1a732c6cb1cc905fe2bb817e9c77052471d4e258d8e389271ac51f1c6938fe0e58e3e8e370e4438d4e298d9238a2703c3911c0d38761c88e1c81c7052c071465b8d96196a101c17504051bd636486f48df31b2437c46fb8d921bea0dac173036906ce0b981b2882b0e5420a419582e206520c9c1710325063e0b8818e832305c40c841b182e606c21dbc391076d0ef61c883bc8bbf1b342ef46e18d8e1b8236fc6c70dbd1b7636386dc87a30e4c1e8426782ee099a23ec39708f906360b8818c82bf05240af46e58d8e1b926cdc3391b350ee61c883b8876b0e441da42c580e20b12710c5b71c4138de1b28e36817b1b2405e4de780ea379a702c3911c0936ee2848dba9ddf10bc1dc4eed804a156c0da4eeb923a1a3c4954ee988e212d2773c11300493b960ec808c9dc7019c0b981d9046a06d2770c3f11be93b7e2db8df49dbb01a46fa4edb8b6637d2761c5891d8536961b08da48eef1e5c3bb4ec9838a3b2276cc41108793afe00580ce9be716c475f482b9056170a162c173058a37ca76bc4091be93ace0b98eb28f9f120c3f388210f9d3b560aa8166891b36d41b840df81be139a244c48d09110e861c483a0834705ac0d14ec982d616747644ed386820c8a75fc6f30d4d06e60388173058a06e2757c5871d5d3ace2dc8eb29bd301d46f44e9589623afa710c39300e612cc1e8481b80ba3a52405c5050929200e2898e208f1f206c401474b905a1e3c18147378e96202c39b4ed1867e) (ReplayFast.packedGroup 6 0x6da852c82d0ad2007c06750a382762af2850c25f0645427e1c8839307fd42762a8854d0d59426e7da829a8ed720143b55099864636fc0fd8568a0df39bc83780631cdd195e32b8568a12f018c55e509588120ffc0348deaa127019c0d8422b860208aa848c3a5086d423e04d8202a11b09f4191508b8a5a0dac37e46238c4615a2844c69b0ad1421e0fd8f50a10b0d246d850839b36039432e8496a10318847a8507f8e5e0dda83ec363064541d60fd85de9e5b01147965067820a418628d8156a07b137421b4ff984b6046c1654fdd874e164a7dcc3a5092d3ed618b821e85030a0410f4f7f84b63c8a7bdc6190c3a15a27afc3e91ebd200e36288029c9f14247274a9583aa2a526d5c59d20cd109619a84249517143c6d5457b8af62a2a7b5c3651ff1361e2908d869eaf0cfc7dc4e2b839a3daa220c055088100ce0198e2a88df0e3c237425982de096238ec16f0e393cce19a8e2696d314845b4469786aa1a5a563c339158d3ad60368eb4831f163c0c7403b80763d5a797c0611ef53c5627a8fdc9cb3396435986b71a092a6e2c68a9a9dcb0e4c83a4e87809a3cba387c33d0e1d079e0f38f7e903301d440c4e5d809a3a1a727c6c7085a109c7278ddc9ca70d6c6c487570a422da40ab8689020612e2713c4fb20792e2e27d83751b6a40f25bdc8290e5e38425b4c35b0dd92cbe19c84fd1b66364c0a78fb51b352c8e0d38e7e8d2f146434b4b138a0211942a34b0f86520dc2153c5211b121d5c0ab82a70dd92c1e2898534955f143c4094aad955e2ab42734af99c4e055a3a0c09100621d0257ac5351c3e1bb2575c52d06d61be2573c11b06c60b1a564c32d1f392b1e27e81508c17182c71246f786d2187c37b4abd86d6394a550c0671dc910c601f81df20ed0ade214843109cd0ad615b82fb05692a6e0258f14952b019c2dc8f32951709d40c04a85801237d20c7c1dd031d20ae1d28408834320ac0d04a8196a62cfc1eb8b6294ef04e425c482d803239721d0c6a3097d0876022821c80fb2dd431d807c81ab013483b407d96ea415c03e8a8f16e2071c587407d96ea29dc2c581bb043220b40c79077009a0124013905701aa2a3c563805116e22cfc5bd906100fa0e8253bca7720ae18fc5504a7796e2073457a482da0ae20b453b8af9210129de542907d152920b682b81bb20ee190454081bb001220b406a8a7695032bac54a8a81038a2a1253bca7715362a2c59181cf16d12a6e59781cf17152a2e2238ac9039e2af253bca8b14ee111c54d4a7d95ce29f454081bd15092bae589907e95cf2bac0e481c315cd2bae58381bf15d5420659481cd15d52be60e78af8a0ff2ca40e38b069627073c0e18b12a0fb072c0e78a7c95f32a540e48af8843b162c10e8190a0af18ec82b507ba0f6072c0e28ae6a0f72bac0e08b06a0af415c5b8507987fe023282bc1bb20f22bd40e59056a0f300fc83bc2191fe53d8e2c78f62a0eb052c0a6817300ea0092839c23901a141c60238436a0df01bc20340d5846a0352836cf63032641ae1458494a0d314840ac50678ada071c2e140d5829a052403680d4a0cb190431f84db09a605242a38166a0c713f419c86d6a0c30f9c59f4f4780ea3d1a82fc77d0f3d3f4627e8fd0a0bb05240b347418e8203c282dc5a7103541662aa8024a0af05145925055829605341c880410049414e4c380ab1269414649180ab122d2b66091814687430e8456c504f815624b2826c55f0c193dae02b8f6aa097015c1e1504987220e4c2024e7d829605342b28e7ca08f07240405045854a28027adcf5b0ed9406628a9018a087014c7515041869a0dd23efc50706821f7a81fc5bb00ea3cca0c7c28d031d40f60558150a07703f417a81469f1717c42fe8568884b116427680ab02a23e2c21250398b12161c248503786ea1e2c3ce50358d9a40ce2ed84e6825b118c1d48408824f049c0968024a063118c300850908e20e9480f84910a7638ca817c471092510962768424a05b17ec2f78568a05719c433b8568a053144c7c890279c3e14d2812c5590a9a1a0a811c409080216b46f54f9186aa3e42810c7c50a6d407e2e2901d878a0ffa80dc4dd09ae12e280cc159202f1d6c29a50158a2614544f34d199a322f541ed8d34841f0ca410747e189da3ebc3f050138c0210da808c1a70599403e382900d8c3e40327fcc6a31ff140361b486faa017364c7cc500986e6401e39686ec8e1f140c38750058efe08a20d9c5b90365400e27787a4a00311e40714fff867a37727fec4cd09713fee03681b09ff3048c1654ff786b614843774ff58a5238a213dc32f02f60b8c13d4ff38b1606427dac0e51f691c3e3878ddc9fe3195c23e4fef9022366a3c0c78104593fb62c5818e8f031d8c3c04feb833208a27f4c4eb0a613e462898f90841f07c41074dcd89f21f823e5c66d1b9910962068424835b06b473f471f8e3e1f2a7f3c5ff0be615a27f2c34f1f7b14647de4fe38cba366a7f0c34f0dd93f7e4148f989fbb0ccc33686d48f9b11b434684850f9a1bb27c6c51b06b61a347c68f989f830d0c7e04fdb89ae10f27ecc58907751e463c888269faf36c436a4fd58d12040c1664fd38a423e4a7e8c3731b3e1b5a7e7c4dd08793f3612a8dcd8666373436a4fcb8f161d7a7e0c5031f813f262c683b89f8f16d40d94fc58eae1bba7e1c47501c5))) (q (q (ReplayFast.packedGroup 6 0x8ac7d94bd5822a4642369ce93034909ae0e08bd4840f0cbc103827104d61b4a8e2c25504f1470e19686d69c8b16dc72250fd83e20cbc3c144bd8ab212f20d3c361034e0d6c2908b2321fa0b22305c3430c1546260d382f115cd36868c48da08fb70b543ed4279866209e2769c58d1da509e613c9184a383007400b80caa37f027420a45f786d61b240a48dbf0bee37728dec01b002a033a2fbc5f7226946ee7408494a3731a8c74f515d869e45728dbc01b001a02d2088c32723550436195837680070444001810ca36b0cac88e51b39b6646126e4d1851b923c528c9cdb3232509e60778278a363033c0af51af807a02d28d6c81d0e9e0cc46d0826d1b3546ae1a791a985c20dd28d3c6010db938c61c58e30a34b14ac74f519f9b121d5c8348ff7017e467a8d1c08b028d4686104874a9bcb0e441ca91791bc9467e307823ea33b046c55e519b8ca61aa28ccc5e11ffd17b61b285eca32f16b42b4482b8b9a20aa862c009019d3cbe1b190c49c6301847188f2ea32b1d7471a51938f361c7a8bfc33922fd46461308b22961f0d2c587518f88ea11cc133479581ce03ac39146d38f2a20a4369518d8b0a064a8c5c13f0811432e23190caa06f458426e8e388fb740dc3ed518984ea366a8c3c62f0179461619884f701de053a3e5c4fd01de1f2a833c35320cd3f1e2a6867e836706cc7e386fca30713f48c0cfa51fa539ae0268e6aa2ff36cc6c98da104e6366a7e5c1050a360acc7e58156a2fb160433f513f865a1d4e89f837084f31d4c13c4043808a010c14951458dfe43ba311d1450f310836194820c8c431884311510785ea441a8bdc29700920a528bcc01f002202ca881c185220545de290835b02ad45d61a086790a0e1b92153c35b054d2a8601e8aa0a0d30d6c8345173876203fc3e051718a0a10fc26e8498a2df010421d516da2b600fc1494bbf838a2efa8b5c3c5080d45a61a48370a2cf16142c082989f270dd43968f92a2cb157c2ab86aca2c711c48b0c3a50f81457e0c58298a2bb1fcc377515b8526452c0c8515980c6398a755c6cd1d5508ee11d8e7e825711c428283a50921049609581250049441e12d910685570d542908b690556055a850c6cb214138262828e08a2af142471285f52269455632f8716a2a7194c6e5867c8fb31f64252515188f2139a8a7c32906ed453632a867c9eef452c7bb8292a2970a4c2c782968e3b1c742a5507d84b641f28a4c8330de142b68568322a28f142430086e4a28b1d5c5b4510d81f244328a1c12f22591c7e1a78376833b06740cd871e9f4f0d647d351418a56057a89fcd9f1b35447e12d911e8077106c01d513d8a0a10da862c52b025e057a847c5b70d512eee862874e976b423c1914ba7976a2e9c0e58bba8be3185c2f8513b8996124a89cc4df09a2124a89bc52d1b5d0a862d482a095f31a4c23681ad8a362be208fc11f035944d63638aeb017a14b42d8910e8c130cfc33b86090dbd43f6344810321f944c61498759a2621d644148fe2a2671a346c3513181ca44be19c8da09d1f0d6c2908e8f1fed2f3e1ec8bcea25b096c163509780ca425a858c339216144960519124a1db0ce427e90eca25719f414a42a18b561bf2111c2a10445446e88d8bbe80db16e403681b49fbf0ce46d087591fbd44a628d835b0d2e041474746eb86b23ef2111c351054a088c37542cb82720b2a893ccd5177e0724651512586f62b1a891c0671e35448603381b69b470d9c6d1511f825e0b2a88ec3770f321d5c7d341b189f2107c36b40718366379c0d880710975446e5d981c117c942c66d08d9b01ca42c2406c52d06d620323a8c32d0da917b635186fc8bd71d443cd45498bda15242f5511585f21e643ab834f0d1e44522f8c5f11ea1446607e82989f6b0cfc7da8292a22f1e643ab91149e47096c1768f22a22b14743765113865242f2888c3610292046c573832304762af26c7c51b1b1d443e6d78e22a21b061414c4df18b72422a406c80d1be2422a885c311043d44268628798a20f069c573510585b62e2e1958b8aa20703e414951018c0238927d3c51d1f4d43fe09083c7097543f67478b68a1f7133426e843ea1f303f412e90e0a1ef0d2486750f585ca0be2879c139157a059a878c177216d43be30f80bc8f470d3c3d14cef884233ba876c6d71b922b1a875c4cb1fb543a636681fb06451e8e40e8829054e1e8a773c1191dcd439e031808ca1c7438c1bb50e58c662baa871cb2f0f3543860898fc2a1bf041428d90dd86e2362c0ab50d98f121dfc0cc82d921b10ac6180822505611df627e83390efa053a860c0c92181436e0c380f90531431e573811b218e06d23becdc91b35083e107877d0ea943667d990d7860208a286ac08b080d434e31f821ea00b0d2c70881f1200a1e62868c67d052d433e6da8376a19b14148484f759b123dd2865c3a50875432614c8e87092d20360dc880d218f01b455e50c59b1238d26f8cdf1101a01c40af50c3862e0c2418e8f16a183031c01250bf84be196a85ec34906ed42ee36b90b9a0fe20a285bc25d004942d628283a5207a12423c0ce3506ae1e02713c33709f2179c36b882706f6389a859c09d012a10e2858c65d053542263509088a15f425400480411bd6101a856c40f0822080a855c04708113c5e6df8f17064542a60228f349d6701b475950a780da) (ReplayFast.packedGroup 6 0x16445a4ce4517012c7e35b86b3163e07745a45291a5220f9c1ea8a9300563632948cb73251f05c42c28e70a51b00bc72052338d9a1b2c1c992328057074c01552858d722c9a847c6cb0d92423a0eec6cb0d8e07728cbc06f019d077614691c0805707740154ec585ea3972015c02b25093ac62a28b669ce31b343658393232d0a4602282171ce100ae0158b270d961b1c35c8b7d0b1e19f48e0829122712d2e36684e3064213642688b4b16720e4c72247358e6a3ac2015cb27251a4a3c0158ea78d722df2015c02b091e4a42399c0fd1ec100ae58883e100ae49ec2ca81bb0d921adc56d8b810056020439980d30f623a9c1e1829f1d894a461df8591009a16fc0ef83bd1ec2118c203528f83be2a4a946cb2716aa13642c881710722134436684e30642391435b8b80a51700a403f528988420e7a943c64917254a160f08b7291b32dcc1f08a9291a7236434688d2a5072a4c5aa83db16812e7e59b86b7173d4a065aa83d9168149fe36686c90b66189293ec6b7164d49ee36686cb02e20e442c88568a4f33d842308f6e83ab019c01f81d5011949de2c68d948bd3174410585e8834316740d051498a420d6471a86130ec6452292dc34f09de496a93ac4eb160d49ce1a685151c5d32761b08c9ca4e31e843cb8812a4df49bc6a247698ed23d5218cc31906260b1a893cbdf1a8a0f7c6a84bb3a24e070c0de8bb29ab7356c6a24c7984de09c463c526f97be0f6c6944d5b9a520f5c6a84c4b989611346ad526d842e3a1a72bc5a71cad1dbe3b781a499fb32cc67e8c5f84ea317a935d0cf1b05401e1a78519200e1c7a934cdb3225d3eb62898fad1fc1499e27f8490a4cb13742678490a4c7148c7db526189aa151a92fc5011d42151a6cac4ff1b29497627e85311bae366a92dc32d160e2bd43f387f11b261cbc3a886b506e93d4e12d82ed1ea520464088750a4b30cf43869100a4af1a346a752558b5a0f2a8d5c5390e1246aa804c34f2011494e19382e10fe53d462fa8f50a4a30d6c7de524f864e46a2229c0c508a549363818e36a497143c29a52498662053a886c35915e928f61958a3c97ab0bc45ea50e185ea4432840c0f521c13c960ff90808af700dc2bd47cd8a321f32035c06b1e4903de1d680f700491236195848c9f8b144c7e28534948f0d3c1a58349148d491e905908d248b2f2c1f18bdaa29b142c8a65243852a3bd41495241866e1b5282cc33502a141268249059081128f619a8a3c9ddb05cc776448d891a054279bc0f31e6d48fe2c683bca47b144c28a8914a3e347c4480523b84b6434291cc7e70a6d48de0098009016548d6494892512563e3447e52338b7615a2918c2c5096948be0e681bf19b948b610085dea137426c1db522ba4164832914c32b1c5d48365e5920d17b5489e2a683d0a44b13742678494a4470cd40a7522186821b927d6cfad10653f167e287e4a43f144c7f0521d861e0c1414a521b8a260d3c71752198e120be290bc34f100528f619c8a3c81ef11d407b521587ce345a909d0a10d5141f60a4907ca423180c8ba520f86560542905d20b1a3e0f6c69d520d87b22f42905c3e107ce3452533c4ed09d6299a38fc32d0e3d48264cd845d13213cde23c8f368e6f1cdc0855207824644b2902c1cf1a8d2ee65dc8920a40716042c28294a403160c1dd4d8b9b16453a8ffcc7f1a0e0abc666509b809a426a57ac51315e941362a8904ca3fb17ec30083bca3f70cac82051f982e205cc0f751f791fe3ccc485425d84b60d9416340f784ba03da79bc25d1e6d47d61a68376a3e701041dc51f1928a419c4a751db8516476a8f7c30f1cc9426619f9098a3db11dc34c84b899df33bc67d5059a0b20ef28f5cdb31e6542366998d4707c22f4a80bc58907693c4e1878305053527664ec82e505b626d26c6c069007e0232667c515202e055a653c34d1b19327684486fc993302ac4854bc3807e439a5d6c28721192ea6364825b1e252e9e5d68bc3175207040e68ba697872eb40e781c5174d2ea65d481c719312eb65d68bc3037a07245d34bc3999e06fc5e14bad994e32740e18baca3d3056c0a34bb988ba248a5d5d1e9175607040e68bb897572eac0e38c9aa3d332d45ed81bf19c1479e2c6867ca1370cfc023804b21353d7e0298f5ea3cb0c5c184829a81c7097407980e2a3c7047425b51e189de13b44f651df86520cb445e51dda0ce25a28edce05051a125a534c4ef09da29a285bcdbf216e0c8a8eccd9f05f1475e2ac854d0cf944ae0b88177225547560358063028d42e619690b90ea1474e2e086bea257159c2aa912a9b632b241968db08eb714dc3ad81589783333468081c1038e329401f8bc093b326dc16e89d8a3a30b6c4de51cf869638448a789c69f670d447d951cd852e194c868d14b21a1472e194832d127d1ab62b2855b0d59005600a8009020136d67998db5229d1fce1a787f31f7947262b285530d05455e1b5915685830524160815ea33311ac25f407d89a6466403e51c78a0e38cc3704d119f0e344213cc66904f147062c7867e81974704065856885830c8c070c2c101c11f6e1a487daa18b002c862519180160024066482d8a521bea32bcdaf0cae139a065c82d003e032a7f6cf871fda1b728abc1490d9236fc8ab40e181c2099e32c82669f970d4c7e54f8f8a0e3772749c33109ee3e3a115c19905ba)) (q (ReplayFast.packedGroup 6 0xd545c682bd0b460a421aac63317250af6565844717190a465a18575071211540378291171a174438b864d172216dc76b4291847249fa145c1e500c619b422a88d903ba00ac36686c90ada0a2c58581c71b560af43fd822101a60d5420f8aa91e5a0a442a68ac1088218945a3435583c64a3c03180790cda115446c81dd0056163a145c66d03ca018c0ee928d1bb61ff46d58b1083cb2ddc33684550c4d078e336845511b207940f1849916b1078e0f28b3903c62d5c2b7866d08aa018c03c8403071223640ee802b0d9a1b1c364841b251a29b446e8a1f0f4e073c0e38b21161a08742da8b5d16b617442cb915483c7018c0f28b39005e01e4336845511b2077436686cb02e216140f18b590aea106c1cf87ab100a0a2c1028ec716b616a42b4840111bd0a2e0f28b390cda078c5ac841b00c600bc0ee8575073e1e9c0698585071200ac36686cb02e23e0c79a80110ad216ac2d7835516be2c345ae8835051a2c820f1c1e5251e18dc5b0406380c607949478a8903ce081459c85850cda115446c81dd005612647968b59155615d420d828b0f562014763862f16b5018e336845503ca00ac0f18a89007e41e40f28063158619b40f2844716b618cc5b0439d888e2b0a0f1c39d0b2a078c1c986cd09c60c8426c84d102e22ddc5be858b0d662d222cac39d0cda115446c849917110e761ce8b790c662e1a2c7c409143d0e765498b410b2a163c5b984df09a21244336841b0712165c2b685d108aa23640ee86c716fa1eb41ce88e714e645543d347ad89022b6c0a192848b2b2dcc01f802b0322085c0f281710b2a2c7c5a54595807e00ac0c8820509b20e4c0b884d10d9a138c1908e450ada19b420d8ec7100e1eb46e789b5156d0d562ca85a90b5616bc5ad8b5f161a1744326816b0e2d0af60e380550341087601586cb0d8e2b820f2c66d057a18bc15e8633043a0af40f28aa311b20efc01586cd0d9216d45c984450f9a0a4455281c706aa29d23e6cabb038e071453c8145157d087615e863317261b2436682bd0b6a08742228dcf1bb61ff43e645b5846e16d431247cd843a15bc2cd8aa3077e07740158ad306aa284a313c8d909310af655188d908860af424c8b94857b110c551821d03ca23640ee85750836189c54e802f073e1e9c3d882bd0c8a2e7215eca9d077e1b245c684030b36073c0e38a6f20962cc458c868d057a2e6a313c44309c6136426884df0f9a189c2228acc8c4f189c5c647cd80561b3436581710b0a079c2228acf048642942e28bc28c4f16fc55183bf00560d5224cc6cd0d8e162c10c860c86ab00fc031907883cb079410ecaa3167a2d3c3198443168d079655188d903ba00ac36686cb02e208740f285850cda106c50f88b10c4d079610e81e50072039455188d903ba00ac26884df06aa163c24c87cd0b3622cc5b784811c3522ce7208dd114211f365b58b8f083612045134355843a15d40f28039154607741aa859b0b861ff46ed8e4116cd0d5610e857503ca00e455188d9077e07740158b6b1726106c50f839f08061eac01f8805032208147638633171908765518b6703c60794072913915460efc0ee802b043a16fc1ff8a2109022df210ec1e501ca44e455188d9077e07740158355141e120451088b307fe1f3401586cd0d9605c410e858b1562189e2e2856886ab00ac20e8a2709022e5c1aa8627171d079601584d109be2b6c7b9849103c928462cd8df6941f00ac5cb821d156907960f2866d95462d9a145c0352511079656d81e508361074336828a8f9b16140158f2d156519b6024802b0b0a3cb4015907715650a2e20e841b00563dcc145866d154e2ad435c8ab08cdb00ac7b9821d165a2e2435c8b96851700ac7b98aa3077e07743638a110516162c3368b9683cb2b6c55188d900560794513435588862e620f2c02b154623643638a2b09ea1b2451688b103ba287c1df86cd0d96136418a831b09be05c41ff858503ca15a42d785ab059212d4507866514520d543e6466d87fe19b2570c58f1ee60a3489c868483c7163c0f142bd8d961b242dc82bd0d51284e50985c28cdb288c510866d14092a8e3248b868d2b1a543fa4a139546071c58e4a1180923d724dac6b303c62df241ac1c31cbd078e01586cb0d8e3dcc89c867c83bb0f540ee81e3106a381494148d98056138c2688439043a10da41ac8350056236410b90a891b300ac27184d111b23a1c21c8639087d236627184d10c0a191c21e4835906a078c0ee88d916ad20d60f181dd15260f845aa478d96662a341f08b5083c70774015803f03c64634735878d25022d5a3c6c1dd0056078c735803f231a1e341ec8b728f1b4a045a141e383ba0f540f1928705cf4a4c70241e383ba0b9c0f1864716ad078e948806503ba2b840338b0d00560c5418d81e305a6071415182c712390b9e9488269062a018c26c806502be019c01586c70d920c6c94a81e305a60b1c5888ae5054607147648a11142626d43b986b706b61e345b482e7106a0cb483f41e383ba0f5426884df25022c9c7b081e320d54a5694880630c8e18d4565844d17194a46015803f07aa0232718c16b1c614a1e5a08b5507ae2d9a0eed291251e0f540ee8b431c0a4a1c949c02b09c6134406a926d08794a1e0ee928f250d07769488b4125261acc93e81dd16f94a4e26c839302e2134436684e30642) (ReplayFast.packedGroup 6 0xdd4820834b1122451445b4a6f868628843018f8f239129b63058de491eb0b6c17c48d79b121f943cc820309e2100c195924b217a0e5c41fc6ff107d214628883a188b214da1cbc393072e23d446b852902460e8241fc20306de14bc0b386ad95d620fc08e811b0d59212e0df8cb2907f006400f852d06d645148d8420394da217412784031112007c0089259016a21b419e870706be1b2441f807d107e15842ad855307260064008801f049a091c0c88845019e212c0da820301560c8c537819910aa096c428817b19662fe45f68635089a2ff2537cc0317de30142268635180d29b62da885d24b228b62018888914b100c4524a2b86c63fe2514c6c9226d289e27b86691b5928861a186030dbd284e1a18fb0872b14241ca4a11a30a1f4c242478183e203143c04a0f85c20be24dac5070e1a180c7ff48f18e1a1f7a476cd9f2081233619d88cc91d3095416b86931f95239e1968fd691bb141c24948c78cca199c46348cd84b60ba414b48bf86ba0b1a454c4590fc1201e46f80ab11751e7e1ac8fc48ef30d3c57a473b8c6a02f22dec2df05f1126624c816510b9126646684670b7a23642d48499111116f646683930722119c200873b0b9a201c2de85030a86100c45a82e5028a34222dec8cd069e1cec2e68393072e100c19585bd116a147417283750f321d5c7f08fbd0d1222cc47a41d18f3e1de40e845bd8e1623341c9839108ce100439d85530aca18ec6ee86dd027e0d042de8682872b0e541c89012900f0e541c8840311f6140c7e08807117e22a41a68db5202623b2403c5030d8e0e541cb880691b3140c29287010a8d1cee39d88cd8b522192459c5230969201e0a488068f5b3714564473b87260e4423383fe8d9f148c25b45bd87220e5c78445a98b520e44367873b0f5a07b42de48758a0620d629185468f5b1b3c2d481ed0c9235a439d83d907221eb46228635089a348a403c52709cd1eb600c86cf003e0914067473b872616a4367873b03b2336239dc3930b521cec0a28cf48e770e4c39d8cb10d9e16a40f68d3b027204fc6418c651d92365c71f473b8d9e077c2d446cf802200641ea808d0b5116f62de8d1707b2351a2dec3dd07ae347a2d4c391072616f490585a90c8649ba2dec5a90d9e190c2de46cf87220e4c937464d8a52139a313c8f10cd223322dec393072248322d4c393072216a45e58bd107ae2f4a2d4c39307221eb41c983911a2e0f6c6994403880616f41c983910b5219343138a808b530e4c1c8928708aa16a2326c393072a0e441cb864d1ab6150429e84e68b7b1b3c201873b07c60f5c1f285bd07262f440f68d3a900b0f9c5e746cf87221b3c68b8393072234542de840307ba0f7c1c88bcb03da347a2dec40307aa0064008808d0d9e100c2de8bd3072620141eb8bd0900b0e445e545bd8d9e100c1c98391110616f43f385390f5b0f941ef8d148b7b0e446d98d930b7a2b1c83180a30bc210ec43645bd872216f43d68d168d9f1b3c44147cd85da481a367c4550d9e1f3429c87e71b662b1c0518d9320c6178489780e50722366c32e917110e91f3620183d508d11ebe0b6816f0f051b3e22a88830b1714e480587e68807100c44184998b161262313c545170516a67588b868933126443a458b8aca1b3c24c85530cfa189c3328d770a8a353224cc4991106100e31384fd06f2100c2c5886507221f9c6d98d93158e418c05185e108c610ea201c4030b521f9c3d6cdb31b262b1c21090628b53189c27e83788b17189c29c840307221f9c2c585a911d1100e31384030e77220c19c84fd0722144429b87e71b66364c8978d9b1f3a039432e849710e9100e39d85450a82100a39dc3911a3a2cf459d864c8c4f189c432466d8a2214d2313c45507260e441ff866d0c4d1b661a783748cdb126443a85650d9e154c33e86650c8a35da313c6271105193629f85431b5d189e22a83910a22189c3f38db31b2616a42de8ac71b36418c05185e108761994474462789fa14d22dec3391b66364c0d88ac68b6b116443645a99b66364c841912e8b2b14ac8f1458f883a106c876458b9b66364c89784811b3512661c8839709fe12643ac849289330e441cb92668883028c876440387222d345a7853d1b5d0e8e26e913c86ab12041d14321807a42aa165c05305950b9e2b885c2859700b482342bd88e244ec7db42918c9232f2145c6791ea503562c386d91d0501fe2498fc90929018e2db87ee805719b4031807f005603545bb41e5a4fa2e020f1c3391fa107762228443159d01fe0ee845500c649ec173807f07f64a3c2d48a8908862a7203fc02b00c63a1c12181e308aa4a4c7b782e724f60c5418d807f080e07942dc82cb2125079622a806305ce078c20392931ede01fc0f284d9062a1b2418d84df02720b1c10ec4b70d550796031845525263dbc03f81e324f616f43198b9f1725078e031845505ce07741f88a9283bb1154031927b0056164474383910d9a138c19084d9062a1344364831b02e201e4173926d252609342e28f6f080e01fc9198e450592077420f896d1336248c4bd82dd222907765588ab70d6e2a9a03fc0630b22013401584d109be41b2031c1e300fe4a3c03180790cda11542048dee80ff07940f1928f00c601e433681dd05162d0c58a802f0aea106c0b58055073e1e9c3d7873b00fe070c595821d171e)))) (q (q (q (ReplayFast.packedGroup 6 0x411201dc41b143d00ce015803315de2c041398ad480672b74138827515ad00160198e4b251500060008b87070a15143574001970e00ac3c680010ae215b40d0400180022e1c0eb8633073a1e3402d803b000a015414f802b00ae01ac3fd87ff0f620b3c0f98f67160507ce02a802b0d92423c355849d1cae3d9c579406b8b3a170a02bc78d170e075c319839d0002016c01d80050b3a3cac0f9806b0f1a2e1c0eb8633073a000402d803b000a16740b580570fe907ce0eb839d0f1a000402d803b0d921a3c47241818eae3e9a035c1d70f1a000402d868b0075015e5c381d70c660e743c6800100b600ec00282a9055a0b4c36086c70d921a3c5388a250706299419683730f32015c51f8241149a07d43a5405783e61d2a002c29f00b600ac5748b1902d215c4035859705ce001402b87fd161a423c58d868b0fea174431f8b1680b700ac0e381cd15d100ee000878d073a2e1c0eb86330056016c57f8b190b3a015401d405b80021e341ce8b870056165c02d8180834318fc57e41818f1a00041ce81d700d6014c09d8ade80d700ac574802d0b2e3da202dc0550346034c3fd805b0c7e36ac57e405b8b2e00ee0d180d30ff60b9a000c011028a1e341ce8b8703ae18cc169802b0d822a345418a9d14fe0e0c0b5859d0ae2070417384430ffa1fec5448ddb1c06034c404805b14f201bc3fb80a3012a0684002800100ba06043f18a7b065e388454f85d3033e089430882211ce604bc31f83d11532157401d806b008e2a1a308c6c10d92297452d86e90c220dcc3fa87990ca21d2a2e9c32f000a05ac0cd82ad04aa174c34a86148ba7174c2e8877a834300ac53f81c10b3a0b9c3fe8e030fee01bc3fd80d30ae206840d18221053e423c7398a9f1d2e056c53d47f7805629fc53a817f0c7e2a6202dc22700b606823c6c8070f1a201c5b58b8703ae18cc5c6802b15f62c540df839d005a3d2c56584e309a218fc5c4892104961fdc558843d108b107c10589368fef138c2688e8520e202e21cec807073a2dca3c6c145152d0e760a281dd95260fa45b341d7970e18cc4038def03ae2dac5c6844316ad075e4038def03ae1e3401581dd19662d445b6839d039a2a343fb88aa873b1b245128613089a27ec11a8ac483bb201c6f781d70f1a07741ce802b08862bfc7158a9c873b00ac27184d909a21b2426f8a8915e22d6c0e68a250c26111c4fd8235158507763fb81dd073a2d6a3fbc0670fee08d475f478d9bde05143c68b6b152e0f7c5ab483b89fa1232403c645170d1b662d586a68c4f09146f345b594020b6c50145a98a9a1a9a2b2d0cf02a11586363870d00fa0c8a2adc31706120a4a2a9c5530ab6308420d8c168ab7107c2108d168aa73524614841d1a411266278832b1c59100e7d38d851c690e5e19391aa872b0bb479f4011893200421c9c44b0f250436072926a80230e4c44184f100222c1c3f8872f069e04321c9c88f11050e461b1811b05da3d3a1aec68d1fc10046008885c840713c458387090285079e3098fc483b7149437a414386561b6209ec3650df502de1ae80b68023093400840bb8e0638a205bc2e91e9d008e88d81bf039a33b2008c165110613c40b0801108aa0594441883b0806145444488451bca2284436401f9c3e3fa200ccfaf0f4900460b28883072200448bc85110876178492c884511622222008c165110604f445c813d0ab6154c00c85cf003207b41c881430022346c1c98d37027a2f5c1ed88648023006409e86370b52004400f80bb100e309200cc13d00460064008801f03b6093c1239077016e02347768cb3072e22bc403889c83b7050c09e8393072234dc68d8d5307b221920a1c3950bc2050c0ed870d0c95076e0a1813d0032004445a824f011a0e5a0a1c13d0ab6154c12785ce827b091c09e870d0b6a007c00c80cf072a0e4c6258d38827b059444182030b6a15842a980190c1a230c84f85cd03ce32cc09e82470c8a076c6ac8cdf19fe06f442a413d8ab6154c1c98565072204f417782f302861aa433f84970976189c45b8d5c91870e4c1c8840091772f640df8cde8b6b05942da8882916b237c45d85e711c122c627783370e4e1b5a455c44d158922966e28dcc913b30140e08c2290ab22c445a85e711550e561ca849911050e563078395111e229442a886d113a217242ac8a5111e183c42a48b988b2116c46f48a5872a16d2447c203111d21560b08854913b13b490b48918a5e11a21cac891072a18c45364891840622e4307889d09e2100c401889106b6058445248b988aa0e545164627918e189a45bc8d30d1e1a4c47b48a1a0423cca44ec40311f5224646d921711f52156278880306b620ea356c4f10d5919b63cb866c900b096c8ad46ad865649ca1cbc39307220e5c68c83d907c22f221cbc3930722344c4028d348407080c46b84f106560e5c51686ff14da2154265900d118638d4356889c90ab1bfc53688551122377242ac30b10a9224637f88550626136c31586fa90ab14441018a29113a0d3471648518e120dd241fc4f10cd90e5e101832b080613c442a883f072e42f43d0879710a12156101832b09e2235c92587e50fce1fc43ea8db30e5e3ccc85e8a2d0dfe22443ef8341108a180c6ee824b048621542ad8019036a0d9412d82ed1d16431c16386890206360454588a091231bfc53788b905c2) (ReplayFast.packedGroup 6 0x98c32d40bb8e06175405d48eb8dfe4402428c8510a69238e13081151cfd1dee380877a91c305d40bb86c906be0c8a46fc83d05e2214a46ac4fb0919234619580ef24d5233e007801d049602ca465c17502e20d0c301821e91930cac93548c589e2123245ec141092522d627b80ef05c217aa03ec37d00fa36fa456c5250df500862818ddd0c8218ec880855d001e005c010801d0fbe47f445682d305da051446c90491bea491c4719115119d22b62ae8173001e005c010817702e20074149813f20922e9c8fc8df5248e22b2335c4ef0fed198619584fb029d152e33586610a95229e19c88a385b20dd2343c4f106561a1a3fac32b069245a43fa8752913f0d8c8a148998cba28a244bcffd0a8d224e27b85ea84db09b444982d3112e0bb444c889f10ba197419587531109227e1368893112e0bb444c82d306560dd43cd8d9314f522660b18898912f0b4c2aa85670cfe29bc462832b112e23bc3a9834d1421225e19588971196461413c8db305f63db244bc32b0ea637241a688b49127224c136817702c6221444b88a71ed6226244bc4fd0aaa159c33f832b06ee42e43cd88c51b6628b2449c26d065605cc4708305067e481c0b188991126228c46a88bd05b60dc45c5879911d61d5c53288f911be2da2449c17304da2384182920702c622640b884fd06560ddc3fa90b88593190410f426d910a0b24136816314f2224c27e88c9108e38d485c865d0cca23dc44b889e91930cac7ba426d859229e442382c9110a29e4420889309fa1b0c195836f02e207c470890b90f321e6c32e874b1b6644bc072826d04a2213417a829891270d341a581631125225e07e817702e23b423fdc6250c951fd632e879b0fea0a62164c8d111160d3c2b3855d0d4e05cc0bb87fb05a60b8416682c902060c141b188e1112e23247de8d8522ed23860bb817111c11fee445834f14fe1fec4794a7f91160d3c195817109fa2a043a985eb0cba199c0728a7f11912a061a787fa94ff0bb414c48d191160d3c53f81430f321d5c7de8f9b11a129fe16d88d511a21a348034a7b910a3e644384a658a4a299253cc525201d29d616a8a73865a421436a4a718f3642f2408c4f50cca2042537c1411b2929b60b9817702e20bb4896830511c123b619682e111da1e92532c705162529766eb924a94b71cbc38f4a4d89de1d4250fc149143d28fe0828af8940b28144344899869a0d2444c4a2da25e28a60728d9484eb316c647827518f5289627790b8943f1b241b58dbe9423058c44f4a0597162102500c6431a1127ee3cc914e93e3422c3168aea902f0dd440b86bc91f7188c0a148f78cce225a472c463212122e608188b891c30a4c07e912a91bf1a3c46a48db82ee05c446bd1310529234e1fc8496918b2314465866911dd231633386651189231e1f18f4291872214333884c917f0b5417c48b982e605dc45f48a7869a0d3c45347cb84aa1f2a45bc503162611943008fda916b058c44b48b1966e36fa457cca705f122ae18282c68bdf17bc45586fb0996135c6ee83090bbd22ae18283111bba133c2ef4743873a1d0a44ec69f0fc5223e16a91c48dfb187c37e48898cf23ce2441c9ad0d1e25ca436c4591215219600980090169217607e8d9490ab096c1768296901f0d2c6da41ff83fe3d42404c5811bc117562ea86f8900f1a7c34c81d68ff73ef439681428fef0cb485d45eb865617ac0a147f581ca49a23f1c5290de91ec66d98d93225e369c36a478d86821b823bdc5250a061be42ea86fa88a7114c71a47678cce0b84408474189ee03bc508400587ca001239bc5ab0cb2075a374c089010a0092371c2991d0e45c22eac5b11bba17540ee46c180de0f3203dc5d50b66075a014c051005201ea34ac32d23e91a2e27585348d0b44bc3a08ac68ca334246bc82a519cd18f618d86c7061a00ac14986848023004464e40f7802203da310c0112131185600890f08c23004485b45d38022471a092c011024915c60088ee68ad3004431044d980224302268c0111e2d0f4600890c2873b0044844438580223f9a1c1c0111ef5049e008812686e700446f642e7802240b2156c01120610aa60088f8a84e700448154225802239820fac0111c65079600886e283bb004471141d7802215a2012c0110049074e6fa8557082900ce02980d70e6e00ca035c06b18a2111469f406b8886111c623405b80d23b8202bc1d3207d015602083b6806700b476040018066016c00080550d96136436484df101e079202acdef0067016c2df8001170e00ac03581f503de00cc0ee8b11164e0154549802b063e138c18684d909a20c6c26f83e715ee2df45a0858d1dea18f43fc829315b62ddc10f8aad04de082c4f84055805616fc0f78a9300560c6c186865d052a01ac1f08af716aa00b402b8f5500aa1d9c71080d31d922b9201dcea7164d00ce02d85bf000200ac0fa81ef00d62e1c019863f0c922c9c5bb84e309a23a9c77a8b67168210dc01d40338002016c03585bf005607d40f7831b061a0a4c50281d7006501ae015822500d62bba112c02b03960714574421d8b3a206a0fac00100b604e418a831b058e07940f9c4d90d92137c847821c83af1b2c26886c709be19fc340858d092506863408e81092501ae0e581c11611016e5c3864516e5015e593827116f9015618d831505922c9c5888b81037a)) (q (ReplayFast.packedGroup 6 0x1154230886b0a3e1f1c42483690ac21cb43078343089e210c8f587c291970e2c1c6851f1bf60562462c88d09921c2c46288cb08c221aa465c4c90a06151c26b88c50a421b141c7838d10d644043008341219a213c439918509ee3c2a462c4c90a421b141c7838d1f82210c461c4fb1e163cca45cc32d2081132644384c91163059442d48ad8d4612ea264c4fd071e0e34361851f09921cbc34a488b88220dca1c4c389071e221633284f51c922b2243fca5b099106b63498353020a06b243cc3650e591f1e28f80c507160e3422a84510f8e1d9471a48718a563eda02dc5b700b521a67978e6890c319cc0eb485989b2057a429c459133121366878be5038633b2423c3511fd52106282877d1b36039441391251df517d62fa81d6907b4874896442d885a405a41bc4ef1f4a3e4217ec2fd0412159240fc3292435204e67382af1925201e0fe80a08feb01248c647ef861e370205dc5870bae075a007c00f01751e8600788ee8e87003c3a146e9801e1ba203dc00f00f51dee00788068e5b003c3bd4063801e018a008c00f00211c7e0078e7081ef003c07b4657801e195a2e9c00f0ba5049600781248ae3003c2b84569801e15a226cc00f09b10e76007839c8acf003c5374385801e0e121c1c00f0705158e0079054824f003c0934373801e0dca173c00f05cd0ab600782ac8553003c1544273801e09ca2aec00f0fdd07d600781f483cb003c0f241dd801e07720ebc00f03ad009600780248aab0174754438781fa0dfe47284dd22c10df63098780864b14248d3426d89de144422d8018844719148c3420f888e2f9a0c0c3410d0505de8848e1082eb0c4c26d86fa82e702ac1078f3282e32ecc66a8cad037e2f1a065c1bd19d9008e6878cd5038232b2010cce7197a06fc5ef401d9b9a179c74440178046446c65181c71989003e00782230042005c445871f0a3a1e843cb826d102621fa00bc0cb048e2162007c0cb048e216406582431082008411180cb048e09141218a7920ba05dc2ae86c90aaa159c1b484d1030205d40b9861f047e007400b80cd02b60d14536800f016619240b88e27107a21a442982e506921fd46d88145028221c481b8a9e84470084442418182ea05cc30f8369047e005c00e90ef0199032e065824d10b20604065824d004209b40b38a1f067e221427e884706960c920c0c88b0196060412688588303008444288471c2206043cc420789fe119c2a340cb8042158c2ae855502e6159c40f80cb10c20e041c3837d06fe21e44428841106e211c361833706ae081c470872d1b7e222c58e8223044e214c45c8e8e840f1b0c420800f02e200745828b3501662ae446d8207109921e65688ad31b7d218640f802102ce09b442c481f903e058442c481f8042003c00e91df10c2211c1a580b309e222143fb85e1103d2186010826d10fd207e277852f1082211c1a585110fee01f471785e710e23a7443088688e5b0e1c1be837f116118467cb92508ac30da44564325910a213446182e111cd01f619683770f36364c564402180420df442c807d06c60dac0b18853111621fc7c881438e5a23d203ec02106fa21641a3807d037605cc41b832b0286214c46f836511160ddc3cc8d890eae45dc7ea8b68828700841be8859065620dc1a382db06e21e643ab81431fa6222a0a1c02106fa20dc1a3885906560b6c1b887991b120da471a8846804301f4122824f119e092c42088590656050c363800f02ea005c00e83250682184482e870b00410c9642c82e11099050e42c88470696005c00e8b8b06e221a43cc87a11b121e5c0678e35106e22dc43f84f11c76492c43c407d8d8e05cc0b8883d118a050c03e8859064a140c17285611b7e29f483d9057165219146ee4561907a050c03e8859064a0b941a3870b1f824404502407d8d8e0e1c03e4325828620f40ba8177064a0df42b043258286231441e86c710b241746df88cb02cd050e462883d02e6003c0bb8171003a0c941bf83430682216412888410166213416f817b15da2fdc05588690c0232a410488b702ce4514573888b10a60d3c0a18255103d232e1b38a1f06c6211c429819910a6222c2ae81730ace0b94354868f19a523161c08859001e0514169801d118a210405982f90f361e846d987971e6621a445b860110fe2a7c28890cb0d1621c2462c24311963f0442380a310fe0d2c4624861a196218254fc83d0aba15540b981710b9e2eaa54ece870092125a54bc49b24612a5628486e48c2b061c30a4a9381ae016438a476984c24002165c2cb03921da23b5c5470282367239ac4f9081a13222bfc5810afe1b722f4c02f0e6915de20f857702fe1dac2f44a8d85c22142543c529150d28a650f8a2895170d4486c48e58a0a239231ec6cb0c7922de38588b6947f0d4c51f40578056015a1aec51306b9289e0778a26951305246d1435580720d52543c12323712a0e0158a94906b13fc41a45ef8dfe17ba39bc1770e6d1bf61b486fc94ff13fc7d0428b86820a2a53dc5811d050f4618883d08bf305cc919420b8bf2421a103c20b040d088e1138222833b05ac0ce4a6f8d8e443a115c351045528b61988da09453052489a4a118d92444247cd01721351f6e19387da85630d4415848f780562eb22fbc3430bed23ce17a910287a30c7c1e848ef8a52201c37c40bb8a520cf41af80ba8bab) (ReplayFast.packedGroup 6 0xd3c194911c86d31c9c3d241e59f3a375c345401183ca004437f89a900220794278870d12fe14d41a7832b01ba243c3f287f10eae1cbc7c88fe106ea04444b8868905a628ac4b040118b3e0da449d89a703ca1c1c4bf8011132a1164407871c802307942cf870712fe269c278801106d224ec30281e50b3e1c1c4bf89a706720d2c407845b13161ab43cd87e723521a2c4b0838713391ab66d98d93158e3e6405190cb1339167e4d489a703ca14bc356871286d3269c1b481e50e0e25fc713899509e2167c008c94f0c3e14d406e890f0a5a1f9c3f88db31b261cbc8978ac71b36418c7cc88f501ca028c32e85e1133a25c47929171075e00421b4c9a906d2269a356c8810fca1f9c3ab8db31b2644bc6cd80e50cba3e6c6db885b12e1079635689a701ba243c0f2870f135217dc283899d017a2bac2d8860b132a13c4510861704e60e844b091b30fcd1c3e0f2871d0d5a269c0f2860b132a11641ac86ad134e07945098507133a180c305899509e214dc3f38db3230a2584387922912fd203e1a5833909e238ba3cac4590c26485a0f2c0dd121e24ec0f2897f0f2a26a44688995101e43bc4a748d181ba243c3ca89a903ca25fc35689a722ae0d044b080bd15d616c48a286010c2e253c558834b11a226723cac1e512fe0d3c49d833509e238b2356c0dd121e0da44d480bd0c3e253c0f2897f0b3f49c4708436983ca496c4bf41e581ba058448740dd8d5a25fc195834d03ca167c1a180dd0f2a0da44a78877a2120dda3cac6ad1da91c76121894e8d5b09340f246958f361a522cfc9a70b3e253c12181e48b3f0794126859e8c9f0b6c428459f82ee25fa0f2c1e512fe24ec06e81550b3e253c53c81668b3f0d346c58e3483cb167c49d80dd03ca269428a84f103ca269492c89950ba33ccc3e283a08b3f24ec4d3859f12fe147c27e834d066a03740bb894f14f238b44d2459f9276269c2cf89610ba2091c4a745e58cba202a2e8c6c306ae38d43ae8d89235a43f22cfc0dd02aa167c4a78a791c15167e19d86c3066a0d5c0f88e350eba1e0c1c08253165d03764d480dd0806253a155c35b0d8a36243ab82ab0e95152e19d825b165e221a0ffc18d1f0e2a720d3c25b05d6069a06ec0dd12c226a4290835b10ee0cc42f289a50c9e25fc1bb87990f3636243ab8db322ee41a437686ef230a01642cf899d0a96269c290835b0eae1bbc3078fc10e1624ec6da89950c0244040ff84650c960c141848ab10b5e467a2a5c38906620ddc3cd8db309fa42e43fb8ac7225e174404887950a95193e2f281651349179606e8961066226a4290835b048e25fc1bb87991b121d5c83486ad0ddd03764d48ab3134a03744d38341048624ec1ad82470e16440455c40dd848624ec134887701ba091c4bf40dd871213f419a852106b61b148a787f721721e642f285e305fa36243ab874b22ee1bb437780dd0556193c2cf871c957326546da897e956f05547054ab382aa14bc70546ad888e1ab2556c163121d232e1c4866700b236dc3be882701ae03ac1bd810f158e3bdc3a448878eba20bc5b491770d12040c05b488189fa2c1a387c70f22ea26944ce85130d161f9c6d98f33049a24ea42dc8cd12c10e3e37f8a12871b16dc55643898712216c443832b110213c41c7838d15663c7a443c511110106c63a787e5103a2b1c0d885369073144434543898712058441c4389910213c446586c30712221a559c2ff1c592236294830506161bec81a87a08ceb14a423885070d8e1b746ee8675060a0c2c3d090330df50e2655b888d02aa0e240b3488d95661c0c4464ab7910213c45c288ca956b16341da4ab39102144c278838f071a1b1478f4ab18a0e07d436e4aad9bd60f4c0378abc95570cac8b44aa98656437a553c34d09192a962eb8ddc8c13182430b877a84f3095416b82788bdf185c2f74aa388e214b425c4a9f8d461bf2440c3891101049e295812702bd29f60fd81f91f091a0e2c3868294df2af4438806f013a13640674a6d8c36227252dc6ff1c6d22a628888a891df0dac351911e91970e3c1c685151e3d230e1b58e3a91631444228489989de29743d2487b87f634ea439c19905690e261c488b0889f37e4227486b9fee111c834484f881e075a3a0cd931b6644bc44c8d9a8713058c1c444c9a46e0f321c4c38910710e2e2918e9e87130e24264834d10e61194532888d071621ec2918471106a394c3858799103a221c0888d9b109e197442e4389899211fc1c48501071e1c2c880860106821b743a0884e89931324435489586e600941d8849290930f2c1e6854d00120ee2264c1630991210e1dc8a7e8993210c2928705201a132442448638e0a0f2c7d588ee9093218c44a88391092115c46548439086223243fc70b0a8d210e362887f1f821474421838f071a230a43fc163110e223427c86c3071e0e3441c852110fd287e2db829c940b0edc1da80091e7522561a5834d112923be30d81da871321cc1c4888691cf153c20a48e1876e0ed400492269197031446548df86260c2c396436986d21cb246dcdb705c24762264c4c902c620e2467c3ad205d231609786a323491d0632e8740908319a43a0438b871e0e2c28c87d98d1a1f647de47c784b60bb47b54441874a210432e90b524ca17842208e388f870b6c6d845618cca3922264c4c907160e3446288d90e02))) (q (q (ReplayFast.packedGroup 6 0x18cc2ef428182ce417419f88c306d617cc8628e67134e407c56786990cda0a042a785c923162b5a140c6990de60cfc3bd862103f60a0486985df23aa027430a466d828a0e6e3228408821b14bc0b384f1015a1d44389810d0d121de44c889a3133611741cd8d17076a163447c410d8c0614bc0b38751023a055427880ad157212ec9108def0cda0b34523810d028e01a4125808d1b1a00f47da410d86560432336c65d097637bc169814505ea0a343a98bb9175616fc3364753897637bc66d8ad110962f4a3a8c0ad118617cc12090c5076e399c2a98ac3130e264c22d858a8e7b1dec3f141f78de607da304c471096a01cc74f40638a0a11c40318166843316dc19f86a92336157c12f829b092e18940c38f4907da0864325456788e23a3408e88710b6e3cdc19f88c30be61a64862806f1cde089453781891596075a031c1490a56262c23880fd023a3a343e0880b00c621c2262d03b01163e22241c7c713b5108e1a7834913b90ab63458539098a1154241839908750906295836b0dfe1be430480bc83ef082c3bd40ad815a13c42b38959066217dc4be8471055a1f943f38d891bc636cc3de8d932492054407280a322c625ec20684591b6e260c1a18507092a40bc1cc83ad0846178439e890715b607dc10f82411e811cf62838149023a1cf457e42ad8a220e844bd80eb055a260a2fbc5110b3f46142cacdb30fce1a2a2b3c52f02ce167c2ca85f70a0e0d0c0a48603023a159a2cac7510b3e11c427880ad0eb21f943f387f11bc636cc3978d83117e2b1407280bf22c616541df87950ea626623cac511081a116422847598a2211c41d08753133218142829163219603d40578595078e22523a9c32701d60b843338a750ea625b41a788c513351d4629781670b3e13c4056875112ca17dc4b382ad12ba1e5458045f78b3e141c37f85f68ea31444075895d07421fc439788f524b6255c46289668b3f14443ac8751107e1f9c3f88db30e5e46145768111134638dc19382e104861bfc4a6859f13451d4628884f10ea2390a3acc32b12be14440f2868b12ca1f943f887570e5e23d44ab8a5b16051cf623888c3017e22c41df85948dcb1fc43978a0e8acf090c4ce86e4872f2a942b3412b8d460b32075c12b0eb2458a056c52f09e202b44bc895908b6144429b87e71b66364c8c2897d2006260c57f8166815b13c4102839714e603ac2888afb069a493c1a680ac81d70e5c539852b01d622fc22d8a2b12d617b4927861f06962522075c45509e21e6c6d9920f1b06028c072845908b6261c57886050876385408e8871234a48942078062815b1e643cd8d891b6636040ac920f1b06016404880eb01ce116422d80ad10be1c5439e4afb88b62422539c45b12b50e5e2978ed509e20cac5828afb0a2214dc17083970fce1fc442889151b661cbc1a4918514e62a1c4864afb960a2c1c57f85390fce1fc46d9872f230a2bb457d811113452c1e27885110a6e1f9c3f887510e5e11c445f8a1f158b230c7978ac512ed2c1648185390fca1fc43ab872f11ea255c57d8b0392ce3e9c580c24312852bee0978afa953f14a454f4aff8292180c283834314261b9437f811d15fb090c4ce473b8c921cea57dc6a31599287e08e852b1d1a287c25b453b877614ea568cc85093a353c25d8ad11bde000c66d874d0eea155257cc8f512e92bde4ac897d1b92260a574cae913452bce1d68404957701046e347519b66364c55d8751134246144b24af1931246144ad4aefa30a2562576c97d11ea25ba574c9671b9226ba570c14b22a10b5616a87ca95bf3af40a3497f92fe02bc0124add92fa25340bb89a095b738d44a34ad7870a075c0c48fb495ab336c1518cf695a7185c0eb81890c5e2eaa568cc850976353c1578def19b529ce4b48957120a0d3492747519c9a1d42472cdb11225205616d8a7285b30b64472891a85b30b7c16c89568d7f15341de466d8d7e19b440a4acfa1ca422a3adc5150eb52b3625d908b1ef22af2535c5db237d04c609881290049295e28881e494ab208416845ff94d6295c3328a548be70dac2f985ff0ef61e84314908a9597185c2ef4ac58222255a561c9a11332263c1cd845d1a2d2b061f88146957f11644c94abb92fa260c78a89589573133479e4ab3930a26bc56489a2955b24344838ac912252a4e289897d12f6007c4a34281862e0a02168c25b05a125fe4bf8024945725e44ad811113211c9e393884c9353096c3528620890b199424249a7877a3dbc2c1858920dd21661b38858934b39ac7a08490933b1b1c2958471234a21c433784e70b6e1aa40fa8f2f0826465a4cac1d309cd262e81a820a92ff089471e497184c20b1a32dc4770cb50e560918394921f04844874961882a157c2ab86a8929f13ac27689ea92770b747d9490f822e009200fc459003e3e9a472c2d51239222e1ce86f686ff432c472837f246e222a2b2c32b0ac9235e06b88d1821e001e74880068c47188c47a48818762125a42dc7072019203e7f884e68e4f073c5df472388c242d21c4c38915251a161c48684833b0e240ce40078712001a38ec3890e451c561c487148e2f0e2438b471987121c62387c3ad092d152e2a28d2881bb0ba42a54097812e0c8a008c0dd121e058c00846ad867e060c12d88d68023004428889a4802300444d280dd1559167e309915c86eb) (ReplayFast.packedGroup 6 0x25022eec5dd0645231e28388ce918b14441d0487b86a62aa239ac6c30e690e8627683a08f7b1c1c3de40638dfe018a165c3f110f500b601682ca88470d3421148bf800600421aac57906a915be2b788c691630d3486e48a78692229a456c34b069e0d344eb489f86960d3c4aa4891818a4062444c6ff0bde0d043928273099a1b7c2fd82e70ef642fa428c4f10656214242fc45908b62982392c34104e61b82335c34b0cd50fb61ab83ec8cef095c0ce466b8bce19aa237c34b229d036e1a086770dbd02a66cd80a901b603c432f872508dd21361d6804e909711644bd483f882648b240bc331146d1c9e51e81508bdb14a42f686a30e4d204e4aa80c512291f063e08954900339646b247e398da071462e47c19c6a24523dec6170eb11e5630b81d68f1f14141d78492843b071410e4769827204fc800897e8bab175425d45cb8b96075a3acc35f0f411d4e1c080228ea3377436f8507204909c61388c5e8e4f08f416640719e8e01c409188ac8d5f473405b464d8d921932336c47111b919461e285ab0975193e2658ea08c2b14a42f642b788ee0ada305c5511b9517ce35282cc8bab11dc35445a58b6e466a2ccc1f90141159e03280691f6d152634e81d6824f11dc09341b9837212da03bc3c700ed14ee40484ba8a1737bc7c482cc825304a43b441278d3a1752065c1a10929006e00d800d237a049a001c24d0005008e01180cb038a072c65143f3909a1c9c5e381c719a90ab665982ad039606f466e42ad99f20704665424199ee06f466d40cb819633120f3cf59096904364fe89ff1e2a27da056c96912fa09e44ac40638bde1dec0eb861b0fc5000e29780ad0482018c70b800312f613c40868511074226143f287571f4e090c4a3410d8a5609040f3900d021909060f3800309e225f4120860b0c0a260c7cc86651046209c3e8837b0f2e2b1c05182ac848314bc0b3800312f625f405684590b16260c120898504862a4a1f6c0c50eb5079e12181e6879314ac08e885883cf02b40f392110a5e1c4c05681e70a5e159c0b341e780060f242788947130a0d640f343c980061bfc4be898305030ce452b42198a0e22220fdc3ff0082101a0fbc459130d05f6266903c82bb03f48b140f786920d2c4a2402f9c6a2532001c243005e18140be852f015a018c0b3811d0a56417400182190c1607dc231824b02ba12dc26684dd09be11dc21b81fb074e03da0aecf37067e16dc7a383c70502057486287cd044a484a0fbc68909e20cfc000877903ee268c4d78de122a63f7c0c482ed20fa03942ad421980061a240be852f015a00bc82e81670d5e1c4c6dd86710cee03dc52384f10ef225dc19585110c9d03de1b189a8800700bc302817d0a5e02b4031841702ce04740aa84f1040a12747468ab9203612ec23b80f71bde08646b78ce71af2324c02e85a5055e000c3a4874d0f1e1dd42a481a5065a0d2c1cdc5111c59086610c871281ef047455c901b0c0a118c87f843d01ee0a0210ccdbb0cee181410c83c90502431406783bb015e3752140cf37067e38ec4bf83111b51086630281d71bea082c00486310a7507ee34484f122a607de3bc8d77134619944d7417d8a5e02b4017816711861f1c40681fb0be608640be81f70ef507ee0fd85f083ef118c19f8189074e17247379097081105f610c869f0d3217cc08e833f04d208140fb80bd19ce324c30b805d0ef615ac0c48e6f197a425c5698bdf02fa00b47ad41f7943e137426682190d3e0a742f9833f0a5e07dc0c48e6f212e092c3248280850b24942c58928850310dc2c18bab12423bbc84642198be604745668ab9203643fc231843d01ef02bc067402f8a5e059c08e80ad1e6e14ac017847101fa3a7c25b85b704320d9c42c8e3b0016002414e86e901ee051c24b913904fe2a2210cc52f02ce0474295802f08e212dc74f80ad01fa0cfc08692110e2613147a3828104320bb444f4281823a14ac74f8471096e16dc50f8f891e5e38ec0a3919b061e476c14d410d8a5e059c2b380ac805f090c297816709e2043422a828104960e6c01786891f5a0a1439d8166805f0f5408e8e8d097611dc1fa83ed07e60f147a383851af22f7c6498d291ad2339c6b780530aea00bc2cc81c710010e6e324810c850b2554495832b06961444172885085032244086c52f02ce047427880ad021a0a04125828507361a242858d090ef20b94495450b8d120cfc1698141028a0bb43108a4723361aa4510825f05363dbc20485bf1aa2214c196881687372ae425d8a131e8e0e6c1668d5110a6194492d897687370b4c1768a471aa2214c1968d7910a2204c2898976850b14bc82e8167015a0cfc36488c3048202f457590c5134e142c30b8a6b0ef63a542e483fe850304342978167023a13c405687511aa248241a7902915ea0a043448f22850325ac22e896c821b14bc0b3811d0a56417405686af021a092c14087130c0618541cd82850cd91bce22c899a850b092c08e86710cee0a140448085077a3c6c80f889f0d510a16338833f028e188414286a904e60d8c874466d823a3cdc295833f21b6488426684cf096e0f1c7a383c5044a009444f86a92142057490e821701410e6e0a0814505da18848cd839a8c4316dc2d584068737180c19f9221099a12dc1e286a904be0a6c7b7839a8c2b180c55c901b097648841e2827303f6)) (q (ReplayFast.packedGroup 6 0x1a1c4a340e9866a4164052814f006203a2406cf37139a27541a082190e4a27444eb88ad09d6144c814927515ea3f144e587e70d12183c12d82ed024636cc16688511b060b9407289b310aa452c47981a9035619c401282e7107e075a3ddc06d1c2d1de628a84988cef0bb409186a5059a16ec25d418986824402036c06d031205844a34533868223aa1a8c5591f8d01b6036818902c22562181c6490c8a0ab2158c3c11a6508ae1c68f0d211501b60b08189056208ac0088303067e01b4406824b12d2247c349819905ba14cc05f8aaf03320d443f2877f0f12435c49d4533957a04ec666430382c20c0a036c14904b60bb408d839117522b9c55e809b00da06a4067430383120ac411580110a1e211c27886630606096c176811b07222b9c55e806d035243140678e85013a026c33b85330fce364c49989831c4e418c4bd85e10a0a17c421f83af073919de22a87bb1095198e37f87de86070624158822b0022211c567862b0e76088c1c691750ef221c48628e850606212c865845b12f10c0e51e84f10a1e14cc3f287e70f2e1dfc6d98d9302a2053c018893312d2260c0f880a506a21b0c92e9063060608a432f86630bc619da438c73b18ae311c6248633088631423bcc52f017e43cc203877912f1211e58b88468457058446180bf0cf2047479b80030a5a1b240a48725218a211c74f8b150d1221c453783bf1d2a3824274884b0a221cc429b840d0fca285c115896c908f28f44be851103ca260a158c18902c20ac2401c69312ed0ac64c2835909e20ac458c801085630d643098fa710661e5c44f89790a26200c345884b02ba25f2115c7890efe0b7411582b1108d23be56a8c84913f144422d853089c7138c85646e39b2636cc19c8ac7225e1b5c05180e50bc21b8a3fbc46308811fae16d8a5087d70d041f547bb96222bac845861b0c52213c3398f188ef3116c846467986d63cbc30a88ef0d4604bc16882eb104107e619584f10aca1fdc20f8e2e83132acc4a18ab30292062433c836b09e21de445f924b0fe21cbc47a90f5128a07e448c47798cf224b41a088eb01b6252c07b9105128919e64aa84f10cf22c74008467989e22554289889f023a1de442890290d120b4c7bf894487d719e48a341899566254c92d895507d6000c0088aaf0fce1fc40c4872f11ea25121f5cab312a6496c4aa832d09de24b42888e2703ca252c4a680fd1642004492587e70fd61fc46d98d930f761cbc9078a55149a028c2f0865d219645c417c894907321ae422d83ea9643230c23880eb143d2c7e3468fac963b1a343bc43eb87820faa58bc3410bde1bfc58b80bc96370d2c24c4b198d1a2bd258bc61b04e618ac36f4b1588e2047443884c51d192ace278839b86960cac1cd467b956619ec07e84711016266a588c6a10d360aa44274b0989fa1b0c4fd81e32342123244ac5051129213e21d8e15075e213a0e3cb091762330c0e38ca0961b0c1c7824133801a00240994b0b868a0c8a315c62b0c7e02f2584cb09038207345de4b0999d606fc5f14b07960e072c0de8ce8960f32fc0e28c9e83932c1c58481c903962f82584cbc5039a342a583cca9197e073c5d74b05a48a2f4a581c04b07712c065ee8d61038e338a536d0af247d28266f481ee917b05048dd88bc91a31aac8cd85b710e1231e23684a491570c1c455426184c203d47e147438dfe17bc57580bd0b622ac20fac6ff0bde1d0c0fa4889887610f41d88411004903a607488d082df0b840b7420d83e211bc82f820c8f4317bc37b900d09960772337c02506e6231a031c5ef0dfe277403187a10ef619bc8f741f58bde1bfc55881f50bf6282417347258dfe29b444440db8bde1bfc3928e8b0d42036a43bc32b069a21da513c32b15e1159627d85648fa73a4c3e98a2681e703cc07c802493bb11c44ee4aff85b621ea504c39d1e312106236884082df0b94504416d82da05bc3a54afd8682269a199c66706661842242c46d09091e4623687911f3922964528fbc8f5b0d3c3d68fbc95e30b943f94aed89e62b12396c3410e592a2e27f849491472a2c3cc834b11451ec619c87b095af1d9439a46eb81b2096439080f081871bac0614ad38ce20b9a568c2e51b612b361738ddc958b1b142368f951f792b0e5dd8f329553001c085468f89f6483a061d17720d22da406b80c30d1e2342311c68f0c452a961dc800b0012074a342c0d70d092a4e33382e1227d2a26081838a94b70d244284a5589de470a392c6ff0bde1c943a1c54d0e85036e34d839d05ce036a3a1c61b0e85062612d8125067e062251dcf331475291e175912c8e13144438483a083f30d0c12d90e903f128de19f907c94673ccc49c4a2b8dfe28842f78aeb017a16c413943ed88b20fb20fcc25b06ca0bac51541899b2636cc858412583061b2419f907d03f20d9412d814921d206240c3839d024a422c52a8abc94573d5c13986a10356384a3cad08b1cca186c3ca49ff862e0c2414b49fd9e6624ca4fbcf3314651e8e34b86eb13950bf6346910c85570d3c4fd832d0f460aac17e9062919736dc40e8d8922ee232c83449dd8a0e40e433a49a986520c9c49749a786c239524cec0ab11fd06c619c84ed0361216e294885a93170cdc0f248f98e0e38da33dc9af1b9a25022eec5dd082903fe33d80ff22bd23762348c24837306e425a48cf8156) (ReplayFast.packedGroup 6 0x38ec79b83c901f21b7c13f8289157212ec25c901b053a137c23b83a909a2161c21b41c382be058429787130292070c11780110a220cdc0e7814504fe0a341448d5108c600041198647002d073e0b0815f038608bc0088511066e14bc38983eb1aa234243238d69039e07140e58bdf19ce075414843eb88c6354219bc4f107d614da117d0f9066e0f220e1c15f02c214bc38983670292454c8eb857300221f440e1814504fe0a341448b87064608bc01041c39aa2118c1e58d091af235142518c93023204e40db81c28ae7057c8eb915302c214bc389836702aa1274295811d1c763cdc06380c9214e0f2407986df028a0a3425d829d07aa118c2b946df8b2a0a7423f45958112051a0afc6c70682057c12d811b05da047c83e8e7f03fa06bc07985948bab28cc4c9415f848a058436f801102be17541aec6f31096143c278902706b9193e008850f09e20fb429a45d582be1b7c0b0801107da14e2241c7df0c7e45d21f6c7e71b661f943ab850f10ee0d741f6899a87d71f943ab85d482bf058436f80110682451c28483eb0c0219740af8455050613ac557846d04821f9c1cc8db3087610dc051923708161044059803d07321154008850f0906408c1f2879e850713c44b79029134509062758aaf08da1f3a0afc6df0c020d048a381890d5600441b387d1048204ec0a2828d0c922f4c6a78c851966206c0e684a302be351c6998f4d0c9d09063e28139027e45b414186491a9e321465984a3048237a469947c58c9233dc5e9864524091b7e0b087c50dbe0b4c42f86f30406212a42fc2d302c214e43f387f11b661cbc17c88768dbf1f1436f83671c76032406380f31e6e0f2408e8161028e1ba401f88870de6217c24cc513069e1262443ccb30fa208d4120487793fa25ea430c9f511ea27ca36fcf3706ce38ec06480c701e604741a0852f08d21ba40a3881b0c92190436f481b86821b1c1b3814910351f161b38e3b06821b1c0a491470f8a206e13f823106451f463e885388f8b18041b38e3b0192031c0798f37079204743e28147007a45ba3e8c7e50eae24ac7c8891c8f8b19240c4479fa41e25e238bc68d12ed0b460d782d08e07297c4c58a388da3126c89086958b7212ea348c3df1a751a2e2668fce8387339c0e18bde8cd732142518d328c271f9c3f88d930e5e1b4457c898287e70fcc79a81708bcb0cd4278814e8bc745ec07f88608bab247434b892a8b2b0d9c0a48eab04e60a5a2c5c52f0b15163e5639059127d162e7778920847b08f46f890a68ae732cc6358c87117600cc5ec448395223c7a23fc5d5096d01ce039822a866f11c48b940eb8e061f7a00fc011003e01b43dd80eb066d0a9e7138f330b2a268205bc41701720d5c28a84ed07da0a9c667910d2052040c34480b712610a9e28a80ab1e6630543a78db3054e1f9c443868b12dd0fb627685d112810cde19b800311fe389c4894337882e1c94001833707371f9c6d991f6866f13b491e8534803f1eec460801e856b071440d42198d0a055a00fc01f00da242c10c84f10006144447f8535066e1f9c0f28d93121a490423880fd0bc9086692c8912803f007c00840eb89da0fb200fc01f01d621dc3dd41f99bce06e20aec99903ca264a075c0eb02ba0864534801f12f60fb43dd41b18006260c7138932833b0ce428a9019199e14d43e2868482bb03ac3dd801f14ce2242054c933131625f200fc06d0f7603ac00f815d015222fc335832d24b627243e38695137902a6075806d0f76007c0d8847f02ba02a48f0834b1136496c4f787c713b60b6c246819d117e27020cec32d217a1e6c6d9912f00620d2c16d913f0cbe078c2b987990f121dfc0f88b090bc6029412b80f1033a1cfc11483890e2e1a4415a41b182ba0d2c0d8834b0a2207e20d8c9eb24b636c44f782db0905057605489ed23c20d2c47840a98432253c1cd401f80da03ac4f087bb003e27940ae847f13ca0ce436184ed0a22103446281b10f261f9c6d98d9302a202a40a7415d93c2278c7cc88230fa2199419c84ed0b1607942c78fa2803f2784392821913ce405400f89e281d703ac46087ba81d71eec03680110f3e11c4075861301fa0574405865d09e20d2c1958511144a38bc22d89e88f3f184c0758003239e1e6c6c98aac81d7184c4f284ef0f3e11c407585050f62277c3f3889e8f3f0ce452b89e28c27184c392834b122a144c24c46138c0245d439289e313ce13ac3cf87250c26279a478c4590a2248a23bcc3570ef12306278889186ae2242423ca3b14c1203647a89308f7703a44a1470981f2051a074c7bb049a01b407487bb125a2404179833b066e145427786c30a6a1f9c6d98d93165e054436b825304b608244a283530f051a5638490bc8d0f36cc34a468580b21a140a740e980da1a1c480895311e2496440684f10a2a14d43f38db30fca1d5c074824d12aa494448c480d89e2145429a87e51b12036c39291f081d313c428a85350fce36cc3f28d89093a000c4aa835b20522bd483491770d12016408180b7148a23040748a308d0f01b440688470d0e254a438c4f116311a1e3438870923327dc5274871949221c43f28aae90e336243ab906724a2290c06d8a4a908f27344ea89d30a1e211c438853516321fc44eb872f01b623d44e5487189da13ac4e783eb13a1211e1a488ad01b6272a406c06d101a))))) (q (q (q (ReplayFast.packedGroup 6 0x2abc66787e70fe2040c6d9872f244611bc072803f06761aba120caaf0fce24e4805893e84730d5c2788aaf199e1f9c0828d9312ea3e644b740b789e209a4010801f00da03a411c80db016e0bf448a40b78472036c27882690042007c0748357016e1de458c8984816f09a401080e9003e13c411c80db06ae0bb43869259016e2c644cd4239868209a4010801f00da08cc55787e50fce1d5c6d987a3122a23ac8fb423384d2008446080e8846313c492587e723d625b2117c357199e04144984223a432492a0fbc9c523a226f42878a5a839f0a2c4df89bd01d640a44e441c38f321e6c6d98d890d8605640b68684836f26bc4cd86f30fc106be564896e8043091c01041ad8d0a45da0cec5150a6a1f9c361833903ca1ebc0ce419193860a044e3418b9b263f8c37141859252245c713892282bf0d4c08281ad0986333a0aec49b036e16bc203411f89361a540db410b8bca2182054d2030b9d0086297802102cd00fe05489828043008408581610a5e43cc8a28161004200b40859097028a031c079811f023a19e412085950d3e021c01e8041007e3e2450f912104660af44048de10b0e43ec877815d0606212c1728bc082bb14bc2348032823f00840859097018e03cc0168145023e441c043909d038637840ef8298823f0584010810b212e031c079802d0d1205140ae909d047a3df414c865d0ca637842b490f9017a1364315873b007a010477e80330606047c425415d8216051412d811b046a39fa08fc85305ca3fba085c021228a008408590a302160bd4010802d023e0d9c06380c91d6603cc0ae90f909b2057c0c2822f08e202e44268a1e830b14b484e838d030a0a847808e010e1d06165d58af30a5e162c490922b211a0ec4234415f851a2a720aec02104460084364810b02be09040b0802d0d321a7c0c280c905ea3acc0ae8df51756162c490873b211905760968bab050a212c195851102b906161b38149050e09f40c584d082bf00841118021005a042c1c682f51d66057c39d8407030a42345d5858a830b2eac490415f82c20084016810b071a0bd416986891d0e48ac2028979131e20444c4410b848a00840af8abd026a05840858011005a047c8b2909d0a5a0d9c1628191062e0c242ad89ff22b647347bb8e870cba194c2f18569054216dc05e922b080a19242788efd035e073c6d9879b0309073e2788847131e297452641af941a288c40a8a148323187c11f415f818e032407991e8823f096c08d82ed023e2af48f480c701e5057648b82a702b900b629686fc80430084016825b23120bb409f811b1cfe06bc1c8815f053200fc7be82411d95057e12d82ed023639fc0d783910ca63b8c434402d8042096c176811b1cfe06bc8c4839102be058429787130216051c6f486a71d9e03f407c8551032234245ef8c931aee32f401683d5077649ba010c2450041042e08e8709048100ce2a989228043057c0b0852f0e26042c141813b028a050413f8021039e43e424b803310b213542658494806714bc00483ad08d20f346a8912703ed008605c83671c760904118804f004211c41d68a1e8043090405c852f02be058438983671c7608c4027802108d2387480b82390c950086297815f02c21c4c1b38e3b046212740aa83d517be324c63b8cbd004200ca118c367029208c447b427f850605040a2813b021605841b3814904fe0a341448eab05220904327429182c2057c05c852f0016013c20a858d0c9e0524295914d11a23a7a141c15f02c20a0c1488241039e03f4864429181f20a6401f8a9d028e04740e7428382160a44120815f02c214bc389828302160a4412081610022144419b429182be0584297871302160d9c07c8291002214441418161066f13c422a83ed0a6d0a46295811d1c76165450f847123ae1b7a141c01106ba35420c2c97912d6229c4c7410b8216057c0b0818521c2090435582f50a5e1c4c6bb8d790d6a3422120cf370791070e87c8571004a020c81d418582be042c0c285110d560584008865d0a5e1c4c27885350fce364c6bc868d1b3626ba0c2c2f506ce14ac08e8e3b1e6e2c541e4915323ae03e404381850b2a0a7425f84cd09ba11dc33e85870b1a459c21f8eb503dd042e0e1815f02c2042c12081cf8d5600442978713050635dc6bc86650d1a26ba085c1cf0386057c0b0852f0e26105c1b38155093a047471d8f37079203e411981450522042c2c54291823a0d9c71d8f370792057c07c849d02c214bc389841702aa0f541d4810b0a5e1c4c6bb8c7719262f7c69480530af212042f441cf8386073c120d0f901fa1f74405849709aa3a1c42c813b2231073e0af81610a5e1c4c0e780110d5614446bc868d0d261c0c4d741cf82be070c0b0852f0e26105c1b38155093a047471d8f37079203e41198145039e042e63b8c9317be35dc06b805302161d246ed83551a523a1c010c2350041073e0e78538846703e40a3859517860a620e7c7e71b261f943ab867b1f3624720e1c15f02c214bc3898149038611540e790f901fa08bc12080010b160a440a2827f051a0a2411980208523162c29787130d5600446848d7905ba1c5a120c3a522c240dc26a9237204604e40448858839f070c22a865d02be0584278915323ae073c0088511050614d412087e70c260e646d985e10876028c2c741cf88aa0d9c0a4852b023a) (q (ReplayFast.packedGroup 6 0x47a407d9023080e0eb42e68571004a098417b40fb8c9243ba019c09d21de14b437e8073019203a40638373012e038400f8345017214bc23480fb028a042484e824514223ca404682bf008218ac181803282133a0c8f9849681f7025c04e852d0dfa01cc06480e9018e0dcc070801f068a02e41b586c9029247a40ad80f504c21a8434d82b909b213441d984972382013a07ac01f01ab091417b4073812e0384278801f068a02741b5852d0d9203a44618abd0022046c09a80730dfa1a24160909d1d0607f424b85711cba0eb407a884b01aa29ca07ac52f08d2143c278801f0a6e32cc3f38db31b260ac44c78a2d12b503868a2809c81ab1d9c429409782c203a404e809701ea230a04bc09d06d61b240748149003e03ec1a2810908aa06c406a8097157a46f486280e0812f007c074809d06d614b4364811b22ca18ac04b40e184063a1458840d5803e03a404e80fb021206c422a83450a0a0dac29686c921de038455e80c701920dcc0cd8e8101aa0e8c0d041b1959e027204bc5050292046c08c811301ce22248c780968213007c07d834509e20274008836b0d9203a40a48109036208b455e91bd218a3a14101873b162108b6344850f013a14b436480e90292040c08c811301ce11ac29b87e50faa129a101d16504ce2ed20d8c09d0212007c07d834509e2004428780e90a0a0dac29686c921de038455e80c701920dcc29b87e71b661c9c051819b03423a0406a90fa8337141424a849708ea0ec442c40e18292046c08c80e1213a0c8c74181fd06e622042b8410989e20274008850f01d2141429686c902922bac845861b0c2e18a4318837f07962d942988d331a9e1f9c24f87850816139c89e8473075e075a07dc09d01d218043a140e78a0a139c2088894813b058407d80e901ce004404e801f102e14ac08e8e9f0d1204240cd885310960d3c90f882f0eae116449b895d22fe46b4584419b81f603a40738011013a14ac08e8e9f0d1204242788fad036225ea04ec0e901ce004407d801f013903ee07480e7002214ac08e8e9f0d12042427880f522820d1c57a40f581ea11c4295811d096e141450f806f019e0e9423190b281eb11c4295811d096e0d9c71d8a1f00de031c0cd409d8a56047474f8471096e052436385071d2a03d47978261143e01bc04e866e81eb14ac08e8e9f08e212dc28388d1092a124407d80f51cba016c42c8f4903f205040f782508213250408486f30a2208ca084c0e901ce0044238852b023a12dc74f85b702c2261400f896705c20424797869d143e0aa41bf41098a2205844c28a5b12ed039e07381090406116449b420382c208b408480e708b2007c4ae897b06ea252c122892305be080a116c10901ce1bca084c1610212007c4a0822d09e22c7c51a410982c2042200cc50f00322662084c50f021108ce27888a11335042627880e70a6e1f9c6d988771e66207c4cd40e781ce04244a0422da4a624ca084c10902c224ca084c01f24a624ba073c1610466039c0848899021203a492989830c02116c1bf8978821303a400f8a7306fe180411640e784660584278850f01d2055400f85370fca1f9c3ab87d51b661a5c11c85e520b200c407380a5103e215c3468019130618041bf8979078212a425284c70e6201640038108847313c440f89588467058427880e9003e259c119845508b62644220837f0c0226ba119c9850a1e14dc3f8872f08de16f44aa8245125508b622a8965088229ca0fbc8cf1335066e1b991608317007c497895d11522592074c0e9046608e4074818b03ee230c05f849d00da0554278893910de2534170834b08de07c424688c90f32029c05280e70efe08b4114860f21161854344896f0fb6066c554423981d208cc074818b03ee007c278895f228a2a7c4d08e4d14ea25ba0fbc0e90022007c4af86e5155d03a607485f703ed03a607485f700d907961a5924e81d303a40c588c3023a07948c28db30f36283a0f2c4eb003e24bc28885350fe21cbc889895705f20b4c2f640e9803e004455787e71b6603a40b08aee81d3004455787e71b6603a48c2806c81d3004455787f10e5e1f9c6d9846d0a1e13ac0c5852d0d92052400f89a9230a054449780ab12ba444c4ab811b03ca2594284914f21ea0bfc48d878517aa03a4205880e831705840c5801f1346257c4be8511069e0b84428423382c225f20c5c18b039e144c2cf81f782c2007c4ac41cf82c226120c5c499003e062c6d987e71071062e8c2896681d30bc480840b787a2177a01fc45d1215008602390ea803f02dc134802100da08cc278801f01d2492c3f8872f08de241c134802100da073c11984f1003e492c3f38db305e600fc1278913031647da05bc269004201b40e7823309e2007c28780e9138e492c3f38d931b36197405b823304d20084036801f249603a43f28789007e03f419d82f3119a0a5c4de82530d2624ec12789b0839f13c40e7803f04d20a2c1198021003e143c03680e90a6a1f943f887570e5e1e8c11c846f0cc6279a0e7c269007e0a2c1198021003e127403681f7039d08e6134802100da08cc01f828b003e143c29a87e50eae1e8c07589148323139427140b7963626fa01fc2690042007c287806d016e00fc0c88335121a0794489419184d200840368190807f02dc27882690042007c28780e906ae08e412d82ed0482) (ReplayFast.packedGroup 6 0x245200fc00f117e007c07a87bb1132254a07ac01f0806000c4d7800f117e0d5c44c818a803f007c07a819d034226d400741a1800606843dd40f5801e007c45f89b52422100c1ab8003130a03d44b341a192aa494c4a3403f90e222fa00fc8c10f7606844a64003800600fc00f81b1048601b20c2d1dd120d00fe001803f00da01ce121800e807f003c121800f00e6000c3dd803f12ca05dc481403f917e143c001803f0f762c6c039c003030a2562001c00300e6141c1c7800e80e7067455786e5000601cc0c2800f068623ac425407384d2061429c87e71b6601ca0d8c1851c2d01ce577897c800701cc007800311320042039c00f036213c40018073002106c60c28982833b22fc007418b89de06720c2c24d001d05ee0bd8bfa82bf03144a94115886a38f207dc5e10419039e1a580e681eb0cc427880e6807f0d0c30186ff0ea200fa04bc097112903562828888819f145c25440c789ea121205ec51f08a5007626b801c813b13fc3b5409b847a3fea01fc6ff0f4100be3dd8a40803b133c1cb401987a61312007c01f003a0064007802f127e23fc28a892f1b6e209c3cb83a0805f007401f8936801f00bc28380d5013a003c00880d5005e027404d801d09e207d4123815f045e28c204ec09b01aa00744a08403048e24b204dc03f003200744e0839b118900fe0178505003a026c01f801108e213c428885350fce1ec449f409b955e1f9c6c984f1003a00fc49f87a503c900fe92c80d48067460c465401d81aa00bc00e803f013a00cc00f80c7002211c404d835f0e0e216c47c8529105a07e43de824f0b9207fc3a98184813713c428a81b7017a389c04d8f32817b257443380bd1331031e0c5889901ea266204ec02f003a00fc06a85070e1a3ffc2f0809d0022003c06384250806091c4a540c7884a266a04ec4f12496057c07a87e504621d5c0fa9251133500fe00e833509e2007c017803301aa49641bf85fd007e039407d409b8a2a031c4d7403f9f724584239867e8067007401780d5003e00cc278851512b600fc4c78e271b6e199c44c8987103a209c3be80110f2e0394238853710161e3c33f809d0abe26443838758807f1c3492c85071ffe261c2f084248067007401780d5003e00fc04d87071c4e145419a84f101f614d407287e71b66364c82c8db724821b5c051895d033a19742f0803306a645c43dd8957075e3c94445409b8a2a13c41b484f112ce0d6c0ce403f807e007428a833509e2035400f809b12ca24a42e082e301f614d407287e90e521af434480cf135e1c1c37b803312a5033e28a85350fca36241ad9029163245dc4ba801102060bbc25d850b028d026e00e851509e203540178019003e0cf438692590a0e1b8432e80f5022a14d449180cf0fd100fe12780d4803b035412780190362026c00c80d5005e00fc00e82031226007c0ff87070fee02e464c8c00803b0354127803f03620cbc017801909e2088c33387a5103a208c3ab878711fa2454171817b04f609dc072830105f600747de890b22c60042111c2030032244a04dc17b11f900fe06a80190362242401f925904da244a01fc01901aa026c48487070a5e02e464c803f11b9026e00f80191206080c278809b1225080e06a80190e1a496405c8c991861026e3d2809b104d06c600c81b081370064278879701362bec29b40cf8e52033a04dc513122900be0178939013600bc0d081e5803e24ba0d0c3310341026e017809a819f0b8c8e9409b803223fa017c01f00320354067890d12be13c40f2925913421e9444c881d0022362404d8ae910b600ba0f2c4f10a2a17546d987e7157e14da04dc515103a209c6c487570f2e026a067c0cf003e00641018dc9120614540f242038bee25920f2c98b12c9033e06781e5065e0682067c01901aa496427580ce83cb035492c8019003e04520d8c01f1205068627580ef01f504760bd82e31959045648180f512b9042e66b8d1f1d92320207dc5151ba614d207ac51509da1742074c5870cfd039e2878a8c81c31e3c741880a81bf045413040d58032385a067c51110da40848fb40c9815624c2063c74f1b66027491c40bd906e232a04ecd890eae21aa04dc86b0a6d025e0a680e680e70b84111403386ae031422d875a803704040a580de80330584019809d06d614b436480e90292007c00c88c3023a2a1c23884b700364314551806f14de099c067864d0136141c5854019806601b404b801100e6035404b801100e600cc036850f09e214dc3f8872f0fce36cc00c887703ca413c3934073812e027429686c901d2052428385ef0dfe1d0c05e8aeb14521b6c2fd861b0cae29ac9128135157900ce04b809d0a5a03a400f80e1102e13c403980c701920dcc019884b01f604745438471096e287c07a91e901160fc424b865d10a60b648ec86d481f7025c01980e10022214c44c818a81ab22644294033813a14b437e868900e6032407480c706e60384278801f102e00cc08e8a8708e212dc50f80d5028a022c1e783f107ea047c79482ad092e32cc494865d0daa03ec41388290b6a0dec397826f02150356019807301d2027454380c9018e0dcc00f80d523d103ee27883790d761fa2019c09d0a5a1bf403980c901d2031c1b980e1003e00cc07d814501121ba42b8908104c209948b2909d0cfe1cdc4698e7481f7032411580c706e6))) (q (q (ReplayFast.packedGroup 6 0x3bc51581f504f6461414040ef800601b41328a93227e44bc13d865d01ca0492067c0cf014a0584036832b000603fc13080ef0a3a0e44344900881ff033c14080a50236026c0b0800300da467405f80ff02260a1a07fc0a5233a1b2404d81490bda00b407f801110822bf413d4113869607c458787990f361dfc6d98229230a065c12e827a819f02940b0806d019e09ec08381f506cd041e19b80a4819f029408d836301360584036832b00060a2c1c8912d0d12065c06782ff04c1033e13280a502c201b48ce802d017e401414340a581360584036832b00060a341448349033623d43cc879b1b660d543618a931b6244fc0f18ac7225e09ec140865d0bc2028c07289ff019e09b419a83870be245c412083af0149033e0b0806d05120d541a480031b620a04549827b033614b419581130486092c05f815b050e099c18e88a2814b00c43ea8209014a1d2c12982570f2a03c4344877b0e7e004438a8107019d044e19f816100da0a2447a87990f12066c1b586c90692026c001814911862af40088103023204d408986930566094c1918293030e089218ec6890d263a7c008419b82c20d6204dc16100da0cac001836906a60da40b0806d0512000c1c6813b02821e6c6d9852d06920d546d8913f158e0a0432e809b0336090c1bc409b82c20da41ba806d0512099c17b800306920d5489f813b157a026c05f8287063a066434486b313e233821c6c06d15560a221bac2f506e90de619a826c86eb0584036836905120d2413d8a9306a90da6176827b06ea0cdc71b801106d221040fa8280866f046c19b437585da046c1ba833784c2147413d816100da0cac00180ef24a60cdc804437585da09ec37f836982c201b41b3c8db04c908160fa924d05022104008411d840a09ec13382e31a220472131c70b10e908ae091869d04c63a7c115435d88c6022c415435584ca08ee11d824d04da091c0b0827f050e49645618284847701b4001823b0dfe0cac1a9423b86aa0d6450985070502288432e806d05120d7411d888f04f50d76509850705020a24515827904f50d56036832b00060a241aa82810fbe09ec12a835300c600443498fcb04fe18ac3a1435586aa19741368003051201b41a483591716223c142853304f50d66036832b00060d4a1aac26d00da000c1448349064a2e2c142435380da098414882ff8a3a402204fc09f064508ee3318725050200fc00840ff862e08ea016c16104ca01b43648149000600b434486a10d360bfc14080df09b20d4c13d8da505da03fc136839d07a2389c2f8828486a713f43b342ff8cca3fba17ed08d05fa0bfc5e843438aa216a219ec3511d9d0cde008868923490cd605582848667092c72e433190860cbe53f804b1b29010e02181871f690c9e2e385ca81df01b4140832701de09ea193c00304c2224c140431d85ea0a1c14482670656228a18dd1af15bd0c2630385f48607010475243018e360edc020814685ff0f745ed426b996648bc1358bb685fb0fa434842fb936e27e42018a1c838333440e0822e85730c14885429b9ede0a6c2c482b885e733cc67d841d18250b7e1768ad885b30c7453e42d19fb20edc6cc8a94858b0b9480442c182060b9445842bd88da1f62092c6c9024a479451b402f865a22e4458802f0f3509de281878c8433146c10c4273895e2584273425982c623fa0d5c247050d062e50d8a031b922862053c31b00560a4a017c4c11f7d000e017829f000601b40c5826901b60cac13282e50d8613f41338245050e0d2c125826d03e227ec237807d21721d2c3cd865f1b662b1c89780a70dd5060e3908258805f00bc036400380da000c017c2db0511000e03681830356000c122802f069646d20d5c2e104ed00be170802e830701b4172826704c2096c169905d02ce0d8c573910703560a1c1ba826d067e060c7ab90e91e3a197413980e50efa09920d6c82f1066361c6d98d930ec63e640d642b980960ef2158c4fd06650ab6343912e854f0fec02083ba854316ec771429786c21a94168416f88e2140c363852311be19d44ee84e70bae22343bd85d303b616cc7744003800605ba148c00311050a36001887c8513000c4b9428780062542142c003132d0a0e001845e8503000c4cf427f8006244213ec00314c509ee001896284ef000c52c426d800624f2133c003124d099600189aa84c3000c4d642418006263211ec35b0a421d04417875d16d2055c3448a8884730b94119cdb10387147c0e1423183960714650422f99d6330c0de8d0c845b1514204422b8d02196a04ac095235d088e1a7883a841b1c1471b4203896e3b7c25c41ff8d961b340eb41e58a320d3c36284fd13f636243ab917720d22da47fb84a10725073e6d881c3869a13f419591fb038622c20dbc2e50f3647ea0d8c8010cba1fb472c8d66834310bc7b8419d960a06746a383e51a3d06761f492148317000c4b182e1130103d607a8a2f0cce281a07ac6650cd2282a073c00312a226b48a48910818f41d40eb40818a361b0c27a879080e7391c063406d8006260201fc003122228fc4b9401f87aa0202007c68d1005000e039819d003e0584001800f003e494c036400f801e251a001c00f00062552007c0e706b200fc00740e7803e01b4278800f117e03d419380e681eb000c0e7801f803e240400780f506b200fa07ac01f0006) (ReplayFast.packedGroup 6 0x1cc7ce417b86962b420a9c1530006149c4838525130a148c008817b047625f47c688b7130508ee0018527120e14944c2852300220b5c0018153116e05ee051817b12fa000c29180110a4a2614293890705ae028c0bd897d0006148c008815308ca149c26b8fc10c0248dc12090cd1cc60f340a4828c82f7054c0018523002214944c28527120e3e343e98983023625620a9c15312f6000c29180110a4a26142068527120e0d6c0bd823b12f905ee0018523002214944c28527120e05ec16bc98324a2371416b417b8006120c7e089330156000c7e0893312b21c2c29180110a4a26143468527120e132c8a48947048a247c7f6817a82a70b640a9897c85b3000c4bd840d0a4e241c292898506b6148c11d801082a7028c4bd80030a46004429289850a4e241c26a80b909f63f044c19251067220bc3088db30cba054c0728a8a85af000c26a8d9b1b6e19744ac80fd15150906001853f0a4e241c292898506b6148c008850d09aa13fc307868d0de2452441789470c321874558824113050b062b08ac8857b05340a586e8856f3e344be42b3827a4272155c4cd15723e2436742a7923e23ec4954297808201fc1db42919a82353412e8d2480ff13fc03f40e381c63bfc17b42058a4608147db428d80d634ca144c94512aa25347cf8952850f0f542e1428387aa0a0a142c3d5073d0a061ea83c2817f0f9c05f427f88ae02fa13ec3e5017d09ee1f180be84ef0f8405f426d87be02fa133c3dd017d09961ed80be84c30f6405f425d87ae02fa12bc3e9017d07a62e080be83c7078c69d40bd83d202f2021c33f0085094e18f82d8849f0d3c15e416f8e0205ba00ec4e50039046e08d8002814f0c34053424d8b060a9a124c2770005091e3968002848313f43d8423b8a322bb2119c1bb07e508a60ff8656844b1c140ed42199de649540ce42098b062c0a102c4ff0a460e2c2388d950b6e124c6fa80090059079e0af891283cb3a7c23881e6830337740c086dc812f11c43048e9f022e025a0f1cc890946359a098c5dd09cd015e0268ee500ad04567368deb0262075c2078ae1004a080408a883e8263049c34e86552036104409841d9920e240c4898423152506ce34590eb087a12e42078548835b11c476684e68357194480e419d833a102405f419b883e33ba0c4c503000505ce26e84790b3200920b0c02b1c0a3d842138e0882b723b41a682db046505261e080be825f173486a4125856e0aa208ec92b124a24a43d6891e82370d0438591008227101c17e80be81cf0bcc605841b1819033e91580bf819e02fc07341058a4611c441a8e4f0cd9039e073827c81ff475c07740cf82ca090205fc241017e299406740bf817e2642067c0cf131e03fc4a4834b04820cac03e8e1113121e6c3a08011020e0412067c0ff12920d2c05f899104821c144c3836f0a063f0449a80cf171617841708ddd0682256a083c3770f321b0c0b684fd11b61e6c6d98d890432363a07fc0bf132229e412040bf822624d41a780bf222e453a05fc0ff0d12041c089834f0d8a090449a89090a3a0df44a484fd13f607941558d890eae00444b5906922ee1bbc29180bf0896040c3078dc30f2637bc8cc4107820e263a08cc2eb0d59044e0898107131e0d3c549411384820414089862312d5044e4ad833f020e263c196834f04b60bb4871410786560904385810701fe140c1a7811306821f7c13b8ddd0ce20b9c28e8987121226242068623080613cc562896b129200440d3829705822482089c2411f82041c829895b069e0b8446a8986820f0904385818908ca098c008925312b504160b1890881ff058c12040ef9aee35a43598d7881d714841ad8d890eae45dc376925102061a241c5801081cf05944bc4021876a0eec0108b1281c3133493040dd8a46225a06dc99d1215033e4bc8935130e05cc4a440bd860a0c1c0ec8139058d0296536909481373d84921406d881a02f201fc3b924ee0eda019c96912fa260c3e58958805b36642c6855d0916103c1dc4003851a000c13f809b0512029413480cf09fa0ce40198261052200b2019c06d01b60a1c01f80331fea183c294800304fe026c06e82490f0209b206ec28706be0a2413381b305ba06641c08cd481b7091c03640cf81360d52052c003006601b401f809b049a09b4144827b04f20a04238827f047609948c1826106be14a437c827b04ca199c27e827905020b5c7e68e2701ca0384142409b807e01b4019800304fe38dc1308403035500fe0368003002200fc130868d03560884073403f802201b4001827f014a09ec01f828920ce1a4c082875f0f16093c13382dd019d00fe0368003035600fc04d40a5802201b4019800304fe09a44748289014a09943338db7103a0bbc6c4824d04da38d408e8245050d00fe075828101b600fa067c87303550296001827f11d20a24102806c806700cc036c00302cd00ce001806d04fe09ec14687070e1a098413282b1006501b60368289000609fc383870d04c20374132409b800609fc12d82e906760994597919480db000c13f829f051a0d5438384fd067209841489181005b06b47e94003814a033c001919d228a00b2001c0a501360584036832b0006098428e90090d121a34008812f1efe041a067c16100da0a1c1a580cf04da0294195800306e21e643cd87571b6603bc7d3826081df)) (q (ReplayFast.packedGroup 6 0x1484195834d10ce000c80487f3208222bc34480110f3236243ab80eb132613dc2f5848d01da02441ca80c31295024e0bb825512160d34088895d0c46024c4b682e51246069c08c894b01b224da0bbc11112ba09544858003133606dc1b28247133229e40bb894a836f266c0db896c81270954485834d000636c445c80931325044612a890b010225ec1a68003152626640888993116a210413c899b00220d7c4b6411184aa242c040897b069a2a4c4cc80030222266c0db81f512d906de12a890b00da000c0db88d9133106de040897b04aa000c53c894b12160d5c036870500060b6c6d8899310f620d4008416f8d1a24aa0adc00302de26bc11c8977036e056a11cc34d065a000c85e87c30f361d044d141b789fa23b44b3833f05da096c08c8b2f036e24aa0adc9af000613f40398163122a23b44b3815b12ee048c17684fd122a23b44b3825b069a27ec6c487c1164608e4495415b89fa056a0b7c163122901ce0018073002202044998143065605bc49c823d12821c0449f8f9d1b9220a4497872f0f8e203211ec00304aa23fc31188b5126224bc11e892d0e1624fc5bd8f9c847b095447f8521034e0e5448b8689058905be0a180030e1601cc00880811266000c195816f128224fc11e825882df000c0b78a87127e24c43a08a708287000c0398011048224e40408933028624fc8e5816311fe08f43a089410f3638dc85e8930848302044998143127e01cc0088241128238dc498824986921f0a120c34f00f9050e04080730022050c49c80030a0624cc29181630a8e23fc120806d12810906001816311fe22d4311892f1262377c124867715a5050e49980030fbe24bc0b1816f11fe2504088c093022101ce0398081126501ce0a1893f2396095447f834d00e6041a0a1c241125e000c1a08143126221e44a086c50a323f94417825511fe0a2c49c846d049e13dc89984490f0909560b18002828709044978aff11fe2c5c4a081431fc9090600182e1048224c434982551f960962120c00302c623fc1a68a9324a6210449f894103ea24e20d7c1af015603c20d7c31f010225ec18e8545048a248c0a2864705ca07a468740f1863e18d405c831d0c82191c122864901e20efc0a481af002201541608f3081e303c47988069183d03c61208069011a00247798f891dba148c2ac854d0a8204e474f818101e109061208c1c835f113460c8261186505d64cc80ab127d055e48e891b1256460c494406d80da29e455b41518a062b32036c387070214942328705063a1154036860f0df604f41828311068e0dc41918fc102ae06bc56d89830eba1d843b2851f018a103427d83391b661cac39a815102ea114423580a300220efc1648e05096e04e432380ce835f055c1c085250e0a01b430786f5027a1bec1828465070e0d1c1b883231f821a240aa81af03ce25d419588a3049624a20d7c15707021494382806d0c1e04f437d830508ca0e1c188834706e20c8c18e86c309f20cd428f840d1c6a1d746d98d930f0a1984347846b01ca028c1648e051e1206ba19ac32d071905d628d80c5081a0cd20abc3810a4a1c14036860f027a1bec1828465070e0d1c1b883231f8205d418e8947128a254c195838f0cc203941c4851f128a1b240aa815723e2040c10287c312990e3e87b894486470e1c1c084650e0a11541c8838f209e24b427d840d241e0c8c3aa89530f7e140c7d4439195b63ab443b438f86562b0c498838d871238d21b8c97b129625b471a832b1b121e6416d837080db0e04292870500da18d409e406d88aa0e042328387071a0e3c31a854100da0e0438285250df60c1437a8455063a11941c68155125a147c20683230722254c44e85ef03b90e3e1c08465071a13ec7e0838f128e254c0ad8944872300448f88149089d0e3e1c0845508ca01b41c6c97b129625b471a832b071336243cc90bc870f05941c0c0811da90cce19981ee86fb052469d41c1838232aa0dccf47037104c604f813086f7140476c43799a4235841308d3c86ef0a8c649426597be152c1328d4486eb398c6fe843e86df345c5e982651a650dae13e8bdc80a3014400f4369960612241b3c54d0602004c6fa436396c6095c5b8435f8e0238da1acc54503390d565ee826d1a790d4e72880288697148c24d8a970d9d0cee69080bf1ac10cde7b783ef03dd066e290819a813f027c27342f384fa34820dfc26b083e2ffc60481bf1745066e16d8f9281cf0bcc0cd80e68603153c1d7841483e307c426684ff01fe059a0f8ce1d030734a46a8827d17bd03fe50f8f2e8153133409184cb000612e428082ed09fe0c0425b86770312150407f819d1012048c176825b1bde1f3441e830503c202a207fc00302460aaa078c74501fe37d206cc46f03e21e6c19c86c31b66364c3c1912f158e366c7cc803101b203c432f8182866b0524228432389f6209213bc1130a8a2f7c6a282771ad10c7e234831d88ce000a063c385018d0bfe24591e685fb19ac6a742eb84de31a2174c089010a1da2111c9bb044626e216ccc49188e099c62642d7988a311c1308c4c85830484931428d984e090660b8261183508ee2918e0882db0384367415980120eea049c0eb0f3102060b2800280e7146c27e834d065a1b0c7cc8073010211b440e882701da0b046c4816d06f641840ac8ac701260e2420c8f4480e7) (ReplayFast.packedGroup 6 0x39dc048841d088e34ba00cc713003a0c7409185cd011645ac1ac83030032030c19940198246007438985cd01160d641818543063a044c8d180571dca024c00c8e81051e027a00cc123003a1c4c18e91a30b9a022c1ac85430606044c02b8ee501260afc16186890c7e18cc125852302c600642fc83a7017200ec07640198b9a0c7404581130956092c74a8019068a064409840198b9a0c7404581130d12092c18183c7234606ec00c80f3082202641de856b00a203b407f809b1cf503fe35c8d0281db03b404d8d6281db39dc608409b83ee036c6c384471ce9014618e809b00a235f46aa8cc30aee30d2028c051050e165c6b84051985a1ffc16787fd1c0607dc06d8e5b02fe361c0288bb08137355c6bf8c951af62fa47af8c368127148c80d838b0972137c23b847900360bfc90e8e1880f30704118822e803b000c00e854500f1007604d8471003a03fc049401d80f20074091838b24c60cbc53f86a51bde04146fa83190026036421380010475036653f8d95065e148c00080d88137007409381230006026c0a280ed0a1612ec35281191c9a35da04dc0790246026c0a8814f04ee0994181920082a3026c03c801d02460bc40a882771bea1a9407741519bfe12ec13285831e01053e6f785f31be9026e03c801d0246026c0a080150c8e02a413b92791bde20f204dc079003a048c16f814705e2191c004809b015104661738f1081532f7c2a580bf1ad1026e93c842d24023c4413b8def002e03d46bb4079824601e404080030a4620d406e816d0a8e1a947c48501015237d40f88009002a00fc0ce4079813601e4086c645022501e6091809b003a049c0a28079010e020c00192630d9e03b423c810d00490456680826719e90436385810d1cea04541338e4d1ac9045667a81119a821ae469d410d8c5a18dc41f8326812702040b340798006051403c8123013600740b192630d9e03b40b28093032e019c046830305221c2c07a85ff21ea07a417281d0812722ac049829101d71c2c72640939b72093402a8041012639ac16c808d1fb21a2c91b80eb0486079c48d8dc9124903ae0f48e4d045d026e091809b028a142a04dc003024637bc04d82cd05da0bc4322819d02820bbc00e81630a4612e41c587050e1603ac2a683bb076a011c31f868a81d70e2c7358def059a0b4c6fa8009007e3f6434580a3246e090c72681c705f60be411187990f3636246c98e350219026e6f786a5096212ac14e8df50c8a026a06cc71b07720c04244409b81e20674000809b0866219204dc0f100021a8c07f8f210a86139c0b2819d00261a9434481230e1618cc31f809b01b20bc40f781470e66397206cc19d01fe0074093812304a23a1c1b0823f0fde1f341e882c70602044204dc165033a03fc35286a30d120074091824b01360cfc10a88ab05a622f4075409b803a049c091811504b60bb406c809a822b39ac15c821f062e094c163884f02230b4c075ce4d038e00b615388fc803b048c00e80010006148c2a280eb071603647db869d0d4a3e246fa8009005a1c2c8be402d833a00b4078c363151d03ae00e80030e16007400185450a460004091868123ae03c409f8edd01d61b3c25d830b067e137423b8eaf05fe05f405c80fb8aa60242078c68105da007400185450246051c77a819d01f614ea049c04105a1007600181230a4603c400e84ff106a3a7c7db869d0d4a37bc6fa8013001204140a380fd1156024c33f854f0632000474a846508290416238852302463a7c27f82ed117a0504082807e803b03c4091801d05da0bc47b290251d36044425d855d019d04463408503204a3d942918def022212e458684770d063772088cdf50026140c363852303ba0c2c08a8e94803b03c42918123028e3bd408880cf033a37bc2a082cd0d4a37d40098015051e44b418983151d2a00746f0854f022b2c4c20a4111822203ec31c816c81f737bc3a285ad059a005434e80fb1011044629181111bde1d1416680151bbe2022088c581097612dc34e8809099a0602078c0f10246148c0a2850b096e137425d86a50d3a498c1558111061237740c08307060a16341638aa11ba904460788123028a142c25d86a50d3a148c155854702c6024c7e08307060a0b1c0888b231b72315c0d7807281e3048c29181450a1612dc27084df09ba12ec34e92630556151c09f81631bc2202417f86810b0e096c868837908ca0c1419f87cd02222c8c6dc809100e6179c62b817501e1044605e912281f70d0404940ed85da04fc42a8299060a07543e640eb85da096c06c812305be3c742a281d5059a098c8e640d98a460bb409180fd1f6e142c16f409f8d4a1a74176825b024623cc04f8a4706260c5406180d901fa081206cc093239a026c09f864506b1030e0918a47062a0c4c291816305da0c748d185cd011603f411681ef022603447b78591078e18cc08a409f8d3a1a9404982ed04b6048c04f831d2346173404580fd045a044c02b91e70529027e79b825b11e606a4012814d05861a7435280930a460bb400080a91d76027c100847109560c9c8e6809b027e033a049c70b02a10246048808112f5024612a890b02ee0cac088895d0006024c4cc83410c4625b404882d305ca248c14581a71326252c27b9193029e03943858fc11e3a377c49b817901f502460bb8255121604444ae862312da)))) (q (q (q (ReplayFast.packedGroup 6 0x5e410f80e880f711c408181d502f2087c12a802f037206bc0e88223028204fc03d825b075e00746f78195023203665d380e880f706bc09f8471020601ec1b983c701e2036203dc1d5035e04d4238810303163a7c2db813f0282088c0e881b902f2087c0c08255002605346fa83ab03fe3a5420981d7045607640ca8119023e01ea0cac125049606520fdc127029a36f20c6c18b02720f3c25b415783163e2453b4103847a04e4089403384922412017c63f005e04e406e8431027e040c0a1821f006609540408157053206344af890312ca25641a6807c831b00bc09f84310066087c0818143027218fc06e8157053239346828c791991055e2c38de0828711c411c4103805e062c0208589031a18fc0b1405b8482016c0fd40e982ae23f2017c63b0c7e00ba03dcba702ad00be08980e9043e00cc12a8081031607540b180e1034e0a2c7b781470206048c0928247174e01ec47e89251252247c332802e80f70384089807b024b189c0f7407b848e2e9c03d40e98c76067205dc1230d3a037203dc91d05b6247a019c63b028a04ec05d8295031606740898589078e07fc019812d055239f40924033828a04ec05d8295033a16240ff8113043e050412a8081031600cc17a82ed093603a4826860d1d0e419403d85d70bb20bfc0d78f13077a464411f825081d3062c1c2833f08ee0a5c12f84b9233606bc14d4033828a02ec09d829502820b4c04082ab05e2092c0ce85890226087c0c5904d00f603a40d782a702f21bec1a3814300660242153c21f209a1aa41534033971600ca155c145027602ec14a819d0b1207fc10f808103160bdc115838503ae0d142ec906505760a9e31f80dc817704ec0a08145003a18ec0788113033a087c0c582a7030207ec23881af03e6032c2db86730176122a153c19d0316405c31f81a6852f062c8f642958ca245aa147ceeb00590a2e0258e0684f3062c24542779ac6352c1338d3e84cb16dc8eb81b084c733d467b825d19e101e603c8d171a2a099c68f407980f234cc1308d4680f3097413d8d3a800701e4001407780ee000a028c051000500ee01d80028037006c00140d981b2000a12dc723000509661bd8002848f0d2c001420d841a000a120d263000505b60b68002847b1b3c001407f80fe000a11dc297000508e67848002846308ec0014205840a000a117cf07000508b65458002844b089400140e181c2000a010c0210005088e1978002807f00fc001421f84c6000a105c3310005037606e8002840f152c00141db83b6000a100c863000507ee1c5800283eb081c001409d813a000a0f8ca7900050776532800283ab20d400141d190ba000a0e0c8b7000506e653f8002836f236400141af9b2a000a0d4d25f0005069e589800283233f04001418d9cda000a0c5c5230005060627f800282ff1c2c00141798e0a000a0bbc525000505ce388800282cf1194001416588c2000a0b1c547000505462a28002829f150c00141318a82000a095c53f0005049e28080028153000c2a280a88233000c27f89a4820b22cc00140eb808203ac08283ba81d7000c075813f18ea04e464880d7028a341c0b1808507f20fc46a78d43024e11142218c551ae603448ac80cd10420884617808f19ca00c47184105800603ac09c81451a0e0e2c008810507f20fc46a78d430232049e0e28ce51df2110c6b941199a86353c08c8445088631544108d72823332446838ce5059a0a8c48e41058082023403480ed8292350a075c00316fe04e40a28d071702010404583b907760e2c35c8d751de6350c1338d4f0a7a109c24540cf8a9a0eea061c405019d02d613b8002812739ac3fa819c8113002478140798a0621fa03bc4790d9d015e0398f330121014618e83ff0956150c29184e70056022201dc70b02ca083401d8019848a006201dc123059a12ec7a383950d0206c200dc123003a1c2c02b80790256059400c816300760344128801b012602d40a380770186014408082b912e1030e79b87cd12fe3dbc15c40b5810a0fc40b986ce8127006c3858123025600740b28019063a015c01d82510a860b3434e88ab0a460ffc116843b095604fc129821f2476014200dc70b024604ac00e81650032015c01d825102c6034416686a50d3a085c00d820b03ae0e9c7ee822d0d02096c174401b8e16048c095801d02ca006402b803b04a2085c03c82cd0d4a1a7418c80b5236e20fc04c81d7011248fc41e801b02022b02044c543063a1c2c1ff822d0b263a5409f80a70d0100ee091801d00f20b34352869d05520e1405c803a80f3022418183588077048c1668eaf0d3a1a941c282a91fe620f4787803a80af048c16686a50d3a22ac18c820d003a0c7403c805704b61f3486883150c4a176c2a1813f1d2a044a03cc52308e213fc81a862480af048c16683190d02015c00dc20d003a059418e81fb0035015e352820d0a4612ac31285432069006e00e87130a46048c00c8057059a0c6435286cf099a137423c926309be006c0a386e901261a24028816301d601e40c5809f92360b8401640938b9218dc316883f0451015e2918f470372498c25d84cd09ba137c891801b028d014638985230456006400e812323820144024c0490b2901467358123003a0c740d58fbb031a46340c9854f0c4a085c21d803b82c6007418e80d114fe03ac6828c531cea) (ReplayFast.packedGroup 6 0x34041338cf702a23422011c139028a042c0118151006a014401c802b04c2324c1518a011a0100ae01c8145027200ac01a805101f6008c02e82a315ca2b8c01d8c8280bb00e40a28139005600d402880fb00462c9c592803b19e900e60288035004605440858139028a04fc24e83f500ee1ba4047803919060a8c67a403982d601842d382810f660ddc6308c7f0072035c38c4051804605440158ce6807704c401d4035804605440158ce70046054409c8035192500ee0a68e94806b05ac0118151021604fc043814504aa127402e803b003a31dc06b8035021e1d343ba86471b720144060890480a3310c7648c4c807701740b58023021604e40a2813f093a0fd41fe80770dd2023c01a8c6118ca31b42d382810f523b2201ac03911ad008e015810b0272051409f8255093a00bc01180b3006a352466d8c67190a23bc04c857500ba45642a980cc806b02cc011802f0056042c09c813f093a014404b803518e232346b5805d0aea106c066403584aa04fc09c810b005600bc0598051012e05142d1803518b631fc64580390aea106c2218447050a320c61e87a7079e03440698c89044207140cf4035827e042c015802f0166014404b803500ba168c0b584170aa6106c04a91af18de313c047803901ae089c38c8771034900d624e8255027e042c015802f0166014404b85a3010a021c0a28447006a049c0be8375031a00ea01ac05d006a025461d8c4f0aea033201ac0350ad615f42ba8c4f196e03441218f7c806b01740668bf3187600d4068828504421dba066c03901ae1d1c1424051816600bc015810b027e014404bcc5d19c600e42ba841b050a1eac3e4828280a3008c09c814500a2340c1518c8c80a3051409c802b01f60a7c05982bd010a008c017810b027e050c12a8447023e37f4066883f00a20f3c04b816c80a306ac017818b0c96053c0288228823f01ac1e7803a81f747fc15182a5192102ce011802b021604fc0438139028a095424e8db9013209ec12e80b3088e358c1e78d3e816731341e78c468133336c6a58c67190a23bc624805d0b46035c11386d3021d008e011821f005e04fc0a18139028a0204319816d035201a476d91af0dd2154c0f081291e6e060c08f86810bfe3532011c21f005e00ac085813f0286021c0a282550102062c319862f02c606a42679073013209442cc821b042e008a04cc00b100e090c059403b9882310c61d8c49189e313401c841b0b3a07142b7402398ae079c01d86811e3a008c492891f0492247201dce750532342401d8b0705c60b9420d8a52807703d448d8c7304de32ea015cef90272021c368801d03a20fdc1fa813f02860514015803b01b900ae09f8139010e1b44094801d0dd207441fa802f107e16ec1fb8143028a1a740eb80990d8e00ac05386810b25026609c80870da21a7415f81d1095600741fa802f027e04a43748f4706c216ec15e818b03f60a840b2809901f5081e2238bf083c3047c67b41d18272021c368813f0252007437482bd097608f489185b905860afc34e84dd09be08d40b241b981ae064e39c828082cb201c10980b902ca0aa4117410b810e04e40a2813f093a33c46408c6301ae074408586d1003a06e468a819300be348c08785a11d221ed4140410b8272021c0a28cf103a204fc6318c8101ae020424e8cd700ba043c3a6877502160f3c640805d093a12ec11e8d150b56137423b85a720b606940de8221195e09443178585018d0746640829f05461b4466b41b9968204fc6318139190205146788b3f010e12740dc813107ea00746c6814d093632bc74a8cd7037a376469341b9832604e40a28cf1010e04fc0178d17023e348c5a08c6319022cfc24e803d01663c9c68f85970d6e349c0dc82b519ad06e624d82c3057e084a0c9c2070326053c6944193831618cc0b14157838a416a08fc455005e10ec07d40b3816602e404c822e812f12ec2d5818b012d021e08f808b003a020c0438139031607740b3811702ae0eec2a68df508fd055e017811f011604e40c5817d02ae12da0a6c4dd02ad047e0a6813f0116021c01f80910326081c0a88d6f0842047c61841af84c235a20c9c6410299060e17087ea829b00bc09f808b010e00fc0488553023f092c05c41178102016a074c07b0b5a016c0748a85240103a60748645030503a61e7807b831601ec07481170a9a459c09d809702d9045e074805b005e062c10f811702f2058c070816d099e12d409d88090ef627fc5654117843e03a403d805b0316045c08f85ab101211fc2e7813b03c20a6208fc18b096a19140704117843e3cdc017818b0b8a11fc0ff813b027204842008117096a3b3427080e108ee0bfc31681d713fe177a08bc18b095e202414c8f6f03f63832074c07b031604d40b684bb0b56025e0bc847e80f7048c322816c80b7016c32281d480b7016c0a1813f0339016e03d8471020607540bc821f01d2025c09c805a81d3062c09d8e9f0b6e466c1768e80812f01ec2c6848f08e2040c0c0818b028e048408b8123096603a40158e0d009a025c0a6807f09ce0f1420981d70ce606540c940e988e2040c03d848f028e12cc090858d030200bc0c580e9014e19cc04b8119075a0f1448781d7029a40d441f4119830201fc078800b132903a6238807b091e051c0c581230206049454b8ba7091e051c091825503aa)) (q (ReplayFast.packedGroup 6 0x20402d83bc80370c740038113095a45ac0ce818b025a0e9c48781ff03f5006618e80070226067410f818b0032137426f84e108ee12ac17f81b08033001c18e819d009604d408983c722d6095410f802f0316006409381dd074e07fc0fd802501e6052c21981b3032a024c0ae80d8803304d40c584b9000e0c740ce808100b6009c344804b01ca45ac1de854f00a6083400d8019046e189200cc20d000e0c740ce808100b63dbc08983c722d6095410f802f0c9600640da8243017200c40e48e75003e211404d8cc701fe3302018c31d0172020402d9051003d006e106802f0062006c3fd4053800e0c740ce808100b63dbc013811304aa087c305812503e201c40688ba71cf2079c47e82ad123d009e2c6831d0c4215743298de10bde087c353401f985a0c7473d8145033a309c3598c31185e2e840bf8179003e16443058bfb05da0bc40e680f4803f0c740a28621033a044c6188c21003e049c096863f0c6610f476c8c2b0276050420781d708f600940378206803f05145d08f6f077a2fec013804b039a2fcc2bd876d059e007c029813b17e9003e4d18985135e11b4442400d814a05e40bf80cf05a6044c6f4819d01023dbc12a812b029e004400682f105da1a0491a8e4d038d00360088179001e044c0ce80d3002205e46f48f6f11c2024406480d7077a002c00690af0ab2155c23e841504a6434c185830d09cd035e2c4824b1ada06fc14740d391c2219419086bf1bd5032605c8c2f012207dc06d91290191029606782d302260674470808101de004491f80a5008e16cc8eb902503b6064400182ed001e30bc0fb8a8102a5033e0898de9033a23840408f6f03620cdc91f858d15360294181863d04ca409412a819100060d042ad813309b6269c12840cd8d5616c435383610979030635585b10d4e196416340bf88e6194c1164023804633f205bca8f16e202fc59f40b38316058a04cc16f002102560c4817f0afd00a60148095013209b46a44029805202541aa8d36813300a404a835517ad00a6014809506d6352204ac1511add00fe0638250805300a46b08095007e00a40598b7524aa1d1400492010462109c08b4095807e059c05b8098807f00a4059809916ea00fc6958095016f0bcc68d40958c8634b201fc8490316025401f800b001237d40e9854d076a122c10540b397122d142c1871e813300a45e68be10b0616b404c8a850771026609385ad0b062a645ba92550e8a0a740c58009174a0eec118842717ae058c316820e805300a45ee40978b1a2ad41dc800b001221240e98278811316dc7d580951bea002401f40298052022204ac3690e3500a612b85bf1a9200a440c8b011032338c7c08fab10921b046458d6d085e313c2aa8353185100a612b8d4916ee2dd40c58161196e0734014818108e2139c2138367154900a65028def19c60684614818b093a2ddc5ba8127084e139c74a84ad1ada322c15785550ee61dd474882cf208600a46378c4f0096033c14e408f879a0f2c2a68158811316fc19d406980d23082043c11519ed02166a88bdf04da351203bccb3187e111c65c4037806e33d2030c0610c6e01da030c151010a01840038ef280c301840ce408582a200bc92a407782a201e455d80b480d3306c1338c2680c30184044874480c30184424800108e2062c0c080f109ce0d9c1dc8b0300120462030ce1d076a01541db854d150a044a02fc27f01210176322812702c6062c00881491a890146093843b087218dc26b816280730dbc01c8bcb04ba2f4201dc03b0b56191c32280e1020a03b4008403b8b56191c32280e1020a00446a28d51094609b4649813917bd00e61b7826d04fa345201bcd0104c233c2018c36111c61f34080402b83ae0e0c05b402384e20baa003c139010e008c01a8241097608f403b84df09c211dc0158031000e00dc3748cd905961b4489182c303fa1ae47698d40806f001c01580230272021c01a801d0da23362003c0310056008c09c8087006a09041268041028a04fc0038c5d006e3d846cc829919c2326c13781cb123500de24e813f0272008c0438035048209340158031000e31741fc802f19c631f4670856d00be166c01b82810f6e1ffc16e8286800f00c409c8087004600d411e847709c2137c25d8241049a01dc020813f093a2a0c03386d122460b0c0468025053e07f40478ed3007232246368cb500be035c003403980721ae463940398b3600dc35c8c8e806f017c0dc40318056008c09c8087006a09041268145027e12740188ccd18c231fc67a8d010da2035c02f859b053e064a003cea302d200dc0034031805604e40438145003a1b44666402b810e008c01a8139028a04fc015803119e900d6020806907e20232018c04103161274018808d0ace01a41268d99022100c61f882cb19060874632402b804601040438139028a04fc24e83bf00c2169c120824d005631fc64481c500620fe4140802f0f6e322c3ff856d050d00c663f83bf0482020400e8f611b3209d414c85b48057008c09c83bf048209342d38061032e021c09f849d00560a8c0188281003a3d8401a905b02ae06f465a40358fc62472018c2a3032e1ed43dc8e910eee043c0d180d70fc500ae0118139077e090403b85a700c205ac0438145027e127463080d700560a0437487b9011e1c740188037181e49b4652402b849a) (ReplayFast.packedGroup 6 0x194033801b05b200ac09f802d059a00c2016c343077602fc35385b1088e09da015c041011a019c008837d04ce33640e28cf48037007400d4023803a006c089401d800a00d47d58eb903623bd47c081468027004c00e80051f563ae4707401d8026006c00080050022004c00e81dd04aa044c0208139027e439c04682fd1a8e312403386ab068622ac1dd86890382077409380230196201412181e7102607a480382fa8047121c73a401d800a006c0898041027204fc1dc82fd04760d0c0bc80e0803700ec75b401580363122009c0050022086403c803904c604e409f82fd0b56173c2c28581012a459c65984970522008c48d82e50bfd000600a803d000202e4432824b01190006009801d00022dc45b1826716a5000600a8013007a007403c8ec3005609548ac842b005e48dc1218015028a0074009800500f23b0c008803d005609548ac842b005e019c0ee813905b2204c3468001006604ac219848b005900ce3258d79019a0302017c079075e077409c82d9000a004412a8563011a00bc0bf8e250c9602f412286b11026078c34680ea805f051409f8005002209540178145027e04e416c8079000a021c0198ecf03c61adc07540338ab209141a88813014e1a3417f812b0c9616c46bc402f845a0384016c4731cea06c46f9806a80570014009801d00f2005401e8d9907763dc42a8854d03ba1a9c0a281b0803b004c02e8015007a21940f6808c8037495c4094019817e1b6200ac013022619140428013800a1324002801310ca0f32009c0b10c0a077412a8081000a20641e58ef124aa08647798f810a9a192c078842b077604ac1258217000212240a382d300172eac003c099005900160c58005003a004c005812702ce07740d3825502e6001c000805b1ec2005400c8047085602bc9008ae1016a009403a824b175600c200cc013000a002c0b3818b034e05cc02d8007043e00bc0ee81271db21a2c00c8645001202d400d8df50276099200ac013000a002c0b3818b034e05cc02d8007024e087c01781dd002a3b6434580190012006c09d802b0e8a09946fa402b800a002c0b3802f0026062c00381a702e6016c00a868b0c8a040a00dc18b0405006600e818b0776243c30584b8802b011c91b920107763cec05a400b8026001400a8019001601cc04880ab0032002c05c8c30803305cc0a8805a801706040ea847100260014702801d0316094c005822d041604d42a684b71d3e07cc6fa808910ca0c2c164400b831611c40c0825303aa381477a858d00fe1fe400582c906160c344468097035a09cc1024015876a15341db80091bea00140098e1d00aa02d2009c005002a001c0548012802b191c009c013000a007400c800700721d147ac808101d200540a381eb05ed0066003819c8027050c07e818108e21244002801d0316004c0f28a7b0ca616ac03186a88027060423884910286001400e818b0032004c00386c700c602dc27381350b4a406a00cc143048204dc0614013828603f40c0847109220d44002801d03163b746fa80b7033a004c090860902ce07cc74188e71d290016040831d00b6095410f801903e208340158add0032020418e800500b6087c12a820d005607c40bc80e101a2062c0fc801b015a25a44a382f5018a247c0cc8c4080370064040831d000a04ec0a0821f04aa083400381f102f2038406880dd0d1205b41e380b309d2133c0c581f903ba024416980f7171601cc12582f701c6094417c848d0f361e740518d930e52166435e8025159216fc0c3801712510066040831d000a016c1698255043e00641768ae915ee0d3c00d88e51219006e1ad8e4d227e268445a896480330c740028255043e020400c82f515d20764201824505110066002831d043e02041698255051e0bdc1348019003600cc4c189691f3e2612019c42315a20cac0ad819b12e90066486897d03862682002c18b0032001432281a68057243400dc9130066241a002c31d010200642e68255005e006c002802b006323f448e891f0c4624aa015c5cd0b920c740154005863a00642e685c9005e0204002802b82f202cc26781f102f218bc12890750e79001618e80190b9a001c0258401078e006c0ae800500561914121823280570c7400c85cd000e012c20083c700360574002825501020db432285cd0b8a172418e80b3099e134c3178251018e05c48c68211042a428200dc31d010200642e685c50b9200bc32280b30176133c015862f007d001618e8007009610041e380810032016c2e685c50b92095410f802f0316002c8c8801b0b2a012418d80f90d02010c11586450166133c01581b5006203d462c8cc9192e30e46af8beb1a62016400240438b9a0c740ae80310085006e18e8007009610041e380810032016c2e685c9005e048c09a815d003601340228030809b024407382e505ba25a200dc01b008a010e048891d123e0b6c073401b843e013c05c801b0d023a64021401b843e0a6400d404b8032172418e808100b6173400383ef077a3dbc03d80090606048c0ae821f003600c632281708037249448e891f12520b5448d4019800e0c7410f802f0316044c0ce8019028e048c25684b30036012c01883ad009a049454b8ba7009a011c00581b10d023a6433e80430526157c828830b082a19540a78c3080970c7408984b3033a16340d84031863a))) (q (q (ReplayFast.packedGroup 5 0x54c009898502f209540fa890712fa146c2368ad7120e07c456d4013810202440098255120d004e19c84f902aa0d6c7c682b124a21844452897d12b220cc32e893301fa1d8c19f88550309002e000831d0102077412a800b002626144838441056d004e005800104aa077418e8013122a24ac1a6844105ca36c44d1401380160cb400081dd00060c74040844115e20472005c1dd000602044d780079306289c4944003800a000418e808102fe064400181b704aa01cc0a9800703821804192811b246e0dfc8128deb0012002c0b7809e80170ca417287f3134621044b3400980020c74097400782fe06440398091017202ac6184001800e191c0004007800a00040b380071de6212405440078002001c0a880091a89001e00380b5000a00040b38041077216341a1815101dd001e12a800b000a000431a822502ee05e409e909d0df60d1c182830f03e2034416b8641010201b405a8167026204fc0a28ddd006e079c4ec81df000e0a4c03e82e10212257a005c00102f205dc05a8167000a01041dc863505660892004c1af1a51001e125824501720a341c880da80030204002800100260b4c12a81450276005440c9255033a002c1e6820107963bc442480090c9607043028fd9003202741a8903b002e001a00ccec51d0d002e00280010102004c12a8145028200540bc82d324aa0064005817f033a206409d863f0d16023c1e5822d031e0d4481d82ed17560a3a005d255033a206416986050d16023c11683b11ec6092c005401990320184014819d1c0a05e40bf80910032092c121801b115a159420f826b000d006e5d5891e8033024403985e702ea244c4c184fb154d00560098145010a004c0a2810c80270204009801b002a001440c83cd079649547798f810012153412581ef028e0eec07e8e5c802b004c0028011003a005408980190042008c319813904ee001400880010046095408981bb03c60bf4133863f04b234f46c881df0aee01da011c1130272078c17e82671a89008600d80150226010400c81dd000a0d0c1dd8013002a044c0ef80190036004c00a8113010600040ee80050d56037c06a84290082009412a802101fa156c050824501a1008600c8013002a044c041800103ba001435580df01aa070419e863f01c204fc11640198036005408980410772163402f8e74802b006c0098005002200042c186450c7609140108255030203440b1817721d6082402f8019002900760098001003a07b4034401d9842306c1368ba08037004c002821900f207b401c4013800a006c10c80130002006c03c805100bd006e009805f003a004c00281dd04aa008c02090e7011a) (ReplayFast.packedGroup 3 0x241c3d6890c802b000400385cd063a022c0ce83a50122002c0038e270027092c039400b800e00241df80010b9a0c74045819d000602044c1800b135e14641a78fbd049e20bc4d08db3074a092c02b400b800600040bc81dd000e173418e808b033a05dc0fa8f6f13420014004884112ca0bd450440078006002c12a8913000e26bc0bc81f102be034462b40078016000c04080068017004c00586e7002a05bc803401580260cb4578800b8026002c04884f904aa00540bc892b122a23b4172851b069a073a00ac013002a0d34196807d020d005612a8001122a23f40bb81f103ea24040bd890c8027002c04880010102)) (q (ReplayFast.packedGroup 2 0x17340018091001205dc0bc81f5049602e40058001063a0674002800d004e007a005c0ab00e5002600580030122001c0048e2704962502001c003000e002400085cd063a022c0ce8399010207741ae800e8013002c0038009077e020400a8255002e0d6c28c868d24a220c43ab87d7118e25f44fd8012802f) (ReplayFast.packedGroup 0 0x80050021000600080070116))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26618 : (runProg 6 (evenMask 217) (s26618,get4 s26618 0) p26618).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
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
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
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
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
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
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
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
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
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
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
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
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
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
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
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
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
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
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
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
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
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
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4021 := (m.poolC true [7, 41] [16] 0 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4217 := (m.poolC true [14, 37] [16] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4373 := (m.poolC true [22, 26] [16] 0 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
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
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 43] [60] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6603 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [43, 57] [12] 1 0 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [43, 58] [12] 1 0 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [43, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  intro h8 h14 h24 h39 h44 h60 h64 h72 h76 h80 h88 h103 h108 h120
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u78 := (R u14 Z671 14)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u124 := (R u60 Z3052 60)
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have good : Claims4 f s26618 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3800,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u93 Z1088 93),Z5340,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R Z1866 u108 108),(R Z6958 u64 64),(R Z1866 u108 108),(R Z1866 u108 108)⟩,(R u120 Z2774 120)⟩,⟨⟨(R Z165 u12 12),(R (R Z4031 u8 8) u72 72),(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z1341,Z5978,Z1341,Z1341⟩,⟨Z2156,(R (R Z7355 u44 44) u108 108),Z2156,Z2156⟩,(R Z2995 u124 124)⟩,⟨⟨(R Z510 u78 78),(R (R Z4770 u8 8) u72 72),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u29 Z1477 29),Z6392,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2357 109),(R (R Z7712 u44 44) u108 108),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3293⟩,⟨⟨Z907,(R (R Z4854 u8 8) u72 72),Z907,Z907⟩,⟨(R u88 (R u80 Z1649 80) 88),(R (R Z6648 u44 44) u108 108),(R u88 (R u80 Z1649 80) 88),(R u88 (R u80 Z1649 80) 88)⟩,(R u113 Z2550 113),Z3542⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3875,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1148,Z5375,Z1148,Z1148⟩,⟨Z1943,(R (R Z7009 u44 44) u108 108),Z1943,Z1943⟩,Z2828⟩,⟨⟨Z244,Z4228,Z244,Z244⟩,⟨Z1362,(R Z6026 u64 64),Z1362,Z1362⟩,⟨Z2205,Z7498,Z2205,Z2205⟩,Z3043⟩,⟨⟨(R u76 Z547 76),(R (R Z4789 u8 8) u72 72),(R u76 Z547 76),(R u76 Z547 76)⟩,⟨(R u93 Z1498 93),Z6500,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 Z2398 45),(R (R Z7749 u44 44) u108 108),(R u45 Z2398 45),(R u45 Z2398 45)⟩,Z3326⟩,⟨⟨Z959,(R (R Z4887 u8 8) u72 72),Z959,Z959⟩,⟨Z1736,(R (R Z6724 u44 44) u108 108),Z1736,Z1736⟩,(R u49 Z2587 49),Z3618⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z3990 u8 8) u72 72),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u88 Z1228 88),Z5516,(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨Z1976,(R (R Z7100 u44 44) u108 108),Z1976,Z1976⟩,(R u120 (R u88 Z2882 88) 120)⟩,⟨⟨(R u39 Z315 39),Z4373,(R u39 Z315 39),(R u39 Z315 39)⟩,⟨Z1402,Z6132,Z1402,Z1402⟩,⟨(R u45 Z2297 45),Z7553,(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3105⟩,⟨⟨(R u80 (R u76 Z603 76) 80),(R (R Z4812 u8 8) u72 72),(R u80 (R u76 Z603 76) 80),(R u80 (R u76 Z603 76) 80)⟩,⟨(R u93 Z1533 93),(R (R Z6544 u44 44) u108 108),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u80 Z2476 80),(R (R Z7779 u44 44) u108 108),(R u80 Z2476 80),(R u80 Z2476 80)⟩,Z3417⟩,⟨⟨Z993,Z5213,Z993,Z993⟩,⟨(R u39 Z1770 39),(R (R Z6832 u44 44) u108 108),(R u39 Z1770 39),(R u39 Z1770 39)⟩,(R u60 Z2648 60),Z3680⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4010 u8 8) u72 72),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u93 Z1292 93),Z5708,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2067,(R (R Z7241 u44 44) u108 108),Z2067,Z2067⟩,Z2953⟩,⟨⟨(R u65 Z446 65),Z4584,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u60 Z1426 60),Z6260,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u109 Z2324 109),(R (R Z7612 u44 44) u108 108),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3207⟩,⟨⟨(R u80 (R u76 Z809 76) 80),(R (R Z4832 u8 8) u72 72),(R u80 (R u76 Z809 76) 80),(R u80 (R u76 Z809 76) 80)⟩,⟨(R u93 Z1590 93),(R Z6600 u64 64),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2516 113),(R (R Z7818 u44 44) u108 108),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3464⟩,⟨⟨(R u88 Z1028 88),Z5259,(R u88 Z1028 88),(R u88 Z1028 88)⟩,⟨Z1828,Z6869,Z1828,Z1828⟩,Z2734,Z3741⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3818,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1105,Z5347,Z1105,Z1105⟩,⟨(R Z1870 u108 108),Z6969,(R Z1870 u108 108),(R Z1870 u108 108)⟩,Z2778⟩,⟨⟨(R u76 Z182 76),(R (R Z4044 u8 8) u72 72),(R u76 Z182 76),(R u76 Z182 76)⟩,⟨Z1346,Z5996,Z1346,Z1346⟩,⟨Z2171,(R (R Z7377 u44 44) u108 108),Z2171,Z2171⟩,Z2999⟩,⟨⟨(R Z533 u12 12),(R (R Z4774 u8 8) u72 72),(R Z533 u12 12),(R Z533 u12 12)⟩,⟨(R u93 Z1486 93),Z6408,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2363 109),(R (R (R Z7717 u44 44) u64 64) u108 108),(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3300⟩,⟨⟨Z927,(R (R Z4861 u8 8) u72 72),Z927,Z927⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6656,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u113 Z2554 113),Z3572⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3879,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1169 u24 24),Z5384,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z1956,(R (R Z7017 u44 44) u108 108),Z1956,Z1956⟩,(R u120 Z2868 120)⟩,⟨⟨(R u14 Z265 14),Z4252,(R u14 Z265 14),(R u14 Z265 14)⟩,⟨Z1375,Z6064,Z1375,Z1375⟩,⟨(R Z2214 u44 44),Z7517,(R Z2214 u44 44),(R Z2214 u44 44)⟩,(R Z3047 u124 124)⟩,⟨⟨Z554,(R (R Z4797 u8 8) u72 72),Z554,Z554⟩,⟨(R u29 Z1502 29),Z6510,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2420 109),(R (R (R Z7753 u44 44) u64 64) u108 108),(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3333⟩,⟨⟨Z970,(R (R Z4893 u8 8) u72 72),Z970,Z970⟩,⟨Z1751,Z6795,Z1751,Z1751⟩,(R u113 Z2602 113),Z3633⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z3995 u8 8) u72 72),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u88 Z1238 88),Z5536,(R u88 Z1238 88),(R u88 Z1238 88)⟩,⟨(R u39 Z1990 39),(R (R Z7145 u44 44) u108 108),(R u39 Z1990 39),(R u39 Z1990 39)⟩,(R u120 (R u88 Z2886 88) 120)⟩,⟨⟨Z343,Z4446,Z343,Z343⟩,⟨Z1408,Z6146,Z1408,Z1408⟩,⟨(R u45 (R Z2312 u13 13) 45),(R Z7565 u64 64),(R u45 (R Z2312 u13 13) 45),(R u45 (R Z2312 u13 13) 45)⟩,(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z4816 u8 8) u72 72),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1554 29),Z6560,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2491 49),(R (R Z7798 u44 44) u108 108),(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3424⟩,⟨⟨Z1003,Z5221,Z1003,Z1003⟩,⟨Z1811,Z6840,Z1811,Z1811⟩,(R u120 Z2666 120),Z3691⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4014 u8 8) u72 72),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1307,Z5723,Z1307,Z1307⟩,⟨(R (R Z2078 u72 72) u103 103),Z7269,(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,(R u60 Z2962 60)⟩,⟨⟨(R u14 Z466 14),Z4596,(R u14 Z466 14),(R u14 Z466 14)⟩,⟨Z1440,Z6352,Z1440,Z1440⟩,⟨Z2329,Z7618,Z2329,Z2329⟩,Z3229⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4838 u8 8) u72 72),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1594 93),Z6606,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2521 113),(R (R (R Z7822 u44 44) u64 64) u108 108),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3489⟩,⟨⟨(R u88 Z1032 88),Z5275,(R u88 Z1032 88),(R u88 Z1032 88)⟩,⟨Z1837,Z6875,Z1837,Z1837⟩,(R Z2757 u56 56),Z3760⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3860,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u88 Z1122 88),Z5361,(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨(R u109 Z1906 109),Z6986,(R u109 Z1906 109),(R u109 Z1906 109)⟩,Z2802⟩,⟨⟨(R u1 Z195 1),Z4196,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1353,(R (R Z6003 u44 44) u108 108),Z1353,Z1353⟩,⟨(R Z2183 u108 108),(R (R Z7381 u44 44) u108 108),(R Z2183 u108 108),(R Z2183 u108 108)⟩,(R u60 Z3008 60)⟩,⟨⟨(R Z537 u12 12),(R (R Z4779 u8 8) u72 72),(R Z537 u12 12),(R Z537 u12 12)⟩,⟨(R u93 Z1490 93),(R (R Z6424 u44 44) u108 108),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 (R u39 Z2384 39) 45),(R Z7731 u64 64),(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩,(R u120 Z3310 120)⟩,⟨⟨Z932,(R (R Z4867 u8 8) u72 72),Z932,Z932⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6668,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u113 Z2558 113),Z3591⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3883,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u88 Z1177 88),Z5419,(R u88 Z1177 88),(R u88 Z1177 88)⟩,⟨Z1967,(R (R (R Z7021 u44 44) u64 64) u108 108),Z1967,Z1967⟩,(R u120 Z2874 120)⟩,⟨⟨Z292,Z4280,Z292,Z292⟩,⟨Z1382,Z6080,Z1382,Z1382⟩,⟨Z2232,(R (R Z7532 u44 44) u108 108),Z2232,Z2232⟩,Z3051⟩,⟨⟨Z558,(R (R Z4801 u8 8) u72 72),Z558,Z558⟩,⟨(R u29 (R u14 Z1506 14) 29),Z6520,(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨(R (R Z2456 u44 44) u64 64),(R Z7767 u64 64),(R (R Z2456 u44 44) u64 64),(R (R Z2456 u44 44) u64 64)⟩,Z3341⟩,⟨⟨Z983,Z5193,Z983,Z983⟩,⟨Z1756,Z6803,Z1756,Z1756⟩,(R u113 Z2612 113),Z3642⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4000 u8 8) u72 72),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u88 (R Z1248 u72 72) 88),Z5589,(R u88 (R Z1248 u72 72) 88),(R u88 (R Z1248 u72 72) 88)⟩,⟨(R u39 Z1999 39),(R (R Z7154 u44 44) u108 108),(R u39 Z1999 39),(R u39 Z1999 39)⟩,(R u49 Z2908 49)⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z4490,(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨Z1412,(R Z6166 u64 64),Z1412,Z1412⟩,⟨(R u109 Z2316 109),Z7585,(R u109 Z2316 109),(R u109 Z2316 109)⟩,(R Z3179 u64 64)⟩,⟨⟨(R (R u14 (R Z695 u13 13) 14) u16 16),(R (R Z4821 u8 8) u72 72),(R (R u14 (R Z695 u13 13) 14) u16 16),(R (R u14 (R Z695 u13 13) 14) u16 16)⟩,⟨(R u29 Z1564 29),Z6572,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2508 113),(R (R (R Z7802 u44 44) u64 64) u108 108),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3452⟩,⟨⟨(R Z1014 u24 24),Z5228,(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨Z1815,(R (R Z6849 u44 44) u108 108),Z1815,Z1815⟩,(R u49 Z2682 49),Z3710⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4022 u8 8) u72 72),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1322,Z5788,Z1322,Z1322⟩,⟨(R u109 Z2110 109),(R (R Z7274 u44 44) u108 108),(R u109 Z2110 109),(R u109 Z2110 109)⟩,Z2979⟩,⟨⟨(R Z483 u12 12),Z4668,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u76 Z1447 76),Z6366,(R u76 Z1447 76),(R u76 Z1447 76)⟩,⟨(R u45 (R u14 Z2333 14) 45),(R (R Z7690 u44 44) u108 108),(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,Z3237⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4843 u8 8) u72 72),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R (R Z1627 u16 16) u24 24),(R (R Z6630 u44 44) u108 108),(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u49 Z2526 49),(R (R Z7827 u44 44) u108 108),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3500⟩,⟨⟨(R u29 Z1044 29),Z5314,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1848,(R (R Z6894 u44 44) u108 108),Z1848,Z1848⟩,(R u120 Z2763 120),Z3764⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3866,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u88 Z1134 88),Z5366,(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨Z1931,Z6997,Z1931,Z1931⟩,(R u120 Z2817 120)⟩,⟨⟨(R u65 Z227 65),Z4206,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1357,Z6012,Z1357,Z1357⟩,⟨Z2187,Z7490,Z2187,Z2187⟩,Z3037⟩,⟨⟨(R u76 Z543 76),(R (R Z4785 u8 8) u72 72),(R u76 Z543 76),(R u76 Z543 76)⟩,⟨(R u93 Z1494 93),Z6436,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2394 45),Z7742,(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3319⟩,⟨⟨Z941,(R (R Z4874 u8 8) u72 72),Z941,Z941⟩,⟨Z1712,Z6692,Z1712,Z1712⟩,(R u49 Z2577 49),Z3614⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z3983 u8 8) u72 72),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u88 Z1184 88),Z5453,(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨Z1972,(R Z7035 u64 64),Z1972,Z1972⟩,(R u120 Z2878 120)⟩,⟨⟨(R (R Z297 u72 72) u78 78),Z4320,(R (R Z297 u72 72) u78 78),(R (R Z297 u72 72) u78 78)⟩,⟨Z1390,(R Z6098 u64 64),Z1390,Z1390⟩,⟨(R Z2238 u108 108),(R (R Z7548 u44 44) u108 108),(R Z2238 u108 108),(R Z2238 u108 108)⟩,(R u60 Z3067 60)⟩,⟨⟨(R u80 (R u76 Z596 76) 80),(R (R Z4806 u8 8) u72 72),(R u80 (R u76 Z596 76) 80),(R u80 (R u76 Z596 76) 80)⟩,⟨(R u29 (R u14 Z1510 14) 29),Z6536,(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,⟨(R (R (R Z2460 u16 16) u44 44) u64 64),(R Z7775 u64 64),(R (R (R Z2460 u16 16) u44 44) u64 64),(R (R (R Z2460 u16 16) u44 44) u64 64)⟩,Z3357⟩,⟨⟨Z988,Z5206,Z988,Z988⟩,⟨Z1761,(R (R Z6811 u44 44) u108 108),Z1761,Z1761⟩,(R u113 Z2616 113),Z3651⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z4006 u8 8) u72 72),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1278,Z5646,Z1278,Z1278⟩,⟨(R u39 Z2032 39),(R Z7171 u64 64),(R u39 Z2032 39),(R u39 Z2032 39)⟩,(R u113 Z2934 113)⟩,⟨⟨(R u1 Z414 1),Z4512,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1418,(R (R Z6206 u44 44) u108 108),Z1418,Z1418⟩,⟨(R u109 Z2320 109),(R (R Z7598 u44 44) u108 108),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3195⟩,⟨⟨(R (R Z748 u13 13) u16 16),(R (R Z4827 u8 8) u72 72),(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,⟨(R u29 Z1568 29),Z6584,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2512 113),(R Z7811 u64 64),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3458⟩,⟨⟨(R u88 Z1021 88),Z5247,(R u88 Z1021 88),(R u88 Z1021 88)⟩,⟨Z1821,(R Z6862 u64 64),Z1821,Z1821⟩,(R u113 Z2714 113),Z3722⟩⟩,⟨⟨⟨Z141,(R (R Z4026 u8 8) u72 72),Z141,Z141⟩,⟨Z1330,Z5960,Z1330,Z1330⟩,⟨(R u109 Z2122 109),(R Z7291 u64 64),(R u109 Z2122 109),(R u109 Z2122 109)⟩,Z2991⟩,⟨⟨(R u76 Z499 76),Z4730,(R u76 Z499 76),(R u76 Z499 76)⟩,⟨(R u29 Z1468 29),Z6378,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2337 45),Z7706,(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3260⟩,⟨⟨Z883,(R (R Z4849 u8 8) u72 72),Z883,Z883⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R Z6640 u44 44) u108 108),(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨(R u49 Z2530 49),(R (R (R Z7832 u44 44) u64 64) u108 108),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3512⟩,⟨⟨(R u93 Z1076 93),Z5329,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1857,Z6950,Z1857,Z1857⟩,Z2770,Z3774⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3811,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1091,Z5341,Z1091,Z1091⟩,⟨Z1867,Z6962,Z1867,Z1867⟩,(R u120 Z2775 120)⟩,⟨⟨(R u76 Z175 76),(R (R Z4032 u8 8) u72 72),(R u76 Z175 76),(R u76 Z175 76)⟩,⟨Z1342,Z5980,Z1342,Z1342⟩,⟨(R Z2157 u44 44),(R (R Z7363 u44 44) u108 108),(R Z2157 u44 44),(R Z2157 u44 44)⟩,(R Z2996 u124 124)⟩,⟨⟨Z512,(R (R Z4771 u8 8) u72 72),Z512,Z512⟩,⟨(R u29 (R Z1483 u13 13) 29),Z6396,(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨(R u109 Z2358 109),(R (R Z7714 u44 44) u108 108),(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3294⟩,⟨⟨Z920,(R (R Z4857 u8 8) u72 72),Z920,Z920⟩,⟨(R u88 Z1650 88),(R (R (R Z6650 u44 44) u64 64) u108 108),(R u88 Z1650 88),(R u88 Z1650 88)⟩,(R u113 Z2551 113),Z3560⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3876,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1160,Z5380,Z1160,Z1160⟩,⟨Z1945,Z7010,Z1945,Z1945⟩,Z2831⟩,⟨⟨Z247,Z4246,Z247,Z247⟩,⟨Z1368,(R Z6028 u64 64),Z1368,Z1368⟩,⟨Z2209,(R Z7500 u64 64),Z2209,Z2209⟩,Z3044⟩,⟨⟨(R u76 Z548 76),(R (R Z4790 u8 8) u72 72),(R u76 Z548 76),(R u76 Z548 76)⟩,⟨(R u93 Z1499 93),Z6502,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2409 109),(R (R Z7750 u44 44) u108 108),(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3327⟩,⟨⟨Z960,(R (R Z4888 u8 8) u72 72),Z960,Z960⟩,⟨Z1737,Z6729,Z1737,Z1737⟩,(R u49 Z2588 49),Z3619⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z3991 u8 8) u72 72),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u120 (R u88 Z1231 88) 120),Z5521,(R u120 (R u88 Z1231 88) 120),(R u120 (R u88 Z1231 88) 120)⟩,⟨(R u39 Z1983 39),(R (R Z7121 u44 44) u108 108),(R u39 Z1983 39),(R u39 Z1983 39)⟩,(R u120 Z2883 120)⟩,⟨⟨Z317,Z4388,Z317,Z317⟩,⟨Z1404,Z6136,Z1404,Z1404⟩,⟨(R u45 Z2298 45),Z7554,(R u45 Z2298 45),(R u45 Z2298 45)⟩,(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨(R u76 Z605 76),(R (R Z4813 u8 8) u72 72),(R u76 Z605 76),(R u76 Z605 76)⟩,⟨(R u93 Z1535 93),Z6548,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u80 Z2477 80),(R (R Z7780 u44 44) u108 108),(R u80 Z2477 80),(R u80 Z2477 80)⟩,Z3418⟩,⟨⟨Z997,Z5215,Z997,Z997⟩,⟨Z1789,Z6833,Z1789,Z1789⟩,(R Z2651 u56 56),Z3682⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4011 u8 8) u72 72),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u93 Z1293 93),Z5712,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u120 Z2068 120),(R (R Z7250 u44 44) u108 108),(R u120 Z2068 120),(R u120 Z2068 120)⟩,(R u60 Z2957 60)⟩,⟨⟨Z455,Z4586,Z455,Z455⟩,⟨(R u60 Z1428 60),(R (R Z6266 u44 44) u108 108),(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R u109 Z2325 109),(R (R Z7613 u44 44) u108 108),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3208⟩,⟨⟨(R u80 (R u76 Z810 76) 80),(R (R Z4833 u8 8) u72 72),(R u80 (R u76 Z810 76) 80),(R u80 (R u76 Z810 76) 80)⟩,⟨(R u93 Z1591 93),(R (R Z6602 u44 44) u108 108),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2517 113),(R (R Z7819 u44 44) u108 108),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3465⟩,⟨⟨Z1029,Z5261,Z1029,Z1029⟩,⟨Z1830,Z6871,Z1830,Z1830⟩,Z2743,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3823,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1114,Z5350,Z1114,Z1114⟩,⟨Z1871,Z6982,Z1871,Z1871⟩,Z2780⟩,⟨⟨(R u76 Z187 76),(R (R Z4046 u8 8) u72 72),(R u76 Z187 76),(R u76 Z187 76)⟩,⟨Z1347,Z5998,Z1347,Z1347⟩,⟨Z2179,(R (R Z7378 u44 44) u108 108),Z2179,Z2179⟩,(R u60 Z3003 60)⟩,⟨⟨(R Z534 u12 12),(R (R Z4775 u8 8) u72 72),(R Z534 u12 12),(R Z534 u12 12)⟩,⟨(R u93 Z1487 93),Z6412,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R Z2381 u78 78),Z7718,(R Z2381 u78 78),(R Z2381 u78 78)⟩,(R u120 Z3304 120)⟩,⟨⟨Z929,(R (R Z4862 u8 8) u72 72),Z929,Z929⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6658,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u113 Z2555 113),Z3575⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3880,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1170 u24 24),Z5388,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z1957,(R (R Z7018 u44 44) u108 108),Z1957,Z1957⟩,(R u120 (R u88 Z2870 88) 120)⟩,⟨⟨(R u14 Z267 14),Z4256,(R u14 Z267 14),(R u14 Z267 14)⟩,⟨Z1376,Z6068,Z1376,Z1376⟩,⟨Z2229,Z7519,Z2229,Z2229⟩,(R Z3048 u124 124)⟩,⟨⟨Z555,(R (R Z4798 u8 8) u72 72),Z555,Z555⟩,⟨(R u29 (R u14 Z1503 14) 29),Z6512,(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨(R u109 Z2421 109),Z7754,(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3335⟩,⟨⟨Z971,(R (R Z4896 u8 8) u72 72),Z971,Z971⟩,⟨Z1752,(R (R Z6799 u44 44) u108 108),Z1752,Z1752⟩,(R u113 Z2603 113),Z3635⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z3996 u8 8) u72 72),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u120 (R u88 Z1240 88) 120),Z5541,(R u120 (R u88 Z1240 88) 120),(R u120 (R u88 Z1240 88) 120)⟩,⟨(R u39 Z1993 39),(R Z7151 u64 64),(R u39 Z1993 39),(R u39 Z1993 39)⟩,(R u120 Z2887 120)⟩,⟨⟨(R Z347 u72 72),Z4462,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1409,Z6148,Z1409,Z1409⟩,⟨(R u109 Z2313 109),Z7580,(R u109 Z2313 109),(R u109 Z2313 109)⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z4817 u8 8) u72 72),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1555 29),Z6564,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2505 49),(R (R Z7799 u44 44) u108 108),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3427⟩,⟨⟨Z1004,Z5223,Z1004,Z1004⟩,⟨(R Z1812 u103 103),(R (R Z6841 u44 44) u108 108),(R Z1812 u103 103),(R Z1812 u103 103)⟩,(R u120 Z2667 120),Z3706⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4015 u8 8) u72 72),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1309,Z5736,Z1309,Z1309⟩,⟨Z2083,(R Z7271 u64 64),Z2083,Z2083⟩,Z2964⟩,⟨⟨(R u14 Z476 14),Z4614,(R u14 Z476 14),(R u14 Z476 14)⟩,⟨Z1441,Z6358,Z1441,Z1441⟩,⟨(R u45 Z2330 45),Z7620,(R u45 Z2330 45),(R u45 Z2330 45)⟩,(R Z3233 u64 64)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4839 u8 8) u72 72),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1595 93),Z6608,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨Z2522,(R (R Z7823 u44 44) u108 108),Z2522,Z2522⟩,Z3491⟩,⟨⟨(R u88 Z1033 88),Z5278,(R u88 Z1033 88),(R u88 Z1033 88)⟩,⟨(R Z1839 u44 44),(R Z6882 u64 64),(R Z1839 u44 44),(R Z1839 u44 44)⟩,(R Z2758 u56 56),Z3761⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3861,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u88 Z1124 88),Z5362,(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨(R u109 Z1917 109),Z6987,(R u109 Z1917 109),(R u109 Z1917 109)⟩,(R u39 Z2807 39)⟩,⟨⟨(R u1 Z207 1),Z4198,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1354,(R (R Z6004 u44 44) u108 108),Z1354,Z1354⟩,⟨(R Z2184 u108 108),(R (R (R Z7382 u44 44) u64 64) u108 108),(R Z2184 u108 108),(R Z2184 u108 108)⟩,(R u60 Z3009 60)⟩,⟨⟨(R u76 Z539 76),(R (R Z4782 u8 8) u72 72),(R u76 Z539 76),(R u76 Z539 76)⟩,⟨(R u93 Z1491 93),Z6426,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2385 45),Z7733,(R u45 Z2385 45),(R u45 Z2385 45)⟩,(R Z3313 u124 124)⟩,⟨⟨Z933,(R (R Z4869 u8 8) u72 72),Z933,Z933⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6672 u64 64),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,Z2574,Z3595⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3885,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u88 Z1179 88),Z5425,(R u88 Z1179 88),(R u88 Z1179 88)⟩,⟨Z1968,Z7023,Z1968,Z1968⟩,(R u120 (R u88 Z2875 88) 120)⟩,⟨⟨(R (R Z294 u72 72) u78 78),Z4288,(R (R Z294 u72 72) u78 78),(R (R Z294 u72 72) u78 78)⟩,⟨Z1383,Z6084,Z1383,Z1383⟩,⟨Z2235,(R (R Z7539 u44 44) u108 108),Z2235,Z2235⟩,(R u60 Z3054 60)⟩,⟨⟨Z564,(R (R Z4802 u8 8) u72 72),Z564,Z564⟩,⟨(R u29 Z1507 29),Z6524,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R (R Z2457 u16 16) u44 44),(R (R Z7769 u44 44) u108 108),(R (R Z2457 u16 16) u44 44),(R (R Z2457 u16 16) u44 44)⟩,Z3351⟩,⟨⟨Z984,Z5194,Z984,Z984⟩,⟨Z1758,(R Z6805 u64 64),Z1758,Z1758⟩,(R u113 Z2613 113),Z3644⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z4002 u8 8) u72 72),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1254,Z5599,Z1254,Z1254⟩,⟨(R u39 Z2001 39),(R (R Z7155 u44 44) u108 108),(R u39 Z2001 39),(R u39 Z2001 39)⟩,(R u113 Z2921 113)⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z4492,(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,⟨Z1413,(R Z6168 u64 64),Z1413,Z1413⟩,⟨(R u109 Z2317 109),Z7586,(R u109 Z2317 109),(R u109 Z2317 109)⟩,(R Z3180 u64 64)⟩,⟨⟨(R u14 (R Z696 u13 13) 14),(R (R Z4824 u8 8) u72 72),(R u14 (R Z696 u13 13) 14),(R u14 (R Z696 u13 13) 14)⟩,⟨(R u29 Z1565 29),(R (R Z6574 u44 44) u108 108),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2509 113),Z7803,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3454⟩,⟨⟨(R u88 Z1016 88),Z5229,(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨(R Z1817 u103 103),(R (R Z6856 u44 44) u108 108),(R Z1817 u103 103),(R Z1817 u103 103)⟩,(R u49 Z2694 49),Z3715⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4023 u8 8) u72 72),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1323,Z5800,Z1323,Z1323⟩,⟨(R u109 Z2115 109),(R (R Z7275 u44 44) u108 108),(R u109 Z2115 109),(R u109 Z2115 109)⟩,Z2982⟩,⟨⟨(R u76 Z488 76),Z4686,(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R u76 Z1451 76),Z6368,(R u76 Z1451 76),(R u76 Z1451 76)⟩,⟨(R u45 Z2334 45),Z7692,(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3242⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4844 u8 8) u72 72),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R (R Z1628 u24 24) u64 64),(R (R Z6632 u44 44) u108 108),(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u49 Z2527 49),(R (R Z7828 u44 44) u108 108),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3503⟩,⟨⟨(R u29 Z1051 29),Z5315,(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z1850,(R (R Z6910 u44 44) u108 108),Z1850,Z1850⟩,(R u120 Z2764 120),Z3765⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3868,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u88 Z1135 88),Z5371,(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨Z1936,(R (R Z7002 u44 44) u108 108),Z1936,Z1936⟩,(R u120 Z2818 120)⟩,⟨⟨(R u65 Z232 65),Z4217,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1358,Z6014,Z1358,Z1358⟩,⟨(R Z2188 u108 108),(R (R Z7494 u44 44) u108 108),(R Z2188 u108 108),(R Z2188 u108 108)⟩,Z3038⟩,⟨⟨(R u76 Z544 76),(R (R Z4786 u8 8) u72 72),(R u76 Z544 76),(R u76 Z544 76)⟩,⟨(R u93 Z1495 93),Z6444,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2395 45),Z7743,(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3320⟩,⟨⟨Z953,(R (R Z4875 u8 8) u72 72),Z953,Z953⟩,⟨Z1723,Z6696,Z1723,Z1723⟩,(R u49 Z2578 49),Z3615⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z3984 u8 8) u72 72),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1186,Z5454,Z1186,Z1186⟩,⟨Z1973,(R (R Z7046 u44 44) u108 108),Z1973,Z1973⟩,(R u120 (R u88 Z2879 88) 120)⟩,⟨⟨(R Z298 u78 78),Z4332,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1393,Z6120,Z1393,Z1393⟩,⟨(R Z2239 u108 108),(R (R Z7549 u44 44) u108 108),(R Z2239 u108 108),(R Z2239 u108 108)⟩,(R (R u60 (R Z3075 u44 44) 60) u64 64)⟩,⟨⟨(R u80 (R u76 Z597 76) 80),(R (R Z4807 u8 8) u72 72),(R u80 (R u76 Z597 76) 80),(R u80 (R u76 Z597 76) 80)⟩,⟨(R u93 Z1527 93),Z6538,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R (R (R Z2461 u16 16) u44 44) u64 64),(R (R Z7776 u44 44) u108 108),(R (R (R Z2461 u16 16) u44 44) u64 64),(R (R (R Z2461 u16 16) u44 44) u64 64)⟩,Z3359⟩,⟨⟨Z989,Z5207,Z989,Z989⟩,⟨Z1762,Z6812,Z1762,Z1762⟩,(R u113 Z2617 113),Z3656⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4007 u8 8) u72 72),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u93 Z1281 93),Z5653,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u39 Z2035 39),(R (R Z7181 u44 44) u108 108),(R u39 Z2035 39),(R u39 Z2035 39)⟩,Z2942⟩,⟨⟨(R u1 Z415 1),Z4548,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u60 Z1420 60),(R (R Z6208 u44 44) u108 108),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u109 Z2321 109),(R (R Z7605 u44 44) u108 108),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3202⟩,⟨⟨(R u80 Z755 80),(R (R Z4828 u8 8) u72 72),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u29 Z1569 29),Z6588,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2513 113),(R Z7814 u64 64),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3460⟩,⟨⟨(R u88 Z1022 88),Z5249,(R u88 Z1022 88),(R u88 Z1022 88)⟩,⟨Z1822,(R (R Z6863 u44 44) u108 108),Z1822,Z1822⟩,(R u113 Z2719 113),Z3733⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u12 12),(R (R Z4027 u8 8) u72 72),(R (R Z162 u8 8) u12 12),(R (R Z162 u8 8) u12 12)⟩,⟨Z1333,Z5968,Z1333,Z1333⟩,⟨(R u109 Z2128 109),(R (R Z7313 u44 44) u108 108),(R u109 Z2128 109),(R u109 Z2128 109)⟩,Z2992⟩,⟨⟨(R u76 Z500 76),Z4732,(R u76 Z500 76),(R u76 Z500 76)⟩,⟨(R u29 Z1473 29),Z6380,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 (R u14 Z2338 14) 45),Z7707,(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,Z3261⟩,⟨⟨Z894,(R (R Z4850 u8 8) u72 72),Z894,Z894⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R Z6642 u44 44) u108 108),(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨(R u49 Z2531 49),Z7834,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3527⟩,⟨⟨(R u93 Z1077 93),Z5330,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1860,(R (R Z6952 u44 44) u108 108),Z1860,Z1860⟩,(R u120 Z2771 120),Z3793⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3813,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1095,Z5342,Z1095,Z1095⟩,⟨(R Z1868 u108 108),Z6963,(R Z1868 u108 108),(R Z1868 u108 108)⟩,(R u120 Z2776 120)⟩,⟨⟨(R u76 Z176 76),(R (R Z4042 u8 8) u72 72),(R u76 Z176 76),(R u76 Z176 76)⟩,⟨Z1343,Z5986,Z1343,Z1343⟩,⟨(R Z2159 u44 44),(R (R Z7370 u44 44) u108 108),(R Z2159 u44 44),(R Z2159 u44 44)⟩,Z2997⟩,⟨⟨Z531,(R (R Z4772 u8 8) u72 72),Z531,Z531⟩,⟨(R u93 Z1484 93),(R Z6398 u64 64),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2360 109),(R (R Z7715 u44 44) u108 108),(R u109 Z2360 109),(R u109 Z2360 109)⟩,(R u120 Z3298 120)⟩,⟨⟨Z923,(R (R Z4858 u8 8) u72 72),Z923,Z923⟩,⟨(R u80 Z1651 80),(R (R (R Z6651 u44 44) u64 64) u108 108),(R u80 Z1651 80),(R u80 Z1651 80)⟩,(R u113 Z2552 113),Z3561⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3877,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1161,Z5381,Z1161,Z1161⟩,⟨Z1948,(R Z7015 u64 64),Z1948,Z1948⟩,(R Z2839 u103 103)⟩,⟨⟨(R u14 Z255 14),Z4248,(R u14 Z255 14),(R u14 Z255 14)⟩,⟨Z1369,Z6052,Z1369,Z1369⟩,⟨(R Z2210 u44 44),(R (R Z7515 u44 44) u108 108),(R Z2210 u44 44),(R Z2210 u44 44)⟩,Z3045⟩,⟨⟨Z550,(R (R Z4792 u8 8) u72 72),Z550,Z550⟩,⟨Z1500,(R (R Z6506 u44 44) u108 108),Z1500,Z1500⟩,⟨(R u109 Z2411 109),(R (R Z7751 u44 44) u108 108),(R u109 Z2411 109),(R u109 Z2411 109)⟩,Z3328⟩,⟨⟨Z962,(R (R Z4889 u8 8) u72 72),Z962,Z962⟩,⟨Z1749,Z6743,Z1749,Z1749⟩,(R u49 Z2590 49),Z3620⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z3992 u8 8) u72 72),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u120 (R u88 Z1234 88) 120),Z5525,(R u120 (R u88 Z1234 88) 120),(R u120 (R u88 Z1234 88) 120)⟩,⟨(R u39 Z1984 39),(R (R Z7130 u44 44) u108 108),(R u39 Z1984 39),(R u39 Z1984 39)⟩,(R u120 (R u88 Z2884 88) 120)⟩,⟨⟨(R u39 Z320 39),Z4442,(R u39 Z320 39),(R u39 Z320 39)⟩,⟨Z1406,Z6140,Z1406,Z1406⟩,⟨(R u45 Z2302 45),(R Z7556 u64 64),(R u45 Z2302 45),(R u45 Z2302 45)⟩,(R u45 (R u29 Z3121 29) 45)⟩,⟨⟨(R u80 (R u76 Z608 76) 80),(R (R Z4814 u8 8) u72 72),(R u80 (R u76 Z608 76) 80),(R u80 (R u76 Z608 76) 80)⟩,⟨(R Z1552 u78 78),Z6552,(R Z1552 u78 78),(R Z1552 u78 78)⟩,⟨(R u80 Z2481 80),(R (R (R Z7781 u44 44) u64 64) u108 108),(R u80 Z2481 80),(R u80 Z2481 80)⟩,Z3420⟩,⟨⟨Z998,Z5216,Z998,Z998⟩,⟨Z1799,Z6834,Z1799,Z1799⟩,(R u120 Z2660 120),Z3684⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4012 u8 8) u72 72),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u93 Z1299 93),Z5716,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u120 Z2070 120),(R (R Z7258 u44 44) u108 108),(R u120 Z2070 120),(R u120 Z2070 120)⟩,(R u60 Z2958 60)⟩,⟨⟨Z459,Z4587,Z459,Z459⟩,⟨(R u60 Z1431 60),(R (R Z6268 u44 44) u108 108),(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R u109 Z2326 109),(R (R Z7616 u44 44) u108 108),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3209⟩,⟨⟨(R u80 (R u76 Z822 76) 80),(R (R Z4836 u8 8) u72 72),(R u80 (R u76 Z822 76) 80),(R u80 (R u76 Z822 76) 80)⟩,⟨(R u93 Z1592 93),(R (R Z6603 u44 44) u108 108),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2518 113),(R (R Z7820 u44 44) u108 108),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3467⟩,⟨⟨Z1030,Z5266,Z1030,Z1030⟩,⟨Z1831,(R Z6873 u64 64),Z1831,Z1831⟩,Z2752,Z3758⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3830,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1117 u24 24),Z5353,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨(R u45 (R u39 Z1873 39) 45),Z6984,(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,Z2785⟩,⟨⟨(R Z190 u72 72),(R (R Z4047 u8 8) u72 72),(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1348,Z6000,Z1348,Z1348⟩,⟨Z2180,(R (R Z7379 u44 44) u108 108),Z2180,Z2180⟩,(R u60 Z3005 60)⟩,⟨⟨(R Z535 u12 12),(R (R Z4777 u8 8) u72 72),(R Z535 u12 12),(R Z535 u12 12)⟩,⟨(R u93 Z1488 93),Z6416,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨Z2382,Z7720,Z2382,Z2382⟩,(R u120 Z3305 120)⟩,⟨⟨Z930,(R (R Z4863 u8 8) u72 72),Z930,Z930⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6660,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u113 Z2556 113),Z3585⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3881,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1172 u24 24),Z5389,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1962,(R (R Z7019 u44 44) u108 108),Z1962,Z1962⟩,(R u120 Z2871 120)⟩,⟨⟨(R Z270 u8 8),Z4274,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1378,(R (R Z6074 u44 44) u108 108),Z1378,Z1378⟩,⟨Z2230,(R Z7521 u64 64),Z2230,Z2230⟩,(R Z3049 u124 124)⟩,⟨⟨Z556,(R (R Z4799 u8 8) u72 72),Z556,Z556⟩,⟨(R u29 Z1504 29),Z6516,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2424 109),(R Z7762 u64 64),(R u109 Z2424 109),(R u109 Z2424 109)⟩,Z3337⟩,⟨⟨Z979,(R (R Z4897 u8 8) u72 72),Z979,Z979⟩,⟨Z1753,Z6800,Z1753,Z1753⟩,(R u113 Z2604 113),Z3639⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z3998 u8 8) u72 72),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u120 (R u88 Z1242 88) 120),Z5550,(R u120 (R u88 Z1242 88) 120),(R u120 (R u88 Z1242 88) 120)⟩,⟨(R u39 Z1996 39),(R (R Z7152 u44 44) u108 108),(R u39 Z1996 39),(R u39 Z1996 39)⟩,(R u49 Z2895 49)⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z4464,(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨Z1410,Z6154,Z1410,Z1410⟩,⟨(R u109 Z2314 109),(R (R Z7581 u44 44) u108 108),(R u109 Z2314 109),(R u109 Z2314 109)⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4819 u8 8) u72 72),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1556 29),(R Z6566 u64 64),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2506 113),(R (R Z7800 u44 44) u108 108),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3428⟩,⟨⟨Z1005,Z5224,Z1005,Z1005⟩,⟨(R Z1813 u103 103),Z6843,(R Z1813 u103 103),(R Z1813 u103 103)⟩,(R u120 Z2673 120),Z3707⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4016 u8 8) u72 72),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1317,Z5759,Z1317,Z1317⟩,⟨(R u45 Z2084 45),(R (R Z7272 u44 44) u108 108),(R u45 Z2084 45),(R u45 Z2084 45)⟩,Z2965⟩,⟨⟨(R u14 Z477 14),Z4620,(R u14 Z477 14),(R u14 Z477 14)⟩,⟨(R u76 Z1442 76),Z6359,(R u76 Z1442 76),(R u76 Z1442 76)⟩,⟨(R u45 Z2331 45),(R Z7622 u64 64),(R u45 Z2331 45),(R u45 Z2331 45)⟩,(R Z3234 u64 64)⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z4840 u8 8) u72 72),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1604,Z6616,Z1604,Z1604⟩,⟨(R u49 Z2523 49),(R (R Z7825 u44 44) u108 108),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3495⟩,⟨⟨(R u88 Z1034 88),Z5283,(R u88 Z1034 88),(R u88 Z1034 88)⟩,⟨Z1845,Z6887,Z1845,Z1845⟩,(R Z2760 u56 56),Z3762⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3863,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u88 Z1132 88),Z5363,(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨(R Z1920 u103 103),(R Z6991 u64 64),(R Z1920 u103 103),(R Z1920 u103 103)⟩,(R Z2809 u56 56)⟩,⟨⟨(R u65 Z221 65),Z4199,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1355,Z6006,Z1355,Z1355⟩,⟨(R Z2185 u108 108),Z7389,(R Z2185 u108 108),(R Z2185 u108 108)⟩,Z3012⟩,⟨⟨(R u76 Z541 76),(R (R Z4783 u8 8) u72 72),(R u76 Z541 76),(R u76 Z541 76)⟩,⟨(R u93 Z1492 93),Z6428,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2386 45),(R (R Z7734 u44 44) u108 108),(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3317⟩,⟨⟨Z934,(R (R Z4870 u8 8) u72 72),Z934,Z934⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6676,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,Z2575,Z3596⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3886,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u88 Z1180 88),Z5432,(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨Z1969,Z7024,Z1969,Z1969⟩,(R u120 (R u88 Z2876 88) 120)⟩,⟨⟨(R (R Z295 u72 72) u78 78),Z4308,(R (R Z295 u72 72) u78 78),(R (R Z295 u72 72) u78 78)⟩,⟨Z1384,Z6092,Z1384,Z1384⟩,⟨(R Z2236 u108 108),(R (R Z7546 u44 44) u108 108),(R Z2236 u108 108),(R Z2236 u108 108)⟩,(R u60 Z3056 60)⟩,⟨⟨(R u80 (R u76 Z592 76) 80),(R (R Z4803 u8 8) u72 72),(R u80 (R u76 Z592 76) 80),(R u80 (R u76 Z592 76) 80)⟩,⟨(R u29 (R u14 Z1508 14) 29),(R Z6530 u64 64),(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨(R (R (R Z2458 u16 16) u44 44) u64 64),Z7770,(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R (R Z2458 u16 16) u44 44) u64 64)⟩,Z3352⟩,⟨⟨Z985,Z5196,Z985,Z985⟩,⟨Z1759,Z6807,Z1759,Z1759⟩,(R u113 Z2614 113),Z3647⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4004 u8 8) u72 72),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u29 Z1255 29),Z5601,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2030,(R (R Z7156 u44 44) u108 108),Z2030,Z2030⟩,(R u113 Z2927 113)⟩,⟨⟨(R Z352 u103 103),Z4506,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1414,Z6180,Z1414,Z1414⟩,⟨(R u109 Z2318 109),(R Z7587 u64 64),(R u109 Z2318 109),(R u109 Z2318 109)⟩,(R Z3181 u64 64)⟩,⟨⟨Z724,(R (R Z4825 u8 8) u72 72),Z724,Z724⟩,⟨(R u29 Z1566 29),(R (R Z6576 u44 44) u108 108),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2510 113),Z7805,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3455⟩,⟨⟨Z1018,Z5233,Z1018,Z1018⟩,⟨Z1818,Z6857,Z1818,Z1818⟩,(R u113 Z2708 113),Z3716⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4024 u8 8) u72 72),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1327,Z5956,Z1327,Z1327⟩,⟨(R u109 Z2116 109),(R (R Z7276 u44 44) u108 108),(R u109 Z2116 109),(R u109 Z2116 109)⟩,Z2989⟩,⟨⟨(R u76 Z489 76),Z4688,(R u76 Z489 76),(R u76 Z489 76)⟩,⟨(R u76 Z1453 76),(R (R Z6374 u44 44) u108 108),(R u76 Z1453 76),(R u76 Z1453 76)⟩,⟨(R u45 Z2335 45),(R (R Z7698 u44 44) u108 108),(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3258⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4847 u8 8) u72 72),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R (R Z1629 u16 16) u64 64),(R (R Z6634 u44 44) u108 108),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u49 Z2528 49),(R (R Z7830 u44 44) u108 108),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3505⟩,⟨⟨(R u29 Z1057 29),Z5316,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1851,(R (R Z6925 u44 44) u108 108),Z1851,Z1851⟩,Z2768,Z3767⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3873,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1140,Z5372,Z1140,Z1140⟩,⟨Z1937,Z7003,Z1937,Z1937⟩,(R u120 Z2820 120)⟩,⟨⟨(R u65 Z233 65),Z4220,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1359,Z6016,Z1359,Z1359⟩,⟨Z2189,Z7495,Z2189,Z2189⟩,Z3041⟩,⟨⟨(R u76 Z545 76),(R (R Z4787 u8 8) u72 72),(R u76 Z545 76),(R u76 Z545 76)⟩,⟨(R u93 Z1496 93),(R Z6448 u64 64),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 (R u39 Z2396 39) 45),(R Z7747 u64 64),(R u45 (R u39 Z2396 39) 45),(R u45 (R u39 Z2396 39) 45)⟩,Z3323⟩,⟨⟨Z954,(R (R Z4883 u8 8) u72 72),Z954,Z954⟩,⟨Z1733,(R Z6700 u64 64),Z1733,Z1733⟩,(R u49 Z2579 49),Z3616⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z3986 u8 8) u72 72),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1193,Z5462,Z1193,Z1193⟩,⟨Z1974,(R (R Z7061 u44 44) u108 108),Z1974,Z1974⟩,(R u120 Z2880 120)⟩,⟨⟨(R (R Z299 u72 72) u78 78),Z4362,(R (R Z299 u72 72) u78 78),(R (R Z299 u72 72) u78 78)⟩,⟨Z1395,Z6126,Z1395,Z1395⟩,⟨(R Z2240 u108 108),(R (R (R Z7551 u44 44) u64 64) u108 108),(R Z2240 u108 108),(R Z2240 u108 108)⟩,(R (R u60 (R Z3077 u44 44) 60) u64 64)⟩,⟨⟨(R u76 Z599 76),(R (R Z4808 u8 8) u72 72),(R u76 Z599 76),(R u76 Z599 76)⟩,⟨(R u93 Z1530 93),Z6540,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u80 Z2470 80),(R (R Z7777 u44 44) u108 108),(R u80 Z2470 80),(R u80 Z2470 80)⟩,Z3372⟩,⟨⟨Z991,Z5210,Z991,Z991⟩,⟨Z1763,Z6815,Z1763,Z1763⟩,Z2626,Z3672⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z4008 u8 8) u72 72),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u93 Z1286 93),Z5671,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2041,(R (R Z7220 u44 44) u108 108),Z2041,Z2041⟩,Z2946⟩,⟨⟨(R u1 Z420 1),Z4553,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u60 Z1422 60),Z6224,(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨(R u109 Z2322 109),Z7606,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3205⟩,⟨⟨(R u80 Z758 80),(R (R Z4829 u8 8) u72 72),(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u93 Z1580 93),Z6592,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2514 113),Z7815,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3462⟩,⟨⟨(R u88 Z1026 88),Z5257,(R u88 Z1026 88),(R u88 Z1026 88)⟩,⟨Z1824,(R (R Z6864 u44 44) u108 108),Z1824,Z1824⟩,(R u113 Z2726 113),Z3735⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u12 12),(R (R Z4029 u8 8) u72 72),(R (R Z163 u8 8) u12 12),(R (R Z163 u8 8) u12 12)⟩,⟨Z1335,Z5974,Z1335,Z1335⟩,⟨Z2133,(R (R Z7325 u44 44) u108 108),Z2133,Z2133⟩,(R Z2993 u124 124)⟩,⟨⟨(R u76 Z501 76),(R (R Z4768 u8 8) u72 72),(R u76 Z501 76),(R u76 Z501 76)⟩,⟨(R u29 Z1474 29),Z6384,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 (R u14 Z2339 14) 45),Z7709,(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,Z3263⟩,⟨⟨Z905,(R (R Z4852 u8 8) u72 72),Z905,Z905⟩,⟨(R u88 (R u80 Z1640 80) 88),(R (R Z6644 u44 44) u108 108),(R u88 (R u80 Z1640 80) 88),(R u88 (R u80 Z1640 80) 88)⟩,⟨(R u49 Z2532 49),Z7837,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3531⟩,⟨⟨(R u93 Z1082 93),Z5333,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1863,Z6955,Z1863,Z1863⟩,(R u120 Z2772 120),Z3794⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3816,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1101,Z5345,Z1101,Z1101⟩,⟨(R Z1869 u108 108),Z6967,(R Z1869 u108 108),(R Z1869 u108 108)⟩,Z2777⟩,⟨⟨(R u76 Z181 76),(R (R Z4043 u8 8) u72 72),(R u76 Z181 76),(R u76 Z181 76)⟩,⟨Z1344,Z5992,Z1344,Z1344⟩,⟨Z2170,(R Z7376 u64 64),Z2170,Z2170⟩,(R Z2998 u124 124)⟩,⟨⟨Z532,(R (R Z4773 u8 8) u72 72),Z532,Z532⟩,⟨(R u93 Z1485 93),Z6406,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2361 109),(R (R Z7716 u44 44) u108 108),(R u109 Z2361 109),(R u109 Z2361 109)⟩,(R u120 Z3299 120)⟩,⟨⟨Z926,(R (R Z4859 u8 8) u72 72),Z926,Z926⟩,⟨(R u88 (R u80 Z1652 80) 88),(R (R (R Z6652 u44 44) u64 64) u108 108),(R u88 (R u80 Z1652 80) 88),(R u88 (R u80 Z1652 80) 88)⟩,(R u113 Z2553 113),Z3566⟩⟩,⟨⟨⟨Z35,Z3878,Z35,Z35⟩,⟨Z1167,Z5383,Z1167,Z1167⟩,⟨Z1951,(R (R Z7016 u44 44) u108 108),Z1951,Z1951⟩,(R u120 Z2867 120)⟩,⟨⟨(R u14 Z264 14),Z4250,(R u14 Z264 14),(R u14 Z264 14)⟩,⟨Z1370,Z6060,Z1370,Z1370⟩,⟨(R Z2212 u44 44),Z7516,(R Z2212 u44 44),(R Z2212 u44 44)⟩,(R Z3046 u124 124)⟩,⟨⟨Z551,(R (R Z4794 u8 8) u72 72),Z551,Z551⟩,⟨(R u29 Z1501 29),(R (R Z6508 u44 44) u108 108),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2412 109),(R (R Z7752 u44 44) u108 108),(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3331⟩,⟨⟨Z967,(R (R Z4892 u8 8) u72 72),Z967,Z967⟩,⟨Z1750,Z6793,Z1750,Z1750⟩,(R u49 Z2591 49),Z3632⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z3994 u8 8) u72 72),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u120 (R u88 Z1236 88) 120),Z5531,(R u120 (R u88 Z1236 88) 120),(R u120 (R u88 Z1236 88) 120)⟩,⟨(R u39 Z1987 39),(R (R Z7138 u44 44) u108 108),(R u39 Z1987 39),(R u39 Z1987 39)⟩,(R u120 (R u88 Z2885 88) 120)⟩,⟨⟨Z340,Z4444,Z340,Z340⟩,⟨Z1407,(R (R Z6142 u44 44) u108 108),Z1407,Z1407⟩,⟨(R u45 Z2306 45),Z7561,(R u45 Z2306 45),(R u45 Z2306 45)⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨(R (R u76 Z615 76) u108 108),(R (R Z4815 u8 8) u72 72),(R (R u76 Z615 76) u108 108),(R (R u76 Z615 76) u108 108)⟩,⟨Z1553,Z6556,Z1553,Z1553⟩,⟨(R Z2482 u108 108),(R (R Z7797 u44 44) u108 108),(R Z2482 u108 108),(R Z2482 u108 108)⟩,Z3422⟩,⟨⟨Z999,Z5220,Z999,Z999⟩,⟨Z1800,(R Z6838 u64 64),Z1800,Z1800⟩,(R u120 Z2661 120),Z3688⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4013 u8 8) u72 72),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1304,Z5718,Z1304,Z1304⟩,⟨(R u120 Z2073 120),(R (R Z7265 u44 44) u108 108),(R u120 Z2073 120),(R u120 Z2073 120)⟩,(R u60 Z2959 60)⟩,⟨⟨(R u14 Z465 14),Z4593,(R u14 Z465 14),(R u14 Z465 14)⟩,⟨(R Z1434 u12 12),Z6350,(R Z1434 u12 12),(R Z1434 u12 12)⟩,⟨(R u109 Z2328 109),(R (R (R Z7617 u44 44) u64 64) u108 108),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3211⟩,⟨⟨(R u80 (R (R Z827 u72 72) u78 78) 80),(R (R Z4837 u8 8) u72 72),(R u80 (R (R Z827 u72 72) u78 78) 80),(R u80 (R (R Z827 u72 72) u78 78) 80)⟩,⟨(R u93 Z1593 93),(R (R Z6604 u44 44) u108 108),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2519 113),(R (R Z7821 u44 44) u108 108),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3488⟩,⟨⟨Z1031,Z5267,Z1031,Z1031⟩,⟨Z1834,Z6874,Z1834,Z1834⟩,Z2754,Z3759⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3854,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1119 u24 24),Z5354,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨(R u109 Z1905 109),(R (R Z6985 u44 44) u108 108),(R u109 Z1905 109),(R u109 Z1905 109)⟩,Z2787⟩,⟨⟨Z194,(R (R Z4048 u8 8) u72 72),Z194,Z194⟩,⟨Z1352,(R (R Z6002 u44 44) u108 108),Z1352,Z1352⟩,⟨Z2182,(R (R Z7380 u44 44) u108 108),Z2182,Z2182⟩,(R u60 Z3006 60)⟩,⟨⟨(R Z536 u12 12),(R (R Z4778 u8 8) u72 72),(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u93 Z1489 93),(R (R Z6422 u44 44) u108 108),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2383 45),(R Z7722 u64 64),(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3306⟩,⟨⟨Z931,(R (R Z4866 u8 8) u72 72),Z931,Z931⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6664,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u113 Z2557 113),Z3589⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3882,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u88 Z1175 88),Z5401,(R u88 Z1175 88),(R u88 Z1175 88)⟩,⟨Z1963,(R (R Z7020 u44 44) u108 108),Z1963,Z1963⟩,(R u120 (R u88 Z2873 88) 120)⟩,⟨⟨Z283,Z4276,Z283,Z283⟩,⟨Z1380,(R (R Z6076 u44 44) u108 108),Z1380,Z1380⟩,⟨Z2231,(R (R Z7524 u44 44) u108 108),Z2231,Z2231⟩,(R Z3050 u124 124)⟩,⟨⟨Z557,(R (R Z4800 u8 8) u72 72),Z557,Z557⟩,⟨(R u29 Z1505 29),Z6518,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨Z2435,Z7763,Z2435,Z2435⟩,Z3339⟩,⟨⟨Z980,(R (R Z4903 u8 8) u72 72),Z980,Z980⟩,⟨Z1755,Z6801,Z1755,Z1755⟩,(R u113 Z2605 113),Z3641⟩⟩,⟨⟨⟨Z87,(R (R Z3999 u8 8) u72 72),Z87,Z87⟩,⟨(R u120 (R u88 Z1245 88) 120),Z5553,(R u120 (R u88 Z1245 88) 120),(R u120 (R u88 Z1245 88) 120)⟩,⟨(R u39 Z1998 39),(R (R Z7153 u44 44) u108 108),(R u39 Z1998 39),(R u39 Z1998 39)⟩,(R u49 Z2902 49)⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z4474,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1411,Z6156,Z1411,Z1411⟩,⟨(R u109 Z2315 109),Z7582,(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3158⟩,⟨⟨(R (R u14 (R Z694 u13 13) 14) u16 16),(R (R Z4820 u8 8) u72 72),(R (R u14 (R Z694 u13 13) 14) u16 16),(R (R u14 (R Z694 u13 13) 14) u16 16)⟩,⟨(R u29 Z1557 29),(R Z6568 u64 64),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2507 113),(R (R Z7801 u44 44) u108 108),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3451⟩,⟨⟨Z1009,Z5226,Z1009,Z1009⟩,⟨(R Z1814 u103 103),Z6848,(R Z1814 u103 103),(R Z1814 u103 103)⟩,(R Z2678 u124 124),Z3708⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4021 u8 8) u72 72),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1321,Z5760,Z1321,Z1321⟩,⟨Z2107,(R (R Z7273 u44 44) u108 108),Z2107,Z2107⟩,Z2978⟩,⟨⟨(R u14 Z478 14),Z4666,(R u14 Z478 14),(R u14 Z478 14)⟩,⟨(R u76 Z1445 76),Z6360,(R u76 Z1445 76),(R u76 Z1445 76)⟩,⟨(R u45 Z2332 45),Z7689,(R u45 Z2332 45),(R u45 Z2332 45)⟩,(R Z3235 u64 64)⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z4842 u8 8) u72 72),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1606,Z6620,Z1606,Z1606⟩,⟨(R u49 Z2525 49),(R (R (R Z7826 u44 44) u64 64) u108 108),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3498⟩,⟨⟨Z1039,Z5284,Z1039,Z1039⟩,⟨Z1847,Z6888,Z1847,Z1847⟩,(R u120 Z2762 120),Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3864,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u88 Z1133 88),Z5364,(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨Z1924,(R (R Z6994 u44 44) u108 108),Z1924,Z1924⟩,(R u120 Z2815 120)⟩,⟨⟨(R u65 Z226 65),Z4202,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1356,Z6008,Z1356,Z1356⟩,⟨(R Z2186 u108 108),(R Z7396 u64 64),(R Z2186 u108 108),(R Z2186 u108 108)⟩,Z3018⟩,⟨⟨(R u76 Z542 76),(R (R Z4784 u8 8) u72 72),(R u76 Z542 76),(R u76 Z542 76)⟩,⟨(R u93 Z1493 93),Z6432,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 (R u39 Z2393 39) 45),(R (R Z7741 u44 44) u108 108),(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩,Z3318⟩,⟨⟨Z936,(R (R Z4871 u8 8) u72 72),Z936,Z936⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6680,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u49 Z2576 49),Z3613⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z3982 u8 8) u72 72),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u88 Z1181 88),Z5441,(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨Z1971,Z7028,Z1971,Z1971⟩,(R u120 Z2877 120)⟩,⟨⟨(R Z296 u72 72),Z4316,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1385,Z6096,Z1385,Z1385⟩,⟨(R Z2237 u108 108),(R (R Z7547 u44 44) u108 108),(R Z2237 u108 108),(R Z2237 u108 108)⟩,(R u60 Z3061 60)⟩,⟨⟨(R u76 Z593 76),(R (R Z4804 u8 8) u72 72),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u29 Z1509 29),(R Z6532 u64 64),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R (R Z2459 u16 16) u64 64),Z7771,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3355⟩,⟨⟨Z986,Z5197,Z986,Z986⟩,⟨Z1760,Z6810,Z1760,Z1760⟩,(R u113 Z2615 113),Z3649⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4005 u8 8) u72 72),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u29 Z1266 29),Z5606,(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨(R u39 Z2031 39),(R (R (R Z7157 u44 44) u64 64) u108 108),(R u39 Z2031 39),(R u39 Z2031 39)⟩,(R u113 Z2933 113)⟩,⟨⟨(R u1 Z408 1),Z4508,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u60 Z1417 60),Z6192,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u109 Z2319 109),(R (R Z7590 u44 44) u108 108),(R u109 Z2319 109),(R u109 Z2319 109)⟩,(R Z3182 u64 64)⟩,⟨⟨(R (R Z747 u13 13) u16 16),(R (R Z4826 u8 8) u72 72),(R (R Z747 u13 13) u16 16),(R (R Z747 u13 13) u16 16)⟩,⟨(R u29 Z1567 29),Z6580,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2511 113),Z7809,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3456⟩,⟨⟨(R u88 Z1020 88),Z5234,(R u88 Z1020 88),(R u88 Z1020 88)⟩,⟨Z1819,Z6858,Z1819,Z1819⟩,(R u113 Z2713 113),Z3719⟩⟩,⟨⟨⟨Z139,(R (R Z4025 u8 8) u72 72),Z139,Z139⟩,⟨Z1329,Z5958,Z1329,Z1329⟩,⟨(R u109 Z2121 109),(R (R (R Z7277 u44 44) u64 64) u108 108),(R u109 Z2121 109),(R u109 Z2121 109)⟩,Z2990⟩,⟨⟨Z495,Z4692,Z495,Z495⟩,⟨(R Z1461 u124 124),(R (R Z6376 u44 44) u108 108),(R Z1461 u124 124),(R Z1461 u124 124)⟩,⟨(R u45 (R u14 Z2336 14) 45),(R (R Z7705 u44 44) u108 108),(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,Z3259⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4848 u8 8) u72 72),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R Z6636 u44 44) u108 108),(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u49 Z2529 49),(R (R (R Z7831 u44 44) u64 64) u108 108),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3506⟩,⟨⟨(R u93 Z1070 93),Z5327,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1854,Z6948,Z1854,Z1854⟩,Z2769,Z3773⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3874,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1146,Z5373,Z1146,Z1146⟩,⟨Z1940,(R Z7008 u64 64),Z1940,Z1940⟩,(R u120 Z2822 120)⟩,⟨⟨(R u65 Z239 65),Z4226,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1360,Z6024,Z1360,Z1360⟩,⟨Z2203,Z7496,Z2203,Z2203⟩,Z3042⟩,⟨⟨(R u76 Z546 76),(R (R Z4788 u8 8) u72 72),(R u76 Z546 76),(R u76 Z546 76)⟩,⟨(R u93 Z1497 93),Z6496,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 (R u39 Z2397 39) 45),(R (R Z7748 u44 44) u108 108),(R u45 (R u39 Z2397 39) 45),(R u45 (R u39 Z2397 39) 45)⟩,Z3325⟩,⟨⟨Z958,(R (R Z4884 u8 8) u72 72),Z958,Z958⟩,⟨Z1735,(R Z6712 u64 64),Z1735,Z1735⟩,(R u49 Z2586 49),Z3617⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z3988 u8 8) u72 72),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1200,Z5472,Z1200,Z1200⟩,⟨Z1975,(R (R Z7088 u44 44) u108 108),Z1975,Z1975⟩,(R u120 (R u88 Z2881 88) 120)⟩,⟨⟨Z300,Z4368,Z300,Z300⟩,⟨Z1401,Z6128,Z1401,Z1401⟩,⟨Z2241,Z7552,Z2241,Z2241⟩,(R (R u60 (R Z3078 u44 44) 60) u64 64)⟩,⟨⟨(R u80 (R u76 Z602 76) 80),(R (R Z4811 u8 8) u72 72),(R u80 (R u76 Z602 76) 80),(R u80 (R u76 Z602 76) 80)⟩,⟨(R u93 Z1531 93),(R (R Z6542 u44 44) u108 108),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u80 Z2471 80),(R (R Z7778 u44 44) u108 108),(R u80 Z2471 80),(R u80 Z2471 80)⟩,Z3412⟩,⟨⟨Z992,Z5211,Z992,Z992⟩,⟨Z1765,(R Z6817 u64 64),Z1765,Z1765⟩,Z2628,Z3675⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z4009 u8 8) u72 72),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u93 Z1287 93),Z5692,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R (R Z2056 u8 8) u56 56),Z7240,(R (R Z2056 u8 8) u56 56),(R (R Z2056 u8 8) u56 56)⟩,(R u60 Z2947 60)⟩,⟨⟨(R u65 Z441 65),Z4556,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1424,Z6244,Z1424,Z1424⟩,⟨(R u109 Z2323 109),(R Z7611 u64 64),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3206⟩,⟨⟨Z776,(R (R Z4831 u8 8) u72 72),Z776,Z776⟩,⟨(R u93 Z1583 93),Z6596,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2515 113),(R Z7816 u64 64),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3463⟩,⟨⟨(R u88 Z1027 88),Z5258,(R u88 Z1027 88),(R u88 Z1027 88)⟩,⟨Z1825,(R (R (R Z6868 u44 44) u64 64) u108 108),Z1825,Z1825⟩,Z2731,Z3739⟩⟩,⟨⟨⟨(R Z164 u8 8),(R (R Z4030 u8 8) u72 72),(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1337,Z5976,Z1337,Z1337⟩,⟨Z2136,(R (R Z7346 u44 44) u108 108),Z2136,Z2136⟩,(R Z2994 u124 124)⟩,⟨⟨Z505,(R (R Z4769 u8 8) u72 72),Z505,Z505⟩,⟨(R u29 Z1476 29),Z6388,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u109 Z2356 109),(R Z7711 u64 64),(R u109 Z2356 109),(R u109 Z2356 109)⟩,(R u120 Z3292 120)⟩,⟨⟨Z906,(R (R Z4853 u8 8) u72 72),Z906,Z906⟩,⟨(R u88 (R u80 Z1646 80) 88),(R (R Z6646 u44 44) u108 108),(R u88 (R u80 Z1646 80) 88),(R u88 (R u80 Z1646 80) 88)⟩,⟨(R u113 Z2549 113),Z7843,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3536⟩,⟨⟨(R u93 Z1083 93),Z5338,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R Z1865 u108 108),Z6957,(R Z1865 u108 108),(R Z1865 u108 108)⟩,(R u120 Z2773 120),Z3799⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26618 ok26618)
